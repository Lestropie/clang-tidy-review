# clang-tidy review
# Copyright (c) 2020 Peter Hill
# SPDX-License-Identifier: MIT
# See LICENSE for more information

import argparse
import base64
import contextlib
import datetime
import fnmatch
import io
import itertools
import json
import multiprocessing
import os
import pathlib
import pprint
import queue
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import textwrap
import threading
import zipfile
from operator import itemgetter
from pathlib import Path
from typing import Any, Literal, Optional, TypedDict

import unidiff
import urllib3
import yaml
from github import Auth, Github
from github.PaginatedList import PaginatedList
from github.PullRequest import PullRequest as RGHPullRequest
from github.PullRequest import ReviewComment
from github.PullRequestComment import PullRequestComment
from github.WorkflowRun import WorkflowRun

DIFF_HEADER_LINE_LENGTH = 5
FIXES_FILE = Path("clang_tidy_review.yaml")
METADATA_FILE = Path("clang-tidy-review-metadata.json")
REVIEW_FILE = Path("clang-tidy-review-output.json")
PROFILE_DIR = Path("clang-tidy-review-profile")
MAX_ANNOTATIONS = 10
# Hidden marker appended to posts from this action so we can later find
# our own prior posts and hide them as outdated. HTML comments are not
# rendered in the GitHub UI.
HIDE_COMMENT_MARKER = "<!-- clang-tidy-review-marker -->"


class Metadata(TypedDict):
    """Loaded from `METADATA_FILE`
    Contains information necessary to post a review without pull request knowledge

    """

    pr_number: int


class PRReview(TypedDict):
    body: str
    event: str
    comments: list[ReviewComment]


# These types are from include/clang/Tooling/DiagnosticsYaml.h
# and include/clang/Tooling/ReplacementsYaml.h
class ClangFileByteRange(TypedDict):
    FilePath: str
    FileOffset: int
    Length: int


class ClangReplacement(TypedDict):
    FilePath: str
    Offset: int
    Length: int
    ReplacementText: str
    # These are added by us
    LineNumber: Optional[int]
    EndLineNumber: Optional[int]


class ClangDiagnosticMessage(TypedDict):
    Message: str
    FilePath: Optional[str]
    FileOffset: Optional[int]
    Replacements: list[ClangReplacement]
    Ranges: Optional[ClangFileByteRange]


class ClangDiagnostic(TypedDict):
    DiagnosticName: str
    DiagnosticMessage: ClangDiagnosticMessage
    Notes: Optional[list[ClangDiagnosticMessage]]
    Level: Optional[Literal["Warning", "Error", "Remark"]]
    BuildDirectory: Optional[str]


class ClangTUDiagnostics(TypedDict):
    MainSourceFile: str
    Diagnostics: list[ClangDiagnostic]


OffsetLookup = dict[str, list[int]]
"""A dictionary to look up file offsets for a given line (filename -> file-offsets).
For each file, the file offsets contain the cumulative line lengths.
To look up the file offset where line 2 starts in "foo.c", look up ``map["foo.c"][2]``.
Lines are 0-indexed.
"""


ErrorAction = Literal["post", "skip", "abort"]
"""Action to take when encountering compile errors from Clang (clang-diagnostic-error)."""


class HashableComment:
    def __init__(self, body: str, line: int, path: str, side: str, **kwargs):
        self.body = body
        self.line = line
        self.path = path
        self.side = side

    def __hash__(self):
        return hash(
            (
                self.body,
                self.line,
                self.path,
                self.side,
            )
        )

    def __eq__(self, other):
        return (
            type(self) is type(other)
            and self.body == other.body
            and self.line == self.line
            and other.path == other.path
            and self.side == other.side
        )

    def __lt__(self, other):
        if self.path != other.path:
            return self.path < other.path
        if self.line != other.line:
            return self.line < other.line
        if self.side != other.side:
            return self.side < other.side
        if self.body != other.body:
            return self.body < other.body
        return id(self) < id(other)


def add_auth_arguments(parser: argparse.ArgumentParser):
    # Token
    parser.add_argument("--token", help="github auth token")
    # App
    group_app = parser.add_argument_group(
        """Github app installation authentication
Permissions required: Contents (Read) and Pull requests (Read and Write)"""
    )
    group_app.add_argument("--app-id", type=int, help="app ID")
    group_app.add_argument(
        "--private-key", type=str, help="app private key as a string"
    )
    group_app.add_argument(
        "--private-key-base64",
        type=str,
        help="app private key as a string encoded as base64",
    )
    group_app.add_argument(
        "--private-key-file-path",
        type=pathlib.Path,
        help="app private key .pom file path",
    )
    group_app.add_argument("--installation-id", type=int, help="app installation ID")


def get_auth_from_arguments(args: argparse.Namespace) -> Auth.Auth:
    if args.token:
        return Auth.Token(args.token)

    if (
        args.app_id
        and (args.private_key or args.private_key_file_path or args.private_key_base64)
        and args.installation_id
    ):
        if args.private_key:
            private_key = args.private_key
        elif args.private_key_base64:
            private_key = base64.b64decode(args.private_key_base64).decode("ascii")
        else:
            private_key = pathlib.Path(args.private_key_file_path).read_text()
        return Auth.AppAuth(args.app_id, private_key).get_installation_auth(
            args.installation_id
        )
    if (
        args.app_id
        or args.private_key
        or args.private_key_file_path
        or args.private_key_base64
        or args.installation_id
    ):
        raise argparse.ArgumentError(
            None,
            "--app-id, --private-key[-file-path|-base64] and --installation-id must be supplied together",
        )

    raise argparse.ArgumentError(None, "authentication method not supplied")


def build_clang_tidy_warnings(
    base_invocation: list[str],
    env: dict[str, str],
    tmpdir: Path,
    task_queue: queue.Queue,
    lock: threading.Lock,
    failed_files: list[str],
) -> None:
    """Run clang-tidy on the given files and save output into a temporary file"""

    while True:
        name = task_queue.get()
        invocation = base_invocation[:]

        # Get a temporary file. We immediately close the handle so clang-tidy can
        # overwrite it.
        (handle, fixes_file) = tempfile.mkstemp(suffix=".yaml", dir=tmpdir)
        os.close(handle)
        invocation.append(f"--export-fixes={fixes_file}")

        invocation.append(name)

        proc = subprocess.Popen(
            invocation, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env
        )
        output, err = proc.communicate()

        if proc.returncode != 0:
            if proc.returncode < 0:
                msg = f"{name}: terminated by signal {-proc.returncode}\n"
                err += msg.encode("utf-8")
            failed_files.append(name)
        with lock:
            subprocess.list2cmdline(invocation)
            sys.stdout.write(
                f'{name}: {subprocess.list2cmdline(invocation)}\n{output.decode("utf-8")}'
            )
            if len(err) > 0:
                sys.stdout.flush()
                sys.stderr.write(err.decode("utf-8"))

        task_queue.task_done()


def clang_tidy_version(clang_tidy_binary: pathlib.Path) -> int:
    try:
        version_out = subprocess.run(
            [clang_tidy_binary, "--version"],
            capture_output=True,
            check=True,
            text=True,
        ).stdout
    except subprocess.CalledProcessError as e:
        print(f"\n\nWARNING: Couldn't get clang-tidy version, error was: {e}")
        return 0

    if version := re.search(r"version (\d+)", version_out):
        return int(version.group(1))

    print(
        f"\n\nWARNING: Couldn't get clang-tidy version number, '{clang_tidy_binary} --version' reported: {version_out}"
    )
    return 0


def config_file_or_checks(
    clang_tidy_binary: pathlib.Path, clang_tidy_checks: str, config_file: str
) -> Optional[str]:
    version = clang_tidy_version(clang_tidy_binary)

    if config_file == "":
        if clang_tidy_checks:
            return f"--checks={clang_tidy_checks}"
        return None

    if version >= 12:
        return f"--config-file={config_file}"

    if config_file != ".clang-tidy":
        print(
            f"\n\nWARNING: non-default config file name '{config_file}' will be ignored for "
            "selected clang-tidy version {version}. This version expects exactly '.clang-tidy'\n"
        )

    return "--config"


def merge_replacement_files(tmpdir: Path, mergefile: Path) -> None:
    """Merge all replacement files in a directory into a single file"""
    # The fixes suggested by clang-tidy >= 4.0.0 are given under
    # the top level key 'Diagnostics' in the output yaml files
    mergekey = "Diagnostics"
    merged: list[ClangDiagnostic] = []
    for replacefile in tmpdir.glob("*.yaml"):
        with replacefile.open() as f:
            content: ClangTUDiagnostics | None = yaml.safe_load(f)
        if not content:
            continue  # Skip empty files.
        merged.extend(content.get(mergekey, []))

    if merged:
        # MainSourceFile: The key is required by the definition inside
        # include/clang/Tooling/ReplacementsYaml.h, but the value
        # is actually never used inside clang-apply-replacements,
        # so we set it to '' here.
        output: ClangTUDiagnostics = {"MainSourceFile": "", mergekey: merged}
        with mergefile.open("w") as out:
            yaml.safe_dump(output, out)


def load_clang_tidy_warnings(fixes_file: Path) -> ClangTUDiagnostics:
    """Read clang-tidy warnings from fixes_file. Can be produced by build_clang_tidy_warnings"""
    try:
        with fixes_file.open() as f:
            return yaml.safe_load(f)
    except FileNotFoundError:
        return {}


class PullRequest:
    """Add some convenience functions not in PyGithub"""

    def __init__(self, repo: str, pr_number: Optional[int], auth: Auth.Auth) -> None:
        self.repo_name = repo
        self.pr_number = pr_number
        self.auth = auth

        # Choose API URL, default to public GitHub
        self.api_url = os.environ.get("GITHUB_API_URL", "https://api.github.com")

        github = Github(auth=self.auth, base_url=self.api_url)
        self.repo = github.get_repo(f"{repo}")
        self._pull_request: Optional[RGHPullRequest] = None

    @property
    def token(self):
        return self.auth.token

    @property
    def pull_request(self):
        if self._pull_request is None:
            if self.pr_number is None:
                raise RuntimeError("Missing PR number")

            self._pull_request = self.repo.get_pull(int(self.pr_number))
        return self._pull_request

    @property
    def head_sha(self) -> str:
        if self._pull_request is None:
            raise RuntimeError("Missing PR")

        return self._pull_request.get_commits().reversed[0].sha

    def get_pr_diff(self) -> list[unidiff.PatchedFile]:
        """Download the PR diff, return a list of PatchedFile"""

        _, data = self.repo._requester.requestJsonAndCheck(
            "GET",
            self.pull_request.url,
            headers={"Accept": f"application/vnd.github.{'v3.diff'}"},
        )
        if not data:
            return []

        diffs = data["data"]

        # PatchSet is the easiest way to construct what we want, but the
        # diff_line_no property on lines is counted from the top of the
        # whole PatchSet, whereas GitHub is expecting the "position"
        # property to be line count within each file's diff. So we need to
        # do this little bit of faff to get a list of file-diffs with
        # their own diff_line_no range
        return [unidiff.PatchSet(str(file))[0] for file in unidiff.PatchSet(diffs)]

    def get_pr_author(self) -> str:
        """Get the username of the PR author. This is used in google-readability-todo"""
        return self.pull_request.user.login

    def get_pr_comments(self) -> PaginatedList[PullRequestComment]:
        """Download the PR review comments using the comfort-fade preview headers"""
        return self.pull_request.get_review_comments()

    def post_lgtm_comment(self, body: str, skip_dedup: bool = False) -> None:
        """Post a "LGTM" comment if everything's clean, making sure not to spam.

        When `skip_dedup` is True, the no-spam check is bypassed — used
        when the caller plans to hide prior LGTM posts immediately
        afterward, so a fresh visible comment is still needed.
        """

        if not body:
            return

        tagged_body = f"{body}\n\n{HIDE_COMMENT_MARKER}"

        if not skip_dedup:
            for comment in self.pull_request.get_issue_comments():
                if comment.body == tagged_body:
                    print("Already posted, no need to update")
                    return

        self.pull_request.create_issue_comment(tagged_body)

    def post_review(self, review: PRReview) -> None:
        """Submit a completed review"""
        self.pull_request.create_review(**review)

    def post_annotations(self, review: dict[str, Any]) -> None:
        headers = {
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {self.token}",
        }
        url = f"{self.api_url}/repos/{self.repo_name}/check-runs"

        self.repo._requester.requestJsonAndCheck(
            "POST", url, parameters=review, headers=headers
        )

    def collect_outdatable_post_ids(self) -> list[str]:
        """Return node IDs of issue comments and reviews on this PR that
        contain the clang-tidy-review marker. Intended to be called
        *before* posting a new review so the freshly-posted entry is
        not included.
        """
        subject_ids: list[str] = []

        for comment in self.pull_request.get_issue_comments():
            if HIDE_COMMENT_MARKER in (comment.body or ""):
                subject_ids.append(comment.node_id)

        for review in self.pull_request.get_reviews():
            if HIDE_COMMENT_MARKER in (review.body or ""):
                subject_ids.append(review.node_id)

        return subject_ids

    def hide_posts_as_outdated(self, subject_ids: list[str]) -> None:
        """Mark each subject ID as outdated via the GraphQL
        minimizeComment mutation. Errors (e.g. for already-minimized
        posts) are logged but not raised.
        """
        for subject_id in subject_ids:
            self._minimize_as_outdated(subject_id)

    def _minimize_as_outdated(self, subject_id: str) -> None:
        """Call the GraphQL minimizeComment mutation for a single node."""
        query = (
            "mutation($id: ID!) {"
            " minimizeComment(input: {subjectId: $id, classifier: OUTDATED})"
            " { minimizedComment { isMinimized minimizedReason } }"
            " }"
        )
        try:
            self.repo._requester.requestJsonAndCheck(
                "POST",
                f"{self.api_url}/graphql",
                input={"query": query, "variables": {"id": subject_id}},
            )
        except Exception as exc:
            # Already-minimized comments and comments the token cannot
            # minimize (e.g. posted by a different user) will raise; we
            # don't want to fail the whole action over a stale post.
            print(
                f"Could not minimize prior post {subject_id}: {exc}",
                flush=True,
            )


@contextlib.contextmanager
def message_group(title: str):
    print(f"::group::{title}", flush=True)
    try:
        yield
    finally:
        print("::endgroup::", flush=True)


def make_file_line_lookup(diff: list[unidiff.PatchedFile]) -> dict[str, dict[int, int]]:
    """Get a lookup table for each file in diff, to convert between source
    line number to line number in the diff

    """
    lookup: dict[str, dict[int, int]] = {}
    for file in diff:
        filename = file.target_file[2:]
        lookup[filename] = {}
        for hunk in file:
            for line in hunk:
                if line.diff_line_no is None:
                    continue
                if not line.is_removed:
                    lookup[filename][line.target_line_no] = (
                        line.diff_line_no - DIFF_HEADER_LINE_LENGTH
                    )
    return lookup


def make_file_offset_lookup(filenames: list[str]) -> OffsetLookup:
    """Create a lookup table to convert between character offset and line
    number for the list of files in `filenames`.

    This is a dict of the cumulative sum of the line lengths for each file.

    """
    lookup: OffsetLookup = {}

    for filename in filenames:
        with Path(filename).open() as file:
            lines = file.readlines()
        # Length of each line
        line_lengths = map(len, lines)
        # Cumulative sum of line lengths => offset at end of each line
        lookup[Path(filename).resolve().as_posix()] = [
            0,
            *list(itertools.accumulate(line_lengths)),
        ]

    return lookup


def get_diagnostic_file_path(
    clang_tidy_diagnostic: ClangDiagnostic, build_dir: str
) -> str:
    # Sometimes, clang-tidy gives us an absolute path, so everything is fine.
    # Sometimes however it gives us a relative path that is realtive to the
    # build directory, so we prepend that.

    # Modern clang-tidy
    if ("DiagnosticMessage" in clang_tidy_diagnostic) and (
        "FilePath" in clang_tidy_diagnostic["DiagnosticMessage"]
    ):
        file_path = clang_tidy_diagnostic["DiagnosticMessage"]["FilePath"]
        if file_path == "":
            return ""
        file_path = Path(file_path)
        if file_path.is_absolute():
            return os.path.normpath(file_path.resolve())
        if "BuildDirectory" in clang_tidy_diagnostic:
            return os.path.normpath(
                (Path(clang_tidy_diagnostic["BuildDirectory"]) / file_path).resolve()
            )
        return os.path.normpath(file_path.resolve())

    # Pre-clang-tidy-9 format
    if "FilePath" in clang_tidy_diagnostic:
        file_path = clang_tidy_diagnostic["FilePath"]
        if file_path == "":
            return ""
        return os.path.normpath((Path(build_dir) / file_path).resolve())

    return ""


def find_line_number_from_offset(
    offset_lookup: OffsetLookup, filename: str, offset: int
) -> int:
    """Work out which line number `offset` corresponds to using `offset_lookup`.

    The line number (0-indexed) is the index of the first line offset
    which is larger than `offset`.

    """
    name = str(pathlib.Path(filename).resolve().absolute())

    if name not in offset_lookup:
        # Let's make sure we've the file offsets for this other file
        offset_lookup.update(make_file_offset_lookup([name]))

    for line_num, line_offset in enumerate(offset_lookup[name]):
        if line_offset > offset:
            return line_num - 1
    return -1


def read_one_line(filename: str, line_offset: int) -> str:
    """Read a single line from a source file"""
    # Could cache the files instead of opening them each time?
    with Path(filename).open() as file:
        file.seek(line_offset)
        return file.readline().rstrip("\n")


def collate_replacement_sets(
    diagnostic: ClangDiagnosticMessage, offset_lookup: OffsetLookup
) -> dict[int, list[ClangReplacement]]:
    """Return a dict of replacements on the same or consecutive lines, indexed by line number

    We need this as we have to apply all the replacements on one line at the same time

    This could break if there are replacements in with the same line
    number but in different files.

    """

    # First, make sure each replacement contains "LineNumber", and
    # "EndLineNumber" in case it spans multiple lines
    for replacement in diagnostic["Replacements"]:
        # Sometimes, the FilePath may include ".." in "." as a path component
        # However, file paths are stored in the offset table only after being
        # converted to an abs path, in which case the stored path will differ
        # from the FilePath and we'll end up looking for a path that's not in
        # the lookup dict
        # To fix this, we'll convert all the FilePaths to absolute paths
        replacement["FilePath"] = Path(replacement["FilePath"]).resolve().as_posix()

        # It's possible the replacement is needed in another file?
        # Not really sure how that could come about, but let's
        # cover our behinds in case it does happen:
        if replacement["FilePath"] not in offset_lookup:
            # Let's make sure we've the file offsets for this other file
            offset_lookup.update(make_file_offset_lookup([replacement["FilePath"]]))

        replacement["LineNumber"] = find_line_number_from_offset(
            offset_lookup, replacement["FilePath"], replacement["Offset"]
        )
        replacement["EndLineNumber"] = find_line_number_from_offset(
            offset_lookup,
            replacement["FilePath"],
            replacement["Offset"] + replacement["Length"],
        )

    # Now we can group them into consecutive lines
    groups: list[list[ClangReplacement]] = []
    for index, replacement in enumerate(diagnostic["Replacements"]):
        if index == 0:
            # First one starts a new group, always
            groups.append([replacement])
        elif (
            replacement["LineNumber"] == groups[-1][-1]["LineNumber"]
            or replacement["LineNumber"] - 1 == groups[-1][-1]["LineNumber"]
        ):
            # Same or adjacent line to the last line in the last group
            # goes in the same group
            groups[-1].append(replacement)
        else:
            # Otherwise, start a new group
            groups.append([replacement])

    # Turn the list into a dict
    return {g[0]["LineNumber"]: g for g in groups}


def replace_one_line(
    replacement_set: list[ClangReplacement],
    line_num: int,
    offset_lookup: OffsetLookup,
) -> tuple[str, str]:
    """Apply all the replacements in replacement_set at the same time"""

    filename = replacement_set[0]["FilePath"]
    # File offset at the start of the first line
    line_offset = offset_lookup[filename][line_num]

    # List of (start, end) offsets from line_offset
    insert_offsets: list[tuple[Optional[int], Optional[int]]] = [(0, 0)]
    # Read all the source lines into a dict so we only get one copy of
    # each line, though we might read the same line in multiple times
    source_lines: dict[int, str] = {}
    for replacement in replacement_set:
        start = replacement["Offset"] - line_offset
        end = start + replacement["Length"]
        insert_offsets.append((start, end))

        # Make sure to read any extra lines we need too
        for replacement_line_num in range(
            replacement["LineNumber"], replacement["EndLineNumber"] + 1
        ):
            replacement_line_offset = offset_lookup[filename][replacement_line_num]
            source_lines[replacement_line_num] = (
                read_one_line(filename, replacement_line_offset) + "\n"
            )

    # Replacements might cross multiple lines, so squash them all together
    source_line = "".join(source_lines.values()).rstrip("\n")

    insert_offsets.append((None, None))

    fragments: list[str] = []
    for (_, start), (end, _) in zip(insert_offsets[:-1], insert_offsets[1:]):
        fragments.append(source_line[start:end])

    new_line = ""
    for fragment, replacement in zip(fragments, replacement_set):
        new_line += fragment + replacement["ReplacementText"]

    return source_line, new_line + fragments[-1]


def format_ordinary_line(source_line: str, line_offset: int) -> str:
    """Format a single C++ line with a diagnostic indicator"""

    return textwrap.dedent(
        f"""\
         ```cpp
         {source_line}
         {line_offset * " " + "^"}
         ```
         """
    )


def read_line_range(
    filename: str,
    start_line: int,
    end_line: int,
    offset_lookup: OffsetLookup,
) -> str:
    """Read lines [start_line, end_line] (0-indexed, inclusive) from filename.

    Includes the trailing newline of the last line (if any) so byte
    offsets line up with clang-tidy's reported offsets.
    """
    offsets = offset_lookup[filename]
    start_offset = offsets[start_line]
    with Path(filename).open() as f:
        f.seek(start_offset)
        if end_line + 1 < len(offsets):
            return f.read(offsets[end_line + 1] - start_offset)
        return f.read()


def apply_replacements_to_text(
    text: str, base_offset: int, replacements: list[ClangReplacement]
) -> str:
    """Apply non-overlapping clang-tidy replacements to ``text``.

    ``base_offset`` is the byte offset in the underlying file at which
    ``text`` begins. Replacements are applied in offset order; pure
    insertions (Length == 0) at the same offset are applied in the order
    they appear in ``replacements``.
    """
    indexed = sorted(
        enumerate(replacements),
        key=lambda pair: (pair[1]["Offset"], pair[1]["Length"], pair[0]),
    )
    parts: list[str] = []
    cursor = 0
    for _, rep in indexed:
        start = rep["Offset"] - base_offset
        end = start + rep["Length"]
        if start < cursor or start < 0:
            raise ValueError(
                f"Overlapping or out-of-range replacement at file offset {rep['Offset']}"
            )
        parts.append(text[cursor:start])
        parts.append(rep["ReplacementText"])
        cursor = end
    if cursor > len(text):
        raise ValueError("Replacement extends past end of source range")
    parts.append(text[cursor:])
    return "".join(parts)


def _format_diff_block(
    filepath: str, line_idx: int, old_line: str, new_line: str
) -> str:
    """Render a clang-tidy replacement as an informational diff block.

    Used as a fallback when a replacement can't be expressed as an
    actionable Github suggestion (e.g. it lives in a different file from
    the diagnostic).
    """
    rel_path = try_relative(filepath).as_posix()
    old_block = "\n".join(f"- {line}" for line in old_line.splitlines())
    new_block = "\n".join(f"+ {line}" for line in new_line.splitlines())
    return f"\n{rel_path}:{line_idx}:\n```diff\n{old_block}\n{new_block}\n```\n"


def _build_unified_suggestion(
    replacements: list[ClangReplacement],
    filename: str,
    offset_lookup: OffsetLookup,
    diagnostic_line: int,
    commentable_lines: Optional[set[int]],
) -> Optional[tuple[str, int, int]]:
    """Try to fold every replacement into a single multi-line ``suggestion`` block.

    Returns ``(suggestion_text, start_line, end_line)`` on success, or
    ``None`` if it isn't safe to anchor the comment over the required
    range (e.g. some intervening line isn't part of the PR diff, or
    reading the source file failed).

    The returned range is 0-indexed and always contains ``diagnostic_line``.
    """
    if not replacements or not filename:
        return None

    try:
        start = min(diagnostic_line, min(r["LineNumber"] for r in replacements))
        end = max(diagnostic_line, max(r["EndLineNumber"] for r in replacements))
    except (KeyError, ValueError):
        return None

    if commentable_lines is not None and not all(
        ln in commentable_lines for ln in range(start, end + 1)
    ):
        # Some line we'd have to anchor the comment to isn't part of the
        # PR diff, so Github won't let us post a suggestion that covers
        # it. Bail and let the caller fall back to per-set rendering.
        return None

    try:
        offsets = offset_lookup[filename]
        if start >= len(offsets):
            return None
        base_offset = offsets[start]
        original_text = read_line_range(filename, start, end, offset_lookup)
        new_text = apply_replacements_to_text(
            original_text, base_offset, replacements
        )
    except (ValueError, OSError, KeyError, IndexError) as exc:
        print(f"Note: could not build unified suggestion for {filename}: {exc}")
        return None

    new_text = new_text.rstrip("\r\n")
    suggestion = f"\n```suggestion\n{new_text}\n```\n"
    return suggestion, start, end


def format_diff_line(
    diagnostic: ClangDiagnosticMessage,
    offset_lookup: OffsetLookup,
    line_num: int,
    commentable_lines: Optional[set[int]] = None,
) -> tuple[str, int, int]:
    """Format a diagnostic's replacements as Github suggestion / diff blocks.

    Where possible, all same-file replacements are folded into a single
    multi-line ``suggestion`` block so the change can be applied directly
    from the Github web interface. When that isn't safe (the implied
    anchor range would span lines that aren't part of the PR diff, or
    the source file can't be reread), each replacement set falls back to
    the legacy behaviour: replacements on the diagnostic line become
    their own suggestion, anything else becomes an informational diff
    block. Cross-file replacements (e.g. an edit to a header) always
    render as diff blocks since a Github review comment can only anchor
    to a single location.

    Returns ``(code_blocks, start_line, end_line)``. ``start_line`` and
    ``end_line`` are 0-indexed and identify the source range the comment
    must be anchored to for the suggestion(s) to apply.
    """
    replacement_sets = collate_replacement_sets(diagnostic, offset_lookup)

    if not replacement_sets:
        return "", line_num, line_num

    diagnostic_filename = diagnostic.get("FilePath") or ""
    if diagnostic_filename:
        diagnostic_filename = Path(diagnostic_filename).resolve().as_posix()

    # Partition replacements: those in the diagnostic's file are
    # candidates for inclusion in the actionable suggestion; replacements
    # in other files can only be rendered informationally.
    same_file_reps: list[ClangReplacement] = []
    cross_file_groups: list[list[ClangReplacement]] = []
    for group in replacement_sets.values():
        same = [r for r in group if r["FilePath"] == diagnostic_filename]
        other = [r for r in group if r["FilePath"] != diagnostic_filename]
        same_file_reps.extend(same)
        if other:
            cross_file_groups.append(other)

    code_blocks = ""
    start_line = line_num
    end_line = line_num

    unified = _build_unified_suggestion(
        same_file_reps,
        diagnostic_filename,
        offset_lookup,
        line_num,
        commentable_lines,
    )

    if unified is not None:
        suggestion_text, start_line, end_line = unified
        code_blocks += suggestion_text
    elif same_file_reps:
        # Couldn't build one big suggestion safely; emit per-line:
        # same-line replacements still become suggestions (Github will
        # apply them at the diagnostic anchor) and anything off-line
        # becomes a diff block so reviewers can at least see it.
        for replacement_line_num, replacement_set in replacement_sets.items():
            same_group = [
                r for r in replacement_set if r["FilePath"] == diagnostic_filename
            ]
            if not same_group:
                continue
            old_line, new_line = replace_one_line(
                same_group, replacement_line_num, offset_lookup
            )
            print(f"----------\n{old_line=}\n{new_line=}\n----------")
            if replacement_line_num == line_num:
                code_blocks += f"\n```suggestion\n{new_line}\n```\n"
                end_line = same_group[-1]["EndLineNumber"]
            else:
                code_blocks += _format_diff_block(
                    same_group[0]["FilePath"],
                    replacement_line_num,
                    old_line,
                    new_line,
                )

    for group in cross_file_groups:
        old_line, new_line = replace_one_line(
            group, group[0]["LineNumber"], offset_lookup
        )
        code_blocks += _format_diff_block(
            group[0]["FilePath"], group[0]["LineNumber"], old_line, new_line
        )

    return code_blocks, start_line, end_line


def try_relative(path: str) -> pathlib.Path:
    """Try making `path` relative to current directory, otherwise make it an absolute path"""
    try:
        here = pathlib.Path.cwd()
        return pathlib.Path(path).relative_to(here)
    except ValueError:
        return pathlib.Path(path).resolve()


def fix_absolute_paths(build_compile_commands: str, base_dir: str) -> None:
    """Update absolute paths in compile_commands.json to new location, if
    compile_commands.json was created outside the Actions container
    """

    basedir = pathlib.Path(base_dir).resolve()
    newbasedir = Path.cwd()

    if basedir == newbasedir:
        return

    print(f"Found '{build_compile_commands}', updating absolute paths")
    # We might need to change some absolute paths if we're inside
    # a docker container
    with Path(build_compile_commands).open() as f:
        compile_commands = json.load(f)

    print(f"Replacing '{basedir}' with '{newbasedir}'", flush=True)

    modified_compile_commands = json.dumps(compile_commands).replace(
        str(basedir), str(newbasedir)
    )

    with Path(build_compile_commands).open("w") as f:
        f.write(modified_compile_commands)


def format_notes(
    notes: list[ClangDiagnosticMessage], offset_lookup: OffsetLookup
) -> str:
    """Format an array of notes into a single string"""

    code_blocks = ""

    for note in notes:
        filename = note["FilePath"]

        if filename == "":
            return note["Message"]

        resolved_path = str(pathlib.Path(filename).resolve().absolute())

        line_num = find_line_number_from_offset(
            offset_lookup, resolved_path, note["FileOffset"]
        )
        line_offset: int = note["FileOffset"] - offset_lookup[resolved_path][line_num]
        source_line = read_one_line(
            resolved_path, offset_lookup[resolved_path][line_num]
        )

        path = try_relative(resolved_path)
        message = f"**{path.as_posix()}:{line_num}:** {note['Message']}"
        code = format_ordinary_line(source_line, line_offset)
        code_blocks += f"{message}\n{code}"

    if notes:
        code_blocks = f"<details>\n<summary>Additional context</summary>\n\n{code_blocks}\n</details>\n"

    return code_blocks


def make_comment_from_diagnostic(
    diagnostic_name: str,
    diagnostic: ClangDiagnosticMessage,
    filename: str,
    offset_lookup: OffsetLookup,
    notes: list[ClangDiagnosticMessage],
    commentable_lines: Optional[set[int]] = None,
) -> tuple[str, int, int]:
    """Create a comment from a diagnostic.

    Comment contains the diagnostic message, plus its name, along with
    code block(s) containing either the exact location of the
    diagnostic, or suggested fix(es).

    Returns ``(body, start_line, end_line)``. Line numbers are 1-indexed
    and identify the range the review comment should be anchored to.
    """

    line_num = find_line_number_from_offset(
        offset_lookup, filename, diagnostic["FileOffset"]
    )
    line_offset: int = diagnostic["FileOffset"] - offset_lookup[filename][line_num]

    source_line = read_one_line(filename, offset_lookup[filename][line_num])
    start_line = end_line = line_num

    print(
        f"""{diagnostic}
    {line_num=};    {line_offset=};    {source_line=}
    """
    )

    if diagnostic["Replacements"]:
        code_blocks, start_line, end_line = format_diff_line(
            diagnostic, offset_lookup, line_num, commentable_lines
        )
    else:
        # No fixit, so just point at the problem
        code_blocks = format_ordinary_line(source_line, line_offset)

    code_blocks += format_notes(notes, offset_lookup)

    comment_body = (
        f"warning: {diagnostic['Message']} [{diagnostic_name}]\n{code_blocks}"
    )

    return comment_body, start_line + 1, end_line + 1


def create_review_file(
    clang_tidy_warnings: ClangTUDiagnostics,
    diff_lookup: dict[str, dict[int, int]],
    offset_lookup: OffsetLookup,
    build_dir: str,
    error_action: ErrorAction,
) -> Optional[PRReview]:
    """Create a Github review from a set of clang-tidy diagnostics"""

    if "Diagnostics" not in clang_tidy_warnings:
        return None

    if error_action == "abort":
        errors = [
            d for d in clang_tidy_warnings["Diagnostics"] if d.get("Level") == "Error"
        ]
        if len(errors) > 0:
            with message_group("Errors"):
                for e in errors:
                    print(e["DiagnosticMessage"])
            raise RuntimeError("'error-action' set to 'abort'")

    comments: list[ReviewComment] = []

    for diagnostic in clang_tidy_warnings["Diagnostics"]:
        try:
            diagnostic_message = diagnostic["DiagnosticMessage"]
        except KeyError:
            # Pre-clang-tidy-9 format
            diagnostic_message = diagnostic

        if diagnostic_message["FilePath"] == "":
            continue

        if error_action == "skip" and diagnostic.get("Level") == "Error":
            print(f"Skipping '{diagnostic_message}'")
            continue

        rel_path = try_relative(
            get_diagnostic_file_path(diagnostic, build_dir)
        ).as_posix()

        # Tell the formatter which source lines the PR diff lets us
        # anchor a comment to (0-indexed) so it can decide whether to
        # extend a suggestion across multiple lines.
        commentable_lines = (
            {ln - 1 for ln in diff_lookup[rel_path]}
            if rel_path in diff_lookup
            else None
        )

        comment_body, start_line, end_line = make_comment_from_diagnostic(
            diagnostic["DiagnosticName"],
            diagnostic_message,
            get_diagnostic_file_path(diagnostic, build_dir),
            offset_lookup,
            notes=diagnostic.get("Notes", []),
            commentable_lines=commentable_lines,
        )

        if (
            rel_path not in diff_lookup
            or end_line not in diff_lookup[rel_path]
            or start_line not in diff_lookup[rel_path]
        ):
            print(
                f"WARNING: Skipping comment for file '{rel_path}' not in PR changeset. Comment body is:\n{comment_body}"
            )
            continue

        comments.append(
            {
                "path": rel_path,
                "body": comment_body,
                "side": "RIGHT",
                "line": end_line,
            }
        )
        # If this is a multiline comment, we need a couple more bits:
        if end_line != start_line:
            comments[-1].update(
                {
                    "start_side": "RIGHT",
                    "start_line": start_line,
                }
            )

    review: PRReview = {
        "body": f"clang-tidy made some suggestions\n\n{HIDE_COMMENT_MARKER}",
        "event": "COMMENT",
        "comments": comments,
    }
    return review


def make_timing_summary(
    clang_tidy_profiling: dict[str, dict[str, float]],
    real_time: datetime.timedelta,
    sha: Optional[str] = None,
) -> str:
    if not clang_tidy_profiling:
        return ""
    top_amount = 10
    wall_key = "time.clang-tidy.total.wall"
    user_key = "time.clang-tidy.total.user"
    sys_key = "time.clang-tidy.total.sys"
    total_wall = sum(timings[wall_key] for timings in clang_tidy_profiling.values())
    total_user = sum(timings[user_key] for timings in clang_tidy_profiling.values())
    total_sys = sum(timings[sys_key] for timings in clang_tidy_profiling.values())
    print(f"Took: {total_user:.2f}s user {total_sys:.2f} system {total_wall:.2f} total")
    file_summary = textwrap.dedent(
        f"""\
        ### Top {top_amount} files
        | File  | user (s)         | system (s)      | total (s)        |
        | ----- | ---------------- | --------------- | ---------------- |
        | Total | {total_user:.2f} | {total_sys:.2f} | {total_wall:.2f} |
        """
    )
    topfiles = sorted(
        (
            (
                os.path.relpath(file),
                timings[user_key],
                timings[sys_key],
                timings[wall_key],
            )
            for file, timings in clang_tidy_profiling.items()
        ),
        key=lambda x: x[3],
        reverse=True,
    )

    if "GITHUB_SERVER_URL" in os.environ and "GITHUB_REPOSITORY" in os.environ:
        blob = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/blob/{sha}"
    else:
        blob = None
    for f, u, s, w in list(topfiles)[:top_amount]:
        if blob is not None:
            f = f"[{f}]({blob}/{f})"
        file_summary += f"|{f}|{u:.2f}|{s:.2f}|{w:.2f}|\n"

    check_timings: dict[str, tuple[float, float, float]] = {}
    for timings in clang_tidy_profiling.values():
        for check, timing in timings.items():
            if check in [wall_key, user_key, sys_key]:
                continue
            base_check, time_type = check.rsplit(".", 1)
            check_name = base_check.split(".", 2)[2]
            t = check_timings.get(check_name, (0.0, 0.0, 0.0))
            if time_type == "user":
                t = t[0] + timing, t[1], t[2]
            elif time_type == "sys":
                t = t[0], t[1] + timing, t[2]
            elif time_type == "wall":
                t = t[0], t[1], t[2] + timing
            check_timings[check_name] = t

    check_summary = ""
    if check_timings:
        check_summary = textwrap.dedent(
            f"""\
            ### Top {top_amount} checks
            | Check | user (s) | system (s) | total (s) |
            | ----- | -------- | ---------- | --------- |
            | Total | {total_user:.2f} | {total_sys:.2f} | {total_wall:.2f} |
            """
        )
        topchecks = sorted(
            ((check_name, *timings) for check_name, timings in check_timings.items()),
            key=lambda x: x[3],
            reverse=True,
        )
        for c, u, s, w in list(topchecks)[:top_amount]:
            c = decorate_check_names(f"[{c}]").replace("[[", "[").rstrip("]")
            check_summary += f"|{c}|{u:.2f}|{s:.2f}|{w:.2f}|\n"

    return (
        f"## Timing\nReal time: {real_time.seconds:.2f}\n{file_summary}{check_summary}"
    )


def filter_files(
    diff: list[unidiff.PatchedFile], include: list[str], exclude: list[str]
) -> list[str]:
    changed_files = [filename.target_file[2:] for filename in diff]
    files: list[str] = []
    for pattern in include:
        files.extend(fnmatch.filter(changed_files, pattern))
        print(f"include: {pattern}, file list now: {files}")
    for pattern in exclude:
        files = [f for f in files if not fnmatch.fnmatch(f, pattern)]
        print(f"exclude: {pattern}, file list now: {files}")

    return files


def create_review(
    pull_request: PullRequest,
    build_dir: str,
    clang_tidy_checks: str,
    clang_tidy_binary: pathlib.Path,
    config_file: str,
    max_task: int,
    include_context_lines: bool,
    extra_arguments: str,
    include: list[str],
    exclude: list[str],
    error_action: ErrorAction,
) -> Optional[PRReview]:
    """Given the parameters, runs clang-tidy and creates a review.
    If no files were changed, or no warnings could be found, None will be returned.

    """

    diff = pull_request.get_pr_diff()
    print(f"\nDiff from GitHub PR:\n{diff}\n")

    files = filter_files(diff, include, exclude)

    if files == []:
        with message_group("No files to check!"), REVIEW_FILE.open("w") as review_file:
            json.dump(
                {
                    "body": "clang-tidy found no files to check",
                    "event": "COMMENT",
                    "comments": [],
                },
                review_file,
            )
        return None

    print(f"Checking these files: {files}", flush=True)

    line_ranges = get_line_ranges(diff, files, include_context_lines)
    if line_ranges == "[]":
        with (
            message_group("No lines added in this PR!"),
            REVIEW_FILE.open("w") as review_file,
        ):
            json.dump(
                {
                    "body": "clang-tidy found no lines added",
                    "event": "COMMENT",
                    "comments": [],
                },
                review_file,
            )
        return None

    print(f"Line filter for clang-tidy:\n{line_ranges}\n")

    username = pull_request.get_pr_author() or "your name here"

    # Run clang-tidy with the configured parameters and produce the CLANG_TIDY_FIXES file
    export_fixes_dir = Path(tempfile.mkdtemp())
    env = dict(os.environ, USER=username)
    config = config_file_or_checks(clang_tidy_binary, clang_tidy_checks, config_file)
    base_invocation = [
        clang_tidy_binary,
        f"-p={build_dir}",
        f"-line-filter={line_ranges}",
        "--enable-check-profile",
        f"-store-check-profile={PROFILE_DIR}",
    ]

    if extra_arguments:
        base_invocation += shlex.split(extra_arguments)

    if config:
        print(f"Using config: {config}")
        base_invocation.append(config)
    else:
        print("Using recursive directory config")

    if max_task == 0:
        max_task = multiprocessing.cpu_count()

    # Don't run on more threads than there are files
    max_task = min(max_task, len(files))

    print(f"Spawning a task queue with {max_task} processes")
    start = datetime.datetime.now()
    try:
        # Spin up a bunch of tidy-launching threads.
        task_queue = queue.Queue(max_task)
        # List of files with a non-zero return code.
        failed_files = []
        lock = threading.Lock()
        for _ in range(max_task):
            t = threading.Thread(
                target=build_clang_tidy_warnings,
                args=(
                    base_invocation,
                    env,
                    export_fixes_dir,
                    task_queue,
                    lock,
                    failed_files,
                ),
            )
            t.daemon = True
            t.start()

        # Fill the queue with files.
        for name in files:
            task_queue.put(name)

        # Wait for all threads to be done.
        task_queue.join()

    except KeyboardInterrupt:
        # This is a sad hack. Unfortunately subprocess goes
        # bonkers with ctrl-c and we start forking merrily.
        print("\nCtrl-C detected, goodbye.")
        os.kill(0, 9)
        raise
    real_duration = datetime.datetime.now() - start

    # Read and parse the CLANG_TIDY_FIXES file
    print(f"Writing fixes to {FIXES_FILE} ...")
    merge_replacement_files(export_fixes_dir, FIXES_FILE)
    shutil.rmtree(export_fixes_dir)
    clang_tidy_warnings = load_clang_tidy_warnings(FIXES_FILE)

    # Read and parse the timing data
    clang_tidy_profiling = load_and_merge_profiling()

    try:
        sha = pull_request.head_sha
    except Exception:
        sha = os.environ.get("GITHUB_SHA")

    # Post to the action job summary
    step_summary = make_timing_summary(clang_tidy_profiling, real_duration, sha)
    set_summary(step_summary)

    print("clang-tidy had the following warnings:\n", clang_tidy_warnings, flush=True)

    diff_lookup = make_file_line_lookup(diff)
    offset_lookup = make_file_offset_lookup(files)

    with message_group("Creating review from warnings"):
        review = create_review_file(
            clang_tidy_warnings, diff_lookup, offset_lookup, build_dir, error_action
        )
        with REVIEW_FILE.open("w") as review_file:
            json.dump(review, review_file)

        return review


def download_artifacts(
    pull: PullRequest, workflow_id: int
) -> tuple[Optional[Metadata], Optional[PRReview]]:
    """Attempt to automatically download the artifacts from a previous
    run of the review Action"""

    # workflow id is an input: ${{github.event.workflow_run.id }}
    workflow: WorkflowRun = pull.repo.get_workflow_run(workflow_id)
    # I don't understand why mypy complains about the next line!
    for artifact in workflow.get_artifacts():
        if artifact.name == "clang-tidy-review":
            break
    else:
        # Didn't find the artefact, so bail
        print(
            f"Couldn't find 'clang-tidy-review' artifact for workflow '{workflow_id}'. "
            f"Available artifacts are: {list(workflow.get_artifacts())}"
        )
        return None, None

    headers = {
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {pull.token}",
    }
    r = urllib3.request("GET", artifact.archive_download_url, headers=headers)
    if r.status != 200:
        print(
            f"WARNING: Couldn't automatically download artifacts for workflow '{workflow_id}', response was: {r}: {r.reason}"
        )
        return None, None

    data = zipfile.ZipFile(io.BytesIO(r.data))
    filenames = data.namelist()

    metadata = (
        json.loads(data.read(str(METADATA_FILE)))
        if str(METADATA_FILE) in filenames
        else None
    )
    review = (
        json.loads(data.read(str(REVIEW_FILE)))
        if str(REVIEW_FILE) in filenames
        else None
    )
    return metadata, review


def load_metadata() -> Optional[Metadata]:
    """Load metadata from the METADATA_FILE path"""

    if not METADATA_FILE.exists():
        print(f"WARNING: Could not find metadata file ('{METADATA_FILE}')", flush=True)
        return None

    with METADATA_FILE.open() as metadata_file:
        return json.load(metadata_file)


def save_metadata(pr_number: int) -> None:
    """Save metadata to the METADATA_FILE path"""

    metadata: Metadata = {"pr_number": pr_number}

    with METADATA_FILE.open("w") as metadata_file:
        json.dump(metadata, metadata_file)


def load_review(review_file: pathlib.Path) -> Optional[PRReview]:
    """Load review output"""

    if not review_file.exists():
        print(f"WARNING: Could not find review file ('{review_file}')", flush=True)
        return None

    with review_file.open() as review_file_handle:
        payload = json.load(review_file_handle)
        return payload or None


def load_and_merge_profiling() -> dict[str, dict[str, float]]:
    result = {}
    for profile_file in PROFILE_DIR.glob("*.json"):
        profile_dict = json.load(profile_file.open())
        filename = profile_dict["file"]
        current_profile = result.get(filename, {})
        for check, timing in profile_dict["profile"].items():
            current_profile[check] = current_profile.get(check, 0.0) + timing
        result[filename] = current_profile
    for filename, timings in list(result.items()):
        timings["time.clang-tidy.total.wall"] = sum(
            v for k, v in timings.items() if k.endswith("wall")
        )
        timings["time.clang-tidy.total.user"] = sum(
            v for k, v in timings.items() if k.endswith("user")
        )
        timings["time.clang-tidy.total.sys"] = sum(
            v for k, v in timings.items() if k.endswith("sys")
        )
        result[filename] = timings
    return result


def load_and_merge_reviews(review_files: list[pathlib.Path]) -> Optional[PRReview]:
    reviews: list[PRReview] = []
    for file in review_files:
        review = load_review(file)
        if review is not None and len(review.get("comments", [])) > 0:
            reviews.append(review)

    if not reviews:
        return None

    result = reviews[0]

    comments: set[HashableComment] = set()
    for review in reviews:
        comments.update(HashableComment(**c) for c in review["comments"])

    result["comments"] = [c.__dict__ for c in sorted(comments)]

    return result


def get_line_ranges(
    diff: list[unidiff.PatchedFile], files: list[str], include_context_lines: bool
) -> str:
    """Return the line ranges of added lines in diff, suitable for the
    line-filter argument of clang-tidy.

    Optionally also include context lines (3 above and 3 below) added and
    removed lines which are commentable on Github.
    """

    lines_by_file: dict[str, list[int]] = {}
    for filename in diff:
        if filename.target_file[2:] not in files:
            continue
        commentable_line_numbers: list[int] = []

        for hunk in filename:
            for line in hunk:
                if line.is_added or (line.is_context and include_context_lines):
                    commentable_line_numbers.append(line.target_line_no)

        for _, group in itertools.groupby(
            enumerate(commentable_line_numbers), lambda ix: ix[0] - ix[1]
        ):
            groups: list[int] = list(map(itemgetter(1), group))
            lines_by_file.setdefault(filename.target_file[2:], []).append(
                [groups[0], groups[-1]]
            )

    line_filter_json: list[dict[str, Any]] = []
    for name, lines in lines_by_file.items():
        line_filter_json.append({"name": name, "lines": lines})
        # On windows, unidiff has forward slashes but cl.exe expects backslashes.
        # However, clang.exe on windows expects forward slashes.
        # Adding a copy of the line filters with backslashes allows for both cl.exe and clang.exe to work.
        if os.path.sep == "\\":
            # Converts name to backslashes for the cl.exe line filter using `WindowsPath.__str__`
            name = str(Path(name))
            line_filter_json.append({"name": name, "lines": lines})
    return json.dumps(line_filter_json, separators=(",", ":"))


def cull_comments(
    pull_request: PullRequest,
    review: PRReview,
    max_comments: int,
    skip_dedup: bool = False,
) -> PRReview:
    """Remove comments from review that have already been posted, and keep
    only the first max_comments

    When `skip_dedup` is True, the scan of prior posts is bypassed and no
    comments are excluded for matching an already-posted comment. This is
    used in hide-outdated mode, where prior posts are minimized as Outdated,
    so deduplicating against them would leave gaps in the fresh review.

    """

    unposted_comments = {HashableComment(**c) for c in review["comments"]}

    full_dedup_comments = [c.__dict__ for c in sorted(unposted_comments)]
    print(
        f"===== BEGIN FULL DEDUPLICATED WARNINGS ({len(full_dedup_comments)}) =====\n"
        + pprint.pformat(full_dedup_comments, width=130)
        + "\n===== END FULL DEDUPLICATED WARNINGS =====",
        flush=True,
    )

    posted_comments = (
        set()
        if skip_dedup
        else {
            HashableComment(c.body, c.line or c.original_line, c.path, c.side)
            for c in pull_request.get_pr_comments()
        }
    )

    review["comments"] = [
        c.__dict__ for c in sorted(unposted_comments - posted_comments)
    ]

    if len(review["comments"]) > max_comments:
        review["body"] += (
            "\n\nThere were too many comments to post at once. "
            f"Showing the first {max_comments} out of {len(review['comments'])}. "
            "Check the log or trigger a new build to see more."
        )
        review["comments"] = review["comments"][:max_comments]

    return review


def strip_enclosing_quotes(string: str) -> str:
    """Strip leading/trailing whitespace and remove any enclosing quotes"""
    stripped = string.strip()

    # Need to check double quotes again in case they're nested inside
    # single quotes
    for quote in ['"', "'", '"']:
        if stripped.startswith(quote) and stripped.endswith(quote):
            stripped = stripped[1:-1]
    return stripped


def set_output(key: str, val: str) -> bool:
    if "GITHUB_OUTPUT" not in os.environ:
        return False

    # append key-val pair to file
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as f:
        f.write(f"{key}={val}\n")

    return True


def set_summary(val: str) -> bool:
    if "GITHUB_STEP_SUMMARY" not in os.environ:
        return False

    # append key-val pair to file
    with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as f:
        f.write(val)

    return True


def decorate_check_names(comment: str) -> str:
    """
    Split on first dash into two groups of string in [] at end of line
    exception: if the first group starts with 'clang' such as 'clang-diagnostic-error'
    exception to the exception: if the string starts with 'clang-analyzer', in which case, make it the first group
    """
    regex = r"\[(((?:clang-analyzer)|(?:(?!clang)[\w]+))-([\.\w-]+))\]$"

    def repl(m: re.Match[str]) -> str:
        match m.group(2):
            case "clazy":
                url = f"https://invent.kde.org/sdk/clazy/-/blob/master/docs/checks/README-{m.group(3)}.md"
            case other:
                url = f"https://clang.llvm.org/extra/clang-tidy/checks/{other}/{m.group(3)}.html"
        return f"[[{m.group(1)}]({url})]"

    return re.sub(regex, repl, comment, count=1, flags=re.MULTILINE)


def decorate_comment(comment: ReviewComment) -> ReviewComment:
    comment["body"] = decorate_check_names(comment["body"])
    return comment


def decorate_comments(review: PRReview) -> PRReview:
    review["comments"] = list(map(decorate_comment, review["comments"]))
    return review


def post_review(
    pull_request: PullRequest,
    review: Optional[PRReview],
    max_comments: int,
    lgtm_comment_body: str,
    dry_run: bool,
    hide_outdated_reviews: bool = False,
) -> int:
    print(
        "Created the following review:\n", pprint.pformat(review, width=130), flush=True
    )

    # Snapshot existing posts from this action before we post anything
    # new, so we don't minimize the post we are about to make.
    outdatable_ids: list[str] = []
    if hide_outdated_reviews and not dry_run:
        outdatable_ids = pull_request.collect_outdatable_post_ids()

    if not review or review["comments"] == []:
        print("No warnings to report, LGTM!")
        if not dry_run:
            pull_request.post_lgtm_comment(
                lgtm_comment_body, skip_dedup=hide_outdated_reviews
            )
            if hide_outdated_reviews:
                pull_request.hide_posts_as_outdated(outdatable_ids)
        return 0

    total_comments = len(review["comments"])

    set_output("total_comments", str(total_comments))

    decorated_review = decorate_comments(review)

    print("Removing already posted or extra comments", flush=True)
    trimmed_review = cull_comments(
        pull_request, decorated_review, max_comments, skip_dedup=hide_outdated_reviews
    )

    if not trimmed_review["comments"]:
        print("Everything already posted!")
        return total_comments

    if dry_run:
        pprint.pprint(review, width=130)
        return total_comments

    print("Posting the review:\n", pprint.pformat(trimmed_review), flush=True)
    pull_request.post_review(trimmed_review)

    if hide_outdated_reviews:
        pull_request.hide_posts_as_outdated(outdatable_ids)

    return total_comments


def convert_comment_to_annotations(comment: ReviewComment) -> dict[str, Any]:
    return {
        "path": comment["path"],
        "start_line": comment.get("start_line", comment["line"]),
        "end_line": comment["line"],
        "annotation_level": "warning",
        "title": "clang-tidy",
        "message": comment["body"],
    }


def post_annotations(
    pull_request: PullRequest, review: Optional[PRReview]
) -> Optional[int]:
    """Post the first 10 comments in the review as annotations"""

    body: dict[str, Any] = {
        "name": "clang-tidy-review",
        "head_sha": pull_request.pull_request.head.sha,
        "status": "completed",
        "conclusion": "success",
    }

    if review is None:
        return None

    if review["comments"] == []:
        print("No warnings to report, LGTM!")
        pull_request.post_annotations(body)

    comments: list[str] = []
    for comment in review["comments"]:
        first_line = comment["body"].splitlines()[0]
        comments.append(
            f"{comment['path']}:{comment.get('start_line', comment.get('line', 0))}: {first_line}"
        )

    total_comments = len(review["comments"])

    body["conclusion"] = "neutral"
    body["output"] = {
        "title": "clang-tidy-review",
        "summary": f"There were {total_comments} warnings",
        "text": "\n".join(comments),
        "annotations": [
            convert_comment_to_annotations(comment)
            for comment in review["comments"][:MAX_ANNOTATIONS]
        ],
    }

    pull_request.post_annotations(body)
    return total_comments


def bool_argument(user_input: str) -> bool:
    """Convert text to bool"""
    user_input = str(user_input).upper()
    if user_input == "TRUE":
        return True
    if user_input == "FALSE":
        return False
    raise ValueError("Invalid value passed to bool_argument")
