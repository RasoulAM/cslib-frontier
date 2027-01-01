#!/usr/bin/env python3
"""Add a pull request to the merge queue at exactly the approved head.

Usage: python3 scripts/queue_pr.py PR SHA [--wait MINUTES] [--hold-hubs | --allow-hub]
                                   [--reviewer ID] [--after-ejection REASON] [--jump]
                                   [--repo OWNER/NAME]

This is the queueing half of approve-and-queue (AGENTS.md, "Approve and queue"). It refuses
unless the pull request is open, not a draft, based on `main`, has head SHA, and merges cleanly
into its base, the required check (`REQUIRED_CHECKS`) has succeeded at SHA, and no other check
run's latest completed attempt has failed (`FAILED_CONCLUSIONS`). All pages of check contexts are
read from the same commit before selecting each `(name, app)` pair's latest attempt.
While that required check is still running it waits up to `--wait` minutes (default 0: report and
stop) without waiting on running non-required checks;
it always waits briefly for GitHub to compute mergeability. Just before enqueueing, if other pull
requests are already ahead in the merge queue, it replays that queue prefix in a full local Git
repository (supporting `GIT_DIR`, including bare repositories) and refuses on a textual conflict or
when automatic replay is unavailable. When active queue entries are ahead and the PR modifies
high-fan-in `CslibFrontier/` hub modules (`>= 500` transitive importers), it compares the modules
the PR rebuilds with the union of those the entries ahead already rebuild. It refuses when more
than `HUB_PACING_DEPTH` entries are ahead and the PR adds at least 500 modules to that union, unless
`--allow-hub` is passed; `--hold-hubs` refuses whenever entries are ahead. Otherwise it prints an
advisory rebuild notice after enqueueing. It then enqueues with `expectedHeadOid` = SHA, so a push after the approval can never be queued in
its place; when GitHub rejects GraphQL `enqueuePullRequest` for a `main`-based PR in a native
GitHub stack, it falls back to `PUT /repos/{owner}/{name}/pulls/{number}/merge-async` with
`sha` = SHA and `merge_action=merge_queue` (refusing non-`main` bases and `--jump`). When the PR is
already queued or enqueueing succeeds, it prints the queue depth ahead of the PR and a rough time
to land (never after a refusal or failed enqueue).
Whenever it sleeps or replays a non-empty queue prefix, it snapshots the PR discussion beforehand
and rereads it on the mutation side just before enqueueing. A changed body, comment, submitted
review or inline thread stops the enqueue so the reviewer can reread and rerun. Check events and
reactions are not discussion changes.

It refuses while a pull request named on a `Depends-on: #N` line of the PR description has not
merged into the same base, or when such a line is not a list of `#N` numbers
(`scripts/queue_depends.py`; policy/review.md, "Declared dependencies"). The description is read
for this with the review records, just before enqueueing, after any wait and queue replay.

On every run, just before enqueueing, it reads the PR's comments and submitted reviews for review
records, each a whole line outside fenced code blocks:
- `HOLD owner=ID until=YYYY-MM-DDTHH:MMZ reason=TEXT`, in force until `until` passes or its owner
  posts a later `HOLD-RELEASED by=ID reason=TEXT` (for `owner=maintainer`, `by=maintainer` or
  `by=SamuelSchlesinger`, posted from the maintainer's own GitHub account);
- `CLAIM review head=SHA by=ID until=YYYY-MM-DDTHH:MMZ`, a review lease of at most 45 minutes after
  it is posted, which the same reviewer's verdict at SHA or a later
  `CLAIM-RELEASED head=SHA by=ID reason=TEXT` ends;
- verdicts: posts whose first non-empty line begins `**APPROVE** at SHA` or
  `**REQUEST_CHANGES** at SHA`, naming the reviewer as ` by ID`.
It refuses while a hold is in force, while another reviewer's claim on the head is unexpired, or
when a `**REQUEST_CHANGES**` at the head is not cleared by a later `**APPROVE**` there from the
same reviewer or containing an unfenced `Supersedes: <reviewer-id> — <reason>` line (`-` and `:`
separators also accepted, or `Supersedes: <reason>` when the `**REQUEST_CHANGES**` has no
` by <id>`).
`--reviewer ID` exempts your own claim.
A record or verdict counts only when the GitHub account that posted it has write access to the
repository or is an allowlisted review bot for that repository (`TRUSTED_REVIEWER_BOTS`; one
permission lookup for each non-bot account in the discussion, GitHub Bot accounts with
`type == "Bot"` skip the permission lookup and count only when allowlisted, and any lookup that
cannot be read, a 404 included, stops the run). An id in a record is a label that anyone can type,
so other accounts' lines hold, release, claim, approve and block nothing; they are printed as an
advisory.
While the only `**APPROVE**` at the head is one of them, it refuses, since whoever is queueing
may be relying on it.
When the PR changes modules under `CslibFrontier/`, it also refuses unless an `**APPROVE**` at the
head has a `Scope:` line that leads, through verdicts with `Scope: delta from SHA` or
`Scope: restack of SHA` (an approved head), to one with `Scope: whole` and all `RECORD_LABELS` filled in
(policy/review.md, "Review record"). Verdicts posted before `RECORD_REQUIRED_SINCE` are accepted
without these lines. The `Proofs:` answers along that way must also name every proof that
`proof_lengths.long_proofs` lists for the PR (read at GitHub's merge base and the specified head),
unless the verdict with `Scope: whole` was posted before `PROOFS_NAMED_SINCE`.
Free-text holds cannot be parsed: posts since the approval (outside fenced code blocks, inline
code spans, structured records, and verdict headers) that use explicit hold, wait, or do-not-merge
wording are listed as an advisory.

It also refuses while the merge queue is frozen for another landing: an open pull request or
issue labelled `queue-freeze` with a `FREEZE` line in force (`scripts/queue_freeze.py`), unless
this PR holds that freeze or a `FREEZE-ADMIT` line there names it. The freeze is read before the
queue prefix is replayed and again just before enqueueing. `--jump` enqueues at the front of the
queue, and only for the PR that holds a freeze. Nothing is ahead of such an entry, so the prefix
replay and hub pacing are skipped; every entry it passes is rebuilt on top of it, and one that
then conflicts or fails leaves the queue for its author to repair.

It does not judge the approval itself or a free-text hold; the reviewer checks those before
running it. The discussion read is not atomic with enqueue and does not inspect linked issues. Its
retarget check (a base change
newer than the head's commit date when current `main` is not already an ancestor of the head) only
catches the common mistake of queueing a stacked PR before it merges `main`;
`scripts/check_restack.py` is what verifies a restacked head.

It also refuses to requeue a head whose latest merge-queue removal event has reason `failed_checks`
when no new commit or force-push has reached the PR head since that ejection (#23188), unless
`--after-ejection REASON` is explicitly passed for an unrelated queue failure (which prints REASON).

Exit status: 0 when the PR is queued (or already was), 1 when it is refused or the check is still
running, 2 on a `gh` error. Requires an authenticated `gh` with write access to the repository.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
import contextlib
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import NamedTuple
from urllib.parse import quote

if __name__ == "__main__":
    sys.modules.setdefault("queue_pr", sys.modules[__name__])

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)
import gh_records  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
REPO = "cslib-community/cslib-frontier"
# The checks the `main` ruleset requires (Settings → Rules → main), each with the GitHub App that
# must report it (15368 is GitHub Actions), as the ruleset pins them; keep in sync with it.
REQUIRED_CHECKS = {"ci-checks": 15368}
# Completed conclusions that block enqueueing on any non-required check's latest attempt.
# `SKIPPED`, `NEUTRAL`, `CANCELLED` and `STALE` are ignored; running non-required checks are not waited on.
FAILED_CONCLUSIONS = frozenset({"FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED"})
POLL_SECONDS = 30
# GitHub computes mergeability lazily, so the first query can return UNKNOWN; re-ask this often.
MERGEABLE_RETRIES, MERGEABLE_SECONDS = 10, 3
# Rough merge-queue timing for the printed estimate: a successful group build takes about this many
# minutes, and the ruleset builds this many groups at once (keep in sync with it).
GROUP_BUILD_MINUTES, CONCURRENT_GROUP_BUILDS = 14, 8
# A PR that adds a high-fan-in hub's rebuild cone to the queue waits while more entries than this
# are ahead (every later group build pays for that cone until the PR lands), unless `--allow-hub`.
HUB_PACING_DEPTH = 6

QUERY = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    mergeQueue { entries { totalCount } }
    pullRequest(number: $number) {
      id state isDraft baseRefName baseRefOid headRefOid mergeable
      mergeQueueEntry { position state }
      timelineItems(last: 1, itemTypes: [BASE_REF_CHANGED_EVENT,
                                         AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT]) {
        nodes {
          ... on BaseRefChangedEvent { createdAt }
          ... on AutomaticBaseChangeSucceededEvent { createdAt }
        }
      }
      mergeQueueRemovals: timelineItems(last: 1, itemTypes: [REMOVED_FROM_MERGE_QUEUE_EVENT]) {
        nodes {
          ... on RemovedFromMergeQueueEvent { createdAt reason }
        }
      }
      headForcePushes: timelineItems(last: 1, itemTypes: [HEAD_REF_FORCE_PUSHED_EVENT]) {
        nodes {
          ... on HeadRefForcePushedEvent { createdAt afterCommit { oid } }
        }
      }
      commits(last: 1) { nodes { commit { id oid committedDate pushedDate
        statusCheckRollup { contexts(first: 100) {
          nodes {
            ... on CheckRun { name status conclusion startedAt checkSuite { app { databaseId } } }
          }
          pageInfo { endCursor hasNextPage }
        } } } } }
    }
  }
}"""

CONTEXTS_QUERY = """
query($id: ID!, $after: String!) {
  node(id: $id) {
    ... on Commit { oid
      statusCheckRollup { contexts(first: 100, after: $after) {
        nodes {
          ... on CheckRun { name status conclusion startedAt checkSuite { app { databaseId } } }
        }
        pageInfo { endCursor hasNextPage }
      } }
    }
  }
}"""

PAGE_INFO = "pageInfo { endCursor hasNextPage }"
COMMENT_FIELDS = "id body updatedAt"
INLINE_FIELDS = f"{COMMENT_FIELDS} state"
REVIEW_FIELDS = f"{COMMENT_FIELDS} state submittedAt"
THREAD_FIELDS = (f"id isResolved comments(first: 100) {{ nodes {{ {INLINE_FIELDS} }} "
                 f"{PAGE_INFO} }}")
DISCUSSION_QUERY = f"""
query($id: ID!) {{
  node(id: $id) {{
    ... on PullRequest {{ id body
      comments(first: 100) {{ nodes {{ {COMMENT_FIELDS} }} {PAGE_INFO} }}
      reviews(first: 100) {{ nodes {{ {REVIEW_FIELDS} }} {PAGE_INFO} }}
      reviewThreads(first: 100) {{ nodes {{ {THREAD_FIELDS} }} {PAGE_INFO} }}
    }}
  }}
}}"""

ENQUEUE = """
mutation($id: ID!, $sha: GitObjectID!) {
  enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $sha}) {
    mergeQueueEntry { position state }
  }
}"""
ENQUEUE_JUMP = ENQUEUE.replace("expectedHeadOid: $sha", "expectedHeadOid: $sha, jump: true")
STACKED_ENQUEUE_RE = re.compile(
    r"part of a stack.*asynchronous merge rest api|asynchronous merge rest api.*part of a stack",
    re.IGNORECASE,
)
ASYNC_MERGE_POLL_ATTEMPTS = 5
ASYNC_MERGE_POLL_SECONDS = 2.0


class GhError(Exception):
    pass


def gh_rest_json(method: str, endpoint: str, **fields: str) -> dict:
    command = [
        "gh", "api", "--method", method, endpoint,
        "-H", "Accept: application/vnd.github+json",
    ]
    for key, value in fields.items():
        command += ["-f", f"{key}={value}"]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        data = json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error
    if not isinstance(data, dict):
        raise GhError("GitHub returned no REST response object")
    return data


def _valid_queue_position(value: object) -> int | None:
    if isinstance(value, int) and not isinstance(value, bool) and value > 0:
        return value
    return None


def _extract_async_queue_entry(resp: dict) -> dict:
    details = resp.get("details") if isinstance(resp.get("details"), dict) else {}
    pos = _valid_queue_position(details.get("position"))
    if pos is None:
        pos = _valid_queue_position(resp.get("position"))
    entry: dict[str, object] = {"state": "QUEUED", "via": "merge-async"}
    if pos is not None:
        entry["position"] = pos
    return entry


def _extract_refreshed_queue_entry(refreshed: object, sha: str) -> dict | None:
    """Confirm a refreshed GraphQL PR payload is OPEN at exact `sha` with a valid queue position."""
    if not isinstance(refreshed, dict):
        return None
    if refreshed.get("state") != "OPEN" or refreshed.get("headRefOid") != sha:
        return None
    mq_entry = refreshed.get("mergeQueueEntry")
    if not isinstance(mq_entry, dict):
        return None
    pos = _valid_queue_position(mq_entry.get("position"))
    if pos is None:
        return None
    return {
        "position": pos,
        "state": mq_entry.get("state") or "QUEUED",
        "via": "merge-async",
    }


def enqueue_stacked_async(
    owner: str,
    name: str,
    number: int,
    sha: str,
    *,
    base_ref: str,
    jump: bool = False,
) -> dict:
    """Enqueue a base-`main` PR that belongs to a native GitHub stack via `PUT .../merge-async`.

    Refuses `--jump` (unsupported by `merge-async`) and non-`main` bases (where `merge-async`
    would also enqueue downstack PRs), pins `sha` and `merge_action=merge_queue` (never passing
    direct-merge fields), and fails closed on `merged`, `failed`, or unconfirmed `pending`.
    """
    if jump:
        raise GhError(
            f"#{number} is part of a stack and `--jump` is not supported via the asynchronous "
            "merge REST API; detach the PR from its stack or wait for the freeze to end."
        )
    if base_ref != "main":
        raise GhError(
            f"#{number} targets `{base_ref}`, not `main`; refusing the asynchronous merge REST "
            "API because it enqueues downstack pull requests together. Detach the PR from its "
            "GitHub stack, retarget it to `main` with `Depends-on:`, and rerun."
        )
    endpoint = f"repos/{owner}/{name}/pulls/{number}/merge-async"
    resp = gh_rest_json("PUT", endpoint, sha=sha, merge_action="merge_queue")

    def interpret(payload: dict, *, allow_statusless_uuid: bool = False) -> tuple[str, dict | None, str]:
        status = str(payload.get("status") or "").strip().lower()
        details = payload.get("details") if isinstance(payload.get("details"), dict) else {}
        uuid = str(details.get("uuid") or payload.get("uuid") or "").strip()
        msg = str(details.get("message") or payload.get("message") or "").strip()
        if status == "merged" or payload.get("merged") is True:
            raise GhError(
                f"#{number} returned status `merged` from merge-async instead of `enqueued`; "
                "direct merge bypasses the merge queue."
            )
        if status == "enqueued":
            return "enqueued", _extract_async_queue_entry(payload), uuid
        if status == "pending" or (allow_statusless_uuid and not status and uuid):
            return "pending", None, uuid
        raise GhError(
            f"#{number} merge-async returned status `{status or 'unknown'}`"
            + (f": {msg}" if msg else "")
        )

    state, entry, uuid = interpret(resp, allow_statusless_uuid=True)
    if state == "pending" and uuid:
        poll_path = f"{endpoint}/{quote(uuid, safe='')}"
        for _ in range(ASYNC_MERGE_POLL_ATTEMPTS):
            time.sleep(ASYNC_MERGE_POLL_SECONDS)
            poll_resp = gh_rest_json("GET", poll_path)
            state, entry, _ = interpret(poll_resp, allow_statusless_uuid=False)
            if state == "enqueued":
                break
    if state == "enqueued" and entry is not None:
        if "position" not in entry:
            try:
                confirmed = _extract_refreshed_queue_entry(fetch_pr(owner, name, number), sha)
                if confirmed is not None:
                    entry["position"] = confirmed["position"]
            except GhError:
                pass
        return entry
    if state == "pending":
        try:
            confirmed = _extract_refreshed_queue_entry(fetch_pr(owner, name, number), sha)
            if confirmed is not None:
                return confirmed
        except GhError:
            pass
        raise GhError(
            f"#{number} asynchronous merge-queue request is still pending"
            + (f" (uuid={uuid})" if uuid else "")
            + "; recheck queue status before assuming it landed."
        )
    raise GhError(f"#{number} merge-async did not confirm a queue entry")


def gh_graphql(query: str, **variables: str | int) -> dict:
    command = ["gh", "api", "graphql", "-f", f"query={query}"]
    for key, value in variables.items():
        command += ["-F" if isinstance(value, int) else "-f", f"{key}={value}"]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        data = json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error
    if not isinstance(data, dict):
        raise GhError("GitHub returned no GraphQL response object")
    if data.get("errors"):
        raise GhError("; ".join(error.get("message", str(error)) for error in data["errors"]))
    if not isinstance(data.get("data"), dict):
        raise GhError("GitHub returned no GraphQL data")
    return data["data"]


def is_ancestor(owner: str, name: str, base: str, head: str) -> bool:
    """Return True when GitHub reports `base` is an ancestor of `head` (fail-closed on error)."""
    if base == head:
        return True
    result = subprocess.run(
        ["gh", "api", f"repos/{owner}/{name}/compare/{base}...{head}"],
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        return False
    try:
        data = json.loads(result.stdout)
    except ValueError:
        return False
    return (
        isinstance(data, dict)
        and data.get("status") in {"ahead", "identical"}
        and data.get("behind_by") == 0
        and isinstance(data.get("merge_base_commit"), dict)
        and data["merge_base_commit"].get("sha") == base
    )


def fetch_pr(owner: str, name: str, number: int) -> dict:
    """Read the PR and every check page, pinned to its initial commit's node ID and OID.

    Querying `commits(last: 1)` again during pagination could mix two heads after a push. The
    immutable commit node keeps these pages together; enqueue's `expectedHeadOid` still rejects
    a push after this read. Null or incomplete later pages must never make an old success usable.
    """
    repository = gh_graphql(QUERY, owner=owner, name=name, number=number).get("repository")
    pr = (repository or {}).get("pullRequest")
    if not isinstance(pr, dict):
        raise GhError(f"no pull request #{number} in {owner}/{name}")
    depth = (((repository.get("mergeQueue") or {}).get("entries")) or {}).get("totalCount")
    if isinstance(depth, int) and not isinstance(depth, bool) and depth >= 0:
        pr["queueDepth"] = depth  # only for the printed estimate; the prefix check rereads the queue
    commits = (pr.get("commits") or {}).get("nodes")
    if not isinstance(commits, list):
        raise GhError("GitHub returned no commit list for the pull request")
    if not commits:
        return pr  # `assess` refuses a PR without a latest commit.
    commit = (commits[0] or {}).get("commit")
    if not isinstance(commit, dict) or not commit.get("id") or not commit.get("oid"):
        raise GhError("GitHub returned no latest commit identity")
    retargets = [
        e["createdAt"] for e in ((pr.get("timelineItems") or {}).get("nodes") or [])
        if isinstance(e, dict) and isinstance(e.get("createdAt"), str) and e["createdAt"]
    ]
    committed = commit.get("committedDate")
    base_oid = pr.get("baseRefOid")
    if (pr.get("state") == "OPEN"
            and not pr.get("mergeQueueEntry")
            and pr.get("baseRefName") == "main"
            and isinstance(committed, str) and committed
            and retargets and retargets[-1] > committed
            and isinstance(base_oid, str) and re.fullmatch(r"[0-9a-f]{40}", base_oid)
            and isinstance(commit["oid"], str) and re.fullmatch(r"[0-9a-f]{40}", commit["oid"])):
        pr["baseIsAncestor"] = is_ancestor(owner, name, base_oid, commit["oid"])
    if commit.get("statusCheckRollup") is None:
        return pr  # No checks have been reported yet.
    page, contexts, seen = commit, [], set()
    while True:
        connection = (page.get("statusCheckRollup") or {}).get("contexts")
        nodes = (connection or {}).get("nodes")
        info = (connection or {}).get("pageInfo")
        if (not isinstance(nodes, list) or any(not isinstance(node, dict) for node in nodes)
                or not isinstance(info, dict) or not isinstance(info.get("hasNextPage"), bool)):
            raise GhError("GitHub returned an incomplete check-context page")
        contexts.extend(nodes)
        if not info["hasNextPage"]:
            break
        cursor = info.get("endCursor")
        if not isinstance(cursor, str) or not cursor or cursor in seen:
            raise GhError("GitHub returned a missing or repeated check-context cursor")
        seen.add(cursor)
        page = gh_graphql(CONTEXTS_QUERY, id=commit["id"], after=cursor).get("node")
        if not isinstance(page, dict) or page.get("oid") != commit["oid"]:
            raise GhError("GitHub returned no matching commit for the next check-context page")
    commit["statusCheckRollup"]["contexts"] = {"nodes": contexts, "pageInfo": info}
    return pr


def discussion_nodes(owner: dict, kind: str, field: str, fields: str) -> list[dict]:
    """Read every page of one discussion connection, pinned to its owning node ID."""
    page, nodes, cursors, identities = owner, [], set(), set()
    while True:
        connection = page.get(field)
        batch = connection.get("nodes") if isinstance(connection, dict) else None
        info = connection.get("pageInfo") if isinstance(connection, dict) else None
        if (not isinstance(batch, list) or any(not isinstance(n, dict) for n in batch)
                or not isinstance(info, dict) or not isinstance(info.get("hasNextPage"), bool)):
            raise GhError(f"GitHub returned an incomplete discussion {field} page")
        for node in batch:
            identity = node.get("id")
            if not isinstance(identity, str) or not identity or identity in identities:
                raise GhError(f"GitHub returned a missing or repeated discussion {field} ID")
            identities.add(identity)
        nodes.extend(batch)
        if not info["hasNextPage"]:
            return nodes
        cursor = info.get("endCursor")
        if not isinstance(cursor, str) or not cursor or cursor in cursors:
            raise GhError(f"GitHub returned a missing or repeated discussion {field} cursor")
        cursors.add(cursor)
        query = f"""
query($id: ID!, $after: String!) {{
  node(id: $id) {{
    ... on {kind} {{ id
      {field}(first: 100, after: $after) {{ nodes {{ {fields} }} {PAGE_INFO} }}
    }}
  }}
}}"""
        page = gh_graphql(query, id=owner["id"], after=cursor).get("node")
        if not isinstance(page, dict) or page.get("id") != owner["id"]:
            raise GhError(f"GitHub returned no matching node for discussion {field} pagination")


def discussion_text(node: dict) -> tuple[str, str, str]:
    """Keep exact text as well as its edit time, including edits within the same second."""
    if (not isinstance(node.get("body"), str) or not isinstance(node.get("updatedAt"), str)
            or not node["updatedAt"]):
        raise GhError("GitHub returned incomplete discussion text")
    return node["id"], node["body"], node["updatedAt"]


def fetch_discussion(pr_id: str) -> tuple:
    """Snapshot visible discussion, without interpreting approvals or hold prose.

    Use explicit reviewThreads: timelineItems does not reliably return inline threads. Read
    all comments, not just the newest, so edits/deletions of older holds are observable. Draft
    reviews and unpublished inline comments do not change the submitted discussion. GitHub has
    no expected-discussion lease; this read and the enqueue mutation still have a bounded race.
    """
    pr = gh_graphql(DISCUSSION_QUERY, id=pr_id).get("node")
    if not isinstance(pr, dict) or pr.get("id") != pr_id or not isinstance(pr.get("body"), str):
        raise GhError("GitHub returned no matching pull request discussion")
    comments = [discussion_text(c) for c in discussion_nodes(
        pr, "PullRequest", "comments", COMMENT_FIELDS)]
    reviews = []
    for review in discussion_nodes(pr, "PullRequest", "reviews", REVIEW_FIELDS):
        text = discussion_text(review)
        state, submitted = review.get("state"), review.get("submittedAt")
        if (not isinstance(state, str)
                or state not in {"PENDING", "APPROVED", "CHANGES_REQUESTED", "COMMENTED",
                                 "DISMISSED"}):
            raise GhError("GitHub returned an incomplete discussion review state")
        if state != "PENDING":
            if not isinstance(submitted, str) or not submitted:
                raise GhError("GitHub returned no submitted discussion review time")
            reviews.append((*text, state, submitted))
    threads = []
    for thread in discussion_nodes(pr, "PullRequest", "reviewThreads", THREAD_FIELDS):
        if not isinstance(thread.get("isResolved"), bool):
            raise GhError("GitHub returned an incomplete discussion thread state")
        inline = []
        for comment in discussion_nodes(
                thread, "PullRequestReviewThread", "comments", INLINE_FIELDS):
            text = discussion_text(comment)
            if comment.get("state") not in ("PENDING", "SUBMITTED"):
                raise GhError("GitHub returned an incomplete inline discussion comment state")
            if comment["state"] == "SUBMITTED":
                inline.append(text)
        if inline:
            threads.append((thread["id"], thread["isResolved"], tuple(sorted(inline))))
    return pr["body"], tuple(sorted(comments)), tuple(sorted(reviews)), tuple(sorted(threads))


def _latest_check_runs(pr: dict, *, completed_only: bool = False) -> dict[tuple[str, int | None], dict]:
    """Latest `CheckRun` per `(name, app_id)` on the PR's latest commit.

    With `completed_only=False`, missing `startedAt` sorts newest via `"~"` so an unstarted rerun
    marks a required check pending. With `completed_only=True`, in-flight runs are ignored so they
    cannot mask an older completed failure, and missing `startedAt` sorts before real timestamps
    via `""` (breaking ties by list index).
    """
    commits = pr["commits"]["nodes"]
    rollup = commits[0]["commit"].get("statusCheckRollup") if commits else None
    contexts = rollup["contexts"]["nodes"] if rollup else []
    grouped: dict[tuple[str, int | None], list[tuple[int, dict]]] = {}
    for index, context in enumerate(contexts):
        name = context.get("name")
        if not isinstance(name, str) or not name:
            continue
        if completed_only and context.get("status") != "COMPLETED":
            continue
        app = ((context.get("checkSuite") or {}).get("app") or {}).get("databaseId")
        grouped.setdefault((name, app), []).append((index, context))
    if completed_only:
        return {
            key: max(runs, key=lambda item: (item[1].get("startedAt") or "", item[0]))[1]
            for key, runs in grouped.items()
        }
    return {
        key: max(runs, key=lambda item: item[1].get("startedAt") or "~")[1]
        for key, runs in grouped.items()
    }


def check_state(pr: dict) -> tuple[str, list[str]]:
    """Combined state of the required checks on the PR's latest commit, with failing names.

    Only check runs from the app the ruleset names count, and, like branch protection, only the
    most recent run of each check (an earlier run of the same commit may have been cancelled or
    failed). `success` when every required check's latest run succeeded, `pending` while one is
    missing or running, `failure` otherwise.
    """
    latest_runs = _latest_check_runs(pr)
    pending, failed = False, []
    for key in REQUIRED_CHECKS.items():
        latest = latest_runs.get(key)
        if latest is None:
            pending = True
            continue
        if latest.get("status") != "COMPLETED":
            pending = True
        elif latest.get("conclusion") != "SUCCESS":
            failed.append(key[0])
    if failed:
        return "failure", failed
    return ("pending" if pending else "success"), []


def failed_other_checks(pr: dict) -> list[str]:
    """Sorted names of non-required check runs whose latest completed attempt failed."""
    required = set(REQUIRED_CHECKS.items())
    return sorted({
        name for (name, app), latest in _latest_check_runs(pr, completed_only=True).items()
        if (name, app) not in required and latest.get("conclusion") in FAILED_CONCLUSIONS
    })


def failed_checks_ejection(pr: dict, sha: str) -> str | None:
    """Return the ISO timestamp if the latest merge-queue removal was `failed_checks` and no new
    commit or force-push has reached the PR head since then; otherwise None."""
    removals = ((pr.get("mergeQueueRemovals") or {}).get("nodes")) or []
    if not removals or not isinstance(removals[-1], dict):
        return None
    latest = removals[-1]
    reason = str(latest.get("reason") or "").strip().lower()
    ejected_at = latest.get("createdAt")
    if reason != "failed_checks" or not isinstance(ejected_at, str) or not ejected_at:
        return None
    commits = ((pr.get("commits") or {}).get("nodes")) or []
    commit = (commits[0] or {}).get("commit") if commits and isinstance(commits[0], dict) else {}
    if isinstance(commit, dict):
        committed = commit.get("committedDate")
        if isinstance(committed, str) and committed > ejected_at:
            return None
        pushed = commit.get("pushedDate")
        if isinstance(pushed, str) and pushed > ejected_at:
            return None
    force_pushes = ((pr.get("headForcePushes") or {}).get("nodes")) or []
    if force_pushes and isinstance(force_pushes[-1], dict):
        fp = force_pushes[-1]
        fp_at = fp.get("createdAt")
        fp_oid = ((fp.get("afterCommit") or {}).get("oid")) if isinstance(fp.get("afterCommit"), dict) else None
        if isinstance(fp_at, str) and fp_at > ejected_at and isinstance(fp_oid, str) and fp_oid == sha:
            return None
    return ejected_at


def assess(pr: dict, sha: str, *, after_ejection: str | None = None) -> tuple[str, list[str]]:
    """`queued`, `ready`, `pending` or `refused`, with reasons for a refusal or wait."""
    if pr["state"] != "OPEN":
        return "refused", [f"the pull request is {pr['state'].lower()}"]
    if pr["headRefOid"] != sha:
        return "refused", [f"its head is {pr['headRefOid']}, not the approved {sha}; "
                           "review the new head (or run scripts/check_restack.py) first"]
    if pr.get("mergeQueueEntry"):
        return "queued", []
    commits = pr["commits"]["nodes"]
    if not commits or commits[0]["commit"]["oid"] != sha:
        return "refused", ["GitHub's latest commit for it is not the approved head; retry shortly"]
    reasons = []
    if after_ejection is None and (ejected_at := failed_checks_ejection(pr, sha)) is not None:
        reasons.append(
            f"the merge queue ejected this head for failing checks at {ejected_at} and no new "
            "commit has reached the PR since then; merge `main` or fix the head and wait for "
            "green checks (or pass `--after-ejection REASON` if the ejection was an unrelated "
            "queue failure)"
        )
    retargets = [e["createdAt"] for e in pr["timelineItems"]["nodes"] if e.get("createdAt")]
    if (retargets and retargets[-1] > commits[0]["commit"]["committedDate"]
            and not pr.get("baseIsAncestor")):
        reasons.append("its base changed after the approved head was committed (a stacked PR "
                       "retargeted when its lower PR landed); merge `main` into it, run "
                       "scripts/check_restack.py, and queue the new head")
    if pr["isDraft"]:
        reasons.append("it is a draft")
    if pr["baseRefName"] != "main":
        reasons.append(f"it is based on `{pr['baseRefName']}`, not `main`; queue it once the "
                       "lower PR lands and GitHub retargets it")
    if pr["mergeable"] == "CONFLICTING":
        reasons.append("it conflicts with `main`; merge `main` into it first")
    state, failed = check_state(pr)
    if state == "failure":
        reasons.append(f"required checks failed at the approved head: {', '.join(failed)}")
    if other_failed := failed_other_checks(pr):
        reasons.append(f"other checks failed at the approved head: {', '.join(other_failed)}")
    if reasons:
        return "refused", reasons
    waiting = []
    if pr["mergeable"] != "MERGEABLE":
        waiting.append("GitHub has not yet determined whether it merges cleanly")
    if state == "pending":
        waiting.append("required checks are still running at the approved head")
    return ("pending", waiting) if waiting else ("ready", [])


def queue_estimate(pr: dict, number: int) -> str | None:
    """The queue depth ahead of the PR and a rough time to land, if no group build fails."""
    entry = pr.get("mergeQueueEntry")
    if isinstance(entry, dict) and isinstance(entry.get("position"), int):
        ahead = entry["position"] - 1
    elif isinstance(pr.get("queueDepth"), int):
        ahead = pr["queueDepth"]  # a new entry joins the end of the queue
    else:
        return None
    minutes = round(ahead * GROUP_BUILD_MINUTES / CONCURRENT_GROUP_BUILDS) + GROUP_BUILD_MINUTES
    return (f"Merge queue: {ahead} {'entry' if ahead == 1 else 'entries'} ahead of #{number}; "
            f"roughly {minutes} min to land ({ahead} x {GROUP_BUILD_MINUTES} min / "
            f"{CONCURRENT_GROUP_BUILDS} concurrent group builds, then its own build) if no group "
            "build fails.")


# Review records (see the module docstring): whole lines of a PR comment or review body, outside
# fenced code blocks. Matching is case-sensitive; leading whitespace and a leading `**` are
# tolerated.
RECORD_TIME = gh_records.RECORD_TIME
HOLD_LINE = re.compile(rf"HOLD owner=(\S+) until=({RECORD_TIME}) reason=(.*)")
RELEASE_LINE = re.compile(r"HOLD-RELEASED by=(\S+) reason=(.*)")
CLAIM_LINE = re.compile(rf"CLAIM review head=([0-9a-f]{{40}}) by=(\S+) until=({RECORD_TIME})"
                        r"(?:\*\*)?")
CLAIM_RELEASE_LINE = re.compile(r"CLAIM-RELEASED head=([0-9a-f]{40}) by=(\S+) reason=(.*)")
VERDICT_LINE = gh_records.VERDICT
CLAIM_LEASE = gh_records.CLAIM_LEASE  # the longest lease a claim line can hold
RECORD_LINES = (("HOLD", HOLD_LINE), ("HOLD-RELEASED", RELEASE_LINE), ("CLAIM", CLAIM_LINE),
                ("CLAIM-RELEASED", CLAIM_RELEASE_LINE))
# `owner=maintainer` names the repository maintainers (`MAINTAINERS`), and so does any
# maintainer's GitHub login. Either word releases their hold, but only in a post from a
# maintainer's own account: any account can type the word.
MAINTAINERS = gh_records.MAINTAINERS
MAINTAINER_LOGIN = gh_records.MAINTAINER
MAINTAINER_IDS = frozenset({"maintainer", *MAINTAINERS})
# Repo-installed review GitHub Apps whose CLAIM/HOLD/verdict records count
# on cslib-community/cslib-frontier (shared with `scripts/gh_records.py`).
TRUSTED_REVIEWER_BOTS = gh_records.TRUSTED_REVIEWER_BOTS
# GitHub's base roles for an account on a repository (it reports `maintain` as `write` and
# `triage` as `read`), and those that can push.
PERMISSIONS = frozenset({"admin", "write", "read", "none"})
WRITE_PERMISSIONS = frozenset({"admin", "write"})
IGNORED_SHOWN = 10  # how many ignored records the advisory prints, newest last
# Free-text hold matcher: catch explicit legacy/informal hold, wait, and do-not-merge directives
# while avoiding the ordinary mathematical verb "hold"/"holds"/"holding" and non-queue prose.
_QUEUE_VERB = r"(?:en)?queu(?:e|e?ing)"
_MERGE_VERB = r"(?:auto[- ]?|squash[- ]?(?:and[- ]?)?)?merg(?:e|ing)"
_ACTION_VERB = rf"(?:{_MERGE_VERB}|{_QUEUE_VERB}|land(?:ing)?)"
_PR_REF = r"(?:[Pp][Rr]\s+)?#\d+"
_NAMED_PR = r"(?:(?:the|an?)\s+)?(?:lower|other|upstream|dependency)\s+PR\b"
_INLINE_CHECK_NAME = r"(?:[A-Za-z][A-Za-z0-9]*-)+checks?"
_INLINE_HOLD_TARGET = re.compile(
    rf"(?:{_INLINE_CHECK_NAME}|{_PR_REF}|@[A-Za-z0-9_.-]+(?:\[bot\])?|CI)"
)
_CHECK_TARGET = (
    rf"(?:CI\b|{_INLINE_CHECK_NAME}\b|"
    r"(?:(?:the|an?)\s+)?(?:primary[- ]?)?source\s+checks?\b|"
    r"(?:(?:the|an?)\s+)?clean\s+run\b|"
    r"(?:the|an?)\s+checks?\b|checks\b)"
)
_REVIEW_OR_ACTOR = (
    r"(?:@[A-Za-z0-9_.-]+(?:\[bot\])?|"
    r"(?:(?:the|an?)\s+)?(?:(?:human|further|maintainer|second)\s+)?review\b|"
    r"my\s+review\b|"
    r"(?:(?:the|an?)\s+)?(?:maintainer|author|approval|sign[- ]?off|restack|confirmation)\b|"
    r"(?:(?:the|an?)\s+)?fix(?:es)?\b)"
)
_UNTIL_TARGET = (
    rf"(?:{_PR_REF}\b|{_NAMED_PR}|{_CHECK_TARGET}|{_REVIEW_OR_ACTOR}|"
    r"human\b|merg|(?:en)?queu|land|tomorrow\b|next\b|further\b)"
)
_LIST_BULLET_PREFIX = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+")
_EMPHASIS_STAR = re.compile(r"\*+")
_EMPHASIS_UNDER = re.compile(r"_+")
_EMPHASIS_UNDER_OPEN_LEFT = frozenset(" \t\r\n([{\"'“‘")
_EMPHASIS_UNDER_CLOSE_RIGHT = frozenset(" \t\r\n)]}\"'”’.,:;!?—–-")
LEGACY_HOLD_PATTERNS = (
    # Uppercase HOLD marker (excluding HOLD-RELEASED), e.g. malformed `HOLD owner=...` or `HOLD: ...`.
    re.compile(r"\bHOLD\b(?!-RELEASED\b)"),
    # Explicit hold nouns/states (`on hold`, `put/place/keep/leave/add/... a hold`).
    re.compile(
        r"\bon\s+hold\b"
        r"|\b(?:puts?|putting|plac(?:es?|ed|ing)|keeps?|kept|keeping|leav(?:es?|ing)|left|"
        r"add(?:s|ed|ing)?|is|are|was|were|has|have|had)\s+a\s+hold\b",
        re.IGNORECASE,
    ),
    # Direct negative or deferring merge/queue/land directives.
    re.compile(
        r"\b(?:do\s+not|don['’]t|should\s+not|shouldn['’]t|must\s+not|mustn['’]t|never|avoid|"
        r"pause|delay|defer)\s+(?:yet\s+)?"
        rf"(?:let\s+(?:this|it|the\s+(?:PR|pull\s+request))\s+)?{_ACTION_VERB}\b",
        re.IGNORECASE,
    ),
    # `hold`/`holding`/`held` with explicit PR/merge/queue/deferral context (excludes bare verbs,
    # `hold on`, capacity phrases like `disk space to hold`, and `Holding your PR's naming to ...`).
    re.compile(
        r"(?:^\s*|(?<=[.!?;:])\s*)(?:please\s+)?hold(?:\s*[:—–]|\s+--?(?=\s|$))"
        r"|\b(?:hold(?:ing)?|held)\s+(?:off|back)\b"
        r"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|the)\s+(?:PR|pull\s+request)|PR(?:\s+#\d+)?)"
        r"(?!['’]s\b)\b"
        rf"|\b(?:hold(?:ing)?|held)\s+(?:the\s+)?(?:{_ACTION_VERB}|queue)\b"
        rf"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?from\s+"
        rf"(?:{_ACTION_VERB}|the\s+queue)\b"
        rf"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?before\s+{_ACTION_VERB}\b"
        r"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?pending\b"
        rf"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?until\s+{_UNTIL_TARGET}"
        r"|(?:^\s*|(?<=[.!?;:])\s*)(?:please\s+)?hold(?:ing)?\s+(?:(?:this|that|it)\s+)?until\b"
        r"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?for\s+"
        rf"(?:{_PR_REF}\b|{_NAMED_PR}|{_CHECK_TARGET}|{_REVIEW_OR_ACTOR}|now\b)"
        r"|\b(?:hold(?:ing)?|held)\s+(?:(?:this|that|it)\s+)?on\s+"
        rf"(?:{_ACTION_VERB}\b|queue\b|{_PR_REF}\b|{_NAMED_PR}|{_CHECK_TARGET}|{_REVIEW_OR_ACTOR})"
        r"|(?:^\s*|(?<=[.!?;:])\s*)please\s+hold(?:\s+(?:this|that|it))?"
        r"(?=[.,!?;:\s]*$|\s+(?:until|pending|before|for|on|unless)\b)"
        r"|^\s*hold\s+(?:this|that)(?:\s+(?:PR|pull\s+request))?[.,!?\s]*$",
        re.IGNORECASE,
    ),
    # `wait`/`waiting`/`awaiting` with merge/queue/PR/CI/review context, plus human-review gates.
    re.compile(
        rf"\bwait(?:s|ing)?\s+to\s+{_ACTION_VERB}\b"
        r"|\b(?:wait(?:s|ing)?|awaiting)\b[^.!?\n]{0,80}\b"
        rf"(?:before\s+{_ACTION_VERB}|to\s+(?:{_ACTION_VERB}|pass))\b"
        r"|\b(?:wait(?:s|ing)?|awaiting)\s+(?:(?:for|on)\s+)?"
        rf"(?:{_PR_REF}\b|{_NAMED_PR}|{_CHECK_TARGET}|{_REVIEW_OR_ACTOR}|"
        rf"(?:the\s+)?queue\b|me\b|{_ACTION_VERB}\b)"
        rf"|\b(?:wait(?:s|ing)?|awaiting)\s+until\s+{_UNTIL_TARGET}"
        r"|(?:^\s*|(?<=[.!?;:])\s*)(?:please\s+)?wait(?:ing)?\s+until\b"
        r"|\bplease\s+wait\b"
        r"|\b(?:needs?|requires?)\s+(?:an?\s+)?human\s+review\b"
        r"|\bhuman\s+review\s+(?:is\s+|was\s+)?(?:required|pending|needed|"
        r"requested\s+(?:before|prior\s+to))\b",
        re.IGNORECASE,
    ),
    # Explicit PR sequencing directives.
    re.compile(
        r"\b(?:only\s+)?(?:merge|(?:en)?queue|land)\s+(?:only\s+)?(?:after|once|when)\s+"
        rf"(?:{_PR_REF}\b|{_NAMED_PR})",
        re.IGNORECASE,
    ),
)
_HOLD_CLAUSE_BREAK = re.compile(r"[.;!?—–()]|\b(?:but|however|though|although|yet)\b",
                                re.IGNORECASE)
_NEGATED_HOLD_PREFIX = re.compile(
    r"(?:^|[\s,(])(?:no\s+longer|no\s+need\s+to|need\s+not|no(?:t\s+a)?\s+reason\s+to|"
    r"not|no|never|don['’]t|do\s+not|didn['’]t|did\s+not|doesn['’]t|does\s+not|"
    r"shouldn['’]t|should\s+not|wouldn['’]t|would\s+not|isn['’]t|aren['’]t|wasn['’]t|"
    r"weren['’]t|won['’]t|will\s+not|can['’]t|cannot|thanks\s+for)\s*$",
    re.IGNORECASE,
)
SUPERSEDES_LINE = gh_records.SUPERSEDES_LINE
SUPERSEDES_SEP = gh_records.SUPERSEDES_SEP


class ReviewPost(NamedTuple):
    """A PR comment or submitted review: where it is, when it was posted, its text, and who
    posted it."""
    url: str
    posted: str  # GitHub's `YYYY-MM-DDTHH:MM:SSZ`; equal-width strings sort chronologically
    body: str
    author: str  # the posting account's GitHub login; empty when GitHub names no account
    writer: bool  # write-access account or allowlisted review bot; only then do its records count
    kind: str = "comment"  # "comment" or "review"
    state: str = ""  # lowercased GitHub review state when kind == "review"
    commit: str = ""  # GitHub review commit_id when kind == "review"


def gh_rest_items(endpoint: str) -> list:
    """Every item of a paginated REST list endpoint.

    `gh api --paginate` prints each page's JSON array in turn (`[...][...]`). Its `--slurp`, which
    would join them, needs gh 2.48, newer than some machines that run this script have.
    """
    result = subprocess.run(["gh", "api", "--paginate", endpoint], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    decoder, text, index, pages = json.JSONDecoder(), result.stdout, 0, []
    while True:
        while index < len(text) and text[index].isspace():
            index += 1
        if index == len(text):
            break
        try:
            page, index = decoder.raw_decode(text, index)
        except ValueError as error:
            raise GhError("GitHub returned invalid JSON") from error
        pages.append(page)
    if not pages or any(not isinstance(page, list) for page in pages):
        raise GhError(f"GitHub returned no list for {endpoint}")
    return [item for page in pages for item in page]


def has_write_access(owner: str, name: str, login: str) -> bool:
    """Whether GitHub reports that the account `login` can push to the repository.

    GitHub answers only a caller that has write access itself, which queueing needs anyway. Any
    failure is an error, a 404 included: GitHub answers 404 to a token that may not read the
    permission as well as for a name it does not know, and reading either as "no" would silently
    drop that account's holds and requests for changes. (The posts of a deleted account belong
    to `ghost`, which GitHub answers for like any other account.)
    """
    result = subprocess.run(
        ["gh", "api", f"repos/{owner}/{name}/collaborators/{quote(login, safe='')}/permission"],
        capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"cannot read the repository permission of `{login}`: "
                      f"{result.stderr.strip() or result.stdout.strip()}")
    try:
        data = json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error
    permission = data.get("permission") if isinstance(data, dict) else None
    if permission not in PERMISSIONS:
        raise GhError(f"GitHub returned no repository permission for `{login}`")
    return permission in WRITE_PERMISSIONS


def _trusted_reviewer_bots(owner: str, name: str) -> frozenset[str]:
    """Lowercased logins of allowlisted review bots for `owner/name`."""
    return gh_records.trusted_reviewer_bots(owner, name)


def fetch_review_posts(owner: str, name: str, number: int) -> list[ReviewPost]:
    """The PR's comments and submitted reviews, oldest first, read over REST.

    Each is marked with whether its records count (`ReviewPost.writer`): write access looked up
    once per non-bot account, or membership in `TRUSTED_REVIEWER_BOTS` for `(owner, name)` for
    GitHub Bot accounts (`user["type"] == "Bot"`). Bot accounts always skip the collaborator
    permission endpoint, since bots are not repository collaborators and some (such as `Copilot`)
    answer 404 there.
    """
    found = []
    for kind, endpoint, time_key in (
            ("comment", f"repos/{owner}/{name}/issues/{number}/comments?per_page=100",
             "created_at"),
            ("review", f"repos/{owner}/{name}/pulls/{number}/reviews?per_page=100",
             "submitted_at")):
        for item in gh_rest_items(endpoint):
            if not isinstance(item, dict):
                raise GhError(f"GitHub returned a malformed {kind}")
            state = ""
            commit = ""
            if kind == "review":
                raw_state = item.get("state")
                if raw_state == "PENDING":
                    continue  # an unsubmitted draft review is not visible discussion
                state = raw_state.lower() if isinstance(raw_state, str) else ""
                raw_commit = item.get("commit_id")
                commit = raw_commit if isinstance(raw_commit, str) else ""
            posted, body = item.get(time_key), item.get("body") or ""
            if not isinstance(posted, str) or not re.fullmatch(
                    r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", posted) or not isinstance(body, str):
                raise GhError(f"GitHub returned a {kind} without its time or text")
            user = item.get("user")
            login = user.get("login") if isinstance(user, dict) else None
            is_bot = isinstance(user, dict) and user.get("type") == "Bot"
            found.append((str(item.get("html_url") or f"{kind} {item.get('id')}"), posted, body,
                          login if isinstance(login, str) else "", is_bot, kind, state, commit))
    repo = f"{owner}/{name}"
    writers = {login: has_write_access(owner, name, login)
               for login in sorted({login for _, _, _, login, is_bot, *_ in found
                                    if login and not is_bot})}
    return sorted((ReviewPost(url, posted, body, login,
                              gh_records.is_trusted_reviewer_bot(login, True, repo=repo) if is_bot
                              else writers.get(login, False),
                              kind, state, commit)
                   for url, posted, body, login, is_bot, kind, state, commit in found),
                  key=lambda post: post.posted)


def utc_now() -> datetime.datetime:
    return datetime.datetime.now(datetime.timezone.utc)


def _record_time(value: str) -> datetime.datetime:
    parsed = gh_records.parse_record_time(value)
    if parsed is None:
        raise ValueError(f"invalid record timestamp: {value!r}")
    return parsed


def _posted_time(post: ReviewPost) -> datetime.datetime:
    return datetime.datetime.strptime(post.posted, "%Y-%m-%dT%H:%M:%SZ").replace(
        tzinfo=datetime.timezone.utc)


def _record_line(line: str) -> str:
    line = line.strip()
    return line[2:] if line.startswith("**") else line


def _unfenced_lines(body: str) -> list[str]:
    """The lines of `body` outside CommonMark fenced code blocks, where examples of records are
    quoted (`gh_records.unfenced_lines`)."""
    return [line for _, line in gh_records.unfenced_lines(body)]


def _record(raw: str) -> tuple[str, re.Match[str]] | None:
    """The record that the whole line `raw` of a post is, as `(kind, match)`."""
    line = _record_line(raw)
    for kind, pattern in RECORD_LINES:
        if match := pattern.fullmatch(line):
            if kind == "HOLD" and gh_records.parse_record_time(match[2]) is None:
                return None
            if kind == "CLAIM" and gh_records.parse_record_time(match[3]) is None:
                return None
            return kind, match
    return None


def _hold_expires(owner: str, until: str, post: ReviewPost, *,
                  signoff_eligible: bool = True) -> datetime.datetime:
    """Effective expiry of a `HOLD` line, capping `ci-wait` at 25m and non-maintainer holds at
    2h (`gh_records.hold_expires`)."""
    return gh_records.hold_expires(
        owner, _record_time(until), _posted_time(post),
        author=post.author, signoff_eligible=signoff_eligible,
    )


def _releases(owner: str, by: str, author: str) -> bool:
    """Whether `HOLD-RELEASED by=<by>`, posted from the account `author`, releases the hold of
    `owner`."""
    return gh_records.releases(owner, by, author)


def _strip_inline_code(line: str) -> str:
    """Replace balanced CommonMark inline backtick code spans in `line` in linear time.

    Target-like spans (`ci-checks`, `#123`, `PR #123`, `@handle`, `CI`) are unwrapped with
    surrounding spaces (`" <target> "`) so `Wait for \\`ci-checks\\`` stays detectable without fusing
    neighbors; all other spans become `" \\x00 "` so quoted hold examples and word-fusion
    (e.g. ``on `x` hold``) stay suppressed."""
    runs: list[tuple[int, int]] = []
    by_len: dict[int, list[int]] = {}
    i, n = 0, len(line)
    while i < n:
        pos = line.find("`", i)
        if pos == -1:
            break
        end = pos + 1
        while end < n and line[end] == "`":
            end += 1
        width = end - pos
        by_len.setdefault(width, []).append(len(runs))
        runs.append((pos, width))
        i = end
    if not runs:
        return line
    out: list[str] = []
    cursors: dict[int, int] = {}
    text_pos = 0
    run_idx = 0
    while run_idx < len(runs):
        start, width = runs[run_idx]
        positions = by_len[width]
        cur = cursors.get(width, 0)
        while cur < len(positions) and positions[cur] <= run_idx:
            cur += 1
        cursors[width] = cur
        if cur < len(positions):
            close_idx = positions[cur]
            close_pos, _ = runs[close_idx]
            out.append(line[text_pos:start])
            inner = line[start + width:close_pos].strip()
            out.append(f" {inner} " if _INLINE_HOLD_TARGET.fullmatch(inner) else " \x00 ")
            text_pos = close_pos + width
            run_idx = close_idx + 1
        else:
            run_idx += 1
    out.append(line[text_pos:])
    return "".join(out)


def _strip_emphasis(line: str) -> str:
    """Strip Markdown `*`/`_` emphasis markers around words in linear time without touching
    intraword underscores (e.g. `@user_name`) or whitespace-isolated operators."""
    def strip_stars(text: str) -> str:
        end = len(text)

        def repl(match: re.Match[str]) -> str:
            s, e = match.start(), match.end()
            left = s > 0 and not text[s - 1].isspace()
            right = e < end and not text[e].isspace()
            return "" if (left or right) else match.group(0)

        return _EMPHASIS_STAR.sub(repl, text)

    def strip_unders(text: str) -> str:
        end = len(text)

        def repl(match: re.Match[str]) -> str:
            s, e = match.start(), match.end()
            opening = ((s == 0 or text[s - 1] in _EMPHASIS_UNDER_OPEN_LEFT)
                       and e < end and not text[e].isspace())
            closing = (s > 0 and not text[s - 1].isspace()
                       and (e == end or text[e] in _EMPHASIS_UNDER_CLOSE_RIGHT))
            return "" if (opening or closing) else match.group(0)

        return _EMPHASIS_UNDER.sub(repl, text)

    return strip_unders(strip_stars(line))


def _is_negated_hold_match(text: str, start: int) -> bool:
    """Whether `text[:start]` ends with a negation in the same clause as the match at `start`."""
    window_start = max(0, start - 64)
    clause_start = window_start
    for sep in _HOLD_CLAUSE_BREAK.finditer(text, window_start, start):
        clause_start = sep.end()
    return _NEGATED_HOLD_PREFIX.search(text[clause_start:start]) is not None


def _is_free_text_hold(line: str, *, strip_verdict_prefix: bool = False) -> bool:
    """Whether an unfenced non-record `line` expresses an explicit free-text hold or merge wait."""
    candidate = line
    if strip_verdict_prefix:
        trimmed = candidate.lstrip()
        if verdict := VERDICT_LINE.match(trimmed):
            candidate = trimmed[verdict.end():]
    cleaned = _strip_inline_code(candidate)
    if not cleaned.strip(" \t\x00"):
        return False
    cleaned = _LIST_BULLET_PREFIX.sub("", cleaned, count=1)
    cleaned = _strip_emphasis(cleaned)
    if not cleaned.strip(" \t\x00"):
        return False
    return any(
        not _is_negated_hold_match(cleaned, match.start())
        for pattern in LEGACY_HOLD_PATTERNS
        for match in pattern.finditer(cleaned)
    )


def _excerpt(line: str) -> str:
    return line if len(line) <= 100 else line[:97] + "..."


def _verdict(post: ReviewPost) -> tuple[str, str, str | None] | None:
    """`(verdict, sha prefix, reviewer or None)` when the post records a verdict (skipping
    `DISMISSED` reviews and honoring native `APPROVED` / `CHANGES_REQUESTED` review states)."""
    found = gh_records.verdict_from_fields(
        post.body, kind=post.kind, state=post.state, commit=post.commit, author=post.author,
    )
    if found is None:
        return None
    decision, sha_prefix, reviewer, _ = found
    return decision, sha_prefix, reviewer or None


def _has_reason(text: str) -> bool:
    return any(ch.isalnum() for ch in text)


supersedes = gh_records.supersedes


def review_record_check(posts: list[ReviewPost], sha: str, *, now: datetime.datetime,
                        since: str, reviewer: str | None = None,
                        signoff_eligible: bool = True) -> tuple[list[str], list[str]]:
    """`(refusals, advisories)` from the review records in `posts`, for queueing head `sha`.

    Refuses while a hold is in force (no later `HOLD-RELEASED` by its owner, `until` not passed,
    with 25m cap on `ci-wait` holds and 2h cap on regular non-maintainer holds);
    while another reviewer's claim on `sha` is unexpired (at most `CLAIM_LEASE` after it was
    posted) and that reviewer has posted no verdict at `sha` or `CLAIM-RELEASED` for `sha` since;
    when a `**REQUEST_CHANGES**` or native `CHANGES_REQUESTED` review
    at `sha` is not cleared by a strictly later `**APPROVE**` at `sha` from the same labelled
    reviewer or containing an unfenced `Supersedes:` line naming that reviewer with a non-empty
    reason (or any non-empty `Supersedes: <reason>` when unlabelled); and when a negative
    `SOURCE FAIL` / `SOURCE OBJECTION` / `SOURCE BLOCKED` line at `sha` is not cleared by a
    strictly later `SOURCE PASS` at `sha` (from the same reviewer or with `Supersedes:`) or
    `**APPROVE**` at `sha` with `Supersedes:`. A verdict names its reviewer
    by ` by <id>` on its line or, for ending a claim, anywhere in its post. Free-text holds cannot
    be parsed: posts since the newest approval at `sha` (else since `since`) whose unfenced lines
    outside structured records, verdict headers, and inline code spans use explicit hold, wait, or
    do-not-merge wording are listed as advisories.

    Records and verdicts count only in posts from write-access accounts or allowlisted review bots
    (`ReviewPost.writer`), skipping `DISMISSED` reviews; `ignored_records` lists the others.
    `owner=maintainer` holds count only when posted by a maintainer account and release only from a
    maintainer account; `owner=needs-maintainer-signoff` holds may be posted by any writer for
    #13224 sign-off and release only from a maintainer account. Refuses when the only `**APPROVE**`
    at `sha` is one that does not count.
    """
    def at_head(prefix: str) -> bool:
        return gh_records.sha_matches(prefix, sha)

    verdicts = [(index, post, verdict) for index, post in enumerate(posts)
                if post.writer and (verdict := _verdict(post)) is not None
                and at_head(verdict[1])]
    approvals = [(index, post, verdict[2]) for index, post, verdict in verdicts
                 if verdict[0] == "APPROVE"]
    newest_approval = approvals[-1][0] if approvals else None
    refusals: list[str] = []
    uncounted = [post for post in posts
                 if not post.writer and (verdict := _verdict(post)) is not None
                 and verdict[0] == "APPROVE" and at_head(verdict[1])]
    if uncounted and not approvals and approval_refusal(posts, sha) is not None:
        refusals.append(
            f"the only **APPROVE** at {sha[:12]} is from `{uncounted[-1].author or 'no account'}`, "
            f"an account without write access ({uncounted[-1].url}); an approval counts only "
            "from an account with write access")
    for _, post, (kind, _, req_by) in verdicts:
        if kind != "REQUEST_CHANGES":
            continue
        later = [(app_post, app_by) for _, app_post, app_by in approvals
                 if app_post.posted > post.posted]
        if not later:
            refusals.append(f"a **REQUEST_CHANGES** at {sha[:12]} ({post.url}) is not followed by "
                            "a later **APPROVE** at that head")
        elif not any((req_by is not None and app_by == req_by)
                     or supersedes(app_post.body, req_by)
                     for app_post, app_by in later):
            if req_by is not None:
                refusals.append(
                    f"a **REQUEST_CHANGES** at {sha[:12]} by `{req_by}` ({post.url}) is not "
                    f"cleared by a later **APPROVE** from `{req_by}` or with "
                    f"`Supersedes: {req_by} \u2014 <reason>`")
            else:
                refusals.append(
                    f"an unlabelled **REQUEST_CHANGES** at {sha[:12]} ({post.url}) is not cleared "
                    "by a later **APPROVE** with `Supersedes: <reason>`")

    source_records: list[tuple[ReviewPost, str, str, str]] = []
    holds: list[tuple[tuple[int, int], str, str, str, ReviewPost]] = []
    released_holds: set[tuple[int, int]] = set()
    claims: list[tuple[tuple[int, int], str, str, ReviewPost]] = []
    claim_releases: list[tuple[tuple[int, int], str]] = []
    advisories: list[str] = []
    for index, post in enumerate(posts):
        dismissed_review = post.kind == "review" and post.state.lower() == "dismissed"
        unfenced = _unfenced_lines(post.body)
        has_verdict = _verdict(post) is not None
        saw_non_empty = False
        free_text = []
        for number, raw in enumerate(unfenced):
            stripped = raw.strip()
            is_verdict_line = False
            if stripped and not saw_non_empty:
                saw_non_empty = True
                is_verdict_line = has_verdict
            source_match = None if dismissed_review else gh_records.parse_source_line(raw)
            if source_match is not None:
                if post.writer and at_head(source_match[1]):
                    source_records.append((post, source_match[0], source_match[1], source_match[2]))
                continue
            record = _record(raw)
            if record is None:
                if _is_free_text_hold(raw, strip_verdict_prefix=is_verdict_line):
                    free_text.append(stripped)
                continue
            kind, match = record
            if not post.writer:
                continue
            if kind == "HOLD":
                owner = gh_records.clean_id(match[1])
                if not gh_records.can_post_hold(owner, post.author):
                    continue
                holds.append(((index, number), owner, match[2],
                              gh_records.clean_reason(match[3]), post))
            elif kind == "HOLD-RELEASED":
                rel_by = gh_records.clean_id(match[1])
                rel_reason = gh_records.clean_reason(match[2])
                open_holds = [h for h in holds if h[0] not in released_holds]
                exact_match = any(_releases(h[1], rel_by, post.author) for h in open_holds)
                for h_pos, h_owner, h_until, _, h_post in open_holds:
                    if (_releases(h_owner, rel_by, post.author)
                            or (rel_reason.startswith("expired")
                                and _hold_expires(h_owner, h_until, h_post,
                                                  signoff_eligible=signoff_eligible)
                                <= _posted_time(post))
                            or (not exact_match and bool(rel_by) and bool(rel_reason)
                                and not rel_reason.startswith("expired")
                                and gh_records.is_ci_wait_owner(h_owner))):
                        released_holds.add(h_pos)
            elif match[1] == sha:
                if kind == "CLAIM":
                    claims.append(((index, number), gh_records.clean_id(match[2]), match[3], post))
                else:
                    claim_releases.append(((index, number), gh_records.clean_id(match[2])))
        start = posts[newest_approval].posted if newest_approval is not None else since
        if free_text and post.posted >= start:
            advisories.append(f"{post.url}: {_excerpt(free_text[0])}")

    source_passes = [(sp, rev) for sp, dec, _, rev in source_records if dec == "PASS"]
    for src_post, dec, _, src_by in source_records:
        if dec not in gh_records.NEGATIVE_SOURCE_DECISIONS:
            continue
        req_by = src_by or None
        cleared_pass = any(
            pass_post.posted > src_post.posted and (
                (req_by is not None and pass_by == req_by)
                or supersedes(pass_post.body, req_by)
            )
            for pass_post, pass_by in source_passes
        )
        cleared_approve = any(
            app_post.posted > src_post.posted and supersedes(app_post.body, req_by)
            for _, app_post, _ in approvals
        )
        if not (cleared_pass or cleared_approve):
            if req_by is not None:
                refusals.append(
                    f"a `SOURCE {dec}` at {sha[:12]} by `{req_by}` ({src_post.url}) is not "
                    f"cleared by a later `SOURCE PASS` at that head from `{req_by}` or with "
                    f"`Supersedes: {req_by} \u2014 <reason>`")
            else:
                refusals.append(
                    f"a `SOURCE {dec}` at {sha[:12]} ({src_post.url}) is not cleared by a "
                    "later `SOURCE PASS` or **APPROVE** at that head with "
                    "`Supersedes: <reason>`")

    for position, owner, until, reason, post in holds:
        if position in released_holds:
            continue
        parsed_until = _record_time(until)
        expires = _hold_expires(owner, until, post, signoff_eligible=signoff_eligible)
        if expires > now:
            shown = expires.strftime("%Y-%m-%dT%H:%MZ") if expires < parsed_until else until
            if gh_records.is_ci_wait_owner(owner):
                shown = expires.strftime("%Y-%m-%dT%H:%MZ")
                refusals.append(
                    f"HOLD owner={owner} until={shown} is in force ({post.url}): {reason}; "
                    "any write-access reviewer or coordinator releases it with "
                    "`HOLD-RELEASED by=<id> reason=...` once CI and advisory notices are checked")
            elif gh_records.is_maintainer_signoff_owner(owner):
                refusals.append(
                    f"HOLD owner={owner} until={shown} is in force ({post.url}): {reason}; "
                    f"a maintainer releases it with `HOLD-RELEASED by={owner} reason=...` "
                    "(or `by=maintainer`), posted from a maintainer account")
            else:
                where = (", posted from a maintainer account"
                         if gh_records.is_maintainer_hold_owner(owner) else "")
                refusals.append(
                    f"HOLD owner={owner} until={shown} is in force ({post.url}): {reason}; "
                    f"its owner releases it with `HOLD-RELEASED by={owner} reason=...`"
                    f"{where}")

    for position, by, until, post in claims:
        if by == reviewer:
            continue
        if any(release_by == by and later > position for later, release_by in claim_releases):
            continue
        expires = min(_record_time(until), _posted_time(post) + CLAIM_LEASE)
        if expires <= now:
            continue
        index = position[0]
        mention = re.compile(rf"(?<![\w\[\]-]){re.escape(by)}(?![\w\[\]-])")
        if any(later >= index and (verdict[2] == by if verdict[2] else
                                   bool(mention.search(verdict_post.body)))
               for later, verdict_post, verdict in verdicts):
            continue
        hint = "" if reviewer else " (pass --reviewer ID if the claim is yours)"
        refusals.append(f"`{by}` claims review of {sha[:12]} until "
                        f"{expires.strftime('%Y-%m-%dT%H:%MZ')} with no verdict yet ({post.url}); "
                        f"wait for its verdict, for `CLAIM-RELEASED head={sha} by={by} reason=...`, "
                        f"or for the claim to expire{hint}")
    return refusals, advisories


def ignored_records(posts: list[ReviewPost]) -> list[str]:
    """The verdicts and record lines in posts from accounts without write access, plus unauthorized
    `HOLD owner=maintainer` lines from non-maintainer writers, oldest first.

    `review_record_check` and `read_record` count none of them, so `main` prints them for the
    reader to judge."""
    ignored = []
    for post in posts:
        if post.writer:
            for raw in _unfenced_lines(post.body):
                record = _record(raw)
                if record is not None and record[0] == "HOLD":
                    owner = gh_records.clean_id(record[1][1])
                    if not gh_records.can_post_hold(owner, post.author):
                        ignored.append(
                            f"{post.url} (`{post.author or 'no account'}`): {_excerpt(raw.strip())} "
                            f"(only maintainers may post `HOLD owner={owner}`; "
                            f"use `HOLD owner={gh_records.NEEDS_MAINTAINER_SIGNOFF_OWNER}` for #13224)"
                        )
            continue
        dismissed_review = post.kind == "review" and post.state.lower() == "dismissed"
        lines = [
            raw.strip() for raw in _unfenced_lines(post.body)
            if _record(raw) is not None
            or (not dismissed_review and gh_records.parse_source_line(raw) is not None)
        ]
        if not dismissed_review:
            verdict = gh_records.verdict_from_fields(
                post.body, kind=post.kind, state=post.state, commit=post.commit, author=post.author,
            )
            if verdict is not None:
                if verdict[3]:
                    lines.insert(0, f"a review that {post.state.lower().replace('_', ' ')}")
                else:
                    lines.insert(0, next(line.strip() for line in post.body.splitlines() if line.strip()))
        ignored += [f"{post.url} (`{post.author or 'no account'}`): {_excerpt(line)}"
                    for line in lines]
    return ignored


def _sha_overlap(a: str, b: str) -> bool:
    return gh_records.sha_matches(a, b) or gh_records.sha_matches(b, a)


def _open_source_objection_refusal(
    posts: list[ReviewPost],
    target_head: str,
    current_head: str,
) -> str | None:
    """Return a refusal if `target_head` has a counted negative `SOURCE` verdict not cleared by a
    strictly later `SOURCE PASS` or `Supersedes:` **APPROVE** at `target_head` or `current_head`."""
    all_source: list[tuple[ReviewPost, str, str, str]] = []
    all_approvals: list[tuple[ReviewPost, str, str]] = []
    for post in posts:
        if not post.writer:
            continue
        dismissed_review = post.kind == "review" and post.state.lower() == "dismissed"
        if not dismissed_review:
            if (verdict := _verdict(post)) is not None and verdict[0] == "APPROVE":
                all_approvals.append((post, verdict[1], verdict[2]))
            for raw in _unfenced_lines(post.body):
                if (sm := gh_records.parse_source_line(raw)) is not None:
                    all_source.append((post, sm[0], sm[1], sm[2]))

    def at_target_or_current(s: str) -> bool:
        return _sha_overlap(s, target_head) or _sha_overlap(s, current_head)

    source_passes = [
        (sp, rev) for sp, dec, s_sha, rev in all_source
        if dec == "PASS" and at_target_or_current(s_sha)
    ]
    clear_approvals = [
        ap for ap, a_sha, _ in all_approvals if at_target_or_current(a_sha)
    ]
    for src_post, dec, src_sha, src_by in all_source:
        if dec not in gh_records.NEGATIVE_SOURCE_DECISIONS or not _sha_overlap(src_sha, target_head):
            continue
        req_by = src_by or None
        cleared_pass = any(
            pass_post.posted > src_post.posted and (
                (req_by is not None and pass_by == req_by)
                or supersedes(pass_post.body, req_by)
            )
            for pass_post, pass_by in source_passes
        )
        cleared_approve = any(
            app_post.posted > src_post.posted and supersedes(app_post.body, req_by)
            for app_post in clear_approvals
        )
        if not (cleared_pass or cleared_approve):
            if req_by is not None:
                return (
                    f"a `SOURCE {dec}` at restack ancestor {target_head[:12]} by `{req_by}` "
                    f"({src_post.url}) is not cleared by a later `SOURCE PASS` from `{req_by}` "
                    f"or with `Supersedes: {req_by} \u2014 <reason>`"
                )
            return (
                f"a `SOURCE {dec}` at restack ancestor {target_head[:12]} ({src_post.url}) is not "
                "cleared by a later `SOURCE PASS` or **APPROVE** with `Supersedes: <reason>`"
            )
    return None


def approval_refusal(posts: list[ReviewPost], sha: str) -> str | None:
    """Require at least one counted approval for `sha` (including non-library PRs).

    Accepts a counted `APPROVE` verdict at `sha` (when its `Scope:` is `restack of <old>`, also
    requires `<old>` to lead to a counted approval without an uncleared `REQUEST_CHANGES` or
    negative `SOURCE` verdict), or a counted writer post recording a passing
    `scripts/check_restack.py <old> <sha>` run whose `<old>` has a counted approval without an
    uncleared `REQUEST_CHANGES` or negative `SOURCE` verdict.
    """
    verdicts = [(post, verdict) for post in posts
                if post.writer and (verdict := _verdict(post)) is not None]
    restacks: list[tuple[str, str]] = []
    for post in posts:
        if not post.writer:
            continue
        if post.kind == "review" and post.state.lower() == "dismissed":
            continue
        restacks.extend(gh_records.parse_restack_checks(post.body))

    def sha_overlap(a: str, b: str) -> bool:
        return _sha_overlap(a, b)

    def has_uncleared_rc(head: str) -> bool:
        head_verdicts = [(p, v) for p, v in verdicts if sha_overlap(v[1], head)]
        head_approvals = [(p, v[2]) for p, v in head_verdicts if v[0] == "APPROVE"]
        for p, (kind, _, req_by) in head_verdicts:
            if kind != "REQUEST_CHANGES":
                continue
            later = [(ap, ab) for ap, ab in head_approvals if ap.posted > p.posted]
            if not any((req_by is not None and ab == req_by) or supersedes(ap.body, req_by)
                       for ap, ab in later):
                return True
        return False

    source_block: str | None = None

    def approved_head(head: str, seen: frozenset[str]) -> bool:
        nonlocal source_block
        for post, verdict in reversed(verdicts):
            if verdict[0] != "APPROVE" or not sha_overlap(verdict[1], head):
                continue
            fields = _record_fields(post.body)
            scope = SCOPE_VALUE.fullmatch(fields.get("Scope", ""))
            if scope is not None and scope[1] == "restack of" and scope[2] is not None:
                prev = scope[2]
                if any(sha_overlap(prev, old) for old in seen):
                    continue
                if (src_err := _open_source_objection_refusal(posts, prev, sha)) is not None:
                    source_block = src_err
                    continue
                if approved_head(prev, seen | {prev}) and not has_uncleared_rc(prev):
                    return True
                continue
            return True
        for old_sha, new_sha in reversed(restacks):
            if not sha_overlap(new_sha, head):
                continue
            if any(sha_overlap(old_sha, old) for old in seen):
                continue
            if (src_err := _open_source_objection_refusal(posts, old_sha, sha)) is not None:
                source_block = src_err
                continue
            if approved_head(old_sha, seen | {old_sha}) and not has_uncleared_rc(old_sha):
                return True
        return False

    if approved_head(sha, frozenset({sha})):
        return None
    if source_block is not None:
        return source_block
    return (f"no counted approval at {sha[:12]}; post `**APPROVE** at {sha} by <reviewer-id>` "
            f"(or record a passing `scripts/check_restack.py <approved> {sha}` run after a "
            "mechanical restack)")


# The review record (policy/review.md): labelled lines of a verdict on a library change.
RECORD_LABELS = ("Callers", "Nearest results", "Strength", "Proofs", "Removals")
RECORD_REQUIRED_SINCE = "2026-12-07T00:00:00Z"  # compares as a string with `ReviewPost.posted`
PROOFS_NAMED_SINCE = "2026-12-14T00:00:00Z"
RECORD_LABEL_LINE = re.compile(
    rf"\s*(?:[-*]\s+|\d+\.\s+)?(?:\*\*)?({'|'.join(RECORD_LABELS)}|Scope)"
    r"(?::\*\*|\*\*:|:)(.*)")
SCOPE_VALUE = re.compile(r"whole|(delta from|restack of) `?([0-9a-f]{7,40})`?")
RECORD_SECTION_BREAK = re.compile(r" {0,3}(?:#{1,6}(?:[ \t]|$)|([-*_])(?:[ \t]*\1){2,}[ \t]*$)")
LIST_ITEM_INDENT = re.compile(r"([ \t]*)(?:[-*+][ \t]+|\d+\.[ \t]+)")


def _record_fields(body: str) -> dict[str, str]:
    """The text after each record label in `body`, up to the next label or section boundary
    (blank line, heading, horizontal rule, record control line, or sibling list item); the first
    of each label wins."""
    fields: dict[str, str] = {}
    current = None
    bullet_indent: int | None = None
    for line in _unfenced_lines(body):
        if match := RECORD_LABEL_LINE.match(line):
            current = match[1] if match[1] not in fields else None
            if current is not None:
                fields[current] = match[2].strip()
                item = LIST_ITEM_INDENT.match(line)
                bullet_indent = len(item[1].expandtabs(4)) if item else None
            else:
                bullet_indent = None
        elif current is not None and current != "Scope":
            if (not line.strip() or RECORD_SECTION_BREAK.match(line)
                    or _record(line) is not None
                    or gh_records.parse_source_line(line) is not None
                    or SUPERSEDES_LINE.match(line)):
                current = None
                bullet_indent = None
            elif (bullet_indent is not None
                  and (item := LIST_ITEM_INDENT.match(line)) is not None
                  and len(item[1].expandtabs(4)) <= bullet_indent):
                current = None
                bullet_indent = None
            else:
                fields[current] = f"{fields[current]} {line.strip()}".strip()
    return fields


def record_refusal(posts: list[ReviewPost], sha: str) -> str | None:
    """Why no approval of `sha` in `posts` leads to a whole verdict with a complete record."""
    return read_record(posts, sha)[0]


def read_record(posts: list[ReviewPost], sha: str) -> tuple[str | None, list[str] | None]:
    """The reason for a refusal (see `record_refusal`), or else the joined `Proofs:` answers of each
    chain of verdicts from an approval of `sha` to a complete whole verdict, newest approval first.

    The answers are `None` if a chain ends in a verdict that need not name the long proofs. Only the
    verdicts of a chain contribute to its answers, not others at the same heads. Only verdicts from
    write-access accounts or allowlisted review bots (`ReviewPost.writer`) are read."""
    verdicts = [(post, verdict) for post in posts
                if post.writer and (verdict := _verdict(post)) is not None]

    def follow(head: str, seen: frozenset[str],
               approval: bool) -> tuple[str, list[list[ReviewPost] | None]]:
        problem = f"no {'**APPROVE**' if approval else 'verdict'} at {head[:12]}"
        chains: list[list[ReviewPost] | None] = []
        for post, verdict in reversed(verdicts):
            if not (head.startswith(verdict[1]) or verdict[1].startswith(head)):
                continue
            if approval and verdict[0] != "APPROVE":
                continue
            if post.posted < RECORD_REQUIRED_SINCE:
                chains.append(None)
                continue
            fields = _record_fields(post.body)
            scope = SCOPE_VALUE.fullmatch(fields.get("Scope", ""))
            if scope is None:
                problem = f"its verdict has no valid `Scope:` line ({post.url})"
            elif scope[2] is None:
                missing = [label for label in RECORD_LABELS
                           if not fields.get(label, "").strip(" .")]
                if missing:
                    problem = f"its whole verdict does not answer {', '.join(missing)} ({post.url})"
                else:
                    chains.append([post] if post.posted >= PROOFS_NAMED_SINCE else None)
            elif any(scope[2].startswith(old) or old.startswith(scope[2]) for old in seen):
                problem = f"its scope refers back to an already visited head ({post.url})"
            else:
                if scope[1] == "restack of" and (
                        src_err := _open_source_objection_refusal(posts, scope[2], sha)) is not None:
                    problem = src_err
                    continue
                problem, deeper = follow(scope[2], seen | {scope[2]}, scope[1] == "restack of")
                chains += [None if chain is None else [post, *chain] for chain in deeper]
        return problem, chains

    problem, chains = follow(sha, frozenset({sha}), True)
    if not chains:
        return (f"the approval of {sha[:12]} lacks a complete review record: {problem}; see "
                "policy/review.md#review-record"), None
    if None in chains:
        return None, None
    return None, ["\n".join(_record_fields(post.body).get("Proofs", "") for post in chain)
                  for chain in chains]


def _named(full_names: set[str], text: str) -> set[str]:
    """The `full_names` that a whole name in `text` denotes: in full, or by trailing components
    that fit only one of them."""
    named = set()
    for token in re.findall(r"[\w'!?.«»]+", text):
        token = token.strip(".").removeprefix("_root_.")
        # The punctuation may be the sentence's, when no name is written with it.
        for mention in (token, token.rstrip("!?."), token.strip("'"), token.removesuffix("'s")):
            fits = ({mention} if mention in full_names else
                    {name for name in full_names if name.endswith("." + mention)})
            if fits:
                named |= fits if len(fits) == 1 else set()
                break
    return named


def unnamed_proofs_refusal(owner: str, name: str, number: int, sha: str,
                           answers: list[str]) -> str | None:
    """Why no text in `answers` names each long proof the PR adds or lengthens (see `_named`)."""
    proofs = pr_long_proofs(owner, name, number, sha)
    full_names = {row["full_name"] for row in proofs}
    unnamed = [full_names - _named(full_names, answer) for answer in answers]
    if not all(unnamed):
        return None
    rows = [row for row in proofs if row["full_name"] in unnamed[0]]
    listed = ", ".join(f"`{row['full_name']}` ({row['body_lines']} lines)" for row in rows[:10])
    more = f" and {len(rows) - 10} more" if len(rows) > 10 else ""
    return (f"the `Proofs:` answer does not name {listed}{more}; see "
            "policy/review.md#review-record")


def _local_proof_sources(ref: str, paths: dict[str, str | None]) -> dict[str, str]:
    """Batch regular files at one immutable GitHub commit. Misses take the usual REST path."""
    if not paths or not re.fullmatch(r"[a-f0-9]{40}", ref):
        return {}

    def git(*args: str, data: bytes = b"") -> bytes:
        # Never consult replacements or fetch from a checkout's configured remote.
        return subprocess.run(
            ["git", "--no-replace-objects", "--no-lazy-fetch", *args], cwd=ROOT,
            input=data, capture_output=True, check=True, timeout=30,
        ).stdout

    try:
        # Only send object IDs to cat-file. A path can contain newlines. GitHub's
        # Contents API can follow symlinks, so leave those entirely to GitHub.
        tree = git("ls-tree", "-rz", ref, "--", "CslibFrontier/")
        blobs = {}
        for entry in tree.split(b"\0"):
            if entry:
                info, raw_path = entry.split(b"\t", 1)
                mode, kind, oid = info.split()
                path = raw_path.decode()
                if path not in paths or mode not in (b"100644", b"100755") or kind != b"blob":
                    continue
                # GitHub's changed-file records also identify the new blobs.
                if paths[path] is None or paths[path] == oid.decode("ascii"):
                    blobs[path] = oid
        if not blobs:
            return {}
        stream = io.BytesIO(git("cat-file", "--batch", data=b"\n".join(blobs.values()) + b"\n"))
        result = {}
        for path, oid in blobs.items():
            header = stream.readline()
            if header == oid + b" missing\n":
                continue
            actual, kind, size = header.split()
            if actual != oid or kind != b"blob" or not size.isdigit():
                return {}
            raw = stream.read(int(size))
            if len(raw) != int(size) or stream.read(1) != b"\n":
                return {}
            if hashlib.sha1(b"blob " + size + b"\0" + raw).hexdigest().encode() != oid:
                return {}
            # Match subprocess.run(text=True) on the raw Contents API response.
            result[path] = io.StringIO(raw.decode("utf-8"), newline=None).read()
        return result if not stream.read(1) else {}
    except (OSError, ValueError, OverflowError, subprocess.SubprocessError):
        return {}


def pr_long_proofs(owner: str, name: str, number: int, sha: str) -> list[dict]:
    """The rows of `proof_lengths.long_proofs` for the PR's files at its merge base and `sha`."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    try:
        import proof_lengths
    except ImportError as error:
        raise GhError("cannot measure the proof lengths without `scripts/proof_lengths.py`") from error

    def gh(*args: str) -> str:
        result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
        if result.returncode != 0:
            raise GhError(result.stderr.strip() or result.stdout.strip())
        return result.stdout

    def sources(paths: dict[str, str | None], ref: str) -> dict[str, str]:
        local = _local_proof_sources(ref, paths)
        return {path: local[path] if path in local else gh(
            "-H", "Accept: application/vnd.github.raw+json",
            f"repos/{owner}/{name}/contents/{quote(path)}?ref={ref}") for path in paths}

    old, new = {}, {}
    try:
        for item in gh_rest_items(f"repos/{owner}/{name}/pulls/{number}/files?per_page=100"):
            path, status = item["filename"], item["status"]
            before = item.get("previous_filename") or path
            if (status != "added" and item["changes"] and before.startswith("CslibFrontier/")
                    and before.endswith(".lean")):
                old[before] = None
            if (status != "removed" and item["changes"]
                    and path.startswith("CslibFrontier/") and path.endswith(".lean")):
                new[path] = item.get("sha")
        base = gh(f"repos/{owner}/{name}/compare/main...{sha}?per_page=1",
                  "--jq", ".merge_base_commit.sha").strip() if old else ""
        return proof_lengths.long_proofs(sources(old, base), sources(new, sha))
    except (AttributeError, KeyError, TypeError) as error:
        raise GhError("GitHub returned a malformed file entry") from error
    except ValueError as error:
        raise GhError(f"cannot measure the proof lengths: {error}") from error


def _pr_changed_paths(owner: str, name: str, number: int) -> list[str]:
    """All filenames (including `previous_filename` on renames) changed by PR `number`."""
    files = gh_rest_items(f"repos/{owner}/{name}/pulls/{number}/files?per_page=100")
    paths: list[str] = []
    for item in files:
        if not isinstance(item, dict) or not isinstance(item.get("filename"), str):
            raise GhError("GitHub returned a malformed file entry")
        paths.append(item["filename"])
        prev = item.get("previous_filename")
        if isinstance(prev, str) and prev:
            paths.append(prev)
    return paths


def changes_library(owner: str, name: str, number: int) -> bool:
    """Whether the PR adds, changes, moves or removes a module under `CslibFrontier/`."""
    return any(path.startswith("CslibFrontier/") and path.endswith(".lean")
               for path in _pr_changed_paths(owner, name, number))


def changes_maintainer_signoff_paths(owner: str, name: str, number: int) -> bool:
    """Whether the PR touches any #13224 maintainer-signoff meta/workflow/pin path."""
    return any(gh_records.is_maintainer_signoff_path(path)
               for path in _pr_changed_paths(owner, name, number))


def _has_non_maintainer_signoff_hold(posts: list[ReviewPost]) -> bool:
    """Whether any writer post by a non-maintainer contains a `needs-maintainer-signoff` hold."""
    for post in posts:
        if not post.writer or gh_records.is_maintainer_login(post.author):
            continue
        for raw in _unfenced_lines(post.body):
            record = _record(raw)
            if (record is not None and record[0] == "HOLD"
                    and gh_records.is_maintainer_signoff_owner(gh_records.clean_id(record[1][1]))):
                return True
    return False


def _read_git_ref(git_dir: Path, ref: str) -> str | None:
    """Resolve a simple git ref from loose or packed refs without spawning a subprocess."""
    loose = git_dir / ref
    if loose.is_file():
        text = loose.read_text(encoding="utf-8", errors="replace").strip()
        if text.startswith("ref: "):
            return _read_git_ref(git_dir, text[5:].strip())
        return text if re.fullmatch(r"[0-9a-f]{40}", text) else None
    packed = git_dir / "packed-refs"
    if packed.is_file():
        for line in packed.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line or line.startswith(("#", "^")):
                continue
            parts = line.split()
            if len(parts) == 2 and parts[1] == ref and re.fullmatch(r"[0-9a-f]{40}", parts[0]):
                return parts[0]
    return None


def _checkout_lag_warning(root: Path | None = None) -> str | None:
    """Warn (fail-safe offline) if local `queue_pr.py` or `gh_records.py` lags `origin/main`."""
    target = ROOT if root is None else root
    git_marker = target / ".git"
    if not git_marker.exists():
        return None
    if git_marker.is_dir():
        head_sha = _read_git_ref(git_marker, "HEAD")
        main_sha = _read_git_ref(git_marker, "refs/remotes/origin/main")
        if head_sha is not None and main_sha is not None and head_sha == main_sha:
            return None
    try:
        proc = subprocess.Popen(
            ["git", "-C", str(target), "rev-list", "--count", "HEAD..origin/main", "--",
             "scripts/queue_pr.py", "scripts/gh_records.py"],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
            env={k: v for k, v in os.environ.items()
                 if k not in ("GIT_ATTR_SOURCE", "GIT_CONFIG", "GIT_SHALLOW_FILE",
                              "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")
                 and not k.startswith("GIT_TEST_")},
        )
        stdout, _ = proc.communicate()
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    text = (stdout or "").strip()
    if not text.isdigit():
        return None
    behind = int(text)
    if behind <= 0:
        return None
    return (f"Warning: local scripts/queue_pr.py or scripts/gh_records.py lags origin/main by "
            f"{behind} commit(s); run `git fetch origin` and queue from an up-to-date "
            "origin/main checkout.")


QUEUE_PREFIX_QUERY = """
query($owner: String!, $name: String!, $number: Int!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    ref(qualifiedName: "refs/heads/main") { target { oid } }
    pullRequest(number: $number) { headRefOid baseRefName state }
    mergeQueue { entries(first: 100, after: $cursor) {
      totalCount nodes { position pullRequest { number headRefOid } }
      pageInfo { endCursor hasNextPage }
    } }
  }
}"""


def dependency_refusal(owner: str, name: str, number: int) -> str | None:
    """Why the PR's `Depends-on:` lines keep it out of the queue, or `None`
    (`scripts/queue_depends.py`, imported here because that module imports this one)."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import queue_depends
    # When this file runs under another module name, `queue_depends` raises the `GhError` of the
    # `queue_pr` it imported, which `main` would not catch.
    imported_gh_error = getattr(getattr(queue_depends, "queue_pr", None), "GhError", GhError)
    try:
        return queue_depends.refusal(owner, name, number, graphql=gh_graphql)
    except GhError:
        raise
    except imported_gh_error as error:
        raise GhError(str(error)) from error


def _oid(value: str) -> str:
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("expected a full lowercase commit SHA")
    return value


def snapshot_queue_prefix(
    owner: str,
    name: str,
    number: int,
    approved: str,
    *,
    graphql: Callable[..., dict] | None = None,
) -> tuple[str, list[tuple[int, str]]]:
    """Snapshot the merge-queue entries ahead of `number`, or the whole queue for a new entry."""
    call = gh_graphql if graphql is None else graphql
    entries: list[tuple[int, str]] = []
    numbers: set[int] = set()
    cursors: set[str] = set()
    variables: dict[str, object] = dict(owner=owner, name=name, number=number)
    while True:
        repo = call(QUEUE_PREFIX_QUERY, **variables)["repository"]
        pr = repo["pullRequest"]
        if not pr or (pr["state"], pr["baseRefName"], pr["headRefOid"]) != ("OPEN", "main", approved):
            raise ValueError(f"#{number} is not an open PR targeting main at {approved}")
        page = repo["mergeQueue"]["entries"]
        snapshot = (_oid(repo["ref"]["target"]["oid"]), page["totalCount"])
        if not entries:
            main_oid, count = snapshot
        elif (main_oid, count) != snapshot:
            raise ValueError("the queue changed during pagination; retry")
        for entry in page["nodes"]:
            queued = entry["pullRequest"]
            n = queued["number"]
            if entry["position"] != len(entries) + 1 or n in numbers:
                raise ValueError("queue positions changed during pagination; retry")
            if n == number:
                return main_oid, entries
            numbers.add(n)
            entries.append((n, _oid(queued["headRefOid"])))
        if not page["pageInfo"]["hasNextPage"]:
            if len(entries) != count:
                raise ValueError("incomplete queue listing; retry")
            return main_oid, entries
        cursor = page["pageInfo"]["endCursor"]
        if not cursor or cursor in cursors:
            raise ValueError("incomplete queue listing; retry")
        variables["cursor"] = cursor
        cursors.add(cursor)


def replay_repository(root: Path | None = None) -> Path | None:
    """Locate a non-shallow Git repository for prefix replay, honoring `GIT_DIR` (including bare
    repositories), `ROOT`, and the current working directory."""
    env = {k: v for k, v in os.environ.items()
           if k not in ("GIT_ATTR_SOURCE", "GIT_CONFIG", "GIT_SHALLOW_FILE")
           and not k.startswith("GIT_TEST_")}
    if env.get("GIT_DIR"):
        git_dir = Path(env["GIT_DIR"])
        if not git_dir.is_absolute():
            env["GIT_DIR"] = str((Path.cwd() / git_dir).resolve())
        candidates = [root] if root is not None else [Path.cwd()]
    elif root is not None:
        candidates = [root]
    else:
        candidates = [ROOT, Path.cwd()]
    seen: set[str] = set()
    for candidate in candidates:
        key = str(candidate)
        if key in seen or not candidate.exists():
            continue
        seen.add(key)
        probe = subprocess.run(
            ["git", "-c", "core.commitGraph=false", "-C", key,
             "rev-parse", "--is-shallow-repository"],
            capture_output=True, text=True, env=env,
        )
        if probe.returncode == 0 and probe.stdout.strip() == "false":
            return candidate
    return None


def _format_hub_hits(hits: list[tuple[str, int]], limit: int = 3) -> str:
    shown = [f"`{rel}` ({trans:,} transitive importers)" for rel, trans in hits[:limit]]
    if len(hits) > limit:
        shown.append(f"and {len(hits) - limit} more")
    return ", ".join(shown)


def _modified_library_paths(cr_mod, repo_dir: Path, base: str, sha: str) -> list[str]:
    """`CslibFrontier/*.lean` paths that `sha` modifies or deletes since its merge base with `base`."""
    diff = cr_mod.git(
        repo_dir, "diff", "--no-ext-diff", "--no-renames", "--diff-filter=MD",
        "--name-only", "-z", cr_mod.merge_base(repo_dir, base, sha), sha, "--", "CslibFrontier/",
    )
    return sorted(
        p for p in diff.stdout.decode("utf-8", "surrogateescape").split("\0") if p.endswith(".lean")
    )


def _module_name(rel: str) -> str:
    return ".".join(Path(rel).with_suffix("").parts)


def _evaluate_hub_impact(
    repo_dir: Path,
    base: str,
    sha: str,
    entries: list[tuple[int, str]],
    number: int,
    *,
    cr_mod,
    root: Path | None = None,
    hold_hubs: bool = False,
    allow_hub: bool = False,
) -> tuple[str | None, str | None]:
    """Check whether `sha` modifies high-fan-in `CslibFrontier/` modules behind queue `entries`.

    Returns `(refusal, notice)`. `--hold-hubs` refuses a hub PR behind any entry, and fails closed
    whenever `sha` modifies existing `CslibFrontier/*.lean` modules and fan-in cannot be verified.
    Otherwise, while more than `HUB_PACING_DEPTH` entries are ahead and `allow_hub` is unset, a hub
    PR is refused when it adds at least the hub threshold of modules to the union of the modules
    the entries ahead rebuild, and gets a note when that cannot be verified. A hub PR that is not
    refused gets an advisory notice.
    """
    ahead = ", ".join(f"#{n}" for n, _ in entries)
    pace = not hold_hubs and not allow_hub and len(entries) > HUB_PACING_DEPTH

    def unverified(reason: str) -> tuple[str | None, str | None]:
        if hold_hubs:
            return f"--hold-hubs {reason}; run from a full checkout of current `main` or omit it.", None
        if pace:
            return None, (f"Note: hub pacing {reason}, so #{number} was queued behind "
                          f"{len(entries)} entries without checking its rebuild cone.")
        return None, None

    for oid in (base, sha):
        if cr_mod.git(repo_dir, "cat-file", "-e", f"{oid}^{{commit}}", ok=(0, 1, 128)).returncode:
            return unverified(f"could not inspect commit {oid[:12]} in {repo_dir}")
    try:
        modified = _modified_library_paths(cr_mod, repo_dir, base, sha)
    except cr_mod.GitError as error:
        return unverified(f"could not diff {sha[:12]} against {base[:12]}: {error}")
    if not modified:
        return None, None
    scan_root = (
        repo_dir if (repo_dir / "CslibFrontier").is_dir()
        else (ROOT if root is None and (ROOT / "CslibFrontier").is_dir() else None)
    )
    try:
        import check_hub_impact
    except ImportError:
        check_hub_impact = None
    if scan_root is None or check_hub_impact is None:
        return unverified("needs a local `CslibFrontier/` checkout and `scripts/check_hub_impact.py`")
    try:
        graph, _total = check_hub_impact.build_reverse_graph(scan_root)
    except OSError as error:
        return unverified(f"could not scan `CslibFrontier/` imports: {error}")
    threshold = check_hub_impact.DEFAULT_THRESHOLD
    high_threshold = getattr(check_hub_impact, "HIGH_THRESHOLD", 2000)
    cones: dict[str, set[str]] = {}

    def rebuilds(mod: str) -> set[str]:
        if mod not in cones:
            cones[mod] = check_hub_impact.rebuilt_importers(graph, mod) | {mod}
        return cones[mod]

    hits: list[tuple[str, int]] = []
    own: set[str] = set()
    for rel in modified:
        target = scan_root / rel
        if not target.is_file() or target.is_symlink():
            if (hold_hubs or pace) and not cr_mod.git(
                repo_dir, "cat-file", "-e", f"{base}:{rel}", ok=(0, 1, 128)
            ).returncode:
                return unverified(f"needs `{scan_root}` updated to current `main` "
                                  f"(`{rel}` is missing or symlinked locally)")
            continue
        cone = rebuilds(_module_name(rel))
        own |= cone
        if len(cone) - 1 >= threshold:
            hits.append((rel, len(cone) - 1))
    if not hits:
        return None, None
    hits.sort(key=lambda item: (-item[1], item[0]))
    summary = _format_hub_hits(hits)
    if hold_hubs:
        return (
            f"modifies high-fan-in hub module(s) ({summary}) while merge queue has entries ahead "
            f"({ahead}); wait for the queue to clear or omit --hold-hubs.",
            None,
        )
    # Every group build behind an entry rebuilds that entry's modules too, so what this PR costs
    # the queue is the part of its rebuild set that the entries ahead do not already rebuild.
    queued: set[str] = set()
    for _, entry_sha in entries:
        for rel in _modified_library_paths(cr_mod, repo_dir, base, entry_sha):
            queued |= rebuilds(_module_name(rel))
    added = len(own - queued)
    cost = (f"it adds {added:,} module{'' if added == 1 else 's'} to the {len(queued):,} that the "
            f"{len(entries)} entries ahead already rebuild")
    if pace and added >= threshold:
        return (
            f"modifies high-fan-in hub module(s) ({summary}) and {cost}; a hub PR waits while more "
            f"than {HUB_PACING_DEPTH} entries are ahead, because every later group build rebuilds "
            "its modules until it lands. Rerun when the queue is shorter, or pass --allow-hub to "
            "queue it now.",
            None,
        )
    severity = "Warning" if hits[0][1] >= high_threshold else "Note"
    notice = (
        f"{severity}: #{number} modifies high-fan-in hub module(s) ({summary}) with active queue "
        f"entries ahead ({ahead}); {cost}. Sequence broad hub refactors so trailing PRs do not "
        "stall behind cold rebuilds."
    )
    return None, notice


def check_queue_prefix(
    owner: str,
    name: str,
    number: int,
    sha: str,
    root: Path | None = None,
    before_replay: Callable[[], None] | None = None,
    hold_hubs: bool = False,
    on_hub_notice: Callable[[str], None] | None = None,
    allow_hub: bool = False,
) -> str | None:
    """Replay any merge-queue entries ahead of `number`.

    Returns `None` when the queue ahead of `number` is empty or merges cleanly, and returns a
    refusal description when the replay conflicts, when hub pacing or `--hold-hubs` blocks a
    high-fan-in hub PR behind active queue entries (`_evaluate_hub_impact`), or when non-empty queue
    entries cannot be replayed automatically (missing helper scripts or no full local Git
    repository).
    """
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    try:
        import queue_status
    except ImportError:
        queue_status = None
    imported_gh_error = (
        getattr(getattr(queue_status, "queue_pr", None), "GhError", GhError)
        if queue_status is not None else GhError
    )
    git_error = queue_status.cr.GitError if queue_status is not None else ()
    try:
        if queue_status is not None:
            base, entries = queue_status.prefix(owner, name, number, sha, graphql=gh_graphql)
        else:
            base, entries = snapshot_queue_prefix(owner, name, number, sha, graphql=gh_graphql)
        if not entries:
            return None
        if before_replay is not None:
            before_replay()
        ahead = ", ".join(f"#{n}" for n, _ in entries)
        repo_dir = replay_repository(root)
        if queue_status is None or repo_dir is None:
            return (f"merge queue has entries ahead ({ahead}) and automatic prefix replay needs "
                    "`scripts/queue_status.py` and a full Git repository (or `GIT_DIR`); run "
                    f"`python3 scripts/queue_status.py prefix {number} {sha}` from a full clone "
                    "or wait for the queue to clear.")
        env_patch = {}
        if os.environ.get("GIT_DIR") and not Path(os.environ["GIT_DIR"]).is_absolute():
            env_patch["GIT_DIR"] = str((Path.cwd() / os.environ["GIT_DIR"]).resolve())
        old_git_dir = os.environ.get("GIT_DIR")
        hub_refusal, hub_notice = None, None
        try:
            if env_patch:
                os.environ["GIT_DIR"] = env_patch["GIT_DIR"]
            queue_status.fetch_objects(
                repo_dir, f"{owner}/{name}", [base, sha, *(queued_sha for _, queued_sha in entries)]
            )
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                rc = queue_status.check_prefix(repo_dir, base, entries, sha)
            if rc == 0:
                hub_refusal, hub_notice = _evaluate_hub_impact(
                    repo_dir, base, sha, entries, number,
                    cr_mod=queue_status.cr, root=root, hold_hubs=hold_hubs, allow_hub=allow_hub,
                )
        finally:
            if env_patch:
                if old_git_dir is None:
                    os.environ.pop("GIT_DIR", None)
                else:
                    os.environ["GIT_DIR"] = old_git_dir
        if rc == 0 and hub_refusal is not None:
            return hub_refusal
        if rc == 0 and queue_status.prefix(owner, name, number, sha,
                                           graphql=gh_graphql) != (base, entries):
            return "the merge queue changed during prefix replay; rerun the helper."
    except GhError:
        raise
    except imported_gh_error as error:
        raise GhError(str(error)) from error
    except (KeyError, TypeError, OSError, ValueError, subprocess.SubprocessError,
            git_error) as error:
        raise GhError(f"merge-queue prefix check failed: {error}") from error
    if rc == 0:
        if hub_notice is not None and on_hub_notice is not None:
            on_hub_notice(hub_notice)
        return None
    details = " ".join(line.strip() for line in output.getvalue().splitlines() if line.strip())
    return (f"{details}; wait for the conflicting queue entry to land or leave the queue, "
            "then rerun.")


def freeze_check(owner: str, name: str, number: int) -> tuple[str | None, bool]:
    """`(refusal, holds)`: why a queue freeze keeps `number` out, if one does, and whether
    `number` itself holds a freeze in force (`scripts/queue_freeze.py`). Leases are judged at
    the time the freeze records have been read, not at an earlier one."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import queue_freeze
    # Run as a script or loaded under another name, this module is not the `queue_pr` that
    # `queue_freeze` imports, and neither is its `GhError`.
    try:
        freezes = queue_freeze.active_freezes(owner, name)
    except GhError:
        raise
    except queue_freeze.GhError as error:
        raise GhError(str(error)) from error
    return queue_freeze.refusal(freezes, number), queue_freeze.holds(freezes, number)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=int, help="pull request number")
    parser.add_argument("sha", help="the full approved head commit")
    parser.add_argument("--reviewer", metavar="ID",
                        help="your reviewer ID, so that your own review claim does not block")
    parser.add_argument("--wait", type=float, default=0, metavar="MINUTES",
                        help="wait this long for running required checks (default 0)")
    hubs = parser.add_mutually_exclusive_group()
    hubs.add_argument("--hold-hubs", action="store_true",
                      help="refuse to enqueue when active queue entries are ahead and the PR "
                           "modifies a high-fan-in CslibFrontier hub (>= 500 importers)")
    hubs.add_argument("--allow-hub", action="store_true",
                      help=f"enqueue a hub PR even when more than {HUB_PACING_DEPTH} entries are "
                           "ahead (default: refuse when it adds >= 500 modules to their rebuilds)")
    parser.add_argument("--after-ejection", metavar="REASON",
                        help="allow requeueing a head ejected for failed_checks when the ejection "
                             "was unrelated to this PR; prints REASON")
    parser.add_argument("--jump", action="store_true",
                        help="enqueue at the front of the queue; only for the PR that holds a "
                             "queue freeze (scripts/queue_freeze.py)")
    parser.add_argument("--repo", default=REPO, help=f"OWNER/NAME (default {REPO})")
    args = parser.parse_args(argv)
    if args.after_ejection is not None and not args.after_ejection.strip():
        parser.error("--after-ejection requires a non-empty reason")
    if not re.fullmatch(r"[0-9a-f]{40}", args.sha):
        parser.error("SHA must be the full 40-character commit hash")
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.reviewer is not None and not re.fullmatch(r"[A-Za-z0-9_.-]+(?:\[bot\])?",
                                                      args.reviewer):
        parser.error(
            "--reviewer must be an ID of letters, digits, '.', '_' or '-' (with optional `[bot]`)"
        )
    owner, name = args.repo.split("/", 1)
    if (lag_warning := _checkout_lag_warning()) is not None:
        print(lag_warning, file=sys.stderr)
    deadline = time.monotonic() + 60 * args.wait
    retries = MERGEABLE_RETRIES
    discussion = None
    try:
        while True:
            pr = fetch_pr(owner, name, args.pr)
            status, reasons = assess(pr, args.sha, after_ejection=args.after_ejection)
            if status != "pending":
                break
            if pr["mergeable"] == "UNKNOWN" and retries > 0:
                retries -= 1
                delay = MERGEABLE_SECONDS
            elif time.monotonic() < deadline:
                delay = POLL_SECONDS
            else:
                break
            if discussion is None:
                discussion = fetch_discussion(pr["id"])
            time.sleep(delay)
        if status == "queued":
            entry = pr["mergeQueueEntry"]
            print(f"#{args.pr} is already queued at {args.sha[:12]} "
                  f"(position {entry['position']}, {entry['state'].lower()}).")
            if (estimate := queue_estimate(pr, args.pr)) is not None:
                print(estimate)
            if args.jump and entry["position"] != 1:
                print("--jump does not move an entry that is already queued; remove it from the "
                      "queue and rerun to enqueue it at the front.")
            return 0
        if status != "ready":
            verb = "not queued yet" if status == "pending" else "not queued"
            print(f"#{args.pr} {verb}: " + "; ".join(reasons) + ".")
            return 1
        if args.after_ejection is not None and (ejected_at := failed_checks_ejection(pr, args.sha)) is not None:
            print(f"Override: requeueing #{args.pr} after failed_checks ejection at {ejected_at} "
                  f"(--after-ejection: {args.after_ejection.strip()}).")

        def snapshot_before_replay() -> None:
            nonlocal discussion
            if discussion is None:
                discussion = fetch_discussion(pr["id"])

        frozen, holds_freeze = freeze_check(owner, name, args.pr)
        if frozen is None and args.jump and not holds_freeze:
            frozen = ("`--jump` is only for the pull request that holds a queue freeze "
                      "(scripts/queue_freeze.py); queue it without `--jump`")
        if frozen is not None:
            print(f"#{args.pr} not queued: {frozen}.")
            return 1
        notices: list[str] = []
        # With `--jump` nothing is ahead of the new entry, so there is no prefix to replay and
        # no hub pacing: the entries it passes are rebuilt behind it, and GitHub removes any that
        # no longer merge or build (policy/review.md, "Queue freeze").
        conflict = None if args.jump else check_queue_prefix(
            owner, name, args.pr, args.sha, before_replay=snapshot_before_replay,
            hold_hubs=args.hold_hubs, on_hub_notice=notices.append, allow_hub=args.allow_hub)
        if conflict is not None:
            print(f"#{args.pr} not queued: {conflict}")
            return 1
        if discussion is not None and fetch_discussion(pr["id"]) != discussion:
            print(f"#{args.pr} not queued: its review discussion changed while waiting; "
                  "reread the PR and any review holds, then rerun the helper.")
            return 1
        posts, now = fetch_review_posts(owner, name, args.pr), utc_now()
        signoff_eligible = (
            changes_maintainer_signoff_paths(owner, name, args.pr)
            if _has_non_maintainer_signoff_hold(posts) else True
        )
        refusals, advisories = review_record_check(
            posts, args.sha, now=now, reviewer=args.reviewer,
            since=pr["commits"]["nodes"][0]["commit"]["committedDate"],
            signoff_eligible=signoff_eligible)
        had_uncounted_only = any("the only **APPROVE**" in r for r in refusals)
        is_library = False
        if now.strftime("%Y-%m-%dT%H:%M:%SZ") >= RECORD_REQUIRED_SINCE:
            missing, answers = read_record(posts, args.sha)
            if answers is not None:
                missing = unnamed_proofs_refusal(owner, name, args.pr, args.sha, answers)
                if missing is not None:
                    refusals.append(missing)
            elif missing is not None:
                is_library = changes_library(owner, name, args.pr)
                if is_library:
                    refusals.append(missing)
        if not is_library and not had_uncounted_only:
            if (no_approval := approval_refusal(posts, args.sha)) is not None:
                refusals.append(no_approval)
        # Read here, at the last gate before the mutation, so that a line added to the
        # description at any earlier point of this run is seen.
        if (waiting := dependency_refusal(owner, name, args.pr)) is not None:
            refusals.append(waiting)
        if advisories:
            print(f"Advisory: comments since the approval of {args.sha[:12]} mention a hold "
                  "that is not a HOLD line; check that none is still in force:")
            for advisory in advisories:
                print(f"  {advisory}")
        if ignored := ignored_records(posts):
            print("Advisory: review records count only from accounts with write access "
                  "(policy/review.md#verdicts-claims-and-holds); these were ignored:")
            for line in ignored[-IGNORED_SHOWN:]:
                print(f"  {line}")
            if len(ignored) > IGNORED_SHOWN:
                print(f"  ... and {len(ignored) - IGNORED_SHOWN} earlier")
        # Read again: a freeze can start, end, lapse or change hands while the prefix is replayed
        # and the review records are read. This is the last read before the mutation.
        frozen, holds_freeze = freeze_check(owner, name, args.pr)
        if frozen is not None:
            refusals.append(frozen)
        if args.jump and not holds_freeze:
            refusals.append("this pull request no longer holds a queue freeze, which `--jump` "
                            "requires")
        if refusals:
            print(f"#{args.pr} not queued: " + "; ".join(refusals) + ".")
            return 1
        try:
            entry = (gh_graphql(ENQUEUE_JUMP if args.jump else ENQUEUE, id=pr["id"],
                                sha=args.sha).get("enqueuePullRequest") or {}).get("mergeQueueEntry")
        except GhError as error:
            if STACKED_ENQUEUE_RE.search(str(error)):
                entry = enqueue_stacked_async(
                    owner, name, args.pr, args.sha,
                    base_ref=str(pr.get("baseRefName") or ""),
                    jump=args.jump,
                )
            else:
                raise
    except GhError as error:
        print(f"queue_pr: {error}", file=sys.stderr)
        return 2
    if entry is None:
        print(f"queue_pr: GitHub returned no queue entry for #{args.pr}; check its state",
              file=sys.stderr)
        return 2
    via_note = " via asynchronous merge REST API" if entry.get("via") == "merge-async" else ""
    pos = _valid_queue_position(entry.get("position"))
    if pos is not None:
        print(f"#{args.pr} queued at {args.sha[:12]} (position {pos}){via_note}.")
        pr["mergeQueueEntry"] = entry
    else:
        print(f"#{args.pr} queued at {args.sha[:12]}{via_note}.")
    if (estimate := queue_estimate(pr, args.pr)) is not None:
        print(estimate)
    for notice in notices:
        print(notice)
    return 0


if __name__ == "__main__":
    sys.exit(main())
