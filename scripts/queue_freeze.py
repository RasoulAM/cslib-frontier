#!/usr/bin/env python3
"""Freeze the merge queue for one landing, and read the freeze.

Usage:
    python3 scripts/queue_freeze.py status [--repo OWNER/NAME]
    python3 scripts/queue_freeze.py start NUMBER --owner ID --until YYYY-MM-DDTHH:MMZ --reason TEXT
    python3 scripts/queue_freeze.py admit NUMBER PR --by ID --reason TEXT
    python3 scripts/queue_freeze.py release NUMBER --by ID --reason TEXT

A change that invalidates every build cache, such as a pin bump, cannot land while other pull
requests keep entering the merge queue: each of them is written for the old `main`, and each can
break the one cold build that the landing needs (policy/review.md, "Queue freeze"). A freeze makes
`scripts/queue_pr.py` refuse every other pull request until the landing is over.

A freeze is held by an open pull request or issue, the *holder*, that carries the label
`queue-freeze` and has, in its comments, a record line from an account with write access:

- `FREEZE owner=ID until=YYYY-MM-DDTHH:MMZ reason=TEXT` starts or renews the freeze. It is in
  force until `until`, and never longer than `FREEZE_LEASE` after it was posted; renew it with a
  fresh line.
- `FREEZE-RELEASED by=ID reason=TEXT` ends the freezes that `ID` owns. Posted from the
  maintainer's own account with `by=maintainer`, it ends every freeze on the holder.
- `FREEZE-ADMIT #N by=ID reason=TEXT`, with the freeze owner's id as `by=`, lets pull request
  `#N` be queued during that owner's freeze, for a fix the landing needs on `main` first. It
  lasts for that freeze, renewals included, and not for a later freeze on the same holder.

Each owner's freeze on a holder is its own. If two owners' freezes are in force there at once, a
release ends only its owner's, and a pull request is admitted only when both admit it.

The holder itself, when it is a pull request, is never refused. Closing or merging the holder
also ends the freeze, so a landed bump releases the queue without another step. The label only
makes the holder discoverable: without a line in force it freezes nothing, and these commands
never remove it, because a removal could hide a freeze that is started or renewed at the same
moment. It goes with the holder.

Lines follow the review-record conventions of `scripts/queue_pr.py`: whole lines outside fenced
code blocks, counted only from accounts with write access, with ids that are labels anyone can
type. A freeze stops new entries only. Entries already in the queue keep building; the holder can
pass them with `queue_pr.py --jump`.

`status` exits 0 when no freeze is in force, 1 when one is and 2 on a `gh` error. The other
commands post the line (`start` also sets the label) and exit 0, or 2 on an error. `release`
posts nothing when no freeze is in force or when `--by` names neither an owner nor the
maintainer, and reports a freeze that is still in force afterwards. `admit` posts nothing unless
`--by` owns a freeze in force.
"""

from __future__ import annotations

import argparse
import datetime
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records  # noqa: E402
import queue_pr  # noqa: E402
from queue_pr import GhError, ReviewPost  # noqa: E402

LABEL = "queue-freeze"
LABEL_DESCRIPTION = "Holds a merge-queue freeze (scripts/queue_freeze.py)"
# The longest a single FREEZE line binds; a forgotten freeze cannot stall the queue for longer.
FREEZE_LEASE = datetime.timedelta(hours=12)
PR_NUMBER = re.compile(r"[1-9][0-9]{0,17}")
FREEZE_LINE = re.compile(rf"FREEZE owner=(\S+) until=({queue_pr.RECORD_TIME}) reason=(.*)")
RELEASE_LINE = re.compile(r"FREEZE-RELEASED by=(\S+) reason=(.*)")
ADMIT_LINE = re.compile(rf"FREEZE-ADMIT #({PR_NUMBER.pattern}) by=(\S+) reason=(.*)")
ID = re.compile(r"[A-Za-z0-9_.-]+")


class Freeze(NamedTuple):
    """A freeze in force: who holds it, until when, and which pull requests it admits."""
    holder: int  # the labelled pull request or issue
    holder_is_pr: bool
    owner: str
    expires: datetime.datetime
    reason: str
    url: str  # the comment with the FREEZE line
    admitted: frozenset[int]


def fetch_holders(owner: str, name: str) -> list[tuple[int, bool]]:
    """The open pull requests and issues labelled `LABEL`, as `(number, is a pull request)`."""
    holders = []
    for item in queue_pr.gh_rest_items(
            f"repos/{owner}/{name}/issues?labels={LABEL}&state=open&per_page=100"):
        number = item.get("number") if isinstance(item, dict) else None
        if not isinstance(number, int) or isinstance(number, bool) or number <= 0:
            raise GhError("GitHub returned a labelled item without its number")
        holders.append((number, "pull_request" in item))
    return sorted(holders)


def fetch_comments(owner: str, name: str, number: int) -> list[ReviewPost]:
    """The comments on pull request or issue `number`, oldest first, each marked with whether
    its account has write access (GitHub Bot accounts with `type == "Bot"` are marked without
    write access directly)."""
    found = []
    for item in queue_pr.gh_rest_items(
            f"repos/{owner}/{name}/issues/{number}/comments?per_page=100"):
        posted = item.get("created_at") if isinstance(item, dict) else None
        if not isinstance(posted, str) or not re.fullmatch(
                r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", posted):
            raise GhError("GitHub returned a comment without its time")
        user = item.get("user")
        login = user.get("login") if isinstance(user, dict) else None
        is_bot = isinstance(user, dict) and user.get("type") == "Bot"
        found.append((str(item.get("html_url") or f"comment {item.get('id')}"), posted,
                      item.get("body") or "", login if isinstance(login, str) else "", is_bot))
    writers = {login: queue_pr.has_write_access(owner, name, login)
               for login in sorted({login for *_, login, is_bot in found if login and not is_bot})}
    return sorted((ReviewPost(url, posted, body, login,
                              False if is_bot else writers.get(login, False))
                   for url, posted, body, login, is_bot in found), key=lambda post: post.posted)


def _from_maintainer(by: str, author: str) -> bool:
    return (gh_records.is_maintainer_hold_owner(by)
            and gh_records.is_maintainer_login(author))


def _time(value: str) -> datetime.datetime | None:
    """The UTC time a record names, or `None` when it is no calendar time (`2026-13-45T…`)."""
    try:
        return queue_pr._record_time(value)
    except ValueError:
        return None


def _in_force(posts: list[ReviewPost], now: datetime.datetime) -> tuple[
        dict[str, list[tuple[datetime.datetime, str, str]]], dict[str, set[int]]]:
    """Per owner, the `(expires, reason, url)` of its freeze lines in force at `now` and the
    pull requests its current window admits.

    Each owner's freeze is its own: its lines, its releases and the admissions with its id as
    `by=`. When several owners' freezes are in force on one holder, the one that expires last is
    reported, and a pull request is admitted only if every one of them admits it.

    An owner's admissions belong to a *window*: that owner's lines since its freeze was last out
    of force. A `FREEZE` line posted while the owner's earlier one is in force renews the window
    and keeps its admissions; one posted after it lapsed or was released starts a new window
    without them."""
    events = []  # (position, time posted, kind, fields)
    for index, post in enumerate(posts):
        if not post.writer:
            continue
        posted = queue_pr._posted_time(post)
        for number, raw in gh_records.unfenced_lines(post.body):
            line, position = queue_pr._record_line(raw), (index, number)
            if match := FREEZE_LINE.fullmatch(line):
                until = _time(match[2])
                if until is not None:
                    events.append((position, posted, "freeze", (
                        match[1], min(until, posted + FREEZE_LEASE), match[3].strip(), post.url)))
            elif match := RELEASE_LINE.fullmatch(line):
                events.append((position, posted, "release", (match[1], post.author)))
            elif match := ADMIT_LINE.fullmatch(line):
                events.append((position, posted, "admit", (match[2], int(match[1]))))
    # Per owner: the freeze lines in force so far, and the admissions of the current window.
    live: dict[str, list[tuple[datetime.datetime, str, str]]] = {}
    admitted: dict[str, set[int]] = {}

    def lapse(moment: datetime.datetime) -> None:
        for freeze_owner in list(live):
            live[freeze_owner] = [line for line in live[freeze_owner] if line[0] > moment]
            if not live[freeze_owner]:
                del live[freeze_owner]
                admitted.pop(freeze_owner, None)  # that owner's window is over

    for _, posted, kind, fields in sorted(events, key=lambda event: event[0]):
        lapse(posted)
        if kind == "freeze":
            freeze_owner, expires, reason, url = fields
            live.setdefault(freeze_owner, []).append((expires, reason, url))
        elif kind == "release":
            by, author = fields
            for freeze_owner in list(live):
                if _from_maintainer(by, author) or queue_pr._releases(freeze_owner, by, author):
                    del live[freeze_owner]
                    admitted.pop(freeze_owner, None)
        elif fields[0] in live:
            admitted.setdefault(fields[0], set()).add(fields[1])
    lapse(now)
    return live, admitted


def freeze_owners(posts: list[ReviewPost], now: datetime.datetime) -> set[str]:
    """The owners whose freezes `posts` put in force at `now`."""
    return set(_in_force(posts, now)[0])


def freeze_in_force(posts: list[ReviewPost], now: datetime.datetime
                    ) -> tuple[str, datetime.datetime, str, str, frozenset[int]] | None:
    """`(owner, expires, reason, url, admitted)` for the freeze that `posts` put in force at
    `now`, or `None`. Of several owners' freezes (see `_in_force`), the one that expires last is
    reported, with the pull requests that every one of them admits."""
    live, admitted = _in_force(posts, now)
    if not live:
        return None
    (expires, reason, url), owner = max(
        (max(lines), freeze_owner) for freeze_owner, lines in live.items())
    everywhere = frozenset.intersection(
        *(frozenset(admitted.get(freeze_owner, ())) for freeze_owner in live))
    return owner, expires, reason, url, everywhere


def active_freezes(owner: str, name: str, now: datetime.datetime | None = None) -> list[Freeze]:
    """Every freeze in force on the repository. One list request when nothing is labelled.

    Without `now`, every holder's lease is judged at one time, sampled after the last holder's
    comments and their authors' permissions have been read. A lease that runs out during those
    requests is then not reported as in force, whatever the order of the holders."""
    read = [(holder, is_pr, fetch_comments(owner, name, holder))
            for holder, is_pr in fetch_holders(owner, name)]
    moment = now if now is not None else queue_pr.utc_now()
    return [Freeze(holder, is_pr, *state) for holder, is_pr, posts in read
            if (state := freeze_in_force(posts, moment)) is not None]


def holds(freezes: list[Freeze], number: int) -> bool:
    """Whether pull request `number` is the holder of a freeze in force."""
    return any(freeze.holder == number and freeze.holder_is_pr for freeze in freezes)


def refusal(freezes: list[Freeze], number: int) -> str | None:
    """Why pull request `number` may not be queued under `freezes`, or `None`."""
    for freeze in freezes:
        if (freeze.holder == number and freeze.holder_is_pr) or number in freeze.admitted:
            continue
        until = freeze.expires.strftime("%Y-%m-%dT%H:%MZ")
        return (f"the merge queue is frozen by #{freeze.holder} until {until} "
                f"(owner={freeze.owner}, {freeze.url}): {freeze.reason}; queue it when the freeze "
                f"ends, or ask its owner for `FREEZE-ADMIT #{number} by=<id> reason=...` on "
                f"#{freeze.holder} if the landing needs this change first")
    return None


def _gh(*args: str) -> None:
    result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())


def _comment(owner: str, name: str, number: int, body: str) -> None:
    _gh("-X", "POST", f"repos/{owner}/{name}/issues/{number}/comments", "-f", f"body={body}")


def _ensure_label(owner: str, name: str) -> None:
    result = subprocess.run(
        ["gh", "api", "-X", "POST", f"repos/{owner}/{name}/labels", "-f", f"name={LABEL}",
         "-f", "color=b60205", "-f", f"description={LABEL_DESCRIPTION}"],
        capture_output=True, text=True)
    if result.returncode != 0 and "already_exists" not in result.stdout + result.stderr:
        raise GhError(result.stderr.strip() or result.stdout.strip())


def _has_control_chars(value: str) -> bool:
    """Whether `value` contains ASCII control characters (`< 0x20`, `0x7f`) or Unicode line breaks."""
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F or ch in "\x85\u2028\u2029" for ch in value)


def _check_reason(reason: str) -> str:
    if _has_control_chars(reason) or not any(ch.isalnum() for ch in reason):
        raise GhError("reason must be a single line of printable text without control characters")
    return reason.strip()


def start(owner: str, name: str, number: int, freeze_owner: str, until: str, reason: str,
          now: datetime.datetime) -> str:
    """Label `number`, then post its FREEZE line; returns the line.

    The label only makes the holder discoverable and is never removed by these commands, so a
    freeze in force is always found; a failure after labelling leaves a label that freezes
    nothing."""
    reason = _check_reason(reason)
    expires = queue_pr._record_time(until)
    if expires <= now:
        raise GhError(f"until={until} has already passed")
    if expires > now + FREEZE_LEASE:
        hours = int(FREEZE_LEASE.total_seconds() // 3600)
        raise GhError(f"a FREEZE line binds for at most {hours} hours; choose an earlier "
                      "`--until` and renew the freeze with a fresh line if the landing needs it")
    line = f"FREEZE owner={freeze_owner} until={until} reason={reason}"
    _ensure_label(owner, name)
    _gh("-X", "POST", f"repos/{owner}/{name}/issues/{number}/labels", "-f", f"labels[]={LABEL}")
    _comment(owner, name, number,
             f"{line}\n\nThe merge queue is frozen for this landing: `scripts/queue_pr.py` "
             "refuses other pull requests until the line above expires, is released with "
             "`FREEZE-RELEASED`, or this is closed or merged. Review and approval continue; "
             "queue approved heads afterwards.")
    return line


def admit(owner: str, name: str, number: int, pr: int, by: str, reason: str,
          now: datetime.datetime) -> str:
    """Post `FREEZE-ADMIT #pr by=<by>` on `number`. An admission counts only under the freeze
    that `by` owns, so one from an id that owns no freeze in force there is not posted."""
    reason = _check_reason(reason)
    owners = freeze_owners(fetch_comments(owner, name, number), now)
    if by not in owners:
        raise GhError(f"`{by}` owns no freeze in force on #{number}"
                      + (f" (in force: {', '.join(sorted(owners))})" if owners else "")
                      + "; an admission counts only from the owner of a freeze. Nothing was "
                      "posted")
    line = f"FREEZE-ADMIT #{pr} by={by} reason={reason}"
    _comment(owner, name, number, line)
    return line


def release(owner: str, name: str, number: int, by: str, reason: str,
            now: datetime.datetime) -> str:
    """End `by`'s freeze on `number` by posting the FREEZE-RELEASED line; returns the line.

    A line that cannot end a freeze in force, because `by` is neither an owner nor the
    maintainer, is not posted. The label stays: removing it could hide a freeze that another
    owner starts or renews at the same moment, and without a line in force it freezes nothing.
    It goes when the holder is closed or merged."""
    reason = _check_reason(reason)
    owners = freeze_owners(fetch_comments(owner, name, number), now)
    if not owners:
        raise GhError(f"no freeze is in force on #{number}; nothing was posted")
    if by not in owners and not gh_records.is_maintainer_hold_owner(by):
        raise GhError(f"the freeze on #{number} is owned by `{'`, `'.join(sorted(owners))}`; "
                      "only an owner, or a maintainer from their own account, can "
                      "release it. Nothing was posted")
    line = f"FREEZE-RELEASED by={by} reason={reason}"
    _comment(owner, name, number, line)
    left = freeze_owners(fetch_comments(owner, name, number), queue_pr.utc_now())
    if left:
        raise GhError(f"posted `{line}` on #{number}, but a freeze is still in force there, "
                      f"owned by `{'`, `'.join(sorted(left))}` (another owner's, or "
                      "`by=maintainer` typed from another account)")
    return line


def status(owner: str, name: str, now: datetime.datetime) -> int:
    holders = fetch_holders(owner, name)
    frozen = False
    for holder, is_pr in holders:
        state = freeze_in_force(fetch_comments(owner, name, holder), now)
        if state is None:
            print(f"#{holder} carries `{LABEL}` with no FREEZE line in force, which freezes "
                  "nothing.")
            continue
        frozen = True
        freeze_owner, expires, reason, url, admitted = state
        print(f"Frozen by #{holder} until {expires.strftime('%Y-%m-%dT%H:%MZ')} "
              f"(owner={freeze_owner}, {url}): {reason}")
        allowed = ([f"#{holder} itself"] if is_pr else []) + [f"#{n}" for n in sorted(admitted)]
        print("  may be queued: " + (", ".join(allowed) if allowed else "nothing"))
    if not frozen:
        print("The merge queue is not frozen.")
    return 1 if frozen else 0


def _id(value: str) -> str:
    if not ID.fullmatch(value):
        raise argparse.ArgumentTypeError("an ID of letters, digits, '.', '_' or '-'")
    return value


def _pr_number(value: str) -> int:
    if not PR_NUMBER.fullmatch(value):
        raise argparse.ArgumentTypeError("a positive integer (1 to 18 ASCII digits)")
    return int(value)


def _reason(value: str) -> str:
    if _has_control_chars(value) or not any(ch.isalnum() for ch in value):
        raise argparse.ArgumentTypeError("one line of printable text without control characters")
    return value.strip()


def _until(value: str) -> str:
    if (not re.fullmatch(queue_pr.RECORD_TIME, value)
            or _time(value) is None):
        raise argparse.ArgumentTypeError("a UTC time written YYYY-MM-DDTHH:MMZ (optional :SS)")
    return value


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("status", help="report freezes in force")
    starting = commands.add_parser("start", help="label NUMBER and post its FREEZE line")
    starting.add_argument("number", type=_pr_number, help="the pull request or issue that holds it")
    starting.add_argument("--owner", type=_id, required=True, dest="freeze_owner")
    starting.add_argument("--until", type=_until, required=True)
    starting.add_argument("--reason", type=_reason, required=True)
    admitting = commands.add_parser("admit", help="let PR be queued during the freeze on NUMBER")
    admitting.add_argument("number", type=_pr_number)
    admitting.add_argument("pr", type=_pr_number)
    admitting.add_argument("--by", type=_id, required=True)
    admitting.add_argument("--reason", type=_reason, required=True)
    releasing = commands.add_parser("release", help="end the freeze on NUMBER")
    releasing.add_argument("number", type=_pr_number)
    releasing.add_argument("--by", type=_id, required=True)
    releasing.add_argument("--reason", type=_reason, required=True)
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    owner, name = args.repo.split("/", 1)
    try:
        if args.command == "status":
            return status(owner, name, queue_pr.utc_now())
        if args.command == "start":
            line = start(owner, name, args.number, args.freeze_owner, args.until, args.reason,
                         queue_pr.utc_now())
        elif args.command == "admit":
            line = admit(owner, name, args.number, args.pr, args.by, args.reason,
                         queue_pr.utc_now())
        else:
            line = release(owner, name, args.number, args.by, args.reason, queue_pr.utc_now())
    except GhError as error:
        print(f"queue_freeze: {error}", file=sys.stderr)
        return 2
    print(f"Posted on #{args.number}: {line}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
