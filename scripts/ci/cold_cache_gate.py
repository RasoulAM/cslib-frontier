#!/usr/bin/env python3
"""Hold a pull-request or merge-group Lean build while `main` builds its first cache on new pins.

After a pin change the first successful build of `main` saves its dependencies to the
`.lake/packages` Actions cache. It publishes the Frontier modules in separate jobs afterwards.
For the first five minutes after the save, allow a push already running at save time to finish.
This is a timing hint, not proof of publication. See scripts/cache/README.md.

`--should-wait` in `select-checks` skips the wait job when the snapshot is ready, the commit
changes pins or there is no relevant push. Missing inputs or probe errors enable the wait job.
The job uses the same probes, starting the build on repeated errors or at the existing deadline.
Needs `gh` with `actions: read`.

A build released at the deadline may still need to compile from scratch. A merge group must
still finish that build before the merge queue's check timeout fails it, so its deadline is that
timeout less COLD_BUILD and MARGIN, counted from the creation of this workflow run. Time the group
spent before the gate started (`select-checks`, waiting for a runner, checkout) therefore shortens
the wait. The timeout is read from the rules of `main`: at 180 minutes a group is held until 20
minutes after its run was created, and at GitHub's maximum of 360 until 200 minutes after, which
is longer than the 183 minutes `main` took to save the first snapshot after #7736.
"""
import os
import subprocess
import sys
import time
from urllib.parse import quote

try:
    from scripts.ci.cancel_stale_merge_groups import (ACTIVE, WORKFLOW, Error, gh, reason,
                                                      timestamp)
except ModuleNotFoundError:
    from cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason, timestamp

# The slowest from-scratch merge-group run after the toolchain bump in #7736, queueing included.
COLD_BUILD = 140 * 60
MARGIN = 20 * 60
# Pull requests have no check timeout. This is under the six-hour limit on a hosted job.
PULL_REQUEST_WAIT = 300 * 60
POLL = 5 * 60
PUBLICATION_GRACE = 5 * 60
RETRY = 60
MAX_ERRORS = 3
# The longest a round of probes can take: three subprocesses, each with a 60-second timeout.
ROUND = 3 * 60


def snapshot_created(repository: str, prefix: str) -> float | None:
    """Creation time of the matching main packages entry, or None before it is saved."""
    caches = gh(f"repos/{repository}/actions/caches?ref=refs/heads/main&per_page=1"
                f"&key={quote(prefix, safe='')}")["actions_caches"]
    if not caches:
        return None
    created = caches[0]["created_at"]
    if not isinstance(created, str):
        raise ValueError("invalid package cache creation time")
    return timestamp(created).timestamp()


def main_is_building(repository: str, saved: float | None = None) -> bool:
    """A later push cannot be the one that saved the packages."""
    runs = gh(f"repos/{repository}/actions/workflows/{WORKFLOW}/runs"
              "?branch=main&event=push&per_page=10")["workflow_runs"]
    for run in runs:
        if run["status"] not in ACTIVE:
            continue
        if saved is None:
            return True
        started = run.get("run_started_at")
        if isinstance(started, str) and timestamp(started).timestamp() <= saved:
            return True
    return False


def probe(repository: str, prefix: str) -> tuple[str, float]:
    """Reason and seconds to the next probe. Zero means start the build now."""
    saved = snapshot_created(repository, prefix)
    if saved is not None and not 0 <= time.time() - saved < PUBLICATION_GRACE:
        return "snapshot exists", 0
    if changes_pins():
        return "this commit changes the pins", 0
    if not main_is_building(repository, saved):
        return ("no main build is running" if saved is None else "snapshot exists"), 0
    if saved is None:
        return "no main snapshot yet and a main build is running", POLL
    # Anchor the grace period to the save, not the first probe to notice it.
    remaining = saved + PUBLICATION_GRACE - time.time()
    if remaining <= 0:
        return "snapshot exists", 0
    return "waiting for main to publish Frontier modules", min(RETRY, remaining)


def changes_pins() -> bool:
    """Whether HEAD differs from its first parent in the toolchain or the manifest."""
    status = subprocess.run(
        ["git", "diff", "--quiet", "HEAD^1", "HEAD", "--", "lean-toolchain", "lake-manifest.json"],
        capture_output=True, timeout=60).returncode
    if status not in (0, 1):
        raise ValueError(f"git diff exited {status}")
    return status == 1


def queue_timeout(repository: str) -> int:
    """The merge queue's check timeout for `main`, in seconds."""
    for rule in gh(f"repos/{repository}/rules/branches/main"):
        if rule["type"] == "merge_queue":
            return rule["parameters"]["check_response_timeout_minutes"] * 60
    raise ValueError("main has no merge queue rule")


def deadline(repository: str, event: str, run_id: str) -> float:
    """The `time.monotonic()` value by which a build for `event` must start.

    For a merge group it is counted from the creation of the workflow run `run_id`, and it is the
    present when it cannot be established, so that the group is not held. See the module docstring.
    """
    if event != "merge_group":
        return time.monotonic() + PULL_REQUEST_WAIT
    if not run_id or not run_id.isascii() or not run_id.isdigit():
        print(f"Could not establish the merge group's deadline: invalid run id {run_id!r}")
        return time.monotonic()
    try:
        budget = queue_timeout(repository) - COLD_BUILD - MARGIN
        created = timestamp(gh(f"repos/{repository}/actions/runs/{run_id}")["created_at"])
        return time.monotonic() + budget - max(0, time.time() - created.timestamp())
    except Error as error:
        print(f"Could not establish the merge group's deadline: {reason(error)}")
        return time.monotonic()


def gate(repository: str, prefix: str, deadline: float) -> tuple[str, int]:
    """Wait as the module docstring describes; return why the build may start and the wait.

    `deadline` is a `time.monotonic()` value. No round of probes starts less than ROUND before it,
    so the gate returns by the deadline, and without probing when less than ROUND is left.
    """
    start = time.monotonic()
    last_round = deadline - ROUND
    errors = 0
    while time.monotonic() <= last_round:
        try:
            why, step = probe(repository, prefix)
            if not step:
                return why, int(time.monotonic() - start)
            errors = 0
        except Error as error:
            errors += 1
            print(f"Probe failed ({errors} of {MAX_ERRORS}): {reason(error)}")
            if errors == MAX_ERRORS:
                return "repeated errors", int(time.monotonic() - start)
            why, step = "retrying after probe failure", RETRY
        now = time.monotonic()
        if now >= last_round:
            break
        print(f"{why} ({int(now - start) // 60} min elapsed).", flush=True)
        time.sleep(min(step, last_round - now))
    return "no time is left to wait", int(time.monotonic() - start)


def should_wait(repository: str, prefix: str) -> tuple[bool, str]:
    """Return whether `cold-cache-gate` must wait and why."""
    if not repository or not prefix:
        return True, "missing environment variable(s)"
    try:
        why, step = probe(repository, prefix)
        return bool(step), why
    except Error as error:
        return True, f"probe failed: {reason(error)}"


def main(argv: list[str] | None = None) -> int:
    repository = os.environ.get("GITHUB_REPOSITORY", "").strip()
    prefix = os.environ.get("LAKE_KEY_PREFIX", "").strip()
    if argv == ["--should-wait"]:
        wait, why = should_wait(repository, prefix)
        print(f"Cold-cache gate needed={str(wait).lower()}: {why}", file=sys.stderr)
        print(f"needed={str(wait).lower()}")
        return 0
    if argv:
        raise SystemExit(f"error: unknown arguments: {' '.join(argv)}")
    event = os.environ.get("GITHUB_EVENT_NAME", "").strip()
    run_id = os.environ.get("GITHUB_RUN_ID", "").strip()
    missing = [
        name for name, value in (
            ("GITHUB_REPOSITORY", repository),
            ("LAKE_KEY_PREFIX", prefix),
            ("GITHUB_EVENT_NAME", event),
        )
        if not value
    ]
    if event == "merge_group" and not run_id:
        missing.append("GITHUB_RUN_ID")
    if missing:
        print(
            "Lean build may start: missing environment variable(s) "
            f"{', '.join(missing)} (waited 0 min)."
        )
        return 0
    why, waited = gate(repository, prefix, deadline(repository, event, run_id))
    notice = "::notice title=Cold-cache gate::" if waited >= RETRY else ""
    print(f"{notice}Lean build may start: {why} (waited {waited // 60} min).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
