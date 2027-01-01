"""Regressions for holding Lean builds while `main` builds its first cache on new pins."""

import subprocess
import unittest
from unittest import mock

from scripts.ci import cold_cache_gate as gate

API_ERROR = subprocess.CalledProcessError(1, "gh", stderr="HTTP 502")
MAX_WAIT = 150 * 60
LAST_ROUND = MAX_WAIT - gate.ROUND


def run(*, snapshot=None, pins=False, building=True, costs=(0, 0, 0), deadline=None):
    """Run the gate on a clock simulated from 0; return its result, the sleeps, and the elapsed.

    Each probe gives its constant answer, or the next of a list of answers, raising the exceptions
    among them. `costs` are the seconds the snapshot, pins, and main-build probes each take.
    """
    # Snapshot creation times use the simulated wall clock, starting at 1000.
    clock = [0]

    def probe(answer, cost):
        answers = iter(answer) if isinstance(answer, list) else None

        def call(*_):
            clock[0] += cost
            value = answer if answers is None else next(answers)
            if isinstance(value, Exception) or value is AssertionError:
                raise value
            return value
        return call

    sleeps = []

    def sleep(seconds):
        sleeps.append(seconds)
        clock[0] += seconds

    with mock.patch.object(gate, "snapshot_created", probe(snapshot, costs[0])), \
            mock.patch.object(gate, "changes_pins", probe(pins, costs[1])), \
            mock.patch.object(gate, "main_is_building", probe(building, costs[2])), \
            mock.patch.object(gate.time, "time", lambda: 1000 + clock[0]), \
            mock.patch.object(gate.time, "sleep", sleep), \
            mock.patch.object(gate.time, "monotonic", lambda: clock[0]), \
            mock.patch("builtins.print"):
        result = gate.gate("owner/repo", "lake-0-Linux-X64-t-m",
                           MAX_WAIT if deadline is None else deadline)
    return result, sleeps, clock[0]


class GateTests(unittest.TestCase):
    def test_warm_cache_starts_at_once_without_other_probes(self):
        self.assertEqual(run(snapshot=0, pins=[AssertionError], building=[AssertionError]),
                         (("snapshot exists", 0), [], 0))

    def test_the_bump_itself_is_not_held(self):
        self.assertEqual(run(pins=True), (("this commit changes the pins", 0), [], 0))

    def test_nothing_to_wait_for_when_main_is_idle(self):
        self.assertEqual(run(building=False), (("no main build is running", 0), [], 0))

    def test_waits_until_main_saves_the_snapshot(self):
        self.assertEqual(run(snapshot=[None, None, 1000]),
                         (("snapshot exists", 600), [300, 300], 600))

    def test_first_packages_save_waits_for_the_publisher_to_finish(self):
        # Clock starts at 1000. The save at 1270 happens just before our second poll.
        self.assertEqual(run(snapshot=[None, 1270, 1270], building=[True, True, False]),
                         (("snapshot exists", 360), [300, 60], 360))

    def test_publication_grace_counts_from_save_even_if_first_seen_late(self):
        self.assertEqual(run(snapshot=775), (("snapshot exists", 75), [60, 15], 75))
        self.assertEqual(run(snapshot=1000, pins=True),
                         (("this commit changes the pins", 0), [], 0))
        self.assertEqual(run(snapshot=1001, building=[AssertionError]),
                         (("snapshot exists", 0), [], 0))

    def test_grace_cannot_spend_the_reserved_cold_build_time(self):
        self.assertEqual(run(snapshot=1000, deadline=gate.ROUND + 42),
                         (("no time is left to wait", 42), [42], 42))
        (why, _), _, elapsed = run(snapshot=1000, costs=(60, 60, 60), deadline=gate.ROUND)
        self.assertEqual(why, "no time is left to wait")
        self.assertLessEqual(elapsed, gate.ROUND)

    def test_stops_waiting_when_the_main_build_ends_without_a_snapshot(self):
        self.assertEqual(run(building=[True, True, False]),
                         (("no main build is running", 600), [300, 300], 600))

    def test_the_last_round_of_probes_starts_a_round_before_the_deadline(self):
        (why, waited), sleeps, elapsed = run()
        self.assertEqual((why, waited, elapsed, set(sleeps)),
                         ("no time is left to wait", LAST_ROUND, LAST_ROUND, {300, 120}))

    def test_slow_probes_count_against_the_wait(self):
        # Two 50-second API calls and a 1-second Git probe in every round.
        round_cost = 101
        (why, waited), sleeps, elapsed = run(costs=(50, 1, 50))
        self.assertEqual((why, waited), ("no time is left to wait", elapsed))
        # The last sleep is cut so that the last round starts a full ROUND before the deadline.
        self.assertEqual(elapsed, LAST_ROUND + round_cost)
        self.assertLess(sleeps[-1], gate.POLL)

    def test_the_slowest_probes_still_finish_by_the_deadline(self):
        # Every probe takes its whole 60-second subprocess timeout.
        for deadline in (MAX_WAIT, MAX_WAIT + 59, gate.ROUND, 20 * 60 - 97):
            with self.subTest(deadline=deadline):
                _, _, elapsed = run(costs=(60, 60, 60), deadline=deadline)
                self.assertLessEqual(elapsed, deadline)

    def test_no_probe_starts_with_less_than_a_round_left(self):
        for deadline in (gate.ROUND - 1, 0, -25 * 60):
            with self.subTest(deadline=deadline):
                self.assertEqual(
                    run(snapshot=[AssertionError], costs=(60, 60, 60), deadline=deadline),
                    (("no time is left to wait", 0), [], 0))

    def test_a_transient_error_is_retried(self):
        self.assertEqual(run(snapshot=[API_ERROR, API_ERROR, None, 1000]),
                         (("snapshot exists", 420), [60, 60, 300], 420))

    def test_repeated_errors_let_the_build_start(self):
        self.assertEqual(run(building=[API_ERROR] * 3), (("repeated errors", 120), [60, 60], 120))
        self.assertEqual(run(pins=[ValueError("git diff exited 128")] * 3),
                         (("repeated errors", 120), [60, 60], 120))


CREATED = "2026-11-28T23:15:59Z"


def deadline(event, rules, *, age=0, run=None):
    """Minutes from now to `gate.deadline`, and the API calls made to find it.

    `rules` are the rules of `main` and `run` is this workflow run, created `age` minutes ago by
    the runner's clock; either may be an exception that reading it raises.
    """
    run = {"created_at": CREATED} if run is None else run

    def api(endpoint):
        answer = run if "/actions/runs/7" in endpoint else rules
        if isinstance(answer, Exception):
            raise answer
        return answer

    now = gate.timestamp(CREATED).timestamp() + age * 60
    with mock.patch.object(gate, "gh", side_effect=api) as gh, \
            mock.patch.object(gate.time, "monotonic", lambda: 1000), \
            mock.patch.object(gate.time, "time", lambda: now), \
            mock.patch("builtins.print"):
        return (gate.deadline("owner/repo", event, "7") - 1000) / 60, gh.call_count


def queue_rule(minutes):
    return [{"type": "deletion"},
            {"type": "merge_queue", "parameters": {"check_response_timeout_minutes": minutes}}]


class DeadlineTests(unittest.TestCase):
    def test_a_pull_request_has_a_fixed_wait_and_calls_no_api(self):
        self.assertEqual(deadline("pull_request", AssertionError(), age=25), (300, 0))

    def test_a_merge_group_leaves_time_for_a_cold_build_before_the_queue_timeout(self):
        self.assertEqual(deadline("merge_group", queue_rule(360)), (200, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180)), (20, 2))

    def test_time_before_the_gate_started_counts_against_a_merge_group(self):
        self.assertEqual(deadline("merge_group", queue_rule(180), age=5), (15, 2))
        self.assertEqual(deadline("merge_group", queue_rule(360), age=25), (175, 2))
        # The whole allowance was spent before the gate started: the deadline has passed.
        self.assertEqual(deadline("merge_group", queue_rule(180), age=25), (-5, 2))

    def test_a_runner_clock_behind_the_run_does_not_lengthen_the_wait(self):
        self.assertEqual(deadline("merge_group", queue_rule(180), age=-10), (20, 2))

    def test_a_merge_group_is_not_held_when_the_timeout_is_too_short(self):
        self.assertEqual(deadline("merge_group", queue_rule(120)), (-40, 2))

    def test_a_merge_group_is_not_held_when_the_deadline_cannot_be_established(self):
        self.assertEqual(deadline("merge_group", [{"type": "deletion"}]), (0, 1))
        self.assertEqual(deadline("merge_group", API_ERROR), (0, 1))
        self.assertEqual(deadline("merge_group", queue_rule(180), run=API_ERROR), (0, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180), run={}), (0, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180), run={"created_at": "soon"}),
                         (0, 2))

    def test_a_merge_group_whose_gate_started_late_is_released_without_probing(self):
        # 25 minutes passed before the gate started, against a 20-minute allowance.
        minutes, _ = deadline("merge_group", queue_rule(180), age=25)
        self.assertEqual(run(snapshot=[AssertionError], deadline=minutes * 60),
                         (("no time is left to wait", 0), [], 0))

    def test_a_merge_group_whose_gate_started_late_keeps_the_cold_build_reserve(self):
        # 5 minutes passed before the gate started, and every probe takes its whole timeout.
        minutes, _ = deadline("merge_group", queue_rule(180), age=5)
        (why, _), _, elapsed = run(costs=(60, 60, 60), deadline=minutes * 60)
        self.assertEqual(why, "no time is left to wait")
        self.assertLessEqual(5 * 60 + elapsed + gate.COLD_BUILD + gate.MARGIN, 180 * 60)


class HardeningTests(unittest.TestCase):
    def test_snapshot_created_url_encodes_prefix(self):
        captured = []

        def fake_gh(endpoint):
            captured.append(endpoint)
            return {"actions_caches": [{"created_at": CREATED}]}

        prefix = "lake-0&per_page=100#frag+a b/c%20"
        with mock.patch.object(gate, "gh", side_effect=fake_gh):
            self.assertEqual(gate.snapshot_created("owner/repo", prefix),
                             gate.timestamp(CREATED).timestamp())
        self.assertEqual(
            captured,
            [
                "repos/owner/repo/actions/caches?ref=refs/heads/main&per_page=1"
                "&key=lake-0%26per_page%3D100%23frag%2Ba%20b%2Fc%2520"
            ],
        )

    def test_absent_or_malformed_cache_metadata(self):
        for caches, failed in (([], False), ([{"created_at": None}], True)):
            with self.subTest(caches=caches), \
                    mock.patch.object(gate, "gh", return_value={"actions_caches": caches}), \
                    mock.patch.object(gate, "changes_pins", return_value=True):
                self.assertEqual(gate.should_wait("owner/repo", "lake-packages")[0], failed)

    def test_precheck_waits_only_for_a_push_active_at_the_save(self):
        cache = {"actions_caches": [{"created_at": "2027-01-01T09:33:47.156056Z"}]}
        now = gate.timestamp("2027-01-01T09:34:28Z").timestamp()
        for status, start, wait in (
                ("in_progress", "2027-01-01T09:20:39Z", True),
                ("completed", "2027-01-01T09:20:39Z", False),
                ("queued", None, False),
                ("in_progress", "2027-01-01T09:34:01Z", False)):
            pushes = {"workflow_runs": [{"status": status, "run_started_at": start}]}
            with self.subTest(status=status, start=start), \
                    mock.patch.object(gate.time, "time", return_value=now), \
                    mock.patch.object(gate, "changes_pins", return_value=False), \
                    mock.patch.object(gate, "gh", side_effect=[cache, pushes]):
                self.assertEqual(gate.should_wait("owner/repo", "lake-packages")[0], wait)

    def test_main_exits_zero_when_required_env_vars_are_missing(self):
        cases = (
            {},
            {"GITHUB_REPOSITORY": "owner/repo", "GITHUB_EVENT_NAME": "pull_request"},
            {"LAKE_KEY_PREFIX": "lake-0", "GITHUB_EVENT_NAME": "pull_request"},
            {"GITHUB_REPOSITORY": "owner/repo", "LAKE_KEY_PREFIX": "lake-0"},
            {
                "GITHUB_REPOSITORY": "owner/repo",
                "LAKE_KEY_PREFIX": "lake-0",
                "GITHUB_EVENT_NAME": "merge_group",
            },
            {
                "GITHUB_REPOSITORY": "   ",
                "LAKE_KEY_PREFIX": "lake-0",
                "GITHUB_EVENT_NAME": "pull_request",
            },
        )
        for env in cases:
            with self.subTest(env=env), \
                    mock.patch.dict(gate.os.environ, env, clear=True), \
                    mock.patch.object(gate, "gate", side_effect=AssertionError("must not probe")), \
                    mock.patch("builtins.print") as mock_print:
                self.assertEqual(gate.main(), 0)
                self.assertTrue(any("missing environment variable" in str(call)
                                    for call in mock_print.call_args_list))

    def test_merge_group_deadline_rejects_empty_or_non_numeric_run_id(self):
        for bad_run_id in ("", "../123", "abc"):
            with self.subTest(run_id=bad_run_id), \
                    mock.patch.object(gate, "gh", side_effect=AssertionError("must not call gh")), \
                    mock.patch.object(gate.time, "monotonic", lambda: 1000), \
                    mock.patch("builtins.print"):
                self.assertEqual(gate.deadline("owner/repo", "merge_group", bad_run_id), 1000)

    def test_should_wait_skips_redundant_gate_when_warm_or_no_main_build(self):
        env = {"GITHUB_REPOSITORY": "owner/repo", "LAKE_KEY_PREFIX": "lake-packages-0"}
        for snapshot, pins, building, expected in (
            (0, False, True, "needed=false\n"),
            (None, True, True, "needed=false\n"),
            (None, False, False, "needed=false\n"),
            (None, False, True, "needed=true\n"),
            (API_ERROR, False, True, "needed=true\n"),
            (None, API_ERROR, True, "needed=true\n"),
            (None, False, API_ERROR, "needed=true\n"),
        ):
            def call_or_raise(val):
                if isinstance(val, Exception):
                    raise val
                return val

            with self.subTest(snapshot=snapshot, pins=pins, building=building):
                lines = []
                with mock.patch.dict(gate.os.environ, env, clear=True), \
                        mock.patch.object(gate, "snapshot_created",
                                          lambda *_, v=snapshot: call_or_raise(v)), \
                        mock.patch.object(gate, "changes_pins",
                                          lambda v=pins: call_or_raise(v)), \
                        mock.patch.object(gate, "main_is_building",
                                          lambda *_, v=building: call_or_raise(v)), \
                        mock.patch("builtins.print",
                                   side_effect=lambda *a, file=None, **kw:
                                   lines.append(a[0]) if file is None else None):
                    self.assertEqual(gate.main(["--should-wait"]), 0)
                self.assertEqual("".join(f"{x}\n" for x in lines), expected)
        for missing_env in ({}, {"GITHUB_REPOSITORY": "owner/repo"}, {"LAKE_KEY_PREFIX": "lake-packages-0"}):
            with self.subTest(env=missing_env), \
                    mock.patch.dict(gate.os.environ, missing_env, clear=True), \
                    mock.patch.object(gate, "snapshot_created", side_effect=AssertionError("must not probe")):
                lines = []
                with mock.patch("builtins.print",
                                side_effect=lambda *a, file=None, **kw:
                                lines.append(a[0]) if file is None else None):
                    self.assertEqual(gate.main(["--should-wait"]), 0)
                self.assertEqual("".join(f"{x}\n" for x in lines), "needed=true\n")
        with self.assertRaises(SystemExit):
            gate.main(["--bad"])


if __name__ == "__main__":
    unittest.main()
