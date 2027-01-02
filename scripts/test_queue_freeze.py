"""Offline tests for scripts/queue_freeze.py and its hook in scripts/queue_pr.py."""

from __future__ import annotations

import contextlib
import datetime
import io
import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import queue_freeze  # noqa: E402
import queue_pr  # noqa: E402
from test_queue_pr import SHA, check_run, pr  # noqa: E402

NOW = datetime.datetime(2026, 12, 7, 12, 0, tzinfo=datetime.timezone.utc)
FREEZE = "FREEZE owner=bump-1 until=2026-12-07T18:00Z reason=pin bump #7"


def post(body: str, posted: str = "2026-12-07T11:00:00Z", author: str = "alice",
         writer: bool = True) -> queue_pr.ReviewPost:
    return queue_pr.ReviewPost(f"https://example.test/{posted}", posted, body, author, writer)


class FreezeInForceTests(unittest.TestCase):
    def state(self, *posts: queue_pr.ReviewPost):
        return queue_freeze.freeze_in_force(list(posts), NOW)

    def test_a_line_from_a_writer_is_in_force_until_its_time(self) -> None:
        owner, expires, reason, _, admitted = self.state(post(f"Window.\n\n**{FREEZE}"))
        self.assertEqual((owner, reason, admitted), ("bump-1", "pin bump #7", frozenset()))
        self.assertEqual(expires, NOW.replace(hour=18))
        self.assertIsNone(queue_freeze.freeze_in_force([post(FREEZE)], NOW.replace(hour=18)))

    def test_lines_that_do_not_count(self) -> None:
        for name, body, writer in (("no write access", FREEZE, False),
                                   ("fenced", f"```\n{FREEZE}\n```", True),
                                   ("not a whole line", f"see {FREEZE}", True),
                                   ("no time", "FREEZE owner=a until=later reason=x", True),
                                   ("no calendar time",
                                    "FREEZE owner=a until=2026-13-45T00:00Z reason=x", True),
                                   ("inside a longer fence",
                                    f"````\n```\nquoted\n```\n{FREEZE}\n````", True),
                                   ("inside a 5-space list-item fence",
                                    f"1. Note:\n   - Example:\n     ```text\n     {FREEZE}\n     ```\n",
                                    True)):
            with self.subTest(name):
                self.assertIsNone(self.state(post(body, writer=writer)))

    def test_inline_triple_backticks_do_not_hide_a_freeze_and_list_fenced_release_is_ignored(self) -> None:
        # Line-leading inline triple-backtick span and top-level 4-space fence do not swallow FREEZE.
        for prefix in ("```FREEZE``` note", "    ```"):
            with self.subTest(prefix=prefix):
                state = self.state(post(f"{prefix}\n\n{FREEZE}\n"))
                self.assertIsNotNone(state)
                assert state is not None
                self.assertEqual(state[0], "bump-1")
        # A 5-space list-item fenced FREEZE-RELEASED must not release an active freeze.
        quoted_release = post(
            "1. Note:\n"
            "   - To release later, post:\n"
            "     ```text\n"
            "     FREEZE-RELEASED by=bump-1 reason=example\n"
            "     ```\n",
            "2026-12-07T11:30:00Z",
        )
        self.assertIsNotNone(self.state(post(FREEZE), quoted_release))

    def test_a_line_binds_for_at_most_the_lease(self) -> None:
        long = "FREEZE owner=a until=2026-12-30T00:00Z reason=x"
        _, expires, *_ = self.state(post(long, "2026-12-07T01:00:00Z"))
        self.assertEqual(expires, NOW.replace(hour=13))
        self.assertIsNone(self.state(post(long, "2026-12-06T23:00:00Z")))
        renewed = self.state(post(long, "2026-12-06T23:00:00Z"), post(FREEZE))
        self.assertEqual(renewed[1], NOW.replace(hour=18))

    def test_release_by_the_owner_or_from_the_maintainer_account(self) -> None:
        later = "2026-12-07T11:30:00Z"
        for name, body, author, writer, released in (
                ("owner", "FREEZE-RELEASED by=bump-1 reason=landed", "bob", True, True),
                ("another id", "FREEZE-RELEASED by=other reason=x", "bob", True, False),
                ("no write access", "FREEZE-RELEASED by=bump-1 reason=x", "eve", False, False),
                ("maintainer's account", "FREEZE-RELEASED by=maintainer reason=x",
                 queue_pr.MAINTAINER_LOGIN, True, True),
                ("the word from another account", "FREEZE-RELEASED by=maintainer reason=x",
                 "bob", True, False)):
            with self.subTest(name):
                state = self.state(post(FREEZE), post(body, later, author, writer))
                self.assertEqual(state is None, released)
        earlier = post("FREEZE-RELEASED by=bump-1 reason=old", "2026-12-07T10:00:00Z")
        self.assertIsNotNone(self.state(earlier, post(FREEZE)))

    def test_admissions_count_from_writers_until_a_release(self) -> None:
        admit = post("FREEZE-ADMIT #9 by=bump-1 reason=fix needed first", "2026-12-07T11:10:00Z")
        ignored = post("FREEZE-ADMIT #8 by=bump-1 reason=x", "2026-12-07T11:11:00Z", writer=False)
        self.assertEqual(self.state(post(FREEZE), admit, ignored)[4], frozenset({9}))
        again = (post(FREEZE, "2026-12-07T09:00:00Z"),
                 post("FREEZE-ADMIT #9 by=bump-1 reason=x", "2026-12-07T09:10:00Z"),
                 post("FREEZE-RELEASED by=bump-1 reason=paused", "2026-12-07T09:20:00Z"),
                 post(FREEZE))
        self.assertEqual(self.state(*again)[4], frozenset())

    def test_admissions_last_for_one_window_and_its_renewals(self) -> None:
        short = "FREEZE owner=bump-1 until=2026-12-07T{}Z reason=x"
        admit = post("FREEZE-ADMIT #9 by=bump-1 reason=x", "2026-12-07T08:10:00Z")
        # Renewed at 08:30 while the 09:00 line was in force: one window, the admission stays.
        renewed = self.state(post(short.format("09:00"), "2026-12-07T08:00:00Z"), admit,
                             post(FREEZE, "2026-12-07T08:30:00Z"))
        self.assertEqual(renewed[4], frozenset({9}))
        # The 09:00 line lapsed before the next one at 11:00: a new window, without it.
        lapsed = self.state(post(short.format("09:00"), "2026-12-07T08:00:00Z"), admit,
                            post(FREEZE, "2026-12-07T11:00:00Z"))
        self.assertEqual(lapsed[4], frozenset())
        # An admission posted while nothing is frozen admits nothing later.
        early = self.state(admit, post(FREEZE, "2026-12-07T11:00:00Z"))
        self.assertEqual(early[4], frozenset())

    def test_each_owner_has_its_own_freeze_admissions_and_release(self) -> None:
        second = post("FREEZE owner=bump-2 until=2026-12-07T20:00Z reason=next",
                      "2026-12-07T11:05:00Z")
        admit_1 = post("FREEZE-ADMIT #9 by=bump-1 reason=x", "2026-12-07T11:10:00Z")
        admit_2 = post("FREEZE-ADMIT #9 by=bump-2 reason=x", "2026-12-07T11:20:00Z")
        release_1 = post("FREEZE-RELEASED by=bump-1 reason=landed", "2026-12-07T11:30:00Z")
        both = [post(FREEZE), second, admit_1]
        self.assertEqual(queue_freeze.freeze_owners(both, NOW), {"bump-1", "bump-2"})
        # Admitted by one owner only: still refused while the other's freeze is in force.
        self.assertEqual(self.state(*both)[4], frozenset())
        self.assertEqual(self.state(*both, admit_2)[4], frozenset({9}))
        # The first owner's release ends its freeze and its admission, not the second's.
        owner, _, _, _, admitted = self.state(*both, release_1)
        self.assertEqual((owner, admitted), ("bump-2", frozenset()))
        # An admission in another owner's name, or in the name of no owner, admits nothing.
        stranger = post("FREEZE-ADMIT #9 by=someone reason=x", "2026-12-07T11:10:00Z")
        self.assertEqual(self.state(post(FREEZE), stranger)[4], frozenset())

    def test_admit_bounds_ascii_pr_numbers_and_never_crashes_on_huge_digits(self) -> None:
        huge = "9" * 5000
        bad_admits = [
            post(f"FREEZE-ADMIT #{huge} by=bump-1 reason=dos", "2026-12-07T11:10:00Z"),
            post("FREEZE-ADMIT #0 by=bump-1 reason=zero", "2026-12-07T11:11:00Z"),
            post("FREEZE-ADMIT #012 by=bump-1 reason=leading-zero", "2026-12-07T11:12:00Z"),
            post(f"FREEZE-ADMIT #{'9' * 19} by=bump-1 reason=too-long", "2026-12-07T11:13:00Z"),
            post("FREEZE-ADMIT #١٢ by=bump-1 reason=unicode-digits", "2026-12-07T11:14:00Z"),
            post("FREEZE-ADMIT #² by=bump-1 reason=superscript", "2026-12-07T11:15:00Z"),
        ]
        max_18 = 999_999_999_999_999_999
        good = post(f"FREEZE-ADMIT #{max_18} by=bump-1 reason=ok", "2026-12-07T11:16:00Z")
        state = self.state(post(FREEZE), *bad_admits)
        self.assertIsNotNone(state)
        assert state is not None
        self.assertEqual(state[4], frozenset())
        with_good = self.state(post(FREEZE), *bad_admits, good)
        self.assertIsNotNone(with_good)
        assert with_good is not None
        self.assertEqual(with_good[4], frozenset({max_18}))


class RefusalTests(unittest.TestCase):
    def freeze(self, is_pr: bool = True, admitted=frozenset()) -> queue_freeze.Freeze:
        return queue_freeze.Freeze(7, is_pr, "bump-1", NOW.replace(hour=18), "pin bump",
                                   "https://example.test/c", admitted)

    def test_other_pull_requests_are_refused(self) -> None:
        message = queue_freeze.refusal([self.freeze()], 12)
        for part in ("frozen by #7 until 2026-12-07T18:00Z", "owner=bump-1", "pin bump",
                     "FREEZE-ADMIT #12"):
            self.assertIn(part, message)
        self.assertIsNone(queue_freeze.refusal([], 12))

    def test_the_holder_and_admitted_pull_requests_pass(self) -> None:
        self.assertIsNone(queue_freeze.refusal([self.freeze()], 7))
        self.assertIsNone(queue_freeze.refusal([self.freeze(admitted=frozenset({12}))], 12))
        self.assertTrue(queue_freeze.holds([self.freeze()], 7))
        self.assertFalse(queue_freeze.holds([self.freeze()], 12))

    def test_an_issue_holder_is_not_a_pull_request_with_that_number(self) -> None:
        self.assertFalse(queue_freeze.holds([self.freeze(is_pr=False)], 7))
        self.assertIsNone(queue_freeze.refusal([self.freeze(is_pr=False, admitted={7})], 7))

    def test_a_second_freeze_still_refuses_what_the_first_admits(self) -> None:
        other = self.freeze()._replace(holder=8)
        self.assertIn("#8", queue_freeze.refusal([self.freeze(admitted={12}), other], 12))


class GitHubTests(unittest.TestCase):
    def test_holders_and_comments_are_read_with_permissions(self) -> None:
        items = [{"number": 9}, {"number": 7, "pull_request": {}}]
        comments = [{"html_url": "u", "created_at": "2026-12-07T11:00:00Z", "body": FREEZE,
                     "user": {"login": "alice"}},
                    {"html_url": "v", "created_at": "2026-12-07T11:05:00Z", "body": FREEZE,
                     "user": {"login": "eve"}}]
        with patch.object(queue_pr, "gh_rest_items", side_effect=[items, comments]) as rest, \
             patch.object(queue_pr, "has_write_access", side_effect=lambda *a: a[2] == "alice"):
            self.assertEqual(queue_freeze.fetch_holders("o", "r"), [(7, True), (9, False)])
            posts = queue_freeze.fetch_comments("o", "r", 7)
        self.assertIn("labels=queue-freeze&state=open", rest.call_args_list[0].args[0])
        self.assertEqual([(p.author, p.writer) for p in posts], [("alice", True), ("eve", False)])

    def test_bot_comments_skip_permission_lookup(self) -> None:
        comments = [{"html_url": "u", "created_at": "2026-12-07T11:00:00Z", "body": FREEZE,
                     "user": {"login": "Copilot", "type": "Bot"}},
                    {"html_url": "u2", "created_at": "2026-12-07T11:02:00Z", "body": FREEZE,
                     "user": {"login": "cslib-frontier-auto-reviewer[bot]", "type": "Bot"}},
                    {"html_url": "v", "created_at": "2026-12-07T11:05:00Z", "body": "ok",
                     "user": {"login": "alice", "type": "User"}},
                    {"html_url": "w", "created_at": "2026-12-07T11:10:00Z", "body": "hi",
                     "user": {"login": "eve"}}]
        with patch.object(queue_pr, "gh_rest_items", return_value=comments), \
             patch.object(queue_pr, "has_write_access",
                          side_effect=lambda *a: a[2] == "alice") as lookup:
            posts = queue_freeze.fetch_comments("cslib-community", "cslib-frontier", 7)
        self.assertEqual([(p.author, p.writer) for p in posts], [
            ("Copilot", False),
            ("cslib-frontier-auto-reviewer[bot]", False),
            ("alice", True),
            ("eve", False),
        ])
        self.assertEqual([c.args for c in lookup.call_args_list],
                         [("cslib-community", "cslib-frontier", "alice"),
                          ("cslib-community", "cslib-frontier", "eve")])
        self.assertIsNone(queue_freeze.freeze_in_force(posts, NOW))

    def test_optional_seconds_and_multi_maintainer_freeze_release(self) -> None:
        with_sec = post("FREEZE owner=bump-1 until=2026-12-07T18:00:30Z reason=pin bump")
        state = queue_freeze.freeze_in_force([with_sec], NOW)
        self.assertIsNotNone(state)
        assert state is not None
        self.assertEqual(state[1], NOW.replace(hour=18, second=30))
        rel = post("FREEZE-RELEASED by=maintainer reason=override", "2026-12-07T11:30:00Z",
                   author="jessealama")
        self.assertIsNone(queue_freeze.freeze_in_force([with_sec, rel], NOW))

    def test_active_freezes_skips_a_stale_label(self) -> None:
        with patch.object(queue_freeze, "fetch_holders", return_value=[(7, True), (9, False)]), \
             patch.object(queue_freeze, "fetch_comments",
                          side_effect=[[post(FREEZE)], [post("no record")]]):
            freezes = queue_freeze.active_freezes("o", "r", NOW)
        self.assertEqual([(f.holder, f.owner) for f in freezes], [(7, "bump-1")])

    def test_every_holder_is_judged_at_one_time_after_the_last_read(self) -> None:
        # The lease of #7 ends at 18:00, and the clock passes it while another labelled holder
        # is being read. Whichever is read first, #7's freeze is no longer in force.
        for order in ([(7, True), (9, False)], [(9, False), (7, True)]):
            clock = [NOW]

            def comments(owner, name, number, clock=clock):
                if number == 9:
                    clock[0] = NOW.replace(hour=19)
                return [post(FREEZE)] if number == 7 else []

            with self.subTest(order=order), \
                 patch.object(queue_freeze, "fetch_holders", return_value=order), \
                 patch.object(queue_freeze, "fetch_comments", side_effect=comments), \
                 patch.object(queue_pr, "utc_now", side_effect=lambda clock=clock: clock[0]):
                self.assertEqual(queue_freeze.active_freezes("o", "r"), [])

    def test_nothing_labelled_costs_one_request(self) -> None:
        with patch.object(queue_pr, "gh_rest_items", return_value=[]) as rest:
            self.assertEqual(queue_freeze.active_freezes("o", "r", NOW), [])
        self.assertEqual(rest.call_count, 1)


class CommandTests(unittest.TestCase):
    def run_main(self, *argv: str, results=None) -> tuple[int, str, list[list[str]]]:
        calls: list[list[str]] = []

        def run(command, **_):
            calls.append(command)
            return (results or {}).get(len(calls), subprocess.CompletedProcess(command, 0, "{}", ""))

        out = io.StringIO()
        with patch.object(queue_freeze.subprocess, "run", side_effect=run), \
             patch.object(queue_pr, "utc_now", return_value=NOW), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = queue_freeze.main(list(argv))
        return code, out.getvalue(), calls

    def test_start_labels_and_posts_the_line(self) -> None:
        exists = subprocess.CompletedProcess([], 1, json.dumps(
            {"errors": [{"code": "already_exists"}]}), "gh: Validation Failed (HTTP 422)")
        code, out, calls = self.run_main(
            "start", "7", "--owner", "bump-1", "--until", "2026-12-07T18:00Z",
            "--reason", "pin bump #7", results={1: exists})
        self.assertEqual(code, 0, out)
        self.assertIn(f"Posted on #7: {FREEZE}", out)
        self.assertIn("repos/cslib-community/cslib-frontier/issues/7/labels", calls[1])
        self.assertTrue(calls[2][-1].startswith(f"body={FREEZE}\n"))
        posted = post(calls[2][-1].removeprefix("body="))
        self.assertEqual(queue_freeze.freeze_in_force([posted], NOW)[0], "bump-1")

    def test_start_refuses_a_time_beyond_the_lease_or_in_the_past(self) -> None:
        for until in ("2026-12-08T00:01Z", "2026-12-07T12:00Z"):
            code, out, calls = self.run_main("start", "7", "--owner", "a", "--until", until,
                                             "--reason", "x")
            self.assertEqual((code, calls), (2, []), out)

    def command(self, *argv: str, reads):
        """Run a command against a holder whose successive comment reads are `reads`."""
        out, calls = io.StringIO(), []

        def run(command, **_):
            calls.append(command)
            return subprocess.CompletedProcess(command, 0, "{}", "")

        with patch.object(queue_freeze, "fetch_comments", side_effect=list(reads)), \
             patch.object(queue_freeze.subprocess, "run", side_effect=run), \
             patch.object(queue_pr, "utc_now", return_value=NOW), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = queue_freeze.main(list(argv))
        return code, out.getvalue(), calls

    def release(self, by: str, *reads):
        return self.command("release", "7", "--by", by, "--reason", "landed", reads=reads)

    def test_admit_posts_the_line_only_for_an_owner_in_force(self) -> None:
        code, out, calls = self.command("admit", "7", "12", "--by", "bump-1", "--reason", "fix",
                                        reads=[[post(FREEZE)]])
        self.assertEqual(code, 0, out)
        self.assertEqual(calls[0][-1], "body=FREEZE-ADMIT #12 by=bump-1 reason=fix")
        for reads in ([[post(FREEZE)]], [[]]):
            code, out, calls = self.command("admit", "7", "12", "--by", "other", "--reason",
                                            "fix", reads=reads)
            self.assertEqual((code, calls), (2, []), out)
            self.assertIn("owns no freeze in force", out)

    def test_release_by_the_owner_posts_the_line_and_never_removes_the_label(self) -> None:
        line = "FREEZE-RELEASED by=bump-1 reason=landed"
        done = [post(FREEZE), post(line, "2026-12-07T11:30:00Z")]
        code, out, calls = self.release("bump-1", [post(FREEZE)], done)
        self.assertEqual(code, 0, out)
        self.assertEqual([call[-1] for call in calls], [f"body={line}"])
        self.assertFalse(any("DELETE" in call for call in calls))

    def test_no_command_can_hide_a_freeze_started_during_a_release(self) -> None:
        # Discovery goes through the label alone, so no command may ever remove it: a freeze
        # that another owner starts while this one is released must stay discoverable at every
        # moment, also when a later read fails.
        line = post("FREEZE-RELEASED by=bump-1 reason=landed", "2026-12-07T11:30:00Z")
        other = post("FREEZE owner=bump-2 until=2026-12-07T18:00Z reason=next",
                     "2026-12-07T11:29:00Z")
        code, out, calls = self.release("bump-1", [post(FREEZE)], [post(FREEZE), other, line])
        self.assertEqual(code, 2, out)
        self.assertIn("still in force there, owned by `bump-2`", out)
        failing = [[post(FREEZE)], queue_pr.GhError("HTTP 502")]
        code, out, more = self.release("bump-1", *failing)
        self.assertEqual(code, 2, out)
        for call in calls + more:
            self.assertNotIn("DELETE", call)
        source = pathlib.Path(queue_freeze.__file__).read_text()
        self.assertNotIn('"DELETE"', source)

    def test_release_by_another_id_posts_nothing(self) -> None:
        code, out, calls = self.release("someone-else", [post(FREEZE)])
        self.assertEqual((code, calls), (2, []), out)
        self.assertIn("owned by `bump-1`", out)

    def test_the_maintainer_word_from_another_account_is_reported_as_ineffective(self) -> None:
        ignored = post("FREEZE-RELEASED by=maintainer reason=landed", "2026-12-07T11:30:00Z",
                       author="bob")
        code, out, calls = self.release("maintainer", [post(FREEZE)], [post(FREEZE), ignored])
        self.assertEqual(code, 2, out)
        self.assertEqual(len(calls), 1)
        self.assertIn("still in force", out)

    def test_release_without_a_freeze_posts_nothing(self) -> None:
        code, out, calls = self.release("anyone", [])
        self.assertEqual((code, calls), (2, []), out)
        self.assertIn("no freeze is in force on #7", out)

    def test_status_reports_freezes_and_labels_without_one(self) -> None:
        for comments, code, text in (([post(FREEZE)], 1, "Frozen by #7 until 2026-12-07T18:00Z"),
                                     ([], 0, "which freezes nothing")):
            out = io.StringIO()
            with patch.object(queue_freeze, "fetch_holders", return_value=[(7, True)]), \
                 patch.object(queue_freeze, "fetch_comments", return_value=comments), \
                 patch.object(queue_pr, "utc_now", return_value=NOW), \
                 contextlib.redirect_stdout(out):
                self.assertEqual(queue_freeze.main(["status"]), code)
            self.assertIn(text, out.getvalue())

    def test_arguments_are_validated(self) -> None:
        for argv in (["start", "7", "--owner", "a b", "--until", "2026-12-07T18:00Z",
                      "--reason", "x"],
                     ["start", "7", "--owner", "a", "--until", "tomorrow", "--reason", "x"],
                     ["start", "7", "--owner", "a", "--until", "2026-13-45T00:00Z",
                      "--reason", "x"],
                     ["start", "7", "--owner", "a", "--until", "٢٠٢٦-١٢-٠٧T١٨:٠٠Z",
                      "--reason", "x"],
                     ["release", "7", "--by", "a", "--reason", "two\nlines"],
                     ["start", "7", "--owner", "a", "--until", "2026-12-07T18:00Z",
                      "--reason", "pin bump\rFREEZE-RELEASED by=maintainer reason=fake"],
                     ["admit", "7", "12", "--by", "a", "--reason", "bad\x00nul"],
                     ["release", "7", "--by", "a", "--reason", "bad\x1besc"],
                     ["release", "7", "--by", "a", "--reason", "bad\x7fdel"],
                     ["release", "7", "--by", "a", "--reason", "bad\tcontrol"],
                     ["release", "7", "--by", "a", "--reason", "bad\u2028sep"],
                     ["start", "0", "--owner", "a", "--until", "2026-12-07T18:00Z",
                      "--reason", "x"],
                     ["start", "-1", "--owner", "a", "--until", "2026-12-07T18:00Z",
                      "--reason", "x"],
                     ["start", "9" * 5000, "--owner", "a", "--until", "2026-12-07T18:00Z",
                      "--reason", "x"],
                     ["admit", "7", "9" * 5000, "--by", "a", "--reason", "x"],
                     ["admit", "7", "١٢", "--by", "a", "--reason", "x"]):
            with self.subTest(argv), contextlib.redirect_stderr(io.StringIO()), \
                 self.assertRaises(SystemExit):
                queue_freeze.main(argv)

    def test_programmatic_reason_rejects_carriage_return_and_control_chars(self) -> None:
        spoof = "pin bump\rFREEZE-RELEASED by=maintainer reason=fake"
        with patch.object(queue_freeze.subprocess, "run") as run, \
             patch.object(queue_freeze, "fetch_comments", return_value=[post(FREEZE)]):
            for fn, args in (
                (queue_freeze.start, ("o", "r", 7, "bump-1", "2026-12-07T18:00Z", spoof, NOW)),
                (queue_freeze.admit, ("o", "r", 7, 12, "bump-1", spoof, NOW)),
                (queue_freeze.release, ("o", "r", 7, "bump-1", spoof, NOW)),
            ):
                with self.subTest(fn=fn.__name__), self.assertRaises(queue_pr.GhError):
                    fn(*args)
            run.assert_not_called()


class QueueHookTests(unittest.TestCase):
    """`queue_pr.main` asks `freeze_check` just before enqueueing."""

    def run_main(self, *argv: str, check, entry=None, prefix=None):
        out = io.StringIO()
        checks = list(check) if isinstance(check, list) else [check, check]
        with patch.object(queue_pr, "fetch_pr",
                          return_value=pr(check_run(), mergeQueueEntry=entry)), \
             patch.object(queue_pr, "check_queue_prefix", return_value=prefix) as replay, \
             patch.object(queue_pr, "fetch_review_posts", return_value=[
                 post(f"**APPROVE** at {SHA} by rev-a", "2026-12-07T11:00:00Z")]), \
             patch.object(queue_pr, "changes_library", return_value=False), \
             patch.object(queue_pr, "dependency_refusal", return_value=None, create=True), \
             patch.object(queue_pr, "freeze_check", side_effect=checks), \
             patch.object(queue_pr, "gh_graphql", return_value={
                 "enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}) as graphql, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = queue_pr.main(["12", SHA, *argv])
        self.replay = replay
        return code, out.getvalue(), graphql

    def test_a_freeze_refuses_the_enqueue(self) -> None:
        code, out, graphql = self.run_main(check=("the merge queue is frozen by #7", False))
        self.assertEqual(code, 1)
        self.assertIn("#12 not queued: the merge queue is frozen by #7", out)
        graphql.assert_not_called()

    def test_jump_is_only_for_the_holder(self) -> None:
        code, out, graphql = self.run_main("--jump", check=(None, False))
        self.assertEqual(code, 1)
        self.assertIn("`--jump` is only for the pull request that holds a queue freeze", out)
        graphql.assert_not_called()
        code, out, graphql = self.run_main("--jump", check=(None, True))
        self.assertEqual(code, 0, out)
        self.assertIn("jump: true", graphql.call_args.args[0])

    def test_jump_skips_the_replay_of_entries_it_will_pass(self) -> None:
        # The append-order replay would refuse the holder over entries that end up behind it.
        code, out, graphql = self.run_main("--jump", check=(None, True),
                                           prefix="conflicts with #5 ahead in the queue")
        self.assertEqual(code, 0, out)
        self.replay.assert_not_called()
        code, out, graphql = self.run_main(check=(None, True),
                                           prefix="conflicts with #5 ahead in the queue")
        self.assertEqual(code, 1)
        graphql.assert_not_called()

    def test_a_freeze_is_refused_before_the_replay_and_reread_after_it(self) -> None:
        code, out, _ = self.run_main(check=("the merge queue is frozen by #7", False))
        self.replay.assert_not_called()
        started = [(None, False), ("the merge queue is frozen by #7", False)]
        code, out, graphql = self.run_main(check=started)
        self.assertEqual(code, 1)
        self.replay.assert_called_once()
        graphql.assert_not_called()
        lost = [(None, True), (None, False)]
        code, out, graphql = self.run_main("--jump", check=lost)
        self.assertEqual(code, 1)
        self.assertIn("no longer holds a queue freeze", out)
        graphql.assert_not_called()

    def test_a_lease_that_ends_during_the_final_read_does_not_jump(self) -> None:
        # The holder's lease ends at 18:00. The clock passes it while the final gate is reading
        # the holder's comments; the lease must be judged after that read.
        clock = [NOW]
        reads = []

        def comments(owner, name, number):
            reads.append(clock[0])
            if len(reads) == 2:  # the final gate's read
                clock[0] = NOW.replace(hour=19)
            return [post("FREEZE owner=bump-1 until=2026-12-07T18:00Z reason=x")]

        out = io.StringIO()
        with patch.object(queue_pr, "fetch_pr", return_value=pr(check_run())), \
             patch.object(queue_pr, "fetch_review_posts", return_value=[
                 post(f"**APPROVE** at {SHA} by rev-a", "2026-12-07T11:00:00Z")]), \
             patch.object(queue_pr, "changes_library", return_value=False), \
             patch.object(queue_pr, "dependency_refusal", return_value=None, create=True), \
             patch.object(queue_pr, "utc_now", side_effect=lambda: clock[0]), \
             patch.object(queue_freeze, "fetch_holders", return_value=[(12, True)]), \
             patch.object(queue_freeze, "fetch_comments", side_effect=comments), \
             patch.object(queue_pr, "gh_graphql") as graphql, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = queue_pr.main(["12", SHA, "--jump"])
        self.assertEqual(len(reads), 2)
        self.assertEqual(code, 1, out.getvalue())
        self.assertIn("no longer holds a queue freeze", out.getvalue())
        graphql.assert_not_called()

    def test_a_freeze_read_error_reaches_the_cli_handler_when_run_as_a_script(self) -> None:
        ready = json.dumps({"data": {"repository": {"pullRequest": pr(check_run())}}})
        with tempfile.TemporaryDirectory() as tmp:
            fake = pathlib.Path(tmp) / "gh"
            fake.write_text(
                f"#!{sys.executable}\n"
                "import sys\n"
                "joined = ' '.join(sys.argv[1:])\n"
                "if 'enqueuePullRequest' in joined:\n"
                "    sys.exit(99)\n"
                "if 'labels=queue-freeze' in joined:\n"
                "    sys.stderr.write('HTTP 502 reading labels\\n')\n"
                "    sys.exit(1)\n"
                f"sys.stdout.write({ready!r})\n", encoding="utf-8")
            fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
            env = {**os.environ, "PATH": f"{tmp}{os.pathsep}{os.environ.get('PATH', '')}"}
            proc = subprocess.run(
                [sys.executable, str(pathlib.Path(queue_pr.__file__).resolve()), "12", SHA],
                capture_output=True, text=True, env=env)
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertIn("queue_pr: HTTP 502 reading labels", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_without_jump_the_mutation_is_unchanged(self) -> None:
        code, _, graphql = self.run_main(check=(None, True))
        self.assertEqual(code, 0)
        self.assertNotIn("jump", graphql.call_args.args[0])

    def test_jump_does_not_move_a_queued_entry(self) -> None:
        code, out, _ = self.run_main("--jump", check=(None, True),
                                     entry={"position": 3, "state": "QUEUED"})
        self.assertEqual(code, 0)
        self.assertIn("--jump does not move an entry that is already queued", out)

    def test_freeze_check_reads_the_freezes(self) -> None:
        freeze = queue_freeze.Freeze(7, True, "bump-1", NOW.replace(hour=18), "pin bump", "u",
                                     frozenset())
        with patch.object(queue_freeze, "active_freezes", return_value=[freeze]):
            refusal, holds = queue_pr.freeze_check("o", "r", 12)
            self.assertIn("frozen by #7", refusal)
            self.assertFalse(holds)
            self.assertEqual(queue_pr.freeze_check("o", "r", 7), (None, True))


if __name__ == "__main__":
    unittest.main()
