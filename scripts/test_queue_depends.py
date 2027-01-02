"""Offline tests for the `Depends-on:` lines read by scripts/queue_depends.py."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import pathlib
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import queue_depends as qd  # noqa: E402
import queue_pr  # noqa: E402
from test_queue_pr import SHA, check_run, pr  # noqa: E402


REAL_DEPENDENCY_REFUSAL = queue_pr.dependency_refusal


def other_gates(module=queue_pr):
    """Patches for the gates of `main` that these tests do not exercise and that would otherwise
    reach the network: review records, changed files and, once #11913 adds it, the queue freeze
    (`create=True` lets the patch apply before and after that function exists)."""
    stack = contextlib.ExitStack()
    stack.enter_context(patch.object(module, "changes_library", return_value=False))
    stack.enter_context(patch.object(module, "freeze_check", return_value=(None, False),
                                     create=True))
    stack.enter_context(patch.object(module, "_checkout_lag_warning", return_value=None,
                                     create=True))
    return stack


def body_response(body: str | None, base: str = "main") -> dict:
    return {"repository": {"pullRequest": {"body": body, "baseRefName": base}}}


def node(state: str, base: str = "main", queued: bool = False) -> dict:
    return {"__typename": "PullRequest", "state": state, "baseRefName": base,
            "mergeQueueEntry": {"position": 2} if queued else None}


def states(**nodes: dict | None) -> dict:
    return {"repository": nodes}


class ParseTests(unittest.TestCase):
    def test_numbers_are_read_from_whole_lines_in_order_without_repeats(self) -> None:
        body = ("Summary.\n\nDepends-on: #12\n- **Depends-on:** #7, #12 and #9.\n"
                "depends-on: #3 #4\n")
        self.assertEqual(qd.parse(body), qd.Declared((12, 7, 9, 3, 4), ()))

    def test_prose_fences_and_empty_bodies_declare_nothing(self) -> None:
        body = ("This depends on #5.\nSee Depends-on: #6 above.\n"
                "```\nDepends-on: #7\n```\n~~~\nDepends-on: #8\n~~~\n<!-- Depends-on: #9 -->\n")
        for text in (body, "", None):
            self.assertEqual(qd.parse(text), qd.Declared((), ()))

    def test_a_longer_fence_is_not_closed_by_a_shorter_one_inside_it(self) -> None:
        body = ("Example:\n````markdown\nDepends-on: #4\n```\nDepends-on: #5\n```\n"
                "Depends-on: #6\n````\nDepends-on: #7\n")
        self.assertEqual(qd.parse(body), qd.Declared((7,), ()))

    def test_inline_triple_backticks_and_list_item_fences_preserve_depends_on_semantics(self) -> None:
        # Line-leading inline triple-backtick code span and top-level 4-space fence do not hide
        # a live `Depends-on:` line.
        for prefix in ("```foo``` breaks parser", "    ```"):
            with self.subTest(prefix=prefix):
                self.assertEqual(qd.parse(f"{prefix}\n\nDepends-on: #9999\n"),
                                 qd.Declared((9999,), ()))
        # Quoted `Depends-on:` inside a 5-space nested list-item fence is ignored.
        list_fenced = (
            "1. Notes:\n"
            "   - Example:\n"
            "     ```text\n"
            "     Depends-on: #8888\n"
            "     ```\n"
            "Depends-on: #7777\n"
        )
        self.assertEqual(qd.parse(list_fenced), qd.Declared((7777,), ()))

    def test_references_need_a_separator_and_a_pull_request_number(self) -> None:
        lines = ["Depends-on: #4#5", "Depends-on: #4and#5", "Depends-on: #4; #5",
                 "Depends-on: #0", "Depends-on: #04", f"Depends-on: #{2**31}",
                 "Depends-on: #" + "9" * 5000, "Depends-on: #4, #" + "9" * 5000]
        declared = qd.parse("\n".join(lines) + f"\nDepends-on: #{2**31 - 1},#8\n")
        self.assertEqual(declared, qd.Declared((2**31 - 1, 8), tuple(lines)))
        # Each malformed line gives its own reason, shortened, and needs no lookup.
        reasons = qd.waiting(20, qd.Declared((), declared.malformed), {})
        self.assertEqual(len(reasons), len(lines))
        self.assertTrue(all(len(reason) < 300 for reason in reasons), reasons)

    def test_a_line_that_is_not_a_list_of_numbers_is_malformed(self) -> None:
        body = ("Depends-on: the lower PR\nDepends-on: #4 once CI passes\nDepends-on:\n"
                "Depends-on: https://github.com/o/r/pull/5\nDepends-on: #6\n")
        declared = qd.parse(body)
        self.assertEqual(declared.numbers, (6,))
        self.assertEqual(declared.malformed, (
            "Depends-on: the lower PR", "Depends-on: #4 once CI passes", "Depends-on:",
            "Depends-on: https://github.com/o/r/pull/5"))

    def test_dangling_and_repeated_separators_and_unicode_digits_are_malformed(self) -> None:
        bad = [
            "Depends-on: #123 and",
            "Depends-on: #123 and.",
            "Depends-on: and #123",
            "Depends-on: , #123, , and and ,",
            "Depends-on: #123,",
            "Depends-on: #123, , #456",
            "Depends-on: #123,,#456",
            "Depends-on: #123 and and #456",
            "Depends-on: #123 and, #456",
            "Depends-on: #123 .",
            "Depends-on: #123..",
            "Depends-on: .",
            "Depends-on: #1٢٣",
        ]
        good = "Depends-on: #7, #12, and #9."
        declared = qd.parse("\n".join(bad) + f"\n{good}\n")
        self.assertEqual(declared, qd.Declared((7, 12, 9), tuple(bad)))


class WaitingTests(unittest.TestCase):
    def reasons(self, declared: qd.Declared, **found: qd.Dependency | None) -> list[str]:
        return qd.waiting(20, declared, {int(key[1:]): value for key, value in found.items()})

    def test_merged_dependencies_do_not_wait(self) -> None:
        self.assertEqual(self.reasons(qd.Declared((4, 5), ()),
                                      d4=qd.Dependency(4, "MERGED", "main"),
                                      d5=qd.Dependency(5, "MERGED", "main")), [])

    def test_each_unmerged_state_is_named_with_its_next_step(self) -> None:
        reasons = self.reasons(
            qd.Declared((4, 5, 6, 7, 8, 20), ("Depends-on: later",)),
            d4=qd.Dependency(4, "OPEN", "main"), d5=qd.Dependency(5, "OPEN", "main", True),
            d6=qd.Dependency(6, "CLOSED", "main"), d7=None,
            d8=qd.Dependency(8, "MERGED", "feat/lower"))
        self.assertEqual(len(reasons), 7)
        self.assertIn("`Depends-on: later` is not a list of `#N` pull request numbers "
                      "separated by commas, spaces or `and`", reasons[0])
        self.assertIn("#4 is still open; land it first", reasons[1])
        self.assertIn("#5 is in the merge queue and has not landed", reasons[2])
        self.assertIn("#6 was closed without merging", reasons[3])
        self.assertIn("#7, which is not a pull request of this repository", reasons[4])
        self.assertIn("#8 merged into `feat/lower`, not `main`", reasons[5])
        self.assertIn("names #20 itself", reasons[6])


class FetchTests(unittest.TestCase):
    def test_no_line_costs_one_call(self) -> None:
        with patch.object(queue_pr, "gh_graphql",
                          return_value=body_response("No dependencies.")) as api:
            self.assertIsNone(qd.refusal("o", "r", 20))
        self.assertEqual(api.call_count, 1)
        self.assertEqual(api.call_args.kwargs, {"owner": "o", "name": "r", "number": 20})

    def test_all_dependencies_are_read_in_one_further_call(self) -> None:
        responses = [body_response("Depends-on: #4, #5\nDepends-on: #6"),
                     states(d4=node("MERGED"), d5=node("OPEN", queued=True), d6={
                         "__typename": "Issue"})]
        with patch.object(queue_pr, "gh_graphql", side_effect=responses) as api:
            reason = qd.refusal("o", "r", 20)
        self.assertEqual(api.call_count, 2)
        query = api.call_args.args[0]
        for alias in ("d4: issueOrPullRequest(number: 4)", "d5:", "d6:"):
            self.assertIn(alias, query)
        self.assertNotIn("#4", reason)
        self.assertIn("#5 is in the merge queue", reason)
        self.assertIn("#6, which is not a pull request", reason)

    def test_the_dependency_must_have_merged_into_the_prs_own_base(self) -> None:
        responses = [body_response("Depends-on: #4", base="release"), states(d4=node("MERGED"))]
        with patch.object(queue_pr, "gh_graphql", side_effect=responses):
            self.assertIn("#4 merged into `main`, not `release`", qd.refusal("o", "r", 20))

    def test_a_number_that_names_nothing_is_found_one_at_a_time(self) -> None:
        for message in (
            "Could not resolve to an issue or pull request with the number of 5.",
            "Could not resolve to a PullRequest with the number of 5.",
            "Could not resolve to a PullRequest",
            "gh: Could not resolve to an issue or pull request with the number of 5. (repository.d5)",
        ):
            with self.subTest(message=message):
                missing = queue_pr.GhError(message)
                responses = [states(d4=node("MERGED")), missing]
                with patch.object(queue_pr, "gh_graphql", side_effect=[missing, *responses]) as api:
                    found = qd.fetch_dependencies("o", "r", (4, 5))
                self.assertEqual(api.call_count, 3)
                self.assertEqual(found, {4: qd.Dependency(4, "MERGED", "main"), 5: None})

    def test_repository_and_mixed_graphql_errors_are_not_swallowed_as_missing_prs(self) -> None:
        errors = (
            queue_pr.GhError("Could not resolve to a Repository with the name 'o/r'."),
            queue_pr.GhError("gh: Could not resolve to a Repository with the name 'o/r'."),
            queue_pr.GhError("Could not resolve to a User with the login 'o'."),
            queue_pr.GhError(
                "Could not resolve to an issue or pull request with the number of 5.; "
                "Could not resolve to a Repository with the name 'o/r'."
            ),
            queue_pr.GhError(
                "Could not resolve to an issue or pull request with the number of 99."
            ),
        )
        for err in errors:
            for nums in ((5,), (4, 5)):
                with self.subTest(err=str(err), nums=nums), \
                     patch.object(queue_pr, "gh_graphql", side_effect=[err]) as api, \
                     self.assertRaises(queue_pr.GhError):
                    qd.fetch_dependencies("o", "r", nums)
                self.assertEqual(api.call_count, 1)

    def test_a_malformed_line_alone_costs_one_call(self) -> None:
        with patch.object(queue_pr, "gh_graphql",
                          return_value=body_response("Depends-on: #4#5")) as api:
            self.assertIn("`Depends-on: #4#5` is not a list", qd.refusal("o", "r", 20))
        self.assertEqual(api.call_count, 1)

    def test_other_errors_and_malformed_answers_stop_the_run(self) -> None:
        for response in (queue_pr.GhError("HTTP 502"), states(d4={"__typename": "PullRequest"}),
                         {"repository": None}):
            with self.subTest(response=response), \
                 patch.object(queue_pr, "gh_graphql", side_effect=[response]), \
                 self.assertRaises(queue_pr.GhError):
                qd.fetch_dependencies("o", "r", (4,))
        with patch.object(queue_pr, "gh_graphql", return_value={"repository": {}}), \
             self.assertRaises(queue_pr.GhError):
            qd.fetch_declared("o", "r", 20)

    def test_self_reference_needs_no_state_lookup(self) -> None:
        with patch.object(queue_pr, "gh_graphql",
                          return_value=body_response("Depends-on: #20")) as api:
            self.assertIn("names #20 itself", qd.refusal("o", "r", 20))
        self.assertEqual(api.call_count, 1)


class CommandTests(unittest.TestCase):
    def run_main(self, *responses: dict | Exception) -> tuple[int, str]:
        out = io.StringIO()
        with patch.object(queue_pr, "gh_graphql", side_effect=responses), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            return qd.main(["20", "--repo", "o/r"]), out.getvalue()

    def test_exit_statuses(self) -> None:
        self.assertEqual(self.run_main(body_response("")),
                         (0, "#20 declares no `Depends-on:` line.\n"))
        status, text = self.run_main(body_response("Depends-on: #4"), states(d4=node("MERGED")))
        self.assertEqual((status, text),
                         (0, "#20: every `Depends-on:` pull request has merged into `main` "
                             "(#4).\n"))
        status, text = self.run_main(body_response("Depends-on: #4"), states(d4=node("OPEN")))
        self.assertEqual(status, 1)
        self.assertTrue(text.startswith("#20 must wait: `Depends-on:` #4 is still open"), text)
        status, text = self.run_main(queue_pr.GhError("HTTP 502"))
        self.assertEqual((status, text), (2, "queue_depends: HTTP 502\n"))
        status, text = self.run_main(
            body_response("Depends-on: #4"),
            queue_pr.GhError("Could not resolve to a Repository with the name 'o/r'."),
        )
        self.assertEqual(status, 2)
        self.assertIn("Could not resolve to a Repository", text)
        for bad_pr in ("0", "-1", "9" * 5000, str(qd.MAX_NUMBER + 1)):
            with self.subTest(bad_pr=bad_pr[:20]), \
                 contextlib.redirect_stderr(io.StringIO()), \
                 self.assertRaises(SystemExit):
                qd.main([bad_pr])


class QueueHookTests(unittest.TestCase):
    """`queue_pr.main` asks at its last gate before the mutation, and never enqueues a waiting
    PR."""

    def run_main(self, refusal, *args: str, prs=None):
        out, self.events = io.StringIO(), []

        def note(event, value=None):
            def effect(*_args, **_kwargs):
                self.events.append(event)
                if isinstance(value, BaseException):
                    raise value
                return value
            return effect

        enqueued = {"enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}
        fetch = ({"side_effect": prs} if prs else {"return_value": pr(check_run())})
        approved = [queue_pr.ReviewPost("approve", "2026-11-25T04:00:00Z",
                                        f"**APPROVE** at {SHA} by rev-a", "fleet-account", True)]
        with patch.object(queue_pr, "fetch_pr", **fetch), \
             patch.object(queue_pr, "fetch_discussion", side_effect=note("snapshot", ("same",))), \
             patch.object(queue_pr, "fetch_review_posts", side_effect=note("records", approved)), \
             other_gates(), \
             patch.object(queue_pr, "dependency_refusal",
                          side_effect=note("depends", refusal)) as asked, \
             patch.object(queue_pr, "check_queue_prefix", side_effect=note("prefix")), \
             patch.object(queue_pr, "gh_graphql", side_effect=note("enqueue", enqueued)), \
             patch.object(queue_pr.time, "sleep"), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = queue_pr.main(["12", SHA, "--repo", "o/r", *args])
        asked.assert_called_once_with("o", "r", 12)
        return status, out.getvalue()

    def test_a_waiting_dependency_refuses_at_the_last_gate(self) -> None:
        status, text = self.run_main("`Depends-on:` #4 is still open; land it first, then rerun")
        self.assertEqual(status, 1)
        self.assertEqual(text, "#12 not queued: `Depends-on:` #4 is still open; land it first, "
                               "then rerun.\n")
        self.assertEqual(self.events, ["prefix", "records", "depends"])

    def test_merged_dependencies_queue_as_before(self) -> None:
        status, text = self.run_main(None)
        self.assertEqual(status, 0, text)
        self.assertEqual(self.events, ["prefix", "records", "depends", "enqueue"])

    def test_the_description_is_read_after_the_wait_and_its_last_snapshot(self) -> None:
        pending = pr(check_run(status="IN_PROGRESS", conclusion=None))
        status, text = self.run_main("`Depends-on:` #4 is still open", "--wait", "1",
                                     prs=[pending, pr(check_run())])
        self.assertEqual(status, 1, text)
        self.assertEqual(self.events, ["snapshot", "prefix", "snapshot", "records", "depends"])

    def test_a_line_added_before_the_first_snapshot_is_seen_without_a_wait(self) -> None:
        # The reviewer's case: no wait, so the only discussion snapshots are taken at the queue
        # replay, and both already contain the new line. The description is empty when the run
        # starts and gains `Depends-on: #4` (open) before that first snapshot.
        edited = []
        enqueue_calls = []

        def graphql(query, **variables):
            if query == qd.BODY_QUERY:
                return body_response("Depends-on: #4" if edited else "")
            if "issueOrPullRequest" in query:
                return states(d4=node("OPEN"))
            enqueue_calls.append(variables)
            return {"enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}

        def replay(*_args, before_replay=None, **_kwargs):
            edited.append(True)
            before_replay()
            return None

        out = io.StringIO()
        approved = [queue_pr.ReviewPost("approve", "2026-11-25T04:00:00Z",
                                        f"**APPROVE** at {SHA} by rev-a", "fleet-account", True)]
        with patch.object(queue_pr, "fetch_pr", return_value=pr(check_run())), \
             patch.object(queue_pr, "fetch_discussion", return_value=("with the line",)), \
             patch.object(queue_pr, "fetch_review_posts", return_value=approved), \
             other_gates(), \
             patch.object(queue_pr, "dependency_refusal", REAL_DEPENDENCY_REFUSAL), \
             patch.object(queue_pr, "check_queue_prefix", side_effect=replay), \
             patch.object(queue_pr, "gh_graphql", side_effect=graphql), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = queue_pr.main(["12", SHA, "--repo", "o/r"])
        self.assertEqual(status, 1, out.getvalue())
        self.assertIn("#12 not queued: `Depends-on:` #4 is still open", out.getvalue())
        self.assertEqual(enqueue_calls, [])

    def test_a_read_failure_is_a_gh_error(self) -> None:
        status, text = self.run_main(queue_pr.GhError("HTTP 502"))
        self.assertEqual((status, text), (2, "queue_pr: HTTP 502\n"))
        self.assertNotIn("enqueue", self.events)

    def test_a_separately_loaded_queue_pr_catches_the_read_failure(self) -> None:
        spec = importlib.util.spec_from_file_location("cli_queue_pr", queue_pr.__file__)
        assert spec is not None and spec.loader is not None
        cli_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cli_mod)
        self.assertIsNot(cli_mod.GhError, queue_pr.GhError)
        err = io.StringIO()
        # No pull request in the answer: `queue_depends` raises the `GhError` of its own import.
        approved = [cli_mod.ReviewPost("approve", "2026-11-25T04:00:00Z",
                                       f"**APPROVE** at {SHA} by rev-a", "fleet-account", True)]
        with patch.object(cli_mod, "fetch_pr", return_value=pr(check_run())), \
             patch.object(cli_mod, "check_queue_prefix", return_value=None), \
             patch.object(cli_mod, "fetch_review_posts", return_value=approved), \
             other_gates(cli_mod), \
             patch.object(cli_mod, "gh_graphql", return_value={"repository": {}}) as api, \
             contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            status = cli_mod.main(["12", SHA, "--repo", "o/r"])
        self.assertEqual((status, err.getvalue()),
                         (2, "queue_pr: pull request #12 not found in o/r\n"))
        api.assert_called_once()

    def test_the_wrapper_reads_through_this_modules_graphql(self) -> None:
        # test_queue_pr's module setup replaces the wrapper while its tests run; this is the
        # real one, captured when this module was imported.
        with patch.object(queue_pr, "gh_graphql", side_effect=[
                body_response("Depends-on: #4"), states(d4=node("CLOSED"))]) as api:
            reason = REAL_DEPENDENCY_REFUSAL("o", "r", 12)
        self.assertEqual(api.call_count, 2)
        self.assertIn("#4 was closed without merging", reason)


if __name__ == "__main__":
    unittest.main()
