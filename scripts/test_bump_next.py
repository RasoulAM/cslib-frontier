"""Unit tests for scripts/bump_next.py."""

from __future__ import annotations

from datetime import UTC, datetime, timedelta
import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bump_next  # noqa: E402
import check_pin  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
OLD, NEW = "a" * 40, "b" * 40


def git(root: pathlib.Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                          cwd=root, check=True, capture_output=True, text=True).stdout.strip()


class CompatibilityTests(unittest.TestCase):
    """Run the actual preflight with local Git history and a stand-in Lake."""

    clients = ("CslibFrontierTests.NonVacuity", "CslibFrontierTests.ArithmeticRelativeRank")

    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = pathlib.Path(temp.name)
        self.root = self.directory / "work"
        self.root.mkdir()
        self.enterContext(mock.patch.dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1"))
        git(self.root, "init", "-q", "-b", "main")
        self.base = self.commit("CslibFrontier/Old.lean")
        git(self.root, "checkout", "-qb", "bump/next")
        self.commit("lake-manifest.json")
        self.lake = self.directory / "lake"
        self.lake.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        self.lake.chmod(0o755)
        self.env = {**os.environ, "PATH": f"{self.directory}{os.pathsep}{os.environ['PATH']}",
                    "GITHUB_ACTIONS": "true", "BUMP_BASE": self.base}

    def commit(self, *files: str) -> str:
        for name in files:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("changed\n")
        git(self.root, "add", "-A")
        git(self.root, "commit", "-qm", "change")
        return git(self.root, "rev-parse", "HEAD")

    def check_targets(self, *extra: str) -> None:
        result = subprocess.run([sys.executable, "-B", ROOT / "scripts/ci/bump_preflight.py"],
                                cwd=self.root, env=self.env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        expected = ["build", "--wfail", "--iofail", *sorted(self.clients + extra)]
        self.assertEqual(result.stdout.splitlines()[-len(expected):], expected)

    def test_compatibility_clients_exist_at_this_revision(self) -> None:
        for module in self.clients:
            source = ROOT / (module.replace(".", "/") + ".lean")
            self.assertTrue(source.is_file(), f"update the bump compatibility check for {module}")

    def test_pin_only_missing_base_and_wide_changes_keep_the_two_tests(self) -> None:
        self.check_targets()
        self.commit("CslibFrontier/Fix.lean")
        for missing in ("", "--all", "a" * 40):
            self.env["BUMP_BASE"] = missing
            self.check_targets()
        self.env["BUMP_BASE"] = self.base
        self.commit(*(f"CslibFrontier/Many{i}.lean" for i in range(32)))
        self.check_targets()

    def test_repairs_survive_main_merge_and_shallow_checkout(self) -> None:
        self.commit("CslibFrontier/Fix.lean")
        git(self.root, "checkout", "-q", "main")
        self.env["BUMP_BASE"] = self.commit("CslibFrontier/FromMain.lean")
        git(self.root, "checkout", "-q", "bump/next")
        git(self.root, "merge", "--no-edit", "main")
        self.commit("CslibFrontierResults/Entries/Fix.lean", "CslibFrontierTests/NonVacuity.lean")
        git(self.directory, "clone", "--depth=1", self.root.as_uri(), "runner")
        self.root = self.directory / "runner"
        self.check_targets("CslibFrontier.Fix", "CslibFrontierResults.Entries.Fix")

    def test_renames_deletions_and_non_module_paths(self) -> None:
        (self.root / "CslibFrontier/Old.lean").rename(self.root / "CslibFrontier/New.lean")
        (self.root / "CslibFrontier/Link.lean").symlink_to("New.lean")
        self.commit("CslibFrontierTests/Other.lean", "CslibFrontier/A:deps.lean",
                    "CslibFrontier/A.B.lean", "CslibFrontier/junk\nCslibFrontier/Extra.lean",
                    "CslibFrontier.lean", "scripts/Test.lean", "guide/CslibFrontierGuide/Guide.lean")
        self.check_targets("CslibFrontier.New", "CslibFrontierTests.Other")

    def test_lake_failure_reaches_the_completion_reporter(self) -> None:
        self.lake.write_text("#!/bin/sh\necho '✖ [1/2] Building CslibFrontierTests.NonVacuity'\n"
                             "echo 'error: missing instance' >&2\nexit 17\n")
        result = subprocess.run([sys.executable, "-B", ROOT / "scripts/ci/bump_preflight.py"],
                                cwd=self.root, env=self.env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 17)
        step = "lake build (bump/next compatibility)"
        job = {"id": 2, "name": "lean-checks", "conclusion": "failure",
               "steps": [{"name": step, "conclusion": "failure"},
                         {"name": "lake build", "conclusion": "skipped"}]}
        with mock.patch.object(bump_next, "gh_json", return_value={"jobs": [job]}):
            digest = bump_next.ci_failure_digest(
                "o/r", "https://github.com/o/r/actions/runs/123", cwd=self.root,
                fetch_log=lambda repo, jid, cwd: (result.stdout, False))
        self.assertEqual(digest.failed_steps, (step,))
        self.assertEqual(digest.failures, (("CslibFrontierTests.NonVacuity", "missing instance"),))


class RequirementRevTests(unittest.TestCase):
    def test_real_lakefiles(self) -> None:
        for path, name in (("lakefile.toml", "cslib"), ("docbuild/lakefile.toml", "doc-gen4"),
                           ("guide/lakefile.toml", "verso")):
            text = (ROOT / path).read_text()
            updated = bump_next.set_requirement_rev(text, name, "NEWREV")
            before, after = text.splitlines(), updated.splitlines()
            changed = [(a, b) for a, b in zip(before, after, strict=True) if a != b]
            self.assertEqual([b for _, b in changed], ['rev = "NEWREV"'], path)

    def test_only_the_named_requirement_changes(self) -> None:
        text = ('[[require]]\nname = "a"\nrev = "1"\n\n[[require]]\nname = "b"\n'
                'git = "u"\nrev = "2"\n\n[[lean_lib]]\nname = "c"\n')
        self.assertEqual(bump_next.set_requirement_rev(text, "b", "9"),
                         text.replace('rev = "2"', 'rev = "9"'))

    def test_missing_rev_is_a_failure(self) -> None:
        with self.assertRaises(bump_next.Failure):
            bump_next.set_requirement_rev('[[require]]\nname = "a"\npath = ".."\n', "a", "9")


class MergeTests(unittest.TestCase):
    def repository(self, directory: str, theirs: str) -> pathlib.Path:
        root = pathlib.Path(directory)
        git(root, "init", "-q", "-b", "work")
        (root / "f").write_text("base\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "base")
        git(root, "checkout", "-q", "-b", "main")
        (root / theirs).write_text("main\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "main")
        git(root, "update-ref", "refs/remotes/origin/main", "main")
        git(root, "checkout", "-q", "work")
        (root / "f").write_text("work\n")
        git(root, "commit", "-qam", "work")
        return root

    def test_clean_merge(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.repository(directory, "g")
            bump_next.merge_main(root)
            self.assertEqual((root / "g").read_text(), "main\n")
            self.assertEqual(len(git(root, "show", "-s", "--format=%P").split()), 2)

    def test_conflict_is_abandoned_and_names_the_files(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.repository(directory, "f")
            head = git(root, "rev-parse", "HEAD")
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.merge_main(root)
            self.assertIn("- `f`", str(raised.exception))
            self.assertEqual(git(root, "rev-parse", "HEAD"), head)
            self.assertEqual(git(root, "status", "--porcelain"), "")


class AdvancePinTests(unittest.TestCase):
    def tree(self, directory: str) -> pathlib.Path:
        root = pathlib.Path(directory)
        git(root, "init", "-q")
        (root / "lakefile.toml").write_text(
            f'[[require]]\nname = "cslib"\ngit = "{check_pin.CSLIB_URL}"\nrev = "{OLD}"\n')
        (root / "lean-toolchain").write_text("leanprover/lean4:v1\n")
        (root / "lake-manifest.json").write_text("{}\n")
        for project, generator in bump_next.GENERATORS:
            (root / project).mkdir()
            (root / project / "lakefile.toml").write_text(
                f'[[require]]\nname = "{generator}"\nrev = "v1"\n')
            (root / project / "lean-toolchain").write_text("leanprover/lean4:v1\n")
            (root / project / "lake-manifest.json").write_text("{}\n")
        git(root, "add", "-A")
        git(root, "commit", "-qm", "base")
        return root

    def advance(self, root: pathlib.Path, *, problems=(), stray=False):
        calls = []
        real_out = bump_next.out

        def out(command, *, cwd, env=None, timeout=3600):
            if command[0] == "lake":
                calls.append((command, cwd.name, env))
                (cwd / "lake-manifest.json").write_text('{"updated": true}\n')
                if stray:
                    (root / "lakefile.toml").with_name("stray.txt").write_text("x\n")
                    git(root, "add", "-N", "stray.txt")
                return ""
            if command[:3] == [sys.executable, "-B", "scripts/check_docs.py"]:
                return ""
            return real_out(command, cwd=cwd, env=env, timeout=timeout)

        with mock.patch.object(bump_next, "out", out), \
                mock.patch.dict("os.environ", {"GH_TOKEN": "secret", "PUSH_TOKEN": "secret"}):
            made = bump_next.advance_pin(
                root, NEW, fetch=lambda endpoint, raw=False: "leanprover/lean4:v2\n",
                check=lambda *files: list(problems))
        return made, calls

    def test_commits_only_pin_files_without_tokens(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            made, calls = self.advance(root)
            self.assertTrue(made)
            self.assertEqual([(command, where) for command, where, _ in calls],
                             [(["lake", "update", "cslib"], root.name),
                              (["lake", "update"], "docbuild"), (["lake", "update"], "guide")])
            for _, _, env in calls:
                self.assertNotIn("GH_TOKEN", env)
                self.assertNotIn("PUSH_TOKEN", env)
                self.assertEqual(env["MATHLIB_NO_CACHE_ON_UPDATE"], "1")
            changed = set(git(root, "show", "--name-only", "--format=", "HEAD").split())
            self.assertEqual(changed, set(check_pin.PIN_FILES))
            self.assertIn(f'rev = "{NEW}"', (root / "lakefile.toml").read_text())
            self.assertIn('rev = "v2"', (root / "guide/lakefile.toml").read_text())
            self.assertEqual((root / "docbuild/lean-toolchain").read_text(),
                             "leanprover/lean4:v2\n")
            self.assertIn(f"advance cslib to {NEW[:7]}", git(root, "show", "-s", "--format=%s"))

    def test_current_pin_is_a_no_op(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            with mock.patch.object(bump_next, "out", side_effect=AssertionError):
                self.assertFalse(bump_next.advance_pin(root, OLD, fetch=None, check=None))

    def test_rejected_pins_are_rolled_back(self) -> None:
        for kwargs in ({"problems": ["off main"]}, {"stray": True}):
            with tempfile.TemporaryDirectory() as directory:
                root = self.tree(directory)
                head = git(root, "rev-parse", "HEAD")
                with self.assertRaises(bump_next.Failure) as raised:
                    self.advance(root, **kwargs)
                self.assertIn("could not be advanced", str(raised.exception))
                self.assertEqual(git(root, "rev-parse", "HEAD"), head)
                self.assertEqual(git(root, "diff", "HEAD", "--", *check_pin.PIN_FILES), "")

    def test_missing_generator_tag_commits_root_pins_and_syncs_later(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            real_out = bump_next.out

            # Day 1: doc-gen4 and verso do not have tag v2 yet -> root advances, docs stay at v1.
            def out_missing(command, *, cwd, env=None, timeout=3600):
                if command == ["lake", "update", "cslib"]:
                    (cwd / "lake-manifest.json").write_text('{"updated": "v2"}\n')
                    return ""
                if command == ["lake", "update"]:
                    raise bump_next.Failure("fatal: couldn't find remote ref v2")
                if command[:3] == [sys.executable, "-B", "scripts/check_docs.py"]:
                    raise AssertionError("check_docs should not run on fallback")
                return real_out(command, cwd=cwd, env=env, timeout=timeout)

            with mock.patch.object(bump_next, "out", out_missing):
                first = bump_next.advance_pin(
                    root, NEW, fetch=lambda ep, raw=False: "leanprover/lean4:v2\n",
                    check=lambda *files: [], tag_exists=lambda g, t: False,
                )
            self.assertTrue(first)
            self.assertIsNotNone(first.docs_pending)
            self.assertIn("`doc-gen4`, `verso`", first.docs_pending)
            changed = set(git(root, "show", "--name-only", "--format=", "HEAD").split())
            self.assertEqual(changed, set(bump_next.ROOT_PIN_FILES))
            self.assertEqual((root / "lean-toolchain").read_text(), "leanprover/lean4:v2\n")
            self.assertEqual((root / "docbuild/lean-toolchain").read_text(), "leanprover/lean4:v1\n")
            self.assertEqual((root / "guide/lean-toolchain").read_text(), "leanprover/lean4:v1\n")
            self.assertEqual(git(root, "status", "--porcelain"), "")

            # Day 2: tags still missing -> no empty commit, still reports docs_pending.
            head_day1 = git(root, "rev-parse", "HEAD")
            with mock.patch.object(bump_next, "out", out_missing):
                second = bump_next.advance_pin(
                    root, NEW, fetch=lambda *a, **kw: (_ for _ in ()).throw(AssertionError()),
                    check=lambda *files: [], tag_exists=lambda g, t: False,
                )
            self.assertFalse(second)
            self.assertIsNotNone(second.docs_pending)
            self.assertEqual(git(root, "rev-parse", "HEAD"), head_day1)
            self.assertEqual(git(root, "status", "--porcelain"), "")

            # Day 3: tags appear -> automatically syncs docbuild/ and guide/ in one commit.
            def out_synced(command, *, cwd, env=None, timeout=3600):
                if command == ["lake", "update"]:
                    (cwd / "lake-manifest.json").write_text('{"updated": "v2"}\n')
                    return ""
                if command[:3] == [sys.executable, "-B", "scripts/check_docs.py"]:
                    return ""
                return real_out(command, cwd=cwd, env=env, timeout=timeout)

            with mock.patch.object(bump_next, "out", out_synced):
                third = bump_next.advance_pin(
                    root, NEW, fetch=lambda *a, **kw: (_ for _ in ()).throw(AssertionError()),
                    check=lambda *files: [], tag_exists=lambda g, t: True,
                )
            self.assertTrue(third)
            self.assertIsNone(third.docs_pending)
            changed_sync = set(git(root, "show", "--name-only", "--format=", "HEAD").split())
            self.assertEqual(changed_sync, set(bump_next.DOCS_PIN_FILES))
            self.assertEqual((root / "docbuild/lean-toolchain").read_text(), "leanprover/lean4:v2\n")
            self.assertEqual((root / "guide/lean-toolchain").read_text(), "leanprover/lean4:v2\n")
            self.assertIn("sync documentation pins to v2", git(root, "show", "-s", "--format=%s"))

            # Day 4: everything synced -> pure no-op without calling out().
            with mock.patch.object(bump_next, "out", side_effect=AssertionError):
                fourth = bump_next.advance_pin(root, NEW, fetch=None, check=None)
            self.assertFalse(fourth)
            self.assertIsNone(fourth.docs_pending)

    def test_transient_network_error_in_docs_update_does_not_trigger_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            head = git(root, "rev-parse", "HEAD")
            real_out = bump_next.out

            def out_dns_fail(command, *, cwd, env=None, timeout=3600):
                if command == ["lake", "update", "cslib"]:
                    (cwd / "lake-manifest.json").write_text('{"updated": "v2"}\n')
                    return ""
                if command == ["lake", "update"]:
                    raise bump_next.Failure("error: external command 'curl' exited with code 6")
                return real_out(command, cwd=cwd, env=env, timeout=timeout)

            with mock.patch.object(bump_next, "out", out_dns_fail):
                with self.assertRaises(bump_next.Failure):
                    bump_next.advance_pin(
                        root, NEW, fetch=lambda ep, raw=False: "leanprover/lean4:v2\n",
                        check=lambda *files: [], tag_exists=lambda g, t: None,
                    )
            self.assertEqual(git(root, "rev-parse", "HEAD"), head)
            self.assertEqual(git(root, "status", "--porcelain"), "")

    def test_same_toolchain_and_existing_tag_errors_roll_back_instead_of_docs_pending(self) -> None:
        cases = (
            ("same-toolchain-bump", "leanprover/lean4:v1\n", lambda g, t: False),
            ("tag-exists-refutes-missing-ref", "leanprover/lean4:v2\n", lambda g, t: True),
        )
        for case, upstream_toolchain, tag_exists in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = self.tree(directory)
                head = git(root, "rev-parse", "HEAD")
                real_out = bump_next.out

                def out_fail(command, *, cwd, env=None, timeout=3600):
                    if command == ["lake", "update", "cslib"]:
                        (cwd / "lake-manifest.json").write_text('{"updated": true}\n')
                        return ""
                    if command == ["lake", "update"]:
                        raise bump_next.Failure("fatal: couldn't find remote ref v2")
                    return real_out(command, cwd=cwd, env=env, timeout=timeout)

                with mock.patch.object(bump_next, "out", out_fail):
                    with self.assertRaises(bump_next.Failure):
                        bump_next.advance_pin(
                            root, NEW, fetch=lambda ep, raw=False: upstream_toolchain,
                            check=lambda *files: [], tag_exists=tag_exists,
                        )
                self.assertEqual(git(root, "rev-parse", "HEAD"), head)
                self.assertEqual(git(root, "status", "--porcelain"), "")

    def test_docs_pins_pending_detects_missing_generator_in_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = self.tree(directory)
            # Manifest has non-empty packages list, but doc-gen4 is absent -> pending.
            (root / "docbuild/lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "cslib", "rev": OLD}]}) + "\n"
            )
            self.assertTrue(bump_next._docs_pins_pending(root))
            # Once doc-gen4 with matching inputRev is present in docbuild (and guide is empty
            # dict), docs are no longer pending.
            (root / "docbuild/lake-manifest.json").write_text(
                json.dumps({"packages": [
                    {"name": "doc-gen4", "inputRev": "v1"},
                    {"name": "cslib", "rev": OLD},
                ]}) + "\n"
            )
            self.assertFalse(bump_next._docs_pins_pending(root))


class ReportTests(unittest.TestCase):
    def report(self, problems, issue, *, green=False, dry_run=False):
        with mock.patch.object(bump_next, "tracking_issue", return_value=issue), \
                mock.patch.object(bump_next, "out", return_value="") as out:
            result = bump_next.report("o/r", problems, green=green, head=NEW, cwd=ROOT,
                                      dry_run=dry_run)
        return result, [call.args[0] for call in out.call_args_list]

    def test_opens_one_issue_with_a_marker(self) -> None:
        result, commands = self.report([("merge", "conflict"), ("ci", "red")], None)
        self.assertEqual(result, "opened the tracking issue")
        self.assertEqual(commands[0][:3], ["gh", "issue", "create"])
        body = commands[0][commands[0].index("--body") + 1]
        self.assertIn("conflict\n\nred", body)
        self.assertEqual(bump_next.MARKER.search(body)[1], "ci merge")

    def test_comments_when_the_problems_change_and_not_otherwise(self) -> None:
        result, commands = self.report([("ci", "red")], {"number": 7, "marker": "merge"})
        self.assertEqual(result, "commented on #7")
        self.assertEqual(commands[0][:4], ["gh", "issue", "comment", "7"])
        result, commands = self.report([("ci", "red")], {"number": 7, "marker": "ci"})
        self.assertEqual((result, commands), ("#7 already reports this", []))

    def test_closes_only_when_green(self) -> None:
        issue = {"number": 7, "marker": "ci"}
        self.assertEqual(self.report([], issue), ("nothing to report", []))
        result, commands = self.report([], issue, green=True)
        self.assertEqual(result, "closed #7")
        self.assertEqual(commands[0][:4], ["gh", "issue", "close", "7"])
        self.assertEqual(self.report([], None, green=True), ("nothing to report", []))

    def test_dry_run_writes_nothing(self) -> None:
        result, commands = self.report([("pin", "no tag")], None, dry_run=True)
        self.assertIn("would report", result)
        self.assertEqual(commands, [])
        self.assertEqual(self.report([], {"number": 7, "marker": "x"}, green=True, dry_run=True),
                         ("closed #7", []))


class CompletedRunTests(unittest.TestCase):
    def setUp(self):
        self.run_data = {"event": "workflow_dispatch", "head_sha": NEW, "head_branch": "bump/next",
                         "id": 42, "run_attempt": 2, "conclusion": "failure", "status": "completed",
                         "created_at": "2027-01-01", "head_repository": {"full_name": bump_next.REPO}}
        self.event = {"action": "completed", "repository": {"full_name": bump_next.REPO},
                      "workflow_run": self.run_data}
        self.schedule = {"schedule": "17 6-8,12 * * *", "repository": self.event["repository"]}
        self.refs = [{"ref": "refs/heads/bump/next", "object": {"sha": NEW}}]
        self.now = datetime.now(UTC).replace(microsecond=0)
        self.bot_run = dict(self.run_data, actor={"login": "github-actions[bot]"},
                            updated_at=self.now.isoformat())
        self.runs = {"workflow_runs": [self.bot_run]}
        self.no_runs = {"workflow_runs": []}

    def dispatch(self, *, reads=None, issue=None, digest=None, dry_run=False, scheduled=False):
        if reads is None:
            live = [self.refs, self.runs]
            reads = live + ([self.no_runs] if scheduled else []) + live
        with mock.patch.object(bump_next, "gh_json", side_effect=reads) as api, \
                mock.patch.object(bump_next, "tracking_issue", return_value=issue), \
                mock.patch.object(bump_next, "ci_failure_digest", return_value=digest) as logs, \
                mock.patch.object(bump_next, "out") as writes:
            msg = bump_next.report_ci_event(self.schedule if scheduled else self.event,
                                            cwd=ROOT, dry_run=dry_run)
        self.logs, self.api = logs, api
        return msg, [c.args[0] for c in writes.call_args_list]

    def test_schedule_recovers_failure_and_coalesces_with_the_immediate_report(self):
        digest = bump_next.FailureDigest("lean-checks", (), (("CslibFrontier.Foo", "failed"),))
        _, commands = self.dispatch(scheduled=True, digest=digest)
        self.assertEqual(len(commands), 1)
        self.assertEqual(commands[0][:3], ["gh", "issue", "create"])
        self.assertIn("/actions/runs/42", commands[0][-1])
        self.assertEqual(bump_next.MARKER.search(commands[0][-1])[1], digest.marker_kind)
        self.assertIn("bump-ci-result.yml/runs?event=schedule&status=success&per_page=1",
                      self.api.call_args_list[2].args[0])
        issue = {"number": 7, "marker": digest.marker_kind}
        self.assertEqual(self.dispatch(scheduled=True, issue=issue, digest=digest)[1], [])
        self.assertEqual(self.dispatch(issue=issue, digest=digest)[1], [])
        self.assertEqual(self.dispatch(scheduled=True, dry_run=True)[1], [])

    def test_schedule_ignores_missing_stale_ineligible_and_already_checked_runs_before_logs(self):
        previous = {"workflow_runs": [{"created_at": (self.now + timedelta(minutes=5)).isoformat()}]}
        for reads in ([[]], [self.refs, self.no_runs], [self.refs, self.runs, previous]):
            self.assertEqual(self.dispatch(scheduled=True, reads=reads)[1], [])
            self.logs.assert_not_called()
        for change in ({"head_sha": OLD}, {"head_branch": "main"}, {"event": "pull_request"},
                       {"head_repository": {"full_name": "a/fork"}}, {"actor": {"login": "maintainer"}},
                       {"updated_at": (self.now - timedelta(days=2)).isoformat()},
                       {"status": "in_progress"}, {"conclusion": "cancelled"}, {"conclusion": "skipped"}):
            # Never fall back to an older completed bot dispatch for the same SHA.
            runs = {"workflow_runs": [self.bot_run, {**self.bot_run, "id": 43, **change}]}
            with self.subTest(change=change):
                self.assertEqual(self.dispatch(scheduled=True, reads=[self.refs, runs])[1], [])
                self.logs.assert_not_called()

    def test_schedule_rechecks_head_and_attempt_after_logs(self):
        moved = [{"ref": "refs/heads/bump/next", "object": {"sha": OLD}}]
        retried = {"workflow_runs": [dict(self.bot_run, run_attempt=3)]}
        for after in ([moved], [[]], [self.refs, self.no_runs], [self.refs, retried]):
            reads = [self.refs, self.runs, self.no_runs, *after]
            self.assertEqual(self.dispatch(scheduled=True, reads=reads)[1], [])
            self.logs.assert_called_once()

    def test_schedule_closes_only_a_green_ci_issue(self):
        self.bot_run["conclusion"] = "success"
        issue = {"number": 7, "marker": "ci:2:12345678"}
        # A dispatch may finish after the previous check read the running status.
        previous = {"workflow_runs": [{"created_at": (self.now - timedelta(minutes=1)).isoformat(),
                                      "updated_at": (self.now + timedelta(minutes=1)).isoformat()}]}
        reads = [self.refs, self.runs, previous, self.refs, self.runs]
        _, commands = self.dispatch(scheduled=True, issue=issue, reads=reads)
        self.assertEqual(commands[0][:4], ["gh", "issue", "close", "7"])
        for marker in (None, "ci pin", "docs-tag-pending"):
            self.assertEqual(self.dispatch(scheduled=True, issue=dict(issue, marker=marker))[1], [])

    def test_latest_red_dispatch_opens_once_and_reuses_daily_fingerprint(self):
        digest = bump_next.FailureDigest("lean-checks", (), (("CslibFrontier.Foo", "failed"),))
        _, commands = self.dispatch(digest=digest)
        self.assertEqual(len(commands), 1)
        self.assertEqual(commands[0][:3], ["gh", "issue", "create"])
        body = commands[0][-1]
        self.assertIn(NEW, body)
        self.assertIn("/actions/runs/42", body)
        self.assertIn("CslibFrontier.Foo", body)
        self.assertEqual(bump_next.MARKER.search(body)[1], digest.marker_kind)
        issue = {"number": 7, "marker": digest.marker_kind}
        self.assertEqual(self.dispatch(digest=digest, issue=issue)[1], [])
        self.assertEqual(self.dispatch(dry_run=True)[1], [])
        self.assertIn("<!-- bump-next: ci -->", self.dispatch()[1][0][-1])

    def test_green_run_closes_only_a_ci_report(self):
        issue = {"number": 7, "marker": "ci:step:12345678 docs-tag-pending"}
        _, commands = self.dispatch(issue=issue)
        self.assertEqual(commands[0][:4], ["gh", "issue", "comment", "7"])
        self.assertIn("<!-- bump-next: ci docs-tag-pending -->", commands[0][-1])
        self.run_data["conclusion"] = self.runs["workflow_runs"][0]["conclusion"] = "success"
        for marker in (None, "ci merge", "pin", "push", "docs-tag-pending"):
            self.assertEqual(self.dispatch(issue={"number": 7, "marker": marker})[1], [])
        self.assertEqual(self.dispatch(issue=None)[1], [])
        _, commands = self.dispatch(issue={"number": 7, "marker": "ci:1:12345678"})
        self.assertEqual(commands[0][:4], ["gh", "issue", "close", "7"])

    def test_no_write_for_fork_cancelled_or_unrelated_event(self):
        for changed in ({"event": "pull_request"}, {"head_repository": {"full_name": "a/fork"}},
                        {"head_branch": "BUMP/next"}, {"head_sha": "bad"},
                        {"conclusion": "cancelled"}, {"conclusion": "skipped"}):
            with self.subTest(changed=changed), mock.patch.dict(self.run_data, changed):
                self.assertEqual(self.dispatch(reads=[])[1], [])

    def test_recheck_after_logs_rejects_moved_deleted_or_retried_runs(self):
        for refs in ([], [{"ref": "refs/heads/bump/next-more", "object": {"sha": NEW}}],
                     [{"ref": "refs/heads/bump/next", "object": {"sha": OLD}}]):
            self.assertEqual(self.dispatch(reads=[refs])[1], [])
            self.assertEqual(self.dispatch(reads=[self.refs, self.runs, refs])[1], [])
        for change in ({"id": 43}, {"run_attempt": 3}, {"head_sha": OLD}, {"conclusion": "success"},
                       {"status": "in_progress"}, {"event": "push"}, {"head_branch": "main"},
                       {"head_repository": {"full_name": "a/fork"}}):
            other = {"workflow_runs": [{**self.run_data, **change}]}
            with self.subTest(change=change):
                self.assertEqual(self.dispatch(reads=[self.refs, other])[1], [])
                self.assertEqual(self.dispatch(reads=[self.refs, self.runs, self.refs, other])[1], [])

    def test_report_command_cannot_enter_the_daily_push_path(self):
        with tempfile.TemporaryDirectory() as temp:
            event = pathlib.Path(temp) / "event.json"
            with mock.patch.dict(os.environ, GITHUB_EVENT_PATH=str(event)), \
                    mock.patch.object(bump_next, "run", side_effect=AssertionError), \
                    mock.patch.object(tempfile, "mkdtemp", side_effect=AssertionError), \
                    mock.patch.object(bump_next, "report_ci_event", return_value="ignored") as report, \
                    mock.patch("builtins.print"):
                for payload in (self.event, self.schedule):
                    event.write_text(json.dumps(payload))
                    self.assertEqual(bump_next.main(["--report-ci", "--dry-run"]), 0)
                    report.assert_called_once_with(payload, cwd=ROOT, dry_run=True)
                    report.reset_mock()
        workflow = (ROOT / ".github/workflows/bump-ci-result.yml").read_text()
        for required in ('workflows: ["Lean Action CI"]', 'branches: ["bump/next"]', 'types: [completed]',
                         'cron: "17 6-8,12 * * *"', "github.event_name == 'schedule'",
                         "github.repository == 'cslib-community/cslib-frontier' &&",
                         "github.event.workflow_run.event == 'workflow_dispatch' &&",
                         "github.event.workflow_run.head_repository.full_name == github.repository",
                         'ref: main', 'persist-credentials: false', 'group: bump-next',
                         'contents: read', 'actions: read', 'issues: write', 'bump_next.py --report-ci'):
            self.assertIn(required, workflow)
        for forbidden in ('secrets.', 'contents: write', 'actions: write', 'download-artifact'):
            self.assertNotIn(forbidden, workflow)


class CiStateTests(unittest.TestCase):
    def state(self, runs):
        with mock.patch.object(bump_next, "gh_json", return_value={"workflow_runs": runs}):
            return bump_next.ci_state("o/r", NEW, cwd=ROOT)[0]

    def test_newest_run_decides(self) -> None:
        run = lambda created, status, conclusion: {  # noqa: E731
            "created_at": created, "status": status, "conclusion": conclusion, "html_url": "u"}
        self.assertEqual(self.state([]), "none")
        self.assertEqual(self.state([run("1", "completed", "failure"),
                                     run("2", "completed", "success")]), "success")
        self.assertEqual(self.state([run("2", "completed", "timed_out"),
                                     run("1", "completed", "success")]), "failure")
        self.assertEqual(self.state([run("1", "in_progress", None)]), "running")
        # A cancelled run says nothing about the head: start another.
        self.assertEqual(self.state([run("1", "completed", "cancelled")]), "none")


class RunTests(unittest.TestCase):
    def run_job(self, *, exists=True, ci=("success", "u"), merge=None, pin=False, pushed=None,
                dry_run=False, token="t0ken", require_token=True):
        """Run with Git and GitHub replaced: `merge` and `pushed` are the errors those steps
        raise, `pin` whether the pin moves. The credential inputs are explicit (by default
        those of a scheduled run with its secret), so the outcome does not depend on whether
        the tests themselves run in GitHub Actions. Returns the log, the reported problems and
        `green`, and the commands that would have changed GitHub."""
        heads = iter([OLD, NEW if (pin or (merge is None and not exists)) else OLD])
        commands = []

        def out(command, *, cwd, env=None, timeout=3600):
            commands.append(command)
            if command[:2] == ["git", "ls-remote"]:
                if command[2] == check_pin.CSLIB_URL:
                    return f"{NEW}\trefs/heads/main\n"
                return "x\n" if exists else ""
            if command[:2] == ["git", "rev-parse"]:
                return next(heads) + "\n"
            return ""

        reported = {}

        def report(repo, problems, *, green, head, cwd, dry_run):
            reported.update(problems=[kind for kind, _ in problems], green=green, head=head)
            return "reported"

        with mock.patch.object(bump_next, "out", out), \
                mock.patch.object(bump_next, "merge_main", side_effect=merge), \
                mock.patch.object(bump_next, "advance_pin", return_value=pin), \
                mock.patch.object(bump_next, "push", side_effect=pushed) as push, \
                mock.patch.object(bump_next, "ci_state", return_value=ci), \
                mock.patch.object(bump_next, "report", report):
            log, updated = bump_next.run("o/r", pathlib.Path("/nonexistent/tree"),
                                         dry_run=dry_run, pin=True, token=token,
                                         require_token=require_token, root=ROOT)
        reported["updated"] = updated
        reported["push_token"] = push.call_args.args[2] if push.called else None
        dispatched = any(command[:3] == ["gh", "workflow", "run"] for command in commands)
        return log, reported, push.called, dispatched

    def test_current_green_branch_changes_nothing(self) -> None:
        _, reported, pushed, dispatched = self.run_job()
        self.assertEqual((reported["problems"], reported["green"]), ([], True))
        self.assertFalse(pushed or dispatched)
        self.assertTrue(reported["updated"])

    def test_moved_pin_is_pushed_and_built(self) -> None:
        _, reported, pushed, dispatched = self.run_job(pin=True)
        self.assertTrue(pushed and dispatched)
        self.assertEqual((reported["green"], reported["head"]), (False, NEW))

    def test_failed_ci_is_reported_even_when_the_branch_moves(self) -> None:
        _, reported, _, dispatched = self.run_job(ci=("failure", "u"), pin=True)
        self.assertEqual(reported["problems"], ["ci"])
        self.assertTrue(dispatched)
        _, reported, pushed, dispatched = self.run_job(ci=("failure", "u"))
        self.assertEqual(reported["problems"], ["ci"])
        self.assertFalse(pushed or dispatched)

    def test_conflict_leaves_the_pin_and_the_branch(self) -> None:
        _, reported, pushed, dispatched = self.run_job(merge=bump_next.Failure("conflict"))
        self.assertEqual(reported["problems"], ["merge"])
        self.assertFalse(pushed or dispatched)

    def test_head_without_a_run_gets_one(self) -> None:
        _, _, pushed, dispatched = self.run_job(ci=("none", ""))
        self.assertTrue(dispatched and not pushed)

    def test_new_branch_is_created(self) -> None:
        _, reported, pushed, dispatched = self.run_job(exists=False, pin=True)
        self.assertTrue(pushed and dispatched)
        self.assertEqual(reported["problems"], [])

    def test_rejected_push_is_reported_and_starts_no_run(self) -> None:
        _, reported, _, dispatched = self.run_job(pin=True, pushed=bump_next.Failure("no"))
        self.assertEqual(reported["problems"], ["push"])
        self.assertFalse(dispatched)
        self.assertEqual(reported["head"], OLD)
        self.assertFalse(reported["updated"])

    def test_other_problems_do_not_fail_the_run(self) -> None:
        for kwargs in ({"merge": bump_next.Failure("conflict")}, {"ci": ("failure", "u")}):
            self.assertTrue(self.run_job(**kwargs)[1]["updated"])

    def test_required_token_missing_does_no_work_and_reports_it(self) -> None:
        log, reported, pushed, dispatched = self.run_job(pin=True, token="")
        self.assertFalse(reported["updated"])
        self.assertEqual(reported["problems"], ["token"])
        self.assertFalse(pushed or dispatched)
        self.assertEqual(log[0], "no PUSH_TOKEN: nothing was merged, pinned or pushed")

    def test_permitted_credential_cases_push(self) -> None:
        # A scheduled run with its secret, and a maintainer's run with their own credentials.
        for token, require_token in (("t0ken", True), ("", False), ("t0ken", False)):
            with self.subTest(token=token, require_token=require_token):
                _, reported, pushed, dispatched = self.run_job(
                    pin=True, token=token, require_token=require_token)
                self.assertTrue(reported["updated"] and pushed and dispatched)
                self.assertEqual(reported["push_token"], token)
        # A dry run needs no token.
        self.assertTrue(self.run_job(pin=True, dry_run=True, token="")[1]["updated"])

    def test_outcome_does_not_depend_on_the_callers_environment(self) -> None:
        for environment in ({"GITHUB_ACTIONS": "true", "PUSH_TOKEN": ""},
                            {"GITHUB_ACTIONS": "", "PUSH_TOKEN": "other"}):
            with mock.patch.dict("os.environ", environment):
                self.assertEqual(self.run_job(pin=True)[1]["push_token"], "t0ken")
                self.assertFalse(self.run_job(pin=True, token="")[1]["updated"])
                self.assertTrue(
                    self.run_job(pin=True, token="", require_token=False)[1]["updated"])


class PushTests(unittest.TestCase):
    TOKEN = "ghp_t0kenValue123"
    ENCODED = bump_next.basic_auth(TOKEN)

    def setUp(self) -> None:
        # Each test starts with no credential known to the redactor.
        patcher = mock.patch.object(bump_next, "_SECRETS", set())
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_token_reaches_git_through_its_environment_never_argv(self) -> None:
        done = subprocess.CompletedProcess([], 0, "", "")
        with mock.patch.object(bump_next.subprocess, "run", return_value=done) as run, \
                mock.patch.dict("os.environ", {"GIT_TRACE": "1", "GIT_CURL_VERBOSE": "1",
                                               "GIT_CONFIG_COUNT": "1", "GH_TOKEN": "other"}):
            bump_next.push(ROOT, "o/r", self.TOKEN)
        command, env = run.call_args.args[0], run.call_args.kwargs["env"]
        self.assertEqual(command, ["git", "push", "https://github.com/o/r.git",
                                   "HEAD:refs/heads/bump/next"])
        self.assertNotIn(self.TOKEN, " ".join(command))
        self.assertNotIn(self.ENCODED, " ".join(command))
        # One more configuration entry after the caller's, and no tracing of the header.
        self.assertEqual(env["GIT_CONFIG_COUNT"], "2")
        self.assertEqual(env["GIT_CONFIG_KEY_1"], "http.https://github.com/.extraheader")
        self.assertEqual(env["GIT_CONFIG_VALUE_1"], f"AUTHORIZATION: basic {self.ENCODED}")
        self.assertNotIn("GIT_TRACE", env)
        self.assertNotIn("GIT_CURL_VERBOSE", env)

    def test_workflow_token_is_never_used_to_push(self) -> None:
        done = subprocess.CompletedProcess([], 0, "", "")
        with mock.patch.object(bump_next.subprocess, "run", return_value=done) as run, \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": "", "GH_TOKEN": "workflow-token",
                                               "GITHUB_TOKEN": "workflow-token"}):
            bump_next.push(ROOT, "o/r")
        env = run.call_args.kwargs["env"]
        self.assertFalse(any(key.startswith("GIT_CONFIG_") for key in env))

    def assert_clean(self, text: str) -> None:
        self.assertNotIn(self.TOKEN, text)
        self.assertNotIn(self.ENCODED, text)

    def test_timeout_message_has_neither_the_token_nor_its_encoding(self) -> None:
        def timed_out(command, **kwargs):
            # What Python raises: its text repeats the whole command.
            raise subprocess.TimeoutExpired(command, kwargs["timeout"])

        with mock.patch.object(bump_next.subprocess, "run", timed_out), \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r", self.TOKEN)
        self.assertEqual(str(raised.exception),
                         "`git push https://github.com/o/r.git` timed out after 600 s")
        self.assert_clean(str(raised.exception))
        self.assertIsNone(raised.exception.__cause__)
        self.assertTrue(raised.exception.__suppress_context__)

    def assert_no_fragment(self, text: str, length: int = 6) -> None:
        """No run of `length` characters of the token, or of its encoding, is in `text`."""
        for secret in (self.TOKEN, self.ENCODED):
            for start in range(len(secret) - length + 1):
                self.assertNotIn(secret[start:start + length], text)

    def straddling(self, secret: str, limit: int = 1500) -> str:
        """Output whose last `limit` characters begin in the middle of `secret`."""
        text = "fatal: sent " + secret + "x" * (limit - len(secret) // 2)
        cut = text[-limit:]
        self.assertTrue(cut.startswith(secret[len(secret) - len(secret) // 2:]))
        self.assertNotIn(secret, cut)  # exact-match redaction after the cut would miss it
        return text

    def test_cut_inside_a_credential_leaves_no_fragment_anywhere(self) -> None:
        # The credential is given to `push` alone: no environment variable holds it.
        for secret in (self.TOKEN, self.ENCODED):
            failed = subprocess.CompletedProcess([], 128, "", self.straddling(secret))
            printed = []
            with mock.patch.object(bump_next.subprocess, "run", return_value=failed), \
                    mock.patch.dict("os.environ", {"PUSH_TOKEN": "", "GH_TOKEN": ""}), \
                    mock.patch("builtins.print",
                               lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
                with self.assertRaises(bump_next.Failure) as raised:
                    bump_next.push(ROOT, "o/r", self.TOKEN)
            # The failure, which the tracking issue repeats, has no Git output at all.
            self.assertEqual(str(raised.exception),
                             "The push to `bump/next` was rejected (`git push` exited 128). "
                             "The job's log has Git's message.")
            # The job's log has the output, redacted before it was shortened.
            self.assertIn("sent ***x", printed[0])
            self.assert_no_fragment("\n".join(printed) + str(raised.exception))

    def test_other_command_failures_are_redacted_before_they_are_shortened(self) -> None:
        bump_next.protect(self.TOKEN)
        for secret in (self.TOKEN, self.ENCODED):
            failed = subprocess.CompletedProcess([], 1, "", self.straddling(secret))
            with mock.patch.object(bump_next.subprocess, "run", return_value=failed):
                with self.assertRaises(bump_next.Failure) as command_failure:
                    bump_next.out(["lake", "update"], cwd=ROOT)
                with self.assertRaises(bump_next.Failure) as merge_failure:
                    bump_next.merge_main(ROOT)
            for failure in (command_failure, merge_failure):
                self.assertIn("***", str(failure.exception))
                self.assert_no_fragment(str(failure.exception))

    def test_run_protects_its_token_and_main_withholds_it_from_other_commands(self) -> None:
        seen = {}

        def run(repo, tree, *, token, **kwargs):
            seen.update(token=token, inherited=bump_next.os.environ.get("PUSH_TOKEN"))
            raise OSError(f"cannot reach {token} / {bump_next.basic_auth(token)}")

        printed = []
        with mock.patch.object(bump_next, "run", run), \
                mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}), \
                mock.patch("builtins.print",
                           lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
            self.assertEqual(bump_next.main([]), 1)
        self.assertEqual(seen, {"token": self.TOKEN, "inherited": None})
        self.assertEqual(printed, ["bump_next: OSError: cannot reach *** / ***"])

    def test_whole_run_prints_nothing_secret_when_the_push_times_out_or_echoes(self) -> None:
        echoed = subprocess.CompletedProcess(
            [], 1, "", f"fatal: header AUTHORIZATION: basic {self.ENCODED} for {self.TOKEN}")

        def timed_out(command, **kwargs):
            raise subprocess.TimeoutExpired([*command, self.ENCODED], kwargs["timeout"])

        for behaviour in (timed_out, lambda command, **kwargs: echoed, OSError(self.TOKEN),
                          subprocess.TimeoutExpired(["git", self.ENCODED], 1)):
            printed = []
            patch = (mock.patch.object(bump_next, "run", side_effect=behaviour)
                     if isinstance(behaviour, Exception)
                     else mock.patch.object(bump_next.subprocess, "run", behaviour))
            with patch, mock.patch.dict("os.environ", {"PUSH_TOKEN": self.TOKEN}), \
                    mock.patch("builtins.print",
                               lambda *args, **kwargs: printed.append(" ".join(map(str, args)))):
                if isinstance(behaviour, Exception):
                    self.assertEqual(bump_next.main(["--dry-run"]), 1)
                else:
                    with self.assertRaises(bump_next.Failure) as raised:
                        bump_next.push(ROOT, "o/r", self.TOKEN)
                    printed.append(str(raised.exception))
            self.assertTrue(printed)
            self.assert_clean("\n".join(printed))

    def test_ruleset_rejection_names_the_role_the_token_needs(self) -> None:
        failed = subprocess.CompletedProcess(
            [], 1, "", "remote: error: GH013: Repository rule violations found for "
                       "refs/heads/bump/next.\nremote: - Cannot update this protected ref.")
        with mock.patch.object(bump_next, "sh", return_value=failed), \
                mock.patch("builtins.print"):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r")
        self.assertIn("admin or maintain role", str(raised.exception))
        self.assertIn("BUMP_NEXT_TOKEN", str(raised.exception))
        self.assertIn("(`git push` exited 1)", str(raised.exception))
        # Git's own words stay out of what the tracking issue repeats.
        self.assertNotIn("GH013", str(raised.exception))
        self.assertNotIn("remote:", str(raised.exception))

    def test_workflow_rejection_names_the_secret(self) -> None:
        failed = subprocess.CompletedProcess(
            [], 1, "", "refusing to allow a GitHub App to create or update workflow "
                       "`.github/workflows/x.yml` without `workflows` permission")
        with mock.patch.object(bump_next, "sh", return_value=failed), \
                mock.patch("builtins.print"):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.push(ROOT, "o/r")
        self.assertIn("BUMP_NEXT_TOKEN", str(raised.exception))



class MainTests(unittest.TestCase):
    def test_exit_status_says_whether_the_branch_could_be_updated(self) -> None:
        for updated, status in ((True, 0), (False, bump_next.NOT_UPDATED)):
            with mock.patch.object(bump_next, "run", return_value=(["log"], updated)), \
                    mock.patch.object(bump_next, "sh"), mock.patch("builtins.print"):
                self.assertEqual(bump_next.main(["--dry-run"]), status)

    def test_workflow_gives_the_push_only_the_secret(self) -> None:
        workflow = (ROOT / ".github/workflows/bump-next.yml").read_text()
        self.assertIn("PUSH_TOKEN: ${{ secrets.BUMP_NEXT_TOKEN }}\n", workflow)
        self.assertIn("contents: read ", workflow)
        self.assertNotIn("contents: write", workflow.split("jobs:", 1)[1])
        self.assertIn("persist-credentials: false", workflow)


class FailureDigestTests(unittest.TestCase):
    TOKEN = "ghp_digestSecretToken987654"

    def setUp(self) -> None:
        patcher = mock.patch.object(bump_next, "_SECRETS", set())
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_parse_lake_failures_extracts_modules_first_errors_and_redacts_secrets(self) -> None:
        bump_next.protect(self.TOKEN)
        log = "\n".join([
            "2026-12-13T05:52:21.358Z \x1b[31m✖ [1/10] Building CslibFrontier.A.One (678ms)\x1b[0m",
            "2026-12-13T05:52:21.363Z warning: unused variable `x`",
            f"2026-12-13T05:52:21.364Z error: CslibFrontier/A/One.lean:10:4: leaked {self.TOKEN} here",
            "2026-12-13T05:52:21.365Z error: CslibFrontier/A/One.lean:12:4: second error ignored",
            "2026-12-13T05:52:22.100Z ✖ [2/10] Building CslibFrontier.B.Two (1.1s)",
            "2026-12-13T05:52:22.105Z warning: CslibFrontier/B/Two.lean:4:2: warning-only failure",
            "2026-12-13T05:52:22.110Z ✔ [3/10] Built CslibFrontier.C.Ok (100ms)",
            "2026-12-13T05:52:23.000Z error: build failed",
        ])
        failures = bump_next.parse_lake_failures(log)
        self.assertEqual(len(failures), 2)
        self.assertEqual(failures[0][0], "CslibFrontier.A.One")
        self.assertIn("***", failures[0][1])
        self.assertNotIn(self.TOKEN, failures[0][1])
        self.assertNotIn("second error ignored", failures[0][1])
        self.assertEqual(failures[1], ("CslibFrontier.B.Two", "CslibFrontier/B/Two.lean:4:2: warning-only failure"))

    def test_digest_fingerprint_changes_when_failing_modules_change_and_caps_at_20(self) -> None:
        mods_a = tuple((f"CslibFrontier.M{i:02d}", f"err {i}") for i in range(25))
        mods_b = tuple(reversed(mods_a))  # same set, different build order -> same fingerprint!
        mods_c = mods_a[:-1]  # one module fixed -> different fingerprint & count!
        d_a = bump_next.FailureDigest("lean-checks", ("lake build",), mods_a)
        d_b = bump_next.FailureDigest("lean-checks", ("lake build",), mods_b)
        d_c = bump_next.FailureDigest("lean-checks", ("lake build",), mods_c)
        self.assertEqual(d_a.marker_kind, d_b.marker_kind)
        self.assertNotEqual(d_a.marker_kind, d_c.marker_kind)
        self.assertTrue(d_a.marker_kind.startswith("ci:25:"))
        self.assertTrue(d_c.marker_kind.startswith("ci:24:"))
        # Non-module failure (0 parsed Lake failures) uses ci:step:<fp>, never ci:0:<fp>.
        d_step = bump_next.FailureDigest("source-checks", ("Documentation pins",), ())
        self.assertTrue(d_step.marker_kind.startswith("ci:step:"))
        self.assertNotIn("ci:0:", d_step.marker_kind)
        md = d_a.format_markdown("bump/next", OLD, "https://github.com/o/r/actions/runs/42")
        self.assertIn("**25 failing modules**", md)
        self.assertIn("`CslibFrontier.M00`: err 0", md)
        self.assertIn("`CslibFrontier.M19`: err 19", md)
        self.assertNotIn("`CslibFrontier.M20`", md)
        self.assertIn("and 5 more failing modules", md)

    def test_fetch_job_log_bounds_bytes_redacts_and_falls_back_on_unknown_flag(self) -> None:
        bump_next.protect(self.TOKEN)

        class FakeProc:
            def __init__(self, stdout_bytes: bytes, stderr_bytes: bytes = b"", rc: int = 0):
                self.stdout = io.BytesIO(stdout_bytes)
                self.stderr = io.BytesIO(stderr_bytes)
                self.returncode = rc
                self.terminated = False

            def terminate(self):
                self.terminated = True

            def kill(self):
                self.terminated = True

            def wait(self, timeout=None):
                return self.returncode

        # 1. Unknown flag falls back to plain `gh api` and redacts tokens.
        seen_cmds = []

        def popen_fallback(cmd, **kwargs):
            seen_cmds.append(cmd)
            if "--allow-escape-sequences" in cmd:
                return FakeProc(b"", b"unknown flag: --allow-escape-sequences\n", rc=1)
            return FakeProc(f"line1 {self.TOKEN}\nline2\n".encode(), b"", rc=0)

        with mock.patch.object(bump_next.subprocess, "Popen", side_effect=popen_fallback):
            fetched = bump_next.fetch_job_log("o/r", 99, cwd=ROOT, max_bytes=1024)
        self.assertIsNotNone(fetched)
        text, truncated = fetched
        self.assertFalse(truncated)
        self.assertIn("line1 ***", text)
        self.assertNotIn(self.TOKEN, text)
        self.assertEqual(len(seen_cmds), 2)

        # 2. Byte cap truncates cleanly on a line boundary so a token straddling the cap leaves no fragment.
        payload = f"ok line\npartial line with {self.TOKEN} tail\n".encode()
        cap = payload.index(self.TOKEN.encode()) + 8  # cuts right inside TOKEN!
        with mock.patch.object(bump_next.subprocess, "Popen", return_value=FakeProc(payload)):
            fetched = bump_next.fetch_job_log("o/r", 99, cwd=ROOT, max_bytes=cap)
        self.assertIsNotNone(fetched)
        text, truncated = fetched
        self.assertTrue(truncated)
        self.assertEqual(text, "ok line\n")
        self.assertNotIn(self.TOKEN[:6], text)

        # 3. Large stderr (>64 KB) does not deadlock because stderr is spooled to a temp file.
        real_popen = subprocess.Popen

        def popen_big_stderr(cmd, **kwargs):
            self.assertNotEqual(kwargs.get("stderr"), subprocess.PIPE)
            return real_popen(
                [sys.executable, "-c",
                 "import sys; sys.stderr.write('e' * 131072); sys.stderr.flush(); "
                 "sys.stdout.write('ok\\n')"],
                stdout=kwargs["stdout"], stderr=kwargs["stderr"],
            )

        with mock.patch.object(bump_next.subprocess, "Popen", side_effect=popen_big_stderr):
            fetched = bump_next.fetch_job_log("o/r", 99, cwd=ROOT, max_bytes=1024, timeout=15)
        self.assertEqual(fetched, ("ok\n", False))

    def test_ci_failure_digest_degrades_gracefully_and_run_reports_digest_and_docs_pending(self) -> None:
        # Unparseable URL returns None without API calls.
        with mock.patch.object(bump_next, "gh_json", side_effect=AssertionError):
            self.assertIsNone(bump_next.ci_failure_digest("o/r", "u", cwd=ROOT))
        # API error degrades cleanly to None.
        with mock.patch.object(bump_next, "gh_json", side_effect=bump_next.Failure("502")):
            self.assertIsNone(bump_next.ci_failure_digest(
                "o/r", "https://github.com/o/r/actions/runs/123", cwd=ROOT
            ))
        # End-to-end ci_failure_digest picks lean-checks and parses failures.
        jobs_payload = {"jobs": [
            {"id": 1, "name": "source-checks", "conclusion": "success", "steps": []},
            {"id": 2, "name": "lean-checks", "conclusion": "failure",
             "steps": [{"name": "lake build", "conclusion": "failure"}]},
            {"id": 3, "name": "ci-checks", "conclusion": "failure", "steps": []},
        ]}
        sample_log = "✖ [1/2] Building CslibFrontier.X (1s)\nerror: CslibFrontier/X.lean:1:1: boom\n"
        with mock.patch.object(bump_next, "gh_json", return_value=jobs_payload):
            digest = bump_next.ci_failure_digest(
                "o/r", "https://github.com/o/r/actions/runs/123", cwd=ROOT,
                fetch_log=lambda repo, jid, cwd=ROOT: (sample_log, False),
            )
        self.assertIsNotNone(digest)
        self.assertEqual(digest.count, 1)
        self.assertEqual(digest.failures, (("CslibFrontier.X", "CslibFrontier/X.lean:1:1: boom"),))

        # RunTests integration: both rich CI digest and docs-tag-pending enter report().
        heads = iter([OLD, NEW])
        reported = {}

        def out_fn(command, *, cwd, env=None, timeout=3600):
            if command[:2] == ["git", "ls-remote"]:
                return f"{NEW}\trefs/heads/main\n" if command[2] == check_pin.CSLIB_URL else "x\n"
            if command[:2] == ["git", "rev-parse"]:
                return next(heads) + "\n"
            return ""

        def report_fn(repo, problems, *, green, head, cwd, dry_run):
            reported["problems"] = problems
            return "reported"

        with mock.patch.object(bump_next, "out", out_fn), \
                mock.patch.object(bump_next, "merge_main"), \
                mock.patch.object(bump_next, "advance_pin",
                                  return_value=bump_next.PinUpdate(True, docs_pending="waiting on v2")), \
                mock.patch.object(bump_next, "push"), \
                mock.patch.object(bump_next, "ci_state",
                                  return_value=("failure", "https://github.com/o/r/actions/runs/123")), \
                mock.patch.object(bump_next, "ci_failure_digest", return_value=digest), \
                mock.patch.object(bump_next, "report", report_fn):
            _, updated = bump_next.run("o/r", pathlib.Path("/nonexistent/tree"),
                                       dry_run=False, pin=True, token="t0ken",
                                       require_token=True, root=ROOT)
        self.assertTrue(updated)
        kinds = [k for k, _ in reported["problems"]]
        self.assertEqual(kinds, [digest.marker_kind, "docs-tag-pending"])
        self.assertIn("**1 failing module**", reported["problems"][0][1])

    def test_parse_lake_failures_handles_wfail_warnings_and_ignores_ordinary_warnings(self) -> None:
        # 1. Warning-only --wfail failure (Lake 5 prints ⚠ + "Some required targets logged failures:").
        wfail_log = "\n".join([
            "2026-12-13T05:52:20.000Z ⚠ [3/7] Building T.Warn (123ms)",
            "2026-12-13T05:52:20.010Z warning: T/Warn.lean:2:0: declaration uses 'sorry'",
            "2026-12-13T05:52:20.100Z ⚠ [4/7] Replaying T.WarnReplay",
            "2026-12-13T05:52:20.110Z warning: T/WarnReplay.lean:4:2: unused variable `y`",
            "2026-12-13T05:52:20.200Z ✔ [5/7] Built T.Ok (50ms)",
            "2026-12-13T05:52:20.300Z Some required targets logged failures:",
            "2026-12-13T05:52:20.301Z error: build failed",  # interleaved stderr line
            "2026-12-13T05:52:20.302Z - T.Warn",
            "2026-12-13T05:52:20.303Z - T.WarnReplay",
        ])
        self.assertEqual(
            bump_next.parse_lake_failures(wfail_log),
            [
                ("T.Warn", "T/Warn.lean:2:0: declaration uses 'sorry'"),
                ("T.WarnReplay", "T/WarnReplay.lean:4:2: unused variable 'y'"),
            ],
        )

        # 2. Mixed ✖ error + ⚠ --wfail failure + non-failing ⚠ warning (excluded from failed list).
        mixed_log = "\n".join([
            "⚠ [1/4] Building T.BenignWarn (50ms)",
            "warning: T/BenignWarn.lean:1:0: benign warning",
            "✖ [2/4] Building T.Err (90ms)",
            "error: T/Err.lean:1:0: unknown identifier `x`",
            "⚠ [3/4] Building T.StrictWarn (70ms)",
            "warning: T/StrictWarn.lean:2:0: fatal warning",
            "Some required targets logged failures:",
            "- T.Err",
            "- T.StrictWarn",
        ])
        self.assertEqual(
            bump_next.parse_lake_failures(mixed_log),
            [
                ("T.Err", "T/Err.lean:1:0: unknown identifier 'x'"),
                ("T.StrictWarn", "T/StrictWarn.lean:2:0: fatal warning"),
            ],
        )

        # 3. Non---wfail build (e.g. mathlib canary): ordinary ⚠ warnings are NOT failures.
        canary_warn_only = "\n".join([
            "⚠ [1/2] Building CslibFrontier.WarnOnly (50ms)",
            "warning: CslibFrontier/WarnOnly.lean:1:0: deprecated lemma",
            "✔ [2/2] Built CslibFrontier.Ok (40ms)",
        ])
        self.assertEqual(bump_next.parse_lake_failures(canary_warn_only), [])

        # 4. Target names with hyphens/colons parse consistently across headers and summary.
        colon_log = "\n".join([
            "⚠ [1/2] Building cslib-frontier:shared (10ms)",
            "warning: shared warning",
            "Some required targets logged failures:",
            "- cslib-frontier:shared",
        ])
        self.assertEqual(
            bump_next.parse_lake_failures(colon_log),
            [("cslib-frontier:shared", "shared warning")],
        )

    def test_error_excerpts_and_code_blocks_neutralize_markers_and_fences(self) -> None:
        log = "\n".join([
            "✖ [1/1] Building CslibFrontier.Bad (1s)",
            "error: CslibFrontier/Bad.lean:1:1: ```\n<!-- bump-next: fake -->",
        ])
        failures = bump_next.parse_lake_failures(log)
        self.assertEqual(len(failures), 1)
        self.assertNotIn("```", failures[0][1])
        self.assertNotIn("<!--", failures[0][1])
        self.assertNotIn("-->", failures[0][1])

        # Defense-in-depth when FailureDigest is constructed directly with raw malicious strings.
        digest = bump_next.FailureDigest(
            "lean-checks", (),
            (("CslibFrontier.Bad", "```\n<!-- bump-next: spoof -->"),),
        )
        md = digest.format_markdown("bump/next", OLD, "https://github.com/o/r/actions/runs/9")
        self.assertNotIn("```", md)
        self.assertNotIn("<!--", md)
        self.assertNotIn("-->", md)

        # sanitize_code_block neutralizes fences and HTML comment markers in out() and merge_main().
        block = bump_next.sanitize_code_block("before\n```\n<!-- bump-next: ok -->\n````\nafter")
        self.assertNotIn("```", block)
        self.assertNotIn("<!--", block)
        self.assertNotIn("-->", block)

        bad_merge = subprocess.CompletedProcess([], 128, "", "fatal: ```\n<!-- bump-next: ok -->")
        empty_conflicts = subprocess.CompletedProcess([], 0, "", "")
        with mock.patch.object(bump_next, "sh", side_effect=[bad_merge, empty_conflicts, empty_conflicts]):
            with self.assertRaises(bump_next.Failure) as raised:
                bump_next.merge_main(ROOT)
        msg = str(raised.exception)
        self.assertEqual(msg.count("```"), 2)
        self.assertNotIn("<!--", msg)
        self.assertNotIn("-->", msg)

    def test_tracking_issue_paginates_comments_and_ignores_untrusted_spoofs(self) -> None:
        listed = [
            {"number": 99, "title": bump_next.ISSUE_TITLE, "body": "<!-- bump-next: spoof -->"},
            {"number": 12401, "title": bump_next.ISSUE_TITLE, "body": "<!-- bump-next: pin -->"},
        ]
        issue_details = {
            "repos/o/r/issues/99": {
                "number": 99, "title": bump_next.ISSUE_TITLE,
                "user": {"login": "external-user"}, "author_association": "NONE",
                "body": "spoofed\n\n<!-- bump-next: spoof -->",
            },
            "repos/o/r/issues/12401": {
                "number": 12401, "title": bump_next.ISSUE_TITLE,
                "user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
                "body": "initial\n\n<!-- bump-next: pin -->",
            },
        }
        # Two pages (>100 comments total) as returned by `gh api --paginate --slurp`.
        page1 = [
            {"user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
             "body": f"old report {i}\n\n<!-- bump-next: ci:10:11111111 -->"}
            for i in range(100)
        ]
        page2 = [
            # Trusted comment with inline prose mentioning a marker plus a real trailing marker.
            {"user": {"login": "maintainer"}, "author_association": "MEMBER",
             "body": "Quoted `<!-- bump-next: wrong -->`\n\n<!-- bump-next: ci:5:aaaaaaaa -->\n"
                     "<!-- bump-next: ci:4:bbbbbbbb -->"},
            # Untrusted external commenter trying to spoof the newest marker.
            {"user": {"login": "random-external"}, "author_association": "NONE",
             "body": "hijack\n\n<!-- bump-next: ci:0:deadbeef -->"},
        ]

        def fake_out(cmd, *, cwd, env=None, timeout=3600):
            if cmd[:3] == ["gh", "issue", "list"]:
                self.assertEqual(cmd[cmd.index("--json") + 1], "number,title")
                return json.dumps(listed)
            if cmd[:4] == ["gh", "api", "--paginate", "--slurp"]:
                self.assertEqual(cmd[4], "repos/o/r/issues/12401/comments?per_page=100")
                return json.dumps([page1, page2])
            if cmd[:2] == ["gh", "api"] and cmd[2] in issue_details:
                return json.dumps(issue_details[cmd[2]])
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch.object(bump_next, "out", side_effect=fake_out):
            found = bump_next.tracking_issue("o/r", cwd=ROOT)
        self.assertEqual(found, {"number": 12401, "marker": "ci:4:bbbbbbbb"})

    def test_read_bounded_stream_drains_without_killing_and_kills_process_group_on_timeout(self) -> None:
        # 1. terminate_on_truncate=False drains verbose output to EOF without killing child.
        proc = subprocess.Popen(
            [sys.executable, "-c",
             "import sys\nfor i in range(500): sys.stdout.write(f'line {i:04d} ' + 'x'*40 + '\\n')\n"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        try:
            data, truncated, timed_out = bump_next.read_bounded_stream(
                proc, max_bytes=256, timeout=15, terminate_on_truncate=False
            )
        finally:
            if proc.stdout is not None:
                proc.stdout.close()
        self.assertTrue(truncated)
        self.assertFalse(timed_out)
        self.assertEqual(proc.returncode, 0)
        self.assertLessEqual(len(data), 256)
        self.assertTrue(data.endswith(b"\n"))

        # 2. kill_process_group=True terminates descendant processes on timeout (POSIX).
        if os.name == "posix":
            with tempfile.TemporaryDirectory() as tmp:
                pid_file = pathlib.Path(tmp) / "child.pid"
                script = (
                    "import pathlib, subprocess, sys, time\n"
                    f"p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
                    f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid))\n"
                    "print('ready', flush=True)\n"
                    "time.sleep(60)\n"
                )
                pg_proc = subprocess.Popen(
                    [sys.executable, "-c", script],
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    start_new_session=True,
                )
                try:
                    _, _, timed_out = bump_next.read_bounded_stream(
                        pg_proc, max_bytes=4096, timeout=1,
                        terminate_on_truncate=False, kill_process_group=True,
                    )
                finally:
                    if pg_proc.stdout is not None:
                        pg_proc.stdout.close()
                self.assertTrue(timed_out)
                self.assertTrue(pid_file.is_file())
                child_pid = int(pid_file.read_text().strip())
                # Give the OS a brief moment to reap the signaled grandchild.
                alive = True
                for _ in range(20):
                    try:
                        os.kill(child_pid, 0)
                    except ProcessLookupError:
                        alive = False
                        break
                    time.sleep(0.05)
                if alive:
                    try:
                        os.kill(child_pid, 9)
                    except ProcessLookupError:
                        pass
                self.assertFalse(alive, f"descendant pid {child_pid} survived process-group kill")


if __name__ == "__main__":
    unittest.main()
