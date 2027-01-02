"""Offline tests for scripts/validate_bump.py."""

from __future__ import annotations

import contextlib
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import validate_bump  # noqa: E402

SHA = "a" * 40
BASE = "b" * 40


class HeadTests(unittest.TestCase):
    def check(self, **fields):
        data = {"state": "open", "head": {"sha": SHA}, **fields}
        with patch.object(validate_bump, "gh_json", return_value=data):
            try:
                return validate_bump.check_head("o", "r", 12, SHA)
            except validate_bump.Refused as refused:
                return str(refused)

    def test_an_open_pull_request_at_the_head_passes(self) -> None:
        self.assertIsNone(self.check())

    def test_a_closed_pull_request_or_another_head_is_refused(self) -> None:
        self.assertIn("is closed", self.check(state="closed"))
        self.assertIn("its head is", self.check(head={"sha": "c" * 40}))


class TreeTests(unittest.TestCase):
    """`prepare_tree` against real repositories; its network fetch is skipped."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name).resolve() / "repo"
        self.root.mkdir()
        self.git("init", "--quiet", "--initial-branch=main")
        self.write("a.txt", "one\n")
        self.write(".gitignore", "build.out\nbuild/\n.lake/\nscratch/\n")
        self.base0 = self.commit("base")
        self.git("checkout", "--quiet", "-b", "bump")
        self.write("pin.txt", "new pin\n")
        self.head = self.commit("bump")
        self.git("checkout", "--quiet", "main")
        self.write("b.txt", "later on main\n")
        self.base1 = self.commit("main moves")
        self.tree = pathlib.Path(self.tmp.name).resolve() / "tree"
        real = validate_bump.git
        self.fetches: list[tuple[str, ...]] = []
        patcher = patch.object(validate_bump, "git", side_effect=lambda *a, cwd: (
            self.fetches.append(a) or "" if a[0] == "fetch" else real(*a, cwd=cwd)))
        patcher.start()
        self.addCleanup(patcher.stop)

    def git(self, *args: str, cwd: pathlib.Path | None = None) -> str:
        return subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.test", *args],
            cwd=cwd or self.root, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name: str, text: str) -> None:
        (self.root / name).write_text(text)

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "--quiet", "-m", message)
        return self.git("rev-parse", "HEAD")

    def prepare(self, base: str, head: str | None = None,
                tree: pathlib.Path | None = None) -> str:
        tree = tree or self.tree
        commit, built = validate_bump.prepare_tree(self.root, tree, "o", "r", 12, base,
                                                   head or self.head)
        self.assertEqual(self.git("rev-parse", "HEAD", cwd=tree), commit)
        return built

    def test_the_tree_is_the_squash_of_the_head_onto_main(self) -> None:
        built = self.prepare(self.base1)
        self.assertEqual({p.name for p in self.tree.iterdir()} - {".git"},
                         {".gitignore", "a.txt", "b.txt", "pin.txt"})
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")
        self.assertEqual(self.git("rev-parse", "HEAD^{tree}", cwd=self.tree), built)
        self.git("merge", "--quiet", "--squash", self.head)
        self.assertEqual(self.git("write-tree"), built)

    def test_its_own_tree_is_reset_and_reused_with_build_outputs_kept(self) -> None:
        self.prepare(self.base0)
        (self.tree / "build.out").write_text("ignored build output\n")
        (self.tree / "a.txt").write_text("edited by a failed check\n")
        self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "one\n")
        self.assertTrue((self.tree / "build.out").exists())
        self.assertTrue((self.tree / "b.txt").exists())

    def test_reuse_with_a_lake_package_checkout(self) -> None:
        self.prepare(self.base0)
        package = self.tree / ".lake/packages/dep"
        self.git("clone", "--quiet", str(self.root), str(package))
        (package / "Dep.lean").write_text("-- dependency source\n")
        self.prepare(self.base1)
        self.assertTrue((package / "Dep.lean").exists())

        # A nested .lake outside the root cache must not hide a Lean source.
        extra = self.tree / "scratch/.lake/packages/dep/Extra.lean"
        extra.parent.mkdir(parents=True)
        extra.write_text("-- not a cached dependency\n")
        self.assertEqual(validate_bump.untracked(self.tree), [str(extra.relative_to(self.tree))])

    def test_a_tree_it_did_not_create_is_refused_untouched(self) -> None:
        self.git("worktree", "add", "--quiet", "--detach", str(self.tree), self.base0)
        (self.tree / "a.txt").write_text("someone's work\n")
        with self.assertRaisesRegex(validate_bump.Refused, "not a detached worktree root"):
            self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "someone's work\n")

    def test_its_tree_put_on_a_branch_is_refused_with_the_edits_kept(self) -> None:
        self.prepare(self.base0)
        self.git("checkout", "--quiet", "-b", "someones-work", cwd=self.tree)
        (self.tree / "a.txt").write_text("unfinished edit\n")
        with self.assertRaisesRegex(validate_bump.Refused, "not a detached worktree root"):
            self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "unfinished edit\n")

    def test_a_new_tree_inside_a_candidate_is_refused(self) -> None:
        self.prepare(self.base0)
        with self.assertRaisesRegex(validate_bump.Refused, "would lie inside the worktree"):
            self.prepare(self.base1, tree=self.tree / "nested")
        self.assertFalse((self.tree / "nested").exists())
        # Inside the primary checkout is the documented default place.
        self.prepare(self.base1, tree=self.root / "scratch-trees" / "inner")

    def test_fetch_metadata_and_hooks_stay_out_of_the_checkout(self) -> None:
        hooks = self.root / ".git" / "hooks"
        hooks.mkdir(exist_ok=True)
        for hook in ("post-commit", "post-checkout", "post-merge", "pre-merge-commit"):
            (hooks / hook).write_text(f"#!/bin/sh\ntouch '{self.root}/hook-ran-{hook}'\n")
            (hooks / hook).chmod(0o755)
        self.prepare(self.base1)
        self.assertEqual(list(self.root.glob("hook-ran-*")), [])
        self.assertIn("--no-write-fetch-head", self.fetches[0])

    def test_only_files_the_tree_accounts_for_may_be_present(self) -> None:
        self.prepare(self.base1)
        (self.tree / "build").mkdir()
        (self.tree / "build" / "out.olean").write_text("cache\n")
        (self.tree / ".lake").mkdir()
        (self.tree / ".lake" / "Cached.lean").write_text("-- a dependency's source\n")
        self.prepare(self.base1)  # outputs that the tree's own .gitignore ignores are fine
        self.assertEqual(validate_bump.untracked(self.tree), [])
        cases = {
            "an ordinary untracked file": ("Extra.lean", None),
            "a file hidden by the checkout's info/exclude": ("Hidden.lean", "Hidden.lean\n"),
            "a Lean source under a path the tree ignores": ("scratch/Sneaky.lean", None),
        }
        exclude = self.root / ".git" / "info" / "exclude"
        exclude.parent.mkdir(exist_ok=True)
        for name, (path, rule) in cases.items():
            with self.subTest(name):
                exclude.write_text(rule or "")
                target = self.tree / path
                target.parent.mkdir(exist_ok=True)
                target.write_text("-- not in the reported tree\n")
                self.assertEqual(validate_bump.untracked(self.tree), [path])
                with self.assertRaisesRegex(validate_bump.Refused, "does not account for"):
                    self.prepare(self.base1)
                target.unlink()
        # A global excludes file is the checkout's too.
        ignore = pathlib.Path(self.tmp.name) / "global-ignore"
        ignore.write_text("Global.lean\nnotes.txt\n")
        self.git("config", "core.excludesFile", str(ignore))
        (self.tree / "notes.txt").write_text("x\n")
        self.assertEqual(validate_bump.untracked(self.tree), ["notes.txt"])

    def test_local_merge_settings_cannot_turn_a_conflict_into_a_candidate(self) -> None:
        self.git("checkout", "--quiet", "-b", "left", self.base0)
        self.write("new.txt", "left\n")
        left = self.commit("left adds")
        self.git("checkout", "--quiet", "-b", "right", self.base0)
        self.write("new.txt", "right\n")
        right = self.commit("right adds")
        self.git("checkout", "--quiet", "main")
        self.git("config", "merge.default", "union")
        with self.assertRaisesRegex(validate_bump.Refused, r"text merge: new\.txt"):
            self.prepare(left, right)
        self.git("config", "--unset", "merge.default")
        external = pathlib.Path(self.tmp.name) / "external-attributes"
        external.write_text("new.txt merge=union\n")
        self.git("config", "core.attributesFile", str(external))
        with self.assertRaisesRegex(validate_bump.Refused, r"text merge: new\.txt"):
            self.prepare(left, right)
        self.git("config", "--unset", "core.attributesFile")
        info = self.root / ".git" / "info"
        info.mkdir(exist_ok=True)
        (info / "attributes").write_text("new.txt merge=union\n")
        with self.assertRaisesRegex(validate_bump.Refused, "sets attributes"):
            self.prepare(left, right)

    def test_a_replacement_ref_does_not_change_the_merged_head(self) -> None:
        self.git("checkout", "--quiet", "-b", "other-pin", self.base0)
        self.write("pin.txt", "a different pin\n")
        other = self.commit("other pin")
        self.git("checkout", "--quiet", "main")
        self.git("replace", self.head, other)
        self.prepare(self.base1)
        self.assertEqual((self.tree / "pin.txt").read_text(), "new pin\n")

    def test_a_subdirectory_of_its_own_tree_is_refused_and_the_tree_kept(self) -> None:
        self.git("checkout", "--quiet", "-b", "deep", self.base0)
        (self.root / "sub").mkdir()
        self.write("sub/c.txt", "nested\n")
        deep = self.commit("a directory")
        self.git("checkout", "--quiet", "main")
        self.prepare(deep, head=deep)
        (self.tree / "a.txt").write_text("work in the containing worktree\n")
        before = self.git("rev-parse", "HEAD", cwd=self.tree)
        with self.assertRaisesRegex(validate_bump.Refused, "not a detached worktree root"):
            self.prepare(self.base1, tree=self.tree / "sub")
        self.assertEqual((self.tree / "a.txt").read_text(), "work in the containing worktree\n")
        self.assertEqual(self.git("rev-parse", "HEAD", cwd=self.tree), before)

    def test_a_marked_worktree_of_another_repository_is_refused(self) -> None:
        other = pathlib.Path(self.tmp.name).resolve() / "other"
        other.mkdir()
        self.git("init", "--quiet", "--initial-branch=main", cwd=other)
        (other / "x.txt").write_text("x\n")
        self.git("add", "-A", cwd=other)
        self.git("commit", "--quiet", "-m", "x", cwd=other)
        (other / ".git" / validate_bump.MARKER).write_text("copied marker\n")
        self.assertFalse(validate_bump.own_tree(self.root, other))

    def test_a_conflict_is_refused_and_leaves_the_tree_clean(self) -> None:
        self.git("checkout", "--quiet", "-b", "clash", self.base0)
        self.write("b.txt", "clashes\n")
        clash = self.commit("clash")
        self.git("checkout", "--quiet", "main")
        with self.assertRaisesRegex(validate_bump.Refused, r"does not merge into `main`.*b\.txt"):
            self.prepare(self.base1, clash)
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")

    def test_a_configured_merge_driver_is_replaced_by_the_text_merge(self) -> None:
        # GitHub ignores custom drivers. A local driver that would resolve the conflict must not
        # make the candidate tree differ from an ordinary text merge.
        self.git("checkout", "--quiet", "-b", "attrs", self.base0)
        self.write(".gitattributes", "list.txt merge=leanagg\n")
        self.write("list.txt", "import A\n")
        attrs = self.commit("attributes")
        self.write("list.txt", "import A\nimport B\n")
        ours = self.commit("ours")
        self.git("checkout", "--quiet", "-b", "theirs", attrs)
        self.write("list.txt", "import A\nimport C\n")
        theirs = self.commit("theirs")
        self.git("checkout", "--quiet", "main")
        self.git("config", "merge.leanagg.driver", "true")  # "resolves" by keeping ours
        options = validate_bump.text_merge_config(self.root)
        self.assertIn(f"merge.leanagg.driver={validate_bump.TEXT_MERGE}", options)
        with self.assertRaisesRegex(validate_bump.Refused, r"text merge: list\.txt"):
            self.prepare(ours, theirs)

    def test_one_run_at_a_time_may_use_a_tree(self) -> None:
        with validate_bump.exclusive(self.root, self.tree):
            with self.assertRaisesRegex(validate_bump.Refused, "another validate_bump run"):
                with validate_bump.exclusive(self.root, self.tree):
                    self.fail("the second run entered")
            with validate_bump.exclusive(self.root, self.tree.with_name("other-tree")):
                pass
        with validate_bump.exclusive(self.root, self.tree):
            pass


class ValidateTests(unittest.TestCase):
    PREPARED, BUILT = "9" * 40, "7" * 40

    def validate(self, *, mains=(BASE,), check_ok=True, head=None, dirty="", rounds=2, extra=(),
                 check="scripts/check.sh --base {base}"):
        shas = iter(list(mains) + [mains[-1]] * 10)
        runs: list[list[str]] = []

        def git(*args, cwd):
            return (head or self.PREPARED) if args[0] == "rev-parse" else dirty

        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(validate_bump, "check_head"), \
             patch.object(validate_bump, "main_sha", side_effect=lambda *a: next(shas)), \
             patch.object(validate_bump, "prepare_tree",
                          return_value=(self.PREPARED, self.BUILT)) as prepare, \
             patch.object(validate_bump, "run_check", return_value=check_ok) as checked, \
             patch.object(validate_bump, "git", side_effect=git), \
             patch.object(validate_bump, "untracked", return_value=list(extra)), \
             patch.object(validate_bump, "exclusive", return_value=contextlib.nullcontext()), \
             patch.object(validate_bump.subprocess, "run",
                          side_effect=lambda c, **_: runs.append(c)), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            try:
                code = validate_bump.validate("o", "r", 12, SHA, root=pathlib.Path(tmp),
                                              tree=pathlib.Path(tmp) / "t", check=check,
                                              rounds=rounds)
            except (validate_bump.Refused, validate_bump.GhError) as error:
                code = f"{type(error).__name__}: {error}"
        self.assertEqual(runs, [])  # it never runs `gh` to change anything
        return code, out.getvalue(), prepare, checked

    def test_the_report_names_main_the_head_the_tree_and_the_check(self) -> None:
        code, out, prepare, checked = self.validate()
        self.assertEqual(code, 0, out)
        self.assertEqual(checked.call_args.args[0], f"scripts/check.sh --base {BASE}")
        self.assertEqual(prepare.call_args.args[5:], (BASE, SHA))
        for part in (f"Validated: `scripts/check.sh --base {BASE}` passed on a local candidate",
                     f"main:    {BASE}", f"PR head: {SHA} (#12)", f"tree:    {self.BUILT}",
                     "the merge group's build is what validates"):
            self.assertIn(part, out)

    def test_another_check_is_reported_as_a_diagnosis(self) -> None:
        code, out, *_ = self.validate(check="lake build Foo")
        self.assertEqual(code, 0, out)
        self.assertIn("Diagnosis only (not the full check): `lake build Foo` passed", out)
        self.assertNotIn("Validated", out)

    def test_a_failed_check_or_changed_tree_is_refused(self) -> None:
        for kwargs, text in (({"check_ok": False}, "failed on"),
                             ({"dirty": " M a.txt"}, "no longer exactly the prepared commit"),
                             ({"head": "3" * 40}, "no longer exactly the prepared commit"),
                             ({"extra": ["New.lean"]}, "no longer exactly the prepared commit")):
            code, *_ = self.validate(**kwargs)
            self.assertIn(text, code)

    def test_main_moving_is_checked_again_and_reported(self) -> None:
        other = "c" * 40
        code, out, prepare, _ = self.validate(mains=(BASE, other, other, other))
        self.assertEqual(code, 0, out)
        self.assertEqual([c.args[5] for c in prepare.call_args_list], [BASE, other])
        self.assertIn(f"main:    {other}", out)
        self.assertNotIn("has since moved", out)
        moving = [f"{i:040x}" for i in range(1, 9)]
        code, out, prepare, _ = self.validate(mains=moving, rounds=2)
        self.assertEqual(code, 0, out)
        self.assertIn(f"main:    {moving[2]}", out)
        self.assertIn(f"`main` has since moved to {moving[3]}", out)


class MainTests(unittest.TestCase):
    def test_exit_statuses_and_arguments(self) -> None:
        for effect, status in ((validate_bump.Refused("x"), 1), (validate_bump.GhError("x"), 2)):
            out = io.StringIO()
            with patch.object(validate_bump, "validate", side_effect=effect), \
                 contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                self.assertEqual(validate_bump.main(["12", SHA]), status)
        for argv in (["12", "abc"], ["12", SHA, "--merge"], ["12", SHA, "--rounds", "0"]):
            with self.subTest(argv), contextlib.redirect_stderr(io.StringIO()), \
                 self.assertRaises(SystemExit):
                validate_bump.main(argv)


if __name__ == "__main__":
    unittest.main()
