"""Exercise contributor previews with real Git history and offline build commands."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import preview_bump as preview  # noqa: E402


class PreviewTest(unittest.TestCase):
    def git(self, root, *args):
        return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

    def commit(self, root, name, value):
        (root / name).write_text(value + "\n")
        self.git(root, "add", name)
        self.git(root, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                 "commit", "-qm", value)
        return self.git(root, "rev-parse", "HEAD")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name).resolve()
        self.repo, self.root, self.log = base / "upstream", base / "my fork", base / "called"
        self.repo.mkdir()
        self.git(self.repo, "init", "-q", "-b", "main")
        (self.repo / "scripts").mkdir()
        for name in ("build.sh", "check.sh"):
            script = self.repo / "scripts" / name
            script.write_text(
                '#!/bin/sh\n'
                'printf "%s\\n" "$PWD" "$0" "$*" "$COMPLEXITYLIB_CACHE_EXTRA_URLS" '
                '"$COMPLEXITYLIB_CACHE_CHECKOUT" > "$LOG"\nexit "${EXIT:-0}"\n')
            script.chmod(0o755)
        (self.repo / ".gitignore").write_text(".worktrees/\n.lake/\n")
        self.git(self.repo, "add", ".")
        self.base = self.commit(self.repo, "lake-manifest.json", "old")
        self.git(self.repo, "clone", "-q", str(self.repo), str(self.root))
        self.git(self.root, "remote", "set-url", "origin", str(base / "no-origin"))
        self.head = self.commit(self.root, "Local.lean", "my change")
        self.git(self.repo, "checkout", "-qb", "bump/next")
        self.tip = self.commit(self.repo, "lake-manifest.json", "new")
        self.tree = self.root / ".worktrees" / f"preview-{self.head[:12]}-{self.tip[:12]}"
        remote = patch.object(preview, "UPSTREAM", str(self.repo))
        remote.start()
        self.addCleanup(remote.stop)
        env = patch.dict(os.environ, {"PATH": os.environ["PATH"], "HOME": str(base),
                                      "LOG": str(self.log)}, clear=True)
        env.start()
        self.addCleanup(env.stop)

    def test_isolated_preview_uses_both_parents_and_reuses_clean_tree(self):
        (self.root / "Local.lean").write_text("staged")
        self.git(self.root, "add", "Local.lean")
        (self.root / "Local.lean").write_text("unstaged")
        (self.root / "extra").write_text("untracked")
        fetch = self.root / ".git/FETCH_HEAD"
        fetch.write_text("unchanged")
        refs = self.git(self.root, "show-ref")
        self.assertEqual(preview.preview_bump(self.root, []), 0)
        self.assertEqual(self.log.read_text().splitlines(), [
            str(self.tree), "scripts/check.sh", f"--focused --base {self.tip}",
            preview.BUCKET, str(self.tree)])
        self.assertEqual(self.git(self.tree, "show", "-s", "--format=%P"), f"{self.tip} {self.head}")
        self.assertEqual((self.tree / "Local.lean").read_text(), "my change\n")
        self.assertEqual((self.tree / "lake-manifest.json").read_text(), "new\n")
        self.assertEqual(self.git(self.root, "show-ref"), refs)
        self.assertEqual(fetch.read_text(), "unchanged")
        self.assertEqual(self.git(self.root, "show", ":Local.lean"), "staged")
        self.assertEqual((self.root / "Local.lean").read_text(), "unstaged")
        self.assertEqual((self.root / "extra").read_text(), "untracked")
        self.assertEqual((self.root / "lake-manifest.json").read_text(), "old\n")
        self.assertFalse((self.root / ".git/shallow").exists())
        with patch.dict(os.environ, EXIT="7", COMPLEXITYLIB_CACHE_URL=""):
            self.assertEqual(preview.preview_bump(self.root, ["Local"]), 7)
        self.assertEqual(self.log.read_text().splitlines()[1:4],
                         ["scripts/build.sh", "--wfail --iofail Local", ""])

    def test_no_bump_uses_main_and_normal_origins(self):
        self.git(self.repo, "checkout", "-q", "main")
        self.git(self.repo, "branch", "-D", "bump/next")
        self.assertEqual(preview.preview_bump(self.root, []), 0)
        self.assertEqual(self.log.read_text().splitlines()[2:4], [f"--focused --base {self.base}", ""])

    def test_main_tooling_drift_is_not_a_contributor_edit(self):
        self.git(self.repo, "checkout", "-q", "main")
        start = self.commit(self.repo, "scripts/new.py", "# after staging")
        self.git(self.root, "fetch", "-q", str(self.repo), start)
        self.git(self.root, "checkout", "-q", "--detach", start)
        self.commit(self.root, "Topic.lean", "contributor change")
        self.assertEqual(preview.preview_bump(self.root, []), 0)
        path, _, args, *_ = self.log.read_text().splitlines()
        baseline = args.split()[-1]
        self.assertEqual(self.git(path, "diff", "--name-only", baseline, "HEAD"), "Topic.lean")
        self.assertEqual(self.git(path, "show", f"{baseline}:lake-manifest.json"), "new")
        self.git(path, "merge-base", "--is-ancestor", self.tip, "HEAD")

    def test_tracked_cache_link_is_rejected_after_checkout(self):
        (self.root / ".lake").symlink_to(self.repo)
        self.git(self.root, "add", "-f", ".lake")
        self.commit(self.root, "Local.lean", "tracked cache link")
        with self.assertRaisesRegex(preview.Refused, "unsafe cache"):
            preview.preview_bump(self.root, [])
        self.assertFalse(self.log.exists())

    def test_nested_cache_links_on_reuse_stop_before_build(self):
        self.assertEqual(preview.preview_bump(self.root, []), 0)
        self.log.unlink()
        for name in ("cache-bootstrap", "build/lib/lean", "packages/cslib/.lake/build"):
            with self.subTest(name=name):
                link = self.tree / ".lake" / name
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(self.repo)
                with self.assertRaisesRegex(preview.Refused, "unsafe cache"):
                    preview.preview_bump(self.root, [])
                link.unlink()
                self.assertFalse(self.log.exists())

    def test_conflict_does_not_run_build(self):
        self.commit(self.repo, "Local.lean", "other change")
        with self.assertRaisesRegex(preview.Refused, "Local.lean"):
            preview.preview_bump(self.root, [])
        self.assertFalse(self.log.exists())

    def test_pin_override_refused_even_on_clean_merge(self):
        self.commit(self.root, "lean-toolchain", "other")
        with self.assertRaisesRegex(preview.Refused, "override"):
            preview.preview_bump(self.root, [])
        self.assertFalse(self.log.exists())

    def test_preserves_edits_and_rejects_repurposed_preview(self):
        self.assertEqual(preview.preview_bump(self.root, []), 0)
        self.log.unlink()
        (self.tree / "Local.lean").write_text("repair")
        with self.assertRaisesRegex(preview.Refused, "preview changed"):
            preview.preview_bump(self.root, [])
        self.git(self.tree, "checkout", "-qb", "keep")
        with self.assertRaisesRegex(preview.Refused, "not this detached preview"):
            preview.preview_bump(self.root, [])
        self.assertEqual((self.tree / "Local.lean").read_text(), "repair")
        self.assertFalse(self.log.exists())

    def test_existing_unowned_path_is_left_alone(self):
        self.tree.mkdir(parents=True)
        with self.assertRaisesRegex(preview.Refused, "not this detached preview"):
            preview.preview_bump(self.root, [])
        self.assertFalse(self.log.exists())
        self.assertEqual(list(self.tree.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
