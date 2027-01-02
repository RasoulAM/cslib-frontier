#!/usr/bin/env python3
"""Check committed work against Frontier's next pins in a separate local worktree."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

import check_restack as cr
from restack_mechanical import plain_merge
from validate_bump import GhError, IDENTITY, NO_HOOKS, Refused, common_dir, exclusive, untracked

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "https://github.com/cslib-community/cslib-frontier.git"
BUCKET = "https://storage.googleapis.com/complexitylib-bump-cache"


def upstream(root: Path) -> tuple[str, str, str]:
    """Resolve the public branch even in a fork. Fetch objects without updating tracking refs."""
    refs = cr.out(root, "ls-remote", "--heads", UPSTREAM, "refs/heads/bump/next", "refs/heads/main")
    tips = {ref: sha for sha, ref in (line.split() for line in refs.splitlines())}
    branch = "bump/next" if "refs/heads/bump/next" in tips else "main"
    if "refs/heads/main" not in tips:
        raise Refused("Frontier did not advertise main")
    tip, main = tips["refs/heads/" + branch], tips["refs/heads/main"]
    cr.out(root, *NO_HOOKS, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head",
           "--no-auto-maintenance", "--recurse-submodules=no", UPSTREAM, *dict.fromkeys((tip, main)))
    return branch, tip, main


def merge_commit(root: Path, tree: str, base: str, head: str) -> str:
    return cr.out(root, *IDENTITY, "commit-tree", "--no-gpg-sign", tree, "-p", base, "-p", head,
                  "-m", f"Local upgrade preview of {head} on {base}")


def prepare(root: Path, preview: Path, tip: str, head: str, main: str) -> str:
    """Never reset or clean an existing preview, even if its owner made a new commit."""
    cr.check_local_attributes(root)
    tree, conflicts = plain_merge(root, tip, head)
    if conflicts:
        raise Refused("merge conflicts in " + ", ".join(sorted(conflicts)))
    if cr.git(root, "diff", "--quiet", tip, tree, "--", "lean-toolchain", "lakefile.toml",
              "lakefile.lean", "lake-manifest.json", ok=(0, 1)).returncode:
        raise Refused("the local changes would override the selected toolchain or dependencies")
    if preview.is_symlink():
        raise Refused(f"refusing a symlink at {preview}")
    new = not preview.exists()
    if new:
        # Compare with the contributor's starting point on the same pins. Otherwise a tooling
        # change on main since staging can send an unrelated Lean edit to the full-check path.
        start = cr.out(root, "merge-base", head, main)
        base = tip
        if not cr.ancestor(root, start, tip):
            before, problems = plain_merge(root, tip, start)
            if not problems:
                base = merge_commit(root, before, tip, start)
        commit = tip if tip == head else merge_commit(root, tree, base, head)
        cr.out(root, *NO_HOOKS, "worktree", "add", "--quiet", "--detach", str(preview), commit)
    marker = Path(cr.out(preview, "rev-parse", "--absolute-git-dir")) / "preview-bump"
    if new:
        marker.write_text(commit + "\n")
    elif (Path(cr.out(preview, "rev-parse", "--show-toplevel")).resolve() != preview
          or common_dir(preview).resolve() != common_dir(root).resolve()
          or not marker.is_file() or marker.read_text().strip() != cr.out(preview, "rev-parse", "HEAD")
          or cr.out(preview, "rev-parse", "--abbrev-ref", "HEAD") != "HEAD"):
        raise Refused(f"existing path is not this detached preview: {preview}")
    # Checkout can introduce a tracked .lake link. An ignored cache or package output can
    # also have been redirected since the last run. Check both cases before any bootstrap.
    guard = Path(__file__).with_name("worktree.sh")
    if subprocess.run(["bash", str(guard), "check-cache", str(preview)], cwd=root).returncode:
        raise Refused(f"unsafe cache destination in {preview}")
    if (cr.tree(preview, "HEAD") != tree or cr.out(preview, "status", "--porcelain")
            or untracked(preview)):
        raise Refused(f"preview changed, leaving it untouched. Check edits in {preview}")
    return tip if tip == head else cr.out(preview, "rev-parse", "HEAD^1")


def preview_bump(root: Path, targets: list[str]) -> int:
    if any(os.environ.get(key) for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")):
        raise Refused("run outside Git hooks with the normal worktree and index")
    if cr.out(root, "rev-parse", "--is-shallow-repository") == "true":
        raise Refused("use a full clone for a local merge preview")
    head = cr.out(root, "rev-parse", "HEAD")
    if cr.out(root, "status", "--porcelain"):
        print("Only committed changes are included. Your working edits stay here.", flush=True)
    branch, tip, main = upstream(root)
    parent = common_dir(root).resolve().parent / ".worktrees"
    if parent.is_symlink():
        raise Refused(f"refusing a symlink at {parent}")
    preview = parent / f"preview-{head[:12]}-{tip[:12]}"
    print(f"Previewing {head[:12]} on Frontier {branch} {tip[:12]}", flush=True)
    with exclusive(root, preview):
        base = prepare(root, preview, tip, head, main)
        print(f"Local preview (detached): {preview}", flush=True)
        print(f"To work there: cd {shlex.quote(str(preview))}", flush=True)
        env = os.environ.copy()
        env["COMPLEXITYLIB_CACHE_CHECKOUT"] = str(preview)
        overrides = {"COMPLEXITYLIB_CACHE_URL", "COMPLEXITYLIB_CACHE_URLS"}
        if branch == "bump/next" and not overrides.intersection(env):
            env.setdefault("COMPLEXITYLIB_CACHE_EXTRA_URLS", BUCKET)
        command = (["scripts/build.sh", "--wfail", "--iofail", *targets] if targets else
                   ["scripts/check.sh", "--focused", "--base", base])
        print(shlex.join(command), flush=True)
        return subprocess.run(command, cwd=preview, env=env).returncode


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", help="Lake targets instead of the focused check")
    args = parser.parse_args()
    try:
        return preview_bump(ROOT, args.targets)
    except (OSError, cr.GitError, GhError, Refused) as exc:
        print(f"Upgrade preview failed: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
