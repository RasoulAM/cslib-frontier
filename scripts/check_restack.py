#!/usr/bin/env python3
"""Check whether a restacked pull request still makes exactly the change that was approved.

Usage: python3 scripts/check_restack.py APPROVED NEW [--base REF] [--approved-base REF]

A restack (merging `main` into a branch, or rebasing it) gives the PR a new head, and approvals
name heads. This script replays the approved change, from its base to APPROVED, onto the `main`
commit that NEW is based on, using `git merge-tree`. That replay is what the merge
queue would build from the approved head on that `main`. NEW passes when its tree equals the replay
exactly, including every path, mode and byte, and the replay has no conflicts. Even a conflict
resolved to the replay's tentative content needs review. Lake discovers modules by glob (#19085),
so no generated root import file needs special treatment.

Bases: NEW is based on its merge base with `--base` (default `origin/main`; run `git fetch origin`
first, since a stale ref only produces a false "differs"). APPROVED is based on its merge base
with `--approved-base`, or with `--base` when that is not given. For any PR approved while it was
based on another branch (a stacked PR), pass that branch's head at approval time as
`--approved-base`. Otherwise the replayed change includes the lower branch's changes, which were
not reviewed in this PR, and they would carry the approval if the lower PR never landed.
A stacked PR may also have merged a newer `main` than the lower head before approval. Then the
change from the lower head alone would include that `main`, and later `main` commits that rewrite
the same lines would make the replay conflict where the PR changed nothing. So with
`--approved-base`, APPROVED's merge base with it is compared with APPROVED's merge base with
`--base`. When one contains the other, the later one is the approved change's base. Otherwise the
base is the merge of the two, which the result names. Where that merge conflicts, the approved
head's resolution counts as part of the approved change: such a path passes only when the replay
leaves it as the new `main` has it, and otherwise needs review as a replay conflict. Conflict
markers in the base already make a differing resolution conflict in the replay; a conflict without
markers, such as a file that one side deleted and the other modified, is checked against the new
`main` directly. The result names those paths too. The lower branch's changes are in
that base either way, so they are never replayed: when the lower PR never landed, a new head that
still carries them differs from the replay.

The replay uses the attributes in the new head's base commit (`--attr-source`) and no others: it
ignores `core.attributesFile` and the system file, and refuses to run when `info/attributes` sets
anything. The replay pins merge settings (including the rename limit) and binds repository
drivers (`bibkeys`, `sourcesmd`, `assumptionsmd`, `witnessesjson`, and `leanagg` on older bases)
to the resolvers in this checkout. Other configured drivers report a conflict. Configured
drivers shadowing a built-in (`text`, `binary`, `union`) cause the check to refuse the replay.
It ignores replace refs, grafts and the commit-graph file, drops `GIT_TEST_*` variables, and
refuses shallow repositories. The script still trusts the object store and the refs it is given.
The non-author who queues reruns it in their own clone after `git fetch origin`, from a checkout
of current `origin/main`. The replay runs this checkout's code.

Exit status: 0 when NEW is the replayed approved change; 1 when it differs (the differing paths
and diffs are printed); 2 on a usage or Git error, including an approved change that is empty
relative to its base. A missing commit is fetched from `origin` by its hash. Requires Git 2.42 or
later.

A pass does not replace CI: the replay combines the approved change with newer `main`, which the
merge queue tests in any case. The carry-forward rule is in AGENTS.md ("Restacks").
"""

from __future__ import annotations

import argparse
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# At most this many diff lines are printed per differing path.
MAX_DIFF_LINES = 60
# Fixed merge settings, so the replay does not depend on the caller's Git configuration.
MERGE_CONFIG = ("-c", "merge.conflictStyle=merge", "-c", "merge.renames=true",
                "-c", "merge.directoryRenames=conflict", "-c", "merge.renormalize=false",
                "-c", "merge.default=text", "-c", "merge.renameLimit=7000")
# Built-in drivers; a configured driver with one of these names would replace it.
BUILTIN_DRIVERS = frozenset({"text", "binary", "union"})
# Removed from the environment: `GIT_CONFIG` redirects only `git config`, so it would hide
# configured drivers from `driver_config` while `merge-tree` still ran them.
# `GIT_TEST_*` variables are dropped too: `GIT_TEST_COMMIT_GRAPH`, for one, loads the commit-graph
# file whatever `core.commitGraph` says.
UNSET_VARIABLES = ("GIT_ATTR_SOURCE", "GIT_CONFIG", "GIT_SHALLOW_FILE")
# The drivers that `.gitattributes` names for `references.bib`, `manual/sources.md`,
# `manual/programs-crypto-and-probability/assumptions.md`,
# `scripts/reduction_witnesses_baseline.json`, and historical root imports (older bases).
BIB_DRIVER = "bibkeys"
BIB_RESOLVER = ROOT / "scripts" / "resolve_bib_conflict.py"
SOURCES_DRIVER = "sourcesmd"
SOURCES_RESOLVER = ROOT / "scripts" / "resolve_sources_conflict.py"
AGGREGATE_DRIVER = "leanagg"
AGGREGATE_RESOLVER = ROOT / "scripts" / "resolve_aggregate_conflict.py"
ASSUMPTIONS_DRIVER = "assumptionsmd"
ASSUMPTIONS_RESOLVER = ROOT / "scripts" / "resolve_assumptions_conflict.py"
WITNESSES_DRIVER = "witnessesjson"
WITNESSES_RESOLVER = ROOT / "scripts" / "resolve_witnesses_conflict.py"
CONFLICT_MARKER = re.compile(rb"^(<{7}|={7}|>{7})( |$)")


class GitError(Exception):
    pass


def environment() -> dict[str, str]:
    """The caller's environment without system attributes, replace refs, grafts or prompts."""
    env = {key: value for key, value in os.environ.items()
           if key not in UNSET_VARIABLES and not key.startswith("GIT_TEST_")}
    env.update(GIT_ATTR_NOSYSTEM="1", GIT_NO_REPLACE_OBJECTS="1", GIT_GRAFT_FILE=os.devnull,
               GIT_TERMINAL_PROMPT="0")
    return env


def git(root: Path, *args: str, ok: tuple[int, ...] = (0,)) -> subprocess.CompletedProcess[bytes]:
    # The commit-graph file is a cache of parents that a local edit could falsify.
    result = subprocess.run(["git", "-c", "core.commitGraph=false", "-C", str(root), *args],
                            capture_output=True, env=environment())
    if result.returncode not in ok:
        message = result.stderr.decode("utf-8", "replace").strip()
        raise GitError(f"git {' '.join(args)}: {message}")
    return result


def out(root: Path, *args: str) -> str:
    return git(root, *args).stdout.decode().strip()


def resolve(root: Path, ref: str) -> str:
    """The commit `ref` names, fetching it from `origin` by hash when it is missing locally."""
    try:
        return out(root, "rev-parse", "--verify", "--quiet", "--end-of-options", f"{ref}^{{commit}}")
    except GitError:
        if not re.fullmatch(r"[0-9a-f]{7,40}", ref):
            raise GitError(f"unknown revision `{ref}`") from None
    try:
        git(root, "fetch", "--no-tags", "--quiet", "origin", ref)
    except GitError as error:
        raise GitError(f"`{ref}` is not available locally and could not be fetched: {error}")
    return out(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")


def merge_base(root: Path, base: str, head: str) -> str:
    try:
        return out(root, "merge-base", base, head)
    except GitError:
        raise GitError(f"`{head}` has no merge base with `{base}`") from None


def tree(root: Path, commit: str) -> str:
    return out(root, "rev-parse", f"{commit}^{{tree}}")


def check_local_attributes(root: Path) -> None:
    """Refuse when the repository's own `info/attributes`, which Git cannot disable, sets anything."""
    path = Path(out(root, "rev-parse", "--path-format=absolute", "--git-path", "info/attributes"))
    if path.is_file() and any(line.strip() and not line.lstrip().startswith("#")
                              for line in path.read_text(errors="replace").splitlines()):
        raise GitError(f"{path} sets attributes, which could change the replay; "
                       "move them aside or run the check in another clone")


def driver_config(root: Path, scripts: Path | None = None) -> list[str]:
    """`-c` options pinning every merge driver the replay could run: `bibkeys`, `sourcesmd`,
    `assumptionsmd`, `witnessesjson`, and `leanagg` run the resolvers in `scripts` (default this
    checkout's), and every other configured driver reports a conflict without merging."""
    listed = git(root, "config", "--null", "--name-only", "--get-regexp",
                 r"^merge\..*\.driver$", ok=(0, 1))
    names = {key[len("merge."):-len(".driver")]
             for key in listed.stdout.decode("utf-8", "surrogateescape").split("\0") if key}
    names -= {BIB_DRIVER, SOURCES_DRIVER, AGGREGATE_DRIVER, ASSUMPTIONS_DRIVER, WITNESSES_DRIVER}
    if names & BUILTIN_DRIVERS:
        raise GitError(f"configured merge drivers {', '.join(sorted(names & BUILTIN_DRIVERS))} "
                       "would replace Git's built-in ones; run the check in another clone")
    if any("=" in name or "\n" in name for name in names):
        raise GitError("a configured merge driver name contains `=` or a newline, so the replay "
                       "cannot disable it; run the check in another clone")
    # Git expands `%` in a driver command, so a literal `%` in a path is doubled.
    resolvers = (BIB_RESOLVER, SOURCES_RESOLVER, AGGREGATE_RESOLVER, ASSUMPTIONS_RESOLVER,
                 WITNESSES_RESOLVER)
    if scripts:
        resolvers = tuple(scripts / resolver.name for resolver in resolvers)
    python, bib, sources, aggregate, assumptions, witnesses = (
        shlex.quote(str(p)).replace("%", "%%") for p in (sys.executable, *resolvers)
    )
    options = [
        "-c", f"merge.{BIB_DRIVER}.driver={python} {bib} --driver %O %A %B",
        "-c", f"merge.{SOURCES_DRIVER}.driver={python} {sources} --driver %O %A %B",
        "-c", f"merge.{AGGREGATE_DRIVER}.driver={python} {aggregate} %O %A %B",
        "-c", f"merge.{ASSUMPTIONS_DRIVER}.driver={python} {assumptions} --driver %O %A %B",
        "-c", f"merge.{WITNESSES_DRIVER}.driver={python} {witnesses} --driver %O %A %B",
    ]
    for name in sorted(names):
        options += ["-c", f"merge.{name}.driver=exit 1"]
    return options


def replay(root: Path, approved_base: str, approved: str, onto: str) -> tuple[str, set[str]]:
    """The tree of `approved_base..approved` merged onto `onto`, and the paths that conflicted."""
    check_local_attributes(root)
    return merge_tree(root, replay_options(root, onto), f"--merge-base={approved_base}", onto,
                      approved)


def replay_options(root: Path, attributes: str) -> tuple[str, ...]:
    """The global options of every merge: the attributes in `attributes` and no others, the fixed
    merge settings and the pinned drivers."""
    return (f"--attr-source={attributes}", "-c", f"core.attributesFile={os.devnull}",
            *MERGE_CONFIG, *driver_config(root))


def stacked_base(root: Path, lower: str, main_base: str, attributes: str
                 ) -> tuple[str, tuple[str, str] | None, set[str]]:
    """The base of an approved stacked head whose merge base with the lower branch is `lower` and
    with `main` is `main_base`, the two commits merged into it (`None` when it is one of them) and
    the paths where that merge conflicted.

    When one of `lower` and `main_base` contains the other, the later one is the base: the lower
    branch's changes stay in the replay unless `main` has them. Otherwise the approved head has
    merged a `main` that the lower head lacks, and the base is a commit of their merge, which is
    the approved head without the PR's own change. A conflicted path keeps its markers, if any, so
    the approved head's resolution of it is part of the replayed change. `main` passes such a path
    only where the replay leaves it as the new `main` has it. The merge uses the attributes in
    `attributes`."""
    if ancestor(root, main_base, lower):
        return lower, None, set()
    if ancestor(root, lower, main_base):
        return main_base, None, set()
    check_local_attributes(root)
    merged, conflicts = merge_tree(root, replay_options(root, attributes), lower, main_base)
    commit = out(root, "-c", "user.name=check_restack", "-c", "user.email=check_restack@invalid",
                 "commit-tree", merged, "-p", lower, "-p", main_base, "-m",
                 "check_restack: the approved head without the PR's own change")
    return commit, (lower, main_base), conflicts


def ancestor(root: Path, older: str, newer: str) -> bool:
    return git(root, "merge-base", "--is-ancestor", older, newer, ok=(0, 1)).returncode == 0


def merge_tree(root: Path, options: tuple[str, ...], *args: str) -> tuple[str, set[str]]:
    """`git merge-tree --write-tree` with the global `options` and the arguments `args`: the tree
    it writes and the paths that conflicted."""
    result = git(root, *options, "merge-tree", "--write-tree", "--name-only", "-z", "--no-messages",
                 *args, ok=(0, 1))
    fields = result.stdout.split(b"\0")
    if not re.fullmatch(rb"[0-9a-f]{40,64}", fields[0]):
        raise GitError("unexpected `git merge-tree` output; Git 2.42 or later is required")
    conflicts = {f.decode("utf-8", "surrogateescape") for f in fields[1:] if f}
    return fields[0].decode(), conflicts


def changed_paths(root: Path, left: str, right: str) -> list[str]:
    raw = git(root, "diff-tree", "-r", "--name-only", "-z", "--no-renames",
              "--ignore-submodules=none", left, right)
    return [p.decode("utf-8", "surrogateescape") for p in raw.stdout.split(b"\0") if p]


def blob(root: Path, treeish: str, path: str) -> bytes | None:
    result = git(root, "cat-file", "blob", f"{treeish}:{path}", ok=(0, 128))
    return result.stdout if result.returncode == 0 else None


def tree_entries(root: Path, commit: str) -> dict[str, str]:
    """The mode of every path in `commit`'s tree, directories included."""
    raw = git(root, "ls-tree", "-r", "-t", "-z", "--full-tree", commit).stdout
    rows = (row.split(b"\t", 1) for row in raw.split(b"\0") if row)
    return {path.decode("utf-8", "surrogateescape"): info.split(b" ", 1)[0].decode()
            for info, path in rows}


def excerpt(lines: list[str]) -> list[str]:
    shown = ["  " + line.replace("\r", "\\r") for line in lines[:MAX_DIFF_LINES] if line]
    if len(lines) > MAX_DIFF_LINES:
        shown.append(f"  ... {len(lines) - MAX_DIFF_LINES} more lines")
    return shown


def show(root: Path, replayed: str, new: str, path: str) -> list[str]:
    diff = git(root, "diff", "--no-ext-diff", "--no-textconv", "--no-color", "--no-renames",
               "--src-prefix=replayed/", "--dst-prefix=new/", replayed, new, "--", path)
    return excerpt(diff.stdout.decode("utf-8", "replace").split("\n"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("approved", help="the approved head commit")
    parser.add_argument("new", help="the new head")
    parser.add_argument("--base", default="origin/main",
                        help="the branch both heads target (default origin/main)")
    parser.add_argument("--approved-base",
                        help="base of the approved head, e.g. a lower PR's head (stacked PRs)")
    parser.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    root = args.root
    try:
        approved = resolve(root, args.approved)
        new = resolve(root, args.new)
        base = resolve(root, args.base)
        approved_ref = resolve(root, args.approved_base) if args.approved_base else base
        if out(root, "rev-parse", "--is-shallow-repository") == "true":
            raise GitError("the repository is shallow, so merge bases may be wrong; "
                           "run `git fetch --unshallow origin` first")
        approved_base = merge_base(root, approved_ref, approved)
        new_base = merge_base(root, base, new)
        merged, base_conflicts = None, set()
        if args.approved_base:
            approved_base, merged, base_conflicts = stacked_base(
                root, approved_base, merge_base(root, base, approved), new_base)
        origin = (f"the merge of {merged[0][:12]} and {merged[1][:12]}" if merged
                  else approved_base[:12])
        if tree(root, approved_base) == tree(root, approved):
            raise GitError(f"the approved head {approved[:12]} makes no change relative to "
                           f"{origin}; check --approved-base")
        replayed, conflicts = replay(root, approved_base, approved, new_base)
        # A conflicted path of the base merge may carry no markers (a deletion, a binary file), so
        # the approved head's choice there can look unchanged. It passes only when the replay has
        # the new `main`'s version.
        if base_conflicts:
            conflicts |= base_conflicts & set(changed_paths(root, replayed, tree(root, new_base)))
        new_tree = tree(root, new)
        differing = [] if replayed == new_tree else changed_paths(root, replayed, new_tree)
        if replayed != new_tree and not differing:
            raise GitError("the trees differ but no differing path was found")
    except GitError as error:
        print(f"check_restack: {error}", file=sys.stderr)
        return 2
    if base_conflicts:
        origin += f", which conflicted in {', '.join(sorted(base_conflicts))}"
    heads = (f"approved {approved[:12]} (from {origin}) replayed onto {new_base[:12]}, "
             f"new {new[:12]}")
    # A conflicted path needs review even when the new head matches the replay's tentative content
    # (as when it keeps a file that `main` deleted). Identical trees pass only without conflicts.
    rejected = sorted(set(differing) | conflicts)
    if not rejected:
        print(f"Restack check: identical to the approved change: {heads}. "
              f"Command: python3 scripts/check_restack.py {approved} {new}"
              + (f" --approved-base {args.approved_base}" if args.approved_base else "")
              + (f" --base {args.base}" if args.base != "origin/main" else ""))
        return 0
    print(f"Restack check: differs from the approved change: {heads}.")
    for path in rejected:
        reason = ("the replay conflicted here; review how it was resolved" if path in conflicts
                  else "the new head differs from the replayed approved change")
        print(f"{path!r}: {reason}" if not path.isprintable() else f"{path}: {reason}")
        print("\n".join(show(root, replayed, new, path)))
    return 1


if __name__ == "__main__":
    sys.exit(main())
