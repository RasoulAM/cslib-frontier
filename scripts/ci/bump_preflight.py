#!/usr/bin/env python3
# Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build a small set of sensitive clients and cumulative bump/next repairs before full CI."""

import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cache"))
from bounded import run as bounded_run  # noqa: E402

# NonVacuity caught an instance change in #25620. ArithmeticRelativeRank needed fixes
# in #7736, #17678 and #20713, and adds only a few imports to that test's closure.
TESTS = {"CslibFrontierTests.NonVacuity", "CslibFrontierTests.ArithmeticRelativeRank"}
MAX_REPAIRS = 32
# Only plain module names under the three libraries of the full build. Leave other
# paths and Lake syntax (package, facet, glob, etc.) to that build.
MODULE = re.compile(rb"CslibFrontier(?:Tests|Results)?(?:/[A-Za-z_][A-Za-z_0-9]*)+\.lean")


def repairs(base: str) -> set[str]:
    if not re.fullmatch(r"[a-f0-9]{40}", base):
        raise ValueError("main merge base unavailable")
    # Cache restoration normally made the base available. Fetch just that commit
    # if missing in the runner's shallow checkout, never in a developer worktree.
    if subprocess.run(["git", "cat-file", "-e", f"{base}^{{commit}}"],
                      stderr=subprocess.DEVNULL).returncode:
        if (os.getenv("GITHUB_ACTIONS") != "true" or not Path(".git").is_dir()
                or subprocess.check_output(["git", "rev-parse", "--is-shallow-repository"]).strip() != b"true"
                or bounded_run(["git", "fetch", "--no-tags", "--depth=1", "origin", base],
                               timeout=30).returncode):
            raise ValueError("main merge base missing from checkout")
    paths = subprocess.check_output(["git", "diff", "--name-only", "--no-renames", "-z",
                                     "--diff-filter=AM", base, "HEAD", "--"])
    modules = {p[:-5].decode("ascii").replace("/", ".") for p in paths.split(b"\0")
               if MODULE.fullmatch(p) and not Path(os.fsdecode(p)).is_symlink()} - TESTS
    if len(modules) > MAX_REPAIRS:
        raise ValueError(f"{len(modules)} repair modules exceed the limit of {MAX_REPAIRS}")
    return modules


def main() -> None:
    try:
        extra = repairs(os.getenv("BUMP_BASE", ""))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f"Leaving repair selection to the full build ({error}).")
        extra = set()
    args = ["lake", "build", "--wfail", "--iofail", *sorted(TESTS | extra)]
    print("Bump compatibility check:", *args, flush=True)
    os.execvp("lake", args)


if __name__ == "__main__":
    main()
