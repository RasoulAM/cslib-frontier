# Would this change have helped?

Start with the decision. “Would the selector skip this build?” can be answered by replaying
the same changed paths. “Would the contributor have waited less?” also needs the review,
other checks and queue history. Keep those conclusions separate.

## Compare the same cases

- Pick cases by information available **before** the decision. Include cases where the
  existing tool stayed silent. Sampling only warnings hides newly introduced warnings.
- Pin the two versions and their dependencies. Give both the same input as it stood at
  decision time. If only edited text or the landed diff survives, say what it approximates.
  Report missing or failed cases separately. Never count them as agreement.
- Run just the decision logic offline in private scratch space. Inspect trusted code first.
  Treat PR contents as data. Never run contributor code, enqueue, post or rerun hosted jobs
  to simulate a decision.
- Pair outputs by case. Count changes in **both** directions and agreements. Read examples
  from each changed group. A warning about a dependency and a sentence explaining why a
  reviewer would *not* hold a PR can both contain “hold”. Inspect what the reader sees.
- If you tuned a proposal on these examples, freeze it and the test before trying fresh
  cases. Keep revisions of one PR together. Report how many cases actually exercised the
  change, even if very few did. Say which cases informed the design.

## Try a CI decision offline

From the root of a trusted Frontier checkout with Git, Python 3.9+ and the history of
[#19263](https://github.com/cslib-community/cslib-frontier/pull/19263), compare the two
standalone selectors on the landed paths of
[#12190](https://github.com/cslib-community/cslib-frontier/pull/12190). The example loads
only the pinned selectors. The earlier change supplies filenames. If a commit is missing,
use a checkout with that history or report the gap.

```bash
python3 -IB - <<'PY'
import os, runpy, subprocess, tempfile
from pathlib import Path

def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])

case = "cb2d0c081edbaa4e61d0812995b6364a768ba1d7"
after = "6f4eb8487eeb72faee821d4270a4b57fca390ee1"
diff = git("diff", "--no-renames", "--name-only", "-z", case + "^", case, "--")
paths = [os.fsdecode(p) for p in diff.split(b"\0") if p]
with tempfile.TemporaryDirectory() as tmp:
    for rev in (after + "^", after):
        source = Path(tmp) / "selector.py"
        source.write_bytes(git("show", rev + ":scripts/ci/select_checks.py"))
        classify = runpy.run_path(str(source))["classify"]
        for event in ("pull_request", "merge_group"):
            print(rev, event, classify(event, paths)[0])
PY
```

The printed flag says whether to run Lean. Expect the PR decision to change from `True` to
`False`, while the merge group stays `True`. This checks one path set.

To see when Lean alone might have delayed queueing,
[match the actual run and revision](contributors.md#test-a-suspected-ci-delay). Check the
workflow at that revision. Here `ci-checks` waits for `lean-checks`, so including its finish
time would always give zero. On a successful run, start at the latest of approval on that
revision, `select-checks` finishing and `source-checks` finishing. Measure until `lean-checks`
finished. Count zero if Lean was already done. Report missing events separately.
Even the remaining interval could overlap a hold or dependency.

## When behavior itself changes

Replaying a form checker on today's descriptions cannot tell you what people would have
written under the old template. Look for work shifted to reviewers or missed findings.
To compare review methods on fixed evidence, use the
[review scenarios](../../../../review/scenarios.md#compare-review-workflows).

For follow-up, start the review clock when the revision became visible. Use a common
observation window. Include open PRs and record closures before a reply separately.
Distinguish a useful reply from a formal verdict.

Try a second earlier window or a comparable unaffected group. Check whether the account mix,
an outage or another rollout explains the result. If estimating uncertainty, keep repeated
observations from an account together and consider shared disruptions across accounts.
Show when a reasonable comparison changes the recommendation. A before-and-after difference
alone cannot identify the cause.
