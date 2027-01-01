# Investigate mathematical outcomes

Start from the claim someone cares about. “Can two developments now use the same theorem?”
calls for different evidence from “Did an additional chapter become covered?”

## Recover the comparison

Pin the two revisions and their dependency versions. Compare equivalent scopes. Keep the
library, tests, generated material, dependency sources and tooling distinct. For comparisons
across projects, match the dates, inclusion rules and kinds of artifact. Check what the
measure omits before drawing conclusions about quality or efficiency.

For a historical question, inspect files at the relevant revisions. Try the
[shared pivot count](https://github.com/cslib-community/cslib-frontier/commit/43615896339f6cad33110765d90d1ebab9482f3b)
from 1 January 2027 in a checkout with that history. Run from the repository root.

```bash
after=43615896339f6cad33110765d90d1ebab9482f3b
before="$after^"
name=countP_lt_add_count_eq_countP_le
git diff --stat "$before" "$after" -- CslibFrontier CslibFrontierResults results
git grep -n -F -e "$name" "$after" -- CslibFrontier CslibFrontierResults
git diff "$before" "$after" -- CslibFrontier/Algorithms/WordRAM/Quicksort.lean
```

Two matches in `SortedCount.lean` are the theorem and its documentation. Follow the actual
uses in backward search, Burrows–Wheeler and quicksort. Quicksort removes a private induction
and uses the shared count in reverse. That is evidence of reuse. Check the added import
before inferring a build speedup. For other cases, change the commits and name, follow moves
and upstream replacements, and account for implicit uses that a text search can miss.

## Check the proposed mechanism

**Coverage.** Start with [the registry and audits](../../../../results/README.md).
Compare the inventory and source locators at both endpoints. Separate a newly proved result
from a registration, a corrected classification, a changed denominator or a stronger substitute.
Read the Lean statement and relevant definitions against the source. Check whether a conditional
step still leaves the advertised objective open. Registry omissions alone cannot prove absence.

**Reuse.** Start with the shared declaration, a real caller and a sibling that might have used it
but did not. Compare both clients before and after. Did a hypothesis become harder to supply?
Did a local adapter disappear, move or multiply? Which proof or API could now be deleted?
Use [canonical spines](../../../../manual/canonical-spines.md) and
`python3 -B scripts/parallel_defs.py --theorems` for leads when appropriate. For stronger evidence,
inspect references in fresh build outputs via `scripts/lean_outputs.py`. Distinguish an import,
an explicit use and a transitive proof dependency.

**Cost.** Include helper modules and migrated callers in the comparison. Look for shifts in
elaboration, downstream rebuilds and the work of understanding or changing a client. For timings,
match toolchain, hardware, cache state and workload. A cold build beside a warm one cannot isolate
a refactor's effect.

State which sources, proofs and callers you actually read and which checks ran. Label a sample
as a sample. If a full mathematical audit is needed, describe the remaining scope and cost before
expanding into that separate task.
