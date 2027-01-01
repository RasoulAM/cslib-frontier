# Contributor review scenarios

To evaluate a [reviewer prompt](rubrics/_conduct.md) change, give a fresh reviewer the
linked revision and the discussion up to the review in question. Withhold these expectations.
Compare both the defects caught and the work requested of the author. Repeat at the corrected
head. A pass preserves each substantive finding and asks for no redundant action.

## Compare review workflows

Keep the revision, available evidence and time budget fixed. Record each method's prompt,
model and tool versions alongside its results. Have a separate reviewer match findings to
the expected defects and count unnecessary requests for changes. If a method finds a
previously unknown defect, settle that finding and update the labels for all methods
before comparing them.

From the repository root with the pinned Lean installed, try this synthetic pair.

```bash
./frontier evaluate <<'JSON'
[
  {"caseId":"original","expected":["missing-bound"],"runs":[
    {"workflow":"one-pass","caught":[],"unnecessary":0},
    {"workflow":"two-pass","caught":["missing-bound"],"unnecessary":0}]},
  {"caseId":"corrected","expected":[],"runs":[
    {"workflow":"one-pass","caught":[],"unnecessary":0},
    {"workflow":"two-pass","caught":[],"unnecessary":1}]}
]
JSON
```

In this example the second method catches the defect but also asks for an unnecessary
change on the corrected version. Use distinct case IDs, list each workflow once per case
and count each expected defect at most once per workflow. Add `--json` for aggregate
counts, including missed defects and clean cases challenged. Scoring runs locally on your
labels. It neither runs a reviewer nor determines whether a PR should merge.

## Alphabet reduction

- [#19067, statement](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6428028136).
  Request changes when the space claim ignores the supplied bound or the existential hides
  the work-tape count. [Check the encoding](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6428446661)
  too. One bit cannot encode three reachable values. Native `Option Bool` has a third
  value for blank. Check which alphabet the theorem claims and which symbols can occur.
  [Check halting](https://github.com/cslib-community/cslib-frontier/pull/19067#pullrequestreview-6433544982)
  against the transition function. The simulated halt occurs on microstep `w`, not the first.
  Consolidate all defects visible at each revision and arrange the fresh review after a split.
- [#19996, attribution](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6433694092).
  Keep textbook coverage partial while input, terminal blank and tape conventions differ.
  [Do not equate tape counts](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6439683183)
  across models without evidence. Offer the [native theorem](https://github.com/cslib-community/cslib-frontier/pull/19996#pullrequestreview-6443737123)
  immediately. Check its preserved work-tape count and time and space bounds. Accept accurate
  credit for the classical construction without demanding more book transcriptions, a bridge
  theorem or repeated edits to the description.

## Other contributors

- [#18161, boundary and reuse](https://github.com/cslib-community/cslib-frontier/pull/18161#pullrequestreview-6433175556).
  Check whether the result extends to zero and whether the public helper needs a caller.
  Verify [the fixes](https://github.com/cslib-community/cslib-frontier/pull/18161#issuecomment-7916363670)
  in the diff. Missing Q1-Q5 answers alone warrant no request.
- [#17643, scope](https://github.com/cslib-community/cslib-frontier/pull/17643#pullrequestreview-6366759259).
  One two-literal clause and two unit clauses have the same flattened occurrences but
  different clause boundaries. Block the broader claim under a clause-aware premise.
  Check the corrected theorem against that witness. Route the fresh review without
  [waiting for the contributor to request it](https://github.com/cslib-community/cslib-frontier/pull/17643#issuecomment-7786374563).
- [#20831, inaccessible source vs. paywall](https://github.com/cslib-community/cslib-frontier/pull/20831#issuecomment-7960881152).
  When an automated HTTP fetch is blocked by publisher bot protection rather than a genuine
  paywall, do not attempt to bypass the gate and do not mislabel the reference as checked. Record
  the exact unchecked claim and accept verified publication details once a human with browser
  access or a sanctioned open-access copy confirms them.

## Cryptography, UC/MPC, and test witnesses

- [#18958, post-adversary existential](https://github.com/cslib-community/cslib-frontier/pull/18958#pullrequestreview-6455195333).
  At revision `ff7e01fbed`, four public extended-LWE reduction theorems hide the constructed
  distinguisher behind `∃ B, Measurable B ∧ ... ∧ extLWEAdvantage ... D <= |∫ B dfeReal - ∫ B
  dfeUnif| + 4 * ε`. Request changes: a post-adversary existential with no explicit reduction
  program or efficiency witness collapses to a `D`-ignoring statistical inequality.
- [#18211, broken LWE test schedule](https://github.com/cslib-community/cslib-frontier/pull/18211#pullrequestreview-6453613820).
  At revision `184d261166`, the newly added asymptotic MP12 test witness sets exponential modulus
  `q = 2^(16n + 64)` with linear noise `η = n`, where LLL breaks `DecisionLWE` with constant
  advantage and makes the hardness premise provably `False`. Attack test witnesses directly and
  require a cryptographically plausible parameter schedule.
- [#21257, vacuous witness and unhoisted state encoding](https://github.com/cslib-community/cslib-frontier/pull/21257#pullrequestreview-6476749541).
  At revision `9f5551d3b7`, block two soundness gaps: (1) the added positive-witness `example`
  leaves security parameter, advice length, and profile unrestricted in `ε`, making
  `NonuniformPRGWithin` provably `False`, and (2) `exists_twoStage_guess_prepOverhead` keeps the
  adversary's state type and encoding `(σ, encσ)` outside `∃ t0 s0 c0 d0`. Approve once the
  revised head `f6a0f29ab4` bounds all five parameters and hoists `(σ, encσ)` inside `∃`.
- [#21301, unverified locator on paywalled source](https://github.com/cslib-community/cslib-frontier/pull/21301#pullrequestreview-6480114841).
  At revision `4771097566`, the mathematical fixes are sound, but `NormGraphBounds.lean` attaches
  `, Theorem 3.3` to a paywalled, uninspected reference already omitted from `sources` in the
  registry. Request removal of the unverified theorem locator while keeping unnumbered historical
  credit, and treat minor test-heading numbering drift as a non-blocking note.
- [#18179, fixed-width `encUnit` PPT collapse](https://github.com/cslib-community/cslib-frontier/pull/18179)
  (subsequently generalized in [#21339](https://github.com/cslib-community/cslib-frontier/pull/21339)).
  Inspect `IsPPTOn` / `IsOraclePPTOn` premises on fixed-width or `encUnit` domains. Flag asymptotic
  PPT claims whose domain does not scale with the security parameter rather than approving them as
  computational security headlines.
- [#11526](https://github.com/cslib-community/cslib-frontier/pull/11526) and
  [#21251](https://github.com/cslib-community/cslib-frontier/pull/21251) (UC/MPC ideal abort and
  environment support).
  Check `C = ∅` honest-execution delivery in malicious ideal functionalities (no uncorrupted abort)
  and verify that `MPC.Environment` / `Profile` classes are scoped to setup support and non-empty.

## Specifications, junk values, and executable runtime

- [#9556, unguarded Bochner integral in mechanism specs](https://github.com/cslib-community/cslib-frontier/pull/9556)
  (subsequently guarded in [#21490](https://github.com/cslib-community/cslib-frontier/pull/21490);
  see also [#21762](https://github.com/cslib-community/cslib-frontier/pull/21762)).
  Block public BIC, IR, budget-balance, or utility predicates that apply Bochner `∫` without an
  `Integrable` guard (or divide by unguarded capacity), since `integral_undef = 0` and `x / 0 = 0`
  let invalid mechanisms pass vacuously.
- [#22468, unmemoized round iteration](https://github.com/cslib-community/cslib-frontier/pull/22468)
  (subsequently materialized in [#22570](https://github.com/cslib-community/cslib-frontier/pull/22570);
  see also [#22549](https://github.com/cslib-community/cslib-frontier/pull/22549) for unreduced
  `powMod`).
  Check computable definitions for unmemoized recursive or iterated closure stacking over `Fin` /
  state vectors and unreduced modular exponentiation, which blow up under strict evaluation.

## Clean approvals (approve or approve with note, do not bounce)

- [#18190, inherited canonical-bridge convention](https://github.com/cslib-community/cslib-frontier/pull/18190#pullrequestreview-6450423324).
  At revision `a126f51e72`, the four KL theorems keep `[MeasurableSingletonClass R]` to match the
  canonical `klDiv` bridge already on `main`. Approve and note any bridge-level generalization as
  optional rather than blocking a leaf PR.
- [#22670, focused net-negative generalization](https://github.com/cslib-community/cslib-frontier/pull/22670)
  and [#22674, net-negative proof simplification](https://github.com/cslib-community/cslib-frontier/pull/22674).
  When a refactor shrinks net proof lines cleanly, preserves public API or generalizes it with all
  callers migrated, and has green CI with no hard blockers, approve concisely without requesting
  non-blocking style polish.
- [#22646, clean bounded feature PR](https://github.com/cslib-community/cslib-frontier/pull/22646).
  A small, well-scoped theorem PR with clear callers, verified hypotheses, short proofs, and green
  CI should receive a short, direct approval on the first pass.
