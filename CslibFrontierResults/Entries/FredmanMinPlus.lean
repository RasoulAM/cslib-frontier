/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.FredmanMinPlus

/-! # Mergesort-based `O(n^(5/2) √log n)` comparison `(min, +)` product and APSP -/

register_result "fredman-mergesort-min-plus-apsp-comparisons" where
  title := "Mergesort-based O(n^(5/2) √log n) comparison (min, +) product and APSP (after \
    Fredman 1976)"
  topic := "graph algorithms"
  sources := [
    { paper := Fredman1976,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Query.eval_fredmanMinPlus,
    Cslib.Query.countQueries_fredmanMinPlus_le,
    Cslib.Query.isShortestDistances_fredmanAPSP,
    Cslib.Query.countQueries_fredmanAPSP_le
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because \
    primary source Fredman1976 (SIAM J. Comput. 5(1):83-89, 1976, DOI 10.1137/0205006) is \
    paywalled and could not be retrieved. Lean statements and FreeM (LEQuery (WithTop Int)) \
    definitions in FredmanMinPlus.lean were inspected and show no internal defects; scope \
    transparently notes pure uncharged arithmetic and the extra sqrt(log n) mergesort factor. Not \
    yet verified."
  scope := "Uniform comparison-only variant in FreeM (LEQuery (WithTop ℤ)) after Fredman (1976) \
    for (min, +) matrix multiplication and all-pairs shortest paths (APSP) over \
    MinTropical (WithTop ℤ). Sorts block difference lists {A i k_r - A i k_s, B k_s j - B k_r j} \
    explicitly using List.mergeSortM (charging only scalar ≤ comparisons; arithmetic differences, \
    sums, and rank-list indexing are pure and uncharged), achieving ≤ 12 * n^(5/2) * \
    √(⌈log₂(2 * n)⌉ + 1) comparisons for (min, +) product (eval_fredmanMinPlus, \
    countQueries_fredmanMinPlus_le) and ≤ 208 * n^(5/2) * √(⌈log₂(4 * n)⌉ + 1) comparisons for \
    APSP on no-negative-cycle matrices via log-free Kleene block recursion \
    (isShortestDistances_fredmanAPSP, countQueries_fredmanAPSP_le). Incurs an extra √(log n) \
    factor relative to Fredman's non-uniform O(n^(5/2)) decision-tree bound with additions and \
    does not formalize the O(n^3 (log log n / log n)^(1/3)) RAM algorithm."
