/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyFilter

/-!
# Collected results: adaptive privacy filters and cap-bounded budget-tracking odometers
-/

register_result "dp-adaptive-privacy-filters-odometers" where
  title := "Adaptive privacy filters and cap-bounded budget-tracking odometers for (ε, δ)-DP, \
    Rényi DP, and zCDP"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.spent_le_of_mem_support_runPrivacyOdometer,
    Cslib.Privacy.spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer,
    Cslib.Privacy.runPrivacyOdometer_eq_map_runPrivacyFilter,
    Cslib.Privacy.runPrivacyFilter_eq_map_adaptiveComposition,
    Cslib.Privacy.differentiallyPrivate_runPrivacyOdometer,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter,
    Cslib.Privacy.differentiallyPrivate_pure_runPrivacyOdometer,
    Cslib.Privacy.differentiallyPrivate_pure_runPrivacyFilter,
    Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyOdometer,
    Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyFilter,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyFilter
  ]
  corollaries := [
    Cslib.Privacy.transcriptBudget_le_of_mem_support_runPrivacyFilter,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_zcdp,
    Cslib.Privacy.differentiallyPrivate_sharp_runPrivacyFilter_of_zcdp,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer_of_pure,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_pure_quadratic
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point audit by \
    tholop-source-privacy-filter at commit c0695fde05db014e547be54035fd7906b2fd5a04 (meaning hash \
    26a7aabfd2d3b64f; not human review): 6/6 PASS for library-original entry (original := true, \
    sources := []), verifying opened \
    PrivacyFilter/Basic/Composition/Renyi/ZeroConcentrated/Marginal definitions, all 17 \
    registered theorem/corollary signatures (including nonempty prefix-sum adaptiveComposition \
    recovery) and cap-bounded/skip-and-continue scope disclosures, standard-3 axioms \
    [propext, Classical.choice, Quot.sound], and all 5 inline non-vacuous witnesses."
  scope := "Library-original discrete-PMF formulation of fixed-horizon (k-round) pay-as-you-go \
    adaptive privacy filters and cap-bounded (budget-tracking) odometers over arbitrary (D, Adj) \
    and arbitrary output type R. Each round chooses both a mechanism M tr : D → PMF R and its \
    declared cost cost tr adaptively from the prior transcript tr : List (Option R); rounds whose \
    cumulative cost would exceed the pre-specified cap are skipped (recording none without \
    consuming budget, so later smaller queries may still run — a skip-and-continue semantics \
    differing from permanent HALT). Proves the deterministic support budget cap invariant (for \
    0 ≤ cap), exact accounting via transcriptBudget, exact post-processing equivalence between \
    the cap-bounded odometer and the filter, recovery of adaptiveComposition when all nonempty \
    prefix sums ∑ i < j + 1, cost i (j < k) of round-indexed budgets fit within the cap, and \
    adaptive filter/cap-bounded odometer composition at the fixed cap for (ε, δ)-DP (0 ≤ εCap), \
    pure (ε, 0)-DP, finite-order (α, γ)-RDP (1 < α, 0 ≤ γCap), and ρ-zCDP (0 ≤ ρCap), plus \
    approximate (ε, δ)-DP corollaries via zCDP conversion and quadratic pure-DP budget accounting \
    (for symmetric Adj, giving √k-style scaling for k adaptive pure-DP rounds). Background in the \
    privacy-filter/odometer literature (Rogers–Roth–Ullman–Vadhan; Feldman–Zrnic; \
    Whitehouse–Ramdas–Rogers–Wu) is credited in prose without claiming an external source \
    endpoint. runPrivacyOdometer is a cap-bounded filter releasing its cumulative spend, not an \
    uncapped Rogers–Roth–Ullman–Vadhan valid privacy odometer (no pre-specified global budget, \
    high-probability ex-post bound on realized loss), which is not formalized; no continuous \
    Measure model, unbounded stopping times, or martingale-based approximate-DP \
    advanced-composition filter for nonzero per-round δ tr is formalized."
