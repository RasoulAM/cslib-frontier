/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.DecisionTreeRevealment

/-! # Decision tree revealment inequalities (Schramm–Steif, OSSS, Benjamini–Schramm–Wilson) -/

register_result "schramm-steif-revealment" where
  title := "Schramm–Steif revealment inequality for level-k Fourier weight"
  topic := "query complexity"
  sources := [
    { paper := SchrammSteif2010, theorem := "Theorem 1.8, equation (1.3)",
      locator := "arXiv:math/0504586v2, Section 1, p. 6; proof in Section 2.2, pp. 13–15" }
  ]
  theorems := [Cslib.QueryComplexity.randomizedDecisionTree_schramm_steif]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    SchrammSteif2010 arXiv:math/0504586v2 (SHA-256 f942d78ab311, Section 1 Theorem 1.8 eq. (1.3) \
    p. 6 and Section 2.2 pp. 13-15) and Lean declaration randomizedDecisionTree_schramm_steif. All \
    6 points match for real-valued functions and finite-support zero-error randomized decision \
    trees."
  scope := "Applies to any real-valued function f : (ι → Bool) → ℝ over a finite decidable \
    index type ι under the uniform measure on ι → Bool, any finite-support zero-error randomized \
    decision tree μ computing f (RandomizedDecisionTree.Computes 0, where RandomizedDecisionTree \
    is Convexity.StdSimplex ℝ (DecisionTree ι ℝ), with μ.maxRevealment = 0 when ι is empty), and \
    any k ≥ 1. General countably/continuously supported randomized algorithms and the \
    approximate/witness extensions discussed in Section 2.2 are not included."

register_result "osss-inequality-uniform" where
  title := "OSSS variance-influence inequality for decision trees on the uniform cube"
  topic := "query complexity"
  sources := [
    { paper := ODonnellSaksSchrammServedio2005,
      theorem := "Theorem 1.1 (with RDT linearity remark after Corollary 1.2)",
      locator := "Author manuscript dt-influences.pdf, Section 1.2, printed p. 2 (PDF p. 3)" },
    { paper := ODonnell2014, theorem := "OSSS Inequality",
      locator := "arXiv:2105.10386v1, Chapter 8, Section 8.6, p. 232 \
        (with Definition 8.62, p. 230)" }
  ]
  theorems := [
    Cslib.QueryComplexity.decisionTree_osss,
    Cslib.QueryComplexity.randomizedDecisionTree_osss
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ODonnellSaksSchrammServedio2005 dt-influences.pdf (SHA-256 0e6d9ee317bc, Section 1.2 Theorem \
    1.1 and RDT remark, printed p. 2 / PDF p. 3, verified via rendered page images) and \
    ODonnell2014 arXiv:2105.10386v1 (SHA-256 624b33577351, Section 8.6 p. 232 and Definition 8.62 \
    p. 230), plus Lean declarations decisionTree_osss and randomizedDecisionTree_osss. All 6 \
    points match in the disclosed uniform-cube specialization."
  scope := "Uniform-measure (p = 1/2) specialization of Theorem 1.1 for Boolean functions \
    f : (ι → Bool) → Bool encoded into {1, -1} by BitString.signVal over a finite decidable \
    index type ι; at p = 1/2, BitString.influence i (signVal ∘ f) = Pr[f(x) ≠ f(flip x i)] \
    coincides with Inf_i(f) in Section 1.2. Covers exact deterministic decision trees \
    (DecisionTree.Computes, including trees with repeated queries via DecisionTree.prune) and \
    finite-support zero-error randomized decision trees (RandomizedDecisionTree.Computes 0). \
    General p-biased and arbitrary product probability spaces, metric-space codomains, and the \
    two-function variant of Section 3.3 are not included."

register_result "benjamini-schramm-wilson-revealment" where
  title := "Benjamini–Schramm–Wilson average-error revealment lower bound"
  topic := "query complexity"
  sources := [
    { paper := BenjaminiSchrammWilson2005, theorem := "Theorem 2, part 1",
      locator := "arXiv:math/0410282v1, Section 1, p. 2; proof in Section 3, p. 9" }
  ]
  theorems := [Cslib.QueryComplexity.randomizedDecisionTree_bsw]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BenjaminiSchrammWilson2005 arXiv:math/0410282v1 (SHA-256 8908dd8c708b, Section 1 Theorem 2 \
    part 1 p. 2 and Section 3 p. 9) and Lean declaration randomizedDecisionTree_bsw. All 6 points \
    match for finite-support randomized decision trees and general Boolean functions."
  scope := "Unconstrained over all Boolean functions f : (ι → Bool) → Bool (not necessarily \
    balanced) and all finite-support randomized decision trees μ : RandomizedDecisionTree ι Bool \
    (Convexity.StdSimplex ℝ (DecisionTree ι Bool)) over a finite decidable index type ι. \
    Variance is Var(signVal ∘ f) under the uniform distribution on ι → Bool, revealment \
    μ.maxRevealment is max_i δ_i(μ) (returning 0 when ι is empty), and μ.avgError f is the \
    error probability averaged over both uniform inputs and the tree distribution μ. \
    Countably/continuously supported randomized algorithms and the monotone bound of \
    Theorem 2, part 2 are not included."
