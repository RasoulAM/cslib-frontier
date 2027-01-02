/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.CSP.ApproxDistinguish

/-!
# Collected results: CSP approximation, distinguishing, and uniform approximation algorithms
-/

register_result "odonnell-csp-approx-distinguish" where
  title := "(α, β)-approximation vs. (α, β)-distinguishing and search-to-decision for CSPs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 7.31 and Exercise 7.10",
      locator := "arXiv:2105.10386v1, §7.3, printed p. 188 and §7.5, printed p. 196" }
  ]
  theorems := [
    Cslib.Complexity.CSP.IsApproxAlg.toExpectedApprox,
    Cslib.Complexity.CSP.IsDistinguishAlg.mem_PromiseP,
    Cslib.Complexity.CSP.isDistinguishAlg_distinguishOfApprox,
    Cslib.Complexity.CSP.exists_isDistinguishAlg_of_isApproxAlg,
    Cslib.Complexity.CSP.isApproxAlg_one_searchOfDistinguish,
    Cslib.Complexity.CSP.exists_isApproxAlg_one_maxKSat_of_distinguish
  ]
  scope := "Packages deterministic multi-tape polynomial-time (α, β)-approximation algorithms \
    (IsApproxAlg), the expected-value guarantee for families of output distributions over \
    PMF (ℕ → D) (IsExpectedApprox, a predicate on distributions only, with no model of random \
    coins or running time), and polynomial-time (α, β)-distinguishing algorithms \
    (IsDistinguishAlg, embedding into PromiseP via GapCSP) for Max-CSP(Ψ) over any domain D. \
    Randomized algorithms of Definition 7.31 are therefore modelled only distributionally. For \
    part (a), given a polynomial-time predicate-evaluation certificate \
    (hsem : ComputableInPolyTime for evaluating sem on encoded relation/argument pairs, \
    generalizing the source's fixed finite-domain bounded-arity table lookup to arbitrary D), \
    any deterministic polynomial-time (α, β)-approximation algorithm for rational α ≤ 1 \
    (including the exact threshold α = β) yields a polynomial-time (α, β)-distinguishing \
    algorithm via distinguishOfApprox, and any real gap \
    α' < α yields an (α', β)-distinguishing algorithm (exists_isDistinguishAlg_of_isApproxAlg). \
    For part (b), any CSP language equipped with a witnessed RestrictionSystem (providing \
    polynomial-time variable restriction, semantic closure, and a relation-code size bound) \
    converts any polynomial-time (1, 1)-distinguishing algorithm into a polynomial-time \
    (1, 1)-approximation algorithm via variable-by-variable self-reduction \
    (isApproxAlg_one_searchOfDistinguish), instantiated in particular for distinct-variable \
    Max-k-Sat of widths 1..k (including Max-3-Sat at k = 3, matching Definition 7.24 and §7.3; \
    exists_isApproxAlg_one_maxKSat_of_distinguish). Only deterministic algorithms are covered: \
    distinguishing from randomized approximation algorithms (e.g. via repeated sampling) is not \
    formalized."

register_result "odonnell-csp-uniform-approx" where
  title := "Expected and deterministic polynomial-time uniform (ν, β)-approximation for \
    Max-CSP(Ψ)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.20(a), (b), (d)",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 198–199" }
  ]
  theorems := [
    Cslib.Complexity.CSP.expectedVal_assignPMF_eq_expectedSatFractionPMF,
    Cslib.Complexity.CSP.isExpectedApprox_of_randomizedAssignment,
    Cslib.Complexity.CSP.isExpectedApprox_uniform_maxE3Sat,
    Cslib.Complexity.CSP.isExpectedApprox_uniform_max3Lin,
    Cslib.Complexity.CSP.isExpectedApprox_uniform_minEmptyFourierCoeff,
    Cslib.Complexity.CSP.isApproxAlg_derandomizeUniformCSP,
    Cslib.Complexity.CSP.isApproxAlg_derandomizeMaxE3Sat,
    Cslib.Complexity.CSP.isApproxAlg_derandomizeMax3Lin
  ]
  scope := "Connects randomized CSP assignments to IsExpectedApprox and IsApproxAlg \
    (Definition 7.31) for Exercise 7.20, alongside odonnell-randomized-assignment-multilinear \
    (part (c)), odonnell-randomized-csp-assignment-bounds, and Exercise 7.21 \
    (odonnell-csp-derandomization-polytime). Randomized algorithms are modelled only by their \
    output distributions (IsExpectedApprox is a predicate on distributions, with no sampling or \
    running-time cost model), so part (a) is proved in distributional form and the polynomial-time \
    content is the deterministic derandomizations; all statements assume distinct-variable \
    constraint scopes. For part (a), sampling independently over F.vars.toFinset via assignPMF \
    converts any per-variable randomized assignment μ : ℕ → PMF D on distinct-variable instances \
    into distributions satisfying IsExpectedApprox with exact expectation \
    F.expectedSatFractionPMF sem μ. For parts (b) and (d), the uniform randomized assignment \
    satisfies IsExpectedApprox at (7/8, β) for Max-E3-Sat, (1/2, β) for Max-3-Lin, and \
    (minEmptyFourierCoeff arity sem, β) for every finite Boolean constraint language \
    (Rel, arity, sem), and derandomizeUniformCSP (built on the Exercise 7.21 conditional-\
    expectations algorithm derandomizeCSP, registered in odonnell-csp-derandomization-polytime) \
    upgrades these to certified deterministic multi-tape polynomial-time IsApproxAlg instances, \
    with no computability assumption on sem."
