/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CSP.Derandomize
import CslibFrontier.Computability.PolyTime.CSP.Derandomize

/-!
# Collected results: CSP optimum value, randomized assignments, and derandomization
-/

register_result "odonnell-csp-opt-val" where
  title := "Optimum satisfaction fraction Opt(𝒫) of a CSP instance"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 7.26",
      locator := "arXiv:2105.10386v1, §7.3, printed p. 186" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.optVal_eq_iSup,
    Cslib.Logic.PL.CSP.exists_satFraction_eq_optVal,
    Cslib.Logic.PL.CSP.optVal_eq_one_iff,
    Cslib.Logic.PL.MaxCSPInstance.optVal_constraints
  ]
  scope := "For any CSP Rel V over an arbitrary domain D and semantics sem : Rel → List D → Bool, \
    CSP.optVal sem F = 1 - F.unsatVal sem lies in [0, 1], equals ⨆ σ, F.satFraction sem σ \
    unconditionally (equaling 0 when V → D is empty and attained by some assignment whenever \
    Nonempty (V → D)), and satisfies F.optVal sem = 1 ↔ F.Satisfiable sem unconditionally. On \
    nonempty MaxCSPInstance Rel ℕ instances whose occurring variables lie below F.numVars, \
    F.constraints.optVal sem equals F.optimum sem / F.constraints.length."

register_result "odonnell-randomized-csp-assignment-bounds" where
  title := "Sampling expectation and uniform-assignment bounds for randomized CSP assignments"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.20(a), (b), (d)",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 198–199" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.sum_pi_mul_satFraction,
    Cslib.Logic.PL.CSP.expectedSatFractionPMF_le_optVal,
    Cslib.Logic.PL.CSP.sum_meanWeight_mul_satFraction,
    Cslib.Logic.PL.CSP.expectedSatFraction_le_optVal,
    Cslib.Logic.PL.CSP.seven_eighths_le_expectedSatFraction_clauseSem_zero,
    Cslib.Logic.PL.CSP.seven_eighths_le_optVal_clauseSem,
    Cslib.Logic.PL.CSP.half_le_expectedSatFraction_paritySem_zero,
    Cslib.Logic.PL.CSP.half_le_optVal_paritySem,
    Cslib.Logic.PL.CSP.minEmptyFourierCoeff_le_expectedSatFraction_zero,
    Cslib.Logic.PL.CSP.minEmptyFourierCoeff_le_optVal
  ]
  scope := "Covers the mathematical expectation, value, and optimum bounds of \
    Exercise 7.20(a), (b), and (d) alongside odonnell-randomized-assignment-multilinear \
    (part (c)). On instances whose constraint scopes consist of distinct variables \
    (Definition 7.24), sampling σ : V → D independently from any finite-domain randomized \
    assignment μ : V → PMF D (or Boolean means g : V → ℝ) achieves its expected satisfaction \
    fraction in expectation and is bounded above by F.optVal sem (part (a)). Under the uniform \
    randomized assignment g ≡ 0 on distinct-variable instances, every Max-E3-Sat instance \
    (3-clauses under MaxCSP.clauseSem) has value and optimum at least 7/8, every \
    linear-equation CSP instance with nonempty scopes (paritySem, including Max-3-Lin) has \
    value and optimum at least 1/2 (part (b)), and every well-formed distinct-variable instance \
    of a finite Boolean constraint language has value and optimum at least \
    minEmptyFourierCoeff arity sem = min_R ψ̂_R(∅) (part (d); CSP.WellFormed alone allows \
    repeated variables, so the optimum bounds in (b) and (d) require distinct-variable scopes). \
    Algorithmic coverage for Exercise 7.20(d)'s general efficient approximation algorithm for \
    arbitrary Max-CSP(Ψ) remains open."

register_result "odonnell-csp-derandomization-conditional-expectations" where
  title := "Method of conditional expectations derandomizing a randomized CSP assignment"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.21",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 199" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.expectedSatFraction_eq_convex_update,
    Cslib.Logic.PL.CSP.expectedSatFractionPMF_le_satFraction_derandomizePMF,
    Cslib.Logic.PL.CSP.expectedSatFraction_le_satFraction_derandomize
  ]
  scope := "For any CSP instance F with distinct-variable constraint scopes, greedy \
    variable-by-variable conditional-expectation derandomization outputs a deterministic \
    assignment achieving satisfaction fraction at least the randomized assignment's value: over \
    an arbitrary finite domain D and μ : V → PMF D via ProductDerandomizer (CSP.derandomizePMF, \
    which also covers real Boolean means via Constraint.satProbPMF_meanPMF / \
    CSP.expectedSatFractionPMF_meanPMF), and over Bool for executable rational means g with \
    |g v| ≤ 1 via PessimisticEstimator.greedy over F.distinctVars (CSP.derandomize). Multi-tape \
    Turing polynomial-time certification for bounded-arity rational Boolean randomized assignments \
    is registered in odonnell-csp-derandomization-polytime."

register_result "odonnell-csp-derandomization-polytime" where
  title := "Polynomial-time deterministic conditional-expectations derandomization for \
    bounded-arity Boolean CSPs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.21",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 199" }
  ]
  theorems := [
    Cslib.Complexity.CSP.derandomizeCSP_polyTime_spec,
    Cslib.Complexity.CSP.derandomizeMaxE3Sat_polyTime_spec,
    Cslib.Complexity.CSP.derandomizeMax3Lin_polyTime_spec
  ]
  scope := "For any fixed arity bound k and polynomial-time Boolean relation semantics sem, \
    derandomizeCSP k sem is ComputableInPolyTime on multi-tape Turing machines over binary-encoded \
    CSP Rel ℕ instances paired with rational mean tables List (ℕ × ℚ), and on every arity-≤ k \
    distinct-variable instance with |lookupMean gTable v| ≤ 1 achieves satisfaction fraction at \
    least F.expectedSatFraction sem (fun v => (lookupMean gTable v : ℝ)). Setting gTable = [] \
    gives certified deterministic polynomial-time 7/8-approximation for Max-E3-Sat (complementing \
    Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx on encCNF via the generic CSP \
    interface) and 1/2-approximation for Max-3-Lin."
