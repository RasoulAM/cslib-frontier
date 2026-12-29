/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussianExactDP

/-!
# Collected results: exact discrete Gaussian `(ε, δ)`-DP
-/

register_result "cks20-discrete-gaussian-exact-dp" where
  title := "Exact (ε, δ)-differential privacy characterization of the 1-D discrete Gaussian \
    mechanism"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2.2, Theorem 7 (eq. (4))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §2.2, pp. 8, 11" }
  ]
  theorems := [
    Cslib.Privacy.discreteGaussianDelta_eq_hockeyStick,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact_iff
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_discreteGaussian_eq,
    Cslib.Privacy.discreteGaussianDelta_mono_sensitivity,
    Cslib.Privacy.discreteGaussianDelta_pos,
    Cslib.Privacy.discreteGaussianDelta_lt_one,
    Cslib.Privacy.discreteGaussianDelta_le_zcdpDelta,
    Cslib.Privacy.differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check (SOURCE PASS; separate-context agent check, not \
    human review) by tholop-source-cks20-thm7-exact-dp at commit \
    2d02faeb4e6e6e1764dc7f317d8b9066c51a3484 (meaning hash cea5cdb227aefdfe; full 6-point report \
    in https://github.com/cslib-community/cslib-frontier/pull/24062): verified \
    CanonneKamathSteinke2020 §2.2 Theorem 7 eq. (4) (pp. 8, 11) \
    against arXiv:2004.00010v5 \
    (SHA-256 c399f9145688dae4333da79f689a215644fada865346a97dbb998d68ec575e0b) and \
    arXiv:2004.00010v6 \
    (SHA-256 cee36ece07e84631b48ea60d3341c11c0efd7b9e27e663ee50bf704fde39e127), including the \
    real-Δ non-monotonicity erratum resolved by positive integer Δ : ℕ."
  scope := "Ideal 1-D discrete Gaussian law discreteGaussian σ hσ 0 (PMF ℤ) over arbitrary \
    (D, Adj) generalizing X^n / single-entry adjacency. Formalizes CKS20 Theorem 7 eq. (4) for \
    positive integer sensitivity Δ : ℕ (0 < Δ) and arbitrary ε : ℝ (dropping the paper's 0 < ε \
    restriction, with valid-budget specialization for 0 ≤ ε via discreteGaussianDelta_lt_one). \
    Restricting Δ to positive integers resolves a real-Δ erratum in CKS20 Theorem 7: for \
    non-integer Δ > 0 (witnessed at σ = 1, ε = 8 / 5, Δ = 6 / 5), eq. (4) drops strictly below \
    its value at ⌊Δ⌋ = 1 and fails (ε, δ)-DP for a sensitivity-1 query. Exact tightness \
    (smallest possible δ) is formalized as an iff under sensitivity attainment \
    (∃ x y, Adj x y ∧ |q x - q y| = Δ). Analytic upper bounds (CKS20 Lemmas 10–11) are not \
    formalized here."
