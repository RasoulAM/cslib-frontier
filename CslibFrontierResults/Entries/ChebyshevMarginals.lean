/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ChebyshevMarginals

/-!
# Collected results: releasing marginals via low-degree Chebyshev polynomial approximation
-/

register_result "dp-chebyshev-marginals" where
  title := "Pure-DP release of monotone t-way disjunctions and t-way marginals via low-degree \
    Chebyshev polynomial summaries"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.natDegree_chebyshevOrPoly_le,
    Cslib.Privacy.eval_zero_chebyshevOrPoly,
    Cslib.Privacy.abs_eval_chebyshevOrPoly_sub_one_le,
    Cslib.Privacy.sum_abs_coeff_chebyshevOrPoly_le,
    Cslib.Privacy.chebyshevOrDeg_le_real,
    Cslib.Privacy.card_monomialIndex_le,
    Cslib.Privacy.evalMultilinear_polyRowCoeff,
    Cslib.Privacy.abs_polyRowCoeff_le,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceVec,
    Cslib.Privacy.discreteLaplaceVec_l1_accuracy,
    Cslib.Privacy.differentiallyPrivate_chebyshevDisjMechanism,
    Cslib.Privacy.chebyshevDisjMechanism_accuracy,
    Cslib.Privacy.differentiallyPrivate_chebyshevMarginalsMechanism,
    Cslib.Privacy.chebyshevMarginalsMechanism_accuracy,
    Cslib.Privacy.chebyshevMarginalsMechanism_accuracy_of_sample_bound,
    Cslib.Privacy.chebyshevMarginals_accuracy_two_thirds
  ]
  corollaries := [
    Cslib.Privacy.abs_coeff_chebyshevOrPoly_le,
    Cslib.Privacy.discreteLaplaceVec_linf_accuracy,
    Cslib.Privacy.card_monomialIndex_prod_bool_le,
    Cslib.Privacy.chebyshevCoeffBound_le_pow
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context 6-point source and statement audit PASS \
    (6/6) by tholop-source-dp-chebyshev-marginals on 2026-12-30 at commit \
    695a1006215a1ea36b6a9a13c649c3b1480e5c43 (meaning hash 9542a9e749302f66; \
    https://github.com/cslib-community/cslib-frontier/pull/24378) against Vadhan2016 (August 9, \
    2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §7.3 Theorem 7.5 and \
    Fact 7.6, printed pp. 60–62 / PDF pp. 61–63) and ThalerUllmanVadhan2012 (ICALP 2012 / \
    arXiv:1205.1758v3 dated March 17, 2014, SHA-256 \
    4b1750dbdd30ea8632afe4664232c24ee7922b6355642ae1de6e80db4126daa5, Theorem 1.1, Lemma 2.3, \
    Theorem 3.1, Fact 4.2, and Lemma 4.3, printed pp. 2 and 6–11): verified original := true, \
    sources := [] framing under policy/statements.md (computational-efficiency claims left open); \
    opened all 34 tracked definitions (including canonical PartialAssignment (Fin d) marginal \
    queries, Cslib.BitString.weight, and Cslib.BitString.monomial); verified same-mechanism \
    privacy/accuracy coupling across all 16 registered theorems and 4 corollaries, 4 non-vacuous \
    concrete witnesses (including strict Chebyshev branch chebyshevOrDeg 20 (1 / 2) = 10 < 20, \
    negated literal evaluation on PartialAssignment, and < 1 error witness on Fin (2 ^ 240)), \
    standard axioms only, and manual/sources.md."
  scope := "Independent finite-sample, information-theoretic PMF formalization (original := true, \
    sources := []) inspired by Vadhan (2016) §7.3 Theorem 7.5 and Fact 7.6 (August 9, 2016 \
    tutorial manuscript PDF, printed pp. 60–62 / PDF pp. 61–63, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692) and \
    Thaler–Ullman–Vadhan (ICALP 2012 / arXiv:1205.1758v3, March 17, 2014, Theorem 1.1, \
    Lemma 2.3, Theorem 3.1, Fact 4.2, and Lemma 4.3, printed pp. 2 and 6–11, SHA-256 \
    4b1750dbdd30ea8632afe4664232c24ee7922b6355642ae1de6e80db4126daa5). Does NOT formalize \
    Turing-machine, Word-RAM, or Boolean-circuit runtime bounds (poly(n) or poly(t, log(1/α))) \
    or finite-coin sampling cost; the computational-efficiency claims of Vadhan §7.3 Theorem 7.5 \
    and Fact 7.6 and Thaler–Ullman–Vadhan Theorems 1.1 and 3.1, Fact 4.2, and Lemma 4.3 remain \
    open (and without a runtime model, the sufficient sample size below is far larger than what \
    information-theoretic mechanisms such as SmallDB/PMW achieve). Proves: (1) explicit \
    univariate polynomial chebyshevOrPoly t γ of degree at most \
    s = chebyshevOrDeg t γ = min t ((⌊√t⌋ + 1) * (⌊log₂ ⌈1 / γ⌉₊⌋ + 1)) ≤ 6 √t log (2 / γ) \
    (0 < γ ≤ 1) with g(0) = 0, |g(k) - 1| ≤ γ on {1, …, t}, and ℓ₁ coefficient norm ≤ 2^(4s) \
    (weaker than Vadhan Fact 7.6's stated per-coefficient 2^s, while consistent with \
    Thaler–Ullman–Vadhan Fact 4.2's 2^{O(√t log(1/γ))}; uses exact 1 - ∏_{r=1}^t (1 - X / r) \
    when t ≤ raw degree so s ≤ t holds for all γ > 0); (2) exact expansion of \
    y ↦ g (∑ j, w_j · y_j) in the square-free multilinear basis MonomialIndex α s of size \
    C = ∑_{r ≤ s} C(|α|, r) ≤ (|α| + 1)^s (≤ d^(3s) on Fin d × Bool for d ≥ 2) where every row \
    coefficient has magnitude ≤ chebyshevCoeffBound t γ = 2^(4s) * s^s (≤ d^(5s) for 2 ≤ d and \
    t ≤ d); (3) pure (ε, 0)-DP quantized discrete-Laplace vector mechanism discreteLaplaceVec \
    (grid step Δ / max 1 ⌈ε⌉₊, ideal PMF laws) with ℓ∞ and ℓ₁ accuracy (discrete counterpart of \
    Thaler–Ullman–Vadhan Lemma 2.3); (4) pure (ε, 0)-DP compact-summary mechanisms \
    chebyshevDisjMechanism (monotone t-way disjunctions on α → Bool) and \
    chebyshevMarginalsMechanism (all t-way conjunctions/marginals on Fin d → Bool, modeled as \
    canonical partial assignments Cslib.BitString.PartialAssignment (Fin d) with \
    q.support.card ≤ t, via literal doubling on Fin d × Bool) achieving simultaneous additive \
    error α / 2 + 4 C² M log (2 C / β) / (ε |ι|) for all d, t, α > 0, ε > 0, β > 0, [Nonempty ι], \
    and simultaneous (α, β)-accuracy for sufficient sample size \
    |ι| ≥ d^(110 √t log (4 / α)) (1 + log (1 / β)) / ε (and (α, 1 / 3)-accuracy for \
    |ι| ≥ d^(112 √t log (4 / α)) / ε, using log (4 / α) in place of log (1 / α) so α near 1 is \
    also covered) for 2 ≤ d, 1 ≤ t ≤ d, 0 < α ≤ 1, 0 < β, 0 < ε."
