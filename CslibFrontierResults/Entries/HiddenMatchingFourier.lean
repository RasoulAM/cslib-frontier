/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier

/-! # Matching-inclusion Fourier identities and `L₁` TVD-to-uniform bounds for Hidden Matching -/

register_result "hidden-matching-fourier-bias-bounds" where
  title := "Exact partial-matching inclusion identity and KKL-based Fourier L₁ TVD-to-uniform \
    bounds for Hidden Matching"
  topic := "communication complexity"
  sources := [
    { paper := GavinskyKempeKerenidisRazDeWolf2007,
      theorem := "Theorem 1 and Lemma 5",
      locator := "arXiv:quant-ph/0611209v3: §1.1 p. 3 and §3.2 p. 12 (Theorem 1), §3.1 p. 10 \
        (eq. (2) L₁ TVD), §3.1 p. 9 (Lemma 5)" }
  ]
  theorems := [
    Cslib.Communication.card_partialMatching,
    Cslib.Communication.chi_parityVec,
    Cslib.Communication.prob_exists_edgeVertices_eq,
    Cslib.Communication.choose_div_choose_two_mul_le,
    Cslib.Communication.hm_set_expect_edge_sq_le,
    Cslib.Communication.bhm_set_l1_bias_sq_le,
    Cslib.Communication.partialMatching_expect_tvd_uniform_sq_le,
    Cslib.Communication.exists_gamma_partialMatching_expect_tvd_uniform_le
  ]
  review := .recorded
  reviewNote := "Updated Lean formalization to prove Gavinsky et al. Theorem 1 (full L₁ \
    TVD-to-uniform bound with alpha = m / (2 * n) scaling, retaining all nonempty even and odd \
    Fourier levels) alongside verified Lemma 5 (arXiv:quant-ph/0611209v3, SHA-256 \
    6e623c66dae14063). Newly added Theorem 1 Lean proof and updated scope/sources await \
    separate-context delta primary-source check; not human review."
  scope := "Proves the exact cardinality of ordered partial matchings PartialMatching n m, the \
    exact matching-inclusion probability choose m k / choose (2 * n) (2 * k) for even subsets of \
    size 2 * k with k ≤ m ≤ n (prob_exists_edgeVertices_eq formalizes the k ≤ m case of Gavinsky \
    et al. Lemma 5, §3.1 p. 9, whereas the source also notes the zero-probability case for \
    oversized endpoint sets k > m), the binomial ratio decay bound choose_div_choose_two_mul_le \
    (via an internal alpha-retaining ratio bound (m * k / n ^ 2) ^ k = (2 * α * k / n) ^ k for \
    1 ≤ k ≤ m and 2 * m ≤ n), the unconditional expected squared L₁ TVD-to-uniform bound on even \
    input length N = 2 * n (partialMatching_expect_tvd_uniform_sq_le) retaining all nonempty \
    Fourier modes (both even and odd |T|) and full m-scaling, and the even-input-length \
    N = 2 * n specialization of Gavinsky et al. Theorem 1 \
    (exists_gamma_partialMatching_expect_tvd_uniform_le, §1.1 p. 3 and §3.2 p. 12): there exists \
    a universal constant γ > 0 (witnessed by γ = 1 / 18) such that for all 1 ≤ m with 2 * m ≤ n \
    (matching density α = m / (2 * n) ∈ (0, 1 / 4]), c ≥ 1, |A| ≥ 2 ^ (2 * n - c), and \
    c ≤ γ * ε * √(2 * n / α), the expected L₁ total variation distance E_M[‖p_M - U‖_tvd] \
    (Eq. (2), §3.1 p. 10) is at most ε. Also preserves the degree-2 matching Fourier weight bound \
    hm_set_expect_edge_sq_le and the strictly weaker complement-distinguishing L₁ bias bound \
    bhm_set_l1_bias_sq_le. Formalizes the combinatorial and Fourier-analytic bias core for even \
    input lengths N = 2 * n, not the end-to-end Yao/quantum one-way protocol separation \
    (Theorem 2) or BJK04 Theorem 5.1."
