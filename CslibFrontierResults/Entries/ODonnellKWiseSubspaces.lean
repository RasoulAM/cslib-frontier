/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.BCH
import CslibFrontier.Probability.SmallBias.KWiseSupportBound

/-!
# Collected results: linear `k`-wise independent subspaces, BCH matrices, and Rao lower bound
-/

register_result "odonnell-kwise-linear-bch" where
  title := "Linear k-wise independence, BCH parity-check matrices, and Frobenius halving"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 6.31, Theorem 6.32, Exercises 6.26–6.27",
      locator := "arXiv:2105.10386v1, §6.3 and §6.6, pp. 154, 166–167" }
  ]
  theorems := [
    Cslib.BitString.isKWiseSmallBias_uniformOfFinset_rowSpace_iff,
    Cslib.BitString.exists_bchMatrix_kwise_indep,
    Cslib.BitString.exists_pairwise_indep_matrix_of_lt_two_pow,
    Cslib.BitString.exists_pairwise_indep_rowSpace_card_le,
    Cslib.BitString.exists_bchOddMatrix_kwise_indep,
    Cslib.BitString.exists_kwise_indep_rowSpace_card_le
  ]
  scope := "Complete iff characterization of k-wise independence for the uniform distribution on \
    the row space of a binary matrix (Proposition 6.31); the ((k - 1) * ℓ + 1) × 2 ^ ℓ BCH \
    parity-check matrix over 𝔽₂ (Theorem 6.32); the simplified m = ℓ pairwise-independent matrix \
    for the sharp strict range n < 2 ^ ℓ (source correction: Exercise 6.26's literal carryover \
    n = 2 ^ ℓ cannot hold with m = ℓ because 𝔽₂^ℓ has only 2 ^ ℓ - 1 nonzero columns) and \
    subspace of size ≤ 2n for n ≥ 1 via m = ⌈log₂(n + 1)⌉ (Exercise 6.26; existence and \
    cardinality only, deterministic enumeration time of Corollary 6.33 remains open); and \
    Frobenius-squaring deletion of even nonzero power rows reducing the matrix to \
    (⌊k / 2⌋ * ℓ + 1) × 2 ^ ℓ and giving a k-wise independent linear subspace of size \
    ≤ 2 * (2 * n) ^ ⌊k / 2⌋ (Exercise 6.27)."

register_result "odonnell-kwise-rao-support-bound" where
  title := "Rao / Alon–Babai–Itai support-size lower bound for k-wise independent distributions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.28",
      locator := "arXiv:2105.10386v1, §6.6, p. 167" }
  ]
  theorems := [
    Cslib.BitString.orthonormal_sampleChi_of_isKWiseSmallBias,
    Cslib.BitString.card_le_of_isKWiseSmallBias_map,
    Cslib.BitString.sum_choose_le_card_support_of_isKWiseSmallBias,
    Cslib.BitString.sum_choose_add_choose_le_card_support_of_isKWiseSmallBias_odd,
    Cslib.BitString.sum_choose_le_of_isKWiseSmallBias_map,
    Cslib.BitString.sum_choose_add_choose_le_of_isKWiseSmallBias_map_odd
  ]
  scope := "Orthonormality of normalized characters on a k-wise independent multiset or general \
    distribution support X.support for any family ℱ with |S Δ T| ≤ k (in particular |S ∪ T| ≤ k), \
    together with the explicit even-k and odd-k subset families yielding \
    X.support.ncard ≥ ∑_{j=0}^{k/2} C(n, j) and \
    X.support.ncard ≥ ∑_{j=0}^{(k-1)/2} C(n, j) + C(n - 1, (k - 1) / 2) for odd k and n ≥ 1."
