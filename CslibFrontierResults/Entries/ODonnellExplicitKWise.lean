/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.BitString.KWiseSmallBias

/-!
# Collected results: explicit polynomial-time `k`-wise and `(ε, k)`-wise BCH constructions
-/

register_result "odonnell-explicit-kwise-bch-subspace" where
  title := "Explicit deterministic poly(n^k) k-wise independent BCH linear subspace"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Corollary 6.33",
      locator := "arXiv:2105.10386v1, §6.3, printed pp. 154–155" }
  ]
  theorems := [
    Cslib.BitString.bchSubspace_spec,
    Cslib.BitString.bchSubspace_length_le,
    Cslib.BitString.isKWiseSmallBias_bchSubspace,
    Cslib.BitString.exists_bchSubspace_computableInO
  ]
  scope := "Constructs the executable ((k - 1) ℓ + 1) × n binary BCH parity-check matrix over \
    BinaryField ℓ (ℓ = ⌈log₂(max 2 n)⌉, with exhaustive irreducible-modulus search and table \
    multiplication included) and enumerates its deduplicated row space bchSubspace n k. Proves \
    exact equality with the 𝔽₂-linear subspace rowSpace (bchColVec n k) (bchSubspace_spec), \
    cardinality at most 2^k n^(k - 1) for 1 ≤ n and 1 ≤ k (bchSubspace_length_le), exact k-wise \
    independence of the uniform distribution on bchSubspace n k for all n, k \
    (isKWiseSmallBias_bchSubspace), and a single uniform deterministic multi-tape Turing machine \
    on bare unary (n, k) running in time and space C (2 ^ bchRowCount n k · (n + k + 1))^D ≤ \
    (C · 6^D) (n^k)^(3 D) whenever 1 ≤ k ≤ n (exists_bchSubspace_computableInO)."

register_result "odonnell-explicit-kwise-small-bias" where
  title := "Explicit deterministic poly(n / ε) (ε, k)-wise independent multiset"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 6.35",
      locator := "arXiv:2105.10386v1, §6.3, printed p. 155" }
  ]
  theorems := [
    Cslib.BitString.kWiseSmallBiasMasks_size,
    Cslib.BitString.kWiseSmallBiasMasks_polyTime,
    Cslib.BitString.kWiseSmallBiasMasks_ceil_length_le,
    Cslib.BitString.isKWiseSmallBias_kWiseSmallBiasMasks_ceil
  ]
  corollaries := [
    Cslib.BitString.isKWiseSmallBias_kWiseSmallBiasMasks
  ]
  scope := "Combines the uniform deterministic poly-time AGHP small-bias powering family \
    poweringMasks with the executable ((k - 1) ℓ + 1) × n binary BCH parity-check matrix \
    bchColWords to form kWiseSmallBiasMasks n k r. Certifies uniform deterministic multi-tape TM \
    polynomial-time generation on unary (n, k, r) (kWiseSmallBiasMasks_polyTime; input length is \
    O(n / ε) for 1 ≤ k ≤ n, 0 < ε ≤ 2, and r = ⌈1 / ε⌉₊), power-of-two cardinality \
    (2 ^ smallBiasDegree m r)^2 with width n (kWiseSmallBiasMasks_size), explicit upper bound \
    at most 64 (k log₂(n) / ε)^2 for 2 ≤ n, 1 ≤ k, and 0 < ε ≤ 2 \
    (kWiseSmallBiasMasks_ceil_length_le; at n = 1, log₂(1) = 0 while m = k), and (ε, k)-wise \
    independence of the uniform distribution on entries for all n, k and 0 < ε \
    (isKWiseSmallBias_kWiseSmallBiasMasks_ceil)."
