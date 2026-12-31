/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.BitString.SmallBias

/-!
# Collected results: explicit small-bias powering and single-bit access (O'Donnell 6.30, Ex. 6.22)
-/

register_result "odonnell-explicit-small-bias-powering" where
  title := "Explicit polynomial-time AGHP small-bias construction and poly(ℓ) single-bit access"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 6.30, Exercise 6.22",
      locator := "arXiv:2105.10386v1, §6.3, printed p. 153, and §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.poweringMasks_polyTime,
    Cslib.BitString.poweringMasks_size,
    Cslib.BitString.poweringMasks_ceil_length_le,
    Cslib.BitString.isSmallBias_poweringMasks_ceil,
    Cslib.BitString.poweringBit_powerMulTable,
    Cslib.BitString.poweringBit_eq_getD_poweringWord,
    Cslib.BitString.poweringBit_powerMulTable_polyTime
  ]
  scope := "Uniform deterministic polynomial-time Alon–Goldreich–Håstad–Peralta powering \
    construction of small-bias multisets and single-bit access. For Theorem 6.30, poweringMasks \
    enumerates a power-of-2 multiset of n-bit strings in uniform deterministic multi-tape TM \
    polynomial time in unary (n, k) (including irreducible-modulus search, multiplication table, \
    and all evaluations; poweringMasks_polyTime), using 0-indexed powers r^0..r^(n-1) rather than \
    the book proof's 1-indexed r^1..r^n (giving the sharper bias (n - 1) / 2^w < n / 2^w). \
    Taking k = ⌈1 / ε⌉₊ yields cardinality at most 16 (n / ε)^2 for n ≥ 1 and 0 < ε ≤ 2 \
    (poweringMasks_ceil_length_le) with ε-biased uniform distribution for all n and 0 < ε \
    (isSmallBias_poweringMasks_ceil); unary input length for (n, ⌈1 / ε⌉₊) is O(n / ε) for n ≥ 1 \
    and 0 < ε ≤ 1. For Exercise 6.22, poweringBit evaluates any single coordinate \
    ⟨enc(r^i), enc(s)⟩ (for arbitrary i : ℕ, covering both 0..n-1 and 1..n) via binary \
    square-and-multiply, agreeing with field powering for any monic irreducible modulus \
    (poweringBit_powerMulTable) and with poweringWord for any valid multiplication table \
    (poweringBit_eq_getD_poweringWord), and runs in deterministic polynomial time in a supplied \
    degree-ℓ modulus g, ℓ-bit seeds r, s, and binary index i (poweringBit_powerMulTable_polyTime), \
    i.e., poly(ℓ) time for i < 2^ℓ once the field representation is fixed; constructing an \
    irreducible degree-ℓ modulus from ℓ alone in deterministic poly(ℓ) time is not formalized here \
    (fieldTable ℓ takes 2^(O(ℓ)) time)."
