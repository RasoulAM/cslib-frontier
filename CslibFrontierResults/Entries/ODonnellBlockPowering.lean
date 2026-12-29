/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.BlockPowering

/-!
# Collected results: AGHP powering refinements (O'Donnell Exercise 6.23)
-/

register_result "odonnell-aghp-powering-refinements" where
  title := "Sharpened bias and basis-block length expansion for AGHP powering"
  topic := "pseudorandomness"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.23(a)–(b)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow,
    Cslib.BitString.exists_isSmallBias_sub_two_zpow,
    Cslib.BitString.bias_blockPowering,
    Cslib.BitString.isSmallBias_blockPowering,
    Cslib.BitString.isSmallBias_blockPoweringBits,
    Cslib.BitString.isSmallBias_blockPoweringBits_sub_two_zpow,
    Cslib.BitString.exists_isSmallBias_blockPowering,
    Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow,
    Cslib.BitString.isSmallBias_blockPoweringPos,
    Cslib.BitString.isSmallBias_blockPoweringPosBits,
    Cslib.BitString.isSmallBias_blockPoweringPosBits_two_zpow
  ]
  scope := "Refinements of the Alon–Goldreich–Håstad–Peralta powering small-bias construction \
    over finite fields of size 2^ℓ. Part (a) sharpens the bias bound from 2^(-t) to \
    2^(-t) - 2^(-ℓ) whenever n ≤ 2^(ℓ - t) and t ≤ ℓ (with ℓ ≠ 0 for the existential version, \
    necessary at n = 1, ℓ = t = 0). Part (b) formalizes both the literal Exercise 6.23(b) map \
    using Theorem 6.30's powers 1..n (blockPoweringPos / blockPoweringPosBits, achieving bias \
    at most n / 2^ℓ ≤ 2^(-t)) and the combined 6.23(a)+(b) variant using powers 0..n-1 \
    (blockPowering / blockPoweringBits, achieving bias at most (n - 1) / 2^ℓ ≤ 2^(-t) - 2^(-ℓ)), \
    stretching 2ℓ uniform bits to nℓ output bits as distributional statements without certified \
    arithmetic time."
