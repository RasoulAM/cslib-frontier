/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity

/-!
# Collected results: correlation-immunity bound and Siegenthaler sharpness
-/

register_result "odonnell-correlation-immunity-bound" where
  title := "Correlation-immunity bound (Fon-Der-Flaass) for biased Boolean functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 6.25, Exercise 6.14(a–b)",
      locator := "arXiv:2105.10386v1, §6.2 and §6.6, printed pp. 151, 165" }
  ]
  theorems := [
    Cslib.BitString.fourierCoeff_sq_of_forall_card_gt_two_thirds,
    Cslib.BitString.IsCorrelationImmune.three_mul_succ_le_two_mul_card
  ]
  scope := "Multilinear squaring lemma (Exercise 6.14(a)): if every nonzero Fourier coefficient of \
    a real function p on (ι → Bool) on a nonempty set has cardinality strictly above (2/3) n, then \
    for any nonempty S with #S > (2/3) n the Fourier coefficient of p^2 at S equals \
    2 p̂(∅) p̂(S). Correlation-immunity bound (Fon-Der-Flaass bound; O'Donnell Theorem 6.25 and \
    Exercise 6.14(b)): any nonconstant, biased (𝔼 x, signVal (f x) ≠ 0), kth-order correlation \
    immune Boolean function f on n coordinates satisfies 3 (k + 1) ≤ 2 n (equivalently \
    k + 1 ≤ (2/3) n). Source correction: the printed statements of Theorem 6.25 and Exercise \
    6.14(b) omit nonconstancy, which is required since constant functions are biased and \
    k-correlation immune for every k."

register_result "odonnell-siegenthaler-sharpness" where
  title := "Sharpness constructions for Siegenthaler's Theorem and Theorem 6.25"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.15(a–c)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.exists_isCorrelationImmune_unbiased_totalDegree_eq,
    Cslib.BitString.exists_isCorrelationImmune_one_totalDegree_eq,
    Cslib.BitString.exists_isCorrelationImmune_biased_two_thirds
  ]
  scope := "Explicit sharpness constructions on (Fin n → Bool) over every commutative \
    ring of characteristic two (including ZMod 2). Part (a): for k + 1 < n, the XOR of a \
    (k + 1)-bit parity with an (n - k - 1)-bit conjunction is k-resilient and has F₂-degree \
    n - k - 1, matching Proposition 6.24. Part (b): for n ≥ 2 (in particular n ≥ 3), the \
    indicator of {0^n, 1^n} is 1st-order correlation immune and has F₂-degree n - 1, matching \
    Siegenthaler's Theorem at k = 1. Part (c): for positive n divisible by 3, the conjunction of \
    two pairwise block parities on three equal blocks of size n / 3 is nonconstant, biased, and \
    (2n / 3 - 1)th-order correlation immune, matching Theorem 6.25."
