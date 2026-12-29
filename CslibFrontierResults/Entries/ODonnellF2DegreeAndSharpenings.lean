/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.GranularDegree
import CslibFrontier.Probability.SmallBias.ConvolutionFooling

/-!
# Collected results: `𝔽₂`-degree from granularity/sparsity and convolution fooling
-/

register_result "odonnell-f2-degree-granularity-sparsity" where
  title := "F₂-degree bounded by Fourier granularity and log Fourier sparsity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.12(a–b)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.totalDegree_bitVal_le_of_granular,
    Cslib.BitString.totalDegree_bitVal_le_log_sparsity,
    Cslib.BitString.two_pow_totalDegree_bitVal_le_sparsity
  ]
  scope := "Boolean functions f : (ι → Bool) → Bool read as 0/1 over ℝ for Fourier coefficients \
    and over any commutative ring R of characteristic two (including ZMod 2) for totalDegree. \
    Part (b): if every Fourier coefficient of bitVal ℝ ∘ f is an integer multiple of 2^(-k), then \
    totalDegree (bitVal R ∘ f) ≤ k. Part (a): totalDegree (bitVal R ∘ f) ≤ Nat.log 2 (sparsity of \
    (bitVal ℝ ∘ f)^), holding even for constant false, and 2 ^ totalDegree (bitVal R ∘ f) ≤ \
    sparsity whenever f is nonzero."

register_result "odonnell-convolution-preserves-fooling" where
  title := "Convolution preserves fooling of translation-closed function classes"
  topic := "pseudorandomness"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.29",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 167" }
  ]
  theorems := [
    Cslib.BitString.fools_xorPMF_of_forall_fools_translate,
    Cslib.BitString.fools_xorPMF_of_translation_closed,
    Cslib.BitString.fools_xorPMF_of_lowDegree
  ]
  scope := "If C : Set ((ι → Bool) → ℝ) is closed under input translation (x ↦ f (x + z)) and \
    X : PMF (ι → Bool) ε-fools C, then the independent XOR convolution xorPMF X Y also ε-fools C \
    for every distribution Y : PMF (ι → Bool). Specializes via comp_add_mem_lowDegree to \
    lowDegree R ι d over any commutative ring R of characteristic two (including ZMod 2) with \
    any real readout g : R → ℝ."
