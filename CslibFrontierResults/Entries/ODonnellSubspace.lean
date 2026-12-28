/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Subspace

/-!
# Binary affine transformations, subspace indicators and Poisson summation
-/

register_result "odonnell-affine-fourier" where
  title := "Fourier coefficients and sparsity under affine changes of variables"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercises 3.1 and 3.7(b)",
      locator := "arXiv:2105.10386v1, §3.6, printed pp. 85–86" }
  ]
  theorems := [
    Cslib.BitString.fourierCoeff_mulVec_add,
    Cslib.BitString.fourierCoeff_units_mulVec_add,
    Cslib.BitString.card_filter_fourierCoeff_mulVec_add_ne_zero_le,
    Cslib.BitString.card_filter_fourierCoeff_piecewise_ne_zero_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    arXiv:2105.10386v1 Section 3.6 Exercises 3.1 and 3.7(b) printed pp. 85-86 (SHA-256 \
    624b33577351086b): all 6 criteria pass. All four theorems in Subspace.lean faithfully \
    formalize and generalize affine pullback Fourier coefficients (invertible, singular, \
    rectangular) and sparsity non-increase under affine pullbacks and coordinate restrictions."
  scope := "For real functions on finite binary cubes, pulling back by x ↦ Mx + a sums \
    coefficients weighted by χ(a) over fibers of the transpose, even for rectangular M. \
    For invertible M the only index is the inverse transpose applied to the target mask. \
    Setting a = 0 gives the linear case. Fourier sparsity cannot increase, in particular \
    when fixing all coordinates outside J. The fixed coordinates remain as dummy inputs."

register_result "odonnell-coset-fourier" where
  title := "Coset indicators, uniform densities and Poisson summation on binary subspaces"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Propositions 3.11–3.12 and Poisson Summation Formula",
      locator := "arXiv:2105.10386v1, §§3.2–3.3, printed pp. 72–73 and 78" }
  ]
  theorems := [
    Cslib.BitString.fourierCoeff_ite_add_mem,
    Cslib.BitString.sum_chi_mul_chi_orthogonal,
    Cslib.BitString.card_filter_fourierCoeff_ite_add_mem_ne_zero,
    Cslib.BitString.isGreatest_abs_fourierCoeff_ite_add_mem,
    Cslib.BitString.sum_abs_fourierCoeff_ite_add_mem,
    Cslib.BitString.expect_add_submodule
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §§3.2-3.3 Propositions 3.11-3.12 pp. 72-73 and Poisson \
    Summation Formula p. 78): coset indicator Fourier coefficients, density expansion, sparsity \
    2^k, spectral max 2^(-k), spectral 1-norm 1, and coset-average Poisson summation match the \
    source exactly."
  scope := "For H a binary subspace of codimension k = dim Hᗮ and any representative a, \
    the indicator of H+a has coefficients χ_S(a)/2^k on Hᗮ and zero elsewhere. This gives \
    granularity 2^(−k), sparsity 2^k, spectral maximum 2^(−k) and spectral one-norm one. \
    The density expansion is the character sum with phases χ_S(a). Take a = 0 for H. \
    Averaging any real function over H+a sums its coefficients on Hᗮ with the same phases."
