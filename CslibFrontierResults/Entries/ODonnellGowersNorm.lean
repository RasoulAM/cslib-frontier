/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties

/-!
# Collected results: Gowers uniformity norms and Cauchy–Schwarz–Gowers inequality
-/

register_result "odonnell-gowers-norm-properties" where
  title := "Gowers box inner product, U^1/U^2 Fourier formulas, and Cauchy–Schwarz–Gowers"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.34 (parts (a)–(i))",
      locator := "arXiv:2105.10386v1, §6.6, printed pp. 168–169" }
  ]
  theorems := [
    Cslib.Fourier.gowersInner_one,
    Cslib.Fourier.gowersInner_two,
    Cslib.Fourier.gowersInner_succ_eq_expect_mul_conj,
    Cslib.Fourier.gowersInner_const,
    Cslib.Fourier.gowersNormPow_re_nonneg,
    Cslib.Fourier.gowersNormPow_eq_ofReal_norm,
    Cslib.Fourier.gowersInner_update_eq_ofReal_norm,
    Cslib.Fourier.norm_gowersInner_le_sqrt_mul_sqrt_update,
    Cslib.Fourier.norm_gowersInner_le_prod_gowersNorm,
    Cslib.Fourier.gowersNorm_add_le,
    Cslib.Fourier.gowersNorm_const_smul,
    Cslib.Fourier.gowersNorm_eq_zero_iff,
    Cslib.Fourier.gowersNorm_two_pow_four_eq_sum_fourier_pow_four
  ]
  corollaries := [
    Cslib.Fourier.gowersNorm_one_eq,
    Cslib.Fourier.gowersNorm_le_succ,
    Cslib.Fourier.gowersNorm_mono
  ]
  scope := "Complex-valued functions on any finite abelian group V (specializing directly to real \
    functions on 𝔽₂^n = Fin n → ZMod 2). Proves the off-diagonal U¹ expectation formula and \
    diagonal U¹ identity (a), off-diagonal U² Fourier formula and diagonal fourth-moment identity \
    (b), last-coordinate splitting eq. (6.9) (c), diagonal nonnegativity in ℝ ⊆ ℂ (d), \
    one-coordinate Cauchy–Schwarz step where both duplicated inner products are nonnegative real \
    (e), general Cauchy–Schwarz–Gowers inequality eq. (6.10) (f), monotonicity ‖f‖_{U^k} ≤ \
    ‖f‖_{U^{k+1}} (g), triangle inequality and homogeneity giving the seminorm property (h), and \
    non-degeneracy for d ≥ 2 giving a norm (i)."
