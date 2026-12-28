/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.NoiseContraction

/-!
# Pointwise bounds, single-coordinate noise operators, and `L^p` contraction
-/

register_result "odonnell-noise-op-lp-contraction" where
  title := "The noise operator T_ρ is a contraction on L^p for p ≥ 1"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.33",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [Cslib.BitString.lpNorm_noiseOp_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, printed p. 63, Exercise 2.33; Def 2.46 p. 55; \
    §1.3 L^p norm): lpNorm_noiseOp_le matches Exercise 2.33 exactly for all p >= 1, rho in [-1, \
    1], and real functions on any finite cube."
  scope := "For every real function f on a finite cube, ρ ∈ [−1, 1], and p ≥ 1, \
    ‖T_ρ f‖_p ≤ ‖f‖_p. Derived as the constant-vector specialization of the multi-parameter \
    contraction bound (Exercise 2.35(d))."

register_result "odonnell-noise-op-abs-bound" where
  title := "Pointwise bound |T_ρ f| ≤ T_ρ |f| and its constant-sign equality case"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.34",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [
    Cslib.BitString.abs_noiseOp_le,
    Cslib.BitString.abs_noiseOp_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, printed p. 63, Exercise 2.34; Def 2.46 p. 55): \
    abs_noiseOp_le and abs_noiseOp_eq_iff match both the pointwise inequality (for rho in [-1, 1]) \
    and the constant-sign equality characterization (for -1 < rho < 1) over any finite coordinate \
    type."
  scope := "For every real function f on a finite cube and ρ ∈ [−1, 1], |T_ρ f(x)| ≤ T_ρ |f|(x) \
    pointwise (requiring |ρ| ≤ 1 so the noise weights are nonnegative). When −1 < ρ < 1, equality \
    at any point x holds if and only if f is everywhere nonnegative or everywhere nonpositive."

register_result "odonnell-coord-noise-op" where
  title := "Single-coordinate and multi-parameter noise operators"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.35",
      locator := "arXiv:2105.10386v1, §2.6, printed pp. 63–64" }
  ]
  theorems := [
    Cslib.BitString.coordNoiseOp_eq_coordExpect_add_coordLaplacian,
    Cslib.BitString.coordNoiseOp_eq_flip_average,
    Cslib.BitString.coordNoiseOp_comp,
    Cslib.BitString.coordNoiseOp_comm,
    Cslib.BitString.multiNoiseOp_const,
    Cslib.BitString.multiNoiseOp_update_one,
    Cslib.BitString.lpNorm_coordNoiseOp_le,
    Cslib.BitString.lpNorm_multiNoiseOp_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6 Exercise 2.35, pp. 63-64): coordNoiseOp and \
    multiNoiseOp match the definitions, and all eight registered theorems faithfully cover the \
    Laplacian identity and parts (a)-(d) including L^p contraction for p >= 1 and rho_i in [-1, 1]."
  scope := "Defines T_ρ^i f = ρ f + (1 − ρ) E_i f = E_i f + ρ L_i f and proves: (a) the algebraic \
    flip-average formula (1+ρ)/2 · f(x) + (1−ρ)/2 · f(x^{⊕i}), which for ρ ∈ [−1, 1] is the \
    expectation over a ρ-correlated replacement of coordinate i; (b) semigroup law \
    T_{ρ₁}^i ∘ T_{ρ₂}^i = T_{ρ₁ ρ₂}^i and commutativity across coordinates (for all real \
    parameters); (c) multi-parameter composition ∏_i T_{ρ_i}^i over any finite coordinate type \
    (for all real parameters), specializing to T_ρ at constant ρ and to T_ρ^i at \
    update (fun _ => 1) i ρ; and (d) L^p contraction of the multi-parameter noise operator for \
    ρ_i ∈ [−1, 1] and p ≥ 1."
