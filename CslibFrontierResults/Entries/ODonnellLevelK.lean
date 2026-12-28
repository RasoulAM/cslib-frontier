/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.LevelK

/-!
# Collected results: the Level-k Inequalities
-/

register_result "odonnell-low-degree-weight-three-pow" where
  title := "Low-degree weight of a small set from Corollary 9.8"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Inequality (9.7)",
      locator := "arXiv:2105.10386v1, §9.2, printed p. 256" }
  ]
  theorems := [Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_three_pow]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §9.2, printed p. 256, Inequality (9.7)): verified \
    W^{<=k}[1_A] <= 3^k alpha^(3/2) for all sets A and k : Nat."
  scope := "Uniform cube on any finite coordinate type; the source's f : {−1, 1}ⁿ → {0, 1} is \
    the indicator A.indicator 1 of an arbitrary set A, with α = 𝔼 1_A. For every natural k, the \
    Fourier weight Σ_{|S| ≤ k} 1̂_A(S)², the empty set included, is at most 3^k α^(3/2)."

register_result "odonnell-level-k-inequalities" where
  title := "Level-k Inequalities"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Level-k Inequalities",
      locator := "arXiv:2105.10386v1, §9.5, printed p. 264" }
  ]
  theorems := [Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §9.5, printed p. 264, Level-k Inequalities): verified \
    exact bound ((2e/k) ln(1/alpha))^k alpha^2 for nonempty set indicators with 1 <= k <= 2 \
    ln(1/alpha)."
  scope := "Uniform cube on any finite coordinate type; the source's f : {−1, 1}ⁿ → {0, 1} is \
    the indicator A.indicator 1 of a nonempty set A, with α = 𝔼 1_A > 0. For every natural k with \
    1 ≤ k ≤ 2 ln(1/α) (which forces α < 1), the Fourier weight Σ_{|S| ≤ k} 1̂_A(S)², the \
    empty set included, is at most (2e/k · ln(1/α))^k α², with the natural logarithm."

register_result "odonnell-degree-one-weight-noise-stability" where
  title := "Degree-one weight of a set through small-set expansion"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 9.18(a)",
      locator := "arXiv:2105.10386v1, §9.7, printed p. 273" }
  ]
  theorems := [Cslib.BitString.levelWeight_one_indicator_le_rpow]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §9.7 Exercise 9.18(a), p. 273): \
    levelWeight_one_indicator_le_rpow matches W^1[1_A] <= (alpha^(2/(1+rho)) - alpha^2) / rho for \
    all 0 < rho <= 1 and arbitrary sets A."
  scope := "Uniform cube on any finite coordinate type; the source's f : {−1, 1}ⁿ → {0, 1} is \
    the indicator A.indicator 1 of an arbitrary set A, with α = 𝔼 1_A. For 0 < ρ ≤ 1, \
    W¹[1_A] ≤ (α^(2/(1 + ρ)) − α²)/ρ."

register_result "odonnell-sharp-level-one-inequality" where
  title := "Sharp Level-1 Inequality for {0, 1}-valued functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 9.18(b) (sharp Level-1 Inequality)",
      locator := "arXiv:2105.10386v1, §9.7, printed p. 273; stated in Remark 5.28, §5.4, \
        printed p. 126" }
  ]
  theorems := [Cslib.BitString.levelWeight_one_indicator_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (2014), arXiv:2105.10386v1, SHA-256 624b3357, §9.7, printed p. 273, Exercise 9.18(b) and §5.4, \
    printed p. 126, Remark 5.28: verified W^1[1_A] <= 2 alpha^2 ln(1/alpha) with natural log for \
    all subsets A of any finite cube; scope accurately distinguishes this {0, 1}-valued case from \
    Remark 5.28's [-1, 1] remark."
  scope := "Uniform cube on any finite coordinate type; the source's f : {−1, 1}ⁿ → {0, 1} is \
    the indicator A.indicator 1 of an arbitrary set A, with α = 𝔼 1_A, and every α in [0, 1] \
    is allowed: W¹[1_A] ≤ 2α² ln(1/α), with the natural logarithm (both sides are 0 at α = 0). \
    This is the {0, 1}-valued case of Remark 5.28; LowDegreeTailAndLevelOne extends 2α² ln(1/α) \
    to [0, 1]-valued functions, refutes the literal 2α² ln(1/α) claim on [−1, 1], and proves the \
    sharp 2α² ln(2/α) bound on [−1, 1]."
