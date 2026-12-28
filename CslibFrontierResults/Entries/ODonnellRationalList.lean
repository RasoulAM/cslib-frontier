/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime

/-!
# Collected results: Goldreich–Levin for rational-valued functions
-/

register_result "odonnell-rational-list" where
  title := "Listing the heavy Fourier coefficients of a bounded rational function"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.42",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 90" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavyRatAtPrecision,
    Cslib.MachineLearning.UniformLearning.listHeavyRatAtPrecision_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavyRat,
    Cslib.MachineLearning.UniformLearning.eval_listHeavyRat,
    Cslib.MachineLearning.UniformLearning.listHeavyRat_failure_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.6, Exercise 3.42, printed p. 90): native IsOraclePPTOn machine \
    listHeavyRatAtPrecision matches the bounded [-1, 1] extension of Goldreich-Levin for \
    rational-valued targets with polynomial reply length (n + 2)^k in worst-case time poly(n, \
    1/tau). Pinned source: arXiv:2105.10386v1 (May 2021), https://arxiv.org/pdf/2105.10386v1.pdf \
    (419 pp., SHA-256 624b33577351086b)."
  scope := "For each fixed k, rational targets have absolute value at most one and binary \
    reply length at most (n+2)^k. Given unary n and d = ⌈8/τ²⌉, the polynomial-time oracle \
    machine computes m = 44 d² (n+2) + (n+2)^k and reads at most m+1 bits per reply. \
    For every τ > 0, except with probability at most 1/10, it lists every mask with \
    coefficient magnitude at least τ and only masks strictly above τ/2, without \
    duplicates and with at most 4/τ² outputs."
