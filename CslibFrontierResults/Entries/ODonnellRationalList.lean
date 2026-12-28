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
  review := .recorded
  scope := "For each fixed k, rational targets have absolute value at most one and binary \
    reply length at most (n+2)^k. Given unary n and d = ⌈8/τ²⌉, the polynomial-time oracle \
    machine computes m = 44 d² (n+2) + (n+2)^k and reads at most m+1 bits per reply. \
    For every τ > 0, except with probability at most 1/10, it lists every mask with \
    coefficient magnitude at least τ and only masks strictly above τ/2, without \
    duplicates and with at most 4/τ² outputs. The underlying bucket search fails closed to \
    the empty list on zero samples, zero capacity, or out-of-bounds split indices."
