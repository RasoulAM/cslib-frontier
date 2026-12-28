/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.IntegerThreshold

/-!
# Collected results: integer weights for threshold functions
-/

register_result "odonnell-ptf-integer-weights" where
  title := "Integer coefficients for linear and polynomial threshold functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.1(a–b)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 134" }
  ]
  theorems := [
    Cslib.BitString.IsPTF.exists_int_affine_weights,
    Cslib.BitString.IsPTFOn.exists_int_coefficients
  ]
  scope := "Every LTF admits a strict representation with integer weights and integer \
    constant term. Every strict threshold over a family of characters admits integer \
    coefficients on the same family. Taking all sets of size at most d gives the degree-d \
    PTF claim, including the constant character."
