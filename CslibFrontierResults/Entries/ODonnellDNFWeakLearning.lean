/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DNF.HeavyCoefficient
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.WeakLearning

/-!
# Collected results: a heavy coefficient and weak query learning of small DNFs
-/

register_result "odonnell-dnf-heavy-coefficient" where
  title := "Low-degree heavy Fourier coefficient of a small DNF"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.4(a)",
      locator := "arXiv:2105.10386v1, §4.6, printed pp. 107–108" }
  ]
  theorems := [Cslib.Logic.PL.DNF.exists_heavy_fourierCoeff]
  scope := "For every DNF with at most s terms, s ≥ 1, a set S has 2^|S| ≤ 4s and \
    absolute Fourier coefficient at least 1/(4s) for the sign of the computed function. \
    Equivalently the degree is at most log₂(s) + 2. Empty DNFs, repeated variables and \
    contradictory literals are allowed."

register_result "odonnell-dnf-query-weak-learning" where
  title := "Polynomial-time weak learning of small DNFs with membership queries"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.4(b)",
      locator := "arXiv:2105.10386v1, §4.6, printed pp. 107–108" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_weakParityCode,
    Cslib.MachineLearning.UniformLearning.weakParityCode_failure_le,
    Cslib.MachineLearning.UniformLearning.weakParityCode_learns_dnf
  ]
  scope := "For each s ≥ 1 and Boolean target representable by at most s DNF terms, \
    the oracle machine on unary n and q = 4s runs in polynomial time and emits signed \
    parity instructions. With probability at least 9/10 the decoded circuit has uniform \
    error at most 1/2 − 1/(16s). More generally a coefficient of magnitude at least 1/q \
    gives advantage 1/(4q) for q ≥ 1. No representation or heavy mask is supplied."
