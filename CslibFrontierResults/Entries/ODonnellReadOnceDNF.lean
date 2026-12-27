/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DNF.ReadOnce
import CslibFrontier.Logics.Propositional.DNF.TribesSpectrum

/-!
# Collected results: the Fourier one-norm of read-once DNFs
-/

register_result "odonnell-read-once-dnf-norm" where
  title := "Exact spectral norm of read-once DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.8",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 108" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_of_readOnce,
    Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_of_readOnce_dedup
  ]
  scope := "For s terms of width w on distinct variables, put q = 1 − 2^(-w). The Fourier \
    one-norm of the sign function is |2 q^s − 1| + 2 ((2q)^s − q^s). The general version \
    collapses identical literals within a term and allows different widths. Each variable \
    occurs at most once after that collapse, excluding contradictory literals as in \
    Definition 4.1. Unused variables are allowed."

register_result "odonnell-tribes-spectral-norm" where
  title := "Growth of the spectral norm of Tribes and width-two DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.8",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 108, both deductions" }
  ]
  theorems := [
    Cslib.Logic.PL.sum_abs_fourierCoeff_tribes,
    Cslib.Logic.PL.tendsto_log_spectralNorm_tribes,
    Cslib.Logic.PL.exists_width_two_large_spectralNorm
  ]
  scope := "For Tribes at n = tribesSize w times w, the base-two logarithm of the spectral \
    norm divided by n/log₂ n tends to one as w tends to infinity. For every n, a DNF \
    of floor(n/2) disjoint pairs has norm at least (√(3/2))^n / 2. At n = 0 or 1 the \
    empty DNF has norm one."
