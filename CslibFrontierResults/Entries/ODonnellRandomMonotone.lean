/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DNF.RandomMonotone
import CslibFrontier.Computability.QueryComplexity.RandomMonotoneDNF

/-!
# Collected results: random monotone DNFs and sensitivity
-/

register_result "odonnell-random-monotone-dnf" where
  title := "Conditional sensitivity of random monotone DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.18(a–d)",
      locator := "arXiv:2105.10386v1, printed pp. 109–110" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.RandomMonotone.card_miss,
    Cslib.Logic.PL.DNF.RandomMonotone.false_probability,
    Cslib.Logic.PL.DNF.RandomMonotone.central_false_ge,
    Cslib.Logic.PL.DNF.RandomMonotone.conditional_near_ge,
    Cslib.Logic.PL.DNF.RandomMonotone.conditional_product,
    Cslib.Logic.PL.DNF.RandomMonotone.card_pattern,
    Cslib.Logic.PL.DNF.RandomMonotone.conditional_sensitivity_ge
  ]
  scope := "For n = w² with w ≥ 8, sample 2^w rows of w indices independently with replacement. \
    Fix an input with absolute normalized sign sum at most two. The formula is false with \
    probability at least 10⁻⁹. Given a false output the rows are independent, and each has \
    one false occurrence with probability at least w/(324 · 2^w). Given the pattern of these \
    rows, their distinguished indices are independent uniform false coordinates. For \
    w ≥ 2592 · 10^10, conditional sensitivity is at least w/1296 with probability at \
    least 1 − 10⁻¹⁰."

register_result "odonnell-monotone-sensitivity-comparison" where
  title := "Widespread sensitivity of a monotone function compared with majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.18(e–g)",
      locator := "arXiv:2105.10386v1, printed p. 110" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.RandomMonotone.central_band_ge,
    Cslib.Logic.PL.DNF.RandomMonotone.central_iff,
    Cslib.Logic.PL.DNF.RandomMonotone.exists_sensitive_dnf,
    Cslib.Logic.PL.DNF.RandomMonotone.majority_sensitive_le,
    Cslib.Logic.PL.DNF.RandomMonotone.sensitivity_comparison
  ]
  scope := "At least three quarters of inputs have normalized sign sum in [−2,2]. \
    For n = w² with w ≥ 2592 · 10^10, a positive DNF has sensitivity at least √n/1296 \
    on at least a 1/(2 · 10^9) fraction of inputs. Majority has positive sensitivity on \
    at most a 2/√n fraction. Both average sensitivities are between √n/(2592 · 10^9) and √n."
