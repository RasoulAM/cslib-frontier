/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CSP.E3SatTest

/-!
# Collected results: Håstad's 3-OR Dictator-vs.-No-Notables test for Max-E3-Sat
-/

register_result "odonnell-e3sat-dictator-vs-no-notables" where
  title := "For every 0 < δ < 1/8 there is a (7/8 + δ, 1)-Dictator-vs.-No-Notables test using \
    Max-E3-Sat predicates"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 7.41",
      locator := "arXiv:2105.10386v1, §7.4, printed p. 192 (proof outline Exercise 7.29, p. 201)" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_e3Sat,
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_e3SatTest
  ]
  scope := "For every real 0 < δ < 1/8, some family T n : CSP (Fin 3 → Bool) (Fin n → Bool) over \
    the 8 Max-E3-Sat 3-OR predicates (e3SatSem = MaxCSP.clauseSem ∘ List.ofFn at arity \
    e3SatArity = 3) is a (7/8 + δ, 1)-Dictator-vs.-No-Notables test in the sense of \
    IsDictatorVsNoNotables (Definition 7.37 with Remark 7.38 and Exercise 7.22). Realizes \
    Håstad's folded OXR-to-3-OR test (e3SatTest a q) at rational parameter a / q with perfect \
    completeness 1 on every dictator (satFraction_e3SatTest_dictator), exact Fourier formula \
    (7.7) on oddPart g (expectedSatFraction_e3SatTest), and soundness threshold 7/8 + (a / q) / 8 \
    for 0 < a < q (isDictatorVsNoNotables_e3SatTest). Theorem 7.40 and Corollary 7.43 are not \
    formalized."
