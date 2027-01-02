/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotablesTransforms

/-!
# Collected results: Dictator-vs.-No-Notables test impossibility and reductions
-/

register_result "odonnell-e3lin-no-perfect-completeness-dvnn" where
  title := "No (α, 1)-Dictator-vs.-No-Notables test using Max-E3-Lin predicates"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.7",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 196" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.not_isDictatorVsNoNotables_e3Lin_one
  ]
  scope := "For every α : ℝ and every test family T : ∀ n, CSP Bool (Fin n → Bool), T is not an \
    (α, 1)-Dictator-vs.-No-Notables test using the Max-E3-Lin predicates (e3LinArity, paritySem). \
    Any Max-E3-Lin check satisfied by every dictator is also satisfied by every odd parity, while \
    the full parity on 2 k + 1 bits has (1 - ε)-stable influence (1 - ε) ^ (2 k) → 0."

register_result "odonnell-dvnn-folding-trick" where
  title := "Folding trick: assuming odd functions in Dictator-vs.-No-Notables tests"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.23",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 199–200" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.expectedSatFraction_foldTest,
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_foldTest,
    Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_of_isOdd
  ]
  scope := "For any finite predicate set Ψ closed under negating variables (realized by negRel \
    preserving arities and flipping inputs via List.zipWith Bool.xor) with arity bound rMax, \
    foldTest negRel rMax F expands each check uniformly over 2 ^ rMax negation masks, evaluates \
    every g : (Fin n → Bool) → ℝ at oddPart g (part (a)), and converts any odd-function \
    (α, β)-Dictator-vs.-No-Notables test (IsOddDictatorVsNoNotables) into an unrestricted \
    (α, β)-Dictator-vs.-No-Notables test over Ψ (part (b))."

register_result "odonnell-dvnn-smoothing-trick" where
  title := "Smoothing trick: assuming T_{1 - δ} h in Dictator-vs.-No-Notables tests"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.24",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 200" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.expectedSatFraction_smoothTest,
    Cslib.Logic.PL.CSP.satFraction_dictator_smoothTest,
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_smoothTest
  ]
  scope := "For any rational bit-flip probability a / q (0 < q, a ≤ q, noise rate δ = 2 a / q) \
    and arity bound rMax, smoothTest a q rMax F expands each check uniformly over independent \
    digit tables Fin rMax → Fin n → Fin q, evaluates every h : (Fin n → Bool) → ℝ at \
    noiseOp (1 - 2 a / q) h (part (a)), reduces dictator completeness by at most \
    rMax * (a / q) = rMax * δ / 2, and, under the strict gap α < β - rMax * (a / q), converts \
    any smoothed-function (α, β)-DvNN test (IsSmoothedDictatorVsNoNotables) into an \
    unrestricted (α, β - rMax * (a / q))-DvNN test over the same predicate set Ψ (part (b))."

register_result "odonnell-dvnn-no-influentials-suffices" where
  title := "Dictator-vs.-No-Influentials tests suffice for Dictator-vs.-No-Notables tests"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.26",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 200" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_smoothTest_of_isDictatorVsNoInfluentials,
    Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_of_isDictatorVsNoInfluentials
  ]
  scope := "For any (α, β)-Dictator-vs.-No-Influentials test (IsDictatorVsNoInfluentials, \
    replacing stableInfluence (1 - ε) i g with ordinary influence i g in Definition 7.37) over a \
    finite predicate set Ψ and any γ > 0 with α < β - γ, smoothing via smoothTest yields an \
    (α, β - γ)-Dictator-vs.-No-Notables test over the same predicate set Ψ, so \
    Dictator-vs.-No-Influentials tests suffice as inputs to Theorem 7.40."
