/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear

/-!
# Collected results: multi-sorted prime-linear CSP compilation, solver, and PC/linear decoupling
-/

register_result "fin-csp-multisorted-linear" where
  title := "Multi-sorted prime-linear CSP compilation, solver, PC/linear decoupling, and \
    polynomial-time computability"
  topic := "complexity theory"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.compileMultiSortedLinear_spec,
    Cslib.Complexity.FinCSP.solveMultiSortedLinear_spec,
    Cslib.Complexity.FinCSP.pc_linear_decouple_spec,
    Cslib.Complexity.FinCSP.computableInPolyTime_solveMultiSortedLinear
  ]
  review := .recorded
  scope := "Independent formulation referencing BartoKozik2012 and BartoKrokhinWillard2017 as \
    background algebraic CSP context only (no unverified Zhuk bibliography key or uninspected \
    section/theorem/page locator is claimed). \
    Covers: (1) compileMultiSortedLinear_spec — exact compilation of prime-linear WNU quotients \
    of well-formed MultiSortedCSP instances into well-formed MultiPrimeInstance systems via \
    FieldOps.kernelBasisWord on shifted tuple rows (handling repeated scope variables, nullary \
    constraints, empty domains/tuples, and q.linearVars = []); \
    (2) solveMultiSortedLinear_spec — exact Option MultiPrimeCoset characterization, coset \
    well-formedness, witness extraction, and nonemptiness equivalence via \
    MultiPrimeCoset.solveLinear; \
    (3) pc_linear_decouple_spec — under cycle-consistency and an idempotent WNU polymorphism \
    partitioning variables into subsingleton, IsGoodPC, and bijective prime-linear domains, every \
    quotient solution lifts to a global CSP solution while independently pinning any single \
    IsGoodPC variable to any domain element, giving exact satisfiability equivalence with \
    solveMultiSortedLinear; and \
    (4) computableInPolyTime_solveMultiSortedLinear — uniform multi-tape polynomial-time \
    computability under encProd encMultiSortedCSP encLinearQuotientMap to \
    encOption encMultiPrimeCoset. \
    Does not cover linked-component contractions, binary-absorption/central reductions, or the \
    full WNU CSP dichotomy algorithm."
