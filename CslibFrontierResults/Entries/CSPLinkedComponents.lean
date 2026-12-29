/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.LinkedComponents

/-!
# Collected results: linked-component restriction and splitting for multi-sorted finite-domain CSPs
-/

register_result "fin-csp-linked-components" where
  title := "Polynomial-time linked-component restriction and splitting for multi-sorted \
    finite-domain CSPs"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.restrictLinkedComponent_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.splitLinkedComponents_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_restrictLinkedComponent,
    Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_splitLinkedComponents
  ]
  review := .recorded
  scope := "Independent formulation (original := true, citing BartoKrokhinWillard2017 in module \
    docstrings as background survey context on algebraic CSPs; D. Zhuk, A Proof of the CSP \
    Dichotomy Conjecture, J. ACM 67(5) Art. 30 2020 / arXiv:1704.01914v11 was not directly \
    inspected in full text, so no Zhuk bibliography key or section/theorem/page locator is \
    claimed). \
    Covers: (1) MultiSortedCSP.restrictLinkedComponent_spec — well-formedness, exact \
    solution-set restriction to assignments linked to a₀ at x₀, domain inclusion and root \
    linked-class equality, output linkedness on all x₀-reachable variables under I.Is1Consistent d \
    (and hence under I.IsCycleConsistent d), and preservation of cycle-consistency and \
    arbitrary-arity idempotent polymorphisms under cycle-consistency; \
    (2) MultiSortedCSP.splitLinkedComponents_spec — duplicate-free canonical minimum \
    representative iff characterization (MultiSortedCSP.mem_linkedClassReps_iff), per-component \
    invariants (including output linkedness under I.Is1Consistent d), unique-representative (∃!) \
    solution-set partition and satisfiability equivalence, and strict domain shrinking with ≥ 2 \
    components whenever I is unlinked at x₀; and \
    (3) computableInPolyTime_restrictLinkedComponent and \
    computableInPolyTime_splitLinkedComponents — native multi-tape ComputableInPolyTime \
    certificates under encMultiSortedCSP and unary indices for every fixed domain size d : ℕ \
    (handling unlinked, linked, disconnected-variable, non-1-consistent repeated-scope, \
    nullary-constraint, empty-domain, and d = 0 boundaries). Does not cover covering \
    decompositions or the full WNU CSP dichotomy solver."
