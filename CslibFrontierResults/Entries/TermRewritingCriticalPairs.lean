/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.TermRewriting.CriticalPair

/-! # Critical-pair theorem for term rewriting systems -/

register_result "jantzen-term-rewriting-critical-pairs" where
  title := "Critical-pair theorem for first-order term rewriting systems"
  topic := "term rewriting"
  sources := [
    { paper := Jantzen1997,
      theorem := "Theorem 3.1 (Critical-pair theorem)",
      locator := "Handbook of Formal Languages, Vol. 3, Ch. 5, §3, Definition 3.2 and \
        Theorem 3.1, p. 280" }
  ]
  theorems := [
    Cslib.TermRewriting.locallyConfluent_iff_criticalPairs_joinable,
    Cslib.TermRewriting.confluent_iff_criticalPairs_joinable
  ]
  corollaries := [
    Cslib.TermRewriting.locallyConfluent_of_criticalPairs_joinable,
    Cslib.TermRewriting.confluent_of_terminating_of_criticalPairs_joinable
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    Jantzen1997 (DOI 10.1007/978-3-642-59126-6_5, Springer Handbook of Formal Languages Vol. 3, \
    Ch. 5, p. 280) is closed-access and could not be retrieved directly. Internal Lean inspection \
    of CriticalPair.lean, Unification.lean, and Position.lean found no vacuity or soundness \
    defects."
  scope := "First-order terms over an arbitrary signature L (Mathlib's FirstOrder.Language.Term). \
    The local-confluence theorems assume every rewrite rule r ∈ R satisfies \
    termVars r.rhs ⊆ termVars r.lhs (non-variable LHS is not required because variable overlaps \
    join unconditionally); the terminating confluence theorems drop this condition since \
    termination implies termVars r.rhs ⊆ termVars r.lhs on any nonempty term algebra \
    (termVars_rhs_subset_of_terminating) and confluence holds vacuously otherwise. Critical pairs \
    rename rules apart canonically into α ⊕ α via Sum.inl and Sum.inr, unify non-variable \
    subterms using arbitrary most general unifiers, and exclude trivial self-root overlaps \
    (r₁ = r₂ ∧ p = []). The sufficient direction holds on L.Term β for every variable type β \
    (including ground terms); the full equivalence holds on L.Term (α ⊕ α) unconditionally and on \
    L.Term α for any [Infinite α]. Confluence for terminating systems follows via CSLib's Newman's \
    lemma (Relation.LocallyConfluent.terminating_toConfluent). Originally Knuth–Bendix (1970) and \
    Huet (1980); also in Baader & Nipkow (1998), Theorem 6.2.4."
