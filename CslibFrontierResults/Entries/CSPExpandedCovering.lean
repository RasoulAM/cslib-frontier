/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering

/-!
# Collected results: expanded coverings, consistent strategies, and linked-crucial extraction
-/

register_result "fin-csp-expanded-covering" where
  title := "Expanded coverings, binary-absorbing consistent strategies, and linked-crucial \
    extraction for multi-sorted finite-domain CSPs"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.IsIrreducible.of_hasWeakCovering,
    Cslib.Complexity.FinCSP.exists_linked_crucial_of_disjoint_subdomain,
    Cslib.Complexity.FinCSP.restrictVarDom_binAbs_consistentStrategy,
    Cslib.Complexity.FinCSP.exists_acyclic_covering_of_paths,
    Cslib.Complexity.FinCSP.exists_multiSync_pathCovering_of_linked
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []). Cites verified \
    references.bib keys BartoKozik2012, BartoKrokhinWillard2017, and BurrisSankappanavar1981 in \
    scope prose and module docstrings as background algebraic CSP and universal-algebra context; \
    expanded coverings and consistent strategies follow background terminology from D. Zhuk, \
    A Proof of the CSP Dichotomy Conjecture, J. ACM 67(5) Art. 30 2020 / arXiv:1704.01914v11 \
    (not directly inspected in full text, so no Zhuk bibliography key or section/theorem/page \
    locator is claimed). \
    Covers: (1) MultiSortedCSP.IsIrreducible.of_hasWeakCovering — pullback of semantic \
    irreducibility along unified weak-covering morphisms (HasWeakCovering, subsuming \
    IsWeakeningOf and IsCovering) from any well-formed, cycle-consistent instance with nonempty \
    variable domains; \
    (2) exists_linked_crucial_of_disjoint_subdomain — extraction of a nonempty, active-connected, \
    linked, irreducible, cycle-consistent crucial critical weakening disjoint from {σ | σ x₀ ∈ B} \
    for a satisfiable, well-formed, cycle-consistent, irreducible instance with idempotent \
    polymorphism w, provided B is a nonempty subset of the domain at x₀ and no input solution \
    assigns x₀ a value in B; \
    (3) restrictVarDom_binAbs_consistentStrategy — for a well-formed, locally nonempty, \
    cycle-consistent instance J with idempotent polymorphism w, restricting x₀ to a nonempty \
    binary t-absorbing subdomain B and taking cycle-consistency closure yields an \
    IsConsistentStrategy D (under restrictAllDoms and IsSubalgFamily) with D x₀ ⊆ Subtype.val '' B \
    and every D y t-absorbing in J.domSet d y; \
    (4) exists_acyclic_covering_of_paths — lifting any finite family of valid paths from x₀ in a \
    well-formed, locally nonempty, 1-consistent instance to a well-formed, locally nonempty, \
    cycle-consistent covering with acyclic incidenceGraph and identical per-path pathRel; and \
    (5) exists_multiSync_pathCovering_of_linked — iterative attachment of synchronized path-tail \
    coverings (via MultiSortedCSP.exists_pathTailCovering) at injective linked anchors xs, \
    yielding a well-formed, cycle-consistent, irreducible covering preserving the special-WNU \
    polymorphism w with injective roots, covering paths from each B i, solution pullback along \
    incl, and simultaneous solution lifting into ∀ i, σ' (roots i) ∈ B i. \
    Does not cover central-subuniverse strategies, direct left/right center theorems on \
    restricted relations, or the full finite-domain CSP dichotomy soundness theorem."
