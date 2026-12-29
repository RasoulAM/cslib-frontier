/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible

/-!
# Collected results: irreducible multi-sorted finite-domain CSPs and synchronized path coverings
-/

register_result "fin-csp-irreducible-covering" where
  title := "Irreducible multi-sorted finite-domain CSPs, shrunk-projection subinstances, and \
    synchronized path-tail coverings"
  topic := "complexity theory"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.computableInPolyTime_shrunkSubinstance,
    Cslib.Complexity.FinCSP.MultiSortedCSP.shrunkSubinstance_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.isIrreducible_of_isShrunkProjSAT,
    Cslib.Complexity.FinCSP.MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible,
    Cslib.Complexity.FinCSP.MultiSortedCSP.exists_sync_pathCovering_of_linked
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []). References BartoKozik2012 \
    and BartoKrokhinWillard2017 in module docstrings as background algebraic CSP context without \
    claiming uninspected Zhuk theorem or page locators. \
    Covers: (1) MultiSortedCSP.computableInPolyTime_shrunkSubinstance — native multi-tape \
    ComputableInPolyTime certificate for MultiSortedCSP.shrunkSubinstance d under \
    encMultiSortedCSP and unary indices for every fixed domain size d : ℕ; \
    (2) MultiSortedCSP.shrunkSubinstance_spec — well-formedness, duplicate-free strictly-shrunk \
    variable characterization, strict domain-cardinality drop via Set.ncard_lt_ncard, constraint \
    arity upper bounds, non-increasing encMultiSortedCSP length, solution projection, and \
    preservation of arbitrary-arity idempotent polymorphisms; \
    (3) MultiSortedCSP.isIrreducible_of_isShrunkProjSAT — algorithmic shrunk-projection \
    satisfiability (IsShrunkProjSAT) implies semantic irreducibility (IsIrreducible) on \
    well-formed instances; \
    (4) MultiSortedCSP.crucial_connected_and_linked_of_isIrreducible — every well-formed, \
    1-consistent, locally nonempty crucial critical weakening J of an irreducible instance I \
    (for either a nonempty subdomain target U = {σ | σ x₀ ∈ B} with (I.solutionSet d).Nonempty or \
    U = Set.univ) has nonempty constraints, is active-connected, and is linked on every active \
    variable (and at x₀ in the subdomain-target case); and \
    (5) MultiSortedCSP.exists_sync_pathCovering_of_linked — synchronized nontrivial-step closed \
    path q covering J.domSet d x₀.val from B, forward propagation of IdemAlg.IsAbsorbingInBy \
    for any idempotent m-ary polymorphism w of J along any valid path p₁ from x₀, and \
    construction of a well-formed, cycle-consistent path-tail covering (J', φ, incl, root, q', v) \
    preserving arbitrary-arity polymorphisms with solution pullback along incl and solution \
    lifting into σ' root ∈ B (handling proper B ⊂ J.domSet d x₀.val, singleton/empty-path \
    domains, d = 0, empty domains, and isolated variables). \
    Does not cover rectangularity bridges, subdirect-algebra reduction steps, or the full \
    finite-domain CSP dichotomy algorithm."
