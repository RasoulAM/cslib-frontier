/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Covering

/-!
# Collected results: covering morphisms, acyclic 1-consistency, and component decomposition
-/

register_result "fin-csp-covering-decomp" where
  title := "Covering morphisms, acyclic 1-consistency, and component decomposition for \
    multi-sorted finite-domain CSPs"
  topic := "complexity theory"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.isCovering_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.acyclic_is1Consistent_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.restrictVars_component_spec
  ]
  review := .recorded
  scope := "Independent formulation referencing BartoKrokhinWillard2017 as background survey \
    context on algebraic CSPs and consistency. \
    Covers: (1) MultiSortedCSP.isCovering_spec — covering morphisms pull back solutions, \
    1-consistency, cycle-consistency, and polymorphisms of arbitrary arity K, push forward valid \
    constraint paths preserving pathRel, and push forward closed-path linkedness without requiring \
    WellFormed; \
    (2) MultiSortedCSP.acyclic_is1Consistent_spec — well-formed, locally nonempty, 1-consistent \
    instances with acyclic bipartite incidence graphs are satisfiable, globally 1-consistent, and \
    cycle-consistent (including numVars = 0, nullary constraints, repeated scope variables, and \
    multiple connected components); and \
    (3) MultiSortedCSP.restrictVars_component_spec — variable-partition restriction produces \
    well-formed covering subinstances with unique solution gluing and exact decomposition of \
    satisfiability, 1-consistency, cycle-consistency, arbitrary-arity polymorphisms, and \
    closed-path linkedness. \
    Does not cover linked-component contractions, algebraic reductions, or the full WNU dichotomy \
    algorithm."
