/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Crucial

/-!
# Collected results: crucial critical weakenings of multi-sorted finite-domain CSPs
-/

register_result "fin-csp-crucial-weakening" where
  title := "Crucial critical weakenings and unique covers for multi-sorted finite-domain CSPs"
  topic := "complexity theory"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.isWeakeningOf_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.exists_crucial_weakening,
    Cslib.Complexity.FinCSP.MultiSortedCSP.crucial_uniqueCover_spec
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []). Credits D. Zhuk, A Proof \
    of the CSP Dichotomy Conjecture (J. ACM 67(5), Art. 30, 2020; arXiv:1704.01914v11) for the \
    crucial-instance construction, cover terminology, and cycle-consistency preservation: \
    Section 3.6 (weaker and crucial constraints, Remark 1 on same-domain weakenings on a variable \
    subset preserving cycle-consistency and irreducibility, and Remark 3 on iterative \
    crucial-instance extraction by projecting out dummy variables and replacing every constraint \
    by all weaker constraints having no dummy variables until crucial), Section 6.3, Lemma 6.1 \
    (expanded coverings and the related cycle-consistency and irreducibility preservation lemma), \
    and Section 6.4 (critical relations and cover terminology). These section, remark, and lemma \
    locators were checked against the arXiv:1704.01914v11 LaTeX source; J. ACM 67(5), Art. 30 \
    numbering and pagination were not inspected, and Zhuk is not added to references.bib since \
    this entry records an independent formulation rather than a source-correspondence claim. \
    BartoKozik2012 and BartoKrokhinWillard2017 are cited in Crucial.lean as background algebraic \
    CSP context. \
    Differs from Zhuk's formulation in: (a) arbitrary target assignment sets U rather than only \
    tuples of subdomains (D'_1, ..., D'_n); (b) the empty-list case cs = [] when no domain-valid \
    assignment lies in U (whereas Zhuk's Section 3.6 definition requires a crucial instance to \
    have at least one constraint); (c) subdirect critical factors via Dershowitz-Manna multiset \
    minimization of violation counts; and (d) same-variable weakenings preserving numVars and \
    domains rather than expanded coverings (without proving irreducibility). \
    Covers: (1) MultiSortedCSP.isWeakeningOf_spec — domain equality, solution pullback along \
    Fin.cast, constraint-path lifting with pathRel inclusion, cycle-consistency preservation \
    under 1-consistency, isLocallyNonempty preservation under well-formedness, and duplicate-free \
    scope inclusion and arity bounds for IsWeakeningOf; \
    (2) MultiSortedCSP.exists_crucial_weakening — existence of a well-formed, w-invariant, \
    1-consistent crucial critical weakening J = ⟨I.numVars, I.domains, cs⟩ disjoint from a target \
    set U for any well-formed, 1-consistent MultiSortedCSP invariant under an idempotent m-ary \
    operation w ([NeZero m]) with I.solutionSet d ∩ U = ∅, preserving cycle-consistency and local \
    nonemptiness (with every constraint having arity ≥ 2 when I.isLocallyNonempty = true), built \
    via constraint deduplication, critical-relation decomposition, and Dershowitz-Manna multiset \
    minimization of violation counts; and \
    (3) MultiSortedCSP.crucial_uniqueCover_spec — duplicate-freeness of J.constraints, arity ≥ 2 \
    for every constraint with nonempty relSet, and existence of the unique least strictly larger \
    w-invariant subalgebra cover Rstar with a domain-valid witness σ ∈ U satisfying all other \
    constraints while violating c (covering unsatisfiable cycles, repeated-scope deduplication, \
    subdomain restrictions of satisfiable instances, empty U, nullary empty constraints, empty \
    domains, numVars = 0, and d = 0). \
    Does not cover the critical-relation dichotomy, rectangularity bridges, or the full \
    finite-domain CSP dichotomy algorithm."
