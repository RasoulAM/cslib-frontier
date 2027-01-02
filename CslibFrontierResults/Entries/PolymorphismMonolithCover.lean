/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.MonolithCover

/-!
# Collected results: monolith cover homomorphisms, centralizer transfer, and PC congruence meets
-/

register_result "idem-alg-monolith-cover" where
  title := "Monolith cover homomorphisms, centralizer congruence transfer, additive term \
    conditions, and polynomially complete congruence meets"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.exists_coverHom_zmod_of_centralAbelianMonolith,
    Cslib.Logic.Polymorphism.IdemAlg.exists_centralizer_coverHom_of_abelianMonolith,
    Cslib.Logic.Polymorphism.IdemAlg.mem_centralizerCong_iff_of_isCriticalRel,
    Cslib.Logic.Polymorphism.IdemAlg.termCondition_univ_id_of_injective_map_sum,
    Cslib.Logic.Polymorphism.IdemAlg.not_iInter_subset_of_isPolynomiallyComplete
  ]
  review := .recorded
  scope := "Independent universal-algebraic formulation motivated by abelian monolith covers, \
    centralizer congruences, and polynomially complete congruence meets in finite-domain CSP \
    dichotomy proofs (referencing verified BartoKozik2012, BartoKrokhinWillard2017, and \
    BurrisSankappanavar1981 keys as background universal-algebraic and polymorphism context only; \
    no uninspected Zhuk theorem or page locator is claimed). \
    Covers: (1) exists_coverHom_zmod_of_centralAbelianMonolith — for a critical relation R \
    rectangular at i₀ over finite special-WNU algebras and a strict congruence conAt R i₀ ⊂ σstar \
    satisfying TermCondition (A i₀) Set.univ σstar (conAt R i₀), the least strict subalgebra cover \
    Rstar admits a wnuOp m-to-sum map into ZMod p (p.Prime) vanishing precisely on R; \
    (2) exists_centralizer_coverHom_of_abelianMonolith — for a subalgebra R surjective and \
    rectangular at a finite special-WNU coordinate i₀ and a strict abelian congruence \
    conAt R i₀ ⊂ σstar, restricting Rstar to a single centralizerCong class of a₀ yields a \
    subalgebra admitting a wnuOp m-to-sum map into a finite AddCommGroup vanishing precisely on R \
    (without requiring criticality or finiteness of other coordinates or the index set); \
    (3) mem_centralizerCong_iff_of_isCriticalRel — agreement modulo the centralizer of a unique \
    congruence cover transfers between rectangular coordinates of a critical relation on tuples \
    in R, without requiring distinct coordinates or abelian monoliths (via \
    IsMonolithBridge.mem_centralizerCong_iff in MonolithBridge); \
    (4) termCondition_univ_id_of_injective_map_sum — an injective representation sending every \
    basic operation to a finite sum in an AddCancelCommMonoid implies \
    TermCondition A Set.univ Set.univ SetRel.id; and \
    (5) not_iInter_subset_of_isPolynomiallyComplete — on a finite algebra with a proper \
    polynomially complete quotient, an arbitrary intersection of congruences none of which lies in \
    the kernel cannot lie in the kernel. \
    Also adds sInter_strictCovers_subset_coordClose in Bridge, \
    IsMonolithBridge.mem_centralizerCong_iff and exists_map_sum_of_termCondition_univ in \
    MonolithBridge, and congruence helpers (including IsCong.eval_mem) in Cyclic.Basic, each \
    called directly by MonolithCover or sibling call sites. Does not cover CSP instances, \
    reduction soundness, or solver algorithms."
