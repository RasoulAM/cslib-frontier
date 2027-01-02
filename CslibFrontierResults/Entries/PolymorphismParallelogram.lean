/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Absorption
import CslibFrontier.Logics.Polymorphism.Parallelogram

/-!
# Collected results: parallelogram property, absorption Helly, and PC-linear decoupling
-/

register_result "idem-alg-parallelogram" where
  title := "Parallelogram property, coordinate-block congruences, uniform-term absorption Helly, \
    and unbounded PC–additive-sum decoupling"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_of_addCommGroup_sum,
    Cslib.Logic.Polymorphism.IdemAlg.not_hasParallelogram_exists_linkedComp_abs_or_center,
    Cslib.Logic.Polymorphism.IdemAlg.hasParallelogram_of_hereditarilyAbsFree,
    Cslib.Logic.Polymorphism.IdemAlg.hasParallelogram_of_pc_primeLinear,
    Cslib.Logic.Polymorphism.IdemAlg.isCong_conOn_of_hasParallelogram,
    Cslib.Logic.Polymorphism.IdemAlg.helly_of_isAbsorbingInBy,
    Cslib.Logic.Polymorphism.IdemAlg.subdirect_pc_addCommGroup_eq_univ
  ]
  corollaries := [
    Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy.image_right
  ]
  review := .recorded
  scope := "Independent formulation motivated by parallelogram-property, uniform-term absorption \
    Helly, and PC-linear decoupling prerequisites for finite-domain CSP reduction soundness \
    (referencing BartoKozik2012 and BartoKrokhinWillard2017 as background algebraic CSP context \
    only; no uninspected Zhuk theorem or page locator is claimed). \
    Covers: (1) IsAbsorbingInBy.image_right (in CslibFrontier.Logics.Polymorphism.Absorption, \
    registered as a cross-module corollary) — forward image of a t-absorbing subalgebra along a \
    right-total subalgebra relation preserves the witnessing term t; \
    (2) isHereditarilyAbsFree_of_addCommGroup_sum — hereditary absorption-freeness of every \
    coordinatewise-sum AddCommGroup WNU algebra (covering both m = 1 and 2 ≤ m); \
    (3) not_hasParallelogram_exists_linkedComp_abs_or_center — failure of HasParallelogram for a \
    subalgebra of a finite product of finite Taylor algebras extracts a coordinate bipartition \
    linked component failing binary-absorption-freeness or central-freeness; \
    (4) hasParallelogram_of_hereditarilyAbsFree — parallelogram property for subalgebras of finite \
    products of finite hereditarily absorption-free Taylor algebras; \
    (5) hasParallelogram_of_pc_primeLinear — parallelogram property for subdirect subalgebras of \
    finite products of admissible polynomially complete and prime linear WNU algebras; \
    (6) isCong_conOn_of_hasParallelogram — congruence status and common-extension characterization \
    of conOn R S from HasParallelogram and coordinate-block surjectivity; \
    (7) helly_of_isAbsorbingInBy — Helly intersection property for finite families of t-absorbing \
    subalgebras; and \
    (8) subdirect_pc_addCommGroup_eq_univ — every subdirect subalgebra relation between an \
    arbitrary polynomially complete wnuSig m algebra and an arbitrary coordinatewise-sum \
    AddCommGroup WNU algebra equals Set.univ. \
    Does not cover reduction soundness or the full finite-domain CSP dichotomy algorithm."
