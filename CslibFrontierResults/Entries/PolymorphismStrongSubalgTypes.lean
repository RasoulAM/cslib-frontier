/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes

/-!
# Collected results: typed global strong subalgebras, linear/PC congruences, and classification
-/

register_result "idem-alg-global-strong-types" where
  title := "Typed global strong subalgebras, linear and PC congruences, and classification"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongStep_iff_exists_isTypedStrongStep,
    Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_iff_isAbelianOver,
    Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_block,
    Cslib.Logic.Polymorphism.IdemAlg.isPrimeLinearWNU_of_isLinearCong_cover_univ,
    Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_isPrimeLinearWNU,
    Cslib.Logic.Polymorphism.IdemAlg.isPCCong_of_isPolynomiallyComplete,
    Cslib.Logic.Polymorphism.IdemAlg.iInter_isLinearCong_cover_univ,
    Cslib.Logic.Polymorphism.IdemAlg.exists_perfectLinearMap_of_bridgeDiag_univ,
    Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_isCongBridge,
    Cslib.Logic.Polymorphism.IdemAlg.disjoint_typedStrongStep_classify,
    Cslib.Logic.Polymorphism.IdemAlg.disjoint_typedStrongStep_subdirectPi_classify,
    Cslib.Logic.Polymorphism.IdemAlg.maximal_separating_cong_eq_sInter
  ]
  review := .recorded
  scope := "Independent universal-algebraic formulation refining coarse global strong subalgebras \
    by classifying irreducible dividing congruences into linear (IsLinearCong) and polynomially \
    complete (IsPCCong) types, motivated by finite-domain CSP dichotomy proofs (referencing \
    verified BartoKozik2012, BartoKrokhinWillard2017, and BurrisSankappanavar1981 keys as \
    background universal-algebraic and polymorphism context only; no uninspected Zhuk theorem or \
    page locator is claimed). Covers: (1) core definitions IsLinearCong, IsPCCong, StrongStepKind, \
    and IsTypedStrongStep together with hypothesis-minimal bridge composition \
    IsCongBridge.comp_of_isIrredCong (no finiteness on the middle carrier) in \
    StrongSubalgTypes.Basic (with IsCongBridge.symm and isCongBridge_of_surjHom placed in \
    Bridge); (2) typed refinement equivalence \
    isGlobalStrongStep_iff_exists_isTypedStrongStep; (3) abelian-cover characterization \
    isLinearCong_iff_isAbelianOver and hereditary absorption-freeness on linear cover blocks \
    isHereditarilyAbsFree_block over arbitrary AlgSig with HasTaylorTerm; (4) prime linear WNU \
    quotient results isPrimeLinearWNU_of_isLinearCong_cover_univ, \
    isLinearCong_of_isPrimeLinearWNU, iInter_isLinearCong_cover_univ (reusing minLinearCong \
    without carrier finiteness), and exists_perfectLinearMap_of_bridgeDiag_univ on special-WNU \
    algebras, together with isPCCong_of_isPolynomiallyComplete for proper congruences with \
    polynomially complete quotient over arbitrary AlgSig; (5) bridge propagation of \
    linearity isLinearCong_of_isCongBridge via anchored bridges and Mal'cev identities; \
    (6) inclusion-minimal empty-intersection classifications disjoint_typedStrongStep_classify and \
    disjoint_typedStrongStep_subdirectPi_classify; and (7) unified maximal separating congruence \
    decomposition maximal_separating_cong_eq_sInter for linear, PC, and general multi-dividing \
    predicates. Promotes StrongSubalg.not_binAbs_or_central_of_isDividingStep (weakened to \
    Finite B) and StrongSubalg.isGlobalStrongSubalg_comp_cong to public, places \
    isGlobalStrongSubalg_inter_sInter in StrongSubalg, and unifies the prime-cyclic cover \
    linearization exists_zmod_of_minCover_map_sum in PCLinear.AffineSum for direct reuse. CSP \
    instances, reduction soundness, and solver algorithms are outside scope."
