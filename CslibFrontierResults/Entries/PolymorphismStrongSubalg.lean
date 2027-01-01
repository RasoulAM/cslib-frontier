/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.StrongSubalg

/-!
# Collected results: global strong subalgebras, dividing congruences, and propagation
-/

register_result "idem-alg-global-strong-subalg" where
  title := "Global strong subalgebras, dividing congruences, factorization, and propagation"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.nonempty_inter_of_binAbs_central,
    Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_inter_strong,
    Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_inter_right,
    Cslib.Logic.Polymorphism.IdemAlg.exists_globalStrongStep_of_two_le_card,
    Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_image_of_surjHom_or_bridge,
    Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_image_of_surjHom,
    Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_preimage_of_surjHom,
    Cslib.Logic.Polymorphism.IdemAlg.isDividingStep_preimage_of_surjHom,
    Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_isGlobalStrongSubalg,
    Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_image_of_surjHom,
    Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_inter_subdirectPi,
    Cslib.Logic.Polymorphism.IdemAlg.isMultiDividing_inter_subdirectPi,
    Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isAbsorbingInBy,
    Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isAbsorbing,
    Cslib.Logic.Polymorphism.IdemAlg.proj_inter_isCentralSubalg,
    Cslib.Logic.Polymorphism.IdemAlg.disjoint_globalStrongStep_dichotomy,
    Cslib.Logic.Polymorphism.IdemAlg.inter_multiDividing_nonempty_of_rectClosure
  ]
  review := .recorded
  scope := "Independent universal-algebraic formulation of coarse-type (binary absorbing, central, \
    simultaneous binary absorbing and central, dividing, and parametric multi-dividing) global \
    strong subalgebras over arbitrary positive-arity signatures AlgSig with HasTaylorTerm, \
    motivated by finite-domain CSP dichotomy proofs (referencing verified BartoKozik2012, \
    BartoKrokhinWillard2017, and BurrisSankappanavar1981 keys as background universal-algebraic \
    and polymorphism context only; no uninspected Zhuk theorem or page locator is claimed). \
    Covers: (1) core definitions IsStableRel, IsIrredCong, irredCongCover, IsSFree, bridgeDiag, \
    IsDividingCong, IsDividingStep, IsGlobalStrongStep, IsGlobalStrongSubalg (with nonempty \
    subalgebra guard on refl), and IsMultiDividing in StrongSubalg.Basic, together with \
    characteristic interface lemmas directly called inside the package (including \
    irredCongCover_spec, IsDividingStep.comp_cong, and IsIrredCong.preimage_of_surjHom); \
    (2) intersection closure and dichotomy \
    (nonempty_inter_of_binAbs_central, isDividingStep_inter_strong, \
    isGlobalStrongSubalg_inter_right, isMultiDividing_isGlobalStrongSubalg, and \
    disjoint_globalStrongStep_dichotomy with congruence-bridge extraction); (3) ubiquity and \
    surjective-homomorphism factorization (exists_globalStrongStep_of_two_le_card and \
    isDividingStep_image_of_surjHom_or_bridge); (4) forward, backward, and subdirect-product \
    propagation (isGlobalStrongSubalg_image_of_surjHom, isGlobalStrongSubalg_preimage_of_surjHom, \
    isDividingStep_preimage_of_surjHom, isMultiDividing_image_of_surjHom, \
    isGlobalStrongSubalg_inter_subdirectPi, and isMultiDividing_inter_subdirectPi); (5) projected \
    absorption and centrality with explicit coordinate surjectivity (proj_inter_isAbsorbingInBy \
    for a shared k-ary absorbing term, proj_inter_isAbsorbing for finite-index arbitrary absorbing \
    terms, and proj_inter_isCentralSubalg for finite-index central subalgebras on finite \
    carriers); \
    and (6) rectangular-closure linkedness preservation \
    (inter_multiDividing_nonempty_of_rectClosure). Promotes FourTypes.bin_meets_central to public \
    and relocates hasTaylorTerm_quotient to Cyclic.Basic as public for direct reuse. Typed linear \
    vs. polynomially complete dividing congruences, CSP instances, reduction soundness, and solver \
    algorithms are outside scope."
