/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.MonolithBridge

/-!
# Collected results: congruence centralizers, abelian congruences, and monolith bridges
-/

register_result "idem-alg-monolith-bridge" where
  title := "Congruence centralizers, abelian-congruence affine structure, monolith bridges, \
    and the critical rectangularity dichotomy"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isCong_centralizerCong_spec,
    Cslib.Logic.Polymorphism.IdemAlg.exists_affineGroup_of_isAbelianOver,
    Cslib.Logic.Polymorphism.IdemAlg.IsMonolithBridge.comp_of_isAbelianOver,
    Cslib.Logic.Polymorphism.IdemAlg.isAbelianOver_iff_of_isMonolithBridge,
    Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_isRectangularAt_binary_or_abelianMonolith
  ]
  review := .recorded
  scope := "Independent formulation motivated by congruence centralizers, abelian monoliths, \
    monolith-bridge composition, and critical rectangularity structure in finite-domain CSP \
    dichotomy proofs (referencing verified BartoKozik2012, BartoKrokhinWillard2017, and \
    BurrisSankappanavar1981 keys as background universal-algebraic and polymorphism context only; \
    no uninspected Zhuk theorem or page locator is claimed). \
    Covers: (1) isCong_centralizerCong_spec — for a congruence σ and a reflexive relation δ, \
    centralizerCong A σ δ is a congruence containing σ and is the largest congruence γ satisfying \
    TermCondition A γ δ σ; \
    (2) exists_affineGroup_of_isAbelianOver — for congruences σ and δ of a special-WNU algebra \
    with IsAbelianOver A δ σ, every δ-class has a σ-quotient carrying an AffineGroup on which \
    wnuOp m acts as coordinatewise addition; \
    (3) IsMonolithBridge.comp_of_isAbelianOver — relational composition preserves \
    IsMonolithBridge (extending IsCongBridge with diag_proj and monolith_pair) across an abelian \
    unique congruence cover in a special-WNU algebra; \
    (4) isAbelianOver_iff_of_isMonolithBridge — any IsMonolithBridge between unique congruence \
    covers in special-WNU algebras preserves and reflects IsAbelianOver; and \
    (5) isCriticalRel_isRectangularAt_binary_or_abelianMonolith — every critical relation \
    rectangular at every coordinate over finite special-WNU algebras is empty-indexed (including \
    m = 1), a binary wnuSig m quotient-isomorphism graph on two distinct coordinates covering ι, \
    or has an abelian unique congruence cover above every conAt R i. \
    Also provides the public combinators IsMonolithBridge.symm and \
    isMonolithBridge_criticalBridge. \
    Does not cover expanded CSP coverings, reduction soundness, or tractability algorithms."
