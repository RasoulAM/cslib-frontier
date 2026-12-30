/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeBuild
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Option
import CslibFrontierTests.DataStructure.SubconstantSeedTestSupport

/-!
# Concrete Boundary and Coupling Tests for `DomPartial` and `SeedTruncExec`

Exercises `CslibFrontier.Languages.Probabilistic.QueryCount.DomPartial` and
`CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec` via plain
`public import`:
1. Exact `TreeSchedule.sumNumNodes` arithmetic on `smallDepth3Sched` and a non-vacuous
   `OracleComp.DomPartial.bind_elim` LHS-support boundary test where `p = pure none`,
   `q = pure ()`, and the continuation `fp ()` is genuinely non-dominated by `fq ()`.
2. `fuel = 0` immediate abort (`pure none`, `evalWith ... none = 1`, zero expected cost) and
   `fuel ≥ 1` (`sumNumNodes (depth + 1) + 1`) strictly non-trivial `< 1` failure bound, non-empty
   support, `TreeSchedule.queriesSatisfy_execInitSeeds`, `TreeSchedule.mem_support_execInitSeeds`,
   and factor-`2` `OracleComp.DomPartial` coupling (`TreeSchedule.domPartial_execInitSeeds`) for
   `TreeSchedule.execInitSeeds` on `canonicalSchedule sublinearRegime`.
3. Localized level-`1` `TreeSchedule.execRehashSubtreeSeeds` (`fuel = 0`, out-of-range
   `ℓ₀ = depth + 1` failure via `TreeSchedule.execRehashSubtreeSeeds_of_depth_lt`, `< 1` failure
   bound via the `j = 0` ancestor premise, strict `1 ≤ j ≤ depth` containment via
   `TreeSchedule.queriesSatisfy_execRehashSubtreeSeeds`, and verbatim preservation of both root and
   off-subtree level-`1` sibling seeds via `TreeSchedule.mem_support_execRehashSubtreeSeeds`).
4. Concrete failing witnesses instantiating
   `TreeSchedule.domPartial_execRehashSubtreeSeeds_stepIdealTrunc` at BOTH `ℓ₀ = 0` (root
   overflow) and `ℓ₀ = 1` (proper-subtree failure with genuinely non-vacuous off-subtree goodness
   at `(0, rootNode0)` and sibling `(1, level1Node1)`, plus `TreeSchedule.stepIdealTrunc`'s
   mask characterization `TreeSchedule.stepIdealTrunc_rehashed_eq` and un-rehashed preservation
   via `TreeSchedule.mem_support_stepIdealTrunc`).
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantSeedTruncExec

open Cslib
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.OracleComp
open Cslib.Probability
open CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
open CslibFrontierTests.SubconstantParams
open Finset

theorem smallDepth3Sched_sumNumNodes_exact :
    smallDepth3Sched.sumNumNodes 0 = 0 ∧
    smallDepth3Sched.sumNumNodes 1 = 1 ∧
    smallDepth3Sched.sumNumNodes 2 = 3 ∧
    smallDepth3Sched.sumNumNodes 3 = 7 ∧
    smallDepth3Sched.sumNumNodes 4 = 15 := by
  decide

example :
    let p : OracleComp smallDepth3Sched.seedDrawSpec (Option Unit) := pure none
    let q : OracleComp smallDepth3Sched.seedDrawSpec Unit := pure ()
    let fp : Unit → OracleComp smallDepth3Sched.seedDrawSpec (Option Bool) :=
      fun _ => pure (some true)
    let fq : Unit → OracleComp smallDepth3Sched.seedDrawSpec Bool := fun _ => pure false
    ¬ OracleComp.DomPartial smallDepth3Sched.seedDrawLaw (fun _ => 1)
        smallDepth3Sched.seedDrawLaw (fun _ => 1) 1 (fp ()) (fq ()) ∧
      OracleComp.DomPartial smallDepth3Sched.seedDrawLaw (fun _ => 1)
        smallDepth3Sched.seedDrawLaw (fun _ => 1) 1
        (p >>= fun o => o.elim (pure none) fp) (q >>= fq) := by
  intro p q fp fq
  have hpq : OracleComp.DomPartial smallDepth3Sched.seedDrawLaw (fun _ => 1)
      smallDepth3Sched.seedDrawLaw (fun _ => 1) 1 p q :=
    ⟨fun _ => by simp [p], by simp [p]⟩
  refine ⟨fun h => ?_, hpq.bind_elim fun _ ha => False.elim (by simp [p] at ha)⟩
  have hle := h.eval_some_le true
  simp [fp, fq] at hle

private theorem one_lt_depth : 1 < canonP.depth :=
  Nat.lt_of_lt_of_le (by decide) canonP.two_le_depth

private theorem exists_some_of_evalWith_none_lt_one
    (p : OracleComp canonP.seedDrawSpec (Option canonP.SeedAssignment))
    (hnone : OracleComp.evalWith canonP.seedDrawLaw p none < 1) :
    ∃ s : canonP.SeedAssignment, some s ∈ p.support := by
  obtain ⟨s, hne⟩ := PMF.exists_some_ne_zero_of_none_lt_one _ hnone
  exact ⟨s, OracleComp.mem_support_of_mem_support_evalWith ((PMF.mem_support_iff _ _).mpr hne)⟩

private theorem two_le_numNodes_one : 2 ≤ canonP.numNodes 1 := by
  rw [canonP.numNodes_succ 0, canonP.numNodes_zero, one_mul]
  dsimp only [TreeSchedule.branchFactor]
  simpa using Nat.pow_le_pow_right Nat.two_pos (canonP.branchBits_pos 0 zero_lt_depth)

private def rootNode0 : Fin (canonP.numNodes 0) := ⟨0, canonP.numNodes_pos 0⟩

private def level1Node0 : Fin (canonP.numNodes 1) :=
  ⟨0, Nat.lt_of_lt_of_le (by decide) two_le_numNodes_one⟩

private def level1Node1 : Fin (canonP.numNodes 1) :=
  ⟨1, Nat.lt_of_lt_of_le (by decide) two_le_numNodes_one⟩

private theorem not_inSubtree_level1Node1 : ¬ canonP.InSubtree 1 level1Node0 1 level1Node1 := by
  rintro ⟨_, hanc⟩
  rw [canonP.ancestorAt_refl] at hanc
  have hv := congrArg Fin.val hanc
  simp [level1Node0, level1Node1] at hv

private theorem cap_lt_routerRightUniv_zero : canonP.cap < canonP.routerRightUniv 0 := by
  have hsq : canonP.cap ^ 2 ≤ canonP.univ := by
    rw [canonicalSchedule_cap sublinearRegime, canonicalSchedule_univ sublinearRegime]
    simpa using sublinearRegime.univ_lower
  have h2b0 : 2 ^ canonP.branchBits 0 ≤ canonP.cap :=
    ((Nat.le_mul_of_pos_right _ (canonP.nFloor_pos 1 one_le_depth)).trans
      (canonP.nFloor_step_le 0 zero_lt_depth)).trans_eq canonP.nFloor_zero
  have hBT : canonP.univ + canonP.cap ≤ 2 ^ canonP.branchBits 0 * canonP.routerRightUniv 0 := by
    have hu := canonP.univ_le_padded
    dsimp only [TreeSchedule.paddedUniv, TreeSchedule.branchFactor,
      TreeSchedule.routerRightUniv] at hu ⊢
    rw [ite_eq_left rfl, ← Nat.mul_assoc]
    exact hu
  have h2cap := canonP.two_le_cap
  have hmul : 2 ^ canonP.branchBits 0 * canonP.cap <
      2 ^ canonP.branchBits 0 * canonP.routerRightUniv 0 :=
    calc 2 ^ canonP.branchBits 0 * canonP.cap ≤ canonP.cap * canonP.cap :=
          Nat.mul_le_mul_right _ h2b0
      _ = canonP.cap ^ 2 := (sq _).symm
      _ < canonP.univ + canonP.cap := by omega
      _ ≤ 2 ^ canonP.branchBits 0 * canonP.routerRightUniv 0 := hBT
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem nHigh_one_lt_cap : canonP.nHigh 1 < canonP.cap := by
  have h2bf : 2 ≤ canonP.branchFactor 0 := by
    simpa [TreeSchedule.branchFactor] using
      Nat.pow_le_pow_right Nat.two_pos (canonP.branchBits_pos 0 zero_lt_depth)
  have h2n1 : 2 * canonP.nFloor 1 ≤ canonP.cap := by
    rw [← canonP.nFloor_zero]
    exact (Nat.mul_le_mul_right _ h2bf).trans (canonP.nFloor_step_le 0 zero_lt_depth)
  have h2d : 2 * canonP.delta 1 ≤ canonP.nFloor 1 :=
    sublinearConcentrationReady.two_mul_delta_le_nFloor 1 le_rfl one_le_depth
  have h6 : 6 ≤ canonP.nFloor 1 := sublinearConcentrationReady.six_le_nFloor 1 one_le_depth
  dsimp only [TreeSchedule.nHigh]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  omega

private theorem exists_failing_root_witness :
    ∃ (S' : Finset (Fin canonP.paddedUniv)) (badSeeds : canonP.SeedAssignment),
      (canonP.nLow 0 ≤ #S' ∧ #S' ≤ canonP.nHigh 0) ∧
      ¬ canonP.IsGoodNodeSeed 0 (badSeeds.seed 0 (Nat.zero_le _) rootNode0)
        (badSeeds.primSetAt S' 0 (Nat.zero_le _) rootNode0) := by
  let r₀ : canonP.RouterSeed 0 := default
  let base0 : canonP.SeedAssignment := ⟨fun j _ _ => match j with | 0 => .top r₀ | _ + 1 => default⟩
  let e0 : Fin canonP.paddedUniv ≃ canonP.PrimId 0 :=
    canonP.paddedToPrimZeroEquiv.trans
      { toFun := Prod.snd
        invFun := fun y => (rootNode0, y)
        left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
  let e := e0.trans (FeistelPerm.feistelPairEquiv (canonP.routerRound 0 r₀))
  let b0 : Fin (2 ^ canonP.branchBits 0) := ⟨0, Nat.two_pow_pos _⟩
  let g : Fin canonP.cap → Fin canonP.paddedUniv :=
    fun i => e.symm (b0, ⟨i.val, i.isLt.trans cap_lt_routerRightUniv_zero⟩)
  have hg_inj : Function.Injective g := fun _ _ h =>
    Fin.ext (congrArg (fun p => p.2.val) (e.symm.injective h))
  let S' : Finset (Fin canonP.paddedUniv) := Finset.univ.image g
  have hcardS' : #S' = canonP.cap := by
    rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin]
  have hS' : canonP.nLow 0 ≤ #S' ∧ #S' ≤ canonP.nHigh 0 := by
    dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
    rw [hcardS']
    exact ⟨Nat.sub_le _ _, le_rfl⟩
  refine ⟨S', base0, hS', fun hgood => ?_⟩
  have hle := (hgood b0).2
  have hload : FeistelPerm.bucketLoad (canonP.routerRound 0 r₀)
      (base0.primSetAt S' 0 (Nat.zero_le _) rootNode0) b0 = canonP.cap := by
    have hprim : base0.primSetAt S' 0 (Nat.zero_le _) rootNode0 = S'.image e0 := by
      rw [TreeSchedule.SeedAssignment.primSetAt, base0.activeAt_zero]
      exact image_congr fun x _ => congrArg Prod.snd (base0.primCoordAt_zero x)
    rw [FeistelPerm.bucketLoad, hprim, filter_eq_self.mpr,
      card_image_of_injective _ e0.injective, hcardS']
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact congrArg Prod.fst (e.apply_symm_apply _)
  have := nHigh_one_lt_cap
  omega

private theorem branchBits_one_le_idBits_one : canonP.branchBits 1 ≤ canonP.idBits 1 := by
  have := canonP.idBits_step_le 1 le_rfl one_lt_depth
  omega

private theorem nHigh_one_le_routerRight_one :
    canonP.nHigh 1 ≤ 2 ^ (canonP.idBits 1 - canonP.branchBits 1) := by
  have h6 : 6 ≤ canonP.nFloor 1 := sublinearConcentrationReady.six_le_nFloor 1 one_le_depth
  have hid := sublinearConcentrationReady.id_collision_bound 1 le_rfl one_le_depth
  have hB1 : 2 ^ canonP.branchBits 1 ≤ canonP.nHigh 1 :=
    ((Nat.le_mul_of_pos_right _ (canonP.nFloor_pos 2 canonP.two_le_depth)).trans
      (canonP.nFloor_step_le 1 one_lt_depth)).trans
      ((Nat.le_add_right _ _).trans_eq canonP.nHigh_one.symm)
  have hsq : 4 * (2 ^ canonP.branchBits 1 * canonP.nHigh 1) ≤
      4 * (2 ^ canonP.branchBits 1 * 2 ^ (canonP.idBits 1 - canonP.branchBits 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le branchBits_one_le_idBits_one]
    have h4_le_nF2 : 4 ≤ canonP.nFloor 1 ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega : 2 ≤ canonP.nFloor 1) (by omega : 2 ≤ canonP.nFloor 1)
    calc 4 * (2 ^ canonP.branchBits 1 * canonP.nHigh 1)
        ≤ 4 * canonP.nHigh 1 ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hB1)
      _ ≤ canonP.nHigh 1 ^ 2 * canonP.nFloor 1 ^ 2 := by
          rw [Nat.mul_comm 4]
          exact Nat.mul_le_mul_left _ h4_le_nF2
      _ ≤ 4 * 2 ^ canonP.idBits 1 := hid
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left hsq (by decide : 0 < 4)) (Nat.two_pow_pos _)

private theorem one_le_nLow_two : 1 ≤ canonP.nLow 2 := by
  have h6 : 6 ≤ canonP.nFloor 2 :=
    sublinearConcentrationReady.six_le_nFloor 2 canonP.two_le_depth
  have hd : 2 * canonP.delta 2 ≤ canonP.nFloor 2 :=
    sublinearConcentrationReady.two_mul_delta_le_nFloor 2 (by decide) canonP.two_le_depth
  simp only [TreeSchedule.nLow, OfNat.ofNat_ne_zero, ↓reduceIte]
  omega

private theorem exists_level1_rekeyed_set (seeds₀ : canonP.SeedAssignment)
    (hgood₀ : seeds₀.AllGoodSeeds rootSetHi) :
    let r₁ : canonP.RouterSeed 1 := default
    let b0 : Fin (2 ^ canonP.branchBits 1) := ⟨0, Nat.two_pow_pos _⟩
    ∃ S' : Finset (Fin canonP.paddedUniv),
      #S' = #rootSetHi ∧
      #(seeds₀.activeAt S' 1 one_le_depth level1Node0) =
        #(seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0) ∧
      (∀ x, (x ∈ S' ↔ x ∈ rootSetHi) ∨ seeds₀.nodeAt 1 one_le_depth x = level1Node0) ∧
      ∀ x ∈ seeds₀.activeAt S' 1 one_le_depth level1Node0,
        FeistelPerm.feistelHead (canonP.routerRound 1 r₁)
          (FeistelPerm.bitDomainEquiv branchBits_one_le_idBits_one
            (seeds₀.idAt 1 le_rfl one_le_depth x)) = b0 := by
  intro r₁ b0
  let m := #(seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0)
  have hm_le : m ≤ 2 ^ (canonP.idBits 1 - canonP.branchBits 1) :=
    (seeds₀.load_bounds_of_allGoodSeeds hgood₀ one_le_depth level1Node0).2.trans
      nHigh_one_le_routerRight_one
  let e1 := (FeistelPerm.bitDomainEquiv branchBits_one_le_idBits_one).trans
    (FeistelPerm.feistelPairEquiv (canonP.routerRound 1 r₁))
  let emb : Fin m → Fin canonP.paddedUniv := fun i =>
    seeds₀.levelOneCoordEquiv.symm
      ⟨level1Node0, e1.symm (b0, ⟨i.val, i.isLt.trans_le hm_le⟩), ⟨0, canonP.quotOne_pos⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h => by
    have h1 := congrArg (fun p => (e1 p.id).2.val) (seeds₀.levelOneCoordEquiv.symm.injective h)
    simp only [Equiv.apply_symm_apply] at h1
    exact Fin.ext h1
  let A_u0 : Finset (Fin canonP.paddedUniv) := Finset.univ.image emb
  have hA_node : ∀ x ∈ A_u0, seeds₀.nodeAt 1 one_le_depth x = level1Node0 := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [← seeds₀.levelCoordEquiv_node le_rfl one_le_depth,
      TreeSchedule.SeedAssignment.levelCoordEquiv_one]
    simp [emb]
  let S' := (rootSetHi \ seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0) ∪ A_u0
  have hdisj : Disjoint (rootSetHi \ seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0) A_u0 :=
    Finset.disjoint_left.mpr fun x hxs hxA =>
      (mem_sdiff.mp hxs).2 (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
        ⟨(mem_sdiff.mp hxs).1, hA_node x hxA⟩)
  have hA_card : #A_u0 = m := by
    rw [card_image_of_injective _ hemb_inj, card_univ, Fintype.card_fin]
  have hact0 : seeds₀.activeAt S' 1 one_le_depth level1Node0 = A_u0 := by
    ext x
    simp only [S', TreeSchedule.SeedAssignment.mem_activeAt_iff, mem_union, mem_sdiff]
    exact ⟨fun ⟨hx, hn⟩ => hx.elim (fun h => absurd ⟨h.1, hn⟩ h.2) id,
      fun hx => ⟨Or.inr hx, hA_node x hx⟩⟩
  refine ⟨S', ?_, by rw [hact0, hA_card], fun x => ?_, fun x hx => ?_⟩
  · have hsub : seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0 ⊆ rootSetHi :=
      fun _ hx => (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1
    rw [card_union_of_disjoint hdisj, hA_card, card_sdiff_add_card_eq_card hsub]
  · by_cases hn : seeds₀.nodeAt 1 one_le_depth x = level1Node0
    · exact Or.inr hn
    · refine Or.inl ⟨fun hx => ?_, fun hx => mem_union_left _
        (mem_sdiff.mpr ⟨hx, fun hm => hn (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hm).2⟩)⟩
      rcases mem_union.mp hx with hs | hA
      · exact (mem_sdiff.mp hs).1
      · exact absurd (hA_node x hA) hn
  · rw [hact0] at hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simp only [emb, TreeSchedule.SeedAssignment.idAt,
      TreeSchedule.SeedAssignment.levelCoordEquiv_one, Equiv.apply_symm_apply]
    exact congrArg Prod.fst (e1.apply_symm_apply (b0, ⟨i.val, i.isLt.trans_le hm_le⟩))

private theorem root_good_of_level1_rekey {seeds₀ : canonP.SeedAssignment}
    (hgood₀ : seeds₀.AllGoodSeeds rootSetHi) {S' : Finset (Fin canonP.paddedUniv)}
    (hcard0 : #(seeds₀.activeAt S' 1 one_le_depth level1Node0) =
      #(seeds₀.activeAt rootSetHi 1 one_le_depth level1Node0))
    (hdiff : ∀ x, (x ∈ S' ↔ x ∈ rootSetHi) ∨ seeds₀.nodeAt 1 one_le_depth x = level1Node0) :
    canonP.IsGoodNodeSeed 0 (seeds₀.seed 0 (Nat.zero_le _) rootNode0)
      (seeds₀.primSetAt S' 0 (Nat.zero_le _) rootNode0) := by
  rcases hs0 : seeds₀.seed 0 (Nat.zero_le _) rootNode0 with ⟨r₀⟩
  have hg0 := hgood₀.2 0 (Nat.zero_le _) rootNode0
  rw [hs0] at hg0
  intro b
  let u₁ := canonP.childNodeEquiv 0 (rootNode0, b)
  have hpar : canonP.parentNode 0 u₁ = rootNode0 := canonP.parentNode_childNodeEquiv 0 rootNode0 b
  have hbr : canonP.childBranch 0 u₁ = b := canonP.childBranch_childNodeEquiv 0 rootNode0 b
  have hs0' : seeds₀.seed 0 (Nat.zero_le _) (canonP.parentNode 0 u₁) = .top r₀ := hpar ▸ hs0
  have hc1 := seeds₀.card_activeAt_one_eq_bucketLoad S' u₁ hs0'
  have hc2 := seeds₀.card_activeAt_one_eq_bucketLoad rootSetHi u₁ hs0'
  rw [hpar, hbr] at hc1 hc2
  rw [← hc1]
  have hcard_eq : #(seeds₀.activeAt S' 1 one_le_depth u₁) =
      #(seeds₀.activeAt rootSetHi 1 one_le_depth u₁) := by
    by_cases hv : u₁ = level1Node0
    · exact hv ▸ hcard0
    · have hnot : ¬ canonP.InSubtree 1 level1Node0 1 u₁ := fun ⟨_, ha⟩ =>
        hv (by simpa only [canonP.ancestorAt_refl] using ha)
      rw [seeds₀.activeAt_eq_of_off_subtree_diff one_le_depth hdiff one_le_depth u₁ hnot
        fun hlt => absurd hlt (Nat.lt_irrefl 1)]
  rw [hcard_eq, hc2]
  exact hg0 b

private theorem exists_level1_failing_witness :
    ∃ (S' : Finset (Fin canonP.paddedUniv)) (badSeeds : canonP.SeedAssignment),
      (canonP.nLow 0 ≤ #S' ∧ #S' ≤ canonP.nHigh 0) ∧
      ¬ canonP.IsGoodNodeSeed 1 (badSeeds.seed 1 one_le_depth level1Node0)
        (badSeeds.primSetAt S' 1 one_le_depth level1Node0) ∧
      ∀ (j : ℕ) (hj : j ≤ canonP.depth) (v : Fin (canonP.numNodes j)),
        ¬ canonP.InSubtree 1 level1Node0 j v →
          canonP.IsGoodNodeSeed j (badSeeds.seed j hj v) (badSeeds.primSetAt S' j hj v) := by
  obtain ⟨seeds₀, hgood₀⟩ := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    rootBounds_rootSetHi
  obtain ⟨S', hcardS', hcard0, hdiff, hhead0⟩ := exists_level1_rekeyed_set seeds₀ hgood₀
  let r₁ : canonP.RouterSeed 1 := default
  let idSeed1 := canonP.idSeedOfNodeSeed (seeds₀.seed 1 one_le_depth level1Node0)
  let badSeed1 : canonP.NodeSeed 1 := .inner one_lt_depth idSeed1 r₁
  let badSeeds : canonP.SeedAssignment :=
    ⟨fun j hj v => if h : j = 1 then
      if Eq.ndrec (motive := fun k => Fin (canonP.numNodes k)) v h = level1Node0 then
        Eq.ndrec (motive := fun k => canonP.NodeSeed k) badSeed1 h.symm
      else seeds₀.seed j hj v
      else seeds₀.seed j hj v⟩
  have hbad_eq_off (j : ℕ) (hj : j ≤ canonP.depth) (v : Fin (canonP.numNodes j))
      (hnot : ¬ canonP.InSubtree 1 level1Node0 j v) :
      badSeeds.seed j hj v = seeds₀.seed j hj v := by
    dsimp only [badSeeds]
    split_ifs with h1 hv
    · subst h1
      exact absurd (hv ▸ canonP.inSubtree_refl level1Node0) hnot
    · rfl
    · rfl
  refine ⟨S', badSeeds, hcardS'.symm ▸ rootBounds_rootSetHi, ?_, fun j hj v hnot => ?_⟩
  · have hseed1 : badSeeds.seed 1 one_le_depth level1Node0 = badSeed1 := by simp [badSeeds]
    have hprim1 : badSeeds.primSetAt S' 1 one_le_depth level1Node0 =
        seeds₀.primSetAt S' 1 one_le_depth level1Node0 :=
      TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S' one_le_depth level1Node0
        fun j hj => hbad_eq_off j _ _ fun ⟨h, _⟩ => by omega
    rw [hseed1, hprim1]
    intro ⟨_, hbuckets⟩
    let b1 : Fin (2 ^ canonP.branchBits 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right Nat.two_pos (canonP.branchBits_pos 1 one_lt_depth))⟩
    have hzero : FeistelPerm.bucketLoad (canonP.routerRound 1 r₁)
        (((seeds₀.primSetAt S' 1 one_le_depth level1Node0).image
          (FeistelPerm.idCompressorHead (canonP.idBits 1) (canonP.idCompRightUniv 1) idSeed1)).map
          (FeistelPerm.bitDomainEquiv branchBits_one_le_idBits_one).toEmbedding) b1 = 0 := by
      rw [FeistelPerm.bucketLoad, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy heq
      obtain ⟨_, hid_mem, rfl⟩ := mem_map.mp hy
      obtain ⟨_, hp, rfl⟩ := mem_image.mp hid_mem
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      have hid_eq := seeds₀.idAt_succ_eq_idCompressorHead one_le_depth x
      rw [(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2] at hid_eq
      have hfh := hhead0 x hx
      rw [hid_eq] at hfh
      exact Nat.zero_ne_one (congrArg Fin.val (hfh.symm.trans heq))
    have hb1 : canonP.nLow 2 ≤ 0 := hzero ▸ (hbuckets b1).1
    have := one_le_nLow_two
    omega
  · rw [hbad_eq_off j hj v hnot, TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S' hj v
      fun i hi => hbad_eq_off i (hi.le.trans hj) _
        (canonP.not_inSubtree_ancestor_of_not_inSubtree hi.le hnot)]
    cases j with
    | zero =>
      rw [Subsingleton.elim v rootNode0]
      exact root_good_of_level1_rekey hgood₀ hcard0 hdiff
    | succ k =>
      have hact := seeds₀.activeAt_eq_of_off_subtree_diff one_le_depth hdiff hj v hnot
        fun hlt => absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le k)))
      simpa only [TreeSchedule.SeedAssignment.primSetAt, hact] using hgood₀.2 (k + 1) hj v

example :
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    canonP.execInitSeeds 0 rootSetHi = pure none ∧
    OracleComp.evalWith canonP.seedDrawLaw (canonP.execInitSeeds 0 rootSetHi) none = 1 ∧
    OracleComp.expectedCost canonP.seedDrawLaw (fun _ => 1) (canonP.execInitSeeds 0 rootSetHi) = 0 ∧
    OracleComp.evalWith canonP.seedDrawLaw (canonP.execInitSeeds fuel rootSetHi) none < 1 ∧
    (∃ s, some s ∈ (canonP.execInitSeeds fuel rootSetHi).support ∧ s.AllGoodSeeds rootSetHi) ∧
    OracleComp.QueriesSatisfy (fun j => j ≤ canonP.depth) (canonP.execInitSeeds fuel rootSetHi) ∧
    OracleComp.DomPartial canonP.seedDrawLaw (fun _ => 1)
      (canonP.goodSeedLaw sublinearConcentrationReady) (fun _ => 1) 2
      (canonP.execInitSeeds fuel rootSetHi)
      (TreeSchedule.TruncSeeds.toFull <$>
        canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) := by
  intro fuel
  have hnone :
      OracleComp.evalWith canonP.seedDrawLaw (canonP.execInitSeeds fuel rootSetHi) none < 1 :=
    (TreeSchedule.evalWith_execInitSeeds_none_le sublinearConcentrationReady fuel
      rootBounds_rootSetHi).trans_lt (mul_inv_two_pow_lt_one _)
  obtain ⟨s, hs⟩ := exists_some_of_evalWith_none_lt_one _ hnone
  refine ⟨canonP.execInitSeeds_fuel_zero rootSetHi, by rw [canonP.execInitSeeds_fuel_zero]; simp,
    by rw [canonP.execInitSeeds_fuel_zero]; simp, hnone,
    ⟨s, hs, TreeSchedule.mem_support_execInitSeeds rootBounds_rootSetHi hs⟩,
    canonP.queriesSatisfy_execInitSeeds fuel rootSetHi,
    TreeSchedule.domPartial_execInitSeeds sublinearConcentrationReady fuel (fun _ => 1)
      rootBounds_rootSetHi⟩

example :
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    let uOut : Fin (canonP.numNodes (canonP.depth + 1)) := ⟨0, canonP.numNodes_pos _⟩
    ∃ base : canonP.SeedAssignment,
      canonP.execRehashSubtreeSeeds fuel rootSetHi (canonP.depth + 1) uOut base = pure none ∧
      canonP.execRehashSubtreeSeeds 0 rootSetHi 1 level1Node0 base = pure none ∧
      OracleComp.evalWith canonP.seedDrawLaw
        (canonP.execRehashSubtreeSeeds 0 rootSetHi 1 level1Node0 base) none = 1 ∧
      OracleComp.expectedCost canonP.seedDrawLaw (fun _ => 1)
        (canonP.execRehashSubtreeSeeds 0 rootSetHi 1 level1Node0 base) = 0 ∧
      OracleComp.evalWith canonP.seedDrawLaw
        (canonP.execRehashSubtreeSeeds fuel rootSetHi 1 level1Node0 base) none < 1 ∧
      OracleComp.QueriesSatisfy (fun j => 1 ≤ j ∧ j ≤ canonP.depth)
        (canonP.execRehashSubtreeSeeds fuel rootSetHi 1 level1Node0 base) ∧
      ∃ s', some s' ∈
          (canonP.execRehashSubtreeSeeds fuel rootSetHi 1 level1Node0 base).support ∧
        s'.AllGoodSeeds rootSetHi ∧
        s'.seed 0 (Nat.zero_le _) rootNode0 = base.seed 0 (Nat.zero_le _) rootNode0 ∧
        s'.seed 1 one_le_depth level1Node1 = base.seed 1 one_le_depth level1Node1 := by
  intro fuel uOut
  obtain ⟨base, hbase⟩ := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    rootBounds_rootSetHi
  have hout := canonP.execRehashSubtreeSeeds_of_depth_lt fuel rootSetHi
    (Nat.lt_succ_self canonP.depth) uOut base
  have hfz := canonP.execRehashSubtreeSeeds_fuel_zero rootSetHi 1 level1Node0 base
  have hnone : OracleComp.evalWith canonP.seedDrawLaw
      (canonP.execRehashSubtreeSeeds fuel rootSetHi 1 level1Node0 base) none < 1 :=
    (TreeSchedule.evalWith_execRehashSubtreeSeeds_none_le sublinearConcentrationReady fuel
      rootBounds_rootSetHi one_le_depth fun j hj =>
        hbase.2 j (hj.le.trans one_le_depth) _).trans_lt (mul_inv_two_pow_lt_one _)
  obtain ⟨s', hs'⟩ := exists_some_of_evalWith_none_lt_one _ hnone
  obtain ⟨hgood, hloc⟩ := TreeSchedule.mem_support_execRehashSubtreeSeeds rootBounds_rootSetHi
    (fun j hj w _ => hbase.2 j hj w) hs'
  exact ⟨base, hout, hfz, by rw [hfz]; simp, by rw [hfz]; simp, hnone,
    canonP.queriesSatisfy_execRehashSubtreeSeeds fuel rootSetHi 1 level1Node0 base,
    ⟨s', hs', hgood, hloc 0 (Nat.zero_le _) rootNode0 fun ⟨h, _⟩ => by omega,
      hloc 1 one_le_depth level1Node1 not_inSubtree_level1Node1⟩⟩

example :
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    ∃ (S' : Finset (Fin canonP.paddedUniv)) (badSeeds : canonP.SeedAssignment),
      ¬ canonP.IsGoodNodeSeed 0 (badSeeds.seed 0 (Nat.zero_le _) rootNode0)
        (badSeeds.primSetAt S' 0 (Nat.zero_le _) rootNode0) ∧
      OracleComp.DomPartial canonP.seedDrawLaw (fun j => if j = 1 then 1 else 0)
        (canonP.goodSeedLaw sublinearConcentrationReady) (fun q => if q.lvl = 1 then 1 else 0) 2
        (canonP.execRehashSubtreeSeeds fuel S' 0 rootNode0 badSeeds)
        ((fun res => res.seeds.toFull) <$>
          canonP.stepIdealTrunc (canonP.depth + 1) le_rfl S'
            (canonP.truncOfSeeds (canonP.depth + 1) badSeeds)) := by
  intro fuel
  obtain ⟨S', badSeeds, hS', hbad⟩ := exists_failing_root_witness
  exact ⟨S', badSeeds, hbad,
    TreeSchedule.domPartial_execRehashSubtreeSeeds_stepIdealTrunc sublinearConcentrationReady fuel
      (fun j => if j = 1 then 1 else 0) hS' (Nat.zero_le _) hbad
      fun _ _ _ h => False.elim (h ⟨Nat.zero_le _, Subsingleton.elim _ _⟩)⟩

example :
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    ∃ (S' : Finset (Fin canonP.paddedUniv)) (badSeeds : canonP.SeedAssignment),
      ¬ canonP.IsGoodNodeSeed 1 (badSeeds.seed 1 one_le_depth level1Node0)
        (badSeeds.primSetAt S' 1 one_le_depth level1Node0) ∧
      canonP.IsGoodNodeSeed 0 (badSeeds.seed 0 (Nat.zero_le _) rootNode0)
        (badSeeds.primSetAt S' 0 (Nat.zero_le _) rootNode0) ∧
      canonP.IsGoodNodeSeed 1 (badSeeds.seed 1 one_le_depth level1Node1)
        (badSeeds.primSetAt S' 1 one_le_depth level1Node1) ∧
      OracleComp.DomPartial canonP.seedDrawLaw (fun j => if j = 1 then 1 else 0)
        (canonP.goodSeedLaw sublinearConcentrationReady) (fun q => if q.lvl = 1 then 1 else 0) 2
        (canonP.execRehashSubtreeSeeds fuel S' 1 level1Node0 badSeeds)
        ((fun res => res.seeds.toFull) <$>
          canonP.stepIdealTrunc (canonP.depth + 1) le_rfl S'
            (canonP.truncOfSeeds (canonP.depth + 1) badSeeds)) ∧
      ∃ res ∈ (canonP.stepIdealTrunc 2 (Nat.succ_le_succ one_le_depth) S'
          (canonP.truncOfSeeds 2 badSeeds)).support,
        TreeSchedule.GoodTrunc 2 S' res.seeds ∧
        res.rehashed (by decide) level1Node0 = true ∧
        res.rehashed (by decide) level1Node1 = false ∧
        res.seeds.seed 0 (by decide) (Nat.zero_le _) rootNode0 =
          badSeeds.seed 0 (Nat.zero_le _) rootNode0 ∧
        res.seeds.seed 1 (by decide) one_le_depth level1Node1 =
          badSeeds.seed 1 one_le_depth level1Node1 := by
  intro fuel
  obtain ⟨S', badSeeds, hS', hbad, hoff⟩ := exists_level1_failing_witness
  have hg0 := hoff 0 (Nat.zero_le _) rootNode0 fun ⟨h, _⟩ => by omega
  have hg11 := hoff 1 one_le_depth level1Node1 not_inSubtree_level1Node1
  let ts2 := canonP.truncOfSeeds 2 badSeeds
  obtain ⟨res, hres_ev⟩ := (OracleComp.evalWith (canonP.goodSeedLaw sublinearConcentrationReady)
    (canonP.stepIdealTrunc 2 (Nat.succ_le_succ one_le_depth) S' ts2)).support_nonempty
  have hres := OracleComp.mem_support_of_mem_support_evalWith hres_ev
  obtain ⟨hg2, hfix2⟩ := TreeSchedule.mem_support_stepIdealTrunc 2
    (Nat.succ_le_succ one_le_depth) S' hS' ts2 hres
  have hmask := TreeSchedule.stepIdealTrunc_rehashed_eq one_le_depth hbad hoff 2
    (Nat.succ_le_succ one_le_depth) ts2 (fun _ _ _ _ => rfl) hres (by decide)
  have hm0 : res.rehashed (by decide) level1Node0 = true := by
    rw [hmask level1Node0]
    exact decide_eq_true_iff.mpr (canonP.inSubtree_refl level1Node0)
  have hm1 : res.rehashed (by decide) level1Node1 = false := by
    rw [hmask level1Node1]
    exact decide_eq_false_iff_not.mpr not_inSubtree_level1Node1
  refine ⟨S', badSeeds, hbad, hg0, hg11,
    TreeSchedule.domPartial_execRehashSubtreeSeeds_stepIdealTrunc sublinearConcentrationReady fuel
      (fun j => if j = 1 then 1 else 0) hS' one_le_depth hbad hoff,
    res, hres, hg2, hm0, hm1, ?_, ?_⟩
  · simpa only [ts2, TreeSchedule.truncOfSeeds,
      Subsingleton.elim (canonP.ancestorAt (Nat.zero_le 1) level1Node1) rootNode0] using
      hfix2 (by decide) level1Node1 hm1 0 (Nat.zero_le 1)
  · simpa only [ts2, TreeSchedule.truncOfSeeds, canonP.ancestorAt_refl] using
      hfix2 (by decide) level1Node1 hm1 1 le_rfl

end CslibFrontierTests.DataStructure.SubconstantSeedTruncExec
