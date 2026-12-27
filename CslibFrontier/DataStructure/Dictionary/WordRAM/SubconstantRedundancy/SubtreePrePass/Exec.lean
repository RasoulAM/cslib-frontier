/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.DeletePrefix
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.PushDrain
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1LeafScan

/-!
# Unified Subtree Pre-Pass Execution (`SubtreePrePass.Exec`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Composes `SubtreePrePass.Prep`, `SubtreePrePass.ExecSteps`,
`SubtreePrePass.PushDrain`, `SubtreeHarvest.deletePrefixAtGenProg`, and `harvestRootGenProg` into
one deterministic (`0` `rand` calls) `Memory.Prog` `subtreePrePassGenProg` (`77`-word
`PrePassInput` to `6`-word `PrePassOut`) for `opMode ∈ {1, 2, 3}` and `1 ≤ ℓ₀ ≤ depth`. At
`ℓ₀ = 1`, `subtreePrePass_lvl1_spec` is scoped to `RootSubtreeRep` and `SharedRootPoolRep` with
arbitrary `cnts` on `[0, 2 * numNodes 1)` and no cardinality lower bound (covering
`[nLow 1 - 2 * delta 1, nHigh 1]`), pushes no root-pool slot at `opMode = 1`, and returns the
deleted key's full value in `out.delVal` at `opMode = 2`. At `2 ≤ ℓ₀ ≤ depth`,
`subtreePrePass_ge2_spec` pushes one zero-initialized root-pool slot at `opMode = 1` (keeping
`readRootCount = cntOld`, recording `⟨1, cntOld, 0, 0⟩` at `extTab[wLen]`), indexes `W_set`,
`AncWaitAt`, and `DrainedExtPrefix` over `S_pre` (not `S_new`), runs `deletePrefixAtGenProg` at
`opMode = 2` (framing `s_pre → s'` and stepping `waitEntriesOf` by `stepWaitDeleteAt`), and states
`frontier_eq` and the amortized bound (`delRc = 1044`, `pushC = 200`) outside `∃ s_pre` via
`prePassCounts` read from `s'.mem`.

## Main definitions

* `SubtreePrePass.prePassLvl1Cost`, `SubtreePrePass.prePassGe2Cost`: memory-cost bounds.
* `SubtreePrePass.subtreePrePassGenProg`, `SubtreePrePass.PrePassPre`: non-exposed unified program
  and safety domain.
* `SubtreePrePass.PrePassBufPost`: shared item-buffer, `ExtTabValid`, `Nodup`, and low-bit contract.
* `SubtreePrePass.PrePassLvl1Mode`, `SubtreePrePass.PrePassLvl1Ctx`,
  `SubtreePrePass.PrePassLvl1Post`: level-`1` mode predicate, context, and postcondition.
* `SubtreePrePass.PrePassGe2Mode`, `SubtreePrePass.PrePassGe2Ctx`,
  `SubtreePrePass.PrePassGe2PreState`, `SubtreePrePass.PrePassGe2Post`: level-`ℓ₀ ≥ 2` mode,
  context, post-prefix witness bundle, and postcondition.

## Main results

* `realizesBounded_subtreePrePass`: uniform `RealizesBounded .exact` (`work = 0`) certificate.
* `subtreePrePass_lvl1_spec`: canonical `TreeMemRep`-free `Memory.FramedTriple` at `ℓ₀ = 1`.
* `subtreePrePass_ge2_spec`: canonical `Memory.FramedTriple` at `2 ≤ ℓ₀ ≤ depth` with worst-case
  and amortized (`1044`, `200`) cost bounds and `ModifiesStore (prePassFp h ℓ₀ a.opMode u₀)`.

## Implementation notes

* **Word-fit caveat (`Fits w U`)**: as `Memory.Prog` specs, `subtreePrePass_lvl1_spec` holds under
  weak `U ≤ 2 ^ w` for `opMode = 3` and `keyTag = 2` (where
  `pL, pR < routerRightUniv 0 < U ≤ 2 ^ w`), while `subtreePrePass_ge2_spec` holds under weak
  `U ≤ 2 ^ w` for `opMode = 3` only (`PrePassGe2Mode` requires `PrePassPaddedKey` for
  `opMode ∈ {1, 2}`); strict `Fits w U` enters only via `PrePassPaddedKey` (without
  `Fits w (U + n)`). Instantiating `realizesBounded_subtreePrePass` on
  a `w`-bounded register state still requires strict `Fits w U` (because `PrePassEnv.ofLayout`
  stores `qe.univ = U` in word `0`) and `w`-fitting unused `PrePassArgs` words. Both specs require
  strict `V < 2 ^ w` (including `V = 1`, where `valLowBitsOf h = 0`).
* **Witnesses**: Section 5 gives an unconditional `private example` from
  `SubtreeHarvest.exists_canonical_desc_witness` (`U = V = 2 ^ (2 * L)`, `w = 2 * L`) and a
  conditional `private example` (not a closed non-vacuity witness) from
  `Ops.exists_validRegime_three_le_depth` at `w = 2 * L + 1` (`Fits w U`, `Fits w 2`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream DeleteOps DfsCoordSpec InnerStorageWait Layout LeafMinimap Ops
open PathCheck
open RootPool RootStorage SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace UpdateOps ValPerm
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open TreeSchedule.TreeState (DeletePreSplicePost subtree_stored_card_eq_nLow)

private abbrev exRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev exSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-! ## Section 1: Costs, Program, and `RealizesBounded` Certificate -/

/-- Worst-case memory-operation cost bound for `subtreePrePassGenProg` at `ℓ₀ = 1`. -/
@[expose] def prePassLvl1Cost (P : TreeSchedule) (op tc : ℕ) : ℕ :=
  (if op = 3 then 0 else P.depth * (maxEdgeCost P + 104)) +
    (if op = 2 then 284 + 58 * (P.depth - 2) else 0) +
    (if op = 1 then 120 + idCompressorCostBound P 1 P.cap else 0) +
    100 + harvestRootCost P tc + harvestInnerCost P 1 + harvestLeavesCost P 1 1

/-- Memory-operation cost bound for `subtreePrePassGenProg` at `2 ≤ ℓ₀ ≤ depth`, parameterized by
`delRc` (`36 * rootSlabSize + 852` worst-case, `1044` amortized) and `pushC`
(`46 * rootSlabSize + 46` worst-case, `200` amortized). -/
@[expose] def prePassGe2Cost (P : TreeSchedule) (ℓ₀ op delRc pushC : ℕ) : ℕ :=
  (if op = 2 then deletePrefixAtCost P ℓ₀ delRc else P.depth * (maxEdgeCost P + 104)) +
    (if op = 3 then 0 else 120 + idCompressorCostBound P ℓ₀ P.cap) +
    248 + (if op = 1 then pushC + 16 else 0) +
    drainWaitRootStepCost P ℓ₀ * P.waitCap ℓ₀ + harvestInnerCost P ℓ₀ + harvestLeavesCost P ℓ₀ 1

private def phase1Prog (inp : PrePassInput) : Memory.Prog PrePassPhase1Out :=
  if inp.args.opMode = 3 then
    if inp.args.lvl0 < 2 then pure ⟨inp.args.subRoot, inp.args.subRoot, 0, 0, 0, 0, 0⟩
    else do
      let u1 ← recordAncNodesProg (inp.env.qe.coordOne.sub.ns, (inp.args.lvl0, inp.args.subRoot))
      pure ⟨u1, inp.args.subRoot, 0, 0, 0, 0, 0⟩
  else if inp.args.opMode = 2 then
    if inp.args.lvl0 < 2 then prePassRouteAndRecordProg inp
    else do
      let dp ← deletePrefixAtGenProg
        ⟨inp.env.qe, inp.env.mmRep, inp.args.lvl0, inp.args.keyTag, inp.args.keyA⟩
      pure ⟨dp.rootU1, dp.subRoot, dp.mode0, dp.yId0, dp.yQ0, dp.yVal, 0⟩
  else prePassRouteAndRecordProg inp

private def Phase1Pre (w : ℕ) (inp : PrePassInput) (s : Memory.State) : Prop :=
  let a := inp.args
  2 ≤ w ∧
  (a.opMode = 3 ∧ ¬ a.lvl0 < 2 →
    RecordAncNodesPre w (inp.env.qe.coordOne.sub.ns, (a.lvl0, a.subRoot)) s) ∧
  (a.opMode = 2 ∧ ¬ a.lvl0 < 2 →
    DeletePrefixAtPre w ⟨inp.env.qe, inp.env.mmRep, a.lvl0, a.keyTag, a.keyA⟩ s) ∧
  (a.opMode ≠ 3 ∧ (a.opMode ≠ 2 ∨ a.lvl0 < 2) → PrePassRouteAndRecordPre w inp s)

private theorem realizesBounded_phase1 :
    RealizesBounded .exact phase1Prog encode encode Phase1Pre (fun _ _ => 0) := by
  realize [realizesBounded_recordAncNodes, realizesBounded_deletePrefixAtGen,
    realizesBounded_prePassRouteAndRecord]
  all_goals
    obtain ⟨hw2, hanc, hdp, hrr⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hanc (by omega) | exact hdp (by omega) | exact hrr (by omega) | wram_omega

private def phase3Prog : (PrePassInput × PrePassPhase1Out) × PrePassPhase2Out → Memory.Prog (ℕ × ℕ)
  | ((inp, p1), p2) =>
    if inp.args.lvl0 < 2 then do
      let e := inp.env
      let e2 ← harvestRootGenProg ⟨e.qe.coordOne.fe,
        prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv, p2.dec.shiftBits,
        inp.args.opMode, p1.delId1, p2.emit0⟩
      pure (e2, 0)
    else prePassPushDrainProg ((inp, p1), p2)

private def Phase3Pre (w : ℕ) :
    (PrePassInput × PrePassPhase1Out) × PrePassPhase2Out → Memory.State → Prop
  | ((inp, p1), p2), s =>
    let e := inp.env
    3 ≤ w ∧ Fits w (6 * e.qe.coordOne.sub.ns.ip.descFieldBits + 1) ∧
    (inp.args.lvl0 < 2 → HarvestRootPre w ⟨e.qe.coordOne.fe,
      prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv, p2.dec.shiftBits,
      inp.args.opMode, p1.delId1, p2.emit0⟩ s) ∧
    (¬ inp.args.lvl0 < 2 → PrePassPushDrainPre w ((inp, p1), p2) s)

private theorem realizesBounded_phase3 :
    RealizesBounded .exact phase3Prog encode encode Phase3Pre (fun _ _ => 0) := by
  realize [realizesBounded_harvestRoot, realizesBounded_prePassPushDrain]
  all_goals
    rcases d with ⟨⟨inp, p1⟩, p2⟩
    obtain ⟨hw3, hst, hrt, hpd⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first | exact hrt (by assumption) | exact hpd (by assumption) | wram_omega

/-- Non-exposed unified subtree pre-pass (`opMode ∈ {1, 2, 3}`, `1 ≤ lvl0 ≤ depth`, `0` `rand`). -/
def subtreePrePassGenProg (inp : PrePassInput) : Memory.Prog PrePassOut := do
  let p1 ← phase1Prog inp
  let p2 ← prePassPhase2Prog (inp, p1)
  let ee ← phase3Prog ((inp, p1), p2)
  let len ← prePassTailProg (((inp, p1), p2), ee.1)
  pure ⟨p1.rootU1, p1.subRoot, len, ee.2, p2.freshValLow, p2.delVal⟩

/-- Non-exposed safety domain for `subtreePrePassGenProg`. -/
def PrePassPre (w : ℕ) (inp : PrePassInput) (s : Memory.State) : Prop :=
  let p1 := exRes s (phase1Prog inp)
  let s₁ := exSt s (phase1Prog inp)
  let p2 := exRes s₁ (prePassPhase2Prog (inp, p1))
  let s₂ := exSt s₁ (prePassPhase2Prog (inp, p1))
  let q3 := phase3Prog ((inp, p1), p2)
  Phase1Pre w inp s ∧ PrePassPhase2Pre w (inp, p1) s₁ ∧ Phase3Pre w ((inp, p1), p2) s₂ ∧
  PrePassTailPre w (((inp, p1), p2), (exRes s₂ q3).1) (exSt s₂ q3)

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `subtreePrePassGenProg`. -/
theorem realizesBounded_subtreePrePass :
    RealizesBounded .exact subtreePrePassGenProg encode encode PrePassPre (fun _ _ => 0) := by
  realize [realizesBounded_phase1, realizesBounded_prePassPhase2, realizesBounded_phase3,
    realizesBounded_prePassTail]
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4

/-! ## Section 2: Shared Buffer Postcondition and Helpers -/

section Shared
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Shared emitted item-buffer postcondition of `subtreePrePassGenProg` at subtree `(ℓ₀, u₀)`. -/
structure PrePassBufPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment) (rootU1 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (count1 : ℕ)
    (S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (out : PrePassOut) (mem : ℕ → ℕ) : Prop where
  rootU1_eq : out.rootU1 = rootU1
  subRoot_eq : out.subRoot = u₀.val
  len_le : out.len ≤ workMaxSubtreeItems (canonicalSchedule h)
  fresh_lt : out.freshValLow < 2 ^ valLowBitsOf h
  ext_valid : ExtTabValid (canonicalSchedule h)
    (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val) ℓ₀ count1 out.extLen mem
  items :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val
    let lv := valLowBitsOf h
    ∃ items : List (EmittedRec P),
      items.length = out.len ∧ (items.map (·.key)).Nodup ∧ (items.map (·.code)).Nodup ∧
      (items.map (·.key)).toFinset = seeds.activeAt S_new ℓ₀ hℓ₀ u₀ ∧
      EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem items ∧
      ∀ r ∈ items, r.val = valNew r.key ∧
        ((r.code = 0 ∧ out.freshValLow = r.val.val % 2 ^ lv) ∨
          (CanonicalActiveCode P (P.idBits ℓ₀ / 4) ℓ₀ count1 out.extLen r.code ∧
            readBitsAt (canonicalTreeLayout h w base).mm.streamBase
              (decodeSlotOff dec mem r.code) lv w mem = r.val.val % 2 ^ lv))

private abbrev canonInp (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (a : PrePassArgs) : PrePassInput :=
  ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf (canonicalSchedule h)), a⟩

private abbrev rdWp (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j fld : ℕ) (m : ℕ → ℕ) : ℕ :=
  let tl := canonicalTreeLayout h w base
  readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j fld)
    (descFieldBits (canonicalSchedule h)) w m

private abbrev freshSet {P : TreeSchedule} :
    Option (Fin P.paddedUniv × Fin P.valBound) → Finset (Fin P.paddedUniv)
  | none => ∅
  | some (fx, _) => {fx}

private theorem compose_prePass {w c₁ c₂ c₃ c₄ c : ℕ} {inp : PrePassInput}
    {s₀ s₁ s₂ s₃ s₄ : Memory.State} {p1 : PrePassPhase1Out} {p2 : PrePassPhase2Out}
    {ee : ℕ × ℕ} {len : ℕ} {S₁ S₂ S₃ S₄ S : Set ℕ} {Q : PrePassOut → Memory.State → Prop}
    (hp1 : Phase1Pre w inp s₀)
    (he1 : Memory.FramedTriple w s₀ (phase1Prog inp) c₁ S₁ fun r t => r = p1 ∧ t = s₁)
    (hp2 : PrePassPhase2Pre w (inp, p1) s₁)
    (he2 : Memory.FramedTriple w s₁ (prePassPhase2Prog (inp, p1)) c₂ S₂ fun r t => r = p2 ∧ t = s₂)
    (hp3 : Phase3Pre w ((inp, p1), p2) s₂)
    (he3 : Memory.FramedTriple w s₂ (phase3Prog ((inp, p1), p2)) c₃ S₃ fun r t => r = ee ∧ t = s₃)
    (hp4 : PrePassTailPre w (((inp, p1), p2), ee.1) s₃)
    (he4 : Memory.FramedTriple w s₃ (prePassTailProg (((inp, p1), p2), ee.1)) c₄ S₄
      fun r t => r = len ∧ t = s₄)
    (hS1 : S₁ ⊆ S) (hS2 : S₂ ⊆ S) (hS3 : S₃ ⊆ S) (hS4 : S₄ ⊆ S)
    (hc : c₁ + (c₂ + (c₃ + (c₄ + 0))) ≤ c)
    (hQ : memoryCost (subtreePrePassGenProg inp) s₀ ≤
        memoryCost (phase1Prog inp) s₀ + c₂ + memoryCost (phase3Prog ((inp, p1), p2)) s₂ + c₄ →
      Q ⟨p1.rootU1, p1.subRoot, len, ee.2, p2.freshValLow, p2.delVal⟩ s₄) :
    PrePassPre w inp s₀ ∧ Memory.FramedTriple w s₀ (subtreePrePassGenProg inp) c S Q := by
  obtain ⟨_, hr1, hs1⟩ := prePass_ft_eq_info he1
  obtain ⟨m2, hr2, hs2⟩ := prePass_ft_eq_info he2
  obtain ⟨_, hr3, hs3⟩ := prePass_ft_eq_info he3
  obtain ⟨m4, _, _⟩ := prePass_ft_eq_info he4
  have hmc : memoryCost (subtreePrePassGenProg inp) s₀ ≤
      memoryCost (phase1Prog inp) s₀ + c₂ + memoryCost (phase3Prog ((inp, p1), p2)) s₂ + c₄ := by
    dsimp only [subtreePrePassGenProg]
    rw [memoryCost_bind', hr1, hs1, memoryCost_bind', hr2, hs2, memoryCost_bind', hr3, hs3,
      memoryCost_bind', memoryCost_pure]
    omega
  refine ⟨⟨hp1, ?_⟩, .mono (Q := Q) (he1.call_eq hS1 (he2.call_eq hS2 (he3.call_eq hS3
    (he4.call_eq (c₂ := 0) hS4 (.pure (hQ hmc)))))) hc fun _ _ q => q⟩
  dsimp only [exRes, exSt]
  rw [hr1, hs1, hr2, hs2, hr3, hs3]
  exact ⟨hp2, hp3, hp4⟩

private theorem fresh_props {P : TreeSchedule} (qB lv : ℕ)
    (fo : Option (Fin P.paddedUniv × Fin P.valBound)) :
    let l := prePassFreshList fo
    (l.map (·.key)).Nodup ∧ (l.map (·.code)).Nodup ∧ (l.map (·.key)).toFinset = freshSet fo ∧
    l.length ≤ 1 ∧ ∀ r ∈ l, r.code = 0 ∧ slotCodeLevel qB r.code = 0 ∧
      prePassFreshLow lv fo = r.val.val % 2 ^ lv := by
  rcases fo with _ | ⟨fx, val⟩
  · exact ⟨List.nodup_nil, List.nodup_nil, rfl, Nat.zero_le 1, fun _ h => absurd h List.not_mem_nil⟩
  · refine ⟨List.nodup_singleton _, List.nodup_singleton _, ?_, le_rfl, fun r hr => ?_⟩
    · ext y
      simp only [prePassFreshList, freshSet, List.mem_toFinset, List.map_singleton,
        List.mem_singleton, Finset.mem_singleton]
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨rfl, Nat.zero_div _, rfl⟩

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}

private theorem ra_le_fbo :
    workRadixArrOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h) :=
  match workPathBitOff_bounds h 0 0 (Nat.zero_le _) (by decide : 0 < 4) with | ⟨_, _, hr⟩ => hr

private theorem wp_eq_of_below_items {m₀ m : ℕ → ℕ}
    (hf : ∀ o wd, o + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀)
    {j fld : ℕ} (hj : j ≤ (canonicalSchedule h).depth) (hfld : fld < 4) :
    rdWp h w base j fld m = rdWp h w base j fld m₀ :=
  match workPathBitOff_bounds h w base hj hfld with
  | ⟨_, hhi, _⟩ => hf _ _ (hhi.trans (canonical_prePassWorkOrder h).radix_items)

private theorem item_below_items {e₀ e₁ : ℕ} {m₀ m : ℕ → ℕ}
    (hf : ItemWindowFrame h w base e₀ e₁ m₀ m) {o wd : ℕ}
    (hhi : o + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀ :=
  hf o wd (Or.inl (hhi.trans (Nat.le_add_right _ _)))

private theorem item_above_fbo {e₀ e₁ : ℕ} {m₀ m : ℕ → ℕ}
    (hf : ItemWindowFrame h w base e₀ e₁ m₀ m)
    (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h)) {o wd : ℕ}
    (hlo : forestBitOffOf (canonicalSchedule h) ≤ o) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀ :=
  let hib := canonical_harvestItemBounds h w base
  hf o wd (Or.inr (((hib.slot_le_bucket he₁).trans hib.bucket_le_forest).trans hlo))

private theorem del_wp_congr {seeds : (canonicalSchedule h).SeedAssignment}
    {S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv)} {op j : ℕ}
    {h1j : 1 ≤ j} {hjd : j ≤ (canonicalSchedule h).depth} {m₀ m : ℕ → ℕ}
    (hwp : ∀ fld < 4, rdWp h w base j fld m = rdWp h w base j fld m₀)
    (hd : PrePassDelSpecAt seeds S_dom delSet op h1j hjd
      (rdWp h w base j 0 m₀) (rdWp h w base j 1 m₀)) :
    PrePassDelSpecAt seeds S_dom delSet op h1j hjd
      (rdWp h w base j 0 m) (rdWp h w base j 1 m) := by
  rwa [hwp 0 (by decide), hwp 1 (by decide)]

private abbrev TailRecsOk (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ rootU1 : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₂ : List (EmittedRec (canonicalSchedule h))) (len : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∃ recs : List (EmittedRec P),
    len = acc₂.length + recs.length ∧ (recs.map (·.key)).Nodup ∧ (recs.map (·.code)).Nodup ∧
    (recs.map (·.key)).toFinset = ((seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ sl x ∧ sl x ≤ P.depth ∧ x ∉ delSet) ∧
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem (acc₂ ++ recs) ∧
    ∀ r ∈ recs, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (max 2 ℓ₀) (P.depth + 1) True valOf mem r

private theorem mk_buf_post {ℓ₀ rootU1 count1 extLen len dv : ℕ}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {S_dom S_new delSet M : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {p1 : PrePassPhase1Out} {mem : ℕ → ℕ}
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    {rMid : List (EmittedRec (canonicalSchedule h))} :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    let lv := valLowBitsOf h
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val
    let tT := (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ sl x ∧ sl x ≤ P.depth ∧ x ∉ delSet
    p1.rootU1 = rootU1 → p1.subRoot = u₀.val → len ≤ workMaxSubtreeItems P →
    prePassFreshLow lv fo < 2 ^ lv → ExtTabValid P dec ℓ₀ count1 extLen mem →
    (∀ r ∈ prePassFreshList fo, r.val = valNew r.key) → (∀ x ∈ S_dom, valNew x = valOf x) →
    Disjoint (freshSet fo) M → Disjoint (freshSet fo ∪ M) tT →
    freshSet fo ∪ M ∪ tT = seeds.activeAt S_new ℓ₀ hℓ₀ u₀ →
    (rMid.map (·.key)).Nodup → (rMid.map (·.code)).Nodup → (rMid.map (·.key)).toFinset = M →
    (∀ r ∈ rMid, slotCodeLevel qB r.code ≠ 0 ∧
      (slotCodeLevel qB r.code < max 2 ℓ₀ ∨ P.depth + 1 ≤ slotCodeLevel qB r.code) ∧
      r.val = valNew r.key ∧ CanonicalActiveCode P qB ℓ₀ count1 extLen r.code ∧
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (decodeSlotOff dec mem r.code) lv w mem = r.val.val % 2 ^ lv) →
    TailRecsOk h w base ℓ₀ rootU1 hℓ₀ seeds u₀ S_dom delSet sl valOf
      (prePassFreshList fo ++ rMid) len mem →
    len = (seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card ∧
    PrePassBufPost h w base ℓ₀ hℓ₀ seeds rootU1 u₀ count1 S_new valNew
      ⟨p1.rootU1, p1.subRoot, len, extLen, prePassFreshLow lv fo, dv⟩ mem := by
  intro P qB lv dec tT hru hsr hlen_le hflt hext hfv hov hd1 hd2 hun hnk_m hnc_m hfs_m hmid htr
  obtain ⟨rTl, hlen, hnk_t, hnc_t, hfs_t, hok, hrec_t⟩ := htr
  obtain ⟨hnk_f, hnc_f, hfs_f, _, hrec_f⟩ := fresh_props qB lv fo
  obtain ⟨hnk01, hnc01, hfs01⟩ := prePass_rec_append_ok hnk_f hnk_m hfs_f hfs_m hd1 hnc_f hnc_m
    fun r₁ h1 r₂ h2 => match hrec_f r₁ h1 with | ⟨_, hl0, _⟩ => hl0.trans_ne (hmid r₂ h2).1.symm
  obtain ⟨hnk, hnc, hfs⟩ := prePass_rec_append_ok (qB := qB) hnk01 hnk_t hfs01 hfs_t hd2 hnc01
    hnc_t fun r₁ h1 r₂ h2 => by
      obtain ⟨htl, htu⟩ := (hrec_t r₂ h2).lvl_range
      rcases List.mem_append.mp h1 with hf | hm
      · obtain ⟨_, hl0, _⟩ := hrec_f r₁ hf
        dsimp only [qB, P] at hl0 ⊢
        omega
      · obtain ⟨_, hml, _⟩ := hmid r₁ hm
        dsimp only [qB, P] at hml ⊢
        omega
  have hle : ((prePassFreshList fo ++ rMid) ++ rTl).length = len :=
    (List.length_append ..).trans hlen.symm
  refine ⟨hle.symm.trans (prePass_len_eq_card_of_nodup hnk (hfs.trans hun)), hru, hsr, hlen_le,
    hflt, hext, _, hle, hnk, hnc, hfs.trans hun, hok, fun rc hrc => ?_⟩
  rcases List.mem_append.mp hrc with h01 | ht
  · rcases List.mem_append.mp h01 with hf | hm
    · obtain ⟨hc0, _, hlow⟩ := hrec_f rc hf
      exact ⟨hfv rc hf, Or.inl ⟨hc0, hlow⟩⟩
    · obtain ⟨_, _, hv, ha, hl⟩ := hmid rc hm
      exact ⟨hv, Or.inr ⟨ha, hl⟩⟩
  · have hrm : rc.key ∈ (rTl.map (·.key)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ht)
    rw [hfs_t] at hrm
    have hk := (mem_activeAt_iff.mp (Finset.mem_filter.mp hrm).1).1
    exact ⟨(hrec_t rc ht).val_eq.trans (hov _ hk).symm, Or.inr ⟨match (hrec_t rc ht).active with
      | Or.inl ⟨_, _, hs, _⟩ => absurd hs (Nat.not_lt_zero _)
      | Or.inr (Or.inl h2) => Or.inr (Or.inl h2)
      | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inr (Or.inl h3))
      | Or.inr (Or.inr (Or.inr ⟨_, _, hi, _⟩)) => absurd hi (Nat.not_lt_zero _),
      (hrec_t rc ht).low_eq trivial⟩⟩

end Shared

/-! ## Section 3: Level-`1` Canonical Contract (Arbitrary `cnts`, No Root-Pool Push) -/

section Lvl1
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Mode predicate for `subtreePrePass_lvl1_spec` (`opMode ∈ {1, 2, 3}`), specifying `S_new`,
`valNew`, and the expected returned `delValExp`. -/
@[expose] def PrePassLvl1Mode (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) (seeds : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (delValExp : ℕ) : Prop :=
  let P := canonicalSchedule h
  let h1d := Nat.one_le_of_lt P.two_le_depth
  (a.opMode = 1 ∧ delValExp = 0 ∧ ∃ (x : Fin P.paddedUniv) (hv : a.insVal < V),
    PrePassLvl1Key h w seeds a x ∧ seeds.nodeAt 1 h1d x = u₁ ∧ x ∉ S_dom ∧
    S_new = insert x S_dom ∧
    valNew = Function.update valOf x ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩) ∨
  (a.opMode = 2 ∧ ∃ z : Fin P.paddedUniv,
    PrePassLvl1Key h w seeds a z ∧ z ∈ seeds.activeAt S_dom 1 h1d u₁ ∧
    (∀ (j : ℕ) (h1j : 1 ≤ j) (hjd : j ≤ P.depth),
      Set.InjOn (seeds.idAt j h1j hjd) (seeds.activeAt S_dom j hjd (seeds.nodeAt j hjd z))) ∧
    S_new = S_dom.erase z ∧ valNew = valOf ∧ delValExp = (valOf z).val) ∨
  (a.opMode = 3 ∧ delValExp = 0 ∧ a.subRoot = u₁.val ∧ S_new = S_dom ∧ valNew = valOf)

/-- Bundled `TreeMemRep`-free canonical context for `subtreePrePass_lvl1_spec`, scoped to a single
`RootSubtreeRep` and `SharedRootPoolRep` with arbitrary `cnts` on `[0, 2 * numNodes 1)` and no
lower bound on subtree cardinality. -/
structure PrePassLvl1Ctx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base tc delValExp : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (cnts row : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) : Prop where
  u_le : U ≤ 2 ^ w
  v_lt : V < 2 ^ w
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  wf : Memory.WellFormed w s₀
  lvl_eq : a.lvl0 = 1
  ready : SeedsAndDescReady h w base seeds s₀.mem
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  choose_rep : ChooseTabRep (canonicalTreeLayout h w base).mm
    (canonicalTreeLayout h w base).mmRep (chooseTabOffOf (canonicalSchedule h)) s₀.mem
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ tc
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w base s₀.mem)) row
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w base s₀.mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w base s₀.mem))
  tc_le_cnt : tc ≤ cnts u₁.val
  row_eq : ∀ i < tc, vals u₁.val i = row i
  root_sem : NodeStoreSem seeds S_dom sl valOf le_rfl
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
    (st.roots u₁).table.tableMeta.dom (st.roots u₁).table.query
  inner_sem : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree 1 u₁ j v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt h2j) hlt.le v
      (st.inner j h2j hlt v).table.tableMeta.dom (st.inner j h2j hlt v).table.query
  leaf_sem : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree 1 u₁ (canonicalSchedule h).depth v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl v (st.leaves v).dom ((st.leaves v).query scheme)
  sl_bounds : ∀ x ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
    1 ≤ sl x ∧ sl x ≤ (canonicalSchedule h).depth
  cap : (seeds.activeAt S_new 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card ≤
    workMaxSubtreeItems (canonicalSchedule h)
  mode : PrePassLvl1Mode h w seeds u₁ S_dom S_new valOf valNew a delValExp

/-- Postcondition of `subtreePrePass_lvl1_spec` at `ℓ₀ = 1` (no root-pool push or pop). -/
structure PrePassLvl1Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base tc delValExp : ℕ) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) (out : PrePassOut) (s' : Memory.State) : Prop where
  frontier_eq : s'.frontier = s₀.frontier
  wf : Memory.WellFormed w s'
  ready : SeedsAndDescReady h w base seeds s'.mem
  bit_frame : PrePassBitFrame h w base 1 a.opMode u₁ s₀.mem s'.mem
  core_frame : ∀ fr ≤ s₀.frontier, ModifiesStore (prePassFp h 1 a.opMode u₁)
    ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
    ((coreLayout h w base).get (ofMemStore w fr s'.mem))
  extLen_eq : out.extLen = 0
  delVal_eq : out.delVal = delValExp
  buf : PrePassBufPost h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
    seeds u₁.val u₁ tc S_new valNew out s'.mem
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w base s'.mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w base s'.mem))
  root_count_eq : readRootCount (canonicalTreeLayout h w base).fe s'.mem u₁.val = tc
  forest_pot_eq : rootForestPot (canonicalTreeLayout h w base).fe s'.mem =
    rootForestPot (canonicalTreeLayout h w base).fe s₀.mem
  pool_pot_eq : ∀ cnts' : ℕ → ℕ,
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s'.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s₀.mem

private structure Lvl1P1Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base delValExp : ℕ) (seeds : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) (p1 : PrePassPhase1Out) (s₁ : Memory.State)
    (fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound))
    (delSet : Finset (Fin (canonicalSchedule h).paddedUniv)) : Prop where
  ru : p1.rootU1 = u₁.val
  sr : p1.subRoot = u₁.val
  fr : s₁.frontier = s₀.frontier
  wf : Memory.WellFormed w s₁
  ready : SeedsAndDescReady h w base seeds s₁.mem
  pf : PathOnlyFrame h w base s₀.mem s₁.mem
  fresh : PrePassFreshSpec seeds le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
    (if a.opMode = 1 then 120 + idCompressorCostBound (canonicalSchedule h) 1
      (canonicalSchedule h).cap else 0) p1 fo
  fresh_val : ∀ r ∈ prePassFreshList fo, r.val = valNew r.key
  old_val : ∀ x ∈ S_dom, valNew x = valOf x
  fresh_disj : Disjoint (freshSet fo) S_dom
  set_eq : freshSet fo ∪ (seeds.activeAt S_dom 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).filter (· ∉ delSet) =
    seeds.activeAt S_new 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  del1 : PrePassDelSpecAt seeds S_dom delSet a.opMode le_rfl
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁.val p1.delId1
  del_wp : ∀ (j : ℕ) (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth),
    PrePassDelSpecAt seeds S_dom delSet a.opMode h1j hjd
      (rdWp h w base j 0 s₁.mem) (rdWp h w base j 1 s₁.mem)
  probe :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let pa : ProbeDelValArgs := ⟨queryCoordOneEnvOf tl, rootPoolEnv tl.fe, workPathOffOf P,
      u₁.val, p1.delId1, rdWp h w base P.depth 0 s₁.mem, rdWp h w base P.depth 1 s₁.mem⟩
    (1 < 2 → a.opMode = 2 → ProbeDelValLvl1Pre w pa s₁ ∧
      Memory.FramedTriple w s₁ (probeDelValLvl1Prog pa)
        (if a.opMode = 2 then 284 + 58 * (P.depth - 2) else 0) ∅
        (fun r t => r = delValExp ∧ t = s₁)) ∧ (¬ (1 < 2 ∧ a.opMode = 2) → delValExp = 0)

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base tc delValExp : ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {cnts row : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {a : PrePassArgs} {s₀ : Memory.State}
  (ctx : PrePassLvl1Ctx h w base tc delValExp scheme st cnts row vals seeds u₁ S_dom S_new sl
    valOf valNew a s₀)
include ctx

private theorem lvl1_phase1_del (ho : a.opMode = 2) (z : Fin (canonicalSchedule h).paddedUniv)
    (hkey : PrePassLvl1Key h w seeds a z)
    (hzact : z ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
    (hinj : ∀ (j : ℕ) (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth),
      Set.InjOn (seeds.idAt j h1j hjd) (seeds.activeAt S_dom j hjd (seeds.nodeAt j hjd z)))
    (hSn : S_new = S_dom.erase z) (hvn : valNew = valOf) (hdv : delValExp = (valOf z).val) :
    let P := canonicalSchedule h
    let inp := canonInp h w base a
    Phase1Pre w inp s₀ ∧ ∃ p1 s₁ fo delSet,
      Memory.FramedTriple w s₀ (phase1Prog inp)
        (if a.opMode = 3 then 0 else P.depth * (maxEdgeCost P + 104)) (queryModSet h w base)
        (fun r t => r = p1 ∧ t = s₁) ∧ Memory.Modifies (queryModSet h w base) s₀ s₁ ∧
      Lvl1P1Post h w base delValExp seeds u₁ S_dom S_new valOf valNew a s₀ p1 s₁ fo delSet := by
  intro P inp
  subst hSn hvn hdv
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hlt2 : a.lvl0 < 2 := ctx.lvl_eq.trans_lt Nat.one_lt_two
  obtain ⟨hp, hft⟩ := prePassRouteAndRecord_spec ctx.u_le ctx.frontier_le ctx.wf ctx.ready
    le_rfl h1d ctx.lvl_eq z hkey
  have hpe : phase1Prog inp = prePassRouteAndRecordProg inp := by
    simp only [phase1Prog, inp, canonInp, ho, ctx.lvl_eq, Nat.reduceEqDiff, Nat.one_lt_two,
      ↓reduceIte]
  obtain ⟨p1, s₁, _, _, heq, hmod, hp1, hfr, hwf, hsd, hpath, hpf⟩ := hft.exists_eq
  rw [ite_eq_right (show a.opMode ≠ 1 by omega)] at hp1
  subst hp1
  obtain ⟨hzS, hzn⟩ := mem_activeAt_iff.mp hzact
  have hcn := congrArg Fin.val ((seeds.levelCoordEquiv_node le_rfl h1d z).trans hzn)
  have hpool₁ := prePass_pool_rep_of_bf ctx.u_le ctx.v_lt.le h1d ctx.frontier_le
    (hmod.mono prePass_qmod_sub) (PrePassBitFrame.of_path (u₀ := u₁) hpf)
    ((sharedRootPoolRep_core_iff h ctx.u_le ctx.v_lt.le le_rfl cnts vals s₀.mem).mpr ctx.pool_rep)
  obtain ⟨hpr_p, hpr_ft⟩ := probeDelValLvl1_spec
    ⟨ctx.u_le, ctx.v_lt, ctx.frontier_le.trans_eq hfr.symm, hsd.descRep, ctx.mm_rep,
      ctx.subtree_rep, hpool₁, ctx.tc_le_cnt, ctx.row_eq, hpf, hpath, ctx.root_sem,
      ctx.inner_sem, ctx.leaf_sem, hzact, ctx.sl_bounds z hzact,
      fun j h1j hlt => hinj j h1j hlt.le⟩
  obtain ⟨hwd_n, hwd_i⟩ := hpath P.depth h1d le_rfl le_rfl
  let c₁ := seeds.levelCoordEquiv 1 le_rfl h1d z
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w, fun ⟨_, hn⟩ => absurd hlt2 hn,
      fun ⟨_, hn⟩ => absurd hlt2 hn, fun _ => hp⟩,
    ⟨c₁.node.val, c₁.node.val, 0, 0, 0, 0, c₁.id.val⟩, s₁, none, {z},
    by rwa [hpe, ite_eq_right (by omega : a.opMode ≠ 3)], hmod,
    ⟨hcn, hcn, hfr, hwf, hsd, hpf, rfl, fun _ hr' => absurd hr' List.not_mem_nil, fun _ _ => rfl,
      Finset.disjoint_empty_left _, ?_,
      Or.inr ⟨ho, z, hzS, rfl, congrArg Fin.val hzn.symm, rfl, hinj 1 le_rfl h1d⟩,
      fun j h1j hjd => Or.inr ⟨ho, z, hzS, rfl, (hpath j h1j hjd hjd).1, (hpath j h1j hjd hjd).2,
        hinj j h1j hjd⟩, ⟨fun _ _ => ?_, fun hn => absurd ⟨Nat.one_lt_two, ho⟩ hn⟩⟩⟩
  · rw [seeds.activeAt_erase]
    ext y
    simp only [freshSet, Finset.empty_union, Finset.mem_filter, Finset.mem_singleton,
      Finset.mem_erase, and_comm]
  · dsimp only [rdWp]
    rw [hwd_n, hwd_i, ite_eq_left ho]
    exact ⟨hpr_p, hpr_ft⟩

private theorem lvl1_phase1_spec :
    let P := canonicalSchedule h
    let inp := canonInp h w base a
    Phase1Pre w inp s₀ ∧ ∃ p1 s₁ fo delSet,
      Memory.FramedTriple w s₀ (phase1Prog inp)
        (if a.opMode = 3 then 0 else P.depth * (maxEdgeCost P + 104)) (queryModSet h w base)
        (fun r t => r = p1 ∧ t = s₁) ∧ Memory.Modifies (queryModSet h w base) s₀ s₁ ∧
      Lvl1P1Post h w base delValExp seeds u₁ S_dom S_new valOf valNew a s₀ p1 s₁ fo delSet := by
  intro P inp
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hw2 := (canonical_preForest_ctx h ctx.u_le).two_le_w
  have hlt2 : a.lvl0 < 2 := ctx.lvl_eq.trans_lt Nat.one_lt_two
  rcases ctx.mode with
    ⟨ho, rfl, x, hv, hkey, hnx, hxnot, rfl, rfl⟩ |
    ⟨ho, z, hkey, hzact, hinj, hSn, hvn, hdv⟩ | ⟨ho, rfl, hsr, rfl, rfl⟩
  · obtain ⟨hp, hft⟩ := prePassRouteAndRecord_spec ctx.u_le ctx.frontier_le ctx.wf ctx.ready
      le_rfl h1d ctx.lvl_eq x hkey
    have hpe : phase1Prog inp = prePassRouteAndRecordProg inp := by
      simp only [phase1Prog, inp, canonInp, ho, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨p1, s₁, _, _, heq, hmod, hp1, hfr, hwf, hsd, _, hpf⟩ := hft.exists_eq
    rw [ite_eq_left ho] at hp1
    subst hp1
    have hcn := congrArg Fin.val ((seeds.levelCoordEquiv_node le_rfl h1d x).trans hnx)
    let c₁ := seeds.levelCoordEquiv 1 le_rfl h1d x
    refine ⟨⟨hw2, fun ⟨_, hn⟩ => absurd hlt2 hn, fun ⟨_, hn⟩ => absurd hlt2 hn, fun _ => hp⟩,
      ⟨c₁.node.val, c₁.node.val, 1, c₁.id.val, c₁.quot.val, a.insVal, c₁.id.val⟩, s₁,
      some (x, ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩), ∅,
      by rwa [hpe, ite_eq_right (by omega : a.opMode ≠ 3)], hmod,
      ⟨hcn, hcn, hfr, hwf, hsd, hpf,
        ⟨Nat.one_ne_zero, hnx, rfl, rfl, rfl, (ite_eq_left ho).ge⟩,
        fun r hr' => by simp only [List.mem_singleton.mp hr', Function.update_self],
        fun y hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hxnot) _ _,
        Finset.disjoint_singleton_left.mpr hxnot, ?_, Or.inl ⟨by omega, rfl⟩,
        fun _ _ _ => Or.inl ⟨by omega, rfl⟩, ⟨fun _ h2 => by omega, fun _ => rfl⟩⟩⟩
    rw [seeds.activeAt_insert, ite_eq_left hnx.symm]
    ext y
    simp only [freshSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.notMem_empty, not_false_eq_true, and_true, Finset.mem_insert]
  · exact lvl1_phase1_del ctx ho z hkey hzact hinj hSn hvn hdv
  · have hpe : phase1Prog inp = pure ⟨a.subRoot, a.subRoot, 0, 0, 0, 0, 0⟩ := by
      simp only [phase1Prog, inp, ho, ctx.lvl_eq, Nat.one_lt_two, ↓reduceIte]
    refine ⟨⟨hw2, fun ⟨_, hn⟩ => absurd hlt2 hn, fun ⟨_, hn⟩ => absurd hlt2 hn,
        fun ⟨hn, _⟩ => absurd ho hn⟩, ⟨a.subRoot, a.subRoot, 0, 0, 0, 0, 0⟩, s₀, none, ∅, ?_,
      Memory.Modifies.refl _ s₀, ⟨hsr, hsr, rfl, ctx.wf, ctx.ready, fun _ _ _ => rfl, rfl,
        fun _ hr' => absurd hr' List.not_mem_nil, fun _ _ => rfl, Finset.disjoint_empty_left _, ?_,
        Or.inl ⟨by omega, rfl⟩, fun _ _ _ => Or.inl ⟨by omega, rfl⟩,
        ⟨fun _ h2 => by omega, fun _ => rfl⟩⟩⟩
    · rw [hpe]
      exact .pure ⟨rfl, rfl⟩
    · ext y
      simp only [freshSet, Finset.empty_union, Finset.mem_filter, Finset.notMem_empty,
        not_false_eq_true, and_true]

omit ctx in
private theorem lvl1_sets
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    {delSet : Finset (Fin (canonicalSchedule h).paddedUniv)} :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let A := seeds.activeAt S_dom 1 h1d u₁
    let tR := A.filter fun x => 1 ≤ sl x ∧ sl x < 2 ∧ x ∉ delSet
    let tT := A.filter fun x => max 2 1 ≤ sl x ∧ sl x ≤ P.depth ∧ x ∉ delSet
    (∀ x ∈ A, 1 ≤ sl x ∧ sl x ≤ P.depth) → Disjoint (freshSet fo) S_dom →
    freshSet fo ∪ A.filter (· ∉ delSet) = seeds.activeAt S_new 1 h1d u₁ →
    (seeds.activeAt S_new 1 h1d u₁).card ≤ workMaxSubtreeItems P →
    Disjoint (freshSet fo) tR ∧ Disjoint (freshSet fo ∪ tR) tT ∧
    freshSet fo ∪ tR ∪ tT = seeds.activeAt S_new 1 h1d u₁ ∧
    (prePassFreshList fo).length + tR.card + tT.card ≤ workMaxSubtreeItems P := by
  intro P h1d A tR tT hsl hfd hseq hcap
  obtain ⟨hnk_f, _, hfs_f, _, _⟩ := fresh_props 0 0 fo
  have hd1 : Disjoint (freshSet fo) tR := Finset.disjoint_left.mpr fun _ hf hr =>
    Finset.disjoint_left.mp hfd hf (mem_activeAt_iff.mp (Finset.mem_filter.mp hr).1).1
  have hd2 : Disjoint (freshSet fo ∪ tR) tT := Finset.disjoint_left.mpr fun _ h1 ht => by
    obtain ⟨hta, htl, _⟩ := Finset.mem_filter.mp ht
    rcases Finset.mem_union.mp h1 with hf | hr
    · exact Finset.disjoint_left.mp hfd hf (mem_activeAt_iff.mp hta).1
    · obtain ⟨_, _, hru, _⟩ := Finset.mem_filter.mp hr
      omega
  have hun : freshSet fo ∪ tR ∪ tT = seeds.activeAt S_new 1 h1d u₁ := by
    rw [Finset.union_assoc, ← hseq]
    congr 1
    ext x
    simp only [tR, tT, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hm => hm.elim (fun ⟨ha, _, _, hd⟩ => ⟨ha, hd⟩) (fun ⟨ha, _, _, hd⟩ => ⟨ha, hd⟩),
      fun ⟨ha, hd⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := hsl x ha
    exact if hlt : sl x < 2 then Or.inl ⟨ha, h1, hlt, hd⟩ else Or.inr ⟨ha, by omega, h2, hd⟩
  refine ⟨hd1, hd2, hun, ?_⟩
  rw [prePass_len_eq_card_of_nodup hnk_f hfs_f, ← Finset.card_union_of_disjoint hd1,
    ← Finset.card_union_of_disjoint hd2, hun]
  exact hcap

private theorem lvl1_phase3_spec {p1 : PrePassPhase1Out} {p2 : PrePassPhase2Out}
    {s₂ : Memory.State} {delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {acc₀ : List (EmittedRec (canonicalSchedule h))} :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let tR := (seeds.activeAt S_dom 1 h1d u₁).filter fun x => 1 ≤ sl x ∧ sl x < 2 ∧ x ∉ delSet
    p1.subRoot = u₁.val → p2.dec = mkCanonicalSlotDecodeCfg h w base 1 u₁.val u₁.val →
    p2.lv = valLowBitsOf h → p2.emit0 = acc₀.length → s₂.frontier = s₀.frontier →
    Memory.WellFormed w s₂ → SeedsAndDescReady h w base seeds s₂.mem →
    EmitPrefixOk h w base 1 h1d seeds u₁ s₂.mem acc₀ →
    ModifiesStore (prePassFp h 1 a.opMode u₁) (coreView h w base s₀.mem)
      (coreView h w base s₂.mem) →
    PrePassDelSpecAt seeds S_dom delSet a.opMode le_rfl h1d u₁.val p1.delId1 →
    acc₀.length + tR.card ≤ workMaxSubtreeItems P →
    Phase3Pre w ((canonInp h w base a, p1), p2) s₂ ∧
    Memory.FramedTriple w s₂ (phase3Prog ((canonInp h w base a, p1), p2)) (harvestRootCost P tc)
      (queryModSet h w base) fun ee s₃ => ee.2 = 0 ∧
        HarvestStagePost h w base 1 h1d u₁.val tc 1 2 True seeds u₁ tR valOf acc₀ s₂ ee.1 s₃ ∧
        ItemWindowFrame h w base acc₀.length ee.1 s₂.mem s₃.mem := by
  intro P h1d tR hsr hdec hlv he0 hfr₂ hwf₂ hsd₂ hok₂ hcm02 hdel1 hcap_r
  have hrn_eq : (fun f => (rootSpanWith h .seeds u₁.val f).get (coreView h w base s₂.mem)) =
      (fun f => (rootSpanWith h .seeds u₁.val f).get (coreView h w base s₀.mem)) := funext fun f =>
    BitSpan.get_eq_of_disjoint _ hcm02 (Set.notMem_empty _)
      (by cases f <;> exact Set.disjoint_empty _)
  obtain ⟨hrt_p, hrt_ft⟩ := harvestRoot_spec
    ⟨ctx.u_le, ctx.v_lt.le, ctx.frontier_le.trans_eq hfr₂.symm, hwf₂, hsd₂, hok₂,
      (by
        rw [hrn_eq]
        exact ctx.subtree_rep.rootNode),
      prePassFp_preserves_pool h1d (fun ⟨h2, _⟩ => by omega) hcm02 ctx.pool_rep,
      ctx.tc_le_cnt, ctx.row_eq, ctx.root_sem,
      fun _ hx _ => (Iff.intro (fun ⟨ho, hi⟩ => ⟨ho, rfl, hi⟩) (fun ⟨ho, _, hi⟩ => ⟨ho, hi⟩)).trans
        (prePass_del_iff_of_spec hdel1 u₁ hx), hcap_r⟩
  refine ⟨⟨(by decide : 3 ≤ 11).trans (harvest_eleven_le_w h ctx.u_le),
      (canonical_preForest_ctx h ctx.u_le).fits_stride, fun _ => ?_,
      fun hn => absurd (ctx.lvl_eq.trans_lt Nat.one_lt_two) hn⟩, ?_⟩
  · dsimp only [canonInp]
    rw [ctx.lvl_eq, hsr, hdec, hlv, he0]
    exact hrt_p
  · dsimp only [phase3Prog, canonInp]
    rw [ctx.lvl_eq, ite_eq_left Nat.one_lt_two, hsr, hdec, hlv, he0]
    exact hrt_ft.call (c₂ := 0) subset_rfl fun _ _ ⟨hp, hw⟩ _ => .pure ⟨rfl, hp, hw⟩

private theorem lvl1_buf_post {p1 : PrePassPhase1Out} {s₁ s₃ s₄ : Memory.State} {len : ℕ}
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    {delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {rRt : List (EmittedRec (canonicalSchedule h))} :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let acc₂ := prePassFreshList fo ++ rRt
    Lvl1P1Post h w base delValExp seeds u₁ S_dom S_new valOf valNew a s₀ p1 s₁ fo delSet →
    SeedsAndDescReady h w base seeds s₃.mem →
    Memory.Modifies (subtreeStepModSet h w base) s₀ s₃ →
    PrePassBitFrame h w base 1 3 u₁ s₀.mem s₃.mem →
    prePassFreshLow (valLowBitsOf h) fo < 2 ^ valLowBitsOf h → len ≤ workMaxSubtreeItems P →
    LeafHarvestFrame h w base 1 u₁.val 1 acc₂.length len s₃.mem s₄.mem →
    (rRt.map (·.key)).Nodup → (rRt.map (·.code)).Nodup →
    (rRt.map (·.key)).toFinset =
      ((seeds.activeAt S_dom 1 h1d u₁).filter fun x => 1 ≤ sl x ∧ sl x < 2 ∧ x ∉ delSet) →
    (∀ r ∈ rRt, HarvestedRecOk h w base 1 u₁.val u₁.val tc 1 2 True valOf s₃.mem r) →
    TailRecsOk h w base 1 u₁.val h1d seeds u₁ S_dom delSet sl valOf acc₂ len s₄.mem →
    PrePassBufPost h w base 1 h1d seeds u₁.val u₁ tc S_new valNew
      ⟨p1.rootU1, p1.subRoot, len, 0, prePassFreshLow (valLowBitsOf h) fo, delValExp⟩ s₄.mem := by
  intro P h1d acc₂ hp1 hsd₃ hm03 hbf03 hflt hlen_le hw_t hnk_r hnc_r hfs_r hrec_r htr
  have hib := canonical_harvestItemBounds h w base
  have hpool₃ := prePass_pool_rep_of_bf ctx.u_le ctx.v_lt.le h1d ctx.frontier_le hm03 hbf03
    ((sharedRootPoolRep_core_iff h ctx.u_le ctx.v_lt.le le_rfl cnts vals s₀.mem).mpr ctx.pool_rep)
  obtain ⟨hd1, hd2, hun, _⟩ := lvl1_sets ctx.sl_bounds hp1.fresh_disj hp1.set_eq ctx.cap
  refine (mk_buf_post hp1.ru hp1.sr hlen_le hflt
    ⟨Nat.zero_le _, fun _ h0 => absurd h0 (Nat.not_lt_zero _),
      fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
    hp1.fresh_val hp1.old_val hd1 hd2 hun hnk_r hnc_r hfs_r (fun rc hr => ?_) htr).2
  obtain ⟨hl1, hl2⟩ := (hrec_r rc hr).lvl_range
  have hrm : rc.key ∈ (rRt.map (·.key)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  rw [hfs_r] at hrm
  have hk := (mem_activeAt_iff.mp (Finset.mem_filter.mp hrm).1).1
  have hrc := (hrec_r rc hr).congr_below_leaf le_rfl h1d u₁.isLt P.two_le_depth hsd₃.descRep
    (fun _ _ => ⟨ctx.v_lt.le, u₁.isLt, cnts, vals, ctx.tc_le_cnt, hpool₃⟩)
    (fun _ _ hu => hw_t.below_items (hu.trans
      ((canonical_preForest_ctx h ctx.u_le).desc_le_wait.trans
        ((wait_le_workTmpHdr h).trans hib.wth_le_items))))
    (fun _ _ hlo hhi => prePass_leafFrame_mid hw_t hlen_le (hib.bucket_le_forest.trans
      ((prePass_fbo_le_rootPoolOff (canonicalTreeLayout h w base).fe).trans hlo)) hhi)
  exact ⟨by omega, Or.inl (by omega), hrc.val_eq.trans (hp1.old_val _ hk).symm, hrc.active,
    hrc.low_eq trivial⟩

/-- Canonical `TreeMemRep`-free specification of `subtreePrePassGenProg` at `ℓ₀ = 1` with arbitrary
`cnts` on `[0, 2 * numNodes 1)` (no root-pool push at `opMode = 1`; `out.delVal = delValExp` at
`opMode = 2`). Holds as a `Memory.Prog` spec under weak `U ≤ 2 ^ w` for `opMode = 3` and
`keyTag = 2`; instantiating `realizesBounded_subtreePrePass` on a `w`-bounded register state still
requires strict `Fits w U` (`PrePassEnv.ofLayout` stores `qe.univ = U` in word `0`) and `w`-fitting
unused `PrePassArgs` words. -/
theorem subtreePrePass_lvl1_spec :
    let P := canonicalSchedule h
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf P), a⟩
    PrePassPre w inp s₀ ∧
    Memory.FramedTriple w s₀ (subtreePrePassGenProg inp) (prePassLvl1Cost P a.opMode tc)
      (subtreeStepModSet h w base)
      (PrePassLvl1Post h w base tc delValExp cnts vals seeds u₁ S_new valNew a s₀) := by
  intro P inp
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hib := canonical_harvestItemBounds h w base
  have r := canonical_region_order h
  obtain ⟨hp1_p, p1, s₁, fo, delSet, he1, hm1, hp1⟩ := lvl1_phase1_spec ctx
  obtain ⟨_, _, _, hsum⟩ := lvl1_sets ctx.sl_bounds hp1.fresh_disj hp1.set_eq ctx.cap
  obtain ⟨hp2_p, hft2⟩ := prePassPhase2_spec ctx.u_le ctx.v_lt.le (ctx.frontier_le.trans_eq
    hp1.fr.symm) hp1.wf hp1.ready le_rfl h1d ctx.lvl_eq hp1.ru hp1.sr hp1.probe hp1.fresh
  obtain ⟨p2, s₂, _, _, he2, hm2, hp2, hflt, hfr2, hwf2, hsd2, hok2, hw2⟩ := hft2.exists_eq
  have he0_le : (prePassFreshList fo).length ≤ workMaxSubtreeItems (canonicalSchedule h) := by omega
  have hm02 := (hm1.mono prePass_qmod_sub).trans (hm2.mono prePass_qmod_sub)
  have hbf02 (op : ℕ) := (PrePassBitFrame.of_path (ℓ₀ := 1) (op := op) (u₀ := u₁) hp1.pf).trans
    (PrePassBitFrame.of_items he0_le hw2)
  obtain ⟨hp3_p, hft3⟩ := lvl1_phase3_spec ctx (p2 := p2) hp1.sr (by rw [hp2]) (by rw [hp2])
    (by rw [hp2]) (hfr2.trans hp1.fr) hwf2 hsd2 hok2
    ((hbf02 a.opMode).to_coreModifies h1d hm02 ctx.frontier_le) hp1.del1 (by omega)
  obtain ⟨⟨e2, _⟩, s₃, _, _, he3, hm3, rfl, hp_r, hw3⟩ := hft3.exists_eq
  obtain ⟨rRt, hl_r, hnk_r, hnc_r, hfs_r, hok_r, hrec_r⟩ := hp_r.emitted
  have hlr_c := prePass_len_eq_card_of_nodup hnk_r hfs_r
  have he2_eq : e2 = (prePassFreshList fo ++ rRt).length := hl_r.trans (List.length_append ..).symm
  have he2_le : e2 ≤ workMaxSubtreeItems (canonicalSchedule h) := by omega
  have hfr30 := hp_r.frontier_eq.trans (hfr2.trans hp1.fr)
  have hlo03 (o wd : ℕ) (hu : o + wd ≤ workTmpHdrOffOf P) :=
    (item_below_items hw3 (hu.trans hib.wth_le_items)).trans ((item_below_items hw2
      (hu.trans hib.wth_le_items)).trans (hp1.pf o wd (Or.inl (hu.trans (Nat.le_add_right _ _)))))
  have hhi03 (o wd : ℕ) (hl : forestBitOffOf P ≤ o) := (item_above_fbo hw3 he2_le hl).trans
    ((item_above_fbo hw2 he0_le hl).trans (hp1.pf o wd (Or.inr (ra_le_fbo.trans hl))))
  obtain ⟨hmm₃, hch₃⟩ := pass1_tables_congr ctx.mm_rep ctx.choose_rep fun o wd hu => hlo03 o wd
    (hu.trans ((Nat.le_add_right _ _).trans
      ((canonical_preForest_ctx h ctx.u_le).desc_le_wait.trans (wait_le_workTmpHdr h))))
  obtain ⟨hp4_p, hft4⟩ := prePassTail_spec (rootU1 := u₁.val) (h1₀ := le_rfl) (p2 := p2)
    ⟨ctx.u_le, ctx.v_lt, ctx.frontier_le.trans_eq hfr30.symm, hp_r.wf, hp_r.ready, ctx.lvl_eq,
      hp1.sr, by rw [hp2], by rw [hp2], hok_r, hmm₃, hch₃,
      by simpa only [TreeSchedule.ancestorAt_refl] using ctx.subtree_rep,
      fun o wd _ hu => hlo03 o wd hu, fun o wd hl _ => hhi03 o wd (r.fbo_pay.trans hl),
      fun o wd hl _ => hhi03 o wd (r.fbo_pay.trans (r.pay_sl.trans hl)),
      ctx.inner_sem, ctx.leaf_sem, fun j h2j hlt _ => del_wp_congr (fun _ hf =>
        wp_eq_of_below_items (fun _ _ hu => (item_below_items hw3 hu).trans
          (item_below_items hw2 hu)) hlt.le hf) (hp1.del_wp j (Nat.one_le_of_lt h2j) hlt.le),
      by simpa only [hp2] using hp1.del_wp P.depth h1d le_rfl, by omega⟩
  obtain ⟨len, s₄, _, _, he4, hm4, hfr4, hwf4, hsd4, hlen_le, hw_t, htr⟩ := hft4.exists_eq
  subst hp2
  rw [← he2_eq] at hp4_p he4
  have hm03 := hm02.trans (hm3.mono prePass_qmod_sub)
  have hbf03 (op : ℕ) := (hbf02 op).trans (PrePassBitFrame.of_items he2_le hw3)
  have hbf04 := (hbf03 a.opMode).trans (PrePassBitFrame.of_leaf hlen_le hw_t)
  obtain ⟨hce, hpot, hpp, _⟩ := prePass_forest_congr_of_mid (h := h) (w := w) (base := base) fun o
    wd hl hu => (prePass_leafFrame_mid hw_t hlen_le (hib.bucket_le_forest.trans hl) hu).trans
      (hhi03 o wd hl)
  obtain ⟨hcnt0, _⟩ := (rootNodeRep_core_iff h ctx.u_le le_rfl u₁ (st.roots u₁) row s₀.mem
    ctx.subtree_rep.rootNode.seed_eq).mp ctx.subtree_rep.rootNode
  refine compose_prePass hp1_p he1 hp2_p he2 hp3_p he3 hp4_p he4 prePass_qmod_sub prePass_qmod_sub
    prePass_qmod_sub subset_rfl ?_ fun _ => ⟨hfr4.trans hfr30, hwf4, hsd4, hbf04,
      fun _ hfr => hbf04.to_coreModifies h1d (hm03.trans hm4) hfr, rfl, rfl,
      lvl1_buf_post ctx hp1 hp_r.ready hm03 (hbf03 3) hflt hlen_le hw_t hnk_r hnc_r hfs_r hrec_r
        htr, prePassFp_preserves_pool h1d (fun ⟨h2, _⟩ => by omega)
        (hbf04.to_coreModifies h1d (hm03.trans hm4) ctx.frontier_le) ctx.pool_rep,
      (hce.2 u₁.val u₁.isLt).trans hcnt0, hpot, hpp⟩
  dsimp only [prePassLvl1Cost, P]
  omega

end Lvl1

/-! ## Section 4: Level-`ℓ₀ ≥ 2` Canonical Contract (Prefix Delete, Push, and Drain) -/

section Ge2
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Mode predicate for `subtreePrePass_ge2_spec` (`2 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2, 3}`),
spelling out `S_pre`, `S_new`, and `valNew` with `valOf k := (d k).getD ⟨0, P.val_pos⟩`. At
`opMode = 1`, `S_pre = P.paddedDom d` (not `S_new`). -/
@[expose] def PrePassGe2Mode (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (d : (canonicalSchedule h).PaddedDict)
    (S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) : Prop :=
  let P := canonicalSchedule h
  let S₀ := P.paddedDom d
  let valOf : Fin P.paddedUniv → Fin P.valBound := fun k => (d k).getD ⟨0, P.val_pos⟩
  (a.opMode = 1 ∧ ∃ (x : Fin P.paddedUniv) (hv : a.insVal < V),
    PrePassPaddedKey U n w a x.val ∧ seeds.nodeAt ℓ₀ hℓ₀ x = u₀ ∧ x ∉ S₀ ∧ S₀.card < P.cap ∧
    (seeds.activeAt S₀ 1 (Nat.one_le_of_lt P.two_le_depth)
      (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀)).card < P.nHigh 1 ∧
    S_pre = S₀ ∧ S_new = insert x S₀ ∧
    valNew = Function.update valOf x ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩) ∨
  (a.opMode = 2 ∧ ∃ z : Fin P.paddedUniv,
    PrePassPaddedKey U n w a z.val ∧ seeds.nodeAt ℓ₀ hℓ₀ z = u₀ ∧ z ∈ S₀ ∧
    (∀ j, 2 ≤ j → ∀ (hj : j ≤ ℓ₀), P.nLow j <
      (seeds.activeAt S₀ j (hj.trans hℓ₀) (seeds.nodeAt j (hj.trans hℓ₀) z)).card) ∧
    S_pre = S₀.erase z ∧ S_new = S₀.erase z ∧ valNew = valOf) ∨
  (a.opMode = 3 ∧ a.subRoot = u₀.val ∧ S_pre = S₀ ∧ S_new = S₀ ∧ valNew = valOf)

/-- Bundled canonical context for `subtreePrePass_ge2_spec` (`2 ≤ ℓ₀ ≤ depth`), starting from
`TreeMemRep` (equivalently `TreeStoreRep` via `SubtreeSpace.treeMemRep_iff_treeStoreRep`) and
`WellFormedPadded`. -/
structure PrePassGe2Ctx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) : Prop where
  u_le : U ≤ 2 ^ w
  v_lt : V < 2 ^ w
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  wf : Memory.WellFormed w s₀
  lvl_eq : a.lvl0 = ℓ₀
  tree_rep : TreeMemRep h w base scheme st padCard s₀.mem
  wf_padded : st.WellFormedPadded scheme d storeLvl
  mode : PrePassGe2Mode h w ℓ₀ h2₀ hℓ₀ st.seeds u₀ d S_pre S_new valNew a

/-- Post-prefix existential witness bundle inside `PrePassGe2Post`. All waiting-set predicates
(`W_set`, `AncWaitAt`, `DrainedExtPrefix`) are indexed over `S_pre` (not `S_new`), and the deleted
key `z` is scoped strictly inside `prefix_del` (`a.opMode = 2`). -/
structure PrePassGe2PreState (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) (out : PrePassOut) (s' s_pre : Memory.State)
    (st_pre : (canonicalSchedule h).TreeState) (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (vals_pre : ℕ → ℕ → ℕ) (ys : List (Fin (canonicalSchedule h).paddedUniv)) : Prop where
  pre_frontier_eq : s_pre.frontier = s₀.frontier
  tree_rep : TreeMemRep h w base scheme st_pre padCard s_pre.mem
  seeds_eq : st_pre.seeds = st.seeds
  prefix_del : a.opMode = 2 →
    let P := canonicalSchedule h
    ∃ z : Fin P.paddedUniv, PrePassPaddedKey U n w a z.val ∧ z ∈ P.paddedDom d ∧
      st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀ ∧ S_pre = (P.paddedDom d).erase z ∧
      DeletePreSplicePost scheme st st_pre d storeLvl sl_pre z h2₀ hℓ₀ ∧
      waitEntriesOf P st_pre = stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀
        (st.seeds.nodeAt ℓ₀ hℓ₀ z).val (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z).val
  prefix_keep : a.opMode ≠ 2 → s_pre = s₀ ∧ st_pre = st ∧ sl_pre = storeLvl ∧
    waitEntriesOf (canonicalSchedule h) st_pre = waitEntriesOf (canonicalSchedule h) st
  bit_frame : PrePassBitFrame h w base ℓ₀ a.opMode u₀ s_pre.mem s'.mem
  core_frame : ∀ fr ≤ s_pre.frontier, ModifiesStore (prePassFp h ℓ₀ a.opMode u₀)
    ((coreLayout h w base).get (ofMemStore w fr s_pre.mem))
    ((coreLayout h w base).get (ofMemStore w fr s'.mem))
  root_counts_eq : rootCountsOf (canonicalTreeLayout h w base).fe s'.mem =
    rootCountsOf (canonicalTreeLayout h w base).fe s_pre.mem
  root_count_eq :
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    readRootCount (canonicalTreeLayout h w base).fe s'.mem u₁.val =
      readRootCount (canonicalTreeLayout h w base).fe s_pre.mem u₁.val
  counts_eq :
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    prePassCounts (canonicalTreeLayout h w base).fe a.opMode u₁.val s'.mem =
      prePassCounts (canonicalTreeLayout h w base).fe a.opMode u₁.val s_pre.mem
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
    (prePassCounts (canonicalTreeLayout h w base).fe a.opMode
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s_pre.mem) vals_pre s'.mem
  vals_agree : ∀ u < (canonicalSchedule h).numNodes 1,
    ∀ i < readRootCount (canonicalTreeLayout h w base).fe s_pre.mem u,
      vals_pre u i = readPoolSlot (rootPoolEnv (canonicalTreeLayout h w base).fe) s_pre.mem
        (poolSlotOf (rootPoolEnv (canonicalTreeLayout h w base).fe) s_pre.mem u i)
  vals_fresh : a.opMode = 1 →
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    vals_pre u₁.val (readRootCount (canonicalTreeLayout h w base).fe s_pre.mem u₁.val) = 0
  buf :
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    PrePassBufPost h w base ℓ₀ hℓ₀ st.seeds u₁.val u₀
      (prePassCounts (canonicalTreeLayout h w base).fe a.opMode u₁.val s_pre.mem u₁.val)
      S_new valNew out s'.mem
  wl0_empty :
    let P := canonicalSchedule h
    WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
      (WaitingList.empty (P.idBits ℓ₀) (P.idBits (ℓ₀ - 1)) (P.waitCap ℓ₀)) s'.mem
  anc_ok : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
    AncWaitAt h w base ℓ₀ hℓ₀ st_pre.seeds S_pre sl_pre u₀ m h2m hm_lt
      ((st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀) s_pre.mem s'.mem
  ys_nodup : ys.Nodup
  ys_toFinset : ys.toFinset = (st_pre.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀
  ys_ids : ys.map (st_pre.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) =
    (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.map Prod.fst
  extLen_eq : out.extLen = ys.length + if a.opMode = 1 then 1 else 0
  drained_ext : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_pre vals_pre s_pre.mem s'.mem u₀ sl_pre
    (fun k => (d k).getD ⟨0, (canonicalSchedule h).val_pos⟩) ys
  fresh_ext : a.opMode = 1 →
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val) s'.mem ys.length =
      ⟨1, readRootCount (canonicalTreeLayout h w base).fe s_pre.mem u₁.val, 0, 0⟩

/-- Postcondition of `subtreePrePass_ge2_spec` at `2 ≤ ℓ₀ ≤ depth`, with `frontier_eq` and the
amortized cost bound (`prePassCounts` read from `s'.mem`) stated outside `∃ s_pre`. -/
structure PrePassGe2Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ : Memory.State) (out : PrePassOut) (s' : Memory.State) : Prop where
  frontier_eq : s'.frontier = s₀.frontier
  wf : Memory.WellFormed w s'
  ready : SeedsAndDescReady h w base st.seeds s'.mem
  delVal_eq : out.delVal = 0
  ext_add_nLow : out.extLen + (canonicalSchedule h).nLow ℓ₀ = out.len
  wp_nodes : ∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀,
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0)
      (descFieldBits (canonicalSchedule h)) w s'.mem = ((canonicalSchedule h).ancestorAt hm u₀).val
  amortized :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp : PrePassInput := ⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩
    memoryCost (subtreePrePassGenProg inp) s₀ + prePassForestPot tl.fe
        (prePassCounts tl.fe a.opMode (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s'.mem) s'.mem ≤
      rootForestPot tl.fe s₀.mem + prePassGe2Cost P ℓ₀ a.opMode 1044 200
  pre : ∃ s_pre st_pre sl_pre vals_pre ys,
    PrePassGe2PreState h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ out s' s_pre st_pre sl_pre vals_pre ys

private abbrev exValOf {P : TreeSchedule} (d : P.PaddedDict) (k : Fin P.paddedUniv) :
    Fin P.valBound := (d k).getD ⟨0, P.val_pos⟩

private theorem d_eq_some_valOf {P : TreeSchedule} {d : P.PaddedDict} {x : Fin P.paddedUniv}
    (hx : x ∈ P.paddedDom d) : d x = some (exValOf d x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d x).mp hx)
  simp only [exValOf, hv, Option.getD_some]

private theorem card_split_nLow {P : TreeSchedule} {ℓ₀ : ℕ} (A : Finset (Fin P.paddedUniv))
    (sl : Fin P.paddedUniv → ℕ) (hge : (A.filter fun x => ℓ₀ ≤ sl x).card = P.nLow ℓ₀) :
    A.card = (A.filter fun x => sl x < ℓ₀).card + P.nLow ℓ₀ := by
  have hc := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => ℓ₀ ≤ sl x)
  simp only [Nat.not_le] at hc
  omega

private theorem ge2_node_sem {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_pre : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {j : ℕ} (h1j : 1 ≤ j) (hjd : j ≤ P.depth)
    (v : Fin (P.numNodes j))
    (heq : st_pre.nodeDom j h1j hjd v = st.nodeDom j h1j hjd v ∧
      ∀ k, st_pre.nodeQuery scheme j h1j hjd v k = st.nodeQuery scheme j h1j hjd v k) :
    NodeStoreSem st.seeds (P.paddedDom d) storeLvl (exValOf d) h1j hjd v
      (st_pre.nodeDom j h1j hjd v) (st_pre.nodeQuery scheme j h1j hjd v) :=
  ⟨heq.1.trans (hwfp.dom_eq j h1j hjd v), fun x hx hsl =>
    let ⟨hxS, hxn⟩ := mem_activeAt_iff.mp hx
    (heq.2 _).trans (hwfp.query_eq_of_storeLvl j h1j hjd v x _ (d_eq_some_valOf hxS) hxn hsl)⟩

private theorem ge2_inj_on {P : TreeSchedule} {s s' : P.SeedAssignment}
    {S₀ S : Finset (Fin P.paddedUniv)} {m : ℕ} (hg : s.AllGoodSeeds S₀) (hse : s' = s)
    (hsub : S ⊆ S₀) (h1m : 1 ≤ m) (hmd : m ≤ P.depth) (v : Fin (P.numNodes m)) :
    Set.InjOn (s'.idAt m h1m hmd) (s'.activeAt S m hmd v) := by
  rw [hse]
  exact (s.injOn_idAt_activeAt hg h1m hmd v).mono fun _ hx =>
    mem_activeAt_iff.mpr ⟨hsub (mem_activeAt_iff.mp hx).1, (mem_activeAt_iff.mp hx).2⟩

private theorem prePass_nHigh_succ_le_workMax {P : TreeSchedule} {ℓ₀ : ℕ}
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) : P.nHigh ℓ₀ + 1 ≤ workMaxSubtreeItems P := by
  have hdl := P.delta_lt_nFloor ℓ₀ (by omega) hℓ₀
  have hanti := P.nFloor_antitone h2₀ hℓ₀
  have h2b : 2 ≤ 2 ^ P.branchBits 1 :=
    Nat.le_self_pow (Nat.ne_of_gt (P.branchBits_pos 1 P.two_le_depth)) 2
  have hstep := (Nat.mul_le_mul_right (P.nFloor 2) h2b).trans (P.nFloor_step_le 1 P.two_le_depth)
  have hnh : P.nHigh ℓ₀ = P.nFloor ℓ₀ + P.delta ℓ₀ := ite_eq_right (by omega)
  have hnh1 := P.nHigh_one
  change P.nHigh ℓ₀ + 1 ≤ P.nHigh 1 + 2 * P.delta 1
  omega

private theorem prePass_extTabValid_snoc_fresh {P : TreeSchedule} {dec : SlotDecodeCfg}
    {ℓ₀ cntOld k : ℕ} {mem : ℕ → ℕ} (h2₀ : 2 ≤ ℓ₀) (hk : k + 1 ≤ 2 * P.delta ℓ₀ + 2)
    (hv : ExtTabValid P dec ℓ₀ cntOld k mem) (hlast : readExtEntry dec mem k = ⟨1, cntOld, 0, 0⟩) :
    ExtTabValid P dec ℓ₀ (cntOld + 1) (k + 1) mem := by
  have hl : readExtSlotLvl dec mem k = 1 := congrArg ExtEntry.jExt hlast
  have hs : readExtSlotIdx dec mem k = cntOld := congrArg ExtEntry.sExt hlast
  refine ⟨hk, fun i hi => ?_, fun i₁ h1 i₂ h2 hle hse => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := hv.entry_valid i hlt
      exact ⟨a1, a2, fun hm => (a3 hm).trans (Nat.lt_succ_self _), a4⟩
    · exact ⟨by omega, by omega, fun _ => by omega, fun h2 => by omega⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
    · exact hv.entry_inj i₁ h1' i₂ h2' hle hse
    · obtain ⟨_, _, hc, _⟩ := hv.entry_valid i₁ h1'
      exact absurd (hse.trans hs) (Nat.ne_of_lt (hc (hle.trans hl)))
    · obtain ⟨_, _, hc, _⟩ := hv.entry_valid i₂ h2'
      exact absurd (hse.symm.trans hs) (Nat.ne_of_lt (hc (hle.symm.trans hl)))
    · rfl

private theorem prePass_drainedEmitRecs_props {P : TreeSchedule} {ℓ₀ : ℕ}
    (valOf : Fin P.paddedUniv → Fin P.valBound) (ys : List (Fin P.paddedUniv))
    (hlen_qb : ys.length ≤ 2 ^ (P.idBits ℓ₀ / 4)) :
    let l := drainedEmitRecs P ℓ₀ valOf ys
    let qB := P.idBits ℓ₀ / 4
    l.map (·.key) = ys ∧ (l.map (·.code)).Nodup ∧
    ∀ r ∈ l, ∃ (i : ℕ) (hi : i < ys.length),
      r = ⟨ys[i]'hi, packSlotCode qB (P.depth + 1) 0 i, valOf (ys[i]'hi)⟩ ∧
      slotCodeLevel qB r.code = P.depth + 1 := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨rfl, List.nodup_nil, fun _ hr => absurd hr List.not_mem_nil⟩
  | append_singleton xs y ih =>
    have hxs_lt : xs.length < 2 ^ (P.idBits ℓ₀ / 4) := by
      rw [List.length_append, List.length_singleton] at hlen_qb
      omega
    obtain ⟨hk, hc, hm⟩ := ih hxs_lt.le
    have hsnoc : drainedEmitRecs P ℓ₀ valOf (xs ++ [y]) = drainedEmitRecs P ℓ₀ valOf xs ++
        [⟨y, packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 xs.length, valOf y⟩] := by
      simp only [drainedEmitRecs, List.mapIdx_append, List.mapIdx_singleton, Nat.zero_add]
    dsimp only
    rw [hsnoc]
    refine ⟨by simp only [List.map_append, List.map_singleton, hk], ?_, fun r hr => ?_⟩
    · rw [List.map_append, List.map_singleton]
      refine List.nodup_append.mpr ⟨hc, List.nodup_singleton _, fun c₁ h1 c₂ h2 he => ?_⟩
      obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp h1
      obtain rfl := List.mem_singleton.mp h2
      obtain ⟨i, hi, rfl, _⟩ := hm r₁ hr₁
      obtain ⟨_, _, hie⟩ := packSlotCode_inj (Nat.two_pow_pos _) (hi.trans hxs_lt)
        (Nat.two_pow_pos _) hxs_lt he
      exact Nat.ne_of_lt hi hie
    · rcases List.mem_append.mp hr with h1 | h2
      · obtain ⟨i, hi, hreq, hlvl⟩ := hm r h1
        refine ⟨i, hi.trans_le (by simp only [List.length_append, Nat.le_add_right]), ?_, hlvl⟩
        rwa [List.getElem_append_left hi]
      · obtain rfl := List.mem_singleton.mp h2
        obtain ⟨_, _, hlvl⟩ := slotCode_packSlotCode (ℓ := P.depth + 1) (Nat.two_pow_pos _) hxs_lt
        refine ⟨xs.length, by simp only [List.length_append, List.length_singleton,
          Nat.lt_succ_self], ?_, hlvl⟩
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private structure Ge2P1Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (s₀ s_pre s₁ : Memory.State) (st_pre : (canonicalSchedule h).TreeState)
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ) (p1 : PrePassPhase1Out)
    (fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound))
    (delSet : Finset (Fin (canonicalSchedule h).paddedUniv)) : Prop where
  ru : p1.rootU1 = ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
  sr : p1.subRoot = u₀.val
  pre_fr : s_pre.frontier = s₀.frontier
  fr : s₁.frontier = s_pre.frontier
  wf : Memory.WellFormed w s₁
  rep_pre : TreeMemRep h w base scheme st_pre padCard s_pre.mem
  seeds_eq : st_pre.seeds = st.seeds
  ready : SeedsAndDescReady h w base st.seeds s₁.mem
  mod_p1 : Memory.Modifies (subtreeStepModSet h w base) s_pre s₁
  pf : PathOnlyFrame h w base s_pre.mem s₁.mem
  amort :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    memoryCost (phase1Prog (canonInp h w base a)) s₀ + rootForestPot fe s_pre.mem ≤
      rootForestPot fe s₀.mem +
        (if a.opMode = 2 then deletePrefixAtCost P ℓ₀ 1044 else P.depth * (maxEdgeCost P + 104))
  prefix_del : a.opMode = 2 →
    let P := canonicalSchedule h
    ∃ z : Fin P.paddedUniv, PrePassPaddedKey U n w a z.val ∧ z ∈ P.paddedDom d ∧
      st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀ ∧ S_pre = (P.paddedDom d).erase z ∧
      DeletePreSplicePost scheme st st_pre d storeLvl sl_pre z h2₀ hℓ₀ ∧
      waitEntriesOf P st_pre = stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀
        (st.seeds.nodeAt ℓ₀ hℓ₀ z).val (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z).val
  prefix_keep : a.opMode ≠ 2 → s_pre = s₀ ∧ st_pre = st ∧ sl_pre = storeLvl ∧
    waitEntriesOf (canonicalSchedule h) st_pre = waitEntriesOf (canonicalSchedule h) st
  s_pre_sub : S_pre ⊆ (canonicalSchedule h).paddedDom d
  wp_nodes : ∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀,
    rdWp h w base m 0 s₁.mem = ((canonicalSchedule h).ancestorAt hm u₀).val
  del_wp : ∀ j (h0j : ℓ₀ ≤ j) (hjd : j ≤ (canonicalSchedule h).depth),
    PrePassDelSpecAt st.seeds ((canonicalSchedule h).paddedDom d) delSet a.opMode
      ((Nat.one_le_of_lt h2₀).trans h0j) hjd (rdWp h w base j 0 s₁.mem) (rdWp h w base j 1 s₁.mem)
  fresh : PrePassFreshSpec st.seeds (Nat.one_le_of_lt h2₀) hℓ₀ u₀ (if a.opMode = 3 then 0
    else 120 + idCompressorCostBound (canonicalSchedule h) ℓ₀ (canonicalSchedule h).cap) p1 fo
  fresh_val : ∀ r ∈ prePassFreshList fo, r.val = valNew r.key
  old_val : ∀ x ∈ (canonicalSchedule h).paddedDom d, valNew x = exValOf d x
  sets :
    let P := canonicalSchedule h
    let W := (st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun x => sl_pre x < ℓ₀
    let tT := (st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ storeLvl x ∧ storeLvl x ≤ P.depth ∧ x ∉ delSet
    Disjoint (freshSet fo) W ∧ Disjoint (freshSet fo ∪ W) tT ∧
      freshSet fo ∪ W ∪ tT = st.seeds.activeAt S_new ℓ₀ hℓ₀ u₀
  card_new : (st.seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card =
    ((st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun x => sl_pre x < ℓ₀).card +
      (if a.opMode = 1 then 1 else 0) + (canonicalSchedule h).nLow ℓ₀
  cap_new : (st.seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card ≤ workMaxSubtreeItems (canonicalSchedule h)
  sub_eq : ∀ j (h1j : 1 ≤ j), ℓ₀ ≤ j → ∀ (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    st_pre.nodeDom j h1j hjd v = st.nodeDom j h1j hjd v ∧
      ∀ k, st_pre.nodeQuery scheme j h1j hjd v k = st.nodeQuery scheme j h1j hjd v k
  sem : PrePassDrainSem h w base ℓ₀ a.opMode h2₀ hℓ₀ scheme st_pre S_pre sl_pre (exValOf d) u₀
    s_pre.mem

variable {h : ValidRegime U V n R p_min q_min p_max q_max}
  {w base padCard ℓ₀ : ℕ} {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
  {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {a : PrePassArgs} {s₀ : Memory.State}

section Ge2Proofs
variable (ctx : PrePassGe2Ctx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new
  valNew a s₀)

private abbrev Ge2P1Res (_ : PrePassGe2Ctx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀
    S_pre S_new valNew a s₀) : Prop :=
  let P := canonicalSchedule h
  let inp := canonInp h w base a
  Phase1Pre w inp s₀ ∧ ∃ p1 s₁ s_pre st_pre sl_pre fo delSet,
    Memory.FramedTriple w s₀ (phase1Prog inp)
      (if a.opMode = 2 then deletePrefixAtCost P ℓ₀ (36 * P.rootSlabSize + 852)
        else P.depth * (maxEdgeCost P + 104))
      (subtreeStepModSet h w base) (fun r t => r = p1 ∧ t = s₁) ∧
    Ge2P1Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ s_pre s₁ st_pre sl_pre p1 fo delSet

include ctx

private theorem ge2_del_mode {st_p : (canonicalSchedule h).TreeState}
    {sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ} {z : Fin (canonicalSchedule h).paddedUniv}
    {dp : DeletePrefixOutput} {s₁ : Memory.State} (hzn : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hdp : DeletePrefixPostBundle h w base padCard scheme st st_p d storeLvl sl_pre z h2₀ hℓ₀
      dp s₁) :
    let P := canonicalSchedule h
    let A_pre := st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀
    let W := A_pre.filter fun x => sl_pre x < ℓ₀
    let tT := (st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ storeLvl x ∧ storeLvl x ≤ P.depth ∧ x ∉ ({z} : Finset (Fin P.paddedUniv))
    ∃ fo, PrePassFreshSpec st.seeds (Nat.one_le_of_lt h2₀) hℓ₀ u₀
        (120 + idCompressorCostBound P ℓ₀ P.cap)
        ⟨dp.rootU1, dp.subRoot, dp.mode0, dp.yId0, dp.yQ0, dp.yVal, 0⟩ fo ∧
      (∀ r ∈ prePassFreshList fo, r.val = exValOf d r.key) ∧
      Disjoint (freshSet fo) W ∧ Disjoint (freshSet fo ∪ W) tT ∧ freshSet fo ∪ W ∪ tT = A_pre := by
  intro P A_pre W tT
  have hmem_t (x : Fin P.paddedUniv) : x ∈ tT ↔ x ∈ A_pre ∧ ℓ₀ ≤ storeLvl x := by
    simp only [tT, A_pre, st.seeds.activeAt_erase, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_singleton]
    exact ⟨fun ⟨ha, h1, _, hnz⟩ => ⟨⟨hnz, ha⟩, by omega⟩, fun ⟨⟨hnz, ha⟩, h1⟩ =>
      ⟨ha, by omega, (ctx.wf_padded.storeLvl_bounds x (mem_activeAt_iff.mp ha).1).2, hnz⟩⟩
  have hge_iff {x : Fin P.paddedUniv} (he : ∀ j, ℓ₀ ≤ j → (sl_pre x = j ↔ storeLvl x = j)) :
      ℓ₀ ≤ sl_pre x ↔ ℓ₀ ≤ storeLvl x :=
    ⟨fun h1 => h1.trans_eq ((he _ h1).mp rfl).symm, fun h1 => h1.trans_eq ((he _ h1).mpr rfl).symm⟩
  have hmc := hdp.mode_cases
  simp only [hzn] at hmc
  rcases hmc with ⟨hm0, _, heq⟩ | ⟨hm1, _, y, vy, hyz, hdy, hya, hsy, hspy, hid, hq, hv, heq⟩
  · refine ⟨none, hm0, fun _ hr => absurd hr List.not_mem_nil, Finset.disjoint_empty_left _,
      Finset.disjoint_left.mpr fun x h1 ht => ?_, ?_⟩
    · obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ((Finset.mem_union.mp h1).resolve_left
        (Finset.notMem_empty x))
      exact Nat.not_le_of_lt hlt ((hge_iff (heq x ha)).mpr ((hmem_t x).mp ht).2)
    · ext x
      simp only [freshSet, Finset.empty_union, Finset.mem_union, W, Finset.mem_filter, hmem_t]
      exact ⟨fun hm => hm.elim And.left And.left, fun ha => if hlt : sl_pre x < ℓ₀ then
        Or.inl ⟨ha, hlt⟩ else Or.inr ⟨ha, (hge_iff (heq x ha)).mp (Nat.le_of_not_lt hlt)⟩⟩
  · rw [Function.update_of_ne hyz] at hdy
    refine ⟨some (y, vy), ⟨hm1.symm ▸ Nat.one_ne_zero, (mem_activeAt_iff.mp hya).2,
        hid.symm, hq.symm, hv.symm, le_rfl⟩, fun r hr => ?_,
      Finset.disjoint_singleton_left.mpr (fun hw =>
        Nat.not_lt_of_ge hspy.ge (Finset.mem_filter.mp hw).2),
      Finset.disjoint_left.mpr fun x h1 ht => ?_, ?_⟩
    · rw [List.mem_singleton.mp hr]
      simp only [exValOf, hdy, Option.getD_some]
    · obtain ⟨ha, hge⟩ := (hmem_t x).mp ht
      have hxy : x ≠ y := fun he => Nat.not_lt_of_ge (he ▸ hge) hsy
      exact (Finset.mem_union.mp h1).elim (fun hf => hxy (Finset.mem_singleton.mp hf)) fun hw =>
        Nat.not_le_of_lt (Finset.mem_filter.mp hw).2
          ((hge_iff (heq x (Finset.mem_erase.mpr ⟨hxy, ha⟩))).mpr hge)
    · ext x
      simp only [freshSet, Finset.mem_union, Finset.mem_singleton, W, Finset.mem_filter, hmem_t]
      exact ⟨fun hm => hm.elim (fun h1 => h1.elim (· ▸ hya) And.left) And.left, fun ha =>
        if hxy : x = y then Or.inl (Or.inl hxy) else if hlt : sl_pre x < ℓ₀ then Or.inl
          (Or.inr ⟨ha, hlt⟩) else Or.inr ⟨ha, (hge_iff (heq x (Finset.mem_erase.mpr ⟨hxy, ha⟩))).mp
            (Nat.le_of_not_lt hlt)⟩⟩

private theorem ge2_phase1_del (ho : a.opMode = 2) (z : Fin (canonicalSchedule h).paddedUniv)
    (hkey : PrePassPaddedKey U n w a z.val) (hzn : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hz : z ∈ (canonicalSchedule h).paddedDom d)
    (hloads : ∀ j, 2 ≤ j → ∀ (hj : j ≤ ℓ₀), (canonicalSchedule h).nLow j <
      (st.seeds.activeAt ((canonicalSchedule h).paddedDom d) j (hj.trans hℓ₀)
        (st.seeds.nodeAt j (hj.trans hℓ₀) z)).card)
    (hSp : S_pre = ((canonicalSchedule h).paddedDom d).erase z)
    (hSn : S_new = ((canonicalSchedule h).paddedDom d).erase z) (hvn : valNew = exValOf d) :
    Ge2P1Res ctx := by
  subst hSp hSn hvn
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  have hwfp := ctx.wf_padded
  obtain ⟨hdp_p, hdp_ft⟩ := deletePrefixAt_spec hkey.1 ctx.v_lt ctx.frontier_le ctx.wf
    ctx.tree_rep hwfp z hkey.2 hz h2₀ hℓ₀ hloads
  have hpe : phase1Prog (canonInp h w base a) =
      deletePrefixAtGenProg ⟨queryEnvOf tl, tl.mmRep, ℓ₀, a.keyTag, a.keyA⟩ >>=
        fun dp => pure ⟨dp.rootU1, dp.subRoot, dp.mode0, dp.yId0, dp.yQ0, dp.yVal, 0⟩ := by
    simp only [phase1Prog, PrePassEnv.ofLayout, ho, ctx.lvl_eq, Nat.not_lt_of_ge h2₀,
      Nat.reduceEqDiff, ↓reduceIte, tl]
  obtain ⟨dp, s₁, _, _, heq, _, hfr, hwf, ha, st_p, sl_p, hdp⟩ := hdp_ft.exists_eq
  obtain ⟨fo, hfr_s, hfv, hsets⟩ := ge2_del_mode ctx hzn hdp
  have hanc (m : ℕ) (hm : m ≤ ℓ₀) :=
    congrArg Fin.val ((st.seeds.ancestorAt_nodeAt hm hℓ₀ z).symm.trans (congrArg _ hzn))
  have hsc : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun x => ℓ₀ ≤ sl_p x).card = P.nLow ℓ₀ := by
    simpa only [hdp.seeds_eq, TreeSchedule.paddedDom_update_none, hzn] using
      hdp.preSplice.subtree_card h2₀
  have hld := (st.seeds.load_bounds_of_allGoodSeeds hwfp.goodSeeds hℓ₀ u₀).2
  have hse := hdp.seeds_eq
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w,
      fun ⟨h3, _⟩ => absurd (ho.symm.trans h3) (by decide),
      fun _ => by simpa only [canonInp, PrePassEnv.ofLayout, ctx.lvl_eq] using hdp_p,
      fun ⟨_, h2⟩ => h2.elim (fun hn => absurd ho hn)
        fun hl => absurd (ctx.lvl_eq.symm.trans_lt hl) (Nat.not_lt_of_ge h2₀)⟩,
    ⟨dp.rootU1, dp.subRoot, dp.mode0, dp.yId0, dp.yQ0, dp.yVal, 0⟩, s₁, s₁, st_p, sl_p, fo, {z},
    ?_, ⟨hdp.out_rootU1.trans (hanc 1 h1₀), hdp.out_subRoot.trans (congrArg Fin.val hzn), hfr, rfl,
      hwf, hdp.treeRep, hse, hse ▸ SeedsAndDescReady.of_treeMemRep hdp.treeRep,
      Memory.Modifies.refl _ s₁, fun _ _ _ => rfl,
      by simpa only [hpe, memoryCost_bind', memoryCost_pure, ho, ↓reduceIte, Nat.add_zero] using ha,
      fun _ => ⟨z, hkey, hz, hzn, rfl, hdp.toDeletePreSplicePost,
        waitEntriesOf_deletePrefix_eq hwfp h2₀ hℓ₀ hdp.st_post_of_some hdp.st_post_of_none⟩,
      fun hn => absurd ho hn, Finset.erase_subset _ _,
      fun m h1m hm => (hdp.nodes_ok m h1m (hm.trans hℓ₀)).trans (hanc m hm),
      fun j h0j hjd => Or.inr ⟨ho, z, hz, rfl, hdp.nodes_ok j (h1₀.trans h0j) hjd,
        hdp.ids_ok j h0j hjd, st.seeds.injOn_idAt_activeAt hwfp.goodSeeds (h1₀.trans h0j) hjd _⟩,
      by rwa [ite_eq_right (by omega : a.opMode ≠ 3)], hfv, fun _ _ => rfl, hsets,
      by simpa only [ho, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero] using card_split_nLow _ _ hsc,
      by simpa only [st.seeds.activeAt_erase] using (Finset.card_erase_le (a := z)).trans
            (hld.trans (Nat.le_of_succ_le (prePass_nHigh_succ_le_workMax h2₀ hℓ₀))),
      hdp.sub_dom_query_eq,
      ⟨⟨by simpa only [hse, Finset.sdiff_empty, hzn] using hdp.root_wait_dom_eq, fun x hx _ => ?_⟩,
        fun m h2 hm => ⟨?_, fun x hx _ => ?_⟩, fun y hy hlt => ?_, fun h1 => by omega⟩⟩⟩
  · rw [hpe, ite_eq_left ho]
    exact heq.call_eq (c₂ := 0) subset_rfl (.pure ⟨rfl, rfl⟩)
  · obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hx
    simpa only [hse, hzn] using hdp.root_wait_lookup_eq x (by simpa only [hse, hzn] using hxa) hxl
  · simpa only [hse, Finset.sdiff_empty] using hdp.below_wait_dom_eq m h2 hm (P.ancestorAt hm.le u₀)
  · obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hx
    simpa only [hse] using hdp.below_wait_lookup_eq m h2 hm (P.ancestorAt hm.le u₀) x
      (by rwa [← hse]) hxl
  · rw [hse] at hy ⊢
    obtain ⟨hyE, hyn⟩ := mem_activeAt_iff.mp hy
    obtain ⟨hyz, hyS⟩ := Finset.mem_erase.mp hyE
    have h1 := (hdp.preSplice.storeLvl_bounds y (by rwa [TreeSchedule.paddedDom_update_none])).1
    exact ⟨h1, hdp.below_query_eq (sl_p y) h1 hlt _ y _
      ((Function.update_of_ne hyz _ _).trans (d_eq_some_valOf hyS))
      ((st.seeds.ancestorAt_nodeAt hlt.le hℓ₀ y).symm.trans (congrArg _ hyn)) rfl⟩

private theorem ge2_keep_post {p1 : PrePassPhase1Out} {s₁ : Memory.State}
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    (hne2 : a.opMode ≠ 2) (hSp : S_pre = (canonicalSchedule h).paddedDom d) :
    let P := canonicalSchedule h
    let S₀ := P.paddedDom d
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    p1.rootU1 = u₁.val → p1.subRoot = u₀.val →
    s₁.frontier = s₀.frontier → Memory.WellFormed w s₁ →
    SeedsAndDescReady h w base st.seeds s₁.mem →
    Memory.Modifies (subtreeStepModSet h w base) s₀ s₁ → PathOnlyFrame h w base s₀.mem s₁.mem →
    memoryCost (phase1Prog (canonInp h w base a)) s₀ ≤ P.depth * (maxEdgeCost P + 104) →
    (∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀, rdWp h w base m 0 s₁.mem = (P.ancestorAt hm u₀).val) →
    PrePassFreshSpec st.seeds (Nat.one_le_of_lt h2₀) hℓ₀ u₀
      (if a.opMode = 3 then 0 else 120 + idCompressorCostBound P ℓ₀ P.cap) p1 fo →
    (∀ r ∈ prePassFreshList fo, r.val = valNew r.key) → (∀ x ∈ S₀, valNew x = exValOf d x) →
    Disjoint (freshSet fo) S₀ →
    freshSet fo ∪ st.seeds.activeAt S₀ ℓ₀ hℓ₀ u₀ = st.seeds.activeAt S_new ℓ₀ hℓ₀ u₀ →
    (freshSet fo).card = (if a.opMode = 1 then 1 else 0) →
    (a.opMode = 1 → S₀.card < P.cap ∧
      (st.seeds.activeAt S₀ 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card < P.nHigh 1) →
    Ge2P1Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ s₀ s₁ st storeLvl p1 fo ∅ := by
  subst hSp
  intro P S₀ u₁ hru hsr hfr hwf hsd hmod hpf hmc hwp hfresh hfv hov hfd hseq hfcard hcaps
  have hwfp := ctx.wf_padded
  have hsp := card_split_nLow _ _ (subtree_stored_card_eq_nLow hwfp h2₀ hℓ₀ u₀)
  have hfd_a : Disjoint (freshSet fo) (st.seeds.activeAt S₀ ℓ₀ hℓ₀ u₀) :=
    Finset.disjoint_left.mpr fun _ hf ha =>
      Finset.disjoint_left.mp hfd hf (mem_activeAt_iff.mp ha).1
  have hcn : (st.seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card =
      (freshSet fo).card + (st.seeds.activeAt S₀ ℓ₀ hℓ₀ u₀).card := by
    rw [← hseq, Finset.card_union_of_disjoint hfd_a]
  dsimp only [S₀, P] at hcn
  have hld := (st.seeds.load_bounds_of_allGoodSeeds hwfp.goodSeeds hℓ₀ u₀).2
  have hnh := prePass_nHigh_succ_le_workMax h2₀ hℓ₀
  have hwi (m : ℕ) (h2m : 2 ≤ m) (hmd : m ≤ P.depth) (v : Fin (P.numNodes m)) :
      WaitListActiveInv st.seeds S₀ storeLvl m h2m hmd v ∅ (st.nodeWait m h2m hmd v) :=
    ⟨by simpa only [Finset.sdiff_empty] using hwfp.wait_dom_eq m h2m hmd v, fun x hx _ =>
      hwfp.wait_lookup_eq m h2m hmd v x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  refine ⟨hru, hsr, rfl, hfr, hwf, ctx.tree_rep, rfl, hsd, hmod, hpf, ?_, fun h2 => absurd h2 hne2,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, subset_rfl, hwp, fun _ _ _ => Or.inl ⟨hne2, rfl⟩, hfresh, hfv,
    hov, ⟨Finset.disjoint_left.mpr fun _ hf hw =>
        Finset.disjoint_left.mp hfd_a hf (Finset.mem_filter.mp hw).1,
      Finset.disjoint_left.mpr fun _ h1 ht => ?_, ?_⟩, by omega,
    by split_ifs at hfcard <;> omega, fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩,
    ⟨hwi ℓ₀ h2₀ hℓ₀ u₀, fun m h2m hm => hwi m h2m (hm.le.trans hℓ₀) _, fun y hy hlt => ?_,
      fun ho => prePass_push_caps ctx.tree_rep hwfp _ (hcaps ho).1 (hcaps ho).2⟩⟩
  · dsimp only [P] at hmc ⊢
    rw [ite_eq_right hne2]
    omega
  · obtain ⟨hta, htl, _⟩ := Finset.mem_filter.mp ht
    exact (Finset.mem_union.mp h1).elim (fun hf => Finset.disjoint_left.mp hfd_a hf hta) fun hw =>
      Nat.not_le_of_lt (Finset.mem_filter.mp hw).2 (by omega)
  · rw [Finset.union_assoc, ← hseq]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, not_false_eq_true,
      and_true]
    exact ⟨fun hm => hm.elim And.left And.left, fun ha => if hlt : storeLvl x < ℓ₀ then
      Or.inl ⟨ha, hlt⟩ else Or.inr ⟨ha, by omega,
        (hwfp.storeLvl_bounds x (mem_activeAt_iff.mp ha).1).2⟩⟩
  · obtain ⟨hyS, hyn⟩ := mem_activeAt_iff.mp hy
    exact ⟨(hwfp.storeLvl_bounds y hyS).1, hwfp.query_eq_of_storeLvl _ _ _ _ y _
      (d_eq_some_valOf hyS) ((st.seeds.ancestorAt_nodeAt hlt.le hℓ₀ y).symm.trans (congrArg _ hyn))
      rfl⟩

private theorem ge2_phase1_noop (ho : a.opMode = 3) (hsr : a.subRoot = u₀.val)
    (hSp : S_pre = (canonicalSchedule h).paddedDom d)
    (hSn : S_new = (canonicalSchedule h).paddedDom d) (hvn : valNew = exValOf d) :
    Ge2P1Res ctx := by
  subst hSn hvn
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  have hsd₀ := SeedsAndDescReady.of_treeMemRep ctx.tree_rep
  obtain ⟨hp, hft⟩ := recordAncNodes_spec ctx.u_le ctx.frontier_le ctx.wf hsd₀.descRep h1₀ hℓ₀ u₀
  have hpe : phase1Prog (canonInp h w base a) = recordAncNodesProg
      (nodeSubEnvOf tl, (ℓ₀, u₀.val)) >>= fun u1 => pure ⟨u1, u₀.val, 0, 0, 0, 0, 0⟩ := by
    simp only [phase1Prog, PrePassEnv.ofLayout, ho, ctx.lvl_eq, Nat.not_lt_of_ge h2₀,
      ↓reduceIte, hsr]
    rfl
  obtain ⟨_, s₁, _, _, heq, hmod, rfl, hfr, hwf, hwp, hpf⟩ := hft.exists_eq
  have hsub : _ ⊆ subtreeStepModSet h w base :=
    (forest_ico_subset_stream h).trans Set.subset_union_right
  have hcle : 48 + 52 * ℓ₀ + 0 ≤ P.depth * (maxEdgeCost P + 104) :=
    (show 48 + 52 * ℓ₀ + 0 ≤ (canonicalSchedule h).depth * 104 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hft1 : Memory.FramedTriple w s₀ (phase1Prog (canonInp h w base a))
      (P.depth * (maxEdgeCost P + 104)) (subtreeStepModSet h w base)
      (fun r t => r = ⟨(P.ancestorAt h1₀ u₀).val, u₀.val, 0, 0, 0, 0, 0⟩ ∧ t = s₁) := by
    rw [hpe]
    refine .mono ?_ hcle fun _ _ q => q
    exact heq.call_eq (c₂ := 0) hsub (.pure ⟨rfl, rfl⟩)
  have hsd₁ := hsd₀.congr (clmul_of_stream_modifies ctx.u_le ctx.frontier_le hsd₀.clmulRep hmod)
    fun o wd hu => hpf o wd (Or.inl (hu.trans
      ((canonical_harvestItemBounds h w base).alt_le_wth.trans (Nat.le_add_right _ _))))
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w, fun _ => ?_,
      fun ⟨h2, _⟩ => absurd (ho.symm.trans h2) (by decide),
      fun ⟨hn, _⟩ => absurd ho hn⟩,
    ⟨(P.ancestorAt h1₀ u₀).val, u₀.val, 0, 0, 0, 0, 0⟩, s₁, s₀, st, storeLvl, none, ∅,
    by simpa only [ho, Nat.reduceEqDiff, ↓reduceIte] using hft1,
    ge2_keep_post ctx (by omega) hSp rfl rfl hfr hwf hsd₁ (hmod.mono hsub) hpf
      (prePass_ft_eq_info hft1).1 hwp rfl (fun _ hr' => absurd hr' List.not_mem_nil)
      (fun _ _ => rfl) (Finset.disjoint_empty_left _) (Finset.empty_union _)
      (by simp only [freshSet, Finset.card_empty, ho, Nat.reduceEqDiff, ↓reduceIte])
      (fun h1 => by omega)⟩
  dsimp only [canonInp]
  rw [ctx.lvl_eq, hsr]
  exact hp

private theorem ge2_phase1_spec : Ge2P1Res ctx := by
  let P := canonicalSchedule h
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  rcases ctx.mode with
    ⟨ho, x, hv, hkey, hnx, hxnot, hcap, hload, hSp, rfl, rfl⟩ |
    ⟨ho, z, hkey, hzn, hz, hloads, hSp, hSn, hvn⟩ | ⟨ho, hsr, hSp, hSn, hvn⟩
  · obtain ⟨hp, hft⟩ := prePassRouteAndRecord_spec ctx.u_le ctx.frontier_le ctx.wf
      (SeedsAndDescReady.of_treeMemRep ctx.tree_rep) h1₀ hℓ₀ ctx.lvl_eq x (Or.inl hkey)
    have hpe : phase1Prog (canonInp h w base a) = prePassRouteAndRecordProg (canonInp h w base a) :=
      by simp only [phase1Prog, canonInp, ho, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨p1, s₁, _, _, heq, hmod, hp1, hfr, hwf, hsd, hpath, hpf⟩ := hft.exists_eq
    rw [ite_eq_left ho] at hp1
    subst hp1
    let c₁ := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let c₀ := st.seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x
    have hanc (m : ℕ) (hm : m ≤ ℓ₀) :=
      congrArg Fin.val ((st.seeds.ancestorAt_nodeAt hm hℓ₀ x).symm.trans (congrArg _ hnx))
    refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w,
        fun ⟨h3, _⟩ => absurd (ho.symm.trans h3) (by decide),
        fun ⟨h2, _⟩ => absurd (ho.symm.trans h2) (by decide), fun _ => hp⟩,
      ⟨c₁.node.val, c₀.node.val, 1, c₀.id.val, c₀.quot.val, a.insVal, c₁.id.val⟩,
      s₁, s₀, st, storeLvl,
      some (x, ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩), ∅, ?_,
      ge2_keep_post ctx (by omega) hSp
        ((congrArg Fin.val (st.seeds.levelCoordEquiv_node le_rfl
          (Nat.one_le_of_lt P.two_le_depth) x)).trans (hanc 1 h1₀))
        (congrArg Fin.val ((st.seeds.levelCoordEquiv_node h1₀ hℓ₀ x).trans hnx))
        hfr hwf hsd (hmod.mono prePass_qmod_sub) hpf
        ((congrArg (memoryCost · s₀) hpe).trans_le (prePass_ft_eq_info heq).1)
        (fun m h1m hm => (hpath m h1m (hm.trans hℓ₀) (hm.trans hℓ₀)).1.trans (hanc m hm))
        ⟨Nat.one_ne_zero, hnx, rfl, rfl, rfl, (ite_eq_right (by omega : a.opMode ≠ 3)).ge⟩
        (fun r hr' => by simp only [List.mem_singleton.mp hr', Function.update_self])
        (fun y hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hxnot) _ _)
        (Finset.disjoint_singleton_left.mpr hxnot) ?_
        (by simp only [freshSet, Finset.card_singleton, ho, ↓reduceIte]) (fun _ => ⟨hcap, hload⟩)⟩
    · rw [hpe, ite_eq_right (by omega : a.opMode ≠ 2)]
      exact heq.frame_mono prePass_qmod_sub
    · rw [st.seeds.activeAt_insert, ite_eq_left hnx.symm]
      ext y
      simp only [freshSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  · exact ge2_phase1_del ctx ho z hkey hzn hz hloads hSp hSn hvn
  · exact ge2_phase1_noop ctx ho hsr hSp hSn hvn

section Ge2Tail
variable {s_pre s₁ s₂ s₃ s₄ : Memory.State} {st_pre : (canonicalSchedule h).TreeState}
  {sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ} {p1 : PrePassPhase1Out}
  {p2 : PrePassPhase2Out} {delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
  {vals_pre : ℕ → ℕ → ℕ} {ys : List (Fin (canonicalSchedule h).paddedUniv)} {e2 extLen len : ℕ}

private theorem ge2_buf_post
    (hp1 : Ge2P1Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ s_pre s₁ st_pre sl_pre p1 fo delSet)
    (hd : PrePassPushDrainData h w base ℓ₀ a.opMode h2₀ hℓ₀ st_pre S_pre sl_pre (exValOf d) u₀
      (prePassFreshList fo) s_pre.mem s₃.mem (e2, extLen) vals_pre ys) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let cp := prePassCounts tl.fe a.opMode u₁.val s_pre.mem
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    SeedsAndDescReady h w base st.seeds s₄.mem →
    RootPoolRep V (rootPoolEnv tl.fe) cp vals_pre s₄.mem →
    (∀ o wd, payloadBaseOffOf h ≤ o → o + wd ≤ leafSlotsBaseOffOf h →
      readBitsAt tl.mm.streamBase o wd w s₄.mem = readBitsAt tl.mm.streamBase o wd w s_pre.mem) →
    prePassFreshLow (valLowBitsOf h) fo < 2 ^ valLowBitsOf h → len ≤ workMaxSubtreeItems P →
    DrainedExtPrefix h w base ℓ₀ hℓ₀ st_pre vals_pre s_pre.mem s₄.mem u₀ sl_pre (exValOf d) ys →
    (a.opMode = 1 → readExtEntry dec s₄.mem ys.length =
      ⟨1, readRootCount tl.fe s_pre.mem u₁.val, 0, 0⟩) →
    TailRecsOk h w base ℓ₀ u₁.val hℓ₀ st.seeds u₀ (P.paddedDom d) delSet storeLvl (exValOf d)
      (prePassFreshList fo ++ drainedEmitRecs P ℓ₀ (exValOf d) ys) len s₄.mem →
    extLen + P.nLow ℓ₀ = len ∧ PrePassBufPost h w base ℓ₀ hℓ₀ st.seeds u₁.val u₀ (cp u₁.val)
      S_new valNew ⟨p1.rootU1, p1.subRoot, len, extLen, prePassFreshLow (valLowBitsOf h) fo, 0⟩
      s₄.mem := by
  intro P tl u₁ cp dec hsd₄ hpool₄ hpay hflt hlen_le hdr₄ hfe₄ htr
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  have hyl_dl : ys.length ≤ 2 * (canonicalSchedule h).delta ℓ₀ := hd.ys_le_wc
  have hqb := (canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀).extBound_lt
  obtain ⟨hd1, hd2, hun⟩ := hp1.sets
  obtain ⟨hmk_d, hnc_d, hmem_d⟩ :=
    prePass_drainedEmitRecs_props (ℓ₀ := ℓ₀) (exValOf d) ys (by omega)
  have hfs_ys : ys.toFinset = (st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀ :=
    by simpa only [hp1.seeds_eq] using hd.ys_toFinset
  have hext₀ := extTabValid_of_drained (st_base := st_pre) (S_dom := S_pre) h1₀ hℓ₀ u₀
    (fun _ h1m hm => ge2_inj_on ctx.wf_padded.goodSeeds hp1.seeds_eq hp1.s_pre_sub h1m
      (hm.le.trans hℓ₀) _) hd.ys_nodup (by omega)
    (fun y hy => by
      have hmy : y ∈ ys.toFinset := List.mem_toFinset.mpr hy
      rw [hd.ys_toFinset] at hmy
      exact (Finset.mem_filter.mp hmy).1) hdr₄
  have hext : extLen = ys.length + if a.opMode = 1 then 1 else 0 := hd.ext_eq
  have hce : readRootCount tl.fe s_pre.mem u₁.val ≤ cp u₁.val ∧
      ExtTabValid P dec ℓ₀ (cp u₁.val) extLen s₄.mem := by
    dsimp only [cp, prePassCounts]
    by_cases ho : a.opMode = 1
    · rw [ite_eq_left ho, Function.update_self, hext, ite_eq_left ho]
      exact ⟨Nat.le_succ _,
        prePass_extTabValid_snoc_fresh (P := canonicalSchedule h) h2₀ (by omega) hext₀ (hfe₄ ho)⟩
    · rw [ite_eq_right ho, show rootCountsOf tl.fe s_pre.mem u₁.val =
          readRootCount tl.fe s_pre.mem u₁.val from ite_eq_left u₁.isLt,
        hext, ite_eq_right ho, Nat.add_zero]
      exact ⟨le_rfl, hext₀⟩
  obtain ⟨hlc, hbuf⟩ := mk_buf_post (dv := 0) hp1.ru hp1.sr hlen_le hflt hce.2 hp1.fresh_val
    hp1.old_val hd1 hd2 hun (Eq.mpr (congrArg List.Nodup hmk_d) hd.ys_nodup) hnc_d
    ((congrArg List.toFinset hmk_d).trans hfs_ys) (fun rc hm => by
      obtain ⟨i, hi, rfl, hld⟩ := hmem_d rc hm
      have hmi : ys[i] ∈ ys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
      rw [hfs_ys] at hmi
      have hk := hp1.s_pre_sub (mem_activeAt_iff.mp (Finset.mem_filter.mp hmi).1).1
      exact ⟨hld.trans_ne (Nat.succ_ne_zero _), Or.inr hld.ge, (hp1.old_val _ hk).symm,
        Or.inr (Or.inr (Or.inr ⟨h2₀, i, by omega, rfl⟩)),
        drainedExtInfo_decodeLowBits_eq (hdr₄ i hi) (by omega)
          (fun _ => ⟨ctx.v_lt.le, _, hpool₄, hce.1⟩) (fun _ => ⟨hsd₄.descRep, hpay⟩)⟩) htr
  have hyc := (List.toFinset_card_of_nodup hd.ys_nodup).symm.trans (congrArg Finset.card hfs_ys)
  have hcn := hp1.card_new
  exact ⟨show extLen + (canonicalSchedule h).nLow ℓ₀ = len by omega, hbuf⟩

private theorem ge2_tail_step
    (hp1 : Ge2P1Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ s_pre s₁ st_pre sl_pre p1 fo delSet)
    (hd : PrePassPushDrainData h w base ℓ₀ a.opMode h2₀ hℓ₀ st_pre S_pre sl_pre (exValOf d) u₀
      (prePassFreshList fo) s_pre.mem s₃.mem (e2, extLen) vals_pre ys) :
    let P := canonicalSchedule h
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let acc₂ := prePassFreshList fo ++ drainedEmitRecs P ℓ₀ (exValOf d) ys
    let arg := (((canonInp h w base a, p1), p2), e2)
    (∀ j ≤ P.depth, ∀ fld < 4, rdWp h w base j fld s₂.mem = rdWp h w base j fld s₁.mem) →
    p2.dec = mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val → p2.lv = valLowBitsOf h →
    PrePassDelSpecAt st.seeds (P.paddedDom d) delSet a.opMode (Nat.one_le_of_lt P.two_le_depth)
      le_rfl p2.delLeaf p2.delId →
    PrePassPushDrainPost h w base ℓ₀ h2₀ hℓ₀ st_pre S_pre sl_pre (exValOf d) u₀ a p1 p2
      (prePassFreshList fo) s_pre s₂ (e2, extLen) s₃ →
    PrePassTailPre w arg s₃ ∧ Memory.FramedTriple w s₃ (prePassTailProg arg)
      (harvestInnerCost P ℓ₀ + (48 + harvestLeavesCost P ℓ₀ 1)) (subtreeStepModSet h w base)
      fun len s₄ => s₄.frontier = s₃.frontier ∧ Memory.WellFormed w s₄ ∧
        SeedsAndDescReady h w base st.seeds s₄.mem ∧ len ≤ workMaxSubtreeItems P ∧
        LeafHarvestFrame h w base ℓ₀ u₀.val 1 acc₂.length len s₃.mem s₄.mem ∧
        TailRecsOk h w base ℓ₀ u₁.val hℓ₀ st.seeds u₀ (P.paddedDom d) delSet storeLvl (exValOf d)
          acc₂ len s₄.mem := by
  intro P u₁ acc₂ arg hwp12 hdec hlv hldel hp3
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hse := hp1.seeds_eq
  obtain ⟨hnk_f, _, hfs_f, _, _⟩ := fresh_props 0 0 fo
  obtain ⟨_, _, _, _, hsubs⟩ := ((treeMemRep_iff_treeStoreRep h ctx.u_le le_rfl scheme st_pre
    s_pre.mem).mp hp1.rep_pre).forest
  obtain ⟨hmm₃, hch₃⟩ := pass1_tables_congr (base := base) hp1.rep_pre.mmTabRep
    hp1.rep_pre.chooseRep fun o wd hu => hp3.low_eq o wd
      (hu.trans ((Nat.le_add_right _ _).trans (canonical_preForest_ctx h ctx.u_le).desc_le_wait))
  have hacc : acc₂.length = (prePassFreshList fo).length + ys.length := by
    simp only [acc₂, List.length_append, drainedEmitRecs, List.length_mapIdx]
  have hcap_t : acc₂.length + ((st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ storeLvl x ∧ storeLvl x ≤ P.depth ∧ x ∉ delSet).card ≤ workMaxSubtreeItems P := by
    obtain ⟨hd1, hd2, hun⟩ := hp1.sets
    dsimp only [P]
    rw [hacc, prePass_len_eq_card_of_nodup hnk_f hfs_f, ← List.toFinset_card_of_nodup hd.ys_nodup,
      hd.ys_toFinset, hse, ← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      hun]
    exact hp1.cap_new
  have hsd₃ := hp3.ready
  have hok₃ := hd.emit_ok
  rw [hse] at hsd₃ hok₃
  have hres := prePassTail_spec (rootU1 := u₁.val) (h1₀ := Nat.one_le_of_lt h2₀)
    (seeds := st.seeds) (S_dom := (canonicalSchedule h).paddedDom d) (delSet := delSet)
    (sl := storeLvl) (valOf := exValOf d) (p2 := p2)
    ⟨ctx.u_le, ctx.v_lt, ctx.frontier_le.trans_eq (hp3.fr_eq.trans hp1.pre_fr).symm, hp3.wf,
      hsd₃, ctx.lvl_eq, hp1.sr, hdec, hlv, hok₃, hmm₃, hch₃, hsubs u₁,
      hp3.mid_eq, fun o wd hl _ => hp3.pay_ge_eq o wd hl,
      fun o wd hl _ => hp3.pay_ge_eq o wd ((canonical_region_order h).pay_sl.trans hl),
      fun j h2j hlt v ⟨h0j, _⟩ => by
        have hs := ge2_node_sem ctx.wf_padded (Nat.one_le_of_lt h2j) hlt.le v
          (hp1.sub_eq j (Nat.one_le_of_lt h2j) h0j hlt.le v)
        rw [st_pre.nodeDom_inner (Nat.one_le_of_lt h2j) h2j hlt hlt.le v,
          funext (TreeSchedule.TreeState.nodeQuery_inner scheme st_pre
            (Nat.one_le_of_lt h2j) h2j hlt hlt.le v)] at hs
        exact hs,
      fun v _ => by
        have hs := ge2_node_sem ctx.wf_padded h1d le_rfl v (hp1.sub_eq P.depth h1d hℓ₀ le_rfl v)
        rw [st_pre.nodeDom_depth h1d le_rfl v,
          funext (TreeSchedule.TreeState.nodeQuery_depth scheme st_pre h1d le_rfl v)] at hs
        exact hs,
      fun j _ hlt h0j => del_wp_congr
        (fun fld hf => (hp3.wp_eq j hlt.le fld hf).trans (hwp12 j hlt.le fld hf))
        (hp1.del_wp j h0j hlt.le), hldel, hcap_t⟩
  have he2 : e2 = acc₂.length := hd.e2_eq.trans hacc.symm
  dsimp only [arg]
  rw [he2]
  exact hres

private theorem ge2_finish
    (hp1 : Ge2P1Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      s₀ s_pre s₁ st_pre sl_pre p1 fo delSet)
    (hd : PrePassPushDrainData h w base ℓ₀ a.opMode h2₀ hℓ₀ st_pre S_pre sl_pre (exValOf d) u₀
      (prePassFreshList fo) s_pre.mem s₃.mem (e2, extLen) vals_pre ys) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let acc₂ := prePassFreshList fo ++ drainedEmitRecs P ℓ₀ (exValOf d) ys
    prePassFreshLow (valLowBitsOf h) fo < 2 ^ valLowBitsOf h →
    (∀ j ≤ P.depth, ∀ fld < 4, rdWp h w base j fld s₂.mem = rdWp h w base j fld s₁.mem) →
    PrePassPushDrainPost h w base ℓ₀ h2₀ hℓ₀ st_pre S_pre sl_pre (exValOf d) u₀ a p1 p2
      (prePassFreshList fo) s_pre s₂ (e2, extLen) s₃ →
    Memory.Modifies (subtreeStepModSet h w base) s_pre s₃ →
    PrePassBitFrame h w base ℓ₀ a.opMode u₀ s_pre.mem s₃.mem →
    Memory.Modifies (subtreeStepModSet h w base) s₃ s₄ → s₄.frontier = s₃.frontier →
    Memory.WellFormed w s₄ → SeedsAndDescReady h w base st.seeds s₄.mem →
    len ≤ workMaxSubtreeItems P → LeafHarvestFrame h w base ℓ₀ u₀.val 1 acc₂.length len s₃.mem
      s₄.mem →
    TailRecsOk h w base ℓ₀ u₁.val hℓ₀ st.seeds u₀ (P.paddedDom d) delSet storeLvl (exValOf d)
      acc₂ len s₄.mem →
    memoryCost (subtreePrePassGenProg (canonInp h w base a)) s₀ + prePassForestPot tl.fe
        (prePassCounts tl.fe a.opMode u₁.val s_pre.mem) s₃.mem ≤
      rootForestPot tl.fe s₀.mem + prePassGe2Cost P ℓ₀ a.opMode 1044 200 →
    PrePassGe2Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a s₀
      ⟨p1.rootU1, p1.subRoot, len, extLen, prePassFreshLow (valLowBitsOf h) fo, 0⟩ s₄ := by
  intro P tl u₁ acc₂ hflt hwp12 hp3 hm_p3 hbf_p3 hm4 hfr4 hwf4 hsd4 hlen_le hw_t htr ham3
  have hib := canonical_harvestItemBounds h w base
  have wo := canonical_prePassWorkOrder h
  have r := canonical_region_order h
  have hpool₄ := prePass_pool_rep_of_bf ctx.u_le ctx.v_lt.le hℓ₀
    (ctx.frontier_le.trans_eq (hp3.fr_eq.trans hp1.pre_fr).symm) hm4
    (PrePassBitFrame.of_leaf hlen_le hw_t) hd.pool_rep
  have hbf_p4 := hbf_p3.trans (PrePassBitFrame.of_leaf hlen_le hw_t)
  have hyl1 : ys.length + 1 ≤ workMaxSubtreeItems P := (Nat.add_le_add hd.ys_le_wc
    (Nat.le_succ 1)).trans (canonical_extBound_le_workMax h (Nat.one_le_of_lt h2₀) hℓ₀)
  have hext_sl (k : ℕ) (hk : k ≤ ys.length + 1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right (4 * descFieldBits P) (hk.trans hyl1))
      (workRootOverflowSlotsOffOf P)).trans (wo.ext_forest.trans (r.fbo_pay.trans r.pay_sl))
  have hdr₄ := hd.drained_ext.congr fun _ _ hl hu => prePass_leafFrame_mid hw_t hlen_le
    (wo.bucket_ext.trans hl) (hu.trans (hext_sl _ (Nat.le_succ _)))
  have hfe₄ (ho : a.opMode = 1) := (readExtEntry_congr
    (dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val) (idx := ys.length)
    fun _ _ hl hu => prePass_leafFrame_mid hw_t hlen_le
      (wo.bucket_ext.trans ((Nat.le_add_right _ _).trans hl))
      (hu.trans (hext_sl _ le_rfl))).trans (hd.fresh_ext ho)
  obtain ⟨hex_n, hbuf⟩ := ge2_buf_post ctx hp1 hd hsd4 hpool₄
    (fun o wd hl hu => (prePass_leafFrame_mid hw_t hlen_le
      (hib.bucket_le_forest.trans (r.fbo_pay.trans hl)) hu).trans (hp3.pay_ge_eq o wd hl))
    hflt hlen_le hdr₄ hfe₄ htr
  obtain ⟨⟨hcs34, hrc34⟩, _, _, hpp34⟩ := prePass_forest_congr_of_mid (h := h) (w := w)
    (base := base) fun _ _ hl hu =>
      prePass_leafFrame_mid hw_t hlen_le (hib.bucket_le_forest.trans hl) hu
  obtain ⟨hcsp3, hhdrp3, _, _⟩ := pool_write_frame (w := w) (fe := tl.fe) rfl hp3.meta_eq
  have hcs := hcs34.trans hcsp3
  have hrc := (hrc34 u₁.val u₁.isLt).trans (hhdrp3 u₁.val u₁.isLt).1
  have hpc : prePassCounts tl.fe a.opMode u₁.val s₄.mem =
      prePassCounts tl.fe a.opMode u₁.val s_pre.mem := by
    rw [prePassCounts, prePassCounts, hcs, hrc]
  have hlo34 (o wd : ℕ) (hu : o + wd ≤ workTmpHdrOffOf P) :=
    hw_t.below_items (hu.trans hib.wth_le_items)
  exact ⟨hfr4.trans (hp3.fr_eq.trans hp1.pre_fr), hwf4, hsd4, rfl, hex_n,
    fun m h1m hm => (wp_eq_of_below_items (fun _ _ hu => hw_t.below_items hu)
      (hm.trans hℓ₀) (by decide)).trans ((hp3.wp_eq m (hm.trans hℓ₀) 0 (by decide)).trans
        ((hwp12 m (hm.trans hℓ₀) 0 (by decide)).trans (hp1.wp_nodes m h1m hm))),
    (by
      rw [← hpc, ← hpp34] at ham3
      exact ham3), s_pre, st_pre, sl_pre, vals_pre, ys, hp1.pre_fr,
    hp1.rep_pre, hp1.seeds_eq, hp1.prefix_del, hp1.prefix_keep, hbf_p4,
    fun _ hfr => hbf_p4.to_coreModifies hℓ₀ (hm_p3.trans hm4) hfr, hcs, hrc, hpc, hpool₄,
    hd.vals_agree, hd.vals_fresh, hbuf,
    prePass_wait_congr (h2m := h2₀) (hmd := hℓ₀) (u := u₀) hlo34 hp3.wl0_empty,
    fun m h2m hm => (hp3.anc_ok m h2m hm).congr fun _ _ _ hu => hlo34 _ _ (hu.trans
      ((waitSlice_bounds_canonical _ w _ m h2m (hm.le.trans hℓ₀) (P.ancestorAt hm.le u₀)).2.trans
        (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le))))),
    hd.ys_nodup, hd.ys_toFinset, hd.ys_ids, hd.ext_eq, hdr₄, hfe₄⟩

end Ge2Tail
end Ge2Proofs

/-- Canonical specification of `subtreePrePassGenProg` at `2 ≤ ℓ₀ ≤ depth` (from `TreeMemRep`,
equivalently `TreeStoreRep` via `SubtreeSpace.treeMemRep_iff_treeStoreRep`, and `WellFormedPadded`).
Pushes one zero-initialized root-pool slot at `opMode = 1` (keeping `readRootCount = cntOld`) and
frames `s_pre → s'` by `prePassFp h ℓ₀ a.opMode u₀`. Holds as a `Memory.Prog` spec under weak
`U ≤ 2 ^ w` for `opMode = 3` (and `keyTag = 2` is excluded here by `PrePassPaddedKey`);
instantiating `realizesBounded_subtreePrePass` on a `w`-bounded register state still requires strict
`Fits w U` (`PrePassEnv.ofLayout` stores `qe.univ = U` in word `0`) and `w`-fitting unused
`PrePassArgs` words. -/
theorem subtreePrePass_ge2_spec
    (ctx : PrePassGe2Ctx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew
      a s₀) :
    let P := canonicalSchedule h
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf P), a⟩
    PrePassPre w inp s₀ ∧
    Memory.FramedTriple w s₀ (subtreePrePassGenProg inp)
      (prePassGe2Cost P ℓ₀ a.opMode (36 * P.rootSlabSize + 852) (46 * P.rootSlabSize + 46))
      (subtreeStepModSet h w base)
      (PrePassGe2Post h w base padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew
        a s₀) := by
  intro P inp
  have hnlt : ¬ a.lvl0 < 2 := ctx.lvl_eq.symm ▸ Nat.not_lt_of_ge h2₀
  have pf := canonical_preForest_ctx h ctx.u_le
  have hib := canonical_harvestItemBounds h w base
  obtain ⟨hp1_p, p1, s₁, s_pre, st_pre, sl_pre, fo, delSet, he1, hp1⟩ := ge2_phase1_spec ctx
  have hfr_pre := ctx.frontier_le.trans_eq hp1.pre_fr.symm
  obtain ⟨hp2_p, hft2⟩ := prePassPhase2_spec (probeC := 0) (delValExp := 0) ctx.u_le ctx.v_lt.le
    (hfr_pre.trans_eq hp1.fr.symm) hp1.wf hp1.ready (Nat.one_le_of_lt h2₀) hℓ₀ ctx.lvl_eq hp1.ru
    hp1.sr ⟨fun hl => absurd hl (Nat.not_lt_of_ge h2₀), fun _ => rfl⟩ hp1.fresh
  obtain ⟨p2, s₂, _, _, he2, hm2, hp2, hflt, hfr2, hwf2, hsd2, hok2, hw2⟩ := hft2.exists_eq
  obtain ⟨_, _, _, hfl1, _⟩ := fresh_props 0 0 fo
  have he0_le := hfl1.trans pf.wm_pos
  have hwp12 (j : ℕ) (hj : j ≤ P.depth) (fld : ℕ) (hf : fld < 4) :=
    wp_eq_of_below_items (fun _ _ hu => item_below_items hw2 hu) hj hf
  have hm_p2 := hp1.mod_p1.trans (hm2.mono prePass_qmod_sub)
  have hbf_p2 (op : ℕ) := (PrePassBitFrame.of_path (ℓ₀ := ℓ₀) (op := op) (u₀ := u₀) hp1.pf).trans
    (PrePassBitFrame.of_items he0_le hw2)
  have hse := hp1.seeds_eq
  obtain ⟨hpd_p, hpd_ft⟩ := prePassPushDrain_spec (p2 := p2)
    ⟨ctx.u_le, hfr_pre, hfr2.trans hp1.fr, hwf2, hp1.rep_pre, hse.symm ▸ hsd2,
      ctx.lvl_eq, hp1.ru, hp1.sr, by rw [hp2], by rw [hp2], by rw [hp2], hfl1, hse.symm ▸ hok2,
      hm_p2, hbf_p2 3,
      fun o wd hu => (item_below_items hw2 (hu.trans hib.wth_le_items)).trans
        (hp1.pf o wd (Or.inl (hu.trans (Nat.le_add_right _ _)))),
      fun o wd hl => (item_above_fbo hw2 he0_le hl).trans
        (hp1.pf o wd (Or.inr (ra_le_fbo.trans hl))),
      fun m h2m hm => (hwp12 m (hm.le.trans hℓ₀) 0 (by decide)).trans
        (hp1.wp_nodes m (Nat.one_le_of_lt h2m) hm.le),
      fun _ h2m hm => ge2_inj_on ctx.wf_padded.goodSeeds hse hp1.s_pre_sub
        (Nat.one_le_of_lt h2m) (hm.trans hℓ₀) _, hp1.sem⟩
  obtain ⟨⟨e2, extLen⟩, s₃, _, _, he3, hm3, hp3⟩ := hpd_ft.exists_eq
  obtain ⟨vals_pre, ys, hd⟩ := hp3.data
  obtain ⟨hp4_p, hft4⟩ := ge2_tail_step ctx (p2 := p2) hp1 hd hwp12 (by rw [hp2]) (by rw [hp2])
    (by simpa only [hp2] using hp1.del_wp P.depth hℓ₀ le_rfl) hp3
  obtain ⟨len, s₄, _, _, he4, hm4, hfr4, hwf4, hsd4, hlen_le, hw_t, htr⟩ := hft4.exists_eq
  subst hp2
  have hp3e : ∀ q, phase3Prog
      ((⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base)
        (chooseTabOffOf (canonicalSchedule h)), a⟩, p1), q) =
      prePassPushDrainProg ((⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base)
        (chooseTabOffOf (canonicalSchedule h)), a⟩, p1), q) := fun _ => ite_eq_right hnlt
  rw [← hp3e] at he3
  refine compose_prePass hp1_p he1 hp2_p he2
    ⟨(by decide : 3 ≤ 11).trans (harvest_eleven_le_w h ctx.u_le), pf.fits_stride,
      fun hl => absurd hl hnlt, fun _ => hpd_p⟩
    he3 hp4_p he4 subset_rfl prePass_qmod_sub subset_rfl subset_rfl ?_ fun hmc =>
    ge2_finish ctx hp1 hd hflt hwp12 hp3 (hm_p2.trans hm3) ((hbf_p2 a.opMode).trans hp3.bf) hm4
      hfr4 hwf4 hsd4 hlen_le hw_t htr ?_
  · dsimp only [prePassGe2Cost, P]
    omega
  · have ha1 := hp1.amort
    have ha3 := hp3.amortized
    dsimp only [prePassGe2Cost, canonInp, inp, P] at ha1 ha3 hmc ⊢
    rw [hp3e] at hmc
    omega

end Ge2

/-! ## Section 5: Unconditional and Conditional Witnesses -/

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s' : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let u₂ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
      let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      4 ≤ P.depth ∧
      (∀ m, 1 ≤ m → ∀ hm : m ≤ 3,
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0) (descFieldBits P) w
          s'.mem = (P.ancestorAt hm u₃).val) ∧
      (∀ u₁' : Fin (P.numNodes 1), u₁' ≠ u₁ → ∀ j, 2 ≤ j → j ≤ P.depth →
        ∀ v : Fin (P.numNodes j), P.InSubtree 1 u₁' j v →
          Disjoint (nodeSpanWith h .seeds j v.val .payload).bits
            ((prePassFp h 1 1 u₁).bits .valStore)) ∧
      (∀ v : Fin (P.numNodes P.depth), ¬ P.InSubtree 2 u₂ P.depth v →
        Disjoint (nodeSpanWith h .seeds P.depth v.val .payload).bits
          ((prePassFp h 2 1 u₂).bits .valStore)) ∧
      prePassForestPot tl.fe (rootCountsOf tl.fe s.mem) s.mem = rootForestPot tl.fe s.mem ∧
      RealizesBounded .exact subtreePrePassGenProg encode encode PrePassPre (fun _ _ => 0) := by
  obtain ⟨L, h, s, hd4, _, hfr, hwf, hdesc, _⟩ := exists_canonical_desc_witness
  let P := canonicalSchedule h
  obtain ⟨_, hft⟩ := recordAncNodes_spec (w := 2 * L) (base := 0) le_rfl hfr hwf hdesc
    (by decide : 1 ≤ 3) ((by decide : 3 ≤ 4).trans hd4) ⟨0, P.numNodes_pos 3⟩
  obtain ⟨_, s', _, _, _, _, _, _, _, hwp, _⟩ := hft.exists_eq
  obtain ⟨_, hds₁⟩ := leafHarvest_valBits_disjoint h (w := 0) (base := 0)
    (Nat.one_le_of_lt P.two_le_depth) ⟨0, P.numNodes_pos 1⟩ 1
  obtain ⟨_, hds₂⟩ := leafHarvest_valBits_disjoint h (w := 0) (base := 0) P.two_le_depth
    ⟨0, P.numNodes_pos 2⟩ 1
  refine ⟨L, h, s, s', hd4, hwp, fun u₁' hne j h2 hjd v ⟨_, ha⟩ => ?_, fun v hnot => ?_, rfl,
    realizesBounded_subtreePrePass⟩
  · have hv := hds₁ (seedPort := .seeds) j h2 hjd v
      (Or.inr (Or.inr fun ⟨_, ha'⟩ => hne (ha.symm.trans ha')))
    dsimp only [prePassFp] at hv ⊢
    rw [ite_eq_right Nat.one_ne_zero] at hv
    rwa [ite_eq_right (by decide : ¬ (2 ≤ 1 ∧ 1 = 1)), Set.empty_union]
  · have hv := hds₂ (seedPort := .seeds) P.depth P.two_le_depth le_rfl v (Or.inr (Or.inr hnot))
    dsimp only [prePassFp] at hv ⊢
    rw [ite_eq_right Nat.one_ne_zero] at hv
    rw [ite_eq_left (⟨le_rfl, rfl⟩ : 2 ≤ 2 ∧ 1 = 1)]
    refine Disjoint.union_right (Set.disjoint_left.mpr fun b hb1 hb2 => ?_) hv
    dsimp only [nodeSpanWith, rootPoolValSpan, BitSpan.bits] at hb1 hb2
    rw [ite_eq_right (Nat.lt_irrefl _)] at hb1
    simp only [Set.mem_Ico] at hb1 hb2
    omega

/-- Conditional witness (not a closed non-vacuity witness: `PrePassLvl1Ctx` and `PrePassGe2Ctx`
are assumed as hypotheses) on `V = 2` and `w = 2 * L + 1`, where `Fits w U` and `Fits w V` hold. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L + 1
      let P := canonicalSchedule h
      3 ≤ P.depth ∧ Fits w (2 ^ (2 * L)) ∧ Fits w 2 ∧
      (∀ (tc dv : ℕ) scheme st cnts row vals seeds u₁ S_dom S_new sl valOf valNew a s₀,
        PrePassLvl1Ctx h w 0 tc dv scheme st cnts row vals seeds u₁ S_dom S_new sl valOf valNew a
          s₀ → ∃ out s', PrePassLvl1Post h w 0 tc dv cnts vals seeds u₁ S_new valNew a s₀ out s') ∧
      (∀ (pc : ℕ) scheme st d sl u₀ S_pre S_new valNew a s₀,
        PrePassGe2Ctx h w 0 pc 2 le_rfl P.two_le_depth scheme st d sl u₀ S_pre S_new valNew a s₀ →
        ∃ out s', PrePassGe2Post h w 0 pc 2 le_rfl P.two_le_depth scheme st d sl u₀ S_pre S_new
          valNew a s₀ out s') := by
  obtain ⟨L, h, hd3⟩ := Ops.exists_validRegime_three_le_depth
  have hU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : Fits (2 * L + 1) 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right Nat.two_pos (canonical_preForest_ctx h (Nat.le_of_lt hU)).two_le_w)
  refine ⟨L, h, hd3, hU, hV, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ ctx => ?_⟩
  · obtain ⟨out, s', _, _, _, _, hp⟩ := (subtreePrePass_lvl1_spec ctx).2.exists_eq
    exact ⟨out, s', hp⟩
  · obtain ⟨out, s', _, _, _, _, hp⟩ := (subtreePrePass_ge2_spec ctx).2.exists_eq
    exact ⟨out, s', hp⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
