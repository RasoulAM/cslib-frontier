/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Harvest
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Prep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1LeafScan

/-!
# Subtree Pre-Pass: Shared Stage Sub-Programs (`SubtreePrePass.ExecSteps`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the intermediate stage records, three deterministic
(`0` `rand` calls) `Memory.Prog` stages, and shared list/frame helpers composed by
the unified subtree pre-pass (separated to keep each module well below the file-length cap):

1. **Stage records and sub-programs**: `prePassEmitEnv`, `PrePassPhase1Out` (`7` words),
   `PrePassPhase2Out` (`30` words), `prePassRouteAndRecordProg` (routing a `PrePassLvl1Key` and
   staging `workPath[1..depth, 0..1]`), `prePassPhase2Prog` (building `SlotDecodeCfg`, computing
   `valLowBitsOf h` and its mask via `harvestLowMaskProg`, reading `delLeaf`/`delId`, optionally
   running `probeDelValLvl1Prog` at `ℓ₀ < 2, opMode = 2`, and optionally emitting the fresh
   `oldCode = 0` item), and `prePassTailProg` (composing `harvestInnerGenProg`,
   `readDescCbbCapProg` at `depth`, and `harvestLeavesGenProg` with `stageVals = 1`), each with a
   non-exposed safety domain and uniform `RealizesBounded .exact` (`work = 0`) certificate.
2. **Shared helpers and canonical specifications**: `PrePassDelSpecAt`, `prePassFreshList`,
   `prePassFreshLow`, `PrePassFreshSpec`, `PrePassTailCtx`, list-append and `LeafHarvestFrame`
   slice helper, and canonical `Memory.FramedTriple` specs `prePassRouteAndRecord_spec`,
   `prePassPhase2_spec`, and `prePassTail_spec`.

## Main definitions

* `SubtreePrePass.prePassEmitEnv`: reducible projection assembling `EmitCoordEnv` from
  `PrePassEnv` with item stride `6 * descFieldBits + 1`.
* `SubtreePrePass.PrePassPhase1Out`, `SubtreePrePass.encPrePassPhase1Out`,
  `SubtreePrePass.PrePassPhase2Out`, `SubtreePrePass.encPrePassPhase2Out`: `7`-word and `30`-word
  intermediate stage records and their faithful register encodings.
* `SubtreePrePass.prePassRouteAndRecordProg`, `SubtreePrePass.PrePassRouteAndRecordPre`:
  non-exposed route-and-record stage and its non-exposed safety domain.
* `SubtreePrePass.prePassPhase2Prog`, `SubtreePrePass.PrePassPhase2Pre`: non-exposed
  environment/probe/fresh-emit stage and its non-exposed safety domain.
* `SubtreePrePass.prePassTailProg`, `SubtreePrePass.PrePassTailPre`,
  `SubtreePrePass.PrePassTailCtx`: non-exposed inner-plus-leaf harvest tail stage, its non-exposed
  safety domain, and its bundled context.
* `SubtreePrePass.PrePassDelSpecAt`, `SubtreePrePass.prePassFreshList`,
  `SubtreePrePass.prePassFreshLow`, `SubtreePrePass.PrePassFreshSpec`: deletion-target predicate
  and optional fresh-item (`oldCode = 0`) list, low-bit payload, and specification.

## Main results

* `realizesBounded_prePassRouteAndRecord`, `realizesBounded_prePassPhase2`,
  `realizesBounded_prePassTail`: uniform `RealizesBounded .exact` (`work = 0`) certificates.
* `prePass_len_eq_card_of_nodup`, `prePass_rec_append_ok`, `prePass_del_iff_of_spec`,
  `prePass_fbo_le_rootPoolOff`, `prePass_qmod_sub`, `prePass_leafFrame_mid`: shared emitted-list,
  deletion-flag, offset, and frame helpers.
* `prePassRouteAndRecord_spec`, `prePassPhase2_spec`, `prePassTail_spec`: canonical
  `Memory.FramedTriple` specifications for the three shared stages.

## Implementation notes

* `prePassTailProg` reads `idBits depth` via `readDescCbbCapProg` (`48` memory ops) instead of
  adding a `71`st word to `PrePassEnv`.
* Section 3 closes with an unconditional `private example` from
  `SubtreeHarvest.exists_canonical_desc_witness` (`U = V = 2 ^ (2 * L)` at `w = 2 * L`) checking
  `recordAncNodes_spec` at `ℓ₀ = 3` (lifted through `PrePassBitFrame.of_path` and
  `PrePassBitFrame.to_coreModifies`), `prePassForestPot = rootForestPot`, `prePassFp` `.valStore`
  disjointness at `ℓ₀ = 2` via `leafHarvest_valBits_disjoint`, and the four `RealizesBounded`
  certificates.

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
open BitPackedArray Bitstream DeleteOps DfsCoordSpec DfsLevelDesc Layout LeafMinimap LeafSpillover
open Ops PathCheck RootPool RootStorage SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace
open UpdateOps ValPerm
open Cslib.DataStructure.StateTransitionSpec (clientResult_pure clientState_pure)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

private abbrev esRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev esSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-! ## Section 1: Stage Records, Programs, and `RealizesBounded` Certificates -/

private abbrev mkDecIn (e : PrePassEnv) (lvl0 rootU1 subRoot : ℕ) : BuildSlotDecodeInput :=
  let ns := e.qe.coordOne.sub.ns
  ⟨lvl0, rootU1, subRoot, ns.ls.depth, ns.ls.cumBranchBitsDepth, ns.ip.descBaseOff,
    ns.ip.descFieldBits, e.extTabBitOff, e.extTabCap, ns.ip.payloadBaseOff,
    ns.ls.leafSlotsBaseOff, ns.ls.mm.nLeaf, ns.sp.memBits, e.qe.coordOne.fe⟩

private abbrev mkWpHdr (e : PrePassEnv) : BitAccess :=
  let ip := e.qe.coordOne.sub.ns.ip
  ⟨ip.streamBase, e.workPathOff, ip.descFieldBits, ip.w⟩

/-- Assemble `EmitCoordEnv` from `PrePassEnv` with stride `6 * descFieldBits + 1`. -/
abbrev prePassEmitEnv (e : PrePassEnv) (lvl0 subRoot lv : ℕ) : EmitCoordEnv :=
  let ip := e.qe.coordOne.sub.ns.ip
  ⟨e.qe.coordOne.sub.descEnv,
    ⟨ip.w, ip.streamBase, e.itemsBitOff, ip.descFieldBits, 6 * ip.descFieldBits + 1⟩,
    lvl0, subRoot, lv⟩

/-- `7`-word output of the pre-pass routing/prefix stage. -/
structure PrePassPhase1Out where
  /-- Enclosing level-`1` root index. -/
  rootU1 : ℕ
  /-- Subtree root index at level `ℓ₀`. -/
  subRoot : ℕ
  /-- Nonzero iff a fresh `oldCode = 0` item is to be emitted before harvesting. -/
  hasFresh : ℕ
  /-- Fresh item's level-`ℓ₀` compressed ID (when `hasFresh ≠ 0`). -/
  fId0 : ℕ
  /-- Fresh item's level-`ℓ₀` quotient (when `hasFresh ≠ 0`). -/
  fQ0 : ℕ
  /-- Fresh item's full value (when `hasFresh ≠ 0`). -/
  fVal : ℕ
  /-- Deleted key's level-`1` compressed ID (used at `ℓ₀ = 1, opMode = 2`). -/
  delId1 : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `PrePassPhase1Out`. -/
word_enc_structure encPrePassPhase1Out : PrePassPhase1Out where
  rootU1 : wordWords, subRoot : wordWords, hasFresh : wordWords, fId0 : wordWords,
  fQ0 : wordWords, fVal : wordWords, delId1 : wordWords
instance : WordEncoding PrePassPhase1Out := ⟨7, encPrePassPhase1Out⟩

/-- `30`-word output of `prePassPhase2Prog` (`SlotDecodeCfg` [24] + `6` scalars). -/
structure PrePassPhase2Out where
  /-- Canonical slot-decoding configuration for `(ℓ₀, rootU1, subRoot)`. -/
  dec : SlotDecodeCfg
  /-- Low-value bit width `valLowBitsOf h = min valBits memBits`. -/
  lv : ℕ
  /-- Staged `workPath[depth, 0]` (deleted key's leaf index at `opMode = 2`). -/
  delLeaf : ℕ
  /-- Staged `workPath[depth, 1]` (deleted key's leaf ID at `opMode = 2`). -/
  delId : ℕ
  /-- Deleted key's full value at `ℓ₀ = 1, opMode = 2`, else `0`. -/
  delVal : ℕ
  /-- Item-buffer cursor after optional fresh-item emission (`0` or `1`). -/
  emit0 : ℕ
  /-- Low `lv` bits of the fresh item's value (`0` when `hasFresh = 0`). -/
  freshValLow : ℕ
  deriving DecidableEq

/-- Faithful `30`-word register encoding of `PrePassPhase2Out`. -/
word_enc_structure encPrePassPhase2Out : PrePassPhase2Out where
  dec : encSlotDecodeCfg, lv : wordWords, delLeaf : wordWords, delId : wordWords,
  delVal : wordWords, emit0 : wordWords, freshValLow : wordWords
instance : WordEncoding PrePassPhase2Out := ⟨30, encPrePassPhase2Out⟩

/-- Non-exposed stage routing a `PrePassLvl1Key` to level `1` and recording
`workPath[1..depth, 0..1]`. -/
def prePassRouteAndRecordProg (inp : PrePassInput) : Memory.Prog PrePassPhase1Out := do
  let c1 ← routeToCoordOneProg (inp.env.qe.routeZeroEnv, inp.args)
  let c0 ← recordPathFromCoordOneProg ((inp.env.qe.coordOne.sub, inp.args.lvl0), c1)
  if inp.args.opMode = 1 then
    pure ⟨c1.node, c0.node, 1, c0.id, c0.quot, inp.args.insVal, c1.id⟩
  else
    pure ⟨c1.node, c0.node, 0, 0, 0, 0, c1.id⟩

/-- Non-exposed safety domain for `prePassRouteAndRecordProg`. -/
def PrePassRouteAndRecordPre (w : ℕ) (inp : PrePassInput) (s : Memory.State) : Prop :=
  let pR := routeToCoordOneProg (inp.env.qe.routeZeroEnv, inp.args)
  2 ≤ w ∧ RouteToCoordOnePre w (inp.env.qe.routeZeroEnv, inp.args) s ∧
  RecordPathFromCoordOnePre w ((inp.env.qe.coordOne.sub, inp.args.lvl0), esRes s pR) (esSt s pR)

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `prePassRouteAndRecordProg`. -/
theorem realizesBounded_prePassRouteAndRecord :
    RealizesBounded .exact prePassRouteAndRecordProg encode encode PrePassRouteAndRecordPre
      (fun _ _ => 0) := by
  realize [realizesBounded_routeToCoordOne, realizesBounded_recordPathFromCoordOne]
  all_goals
    obtain ⟨hw2, hrt, hrc⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hrt | exact hrc | wram_omega

private def ppMinProg : ℕ × ℕ → Memory.Prog ℕ
  | (a, b) => if a < b then pure a else pure b

private theorem ppMinProg_eq_pure (a b : ℕ) : ppMinProg (a, b) = pure (min a b) := by
  dsimp only [ppMinProg]
  by_cases hlt : a < b
  · rw [ite_eq_left hlt, Nat.min_eq_left hlt.le]
  · rw [ite_eq_right hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private theorem realizesBounded_ppMin :
    RealizesBounded .exact ppMinProg encode encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def maybeProbeProg : (ℕ × ℕ) × ProbeDelValArgs → Memory.Prog ℕ
  | ((lvl0, op), pa) =>
    if lvl0 < 2 then
      if op = 2 then probeDelValLvl1Prog pa else pure 0
    else pure 0

private theorem realizesBounded_maybeProbe :
    RealizesBounded .exact maybeProbeProg encode encode
      (fun w ((lvl0, op), pa) s => 2 ≤ w ∧ (lvl0 < 2 → op = 2 → ProbeDelValLvl1Pre w pa s))
      (fun _ _ => 0) := by
  realize [realizesBounded_probeDelValLvl1]
  all_goals
    rcases d with ⟨⟨lvl0, op⟩, pa⟩
    obtain ⟨hw2, hp⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hp (by assumption) (by assumption) | wram_omega

private def maybeEmitFreshProg : (EmitCoordEnv × ℕ) × PrePassPhase1Out → Memory.Prog (ℕ × ℕ)
  | ((em, maskLv), p1) =>
    if p1.hasFresh = 0 then pure (0, 0)
    else do
      let e1 ← emitCoordItemGenProg (em, ⟨0, p1.fId0, p1.fQ0, 0, p1.fVal⟩)
      pure (e1, p1.fVal &&& maskLv)

private theorem realizesBounded_maybeEmitFresh :
    RealizesBounded .exact maybeEmitFreshProg encode encode
      (fun w ((em, _), p1) s =>
        p1.hasFresh ≠ 0 → EmitCoordItemPre w em ⟨0, p1.fId0, p1.fQ0, 0, p1.fVal⟩ s)
      (fun _ _ => 0) := by
  realize [realizesBounded_emitCoordItemGen]
  rcases d with ⟨⟨em, _⟩, p1⟩
  dsimp only at h ⊢
  exact h (by assumption)

/-- Non-exposed stage building `SlotDecodeCfg`, computing `lv` and its low-bit mask, reading
`workPath[depth, 0..1]`, optionally probing `delVal`, and optionally emitting the fresh item. -/
def prePassPhase2Prog : PrePassInput × PrePassPhase1Out → Memory.Prog PrePassPhase2Out
  | (inp, p1) => do
    let e := inp.env
    let dec ← buildSlotDecodeCfgGenProg (mkDecIn e inp.args.lvl0 p1.rootU1 p1.subRoot)
    let lv ← ppMinProg (e.qe.coordOne.fe.valBits, e.qe.coordOne.sub.ns.sp.memBits)
    let maskLv ← harvestLowMaskProg lv
    let delLeaf ← readWorkPathNarrowProg (mkWpHdr e, (e.qe.coordOne.sub.ns.ls.depth, 0))
    let delId ← readWorkPathNarrowProg (mkWpHdr e, (e.qe.coordOne.sub.ns.ls.depth, 1))
    let delVal ← maybeProbeProg ((inp.args.lvl0, inp.args.opMode),
      ⟨e.qe.coordOne, dec.pool, e.workPathOff, p1.rootU1, p1.delId1, delLeaf, delId⟩)
    let ef ← maybeEmitFreshProg ((prePassEmitEnv e inp.args.lvl0 p1.subRoot lv, maskLv), p1)
    pure ⟨dec, lv, delLeaf, delId, delVal, ef.1, ef.2⟩

/-- Non-exposed safety domain for `prePassPhase2Prog`. -/
def PrePassPhase2Pre (w : ℕ) : PrePassInput × PrePassPhase1Out → Memory.State → Prop
  | (inp, p1), s =>
    let e := inp.env
    let pD := buildSlotDecodeCfgGenProg (mkDecIn e inp.args.lvl0 p1.rootU1 p1.subRoot)
    let s₁ := esSt s pD
    let pL := ppMinProg (e.qe.coordOne.fe.valBits, e.qe.coordOne.sub.ns.sp.memBits)
    let lv := esRes s₁ pL
    let s₂ := esSt s₁ pL
    let pM := harvestLowMaskProg lv
    let s₃ := esSt s₂ pM
    let pDL := readWorkPathNarrowProg (mkWpHdr e, (e.qe.coordOne.sub.ns.ls.depth, 0))
    let s₄ := esSt s₃ pDL
    let pDI := readWorkPathNarrowProg (mkWpHdr e, (e.qe.coordOne.sub.ns.ls.depth, 1))
    let s₅ := esSt s₄ pDI
    let pa : ProbeDelValArgs := ⟨e.qe.coordOne, (esRes s pD).pool, e.workPathOff, p1.rootU1,
      p1.delId1, esRes s₃ pDL, esRes s₄ pDI⟩
    let pP := maybeProbeProg ((inp.args.lvl0, inp.args.opMode), pa)
    3 ≤ w ∧ Fits w (6 * e.qe.coordOne.sub.ns.ip.descFieldBits + 1) ∧
    BuildSlotDecodeCfgPre w (mkDecIn e inp.args.lvl0 p1.rootU1 p1.subRoot) s ∧
    (0 < w ∧ lv ≤ w) ∧
    ReadWorkPathNarrowPre w (mkWpHdr e) e.qe.coordOne.sub.ns.ls.depth 0 s₃ ∧
    ReadWorkPathNarrowPre w (mkWpHdr e) e.qe.coordOne.sub.ns.ls.depth 1 s₄ ∧
    (inp.args.lvl0 < 2 → inp.args.opMode = 2 → ProbeDelValLvl1Pre w pa s₅) ∧
    (p1.hasFresh ≠ 0 →
      EmitCoordItemPre w (prePassEmitEnv e inp.args.lvl0 p1.subRoot lv)
        ⟨0, p1.fId0, p1.fQ0, 0, p1.fVal⟩ (esSt s₅ pP))

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `prePassPhase2Prog`. -/
theorem realizesBounded_prePassPhase2 :
    RealizesBounded .exact prePassPhase2Prog encode encode PrePassPhase2Pre
      (fun _ _ => 0) := by
  realize [realizesBounded_buildSlotDecodeCfgGen, realizesBounded_ppMin,
    realizesBounded_harvestLowMask, realizesBounded_readWorkPathNarrow,
    realizesBounded_maybeProbe, realizesBounded_maybeEmitFresh]
  all_goals
    rcases d with ⟨inp, p1⟩
    obtain ⟨hw3, hst, hdec, hlv, hdl, hdi, hpr, hem⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first
    | exact hdec
    | exact hlv.2
    | exact hdl
    | exact hdi
    | exact hpr
    | exact hem
    | omega
    | wram_omega

/-- Non-exposed tail stage running `harvestInnerGenProg`, reading `idBits depth`, and running
`harvestLeavesGenProg` with `stageVals = 1`. -/
def prePassTailProg : ((PrePassInput × PrePassPhase1Out) × PrePassPhase2Out) × ℕ → Memory.Prog ℕ
  | (((inp, p1), p2), emit2) => do
    let e := inp.env
    let ns := e.qe.coordOne.sub.ns
    let em := prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv
    let e3 ← harvestInnerGenProg ⟨ns.ip, sub3ParamsOfSub ns, em, ns.ls.depth,
      e.workPathOff, p2.dec.shiftBits, inp.args.opMode, emit2⟩
    let dd ← readDescCbbCapProg
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, ns.ls.depth⟩
    harvestLeavesGenProg ⟨ns.ls, ns.sp, em, e.chooseOff, dd.idBits, p2.dec.shiftBits,
      inp.args.opMode, p2.delLeaf, p2.delId, 1, e3⟩

/-- Non-exposed safety domain for `prePassTailProg`. -/
def PrePassTailPre (w : ℕ) :
    ((PrePassInput × PrePassPhase1Out) × PrePassPhase2Out) × ℕ → Memory.State → Prop
  | (((inp, p1), p2), emit2), s =>
    let e := inp.env
    let ns := e.qe.coordOne.sub.ns
    let em := prePassEmitEnv e inp.args.lvl0 p1.subRoot p2.lv
    let ia : HarvestInnerArgs := ⟨ns.ip, sub3ParamsOfSub ns, em, ns.ls.depth,
      e.workPathOff, p2.dec.shiftBits, inp.args.opMode, emit2⟩
    let pI := harvestInnerGenProg ia
    let s₁ := esSt s pI
    let loc : LevelDescLoc :=
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, ns.ls.depth⟩
    let pD := readDescCbbCapProg loc
    3 ≤ w ∧ Fits w (6 * ns.ip.descFieldBits + 1) ∧
    HarvestInnerPre w ia s ∧ LevelDescAccessPre w loc s₁ ∧
    HarvestLeavesPre w ⟨ns.ls, ns.sp, em, e.chooseOff, (esRes s₁ pD).idBits, p2.dec.shiftBits,
      inp.args.opMode, p2.delLeaf, p2.delId, 1, esRes s pI⟩ (esSt s₁ pD)

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `prePassTailProg`. -/
theorem realizesBounded_prePassTail :
    RealizesBounded .exact prePassTailProg encode encode PrePassTailPre (fun _ _ => 0) := by
  realize [realizesBounded_harvestInner, realizesBounded_readDescCbbCap,
    realizesBounded_harvestLeaves]
  all_goals
    rcases d with ⟨⟨⟨inp, p1⟩, p2⟩, emit2⟩
    obtain ⟨hw3, hst, hi, hd, hl⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first | exact hi | exact hd | exact hl | wram_omega

/-! ## Section 2: Shared Helpers and Stage Specifications -/

section Shared
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Length of an emitted-record list with duplicate-free keys equals its key-set cardinality. -/
theorem prePass_len_eq_card_of_nodup {P : TreeSchedule} {l : List (EmittedRec P)}
    {S : Finset (Fin P.paddedUniv)} (hnd : (l.map (·.key)).Nodup)
    (hfs : (l.map (·.key)).toFinset = S) : l.length = S.card := by
  have hc := congrArg Finset.card hfs
  rwa [List.toFinset_card_of_nodup hnd, List.length_map] at hc

/-- Concatenating two emitted-record lists with disjoint key sets and distinct `slotCodeLevel`s
preserves key and code `Nodup` and unions their key sets. -/
theorem prePass_rec_append_ok {P : TreeSchedule} {qB : ℕ} {l₁ l₂ : List (EmittedRec P)}
    {S₁ S₂ : Finset (Fin P.paddedUniv)}
    (hk1 : (l₁.map (·.key)).Nodup) (hk2 : (l₂.map (·.key)).Nodup)
    (hs1 : (l₁.map (·.key)).toFinset = S₁) (hs2 : (l₂.map (·.key)).toFinset = S₂)
    (hdk : Disjoint S₁ S₂)
    (hc1 : (l₁.map (·.code)).Nodup) (hc2 : (l₂.map (·.code)).Nodup)
    (hdc : ∀ r₁ ∈ l₁, ∀ r₂ ∈ l₂, slotCodeLevel qB r₁.code ≠ slotCodeLevel qB r₂.code) :
    ((l₁ ++ l₂).map (·.key)).Nodup ∧ ((l₁ ++ l₂).map (·.code)).Nodup ∧
    ((l₁ ++ l₂).map (·.key)).toFinset = S₁ ∪ S₂ := by
  refine ⟨?_, ?_, by rw [List.map_append, List.toFinset_append, hs1, hs2]⟩
  · rw [List.map_append]
    exact List.nodup_append.mpr ⟨hk1, hk2, fun a ha b hb he =>
      Finset.disjoint_left.mp hdk (hs1 ▸ List.mem_toFinset.mpr ha)
        (hs2 ▸ List.mem_toFinset.mpr (he ▸ hb))⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hc1, hc2, fun a ha b hb he => ?_⟩
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hb
    exact hdc r₁ hr₁ r₂ hr₂ (congrArg (slotCodeLevel qB) he)

/-- Per-level deletion-target specification linking `(op, dN, dI)` to `delSet`. -/
abbrev PrePassDelSpecAt {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S_dom delSet : Finset (Fin P.paddedUniv)) (op : ℕ) {j : ℕ} (h1j : 1 ≤ j)
    (hjd : j ≤ P.depth) (dN dI : ℕ) : Prop :=
  (op ≠ 2 ∧ delSet = ∅) ∨ (op = 2 ∧ ∃ z ∈ S_dom, delSet = {z} ∧
    dN = (seeds.nodeAt j hjd z).val ∧ dI = (seeds.idAt j h1j hjd z).val ∧
    Set.InjOn (seeds.idAt j h1j hjd) (seeds.activeAt S_dom j hjd (seeds.nodeAt j hjd z)))

/-- Discharge a harvest `del_iff` equivalence from `PrePassDelSpecAt`. -/
theorem prePass_del_iff_of_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S_dom delSet : Finset (Fin P.paddedUniv)} {op j dN dI : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth}
    (hd : PrePassDelSpecAt seeds S_dom delSet op h1j hjd dN dI)
    (v : Fin (P.numNodes j)) {x : Fin P.paddedUniv} (hx : x ∈ seeds.activeAt S_dom j hjd v) :
    (op = 2 ∧ v.val = dN ∧ (seeds.idAt j h1j hjd x).val = dI) ↔ x ∈ delSet := by
  rcases hd with ⟨hne, rfl⟩ | ⟨rfl, z, hzS, rfl, rfl, rfl, hinj⟩
  · exact ⟨fun ⟨h2, _⟩ => absurd h2 hne, fun hm => absurd hm (Finset.notMem_empty _)⟩
  · rw [Finset.mem_singleton]
    refine ⟨fun ⟨_, hv, hi⟩ => ?_, fun hxz => ?_⟩
    · have hve : v = seeds.nodeAt j hjd z := Fin.ext hv
      exact hinj (hve ▸ hx) (mem_activeAt_iff.mpr ⟨hzS, rfl⟩) (Fin.ext hi)
    · subst hxz
      exact ⟨rfl, congrArg Fin.val (mem_activeAt_iff.mp hx).2.symm, rfl⟩

/-- `fe.forestBitOff ≤ rootPoolOff fe` from `rootOff_le`. -/
theorem prePass_fbo_le_rootPoolOff (fe : RootForestEnv) : fe.forestBitOff ≤ rootPoolOff fe := by
  obtain ⟨h1, h2, h3, h4, _⟩ := rootOff_le fe
  exact h1.trans (h2.trans (h3.trans h4))

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}

/-- `Ops.queryModSet` is contained in `subtreeStepModSet`. -/
theorem prePass_qmod_sub : queryModSet h w base ⊆ subtreeStepModSet h w base :=
  Set.union_subset_union_right _ (forest_ico_subset_stream h)

/-- An in-capacity `LeafHarvestFrame` preserves every slice in
`[workBucketCntOffOf P, leafSlotsBaseOffOf h)`. -/
theorem prePass_leafFrame_mid {ℓ₀ u₀ sv e₀ e₁ : ℕ} {m₀ m : ℕ → ℕ}
    (hf : LeafHarvestFrame h w base ℓ₀ u₀ sv e₀ e₁ m₀ m)
    (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h)) {o wd : ℕ}
    (hlo : workBucketCntOffOf (canonicalSchedule h) ≤ o) (hhi : o + wd ≤ leafSlotsBaseOffOf h) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀ :=
  hf o wd (Or.inr (((canonical_harvestItemBounds h w base).slot_le_bucket he₁).trans hlo))
    (Or.inr (Or.inl (hhi.trans (Nat.le_add_right _ _))))

/-- Canonical specification of `prePassRouteAndRecordProg` (`cost ≤ depth * (maxEdgeCost P + 104)`,
frame `Ops.queryModSet`). -/
theorem prePassRouteAndRecord_spec {ℓ₀ : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {a : PrePassArgs} {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem) (h1₀ : 1 ≤ ℓ₀)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (hlvl : a.lvl0 = ℓ₀)
    (x : Fin (canonicalSchedule h).paddedUniv) (hkey : PrePassLvl1Key h w seeds a x) :
    let P := canonicalSchedule h
    let c₁ := seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let c₀ := seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x
    let p1 : PrePassPhase1Out := if a.opMode = 1 then
      ⟨c₁.node.val, c₀.node.val, 1, c₀.id.val, c₀.quot.val, a.insVal, c₁.id.val⟩
      else ⟨c₁.node.val, c₀.node.val, 0, 0, 0, 0, c₁.id.val⟩
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf P), a⟩
    PrePassRouteAndRecordPre w inp s ∧
    Memory.FramedTriple w s (prePassRouteAndRecordProg inp)
      (P.depth * (maxEdgeCost P + 104)) (queryModSet h w base) fun r s' =>
        r = p1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SeedsAndDescReady h w base seeds s'.mem ∧
        InsPathOk h w base seeds x P.depth s'.mem ∧ PathOnlyFrame h w base s.mem s'.mem := by
  intro P c₁ c₀ p1 inp
  let tl := canonicalTreeLayout h w base
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hrt_p, hrt_ft⟩ := routeToCoordOne_spec hU hfr hwf hsd x hkey
  obtain ⟨r₁, s₁, hr₁, hs₁, hrt_eq, _, hp₁, hbits₁⟩ := hrt_ft.exists_eq
  obtain ⟨hrc_p, hrc_ft⟩ := recordPathFromCoordOne_spec hU
    (hfr.trans_eq hp₁.frontier_eq.symm) hp₁.wf hp₁.ready h1₀ hℓ₀ x
  have hmul : (maxEdgeCost P + 104) * (P.depth - 1) + (maxEdgeCost P + 104) =
      P.depth * (maxEdgeCost P + 104) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1d, Nat.mul_comm]
  refine ⟨⟨(canonical_preForest_ctx h hU).two_le_w, hrt_p, ?_⟩, ?_⟩
  · dsimp only [inp, PrePassEnv.ofLayout, esRes, esSt]
    rw [show (queryEnvOf tl).routeZeroEnv = routeZeroEnvOf tl from rfl,
      hr₁, hs₁, hp₁.result_eq, hlvl]
    exact hrc_p
  · dsimp only [prePassRouteAndRecordProg, inp, PrePassEnv.ofLayout]
    refine .mono ?_
      (show 96 + maxEdgeCost P + (8 + (maxEdgeCost P + 104) * (P.depth - 1) + 0) ≤
        P.depth * (maxEdgeCost P + 104) by omega) fun _ _ q => q
    refine hrt_eq.call_eq Set.subset_union_left ?_
    rw [hp₁.result_eq, hlvl]
    refine hrc_ft.call (c₂ := 0) subset_rfl fun r₂ s₂ ⟨hp₂, hpath, hpf⟩ _ => ?_
    rw [hp₂.result_eq]
    have hpf' : PathOnlyFrame h w base s.mem s₂.mem := fun o wd hd =>
      (hpf o wd hd).trans (hbits₁ o wd)
    dsimp only [p1]
    by_cases ho : a.opMode = 1 <;>
      simp only [ho, ↓reduceIte] <;>
      exact .pure ⟨rfl, hp₂.frontier_eq.trans hp₁.frontier_eq, hp₂.wf, hp₂.ready, hpath, hpf'⟩

/-- Optional singleton `oldCode = 0` emitted-record prefix for a fresh item. -/
abbrev prePassFreshList {P : TreeSchedule} :
    Option (Fin P.paddedUniv × Fin P.valBound) → List (EmittedRec P)
  | none => []
  | some (fx, fv) => [⟨fx, 0, fv⟩]

/-- Low `lv` bits of an optional fresh item's value (`0` for `none`). -/
abbrev prePassFreshLow {P : TreeSchedule} (lv : ℕ) :
    Option (Fin P.paddedUniv × Fin P.valBound) → ℕ
  | none => 0
  | some (_, fv) => fv.val % 2 ^ lv

/-- Specification tying `PrePassPhase1Out` fresh-item fields to an optional `(key, val)` pair. -/
abbrev PrePassFreshSpec {P : TreeSchedule} (seeds : P.SeedAssignment) {ℓ₀ : ℕ}
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (freshC : ℕ)
    (p1 : PrePassPhase1Out) (fo : Option (Fin P.paddedUniv × Fin P.valBound)) : Prop :=
  match fo with
  | none => p1.hasFresh = 0
  | some (fx, fv) => p1.hasFresh ≠ 0 ∧ seeds.nodeAt ℓ₀ hℓ₀ fx = u₀ ∧
      p1.fId0 = (seeds.idAt ℓ₀ h1₀ hℓ₀ fx).val ∧ p1.fQ0 = (seeds.quotAt ℓ₀ h1₀ hℓ₀ fx).val ∧
      p1.fVal = fv.val ∧ 120 + idCompressorCostBound P ℓ₀ P.cap ≤ freshC

private theorem maybeEmitFresh_spec {ℓ₀ freshC : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {p1 : PrePassPhase1Out} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₁ : Memory.State}
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₁.frontier)
    (hwf : Memory.WellFormed w s₁) (hsd : SeedsAndDescReady h w base seeds s₁.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hfresh : PrePassFreshSpec seeds h1₀ hℓ₀ u₀ freshC p1 fo) :
    let em := canonicalEmitCoordEnv h w base ℓ₀ u₀.val
    let lv := valLowBitsOf h
    let acc₀ := prePassFreshList fo
    (p1.hasFresh ≠ 0 → EmitCoordItemPre w em ⟨0, p1.fId0, p1.fQ0, 0, p1.fVal⟩ s₁) ∧
    Memory.FramedTriple w s₁ (maybeEmitFreshProg ((em, 2 ^ lv - 1), p1)) freshC
      (queryModSet h w base) (fun ef s₂ => ef = (acc₀.length, prePassFreshLow lv fo) ∧
        prePassFreshLow lv fo < 2 ^ lv ∧ s₂.frontier = s₁.frontier ∧ Memory.WellFormed w s₂ ∧
        SeedsAndDescReady h w base seeds s₂.mem ∧
        EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₂.mem acc₀ ∧
        ItemWindowFrame h w base 0 acc₀.length s₁.mem s₂.mem) := by
  intro em lv acc₀
  cases fo with
  | none =>
    dsimp only [maybeEmitFreshProg, acc₀, prePassFreshList, prePassFreshLow]
    rw [ite_eq_left hfresh]
    exact ⟨fun hn => absurd hfresh hn,
      .pure ⟨rfl, Nat.two_pow_pos _, rfl, hwf, hsd, EmitPrefixOk.nil, fun _ _ _ => rfl⟩⟩
  | some fv =>
    rcases fv with ⟨fx, val⟩
    obtain ⟨hne, hnx, hfi, hfq, hfv, hfc⟩ := hfresh
    obtain ⟨he_p, he_ft⟩ := emitCoordItem_canonical_spec hU hfr hwf hsd h1₀ hℓ₀ hnx val
      (Nat.two_pow_pos _) (canonical_preForest_ctx h hU).wm_pos
    dsimp only [maybeEmitFreshProg, acc₀, prePassFreshList, prePassFreshLow]
    rw [ite_eq_right hne, hfi, hfq, hfv]
    refine ⟨fun _ => he_p, .mono ?_ hfc fun _ _ q => q⟩
    exact he_ft.call (c₂ := 0) subset_rfl fun _ s₂ hp _ => .pure
      ⟨Prod.ext hp.coord.result_eq (Nat.and_two_pow_sub_one_eq_mod _ _),
        Nat.mod_lt _ (Nat.two_pow_pos _), hp.coord.frontier_eq, hp.coord.wf, hp.coord.ready,
        EmitPrefixOk.nil.snoc (fun _ _ _ _ => rfl) hp.emitted,
        ItemWindowFrame.snoc_emit (e₀ := 0) (m₀ := s₁.mem) (fun _ _ _ => rfl) le_rfl
          hp.outside_eq⟩

private theorem maybeProbe_spec {lvl0 op probeC delValExp : ℕ} {pa : ProbeDelValArgs}
    {s : Memory.State}
    (hprobe : (lvl0 < 2 → op = 2 → ProbeDelValLvl1Pre w pa s ∧
        Memory.FramedTriple w s (probeDelValLvl1Prog pa) probeC ∅
          (fun r t => r = delValExp ∧ t = s)) ∧
      (¬ (lvl0 < 2 ∧ op = 2) → delValExp = 0)) :
    (lvl0 < 2 → op = 2 → ProbeDelValLvl1Pre w pa s) ∧
    Memory.FramedTriple w s (maybeProbeProg ((lvl0, op), pa)) probeC ∅
      (fun r t => r = delValExp ∧ t = s) := by
  dsimp only [maybeProbeProg]
  by_cases h1 : lvl0 < 2
  · rw [ite_eq_left h1]
    by_cases h2 : op = 2
    · rw [ite_eq_left h2]
      exact ⟨fun _ _ => (hprobe.1 h1 h2).1, (hprobe.1 h1 h2).2⟩
    · rw [ite_eq_right h2]
      exact ⟨fun _ ho => absurd ho h2, .pure ⟨(hprobe.2 fun ⟨_, ho⟩ => h2 ho).symm, rfl⟩⟩
  · rw [ite_eq_right h1]
    exact ⟨fun hl => absurd hl h1, .pure ⟨(hprobe.2 fun ⟨hl, _⟩ => h1 hl).symm, rfl⟩⟩

/-- Canonical specification of `prePassPhase2Prog` (`cost ≤ 52 + probeC + freshC`, frame
`Ops.queryModSet`). -/
theorem prePassPhase2_spec {ℓ₀ rootU1 probeC freshC delValExp : ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment} {a : PrePassArgs} {p1 : PrePassPhase1Out}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₁ : Memory.State}
    {fo : Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).valBound)}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₁.frontier)
    (hwf : Memory.WellFormed w s₁) (hsd : SeedsAndDescReady h w base seeds s₁.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hlvl : a.lvl0 = ℓ₀) (hru : p1.rootU1 = rootU1) (hsr : p1.subRoot = u₀.val)
    (hprobe :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let fb := descFieldBits P
      let pa : ProbeDelValArgs := ⟨queryCoordOneEnvOf tl, rootPoolEnv tl.fe, workPathOffOf P,
        rootU1, p1.delId1,
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) P.depth 0) fb w s₁.mem,
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) P.depth 1) fb w s₁.mem⟩
      (ℓ₀ < 2 → a.opMode = 2 → ProbeDelValLvl1Pre w pa s₁ ∧
        Memory.FramedTriple w s₁ (probeDelValLvl1Prog pa) probeC ∅
          (fun r t => r = delValExp ∧ t = s₁)) ∧
      (¬ (ℓ₀ < 2 ∧ a.opMode = 2) → delValExp = 0))
    (hfresh : PrePassFreshSpec seeds h1₀ hℓ₀ u₀ freshC p1 fo) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let fb := descFieldBits P
    let lv := valLowBitsOf h
    let acc₀ := prePassFreshList fo
    let p2Exp : PrePassPhase2Out := ⟨mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val, lv,
      readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) P.depth 0) fb w s₁.mem,
      readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) P.depth 1) fb w s₁.mem,
      delValExp, acc₀.length, prePassFreshLow lv fo⟩
    let inp : PrePassInput := ⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩
    PrePassPhase2Pre w (inp, p1) s₁ ∧
    Memory.FramedTriple w s₁ (prePassPhase2Prog (inp, p1)) (52 + probeC + freshC)
      (queryModSet h w base) fun p2 s₂ =>
        p2 = p2Exp ∧ p2.freshValLow < 2 ^ lv ∧ s₂.frontier = s₁.frontier ∧
        Memory.WellFormed w s₂ ∧ SeedsAndDescReady h w base seeds s₂.mem ∧
        EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₂.mem acc₀ ∧
        ItemWindowFrame h w base 0 acc₀.length s₁.mem s₂.mem := by
  intro P tl fb lv acc₀ p2Exp inp
  have pf := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr
  have hw3 : 3 ≤ w := (by decide : 3 ≤ 11).trans (harvest_eleven_le_w h hU)
  obtain ⟨hd_p, hd_ft⟩ := buildSlotDecodeCfg_canonical_spec (rootU1 := rootU1) (u₀ := u₀.val)
    h hU hV hfr hsd.descRep h1₀ hℓ₀
  obtain ⟨_, _, hr_d, hs_d, hd_eq, _, rfl, rfl⟩ := hd_ft.exists_eq
  obtain ⟨hdl_p, hdl_ft⟩ := readWorkPathNarrow_canonical_spec (base := base) hU hfr_f
    (le_refl P.depth) (fld := 0) (by decide)
  obtain ⟨_, _, hr_dl, hs_dl, hdl_eq, _, rfl, rfl⟩ := hdl_ft.exists_eq
  obtain ⟨hdi_p, hdi_ft⟩ := readWorkPathNarrow_canonical_spec (base := base) hU hfr_f
    (le_refl P.depth) (fld := 1) (by decide)
  obtain ⟨_, _, hr_di, hs_di, hdi_eq, _, rfl, rfl⟩ := hdi_ft.exists_eq
  obtain ⟨hpr_p, hpr_ft⟩ := maybeProbe_spec hprobe
  obtain ⟨_, _, _, hs_pr, hpr_eq, _, rfl, rfl⟩ := hpr_ft.exists_eq
  have hem := maybeEmitFresh_spec hU hfr hwf hsd h1₀ hℓ₀ hfresh
  let e := PrePassEnv.ofLayout tl (chooseTabOffOf P)
  have hdec_in : mkDecIn e ℓ₀ rootU1 u₀.val = BuildSlotDecodeInput.ofLayout tl ℓ₀ rootU1 u₀.val :=
    rfl
  have hwp_eq : mkWpHdr e = ⟨tl.mm.streamBase, workPathOffOf P, tl.dfs.descFieldBits, w⟩ := rfl
  have hdp_eq : e.qe.coordOne.sub.ns.ls.depth = P.depth := rfl
  refine ⟨⟨hw3, pf.fits_stride, ?_⟩, ?_⟩
  · dsimp only [inp, esRes, esSt]
    rw [hlvl, hru, hsr, hdec_in, hr_d, hs_d, ppMinProg_eq_pure, clientResult_pure,
      clientState_pure, harvestLowMaskProg_eq_pure, clientState_pure, hwp_eq, hdp_eq,
      hr_dl, hs_dl, hr_di, hs_di,
      show e.qe.coordOne = queryCoordOneEnvOf tl from rfl,
      show (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val).pool = rootPoolEnv tl.fe from rfl,
      show e.workPathOff = workPathOffOf P from rfl, hs_pr]
    exact ⟨hd_p, ⟨pf.w_pos, valLowBitsOf_le_w h hV⟩, hdl_p, hdi_p, hpr_p, hem.1⟩
  · dsimp only [prePassPhase2Prog, inp]
    rw [hlvl, hru, hsr]
    refine .mono ?_
      (show 48 + (2 + (2 + (probeC + (freshC + 0)))) ≤ 52 + probeC + freshC by omega)
      fun _ _ q => q
    refine hd_eq.call_eq (Set.empty_subset _) ?_
    rw [ppMinProg_eq_pure, pure_bind, harvestLowMaskProg_eq_pure, pure_bind]
    exact hdl_eq.call_eq (Set.empty_subset _) (hdi_eq.call_eq (Set.empty_subset _)
      (hpr_eq.call_eq (Set.empty_subset _) (hem.2.call (c₂ := 0) subset_rfl
        fun _ _ ⟨hef, hlt, hfr', hwf', hsd', hok, hwin⟩ _ => by
          rw [hef]
          exact .pure ⟨rfl, hlt, hfr', hwf', hsd', hok, hwin⟩)))

/-- Bundled canonical context for `prePassTail_spec`. -/
structure PrePassTailCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ rootU1 tc : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (row mem_base : ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (p1 : PrePassPhase1Out) (p2 : PrePassPhase2Out)
    (acc₂ : List (EmittedRec (canonicalSchedule h))) (s₃ : Memory.State) : Prop where
  /-- Key universe fits weakly in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-universe bound required by `harvestLeaves_spec`. -/
  v_lt : V < 2 ^ w
  /-- Full canonical layout lies below `s₃.frontier`. -/
  fr : base + totalSpaceWords h w ≤ s₃.frontier
  /-- Entry state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₃
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready in `s₃.mem`. -/
  ready : SeedsAndDescReady h w base seeds s₃.mem
  /-- Argument `lvl0` matches `ℓ₀`. -/
  lvl_eq : a.lvl0 = ℓ₀
  /-- Stage-1 `subRoot` matches `u₀.val`. -/
  sr_eq : p1.subRoot = u₀.val
  /-- Stage-2 `dec` matches `mkCanonicalSlotDecodeCfg`. -/
  dec_eq : p2.dec = mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val
  /-- Stage-2 `lv` matches `valLowBitsOf h`. -/
  lv_eq : p2.lv = valLowBitsOf h
  /-- Initial emitted item-buffer prefix `acc₂` is valid in `s₃.mem`. -/
  prefix_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₃.mem acc₂
  /-- Shared leaf minimap lookup tables hold in `s₃.mem`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₃.mem
  /-- Persistent Pascal binomial table `chooseTab` holds in `s₃.mem`. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h w base).mm
    (canonicalTreeLayout h w base).mmRep (chooseTabOffOf (canonicalSchedule h)) s₃.mem
  /-- Enclosing level-`1` root-subtree representation on `coreView h w base mem_base`. -/
  sub_rep : RootSubtreeRep (canonicalSchedule h) w scheme st
    ((canonicalSchedule h).ancestorAt h1₀ u₀) tc ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
      ((canonicalSchedule h).ancestorAt h1₀ u₀)).get (coreView h w base mem_base)) row
  /-- Metadata and leaf-header slices in `[metaRegionOffOf, workTmpHdrOffOf)` match `mem_base`. -/
  mid_eq : ∀ o wd, metaRegionOffOf (canonicalSchedule h) ≤ o →
    o + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w mem_base
  /-- Inner-payload slices in `[payloadBaseOffOf h, leafSlotsBaseOffOf h)` match `mem_base`. -/
  pay_eq : ∀ o wd, payloadBaseOffOf h ≤ o → o + wd ≤ leafSlotsBaseOffOf h →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w mem_base
  /-- Leaf-slot slices in `[leafSlotsBaseOffOf h, layoutTotalBits h)` match `mem_base`. -/
  leaf_eq : ∀ o wd, leafSlotsBaseOffOf h ≤ o → o + wd ≤ layoutTotalBits h →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₃.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w mem_base
  /-- Semantic agreement of every inner table in `P.InSubtree ℓ₀ u₀`. -/
  inner_sem : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt h2j) hlt.le v
      (st.inner j h2j hlt v).table.tableMeta.dom (st.inner j h2j hlt v).table.query
  /-- Semantic agreement of every leaf in `P.InSubtree ℓ₀ u₀ P.depth`. -/
  leaf_sem : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl v (st.leaves v).dom ((st.leaves v).query scheme)
  /-- Per-level inner deletion-target specification against `workPath[j, 0..1]`. -/
  inner_del : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth), ℓ₀ ≤ j →
    let tl := canonicalTreeLayout h w base
    let fb := descFieldBits (canonicalSchedule h)
    PrePassDelSpecAt seeds S_dom delSet a.opMode (Nat.one_le_of_lt h2j) hlt.le
      (readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j 0) fb w s₃.mem)
      (readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j 1) fb w s₃.mem)
  /-- Leaf deletion-target specification against `(p2.delLeaf, p2.delId)`. -/
  leaf_del : PrePassDelSpecAt seeds S_dom delSet a.opMode
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl p2.delLeaf p2.delId
  /-- Existing prefix plus inner-and-leaf target keys fit in `workMaxSubtreeItems P`. -/
  cap : acc₂.length + ((seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
    max 2 ℓ₀ ≤ sl x ∧ sl x ≤ (canonicalSchedule h).depth ∧ x ∉ delSet).card ≤
    workMaxSubtreeItems (canonicalSchedule h)

private theorem tail_tgt_split {P : TreeSchedule} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth)
    (A delSet : Finset (Fin P.paddedUniv)) (sl : Fin P.paddedUniv → ℕ) :
    let tI := A.filter fun x => max 2 ℓ₀ ≤ sl x ∧ sl x < P.depth ∧ x ∉ delSet
    let tL := A.filter fun x => P.depth ≤ sl x ∧ sl x < P.depth + 1 ∧ x ∉ delSet
    let t := A.filter fun x => max 2 ℓ₀ ≤ sl x ∧ sl x ≤ P.depth ∧ x ∉ delSet
    Disjoint tI tL ∧ tI ∪ tL = t ∧ tI.card + tL.card = t.card := by
  intro tI tL t
  have hd2 := P.two_le_depth
  have hd : Disjoint tI tL := Finset.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tI, tL, Finset.mem_filter] at h1 h2
    omega
  have hu : tI ∪ tL = t := by
    ext x
    simp only [tI, tL, t, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm => hm.elim (fun ⟨a, b, c, d⟩ => ⟨a, b, c.le, d⟩)
        (fun ⟨a, b, c, d⟩ => ⟨a, by omega, by omega, d⟩),
      fun ⟨a, b, c, d⟩ => if hlt : sl x < P.depth then Or.inl ⟨a, b, hlt, d⟩
        else Or.inr ⟨a, by omega, by omega, d⟩⟩
  exact ⟨hd, hu, by rw [← Finset.card_union_of_disjoint hd, hu]⟩

private theorem tail_combine_post {ℓ₀ rootU1 e3 len : ℕ} (h1₀ : 1 ≤ ℓ₀)
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {tI tL tgt : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {acc₂ rIn : List (EmittedRec (canonicalSchedule h))} {s₃ s_i s' : Memory.State}
    (hU : U ≤ 2 ^ w) (hdisj : Disjoint tI tL) (hun : tI ∪ tL = tgt)
    (hcap_lf : (acc₂ ++ rIn).length + tL.card ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hfr_i : s_i.frontier = s₃.frontier) (hsd_i : SeedsAndDescReady h w base seeds s_i.mem)
    (he3 : e3 = (acc₂ ++ rIn).length)
    (hw_i : ItemWindowFrame h w base acc₂.length e3 s₃.mem s_i.mem)
    (hnk_i : (rIn.map (·.key)).Nodup) (hnc_i : (rIn.map (·.code)).Nodup)
    (hfs_i : (rIn.map (·.key)).toFinset = tI)
    (hrec_i : ∀ rc ∈ rIn, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (max 2 ℓ₀)
      (canonicalSchedule h).depth True valOf s_i.mem rc)
    (hp_l : HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 0 (canonicalSchedule h).depth
      ((canonicalSchedule h).depth + 1) (1 ≠ 0) seeds u₀ tL valOf (acc₂ ++ rIn) s_i len s')
    (hw_l : LeafHarvestFrame h w base ℓ₀ u₀.val 1 (acc₂ ++ rIn).length len s_i.mem s'.mem) :
    let P := canonicalSchedule h
    s'.frontier = s₃.frontier ∧ Memory.WellFormed w s' ∧
    SeedsAndDescReady h w base seeds s'.mem ∧ len ≤ workMaxSubtreeItems P ∧
    LeafHarvestFrame h w base ℓ₀ u₀.val 1 acc₂.length len s₃.mem s'.mem ∧
    ∃ recs : List (EmittedRec P),
      len = acc₂.length + recs.length ∧ (recs.map (·.key)).Nodup ∧
      (recs.map (·.code)).Nodup ∧ (recs.map (·.key)).toFinset = tgt ∧
      EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s'.mem (acc₂ ++ recs) ∧
      ∀ rc ∈ recs, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (max 2 ℓ₀) (P.depth + 1) True
        valOf s'.mem rc := by
  intro P
  have hib := canonical_harvestItemBounds h w base
  have hd2 := P.two_le_depth
  obtain ⟨rLf, hl_l, hnk_l, hnc_l, hfs_l, hok_l, hrec_l⟩ := hp_l.emitted
  have hlen_le : len ≤ workMaxSubtreeItems P :=
    hl_l.trans_le
      ((Nat.add_le_add_left (prePass_len_eq_card_of_nodup hnk_l hfs_l).le _).trans hcap_lf)
  obtain ⟨hnk, hnc, hfs⟩ := prePass_rec_append_ok hnk_i hnk_l hfs_i hfs_l hdisj hnc_i hnc_l
    fun r₁ h1 r₂ h2 => Nat.ne_of_lt ((hrec_i r₁ h1).lvl_range.2.trans_le
      (hrec_l r₂ h2).lvl_range.1)
  have hle_app : acc₂.length ≤ (acc₂ ++ rIn).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have hlf : LeafHarvestFrame h w base ℓ₀ u₀.val 1 acc₂.length len s₃.mem s'.mem :=
    fun o wd hdi hdl =>
      (hw_l o wd (hdi.imp (·.trans (hib.slot_mono hle_app)) id) hdl).trans
        (hw_i o wd (hdi.imp id ((hib.slot_mono (by omega)).trans ·)))
  refine ⟨hp_l.frontier_eq.trans hfr_i, hp_l.wf, hp_l.ready, hlen_le, hlf, rIn ++ rLf,
    by rw [hl_l, List.length_append, List.length_append, Nat.add_assoc],
    hnk, hnc, hfs.trans hun, by rwa [← List.append_assoc], fun rc hrc => ?_⟩
  rcases List.mem_append.mp hrc with h1 | h2
  · have ht := (hrec_i rc h1).congr_below_leaf h1₀ hℓ₀ u₀.isLt le_rfl hsd_i.descRep
      (fun _ h0 => absurd h0 (Nat.lt_irrefl 0))
      (fun _ _ hu =>
        let r := canonical_region_order h
        hw_l.below_items (hu.trans
          ((canonical_preForest_ctx h hU).desc_le_wait.trans
            (r.w_m.trans (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans
              (r.lsh_lt_wth.le.trans hib.wth_le_items))))))))
      (fun _ _ hlo hhi => prePass_leafFrame_mid hw_l hlen_le (hib.bucket_le_forest.trans
        ((prePass_fbo_le_rootPoolOff (canonicalTreeLayout h w base).fe).trans hlo)) hhi)
    exact ⟨ht.val_eq, ht.active, ⟨ht.lvl_range.1, Nat.lt_succ_of_lt ht.lvl_range.2⟩, ht.low_eq⟩
  · have ht := hrec_l rc h2
    exact ⟨ht.val_eq, ht.active, ⟨(max_le hd2 hℓ₀).trans ht.lvl_range.1,
      ht.lvl_range.2⟩, fun _ => ht.low_eq Nat.one_ne_zero⟩

/-- Canonical specification of `prePassTailProg`, harvesting inner levels `[max 2 ℓ₀, depth)` and
leaves (`stageVals = 1`) into `acc₂ ++ recs`. -/
theorem prePassTail_spec {ℓ₀ rootU1 tc : ℕ} {h1₀ : 1 ≤ ℓ₀}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {row mem_base : ℕ → ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {a : PrePassArgs} {p1 : PrePassPhase1Out} {p2 : PrePassPhase2Out}
    {acc₂ : List (EmittedRec (canonicalSchedule h))} {s₃ : Memory.State}
    (tcx : PrePassTailCtx h w base ℓ₀ rootU1 tc h1₀ hℓ₀ scheme st row mem_base seeds u₀ S_dom
      delSet sl valOf a p1 p2 acc₂ s₃) :
    let P := canonicalSchedule h
    let tgt := (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
      max 2 ℓ₀ ≤ sl x ∧ sl x ≤ P.depth ∧ x ∉ delSet
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w base) (chooseTabOffOf P), a⟩
    let arg := (((inp, p1), p2), acc₂.length)
    PrePassTailPre w arg s₃ ∧
    Memory.FramedTriple w s₃ (prePassTailProg arg)
      (harvestInnerCost P ℓ₀ + (48 + harvestLeavesCost P ℓ₀ 1)) (subtreeStepModSet h w base)
      fun len s' => s'.frontier = s₃.frontier ∧ Memory.WellFormed w s' ∧
        SeedsAndDescReady h w base seeds s'.mem ∧ len ≤ workMaxSubtreeItems P ∧
        LeafHarvestFrame h w base ℓ₀ u₀.val 1 acc₂.length len s₃.mem s'.mem ∧
        ∃ recs : List (EmittedRec P),
          len = acc₂.length + recs.length ∧ (recs.map (·.key)).Nodup ∧
          (recs.map (·.code)).Nodup ∧ (recs.map (·.key)).toFinset = tgt ∧
          EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s'.mem (acc₂ ++ recs) ∧
          ∀ r ∈ recs, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (max 2 ℓ₀) (P.depth + 1) True
            valOf s'.mem r := by
  intro P tgt inp arg
  let tl := canonicalTreeLayout h w base
  have hib := canonical_harvestItemBounds h w base
  have r := canonical_region_order h
  have pf := canonical_preForest_ctx h tcx.u_le
  obtain ⟨hdisj, hun, hcard⟩ := tail_tgt_split hℓ₀ (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀) delSet sl
  obtain ⟨hi_p, hi_ft⟩ := harvestInner_spec rootU1
    ⟨tcx.u_le, tcx.v_lt.le, tcx.fr, tcx.wf, tcx.ready, tcx.prefix_ok, tcx.sub_rep,
      tcx.mid_eq, tcx.pay_eq, tcx.inner_sem,
      fun j h2j hlt v ⟨h0j, _⟩ _ hx _ => prePass_del_iff_of_spec (tcx.inner_del j h2j hlt h0j) v hx,
      ((Nat.add_le_add_left ((Nat.le_add_right _ _).trans_eq hcard) _).trans tcx.cap)⟩
  obtain ⟨e3, s_i, hr_i, hs_i, hi_eq, _, hp_i, hw_i⟩ := hi_ft.exists_eq
  obtain ⟨rIn, hl_i, hnk_i, hnc_i, hfs_i, hok_i, hrec_i⟩ := hp_i.emitted
  have hli_c := prePass_len_eq_card_of_nodup hnk_i hfs_i
  have he3_eq : e3 = (acc₂ ++ rIn).length := by rw [hl_i, List.length_append]
  have hcap_lf : (acc₂ ++ rIn).length + ((seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
      (canonicalSchedule h).depth ≤ sl x ∧ sl x < (canonicalSchedule h).depth + 1 ∧
        x ∉ delSet).card ≤ workMaxSubtreeItems (canonicalSchedule h) := by
    have := tcx.cap
    omega
  have hfr_i := tcx.fr.trans_eq hp_i.frontier_eq.symm
  have hag_i := hw_i.to_agreesStatic hp_i.frontier_eq hp_i.wf
  obtain ⟨hmm_i, hch_i⟩ := pass1_tables_congr tcx.mm_rep tcx.choose_rep fun o wd hu =>
    hag_i.low_bits o wd (hu.trans ((Nat.le_add_right _ _).trans pf.desc_le_wait))
  obtain ⟨hd_p, hd_ft⟩ := prePass_readDesc_canonical tcx.u_le hfr_i hp_i.ready.descRep le_rfl
  obtain ⟨_, _, hr_d, hs_d, hd_eq, _, rfl, rfl⟩ := hd_ft.exists_eq
  obtain ⟨hl_p, hl_ft⟩ := harvestLeaves_spec rootU1 1
    ⟨tcx.u_le, tcx.v_lt, hfr_i, hp_i.wf, hp_i.ready, hok_i, hmm_i, hch_i, tcx.sub_rep,
      fun o wd h1 h2 => (hag_i.mid_bits o wd h1 h2).trans (tcx.mid_eq o wd h1 h2),
      fun o wd h1 h2 => (hw_i o wd (Or.inr ((hib.slot_le_bucket
        (he3_eq.trans_le ((Nat.le_add_right _ _).trans hcap_lf))).trans
        (hib.bucket_le_forest.trans (r.fbo_pay.trans (r.pay_sl.trans h1)))))).trans
        (tcx.leaf_eq o wd h1 h2),
      tcx.leaf_sem, fun v _ _ hx _ => prePass_del_iff_of_spec tcx.leaf_del v hx, hcap_lf⟩
  rw [ite_eq_right Nat.one_ne_zero] at hl_ft
  let e := PrePassEnv.ofLayout tl (chooseTabOffOf P)
  refine ⟨⟨(by decide : 3 ≤ 11).trans (harvest_eleven_le_w h tcx.u_le), pf.fits_stride, ?_⟩, ?_⟩
  · dsimp only [arg, inp, esRes, esSt]
    rw [tcx.lvl_eq, tcx.sr_eq, tcx.dec_eq, tcx.lv_eq,
      show (⟨e.qe.coordOne.sub.ns.ip, sub3ParamsOfSub e.qe.coordOne.sub.ns,
          prePassEmitEnv e ℓ₀ u₀.val (valLowBitsOf h), e.qe.coordOne.sub.ns.ls.depth, e.workPathOff,
          (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val).shiftBits, a.opMode,
          acc₂.length⟩ : HarvestInnerArgs) =
        ⟨innerParamsOf tl, sub3ParamsOf tl, canonicalEmitCoordEnv h w base ℓ₀ u₀.val, P.depth,
          workPathOffOf P, P.idBits ℓ₀ / 4, a.opMode, acc₂.length⟩ from rfl,
      hr_i, hs_i,
      show (⟨e.qe.coordOne.sub.ns.ip.streamBase, e.qe.coordOne.sub.ns.ip.descBaseOff,
          e.qe.coordOne.sub.ns.ip.descFieldBits, e.qe.coordOne.sub.ns.ip.w,
          e.qe.coordOne.sub.ns.ls.depth⟩ : LevelDescLoc) =
        ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, P.depth⟩ from rfl,
      hr_d, hs_d, he3_eq]
    simp only [ite_eq_left (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)]
    exact ⟨hi_p, hd_p, hl_p⟩
  · dsimp only [prePassTailProg, arg, inp]
    rw [tcx.lvl_eq, tcx.sr_eq, tcx.dec_eq, tcx.lv_eq]
    refine hi_eq.call_eq prePass_qmod_sub (hd_eq.call_eq (Set.empty_subset _) ?_)
    simp only [he3_eq, ite_eq_left (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)]
    exact hl_ft.mono le_rfl fun _ _ ⟨hp_l, hw_l⟩ =>
      tail_combine_post h1₀ tcx.u_le hdisj hun hcap_lf hp_i.frontier_eq hp_i.ready he3_eq hw_i
        hnk_i hnc_i hfs_i hrec_i hp_l hw_l

end Shared

/-! ## Section 3: Unconditional Canonical Witness -/

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s' : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      let u₂ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
      4 ≤ P.depth ∧
      ModifiesStore (prePassFp h 3 3 u₃) (coreView h w 0 s.mem) (coreView h w 0 s'.mem) ∧
      prePassForestPot tl.fe (rootCountsOf tl.fe s.mem) s.mem = rootForestPot tl.fe s.mem ∧
      (∀ v : Fin (P.numNodes P.depth), ¬ P.InSubtree 2 u₂ P.depth v →
        Disjoint (nodeSpanWith h .seeds P.depth v.val .payload).bits
          ((prePassFp h 2 3 u₂).bits .valStore)) ∧
      RealizesBounded .exact recordAncNodesProg encode encode RecordAncNodesPre (fun _ _ => 0) ∧
      RealizesBounded .exact prePassRouteAndRecordProg encode encode PrePassRouteAndRecordPre
        (fun _ _ => 0) ∧
      RealizesBounded .exact prePassPhase2Prog encode encode PrePassPhase2Pre (fun _ _ => 0) ∧
      RealizesBounded .exact prePassTailProg encode encode PrePassTailPre (fun _ _ => 0) := by
  obtain ⟨L, h, s, hd4, _, hfr, hwf, hdesc, _⟩ := exists_canonical_desc_witness
  let P := canonicalSchedule h
  let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
  let u₂ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
  obtain ⟨_, hft⟩ := recordAncNodes_spec (w := 2 * L) (base := 0) le_rfl hfr hwf hdesc
    (by decide : 1 ≤ 3) ((by decide : 3 ≤ 4).trans hd4) u₃
  obtain ⟨_, s', _, _, _, hmod, _, _, _, _, hpf⟩ := hft.exists_eq
  have hcm := (PrePassBitFrame.of_path (ℓ₀ := 3) (op := 3) (u₀ := u₃) hpf).to_coreModifies
    ((by decide : 3 ≤ 4).trans hd4)
    (hmod.mono ((forest_ico_subset_stream h).trans Set.subset_union_right)) hfr
  obtain ⟨_, hds₂⟩ := leafHarvest_valBits_disjoint h (w := 0) (base := 0) P.two_le_depth u₂ 1
  refine ⟨L, h, s, s', hd4, hcm, rfl, fun v hnot => ?_, realizesBounded_recordAncNodes,
    realizesBounded_prePassRouteAndRecord, realizesBounded_prePassPhase2,
    realizesBounded_prePassTail⟩
  have hv := hds₂ (seedPort := .seeds) P.depth P.two_le_depth le_rfl v (Or.inr (Or.inr hnot))
  dsimp only [prePassFp] at hv ⊢
  rw [ite_eq_right Nat.one_ne_zero] at hv
  rw [ite_eq_right (by decide : ¬ (2 ≤ 2 ∧ 3 = 1)), Set.empty_union]
  exact hv

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
