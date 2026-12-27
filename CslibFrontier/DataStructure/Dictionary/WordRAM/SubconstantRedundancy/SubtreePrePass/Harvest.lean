/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Unified Subtree Harvest: Root and Inner Levels

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Re-exports `SubtreePrePass.HarvestCommon` and provides the
`TreeMemRep`-free level-1 root harvest (`harvestRootGenProg`, 35 words) and inner-level harvest
(`harvestInnerGenProg`, 31 words, covering `max 2 ℓ₀ ≤ j < depth`), both certified with
`RealizesBounded .exact` (`work = 0`) and `Memory.FramedTriple` in frame `Ops.queryModSet`.

## Main definitions

* `SubtreePrePass.HarvestRootArgs`, `SubtreePrePass.encHarvestRootArgs`,
  `SubtreePrePass.harvestRootCost`, `SubtreePrePass.harvestRootGenProg`,
  `SubtreePrePass.HarvestRootPre`, `SubtreePrePass.HarvestRootCtx`: 35-word level-1 root harvest.
* `SubtreePrePass.HarvestInnerArgs`, `SubtreePrePass.encHarvestInnerArgs`,
  `SubtreePrePass.harvestInnerCost`, `SubtreePrePass.harvestInnerGenProg`,
  `SubtreePrePass.HarvestInnerPre`, `SubtreePrePass.HarvestInnerCtx`: 31-word inner-level harvest.

## Main results

* `realizesBounded_harvestRoot`, `harvestRoot_spec`, `realizesBounded_harvestInner`,
  `harvestInner_spec`: `RealizesBounded .exact` (`work = 0`) and canonical `Memory.FramedTriple`
  specifications for level-1 root and inner-level harvesting.

## Implementation notes

* Both stages read live primary-bank seeds (`useAlt = 0`) via `SeedsAndDescReady` and impose no
  lower bound on `tc` or subtree cardinality (supporting relaxed-size level-1 roots
  `nLow 1 - 2 * delta 1 ≤ len ≤ nHigh 1` during global rehash). Only the target subtree is scanned;
  overflow buckets `[P.numNodes 1, 2 * P.numNodes 1)` are untouched.
* `harvestRoot_spec` and `harvestInner_spec` keep `HarvestedRecOk` on `s₀.mem` inside loops and
  transport once at exit via `HarvestedRecOk.congr_below_leaf`. When `P.depth = 2` or
  `ℓ₀ = P.depth`, `harvestInnerGenProg` runs zero iterations (`harvestInnerCost P ℓ₀ = 0`).
* Section 3 records an unconditional closed `private example` from
  `SubtreeHarvest.exists_canonical_desc_witness` exercising `Ops.buildNodeInnerEnv_raw_spec`,
  `harvestInnerCost P P.depth = 0`, `realizesBounded_harvestRoot`, and
  `realizesBounded_harvestInner`; `harvestRoot_spec` and `harvestInner_spec` require populated
  `RootNodeRep`/`SharedRootPoolRep` or `RootSubtreeRep` hypotheses and are not instantiated there.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
  (laneGetGenProg laneGetGenProg_eq_pure realizesBounded_laneGetGen)
open Bitstream DeleteOps DfsCoordSpec InnerStorageTable Layout Ops RootPool RootStorage
open SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace ValPerm
open Cslib.DataStructure.StateTransitionSpec (clientResult_pure clientState_pure)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

private abbrev hvRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev hvSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

section WinHelpers
variable {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 count1 lo hi res res' code : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {acc₀ : List (EmittedRec (canonicalSchedule h))}
  {keyP keyP' : Fin (canonicalSchedule h).paddedUniv → Prop} {codeP codeP' : ℕ → Prop}
  {s₀ t t' : Memory.State} {tgt : Finset (Fin (canonicalSchedule h).paddedUniv)}

private theorem HarvestRecsInv.snoc_win {x : Fin (canonicalSchedule h).paddedUniv} {D : Prop}
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi True seeds u₀ valOf acc₀ keyP codeP
      s₀.mem s₀ res t) (hwin : ItemWindowFrame h w base acc₀.length res s₀.mem t.mem)
    (hp : EmitCoordItemPost h w base ℓ₀ hℓ₀ seeds u₀ t res x code (valOf x) res' t')
    (hfk : ¬ keyP x) (hfc : ¬ codeP code)
    (hrec : HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi True valOf s₀.mem
      ⟨x, code, valOf x⟩)
    (hsucc : ∀ y, keyP' y ↔ (y = x ∧ D) ∨ keyP y) (hD : D)
    (hc_old : ∀ c, codeP c → codeP' c) (hc_new : codeP' code) :
    HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi True seeds u₀ valOf acc₀ keyP' codeP'
      s₀.mem s₀ res' t' ∧ ItemWindowFrame h w base acc₀.length res' s₀.mem t'.mem :=
  let ⟨_, hl, _⟩ := hinv.recs_ex
  ⟨hinv.snoc_stage rfl (fun _ _ _ => rfl) hp hfk hfc (fun _ hr _ => hr) hrec
    (fun y => ⟨fun h => (hsucc y).mpr (h.imp (fun he => ⟨he, hD⟩) id),
      fun h => ((hsucc y).mp h).imp And.left id⟩) hc_old hc_new,
    hp.coord.result_eq ▸ hwin.snoc_emit (hl ▸ Nat.le_add_right _ _) hp.outside_eq⟩

private theorem HarvestRecsInv.to_winPost
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi True seeds u₀ valOf acc₀ keyP codeP
      s₀.mem s₀ res t) (hwin : ItemWindowFrame h w base acc₀.length res s₀.mem t.mem)
    (hU : U ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀) (hhi : hi ≤ (canonicalSchedule h).depth)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (hcap : acc₀.length + tgt.card ≤ workMaxSubtreeItems (canonicalSchedule h))
    (htgt : ∀ x, keyP x ↔ x ∈ tgt)
    (hpool : ℓ₀ = 1 → 0 < count1 → V ≤ 2 ^ w ∧ rootU1 < (canonicalSchedule h).numNodes 1 ∧
      ∃ cnts vals, count1 ≤ cnts rootU1 ∧
        RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem) :
    HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 count1 lo hi True seeds u₀ tgt valOf acc₀ s₀ res t ∧
      ItemWindowFrame h w base acc₀.length res s₀.mem t.mem := by
  have hib := canonical_harvestItemBounds h w base
  have hst := hwin.to_agreesStatic hinv.frontier_eq hinv.wf
  have hres := (hinv.res_le_cap (fun y hy => (htgt y).mp hy) hcap).2
  obtain ⟨o1, o2, o3, o4, _⟩ := rootOff_le (canonicalTreeLayout h w base).fe
  have hp := (hib.slot_le_bucket hres).trans
    (hib.bucket_le_forest.trans (o1.trans (o2.trans (o3.trans o4))))
  exact ⟨hinv.to_stagePost htgt fun _ hok => hok.congr_below_leaf h1 hℓ₀ u₀.isLt hhi hsd₀.descRep
    hpool (fun o _ hu => hst.low_bits o _ (hu.trans (canonical_preForest_ctx h hU).desc_le_wait))
    (fun o wd hl _ => hwin o wd (Or.inr (hp.trans hl))), hwin⟩
end WinHelpers

/-! ## Section 1: Level-1 Root Harvest (`harvestRootGenProg`) -/

/-- `35`-word argument record for `harvestRootGenProg` (`RootForestEnv` [14] + `EmitCoordEnv` [17]
+ 4 scalars). -/
structure HarvestRootArgs where
  /-- Level-1 root-forest environment (`tl.fe`). -/
  fe : RootForestEnv
  /-- Emitter environment targeting `(1, u₁.val)`. -/
  emit : EmitCoordEnv
  /-- Slot-code shift width `P.idBits 1 / 4`. -/
  qB : ℕ
  /-- Operation mode (`2` skips the key matching `delId1`). -/
  opMode : ℕ
  /-- Level-1 ID of the deletion target when `opMode = 2`. -/
  delId1 : ℕ
  /-- Initial item-buffer write cursor (`acc₀.length`). -/
  emit0 : ℕ
  deriving DecidableEq

/-- Faithful `35`-word register encoding of `HarvestRootArgs`. -/
word_enc_structure encHarvestRootArgs : HarvestRootArgs where
  fe : encRootForestEnv, emit : encEmitCoordEnv, qB : wordWords, opMode : wordWords,
  delId1 : wordWords, emit0 : wordWords
instance : WordEncoding HarvestRootArgs := ⟨35, encHarvestRootArgs⟩

/-- Memory-operation cost bound for harvesting a level-1 root with `tc` active dense slots. -/
@[expose] def harvestRootCost (P : TreeSchedule) (tc : ℕ) : ℕ :=
  2 + (130 + idCompressorCostBound P 1 P.cap) * tc

private def harvestRootStepProg : ((HarvestRootArgs × RootPoolEnv) × ℕ) × ℕ → Memory.Prog ℕ
  | (((a, pe), idx), emitIdx) => do
    let kq ← readRootKeyQuotGenProg (a.fe, (a.emit.subRoot, idx))
    let isDel ← checkDelMatchProg ⟨a.opMode, 0, 0, kq.1, a.delId1⟩
    if isDel = 1 then pure emitIdx
    else do
      let val ← poolReadValGenProg (pe, (a.emit.subRoot, idx))
      let code ← packSlotCodeGenProg ⟨a.qB, 1, 0, idx⟩
      emitCoordItemGenProg (a.emit, ⟨emitIdx, kq.1, kq.2, code, val⟩)

private abbrev rEmitProg (a : HarvestRootArgs) (pe : RootPoolEnv)
    (idx idV qV emitIdx : ℕ) : Memory.Prog ℕ := do
  let val ← poolReadValGenProg (pe, (a.emit.subRoot, idx))
  let code ← packSlotCodeGenProg ⟨a.qB, 1, 0, idx⟩
  emitCoordItemGenProg (a.emit, ⟨emitIdx, idV, qV, code, val⟩)
private abbrev rEmitPre (w : ℕ) (a : HarvestRootArgs) (pe : RootPoolEnv)
    (idx idV qV emitIdx : ℕ) (t : Memory.State) : Prop :=
  let pV := poolReadValGenProg (pe, (a.emit.subRoot, idx))
  PoolPointPre w (pe, (a.emit.subRoot, idx)) t ∧ Fits w (packSlotCode a.qB 1 0 idx) ∧
  EmitCoordItemPre w a.emit ⟨emitIdx, idV, qV, packSlotCode a.qB 1 0 idx, hvRes t pV⟩ (hvSt t pV)

private def HarvestRootStepPre (w : ℕ) :
    ((HarvestRootArgs × RootPoolEnv) × ℕ) × ℕ → Memory.State → Prop
  | (((a, pe), idx), emitIdx), s =>
    let pKQ := readRootKeyQuotGenProg (a.fe, (a.emit.subRoot, idx))
    let pD := checkDelMatchProg ⟨a.opMode, 0, 0, (hvRes s pKQ).1, a.delId1⟩
    let s₂ := hvSt (hvSt s pKQ) pD
    let pV := poolReadValGenProg (pe, (a.emit.subRoot, idx))
    let pPk := packSlotCodeGenProg ⟨a.qB, 1, 0, idx⟩
    2 ≤ w ∧ RootLocalSlotPre w (a.fe, (a.emit.subRoot, idx)) s ∧
    (hvRes (hvSt s pKQ) pD ≠ 1 →
      PoolPointPre w (pe, (a.emit.subRoot, idx)) s₂ ∧ Fits w (packSlotCode a.qB 1 0 idx) ∧
      EmitCoordItemPre w a.emit ⟨emitIdx, (hvRes s pKQ).1, (hvRes s pKQ).2,
        hvRes (hvSt s₂ pV) pPk, hvRes s₂ pV⟩ (hvSt (hvSt s₂ pV) pPk))

private theorem realizesBounded_harvestRootStep :
    RealizesBounded .exact harvestRootStepProg encode encode HarvestRootStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readRootKeyQuotGen, realizesBounded_checkDelMatch,
    realizesBounded_poolReadValGen, realizesBounded_packSlotCodeGen,
    realizesBounded_emitCoordItemGen]
  all_goals
    rcases d with ⟨⟨⟨a, pe⟩, idx⟩, emitIdx⟩
    obtain ⟨hw2, hkq, hrest⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first
    | exact hw2 | exact hkq
    | (obtain ⟨hpv, hpk, hem⟩ := hrest (by assumption)
       first | exact hpv | exact hpk | exact hem)
    | wram_omega

/-- Non-exposed `Memory.Prog` harvesting all non-deleted dense slots `[0, tc)` of level-1 root
`a.emit.subRoot` into `a.emit.buf` starting at `a.emit0`. -/
def harvestRootGenProg (a : HarvestRootArgs) : Memory.Prog ℕ := do
  let tc ← readRootHdrGenProg (a.fe, 2 * a.emit.subRoot)
  let pe ← mkRootPoolEnvGenProg a.fe
  forRangeFoldProg harvestRootStepProg (a, pe) tc a.emit0

/-- Non-exposed safety domain for `harvestRootGenProg`, discharged by `harvestRoot_spec`. -/
def HarvestRootPre (w : ℕ) (a : HarvestRootArgs) (s : Memory.State) : Prop :=
  let pH := readRootHdrGenProg (a.fe, 2 * a.emit.subRoot)
  let pP := mkRootPoolEnvGenProg a.fe
  2 ≤ w ∧ Fits w (2 * a.emit.subRoot) ∧ ReadRootHdrPre w (a.fe, 2 * a.emit.subRoot) s ∧
  MkRootPoolEnvPre w a.fe (hvSt s pH) ∧
  forRangeFoldSafe harvestRootStepProg HarvestRootStepPre w
    (a, hvRes (hvSt s pH) pP) (hvRes s pH) a.emit0 (hvSt (hvSt s pH) pP)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `harvestRootGenProg`. -/
theorem realizesBounded_harvestRoot :
    RealizesBounded .exact harvestRootGenProg encode encode HarvestRootPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_harvestRootStep
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readRootKeyQuotGenProg]
      omega)
  realize [realizesBounded_readRootHdrGen, realizesBounded_mkRootPoolEnvGen, hLoop]
  all_goals
    obtain ⟨_, hfit, hhdr, hpe, hsafe⟩ := h
    first | exact hfit | exact hhdr | exact hpe | exact hsafe

section RootSpec
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Bundled canonical preconditions for `harvestRoot_spec`, scoped to a single level-1 root `u₁`'s
`RootNodeRep` and `SharedRootPoolRep` (arbitrary `cnts` on `[0, 2 * P.numNodes 1)`, no lower bound
on `tc`). -/
structure HarvestRootCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base tc opMode delId1 : ℕ) (seeds : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (rn : (canonicalSchedule h).RootNode)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (row : ℕ → ℕ)
    (S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₀ : List (EmittedRec (canonicalSchedule h))) (s₀ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe fits in `2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- Full canonical layout lies below `s₀.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Initial state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready. -/
  ready : SeedsAndDescReady h w base seeds s₀.mem
  /-- Initial item-buffer prefix `acc₀` is valid at `(1, u₁)`. -/
  prefix_ok : EmitPrefixOk h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
    seeds u₁ s₀.mem acc₀
  /-- Single-root representation of `u₁` on `coreView h w base s₀.mem`. -/
  root_rep : RootNodeRep (canonicalSchedule h) w rn tc
    (fun f => (rootSpanWith h .seeds u₁.val f).get (coreView h w base s₀.mem)) row
  /-- Shared doubled root value pool representation on `coreView h w base s₀.mem`. -/
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w base s₀.mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w base s₀.mem))
  /-- Active dense count `tc` fits in pool bucket `cnts u₁.val`. -/
  tc_le_cnt : tc ≤ cnts u₁.val
  /-- Pool bucket `u₁.val` agrees with `row` on `[0, tc)`. -/
  row_eq : ∀ i < tc, vals u₁.val i = row i
  /-- Semantic agreement of `rn.table` with `seeds`, `S_dom`, `sl`, and `valOf`. -/
  store_sem : NodeStoreSem seeds S_dom sl valOf le_rfl
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ rn.table.tableMeta.dom rn.table.query
  /-- Deletion-flag characterization scoped to keys active at `u₁` with `sl x = 1`. -/
  del_iff : ∀ x ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
    sl x = 1 → ((opMode = 2 ∧
      (seeds.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) x).val = delId1) ↔
      x ∈ delSet)
  /-- Existing prefix plus level-1 target keys fit in `workMaxSubtreeItems P`. -/
  emit_cap : acc₀.length +
    ((seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).filter
      fun x => 1 ≤ sl x ∧ sl x < 2 ∧ x ∉ delSet).card ≤ workMaxSubtreeItems (canonicalSchedule h)

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base tc opMode delId1 : ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {rn : (canonicalSchedule h).RootNode} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {row : ℕ → ℕ}
  {S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {acc₀ : List (EmittedRec (canonicalSchedule h))} {s₀ : Memory.State}

private abbrev HarvestRootCtx.rArgs
    (_ : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀) : HarvestRootArgs :=
  ⟨(canonicalTreeLayout h w base).fe, canonicalEmitCoordEnv h w base 1 u₁.val,
    (canonicalSchedule h).idBits 1 / 4, opMode, delId1, acc₀.length⟩
private abbrev HarvestRootCtx.rKeyP
    (_ : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀) (k : ℕ) (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  let h1d := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  False ∨ (x ∈ seeds.activeAt S_dom 1 h1d u₁ ∧ sl x = 1 ∧ x ∉ delSet ∧ ∃ i < k,
    readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁.val i =
      (seeds.idAt 1 le_rfl h1d x).val)
private abbrev HarvestRootCtx.rSlotInv
    (ctx : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀) (k res : ℕ) (t : Memory.State) : Prop :=
  HarvestRecsInv h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁.val tc 1 2 True
    seeds u₁ valOf acc₀ (ctx.rKeyP k)
    (fun c => slotCodeSlot ((canonicalSchedule h).idBits 1 / 4) c < k) s₀.mem s₀ res t ∧
  ItemWindowFrame h w base acc₀.length res s₀.mem t.mem

private theorem harvestRoot_slot_key {idx : ℕ}
    (ctx : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀)
    (hpool₀ : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem)
    (hidx : idx < tc) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let qB := P.idBits 1 / 4
    let code := packSlotCode qB 1 0 idx
    tc ≤ P.tableCap 1 ∧ code < 2 ^ descFieldBits P ∧ Fits w code ∧ slotCodeSlot qB code = idx ∧
    ∃ x ∈ seeds.activeAt S_dom 1 h1d u₁, sl x = 1 ∧ ¬ ctx.rKeyP idx x ∧
      (seeds.idAt 1 le_rfl h1d x).val = readRootKey fe s₀.mem u₁.val idx ∧
      (seeds.quotAt 1 le_rfl h1d x).val = readRootQuot fe s₀.mem u₁.val idx ∧
      (valOf x).val = vals u₁.val idx ∧
      HarvestedRecOk h w base 1 u₁.val u₁.val tc 1 2 True valOf s₀.mem ⟨x, code, valOf x⟩ := by
  intro P fe h1d qB code
  obtain ⟨_, htc, _, _, hinj, _, hqry⟩ :=
    (rootNodeRep_core_iff h ctx.u_le le_rfl u₁ rn row s₀.mem ctx.root_rep.seed_eq).mp ctx.root_rep
  let kF : Fin (2 ^ P.idBits 1) := ⟨readRootKey fe s₀.mem u₁.val idx, readBitsAt_lt _ _ _ _ _⟩
  have hqk := hqry kF
  rw [show kF.val = readRootKey fe s₀.mem u₁.val idx from rfl,
    (rootMapPrefix_eq_some_iff hinj).mpr ⟨hidx, rfl⟩, Option.map_some] at hqk
  rcases hq : rn.table.query kF with _ | qv
  · rw [hq, Option.map_none] at hqk
    cases hqk
  · obtain ⟨x, hxa, hxs, hxid⟩ := ctx.store_sem.exists_of_mem_dom
      ((rn.table.isSome_query_iff kF).mp (by rw [hq, Option.isSome_some]))
    have hqx := ctx.store_sem.query_eq x hxa hxs
    rw [hxid, hq] at hqx
    rw [hq, Option.some.inj hqx, Option.map_some] at hqk
    obtain ⟨hqe, hve⟩ := Prod.mk.inj (Option.some.inj hqk)
    have hxv := hve.trans (ctx.row_eq idx hidx).symm
    have hps := canonical_slotCode_parts_lt_shiftBits h le_rfl h1d
    have hiq := (hidx.trans_le htc).trans (hps.tableCap_lt 1 le_rfl P.two_le_depth)
    obtain ⟨hfb, hfit⟩ := packSlotCode_canonical_bounds h ctx.u_le le_rfl h1d
      ((Nat.lt_succ_of_le h1d).trans hps.depth_succ_lt) (Nat.two_pow_pos _) hiq
    obtain ⟨hs_c, _, hℓ_c⟩ := slotCode_packSlotCode (ℓ := 1) (Nat.two_pow_pos _) hiq
    exact ⟨htc, hfb, hfit, hs_c, x, hxa, hxs,
      fun hm => hm.elim False.elim fun ⟨_, _, _, i, hi, he⟩ =>
        Nat.ne_of_lt hi (hinj i (hi.trans hidx) idx hidx (he.trans (congrArg Fin.val hxid))),
      congrArg Fin.val hxid, hqe, hxv,
      ⟨rfl, Or.inl ⟨rfl, idx, hidx, rfl⟩, ⟨hℓ_c.symm.le, hℓ_c.trans_lt Nat.one_lt_two⟩,
        fun _ => by rw [harvest_decodeSlotOff_root_eq s₀.mem hiq,
          decodePoolSlotOff_lowBits_of_rep ctx.v_le hpool₀ u₁.isLt (hidx.trans_le ctx.tc_le_cnt),
          hxv]⟩⟩

private theorem harvestRoot_step_spec {idx emitIdx : ℕ} {t : Memory.State}
    (ctx : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀)
    (hpool₀ : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem)
    (hidx : idx < tc) (hI : ctx.rSlotInv idx emitIdx t) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let pe := rootPoolEnv tl.fe
    HarvestRootStepPre w (((ctx.rArgs, pe), idx), emitIdx) t ∧
    Memory.FramedTriple w t (harvestRootStepProg (((ctx.rArgs, pe), idx), emitIdx))
      (130 + idCompressorCostBound P 1 P.cap) (queryModSet h w base) (ctx.rSlotInv (idx + 1)) := by
  intro P tl pe
  obtain ⟨hinv, hwin⟩ := hI
  let h1d := Nat.one_le_of_lt P.two_le_depth
  have hfr_t := ctx.frontier_le.trans_eq hinv.frontier_eq.symm
  have hfe := canonical_rootForestEnvValid h ctx.u_le ctx.v_le hfr_t
  have hsub : ∀ y, ctx.rKeyP idx y → y ∈ (seeds.activeAt S_dom 1 h1d u₁).filter
      (fun z => 1 ≤ sl z ∧ sl z < 2 ∧ z ∉ delSet) := fun _ hy => hy.elim False.elim
    fun ⟨ha, hs, hd, _⟩ => Finset.mem_filter.mpr ⟨ha, by omega, by omega, hd⟩
  have hib := canonical_harvestItemBounds h w base
  have he_fbo := (hib.slot_le_bucket (hinv.res_le_cap hsub ctx.emit_cap).2).trans
    hib.bucket_le_forest
  obtain ⟨o1, o2, o3, o4, _⟩ := rootOff_le tl.fe
  obtain ⟨htc, hfb, hfit, hs_c, x, hxa, hxs, hfk, hxid, hxq, hxv, hrec⟩ :=
    harvestRoot_slot_key ctx hpool₀ hidx
  have hkt : readRootKey tl.fe t.mem u₁.val idx = (seeds.idAt 1 le_rfl h1d x).val :=
    (hwin _ _ (Or.inr (he_fbo.trans (o1.trans (o2.trans (Nat.le_add_right _ _)))))).trans hxid.symm
  have hqt : readRootQuot tl.fe t.mem u₁.val idx = (seeds.quotAt 1 le_rfl h1d x).val :=
    (hwin _ _ (Or.inr (he_fbo.trans (o1.trans (o2.trans (o3.trans
      (Nat.le_add_right _ _))))))).trans hxq.symm
  obtain ⟨_, _, hr_kq, hs_kq, hkq_eq, _, rfl, ht_kq⟩ :=
    (readRootKeyQuot_framedTriple hfe u₁.isLt (hidx.trans_le htc)).exists_eq
  rw [ht_kq] at hs_kq hkq_eq
  rw [hkt, hqt] at hr_kq hkq_eq
  have hsucc := ctx.store_sem.slot_key_succ_iff (delSet := delSet) (prev := fun _ => False)
    (atSlot := fun i idK => readRootKey tl.fe s₀.mem u₁.val i = idK.val) (k := idx) hxa hxs
    fun _ => ⟨fun he => Fin.ext (he.symm.trans hxid.symm), fun he => hxid.symm.trans (by rw [he])⟩
  let idV := (seeds.idAt 1 le_rfl h1d x).val
  let qV := (seeds.quotAt 1 le_rfl h1d x).val
  obtain ⟨hbp, hbf⟩ := harvest_del_branch (dm := ⟨opMode, 0, 0, idV, delId1⟩) (skip := emitIdx)
    (c := 6 + (120 + idCompressorCostBound P 1 P.cap)) (S := queryModSet h w base)
    (Q := ctx.rSlotInv (idx + 1)) (Pre := rEmitPre w ctx.rArgs pe idx idV qV emitIdx t)
    (cont := rEmitProg ctx.rArgs pe idx idV qV emitIdx)
    (Iff.trans ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, rfl, b⟩⟩ (ctx.del_iff x hxa hxs))
    (fun hdel => by
      have hpt := rootPool_mem_congr hpool₀ fun o wd hl =>
        hwin o wd (Or.inr (he_fbo.trans (o1.trans (o2.trans (o3.trans (o4.trans hl))))))
      have hu2 := lt_rootPoolEnv_numRoots (fe := tl.fe) u₁.isLt
      obtain ⟨_, _, hr_pv, hs_pv, hpv_eq, _, rfl, rfl⟩ :=
        (poolReadVal_framedTriple hfe.pool hfe.frontier_le hpt hu2
          (hidx.trans_le ctx.tc_le_cnt)).exists_eq
      rw [← hxv] at hr_pv hpv_eq
      obtain ⟨hem_p, hem_ft⟩ := emitCoordItem_canonical_spec (emitIdx := emitIdx)
        (code := packSlotCode (P.idBits 1 / 4) 1 0 idx) ctx.u_le hfr_t hinv.wf hinv.ready le_rfl h1d
        (mem_activeAt_iff.mp hxa).2 (valOf x) hfb (hinv.res_lt_cap hsub
          (Finset.mem_filter.mpr ⟨hxa, by omega, by omega, hdel⟩) hfk ctx.emit_cap)
      refine ⟨⟨⟨_, _, _, _, hfe.pool, hfe.frontier_le, hpt, hu2, hidx.trans_le ctx.tc_le_cnt⟩,
        hfit, by
          dsimp only [HarvestRootCtx.rArgs, canonicalEmitCoordEnv, hvRes, hvSt]
          rwa [hr_pv, hs_pv]⟩, hpv_eq.call_eq (Set.empty_subset _) ?_⟩
      rw [packSlotCodeGenProg_eq_pure, pure_bind]
      exact hem_ft.mono le_rfl fun _ _ hp => hinv.snoc_win hwin hp hfk
        (fun hlt => Nat.lt_irrefl idx (hs_c.symm.trans_lt hlt)) hrec hsucc hdel
        (fun _ => Nat.lt_succ_of_lt) (hs_c.trans_lt (Nat.lt_succ_self _)))
    (fun hdel => ⟨hinv.skip_del hsucc hdel (fun _ => Nat.lt_succ_of_lt), hwin⟩)
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w, ⟨_, _, hfe, u₁.isLt, hidx.trans_le htc⟩,
    ?_⟩, .mono (hkq_eq.call_eq (Set.empty_subset _) hbf) (by omega) fun _ _ h => h⟩
  dsimp only [HarvestRootCtx.rArgs, canonicalEmitCoordEnv, hvRes, hvSt]
  rw [hr_kq, hs_kq, checkDelMatchProg_eq_pure, packSlotCodeGenProg_eq_pure,
    clientResult_pure, clientResult_pure, clientState_pure, clientState_pure]
  exact hbp

/-- Canonical `TreeMemRep`-free specification for `harvestRootGenProg` (level `1`, pinning
`rootU1 = u₁.val`, `count1 = tc`, level range `[1, 2)`, `chk = True`, frame `Ops.queryModSet`). -/
theorem harvestRoot_spec
    (ctx : HarvestRootCtx h w base tc opMode delId1 seeds u₁ rn cnts vals row S_dom delSet sl
      valOf acc₀ s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let tgt := (seeds.activeAt S_dom 1 h1d u₁).filter fun x => 1 ≤ sl x ∧ sl x < 2 ∧ x ∉ delSet
    let arg : HarvestRootArgs :=
      ⟨tl.fe, canonicalEmitCoordEnv h w base 1 u₁.val, P.idBits 1 / 4, opMode, delId1, acc₀.length⟩
    HarvestRootPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (harvestRootGenProg arg) (harvestRootCost P tc) (queryModSet h w base)
      (fun res s' => HarvestStagePost h w base 1 h1d u₁.val tc 1 2 True seeds u₁ tgt valOf acc₀
        s₀ res s' ∧ ItemWindowFrame h w base acc₀.length res s₀.mem s'.mem) := by
  intro P tl h1d tgt arg
  have hfe₀ := canonical_rootForestEnvValid h ctx.u_le ctx.v_le ctx.frontier_le
  obtain ⟨hcnt, _, _, _, hinj, _, hqry⟩ :=
    (rootNodeRep_core_iff h ctx.u_le le_rfl u₁ rn row s₀.mem ctx.root_rep.seed_eq).mp ctx.root_rep
  have hpool₀ :=
    (sharedRootPoolRep_core_iff h ctx.u_le ctx.v_le le_rfl cnts vals s₀.mem).mpr ctx.pool_rep
  have h2u : 2 * u₁.val < 2 * tl.fe.numRoots := Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos
  have h2u_fit : Fits w (2 * u₁.val) :=
    (Nat.mul_lt_mul_of_pos_left ((u₁.isLt.trans_le (P.numNodes_le_cap h1d)).trans_eq
      (canonicalSchedule_cap h)) Nat.two_pos).trans_le (h.two_mul_n_le_univ.trans ctx.u_le)
  obtain ⟨_, _, hr_h, hs_h, hh_eq, _, rfl, ht_h⟩ := (readRootHdr_framedTriple hfe₀ h2u).exists_eq
  rw [ht_h] at hs_h hh_eq
  rw [show readBitsAt tl.fe.streamBase (tl.fe.forestBitOff + 2 * u₁.val * tl.fe.ptrBits)
    tl.fe.ptrBits w s₀.mem = tc from hcnt] at hr_h hh_eq
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := harvestRootStepProg)
    (bodySafe := HarvestRootStepPre) (env := (arg, rootPoolEnv tl.fe)) (n := tc)
    (init := acc₀.length) (s := s₀)
    (Q := fun res s' => HarvestStagePost h w base 1 h1d u₁.val tc 1 2 True seeds u₁ tgt valOf acc₀
      s₀ res s' ∧ ItemWindowFrame h w base acc₀.length res s₀.mem s'.mem) ctx.rSlotInv
    ⟨HarvestRecsInv.empty_init ctx.wf ctx.ready ctx.prefix_ok
      (fun _ h => h.elim id fun ⟨_, _, _, _, hi, _⟩ => Nat.not_lt_zero _ hi), fun _ _ _ => rfl⟩
    (fun k hk _ _ hI _ => harvestRoot_step_spec ctx hpool₀ hk hI)
    (fun _ _ ⟨hi, hw⟩ _ => hi.to_winPost hw ctx.u_le le_rfl P.two_le_depth ctx.ready ctx.emit_cap
      (fun x => by
        dsimp only [HarvestRootCtx.rKeyP, tgt]
        rw [Finset.mem_filter]
        refine ⟨fun h => h.elim False.elim fun ⟨ha, hs, hd, _⟩ => ⟨ha, by omega, by omega, hd⟩,
          fun ⟨ha, h1, h2, hd⟩ => Or.inr ⟨ha, by omega, hd, ?_⟩⟩
        have hqk := hqry (seeds.idAt 1 le_rfl h1d x)
        rw [ctx.store_sem.query_eq x ha (by omega), Option.map_some] at hqk
        rcases hm : rootMapPrefix tl.fe s₀.mem u₁.val tc (seeds.idAt 1 le_rfl h1d x).val with _ | i
        · rw [hm, Option.map_none] at hqk
          cases hqk
        · exact ⟨i, (rootMapPrefix_eq_some_iff hinj).mp hm⟩)
      (fun _ _ => ⟨ctx.v_le, u₁.isLt, cnts, vals, ctx.tc_le_cnt, hpool₀⟩))
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w, h2u_fit, ⟨_, _, hfe₀, h2u⟩, ?_⟩, ?_⟩
  · dsimp only [arg, canonicalEmitCoordEnv, hvRes, hvSt]
    rw [hr_h, hs_h, mkRootPoolEnvGenProg_eq, clientResult_pure, clientState_pure]
    exact ⟨⟨_, _, hfe₀⟩, hsafe⟩
  · dsimp only [harvestRootGenProg, harvestRootCost, arg, canonicalEmitCoordEnv]
    refine hh_eq.call_eq (Set.empty_subset _) ?_
    rwa [mkRootPoolEnvGenProg_eq, pure_bind]
end RootSpec

/-! ## Section 2: Inner-Level Harvest (`harvestInnerGenProg`) -/

/-- `31`-word argument record for `harvestInnerGenProg` (`InnerEnvParams` [6] + `Sub3Params` [3] +
`EmitCoordEnv` [17] + 5 scalars). -/
structure HarvestInnerArgs where
  /-- Inner-node environment parameters (`innerParamsOf tl`). -/
  ip : InnerEnvParams
  /-- Level-3 subtree layout parameters (`sub3ParamsOf tl`). -/
  s3 : Sub3Params
  /-- Emitter environment targeting `(ℓ₀, u₀.val)`. -/
  emit : EmitCoordEnv
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Path-descriptor stack base offset `workPathOffOf P`. -/
  wpOff : ℕ
  /-- Slot-code shift width `P.idBits ℓ₀ / 4`. -/
  qB : ℕ
  /-- Operation mode (`2` skips the key matching the level's stored `(delNode, delId)`). -/
  opMode : ℕ
  /-- Initial item-buffer write cursor (`acc₀.length`). -/
  emit0 : ℕ
  deriving DecidableEq

/-- Faithful `31`-word register encoding of `HarvestInnerArgs`. -/
word_enc_structure encHarvestInnerArgs : HarvestInnerArgs where
  ip : encInnerEnvParams, s3 : encSub3Params, emit : encEmitCoordEnv, depth : wordWords,
  wpOff : wordWords, qB : wordWords, opMode : wordWords, emit0 : wordWords
instance : WordEncoding HarvestInnerArgs := ⟨31, encHarvestInnerArgs⟩

/-- Memory-operation cost bound for harvesting inner levels `max 2 ℓ₀ ≤ j < P.depth`. -/
@[expose] def harvestInnerCost (P : TreeSchedule) (ℓ₀ : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico (max 2 ℓ₀) P.depth,
    (100 + (48 + (6 + stepUpEmitCost P ℓ₀ j) * P.tableCap j) * subtreeCount P ℓ₀ j)

private structure InnerSlotEnv where
  ie : InnerTableEnv
  emit : EmitCoordEnv
  (qB opMode level node relNode delNode delId : ℕ)
  deriving DecidableEq
private word_enc_structure encInnerSlotEnv : InnerSlotEnv where
  ie : encInnerTableEnv, emit : encEmitCoordEnv, qB : wordWords, opMode : wordWords,
  level : wordWords, node : wordWords, relNode : wordWords, delNode : wordWords, delId : wordWords
private instance : WordEncoding InnerSlotEnv := ⟨32, encInnerSlotEnv⟩

private def harvestInnerSlotStepProg : (InnerSlotEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, sl), emitIdx) => do
    let laneW := e.ie.idBits + 4
    let mWord ← readBitsAtGenProg ⟨e.ie.streamBase, e.ie.metaBitOff, e.ie.cap * laneW, e.ie.w⟩
    let lane ← laneGetGenProg ((laneW, mWord), sl)
    if lane = 0 then pure emitIdx
    else do
      let isDel ← checkDelMatchProg ⟨e.opMode, e.node, e.delNode, lane - 1, e.delId⟩
      if isDel = 1 then pure emitIdx
      else do
        let qOff := e.ie.payloadBitOff + sl * (e.ie.quotBits + e.ie.valBits)
        let qVal ← readBitsAtGenProg ⟨e.ie.streamBase, qOff, e.ie.quotBits, e.ie.w⟩
        let vVal ← readBitsAtGenProg ⟨e.ie.streamBase, qOff + e.ie.quotBits, e.ie.valBits, e.ie.w⟩
        stepUpAndEmitGenProg
          ⟨e.emit, e.qB, e.level, e.node, e.relNode, sl, lane - 1, qVal, vVal, emitIdx⟩

private abbrev iEmitProg (e : InnerSlotEnv) (sl idV emitIdx : ℕ) : Memory.Prog ℕ := do
  let qOff := e.ie.payloadBitOff + sl * (e.ie.quotBits + e.ie.valBits)
  let qVal ← readBitsAtGenProg ⟨e.ie.streamBase, qOff, e.ie.quotBits, e.ie.w⟩
  let vVal ← readBitsAtGenProg ⟨e.ie.streamBase, qOff + e.ie.quotBits, e.ie.valBits, e.ie.w⟩
  stepUpAndEmitGenProg ⟨e.emit, e.qB, e.level, e.node, e.relNode, sl, idV, qVal, vVal, emitIdx⟩
private abbrev iEmitPre (w : ℕ) (e : InnerSlotEnv) (sl idV emitIdx : ℕ) (s : Memory.State) : Prop :=
  let qOff := e.ie.payloadBitOff + sl * (e.ie.quotBits + e.ie.valBits)
  Fits w (e.ie.quotBits + e.ie.valBits) ∧ Fits w (qOff + e.ie.quotBits) ∧
  BitAccessPre w ⟨e.ie.streamBase, qOff, e.ie.quotBits, e.ie.w⟩ s ∧
  BitAccessPre w ⟨e.ie.streamBase, qOff + e.ie.quotBits, e.ie.valBits, e.ie.w⟩ s ∧
  StepUpEmitPre w ⟨e.emit, e.qB, e.level, e.node, e.relNode, sl, idV,
    readBitsAt e.ie.streamBase qOff e.ie.quotBits e.ie.w s.mem,
    readBitsAt e.ie.streamBase (qOff + e.ie.quotBits) e.ie.valBits e.ie.w s.mem, emitIdx⟩ s
private abbrev iSlotBodyProg (e : InnerSlotEnv) (sl lv emitIdx : ℕ) : Memory.Prog ℕ :=
  if lv = 0 then pure emitIdx
  else checkDelMatchProg ⟨e.opMode, e.node, e.delNode, lv - 1, e.delId⟩ >>= fun d =>
    if d = 1 then pure emitIdx else iEmitProg e sl (lv - 1) emitIdx
private abbrev iSlotBodyPre (w : ℕ) (e : InnerSlotEnv) (sl lv emitIdx : ℕ)
    (s : Memory.State) : Prop :=
  lv ≠ 0 → (if e.opMode = 2 ∧ e.node = e.delNode ∧ lv - 1 = e.delId then (1 : ℕ) else 0) ≠ 1 →
    iEmitPre w e sl (lv - 1) emitIdx s

private def HarvestInnerSlotStepPre (w : ℕ) : (InnerSlotEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, sl), emitIdx), s =>
    let laneW := e.ie.idBits + 4
    let pM := readBitsAtGenProg ⟨e.ie.streamBase, e.ie.metaBitOff, e.ie.cap * laneW, e.ie.w⟩
    let pL := laneGetGenProg ((laneW, hvRes s pM), sl)
    let lane := hvRes (hvSt s pM) pL
    let pD := checkDelMatchProg ⟨e.opMode, e.node, e.delNode, lane - 1, e.delId⟩
    let s₃ := hvSt (hvSt (hvSt s pM) pL) pD
    let qOff := e.ie.payloadBitOff + sl * (e.ie.quotBits + e.ie.valBits)
    let pQ := readBitsAtGenProg ⟨e.ie.streamBase, qOff, e.ie.quotBits, e.ie.w⟩
    let pV := readBitsAtGenProg ⟨e.ie.streamBase, qOff + e.ie.quotBits, e.ie.valBits, e.ie.w⟩
    3 ≤ w ∧ laneW < w ∧ Fits w (e.ie.cap * laneW) ∧ Fits w (sl * laneW) ∧
    BitAccessPre w ⟨e.ie.streamBase, e.ie.metaBitOff, e.ie.cap * laneW, e.ie.w⟩ s ∧
    (lane ≠ 0 → hvRes (hvSt (hvSt s pM) pL) pD ≠ 1 →
      Fits w (e.ie.quotBits + e.ie.valBits) ∧ Fits w (qOff + e.ie.quotBits) ∧
      BitAccessPre w ⟨e.ie.streamBase, qOff, e.ie.quotBits, e.ie.w⟩ s₃ ∧
      BitAccessPre w ⟨e.ie.streamBase, qOff + e.ie.quotBits, e.ie.valBits, e.ie.w⟩ (hvSt s₃ pQ) ∧
      StepUpEmitPre w ⟨e.emit, e.qB, e.level, e.node, e.relNode, sl, lane - 1, hvRes s₃ pQ,
        hvRes (hvSt s₃ pQ) pV, emitIdx⟩ (hvSt (hvSt s₃ pQ) pV))

private theorem realizesBounded_harvestInnerSlotStep :
    RealizesBounded .exact harvestInnerSlotStepProg encode encode
      HarvestInnerSlotStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_laneGetGen,
    realizesBounded_checkDelMatch, realizesBounded_stepUpAndEmit]
  all_goals
    rcases d with ⟨⟨e, sl⟩, emitIdx⟩
    obtain ⟨hw3, hlw, hcw, hslw, hm, hrest⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    have hwl : w < 2 ^ w := Nat.lt_two_pow_self
    first
    | exact hm | omega | wram_omega
    | (obtain ⟨hsb, hqo, hq, hv, hem⟩ := hrest (by assumption) (by assumption)
       first | exact hq | exact hv | exact hem | wram_omega)

private structure InnerNodeEnv where
  args : HarvestInnerArgs
  (level baseU delNode delId : ℕ)
  deriving DecidableEq
private word_enc_structure encInnerNodeEnv : InnerNodeEnv where
  args : encHarvestInnerArgs, level : wordWords, baseU : wordWords,
  delNode : wordWords, delId : wordWords
private instance : WordEncoding InnerNodeEnv := ⟨35, encInnerNodeEnv⟩

private def harvestInnerNodeStepProg : (InnerNodeEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, rel), emitIdx) => do
    let u := e.baseU + rel
    let ie ← buildNodeInnerEnvGenProg (((e.args.ip, e.args.s3), e.level), u)
    forRangeFoldProg harvestInnerSlotStepProg
      ⟨ie, e.args.emit, e.args.qB, e.args.opMode, e.level, u, rel, e.delNode, e.delId⟩
      ie.cap emitIdx

private def HarvestInnerNodeStepPre (w : ℕ) : (InnerNodeEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, rel), emitIdx), s =>
    let pIE := buildNodeInnerEnvGenProg (((e.args.ip, e.args.s3), e.level), e.baseU + rel)
    Fits w (e.baseU + rel) ∧
    BuildNodeInnerEnvPre w (((e.args.ip, e.args.s3), e.level), e.baseU + rel) s ∧
    forRangeFoldSafe harvestInnerSlotStepProg HarvestInnerSlotStepPre w
      ⟨hvRes s pIE, e.args.emit, e.args.qB, e.args.opMode, e.level, e.baseU + rel, rel,
        e.delNode, e.delId⟩ (hvRes s pIE).cap emitIdx (hvSt s pIE)

private theorem realizesBounded_harvestInnerNodeStep :
    RealizesBounded .exact harvestInnerNodeStepProg encode encode
      HarvestInnerNodeStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_harvestInnerSlotStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readBitsAtGenProg]
      omega)
  realize [realizesBounded_buildNodeInnerEnvGen, hLoop]
  all_goals
    rcases d with ⟨⟨e, rel⟩, emitIdx⟩
    obtain ⟨hfit, hie, hsafe⟩ := h
    first | exact hfit | exact hie | exact hsafe

private def harvestInnerLvlStepProg : HarvestInnerArgs × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (a, (j, emitIdx)) => do
    let rc ← readSubtreeRangeCapProg ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits,
      a.ip.w, a.emit.lvl0, a.emit.subRoot, j⟩
    let dN ← readWorkPathNarrowProg (⟨a.ip.streamBase, a.wpOff, a.ip.descFieldBits, a.ip.w⟩, (j, 0))
    let dI ← readWorkPathNarrowProg (⟨a.ip.streamBase, a.wpOff, a.ip.descFieldBits, a.ip.w⟩, (j, 1))
    let e' ← forRangeFoldProg harvestInnerNodeStepProg ⟨a, j, rc.baseU, dN, dI⟩ rc.subCnt emitIdx
    pure (j + 1, e')

private def HarvestInnerLvlStepPre (w : ℕ) : HarvestInnerArgs × (ℕ × ℕ) → Memory.State → Prop
  | (a, (j, emitIdx)), s =>
    let ra : SubtreeRangeArgs := ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w,
      a.emit.lvl0, a.emit.subRoot, j⟩
    let wp : BitAccess := ⟨a.ip.streamBase, a.wpOff, a.ip.descFieldBits, a.ip.w⟩
    let pR := readSubtreeRangeCapProg ra
    let pN := readWorkPathNarrowProg (wp, (j, 0))
    let pI := readWorkPathNarrowProg (wp, (j, 1))
    let s₂ := hvSt (hvSt s pR) pN
    Fits w (j + 1) ∧ ReadSubtreeRangeCapPre w ra s ∧ ReadWorkPathNarrowPre w wp j 0 (hvSt s pR) ∧
    ReadWorkPathNarrowPre w wp j 1 s₂ ∧
    forRangeFoldSafe harvestInnerNodeStepProg HarvestInnerNodeStepPre w
      ⟨a, j, (hvRes s pR).baseU, hvRes (hvSt s pR) pN, hvRes s₂ pI⟩
      (hvRes s pR).subCnt emitIdx (hvSt s₂ pI)

private theorem realizesBounded_harvestInnerLvlStep :
    RealizesBounded .exact harvestInnerLvlStepProg encode encode
      HarvestInnerLvlStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_harvestInnerNodeStep
    fun ⟨⟨e, rel⟩, _⟩ s => one_le_memoryCost_bind_left (by
      obtain ⟨_, hc, _⟩ :=
        buildNodeInnerEnv_state_and_cost e.args.ip e.args.s3 e.level (e.baseU + rel) s
      omega)
  realize [realizesBounded_readSubtreeRangeCap, realizesBounded_readWorkPathNarrow, hLoop]
  all_goals
    rcases d with ⟨a, ⟨j, emitIdx⟩⟩
    obtain ⟨hjf, hr, hn, hi, hsafe⟩ := h
    first | exact hr | exact hn | exact hi | exact hsafe | wram_omega

private def harvestInnerIterProg : (HarvestInnerArgs × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ) :=
  fun ((a, st₀), fuel) => iterate harvestInnerLvlStepProg a fuel st₀

private def harvestInnerFromProg : HarvestInnerArgs × ℕ → Memory.Prog ℕ
  | (a, lo) => if lo < a.depth then do
      let out ← harvestInnerIterProg ((a, (lo, a.emit0)), a.depth - lo)
      pure out.2
    else pure a.emit0

private def HarvestInnerFromPre (w : ℕ) : HarvestInnerArgs × ℕ → Memory.State → Prop
  | (a, lo), s => lo < a.depth →
    iterationSafe harvestInnerLvlStepProg HarvestInnerLvlStepPre w a (a.depth - lo) (lo, a.emit0) s

private theorem realizesBounded_harvestInnerFrom :
    RealizesBounded .exact harvestInnerFromProg encode encode
      HarvestInnerFromPre (fun _ _ => 0) := by
  have hIter : RealizesBounded .exact harvestInnerIterProg encode encode
      (fun w ((a, st₀), fuel) s =>
        iterationSafe harvestInnerLvlStepProg HarvestInnerLvlStepPre w a fuel st₀ s)
      (fun _ _ => 0) :=
    RealizesBounded.iterate₀ (encode (α := HarvestInnerArgs)) (encode (α := ℕ × ℕ))
      realizesBounded_harvestInnerLvlStep fun ⟨a, ⟨j, _⟩⟩ s => one_le_memoryCost_bind_left (by
        obtain ⟨_, hc, _⟩ := readSubtreeRangeCap_state_and_cost ⟨a.ip.streamBase, a.ip.descBaseOff,
          a.ip.descFieldBits, a.ip.w, a.emit.lvl0, a.emit.subRoot, j⟩ s
        omega)
  realize [hIter]
  all_goals
    rcases d with ⟨a, lo⟩
    first | exact h (by assumption) | omega

/-- Non-exposed `Memory.Prog` harvesting all non-deleted inner-table entries across levels
`max 2 a.emit.lvl0 ≤ j < a.depth` of subtree `(a.emit.lvl0, a.emit.subRoot)`. -/
def harvestInnerGenProg (a : HarvestInnerArgs) : Memory.Prog ℕ :=
  if a.emit.lvl0 < 2 then harvestInnerFromProg (a, 2) else harvestInnerFromProg (a, a.emit.lvl0)

/-- Non-exposed safety domain for `harvestInnerGenProg`, discharged by `harvestInner_spec`. -/
def HarvestInnerPre (w : ℕ) (a : HarvestInnerArgs) (s : Memory.State) : Prop :=
  2 ≤ w ∧ (a.emit.lvl0 < 2 → HarvestInnerFromPre w (a, 2) s) ∧
  (¬ a.emit.lvl0 < 2 → HarvestInnerFromPre w (a, a.emit.lvl0) s)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `harvestInnerGenProg`. -/
theorem realizesBounded_harvestInner :
    RealizesBounded .exact harvestInnerGenProg encode encode HarvestInnerPre (fun _ _ => 0) := by
  realize [realizesBounded_harvestInnerFrom]
  all_goals
    obtain ⟨hw2, hlt, hge⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hlt (by assumption) | exact hge (by assumption) | wram_omega

section InnerSpec
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Bundled canonical preconditions for `harvestInner_spec`, scoped to `RootSubtreeRep` on a base
memory `mem_base` (no `TreeMemRep` or `SharedRootPoolRep`). -/
structure HarvestInnerCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ tc opMode : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (row mem_base : ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₀ : List (EmittedRec (canonicalSchedule h))) (s₀ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe fits in `2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- Full canonical layout lies below `s₀.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Initial state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready. -/
  ready : SeedsAndDescReady h w base seeds s₀.mem
  /-- Initial item-buffer prefix `acc₀` is valid at `(ℓ₀, u₀)`. -/
  prefix_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₀.mem acc₀
  /-- Enclosing level-1 root-subtree representation on `coreView h w base mem_base`. -/
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st
    ((canonicalSchedule h).ancestorAt h1₀ u₀) tc ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
      ((canonicalSchedule h).ancestorAt h1₀ u₀)).get (coreView h w base mem_base)) row
  /-- Metadata slices in `[metaRegionOffOf P, workTmpHdrOffOf P)` match `mem_base`. -/
  mid_eq : ∀ off wd, metaRegionOffOf (canonicalSchedule h) ≤ off →
    off + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem_base
  /-- Inner-payload slices in `[payloadBaseOffOf h, leafSlotsBaseOffOf h)` match `mem_base`. -/
  pay_eq : ∀ off wd, payloadBaseOffOf h ≤ off → off + wd ≤ leafSlotsBaseOffOf h →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem_base
  /-- Semantic agreement of every descendant inner table in `P.InSubtree ℓ₀ u₀`. -/
  store_sem : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt h2j) hlt.le v
      (st.inner j h2j hlt v).table.tableMeta.dom (st.inner j h2j hlt v).table.query
  /-- Deletion-flag characterization against `workPathBitOff j 0/1`, scoped to active `sl x = j`. -/
  del_iff : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
    ∀ x ∈ seeds.activeAt S_dom j hlt.le v, sl x = j →
    let tl := canonicalTreeLayout h w base
    let fb := descFieldBits (canonicalSchedule h)
    ((opMode = 2 ∧ v.val = readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j 0)
        fb w s₀.mem ∧ (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x).val =
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j 1) fb w s₀.mem) ↔
      x ∈ delSet)
  /-- Existing prefix plus inner-level target keys fit in `workMaxSubtreeItems P`. -/
  emit_cap : acc₀.length + ((seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter
    fun x => max 2 ℓ₀ ≤ sl x ∧ sl x < (canonicalSchedule h).depth ∧ x ∉ delSet).card ≤
    workMaxSubtreeItems (canonicalSchedule h)

private abbrev iNodeC (qB j rel c : ℕ) : Prop :=
  slotCodeLevel qB c < j ∨ (slotCodeLevel qB c = j ∧ slotCodeRelNode qB c < rel)
private abbrev iSlotC (qB j rel k c : ℕ) : Prop :=
  iNodeC qB j rel c ∨ (slotCodeLevel qB c = j ∧ slotCodeRelNode qB c = rel ∧ slotCodeSlot qB c < k)

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base ℓ₀ rootU1 tc opMode : ℕ}
  {h1₀ : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {row mem_base : ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {acc₀ : List (EmittedRec (canonicalSchedule h))} {s₀ : Memory.State}

private abbrev iWp (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j fld : ℕ) (m : ℕ → ℕ) : ℕ :=
  let tl := canonicalTreeLayout h w base
  readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) j fld)
    (descFieldBits (canonicalSchedule h)) w m

section InnerAbbrev
variable (ctx : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
  S_dom delSet sl valOf acc₀ s₀)

private abbrev HarvestInnerCtx.iArgs
    (_ : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) : HarvestInnerArgs :=
  let tl := canonicalTreeLayout h w base
  ⟨innerParamsOf tl, sub3ParamsOf tl, canonicalEmitCoordEnv h w base ℓ₀ u₀.val,
    (canonicalSchedule h).depth, workPathOffOf (canonicalSchedule h),
    (canonicalSchedule h).idBits ℓ₀ / 4, opMode, acc₀.length⟩
private abbrev HarvestInnerCtx.iSlotEnv
    (_ : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) (j u rel : ℕ) : InnerSlotEnv :=
  ⟨nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u,
    canonicalEmitCoordEnv h w base ℓ₀ u₀.val, (canonicalSchedule h).idBits ℓ₀ / 4, opMode, j, u,
    rel, iWp h w base j 0 s₀.mem, iWp h w base j 1 s₀.mem⟩
private abbrev HarvestInnerCtx.iRep
    (_ : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) {j : ℕ} (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) (m : ℕ → ℕ) : Prop :=
  InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
    ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound
    (st.inner j h2j hlt v).table m
private abbrev HarvestInnerCtx.iLvlK
    (_ : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) (j : ℕ) (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  x ∈ seeds.activeAt S_dom ℓ₀ hℓ₀ u₀ ∧ max 2 ℓ₀ ≤ sl x ∧ sl x < j ∧ x ∉ delSet
private abbrev HarvestInnerCtx.iNodeK {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth) (rel : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  ctx.iLvlK j x ∨ (x ∈ seeds.activeAt S_dom ℓ₀ hℓ₀ u₀ ∧ sl x = j ∧ x ∉ delSet ∧
    (seeds.nodeAt j hjd x).val < subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel)
private abbrev HarvestInnerCtx.iSlotK {j : ℕ} (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (rel : ℕ) (v : Fin ((canonicalSchedule h).numNodes j)) (k : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  ctx.iNodeK hlt.le rel x ∨ (x ∈ seeds.activeAt S_dom j hlt.le v ∧ sl x = j ∧ x ∉ delSet ∧
    ∃ i < k, ∃ hi : i < (canonicalSchedule h).tableCap j,
      (st.inner j h2j hlt v).table.tableMeta.slots ⟨i, hi⟩ =
        some (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x))
private abbrev HarvestInnerCtx.iWin
    (_ : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) (rootU1 : ℕ)
    (keyP : Fin (canonicalSchedule h).paddedUniv → Prop) (codeP : ℕ → Prop)
    (res : ℕ) (t : Memory.State) : Prop :=
  HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 0 (max 2 ℓ₀) (canonicalSchedule h).depth True seeds u₀
    valOf acc₀ keyP codeP s₀.mem s₀ res t ∧ ItemWindowFrame h w base acc₀.length res s₀.mem t.mem
private abbrev HarvestInnerCtx.iLvlInv (rootU1 j : ℕ) :=
  ctx.iWin rootU1 (ctx.iLvlK j) (fun c => slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) c < j)
private abbrev HarvestInnerCtx.iNodeInv (rootU1 : ℕ) {j : ℕ}
    (hjd : j ≤ (canonicalSchedule h).depth) (rel : ℕ) :=
  ctx.iWin rootU1 (ctx.iNodeK hjd rel) (iNodeC ((canonicalSchedule h).idBits ℓ₀ / 4) j rel)
private abbrev HarvestInnerCtx.iSlotInv (rootU1 : ℕ) {j : ℕ} (h2j : 2 ≤ j)
    (hlt : j < (canonicalSchedule h).depth) (rel : ℕ) (v : Fin ((canonicalSchedule h).numNodes j))
    (k : ℕ) :=
  ctx.iWin rootU1 (ctx.iSlotK h2j hlt rel v k)
    (iSlotC ((canonicalSchedule h).idBits ℓ₀ / 4) j rel k)

private theorem iSlotK_sub_tgt {j rel k : ℕ} {h2j : 2 ≤ j} {hlt : j < (canonicalSchedule h).depth}
    (h0j : ℓ₀ ≤ j) {v : Fin ((canonicalSchedule h).numNodes j)}
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v) (y : Fin (canonicalSchedule h).paddedUniv)
    (hy : ctx.iSlotK h2j hlt rel v k y) :
    y ∈ (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter
      (fun z => max 2 ℓ₀ ≤ sl z ∧ sl z < (canonicalSchedule h).depth ∧ z ∉ delSet) := by
  rcases hy with (⟨ha, h1, h2, hd⟩ | ⟨ha, hs, hd, _⟩) | ⟨hav, hs, hd, _⟩
  · exact Finset.mem_filter.mpr ⟨ha, h1, h2.trans hlt, hd⟩
  · exact Finset.mem_filter.mpr ⟨ha, by omega, by omega, hd⟩
  · obtain ⟨hS, hn⟩ := mem_activeAt_iff.mp hav
    exact Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr
      ⟨hS, harvest_nodeAt_of_inSubtree h0j hlt.le hin hn⟩, by omega, by omega, hd⟩

private theorem iSlotK_succ {j rel k : ℕ} {h2j : 2 ≤ j} {hlt : j < (canonicalSchedule h).depth}
    {v : Fin ((canonicalSchedule h).numNodes j)} (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    (hk : k < (canonicalSchedule h).tableCap j) {x : Fin (canonicalSchedule h).paddedUniv}
    (hxa : x ∈ seeds.activeAt S_dom j hlt.le v) (hxs : sl x = j)
    (hslk : (st.inner j h2j hlt v).table.tableMeta.slots ⟨k, hk⟩ =
      some (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x))
    (y : Fin (canonicalSchedule h).paddedUniv) :
    ctx.iSlotK h2j hlt rel v (k + 1) y ↔ (y = x ∧ x ∉ delSet) ∨ ctx.iSlotK h2j hlt rel v k y :=
  (ctx.store_sem j h2j hlt v hin).slot_key_succ_iff (delSet := delSet)
    (prev := ctx.iNodeK hlt.le rel)
    (atSlot := fun i idK => ∃ hi : i < (canonicalSchedule h).tableCap j,
      (st.inner j h2j hlt v).table.tableMeta.slots ⟨i, hi⟩ = some idK) (k := k) hxa hxs
    (fun _ => ⟨fun ⟨_, he⟩ => (Option.some.inj (hslk.symm.trans he)).symm,
      fun he => ⟨hk, hslk.trans (congrArg some he.symm)⟩⟩) y

private theorem harvestInner_slot_emit {j rel k emitIdx : ℕ} {h2j : 2 ≤ j}
    {hlt : j < (canonicalSchedule h).depth} {t : Memory.State}
    (h0j : ℓ₀ ≤ j) (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ j)
    (hv : subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel < (canonicalSchedule h).numNodes j)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j ⟨_, hv⟩)
    (hir₀ : ctx.iRep h2j hlt ⟨_, hv⟩ s₀.mem) (hir_t : ctx.iRep h2j hlt ⟨_, hv⟩ t.mem)
    (hk : k < (canonicalSchedule h).tableCap j) {x : Fin (canonicalSchedule h).paddedUniv}
    (hxa : x ∈ seeds.activeAt S_dom j hlt.le ⟨_, hv⟩) (hxs : sl x = j) (hndel : x ∉ delSet)
    (hslk : (st.inner j h2j hlt ⟨_, hv⟩).table.tableMeta.slots ⟨k, hk⟩ =
      some (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x))
    (hpbd :
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel)
      ie.payloadBitOff + innerPayloadBits ie < layoutTotalBits h)
    (hI : ctx.iSlotInv rootU1 h2j hlt rel ⟨_, hv⟩ k emitIdx t) :
    let P := canonicalSchedule h
    let u := subtreeBase P ℓ₀ u₀.val j + rel
    let e := ctx.iSlotEnv j u rel
    let idV := (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x).val
    iEmitPre w e k idV emitIdx t ∧
    Memory.FramedTriple w t (iEmitProg e k idV emitIdx)
      (2 + (2 + stepUpEmitCost P ℓ₀ j)) (queryModSet h w base)
      (ctx.iSlotInv rootU1 h2j hlt rel ⟨u, hv⟩ (k + 1)) := by
  intro P u e idV
  obtain ⟨hinv, hwin⟩ := hI
  let tbl := (st.inner j h2j hlt ⟨u, hv⟩).table
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
  let qOff := ie.payloadBitOff + k * (ie.quotBits + ie.valBits)
  have hfr_t := ctx.frontier_le.trans_eq hinv.frontier_eq.symm
  have hfr_st := (canonical_streamBase_add_eq h).trans_le hfr_t
  have hw_pos := (canonical_preForest_ctx h ctx.u_le).w_pos
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h ctx.u_le ctx.v_le
  have hv_lt : qOff + (ie.quotBits + ie.valBits) < layoutTotalBits h :=
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hk) _)).trans_lt hpbd
  obtain ⟨hxS, hnx⟩ := mem_activeAt_iff.mp hxa
  have hnx0 := harvest_nodeAt_of_inSubtree h0j hlt.le hin hnx
  have hqx := (ctx.store_sem j h2j hlt ⟨u, hv⟩ hin).query_eq x hxa hxs
  rw [StorageTable.query_eq_map_payload,
    (tbl.tableMeta.locateSlot_eq_some_iff _ ⟨k, hk⟩).mpr hslk, Option.map_some] at hqx
  have hpay : tbl.payload ⟨k, hk⟩ = _ := Option.some.inj hqx
  have his := Option.isSome_iff_exists.mpr ⟨_, hslk⟩
  have hq_eq : readBitsAt ie.streamBase qOff ie.quotBits w t.mem =
      (seeds.quotAt j (Nat.one_le_of_lt h2j) hlt.le x).val :=
    (hir_t.quot_eq ⟨k, hk⟩ his).trans (congrArg (fun p => p.1.val) hpay)
  have hv_eq : readBitsAt ie.streamBase (qOff + ie.quotBits) ie.valBits w t.mem = (valOf x).val :=
    (hir_t.val_eq ⟨k, hk⟩ his).trans (congrArg (fun p => p.2.val) hpay)
  have hfk : ¬ ctx.iSlotK h2j hlt rel ⟨u, hv⟩ k x := fun hm => hm.elim
    (fun h' => h'.elim (fun ⟨_, _, _, _⟩ => by omega)
      fun ⟨_, _, _, h2⟩ => Nat.lt_irrefl u (by rwa [hnx] at h2)) fun ⟨_, _, _, i, hi, hic, hsi⟩ =>
      Nat.ne_of_lt hi (congrArg Fin.val (tbl.tableMeta.inj_slots ⟨i, hic⟩ ⟨k, hk⟩ _ hsi hslk))
  have hps := canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀
  have ⟨hrq, hkq⟩ := And.intro (hrel.trans (hps.subtreeCount_lt j h0j hlt.le))
    (hk.trans (hps.tableCap_lt j h0j hlt))
  obtain ⟨hem_p, hem_ft⟩ := stepUpAndEmit_canonical_spec ctx.u_le hfr_t hinv.wf hinv.ready h1₀ h0j
    hlt.le hnx0 (valOf x) hrq hkq (hinv.res_lt_cap (iSlotK_sub_tgt ctx h0j hin)
      (Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr ⟨hxS, hnx0⟩, by omega, by omega, hndel⟩)
      hfk ctx.emit_cap)
  rw [show (seeds.levelCoordEquiv j (h1₀.trans h0j) hlt.le x).node.val = u from
    congrArg Fin.val ((seeds.levelCoordEquiv_node _ _ x).trans hnx)] at hem_p hem_ft
  obtain ⟨hs_c, hr_c, hℓ_c⟩ := slotCode_packSlotCode (ℓ := j) hrq hkq
  have hqv : qOff + ie.quotBits < layoutTotalBits h := by omega
  refine ⟨⟨show Fits w (ie.quotBits + ie.valBits) by wram_omega,
    show Fits w (qOff + ie.quotBits) by wram_omega,
    ⟨_, rfl, hw_pos, hir_t.quotBits_le_w, (Nat.le_add_right _ _).trans_lt hqv, hfr_st⟩,
    ⟨_, rfl, hw_pos, hir_t.valBits_le_w, hqv, hfr_st⟩, ?_⟩, ?_⟩
  · dsimp only [e, HarvestInnerCtx.iSlotEnv]
    rwa [show ie.w = w from rfl, hq_eq, hv_eq]
  · refine (readBitsAtGenProg_framedTriple (w := w) (a := ⟨ie.streamBase, qOff, ie.quotBits, ie.w⟩)
      rfl hw_pos ((Nat.le_add_right _ _).trans_lt hqv) hfr_st).call_eq (Set.empty_subset _) ?_
    refine (readBitsAtGenProg_framedTriple (w := w)
      (a := ⟨ie.streamBase, qOff + ie.quotBits, ie.valBits, ie.w⟩) rfl hw_pos hqv hfr_st).call_eq
      (Set.empty_subset _) ?_
    dsimp only
    rw [hq_eq, hv_eq]
    exact hem_ft.mono le_rfl fun _ _ hp => hinv.snoc_win hwin hp hfk (fun _ => by omega)
      ⟨rfl, Or.inr (Or.inl ⟨j, rel, k, h2j, h0j, hlt, hrel, hk, rfl⟩),
        ⟨(Nat.max_le.mpr ⟨h2j, h0j⟩).trans_eq hℓ_c.symm, hℓ_c.trans_lt hlt⟩, fun _ => by
          rw [harvest_decodeSlotOff_inner_eq ctx.ready.descRep h2j hlt hrq hkq, readBitsAt_low_bits
            (valLowBitsOf_le h).1 (show Nat.clog 2 P.valBound ≤ w from hir₀.valBits_le_w)]
          exact congrArg (· % 2 ^ valLowBitsOf h)
            ((hir₀.val_eq ⟨k, hk⟩ his).trans (congrArg (fun p => p.2.val) hpay))⟩
      (iSlotK_succ ctx hin hk hxa hxs hslk) hndel (fun _ _ => by omega)
      (Or.inr ⟨hℓ_c, hr_c, hs_c.trans_lt (Nat.lt_succ_self k)⟩)

private theorem harvestInner_slot_step {j rel k emitIdx : ℕ} {h2j : 2 ≤ j}
    {hlt : j < (canonicalSchedule h).depth} {t : Memory.State}
    (h0j : ℓ₀ ≤ j) (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ j)
    (hv : subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel < (canonicalSchedule h).numNodes j)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j ⟨_, hv⟩)
    (hir₀ : ctx.iRep h2j hlt ⟨_, hv⟩ s₀.mem)
    (hmbd :
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel)
      ie.metaBitOff + innerMetaBits ie < workTmpHdrOffOf (canonicalSchedule h))
    (hfbo_p : forestBitOffOf (canonicalSchedule h) ≤
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel)).payloadBitOff)
    (hpbd :
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val j + rel)
      ie.payloadBitOff + innerPayloadBits ie < layoutTotalBits h)
    (hk : k < (canonicalSchedule h).tableCap j)
    (hI : ctx.iSlotInv rootU1 h2j hlt rel ⟨_, hv⟩ k emitIdx t) :
    let P := canonicalSchedule h
    let u := subtreeBase P ℓ₀ u₀.val j + rel
    let e := ctx.iSlotEnv j u rel
    HarvestInnerSlotStepPre w ((e, k), emitIdx) t ∧
    Memory.FramedTriple w t (harvestInnerSlotStepProg ((e, k), emitIdx))
      (6 + stepUpEmitCost P ℓ₀ j) (queryModSet h w base)
      (ctx.iSlotInv rootU1 h2j hlt rel ⟨u, hv⟩ (k + 1)) := by
  intro P u e
  obtain ⟨hinv, hwin⟩ := hI
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
  have hfr_f := canonical_forest_frontier (ctx.frontier_le.trans_eq hinv.frontier_eq.symm)
  have hw11 := harvest_eleven_le_w h ctx.u_le
  have hib := canonical_harvestItemBounds h w base
  have hir_t := hir₀.congr
    (hwin _ _ (Or.inl (hmbd.le.trans (hib.wth_le_items.trans (Nat.le_add_right _ _)))))
    (fun o wd hl _ => hwin o wd (Or.inr ((hib.slot_le_bucket
      (hinv.res_le_cap (iSlotK_sub_tgt ctx h0j hin) ctx.emit_cap).2).trans
      (hib.bucket_le_forest.trans (hfbo_p.trans hl)))))
  have h2c : 2 * ie.cap * (ie.idBits + 4) ≤ w := hir_t.metaRep.two_cap_le_w
  have hlw2 : 2 * (ie.idBits + 4) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.zero_lt_of_lt hk))).trans h2c
  have hmb_w := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left ie.cap Nat.two_pos)).trans h2c
  have hm_fbo : ie.metaBitOff < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt (hmbd.trans (canonical_preForest_ctx h ctx.u_le).wth_lt_fbo)
  have hiew : (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u).w = w := rfl
  have hlane := hir_t.metaRep.lane_eq ⟨k, hk⟩
  dsimp only [innerMetaBits] at hlane
  rw [hiew] at hlane
  let lv := ((st.inner j h2j hlt ⟨u, hv⟩).table.tableMeta.slots ⟨k, hk⟩).elim 0 (·.val + 1)
  have hbody : iSlotBodyPre w e k lv emitIdx t ∧ Memory.FramedTriple w t
      (iSlotBodyProg e k lv emitIdx) (2 + (2 + stepUpEmitCost P ℓ₀ j)) (queryModSet h w base)
      (ctx.iSlotInv rootU1 h2j hlt rel ⟨u, hv⟩ (k + 1)) := by
    dsimp only [lv, iSlotBodyPre, iSlotBodyProg]
    rcases hslk : (st.inner j h2j hlt ⟨u, hv⟩).table.tableMeta.slots ⟨k, hk⟩ with _ | kF
    · rw [Option.elim_none, ite_eq_left (rfl : (0 : ℕ) = 0)]
      exact ⟨fun hn => absurd rfl hn, .pure ⟨hinv.map_pred (fun _ => or_congr_right
        ⟨fun ⟨a, b, c, i, hi, hic, hs⟩ => ⟨a, b, c, i, Nat.lt_succ_of_lt hi, hic, hs⟩,
         fun ⟨a, b, c, i, hi, hic, hs⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
           (fun h1 => ⟨a, b, c, i, h1, hic, hs⟩) fun h1 => by
             rw [show (⟨i, hic⟩ : Fin (P.tableCap j)) = ⟨k, hk⟩ from Fin.ext h1, hslk] at hs
             cases hs⟩) (fun _ _ => by omega), hwin⟩⟩
    · obtain ⟨x, hxa, hxs, rfl⟩ := (ctx.store_sem j h2j hlt ⟨u, hv⟩ hin).exists_of_mem_dom
        (((st.inner j h2j hlt ⟨u, hv⟩).table.tableMeta.mem_dom_iff kF).mpr ⟨⟨k, hk⟩, hslk⟩)
      let idV := (seeds.idAt j (Nat.one_le_of_lt h2j) hlt.le x).val
      obtain ⟨hbp, hbf⟩ := harvest_del_branch (skip := emitIdx)
        (dm := ⟨e.opMode, e.node, e.delNode, idV, e.delId⟩)
        (ctx.del_iff j h2j hlt ⟨u, hv⟩ hin x hxa hxs)
        (fun hd => harvestInner_slot_emit ctx h0j hrel hv hin hir₀ hir_t hk hxa hxs hd hslk hpbd
          ⟨hinv, hwin⟩) (fun hd => ⟨hinv.skip_del (iSlotK_succ ctx hin hk hxa hxs hslk) hd
            (fun _ _ => by omega), hwin⟩)
      rw [Option.elim_some]
      exact ⟨fun _ => hbp, .ite (fun h0 => absurd h0 (Nat.succ_ne_zero idV)) fun _ => hbf⟩
  refine ⟨⟨by omega, show ie.idBits + 4 < w by omega, hmb_w.trans_lt Nat.lt_two_pow_self,
    ((Nat.mul_le_mul_right _ hk.le).trans hmb_w).trans_lt Nat.lt_two_pow_self,
    ⟨_, rfl, by omega, hmb_w, hm_fbo, hfr_f⟩, ?_⟩, .mono ((readBitsAtGenProg_framedTriple (w := w)
      (a := ⟨ie.streamBase, ie.metaBitOff, ie.cap * (ie.idBits + 4), ie.w⟩)
      rfl (by omega) hm_fbo hfr_f).call_eq (c₂ := 2 + (2 + stepUpEmitCost P ℓ₀ j))
      (Set.empty_subset _) ?_) (by omega) fun _ _ h => h⟩
  · dsimp only [e, HarvestInnerCtx.iSlotEnv, hvRes, hvSt]
    simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
      laneGetGenProg_eq_pure, checkDelMatchProg_eq_pure, clientResult_pure, clientState_pure]
    rw [hiew, hlane]
    exact hbody.1
  · dsimp only [e, ie, HarvestInnerCtx.iSlotEnv]
    rw [laneGetGenProg_eq_pure, pure_bind, hlane]
    exact hbody.2

private theorem harvestInner_node_step {j rel emitIdx : ℕ} {t : Memory.State}
    (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (h0j : ℓ₀ ≤ j) (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ j)
    (hI : ctx.iNodeInv rootU1 hlt.le rel emitIdx t) :
    let P := canonicalSchedule h
    let env : InnerNodeEnv := ⟨ctx.iArgs, j, subtreeBase P ℓ₀ u₀.val j,
      iWp h w base j 0 s₀.mem, iWp h w base j 1 s₀.mem⟩
    HarvestInnerNodeStepPre w ((env, rel), emitIdx) t ∧
    Memory.FramedTriple w t (harvestInnerNodeStepProg ((env, rel), emitIdx))
      (48 + (6 + stepUpEmitCost P ℓ₀ j) * P.tableCap j) (queryModSet h w base)
      (ctx.iNodeInv rootU1 hlt.le (rel + 1)) := by
  intro P env
  obtain ⟨hv, hin⟩ := harvest_inSubtree_of_rel h0j u₀ hrel
  let v : Fin (P.numNodes j) := ⟨subtreeBase P ℓ₀ u₀.val j + rel, hv⟩
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  obtain ⟨hie_p, hie_ft, hmbd, hpbd⟩ := buildNodeInnerEnv_raw_spec ctx.u_le ctx.v_le
    (canonical_forest_frontier (ctx.frontier_le.trans_eq hI.1.frontier_eq.symm))
    hI.1.ready.descRep h2j hlt v
  obtain ⟨_, hfbo_p, _⟩ := canonical_nodeInner_bounds (w := w) (streamBase := sb) h h2j hlt v
  obtain ⟨_, _, hr_ie, hs_ie, hie_eq, _, rfl, ht_ie⟩ := hie_ft.exists_eq
  rw [ht_ie] at hs_ie hie_eq
  have hnd := ((SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) j h2j hlt.le v
    (coreView h w base mem_base)).mp (rootSubtree_focus_at h1₀ h2j hlt.le v hin
      ctx.subtree_rep)).1 j h2j hlt v (P.inSubtree_refl v)
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w sb j h2j hlt v
  have hir₀ : ctx.iRep h2j hlt v s₀.mem :=
    ((innerTableRep_core_iff h h2j hlt v le_rfl (st.inner j h2j hlt v).table mem_base).mpr
      ⟨hnd.metaRep, hnd.quotBits_le_w, hnd.valBits_le_w, hnd.quot_eq, hnd.val_eq⟩).congr
      (ctx.mid_eq _ _ (innerMeta_bounds h w sb h2j hlt v).1 hmbd.le)
      (fun o wd hl hu => ctx.pay_eq o wd (hp_lo.trans hl) (hu.trans hp_hi))
  have hend := (ctx.store_sem j h2j hlt v hin).node_key_end_iff (delSet := delSet)
    (cap := P.tableCap j) h0j hin rfl
    (atSlot := fun i idK => ∃ hi : i < P.tableCap j,
      (st.inner j h2j hlt v).table.tableMeta.slots ⟨i, hi⟩ = some idK)
    fun idK hd => let ⟨i, hs⟩ := ((st.inner j h2j hlt v).table.tableMeta.mem_dom_iff idK).mp hd
      ⟨i.val, i.isLt, i.isLt, hs⟩
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := harvestInnerSlotStepProg)
    (bodySafe := HarvestInnerSlotStepPre) (env := ctx.iSlotEnv j v.val rel)
    (n := P.tableCap j) (init := emitIdx) (s := t) (Q := ctx.iNodeInv rootU1 hlt.le (rel + 1))
    (ctx.iSlotInv rootU1 h2j hlt rel v)
    ⟨hI.1.map_pred (fun _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, hi, _⟩ =>
      absurd hi (Nat.not_lt_zero _)⟩) (fun _ => Or.inl), hI.2⟩
    (fun k hk _ _ hi _ =>
      harvestInner_slot_step ctx h0j hrel hv hin hir₀ hmbd hfbo_p hpbd hk hi)
    (fun _ _ ⟨hi, hw⟩ _ => ⟨hi.map_pred (fun y => or_assoc.trans (or_congr_right (hend y)))
      (fun _ _ => by omega), hw⟩)
  refine ⟨⟨hv.trans ((canonical_preForest_ctx h ctx.u_le).numNodes_fit j hlt.le), hie_p, ?_⟩,
    hie_eq.call_eq (Set.empty_subset _) hloop⟩
  dsimp only [env, HarvestInnerCtx.iArgs, hvRes, hvSt]
  rwa [hr_ie, hs_ie]

private theorem harvestInner_lvl_step {j emitIdx : ℕ} {t : Memory.State}
    (hlo : max 2 ℓ₀ ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hI : ctx.iLvlInv rootU1 j emitIdx t) :
    let P := canonicalSchedule h
    HarvestInnerLvlStepPre w (ctx.iArgs, (j, emitIdx)) t ∧
    Memory.FramedTriple w t (harvestInnerLvlStepProg (ctx.iArgs, (j, emitIdx)))
      (100 + (48 + (6 + stepUpEmitCost P ℓ₀ j) * P.tableCap j) * subtreeCount P ℓ₀ j)
      (queryModSet h w base)
      (fun out s' => out.1 = j + 1 ∧ ctx.iLvlInv rootU1 (j + 1) out.2 s') := by
  intro P
  have h2j : 2 ≤ j := (Nat.le_max_left _ _).trans hlo
  have h0j : ℓ₀ ≤ j := (Nat.le_max_right _ _).trans hlo
  have hfr_t := ctx.frontier_le.trans_eq hI.1.frontier_eq.symm
  have hfr_f := canonical_forest_frontier hfr_t
  have pf := canonical_preForest_ctx h ctx.u_le
  have hwp : ∀ fld < 4, iWp h w base j fld t.mem = iWp h w base j fld s₀.mem := fun fld hf => by
    have h1 := mul_add_le_of_lt (s := 4) (show j < P.depth + 1 from Nat.lt_succ_of_le hlt.le)
    have h2 := mul_add_le_of_lt (s := descFieldBits P) (by omega : j * 4 + fld < (P.depth + 1) * 4)
    rw [Nat.mul_assoc] at h2
    exact hI.2 _ _ (Or.inl (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h2 _)).trans
      ((canonical_harvestItemBounds h w base).path_le_items.trans (Nat.le_add_right _ _))))
  dsimp only [iWp] at hwp
  obtain ⟨hrc_p, hrc_ft⟩ :=
    harvest_readSubtreeRangeCap_canonical ctx.u_le hfr_t hI.1.ready h0j hlt.le u₀
  obtain ⟨hn_p, hn_ft⟩ :=
    readWorkPathNarrow_canonical_spec ctx.u_le hfr_f hlt.le (by decide : 0 < 4)
  obtain ⟨hi_p, hi_ft⟩ :=
    readWorkPathNarrow_canonical_spec ctx.u_le hfr_f hlt.le (by decide : 1 < 4)
  obtain ⟨_, _, hr_r, hs_r, hrc_eq, _, rfl, ht_r⟩ := hrc_ft.exists_eq
  obtain ⟨_, _, hr_n, hs_n, hn_eq, _, rfl, ht_n⟩ := hn_ft.exists_eq
  obtain ⟨_, _, hr_i, hs_i, hi_eq, _, rfl, ht_i⟩ := hi_ft.exists_eq
  rw [ht_r] at hs_r hrc_eq
  rw [ht_n] at hs_n hn_eq
  rw [ht_i] at hs_i hi_eq
  rw [hwp 0 (by decide)] at hr_n hn_eq
  rw [hwp 1 (by decide)] at hr_i hi_eq
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := harvestInnerNodeStepProg)
    (bodySafe := HarvestInnerNodeStepPre)
    (env := ⟨ctx.iArgs, j, subtreeBase P ℓ₀ u₀.val j, iWp h w base j 0 s₀.mem,
      iWp h w base j 1 s₀.mem⟩) (n := subtreeCount P ℓ₀ j) (init := emitIdx) (s := t)
    (Q := ctx.iLvlInv rootU1 (j + 1)) (ctx.iNodeInv rootU1 hlt.le)
    ⟨hI.1.map_pred (fun y => ⟨Or.inl, fun h => h.elim id fun ⟨ha, _, _, hn⟩ =>
      absurd hn (Nat.not_lt_of_ge (harvest_nodeAt_range h0j hlt.le
        (mem_activeAt_iff.mp ha).2).1)⟩) (fun _ => Or.inl), hI.2⟩
    (fun rel hrel _ _ hi _ => harvestInner_node_step ctx h2j hlt h0j hrel hi)
    (fun _ _ ⟨hi, hw⟩ _ => ⟨hi.map_pred (fun y =>
      ⟨fun h => h.elim (fun ⟨a, b, c, d⟩ => ⟨a, b, Nat.lt_succ_of_lt c, d⟩)
        (fun ⟨a, b, d, _⟩ => ⟨a, by omega, by omega, d⟩),
       fun ⟨a, b, c, d⟩ => if hs : sl y = j then Or.inr ⟨a, hs, d,
         (harvest_nodeAt_range h0j hlt.le (mem_activeAt_iff.mp a).2).2⟩
         else Or.inl ⟨a, b, by omega, d⟩⟩) (fun _ _ => by omega), hw⟩)
  have hj_fit : Fits w (j + 1) := ((Nat.le_succ_of_le hlt).trans ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 24) pf.fb_pos)).trans
    ((Nat.le_add_left _ _).trans pf.desc_le_fbo))).trans_lt pf.fit_fbo
  refine ⟨⟨hj_fit, hrc_p, ?_⟩, .mono (hrc_eq.call_eq (Set.empty_subset _)
    (hn_eq.call_eq (Set.empty_subset _) (hi_eq.call_eq (Set.empty_subset _)
      (hloop.call (c₂ := 0) subset_rfl fun e' _ hi _ =>
        .pure (Q := fun out s' => out.1 = j + 1 ∧ ctx.iLvlInv rootU1 (j + 1) out.2 s')
          (a := (j + 1, e')) ⟨rfl, hi⟩))))
    (by
      dsimp only [P]
      omega) fun _ _ h => h⟩
  dsimp only [HarvestInnerCtx.iArgs, innerParamsOf, canonicalEmitCoordEnv, hvRes, hvSt]
  rw [show (canonicalTreeLayout h w base).mm.w = w from rfl, hr_r, hs_r, hr_n, hs_n, hr_i, hs_i]
  exact ⟨hn_p, hi_p, hsafe⟩
end InnerAbbrev

/-- Canonical `TreeMemRep`-free specification for `harvestInnerGenProg` (`1 ≤ ℓ₀ ≤ depth`,
`count1 = 0`, level range `[max 2 ℓ₀, depth)`, `chk = True`, frame `Ops.queryModSet`). -/
theorem harvestInner_spec (rootU1 : ℕ)
    (ctx : HarvestInnerCtx h w base ℓ₀ tc opMode h1₀ hℓ₀ scheme st row mem_base seeds u₀
      S_dom delSet sl valOf acc₀ s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let tgt := (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter
      fun x => max 2 ℓ₀ ≤ sl x ∧ sl x < P.depth ∧ x ∉ delSet
    let arg : HarvestInnerArgs := ⟨innerParamsOf tl, sub3ParamsOf tl,
      canonicalEmitCoordEnv h w base ℓ₀ u₀.val, P.depth, workPathOffOf P, P.idBits ℓ₀ / 4,
      opMode, acc₀.length⟩
    HarvestInnerPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (harvestInnerGenProg arg) (harvestInnerCost P ℓ₀)
      (queryModSet h w base)
      (fun res s' => HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 0 (max 2 ℓ₀) P.depth True seeds u₀
        tgt valOf acc₀ s₀ res s' ∧ ItemWindowFrame h w base acc₀.length res s₀.mem s'.mem) := by
  intro P tl tgt arg
  let lo := max 2 ℓ₀
  let Q (res : ℕ) (s' : Memory.State) := HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 0 (max 2 ℓ₀)
    P.depth True seeds u₀ tgt valOf acc₀ s₀ res s' ∧
    ItemWindowFrame h w base acc₀.length res s₀.mem s'.mem
  have hI₀ : ctx.iLvlInv rootU1 lo acc₀.length s₀ :=
    ⟨HarvestRecsInv.empty_init ctx.wf ctx.ready ctx.prefix_ok
      (fun _ ⟨_, _, _, _⟩ => by omega), fun _ _ _ => rfl⟩
  have hfrom : HarvestInnerFromPre w (arg, lo) s₀ ∧
      Memory.FramedTriple w s₀ (harvestInnerFromProg (arg, lo)) (harvestInnerCost P ℓ₀)
        (queryModSet h w base) Q := by
    by_cases hlt : lo < P.depth
    · obtain ⟨hsafe, hiter⟩ := Memory.FramedTriple.iterate_sum (body := harvestInnerLvlStepProg)
        (safe := HarvestInnerLvlStepPre) (d := arg) (n := P.depth - lo) (a₀ := (lo, acc₀.length))
        (s := s₀) (Q := fun out s' => Q out.2 s')
        (fun k => 100 + (48 + (6 + stepUpEmitCost P ℓ₀ (lo + k)) * P.tableCap (lo + k)) *
          subtreeCount P ℓ₀ (lo + k))
        (fun k out s' => out.1 = lo + k ∧ ctx.iLvlInv rootU1 (lo + k) out.2 s') ⟨rfl, hI₀⟩
        (fun k hk ⟨j, e⟩ t ⟨hj, hi⟩ _ => by
          dsimp only at hj hi
          subst hj
          exact harvestInner_lvl_step ctx (Nat.le_add_right lo k) (by omega : lo + k < P.depth) hi)
        (fun _ _ ⟨_, hi, hw⟩ _ => hi.to_winPost hw ctx.u_le h1₀ le_rfl ctx.ready ctx.emit_cap
          (fun x => by
            dsimp only [HarvestInnerCtx.iLvlK, tgt]
            rw [Nat.add_sub_of_le hlt.le, Finset.mem_filter])
          (fun _ h0 => absurd h0 (Nat.lt_irrefl 0)))
      refine ⟨fun _ => hsafe, ?_⟩
      dsimp only [harvestInnerFromProg, harvestInnerIterProg, harvestInnerCost]
      rw [show arg.depth = P.depth from rfl, ite_eq_left hlt, Finset.sum_Ico_eq_sum_range]
      exact hiter.call (c₂ := 0) subset_rfl fun out _ hq _ => .pure (a := out.2) hq
    · refine ⟨fun h' => absurd h' hlt, ?_⟩
      dsimp only [harvestInnerFromProg]
      rw [show arg.depth = P.depth from rfl, ite_eq_right hlt]
      exact .pure (hI₀.1.to_winPost hI₀.2 ctx.u_le h1₀ le_rfl ctx.ready ctx.emit_cap
        (fun x => by
          dsimp only [HarvestInnerCtx.iLvlK, tgt]
          rw [Finset.mem_filter]
          exact ⟨fun ⟨_, _, _, _⟩ => by omega, fun ⟨_, _, _, _⟩ => by omega⟩)
        (fun _ h0 => absurd h0 (Nat.lt_irrefl 0)))
  have hw2 := (canonical_preForest_ctx h ctx.u_le).two_le_w
  dsimp only [harvestInnerGenProg]
  rw [show arg.emit.lvl0 = ℓ₀ from rfl]
  by_cases h2 : ℓ₀ < 2
  · rw [show lo = 2 by omega] at hfrom
    rw [ite_eq_left h2]
    exact ⟨⟨hw2, fun _ => hfrom.1, fun hn => absurd h2 hn⟩, hfrom.2⟩
  · rw [show lo = ℓ₀ by omega] at hfrom
    rw [ite_eq_right h2]
    exact ⟨⟨hw2, fun hy => absurd hy h2, fun _ => hfrom.1⟩, hfrom.2⟩
end InnerSpec

/-! ## Section 3: Closed Non-Vacuity Witness -/

/-- Unconditional closed witness from `exists_canonical_desc_witness` (`U = V = 2 ^ (2 * L)`,
`4 ≤ depth`) exercising `Ops.buildNodeInnerEnv_raw_spec` (without `ClmulTabRep` or `TreeMemRep`),
`harvestInnerCost P P.depth = 0`, `realizesBounded_harvestRoot`, and
`realizesBounded_harvestInner`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      BuildNodeInnerEnvPre w (((innerParamsOf tl, sub3ParamsOf tl), 2), 0) s ∧
      harvestInnerCost P P.depth = 0 ∧
      RealizesBounded .exact harvestRootGenProg encode encode HarvestRootPre (fun _ _ => 0) ∧
      RealizesBounded .exact harvestInnerGenProg encode encode HarvestInnerPre (fun _ _ => 0) := by
  obtain ⟨L, h, s, hd4, _, hfr, _, hdesc, _⟩ := exists_canonical_desc_witness
  let P := canonicalSchedule h
  obtain ⟨hie_p, _⟩ := buildNodeInnerEnv_raw_spec le_rfl le_rfl (canonical_forest_frontier hfr)
    hdesc le_rfl (Nat.lt_of_lt_of_le (by decide : 2 < 4) hd4) ⟨0, P.numNodes_pos 2⟩
  have hc0 : harvestInnerCost P P.depth = 0 := by
    dsimp only [harvestInnerCost]
    rw [Finset.Ico_eq_empty_of_le (Nat.le_max_right 2 P.depth), Finset.sum_empty]
  exact ⟨L, h, s, hie_p, hc0, realizesBounded_harvestRoot, realizesBounded_harvestInner⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
