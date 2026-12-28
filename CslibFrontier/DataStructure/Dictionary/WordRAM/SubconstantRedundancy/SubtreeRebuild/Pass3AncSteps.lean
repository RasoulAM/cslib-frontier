/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3AncWalk
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Root
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3SubSteps
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Pass-3 Strict-Ancestor Writeback: Scan Loop and Framing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Re-exports `Pass3AncCtx`,
`pass3AncWalkCost`, and `Pass3AncWaitPost` from `Pass3AncWalk.lean`, and defines the `36`-word
argument record `Pass3AncArgs`, the non-resizing `CoreRegion` footprint `pass3AncFp`, and the
parameter-free (`¬ReadsWidth`) external-item scan loop `pass3AncLoopProg` (composed with root
preparation, root finalization, abstract table assembly, and a closed witness in `Pass3Anc.lean`).

For each item `i = 0, …, len - 1` carrying the external sentinel `slotCodeLevel qB f1 = depth + 1`
(rank `sc = Uext.orderedRank i`), `pass3AncLoopProg` reads `(jExt, sExt)` from the external table,
walks upward from level `ℓ₀ - 1` to `jExt` via `pass3AncWalkProg` (pushing onto each
strict-ancestor waiting list `jExt < m < ℓ₀` in increasing-index LIFO order), and writes the
recombined `(id, quot, val)` into root slot `(u₁, sExt)` (also inserting into root `u₁`'s B+-tree
when `incMode = 1`) or inner slot `(jExt, ancestorAt jExt u₀, sExt)`. All writes keep
`.rootPoolDir`, all seeds, root headers, and overflow buckets untouched.

## Main definitions

* `SubtreeRebuild.Pass3AncArgs`, `SubtreeRebuild.encPass3AncArgs`,
  `SubtreeRebuild.Pass3AncLoopEnv`, `SubtreeRebuild.encPass3AncLoopEnv`: `36`-word top-level
  argument record and `39`-word scan-loop environment with faithful register encodings.
* `SubtreeRebuild.pass3AncFp`: non-resizing `CoreRegion` write footprint.
* `SubtreeRebuild.pass3AncLoopProg`, `SubtreeRebuild.Pass3AncLoopPre`: non-exposed external-item
  scan loop and safety domain.
* `SubtreeRebuild.pass3AncRootMapAt`, `SubtreeRebuild.Pass3AncRootSlots`,
  `SubtreeRebuild.Pass3AncInnerInv`, `SubtreeRebuild.Pass3AncLoopPost`: prefix-updated root map,
  per-slot predicates, and scan-loop postcondition.

## Main results

* `SubtreeRebuild.realizesBounded_pass3AncLoop`: uniform `RealizesBounded .exact` (`work = 0`)
  certificate for `pass3AncLoopProg`.
* `SubtreeRebuild.pass3Anc_root_slot_lt`, `SubtreeRebuild.pass3Anc_item_slot_inj`: level-1 slot
  bound and external-item target injectivity derived from `Pass3AncCtx`.
* `SubtreeRebuild.pass3Anc_slice_of_mod`, `SubtreeRebuild.pass3FinalizeRootFp_disj_node`,
  `SubtreeRebuild.pass3Anc_frame_fin`: root B+-tree slice congruence across a `coreView` footprint
  disjoint from `rootSpanWith h .seeds u₁ .btree`, disjointness of every node slot from
  `pass3FinalizeRootFp`, and transport of `Pass3AncLoopPost`'s footprint, `rootPoolPot`,
  inner-slot invariants, and waiting-list postconditions across `pass3FinalizeRootFp h u₁ 0`.
* `SubtreeRebuild.pass3AncLoop_spec`: paired `SeedsAndDescReady`, `Pass3AncLoopPre`, and
  `Memory.FramedTriple` (`cost ≤ 12 * len + (2386 + pass3AncWalkCost P ℓ₀) * extLen`) from
  `Pass3PrepRootExtPost`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp
open BitPackedArray Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc InnerStorageTable
open InnerStorageWait Layout Ops PrimStepCoordProg RootBTree RootPool RootStorage SubtreeHarvest
open SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open Cslib.ForMathlib.Finset (card_filter_orderedRank orderedRank_lt_card)

/-! ## Section 1: Arguments, Footprint, Loop Programs, and Realization -/

/-- `36`-word argument record for Pass-3 strict-ancestor writeback and root finalization. -/
structure Pass3AncArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Level-3 DFS subtree region parameters (`3` words). -/
  s3 : Sub3Params
  /-- Starting bit offset of the inner-node payload region (`payloadBaseOffOf h`). -/
  payloadBaseOff : ℕ
  /-- Leaf spillover slot bit width (`tl.sp.memBits`), used to compute `valLowBitsOf h`. -/
  memBits : ℕ
  /-- Starting bit offset of the packed subtree-item buffer. -/
  itemsBitOff : ℕ
  /-- Starting bit offset of the external strict-ancestor slot table. -/
  extTabBitOff : ℕ
  /-- Root level `ℓ₀` of the rebuilt subtree (`2 ≤ ℓ₀ ≤ depth`). -/
  lvl0 : ℕ
  /-- Target level-1 root index `u₁ < fe.numRoots`. -/
  rootU1 : ℕ
  /-- Number of packed items in the subtree-item buffer. -/
  len : ℕ
  /-- Number of external strict-ancestor table entries. -/
  extLen : ℕ
  /-- Operation mode: `1` increments `readRootCount` by `1`; every `opMode ≠ 1` keeps it. -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `36`-word register encoding of `Pass3AncArgs`. -/
word_enc_structure encPass3AncArgs : Pass3AncArgs where
  fe : encRootForestEnv, sw : encStepWaitCtx, s3 : encSub3Params,
  payloadBaseOff : wordWords, memBits : wordWords, itemsBitOff : wordWords,
  extTabBitOff : wordWords, lvl0 : wordWords, rootU1 : wordWords,
  len : wordWords, extLen : wordWords, opMode : wordWords

instance : WordEncoding Pass3AncArgs := ⟨36, encPass3AncArgs⟩

/-- `39`-word scan-loop environment pairing `Pass3AncArgs` with decoded `(qB, lv, incMode)`. -/
structure Pass3AncLoopEnv where
  /-- Top-level `36`-word Pass-3 strict-ancestor arguments. -/
  a : Pass3AncArgs
  /-- Slot-code shift width `P.idBits ℓ₀ / 4`. -/
  qB : ℕ
  /-- Relocated low-value bit width `valLowBitsOf h`. -/
  lv : ℕ
  /-- Incremental B+-tree mode (`1` inserts into root `u₁`'s slice; `0` defers to rebuild). -/
  incMode : ℕ
  deriving DecidableEq

/-- Faithful `39`-word register encoding of `Pass3AncLoopEnv`. -/
word_enc_structure encPass3AncLoopEnv : Pass3AncLoopEnv where
  a : encPass3AncArgs, qB : wordWords, lv : wordWords, incMode : wordWords

instance : WordEncoding Pass3AncLoopEnv := ⟨39, encPass3AncLoopEnv⟩

/-- Non-resizing `CoreRegion` write footprint of Pass-3 strict-ancestor writeback: `.scratch`,
root `u₁`'s `.hdr`, `.btree`, `.keys`, and `.quots` slots, `rootPoolValSpan h`, and strict-ancestor
`.wait`, `.nodeMeta`, and `.payload` slots at `2 ≤ j ≤ depth` with `j < ℓ₀`. -/
@[expose] def pass3AncFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    rg = .scratch ∨
    (∃ f : RootSlot, (f = .hdr ∨ f = .btree ∨ f = .keys ∨ f = .quots) ∧
      (rootSpanWith h .seeds u₁ f).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ f).bits) ∨
    ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (hlt : j < ℓ₀) (f : NodeSlot),
      (f = .wait ∨ f = .nodeMeta ∨ f = .payload) ∧
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).bits), ∅⟩

private def p3aWriteRootExtProg : P3RootItemArgs × ℕ → Memory.Prog Unit
  | (ra, incMode) => do
    pass3WriteRootItemProg ra
    if incMode = 1 then do
      let se ← mkRootSliceEnvGenProg (ra.fe, ra.u1)
      btreeInsertGenProg (se, (ra.k, ra.sc))
    else pure ()

private def P3AncWriteRootExtPre (w : ℕ) : P3RootItemArgs × ℕ → Memory.State → Prop
  | (ra, incMode), s =>
    let s₁ := (Memory.spec 0).clientState s (pass3WriteRootItemProg ra)
    Fits w 1 ∧ Pass3WriteRootItemPre w ra s ∧
    (incMode = 1 → MkRootSliceEnvPre w (ra.fe, ra.u1) s₁ ∧
      BTreeInsertPre w (rootSliceEnv ra.fe ra.u1, (ra.k, ra.sc)) s₁)

private theorem realizesBounded_p3aWriteRootExt :
    RealizesBounded .exact p3aWriteRootExtProg encode encode
      P3AncWriteRootExtPre (fun _ _ => 0) := by
  realize [realizesBounded_pass3WriteRootItem, realizesBounded_mkRootSliceEnvGen,
    realizesBounded_btreeInsertGen]
  all_goals
    rcases d with ⟨ra, incMode⟩
    obtain ⟨_, _, hins⟩ := h
    first
    | assumption
    | (obtain ⟨hmk, hbi⟩ := hins (by omega)
       try rw [clientState_mkRootSliceEnvGenProg]
       try rw [clientResult_mkRootSliceEnvGenProg]
       first | exact hmk | exact hbi)

private structure P3AncExtItem where
  sc : ℕ
  coord : LevelCoordWord
  highV : ℕ
  deriving DecidableEq
private word_enc_structure encP3AncExtItem : P3AncExtItem where
  sc : wordWords, coord : encLevelCoordWord, highV : wordWords
private instance : WordEncoding P3AncExtItem := ⟨5, encP3AncExtItem⟩

private def p3aExtBodyProg : Pass3AncLoopEnv × P3AncExtItem → Memory.Prog Unit
  | (e, x) => do
    let fb := e.a.sw.de.descFieldBits
    let b := e.a.extTabBitOff + x.sc * (4 * fb)
    let jExt ← readBitsAtGenProg ⟨e.a.fe.streamBase, b, fb, e.a.fe.w⟩
    let sExt ← readBitsAtGenProg ⟨e.a.fe.streamBase, b + fb, fb, e.a.fe.w⟩
    let top ← pure (e.a.lvl0 - 1)
    let ws ← pass3AncWalkProg ((e.a.sw, ⟨top, x.coord⟩), top - jExt)
    if jExt = 1 then
      p3aWriteRootExtProg
        (⟨e.a.fe, e.a.rootU1, sExt, ws.coord.id, ws.coord.quot, x.highV, e.lv, 1⟩, e.incMode)
    else
      pass3WriteInnerItemProg
        ⟨⟨e.a.sw.de.sc.streamBase, e.a.sw.de.sc.w, e.a.sw.de.descBaseOff, fb,
          e.a.payloadBaseOff, e.a.fe.valBits⟩,
          e.a.s3, jExt, ws.coord.node, sExt, ws.coord.id, ws.coord.quot, x.highV, e.lv, 1⟩

private def P3AncExtBodyPre (w : ℕ) : Pass3AncLoopEnv × P3AncExtItem → Memory.State → Prop
  | (e, x), s =>
    let fb := e.a.sw.de.descFieldBits
    let b := e.a.extTabBitOff + x.sc * (4 * fb)
    let jExt := readBitsAt e.a.fe.streamBase b fb e.a.fe.w s.mem
    let sExt := readBitsAt e.a.fe.streamBase (b + fb) fb e.a.fe.w s.mem
    let top := e.a.lvl0 - 1
    let wp := pass3AncWalkProg ((e.a.sw, ⟨top, x.coord⟩), top - jExt)
    let ws := (Memory.spec 0).clientResult s wp
    let s₁ := (Memory.spec 0).clientState s wp
    Fits w 4 ∧ Fits w (4 * fb) ∧ Fits w (b + fb) ∧ 1 ≤ e.a.lvl0 ∧ jExt ≤ top ∧
    BitAccessPre w ⟨e.a.fe.streamBase, b, fb, e.a.fe.w⟩ s ∧
    BitAccessPre w ⟨e.a.fe.streamBase, b + fb, fb, e.a.fe.w⟩ s ∧
    Pass3AncWalkPre w ((e.a.sw, ⟨top, x.coord⟩), top - jExt) s ∧
    (jExt = 1 → P3AncWriteRootExtPre w
      (⟨e.a.fe, e.a.rootU1, sExt, ws.coord.id, ws.coord.quot, x.highV, e.lv, 1⟩, e.incMode) s₁) ∧
    (jExt ≠ 1 → Pass3WriteInnerItemPre w
      ⟨⟨e.a.sw.de.sc.streamBase, e.a.sw.de.sc.w, e.a.sw.de.descBaseOff, fb,
        e.a.payloadBaseOff, e.a.fe.valBits⟩,
        e.a.s3, jExt, ws.coord.node, sExt, ws.coord.id, ws.coord.quot, x.highV, e.lv, 1⟩ s₁)

private theorem realizesBounded_p3aExtBody :
    RealizesBounded .exact p3aExtBodyProg encode encode P3AncExtBodyPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_pass3AncWalk,
    realizesBounded_p3aWriteRootExt, realizesBounded_pass3WriteInnerItem]
  all_goals
    rcases d with ⟨e, x⟩
    obtain ⟨_, _, _, _, _, hr0, hr1, hwk, hrt, hin⟩ := h
    try simp only [clientState_readBitsAtGenProg] at *
    try simp only [clientResult_readBitsAtGenProg] at *
    first
    | exact hr0 | exact hr1 | exact hwk | exact hrt (by omega) | exact hin (by omega)
    | omega | wram_omega

private def p3aStepProg : Pass3AncLoopEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let fb := e.a.sw.de.descFieldBits
    let it ← readItemTupleGenProg
      (⟨e.a.fe.w, e.a.fe.streamBase, e.a.itemsBitOff, fb, 6 * fb + 1⟩, i)
    let lc ← pure (it.f1 >>> (2 * e.qB))
    let sc ← pure (it.f1 &&& ((1 <<< e.qB) - 1))
    let extLvl ← pure (e.a.sw.depth + 1)
    if lc = extLvl then do
      p3aExtBodyProg (e, ⟨sc, ⟨it.f3, it.f0, it.f2⟩, it.f5⟩)
      pure (i + 1)
    else pure (i + 1)

private def P3AncStepPre (w : ℕ) : Pass3AncLoopEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    let fb := e.a.sw.de.descFieldBits
    let buf : ItemBufEnv := ⟨e.a.fe.w, e.a.fe.streamBase, e.a.itemsBitOff, fb, 6 * fb + 1⟩
    let it := (Memory.spec 0).clientResult s (readItemTupleGenProg (buf, i))
    let s₁ := (Memory.spec 0).clientState s (readItemTupleGenProg (buf, i))
    Fits w 6 ∧ Fits w (6 * fb + 1) ∧ 2 * e.qB < w ∧ Fits w (e.a.sw.depth + 1) ∧ Fits w (i + 1) ∧
    ReadItemTuplePre w (buf, i) s ∧
    (it.f1 >>> (2 * e.qB) = e.a.sw.depth + 1 →
      P3AncExtBodyPre w (e, ⟨it.f1 &&& ((1 <<< e.qB) - 1), ⟨it.f3, it.f0, it.f2⟩, it.f5⟩) s₁)

private theorem realizesBounded_p3aStep :
    RealizesBounded .exact p3aStepProg encode encode P3AncStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readItemTupleGen, realizesBounded_p3aExtBody]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨_, _, hqb, _, _, hrd, hext⟩ := h
    have _ : w < 2 ^ w := Nat.lt_two_pow_self
    have _ : 2 ^ e.qB < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have _ : 1 ≤ 2 ^ e.qB := Nat.one_le_two_pow
    first
    | exact hrd | exact hext (by omega)
    | (try rw [Nat.one_shiftLeft]
       first | omega | wram_omega)

/-- Non-exposed parameter-free (`¬ReadsWidth`) external-item scan loop of Pass-3 strict-ancestor
writeback, iterating `fuel` item steps from index `i₀`. -/
def pass3AncLoopProg : (Pass3AncLoopEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((e, i₀), fuel) => iterate p3aStepProg e fuel i₀

/-- Non-exposed safety domain for `pass3AncLoopProg`, discharged by `pass3AncLoop_spec`. -/
def Pass3AncLoopPre (w : ℕ) : (Pass3AncLoopEnv × ℕ) × ℕ → Memory.State → Prop :=
  fun ((e, i₀), fuel) s => iterationSafe p3aStepProg P3AncStepPre w e fuel i₀ s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3AncLoopProg`. -/
theorem realizesBounded_pass3AncLoop :
    RealizesBounded .exact pass3AncLoopProg encode encode Pass3AncLoopPre (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (encode (α := Pass3AncLoopEnv)) (encode (α := ℕ))
    realizesBounded_p3aStep fun ⟨_, _⟩ _ => by
      dsimp only [p3aStepProg]
      rw [memoryCost_bind', memoryCost_readItemTupleGenProg]
      omega

/-! ## Section 2: Slot Predicates and Loop Postcondition -/

/-- Pure root B+-tree map obtained from `baseMap` by inserting `keyOf i ↦ some (slotOf i)` for
each index `i ∈ R` with `i.val < k` in increasing order. -/
@[expose] def pass3AncRootMapAt {len : ℕ} (baseMap : ℕ → Option ℕ)
    (R : Finset (Fin len)) (keyOf slotOf : Fin len → ℕ) : ℕ → ℕ → Option ℕ
  | 0 => baseMap
  | k + 1 =>
    let prev := pass3AncRootMapAt baseMap R keyOf slotOf k
    if hk : k < len then
      if (⟨k, hk⟩ : Fin len) ∈ R then
        Function.update prev (keyOf ⟨k, hk⟩) (some (slotOf ⟨k, hk⟩))
      else prev
    else prev

/-- Prefix-`k` dense root-slot readback invariant for root `u₁` against pool values `vs`. -/
@[expose] def Pass3AncRootSlots {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V)
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (s₀ : Memory.State)
    (vs : ℕ → ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w base).fe
  let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
  (∀ i ∈ Uext, i.val < k →
    let e := readExtEntry dec s₀.mem (Uext.orderedRank i)
    e.jExt = 1 →
      readRootKey fe mem u₁ e.sExt =
        (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
      readRootQuot fe mem u₁ e.sExt =
        (seeds.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
      vs u₁ e.sExt = (valOf i).val) ∧
  (∀ sl < cnts u₁,
    (∀ i ∈ Uext, i.val < k → (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = 1 →
      (readExtEntry dec s₀.mem (Uext.orderedRank i)).sExt ≠ sl) →
    readRootKey fe mem u₁ sl = readRootKey fe s₀.mem u₁ sl ∧
    readRootQuot fe mem u₁ sl = readRootQuot fe s₀.mem u₁ sl ∧ vs u₁ sl = rawVals u₁ sl)

/-- Prefix-`k` SWAR-lane and payload-slice invariant for strict-ancestor inner node `j`. -/
@[expose] def Pass3AncInnerInv {U V n R p_min q_min p_max q_max ℓ₀ len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (s₀ : Memory.State)
    (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
    ((canonicalSchedule h).ancestorAt hlt.le u₀).val
  (∀ i ∈ Uext, i.val < k →
    let e := readExtEntry dec s₀.mem (Uext.orderedRank i)
    e.jExt = j →
      laneGet (ie.idBits + 4)
          (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w mem) e.sExt =
        (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)).val + 1 ∧
      readBitsAt ie.streamBase (ie.payloadBitOff + e.sExt * innerSlotBits ie) ie.quotBits w mem =
        (seeds.quotAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)).val ∧
      readBitsAt ie.streamBase (ie.payloadBitOff + e.sExt * innerSlotBits ie + ie.quotBits)
          ie.valBits w mem = (valOf i).val) ∧
  (∀ sl < ie.cap,
    (∀ i ∈ Uext, i.val < k → (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = j →
      (readExtEntry dec s₀.mem (Uext.orderedRank i)).sExt ≠ sl) →
    laneGet (ie.idBits + 4) (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w mem) sl =
      laneGet (ie.idBits + 4)
        (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w s₀.mem) sl ∧
    ∀ o wd, ie.payloadBitOff + sl * innerSlotBits ie ≤ o →
      o + wd ≤ ie.payloadBitOff + sl * innerSlotBits ie + innerSlotBits ie →
      readBitsAt ie.streamBase o wd w mem = readBitsAt ie.streamBase o wd w s₀.mem)

/-- Postcondition of `pass3AncLoop_spec`, handed to root finalization in `Pass3Anc.lean`. -/
structure Pass3AncLoopPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ u₁ len extLen : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ : Memory.State) (out : Pass3PrepRootExtOut) (t : Memory.State) : Prop where
  /-- Memory frontier matches `s₀`. -/
  fr : t.frontier = s₀.frontier
  /-- Post-loop memory is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Cumulative `coreView` changes from `s₀` lie inside `pass3AncFp h ℓ₀ u₀ u₁`. -/
  mod : ModifiesStore (pass3AncFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Every active root's stored count and lazy insertion counter are unchanged from `s₀`. -/
  hdr_eq : ∀ u < (canonicalTreeLayout h w base).fe.numRoots,
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u ∧
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Shared root-pool potential is unchanged from `s₀` for every count vector. -/
  poolPot_eq : ∀ cnts',
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s₀.mem
  /-- Raw shared root pool, bounded sibling/overflow agreement, and completed root-slot readback. -/
  root :
    let fe := (canonicalTreeLayout h w base).fe
    ∃ vs, RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vs t.mem ∧
      (∀ u < 2 * fe.numRoots, u ≠ u₁ → ∀ i < cnts u, vs u i = rawVals u i) ∧
      Pass3AncRootSlots h w base u₁ seeds xk Uext valOf cnts rawVals s₀ vs len t.mem
  /-- Incremental-mode slice validity or deferred-rebuild threshold overflow. -/
  mode :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    (out.incMode = 1 →
      readRootInsCount fe s₀.mem u₁ + out.c1Ext ≤ 2 * fe.tableCap1 ∧
      ValidRootSlice P (readRootInsCount fe s₀.mem u₁ + out.c1Ext)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (pass3AncRootMapAt (clearedRootMap dec s₀.mem (rootMapOf fe s₀.mem u₁) extLen)
          (Uext.filter fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = 1)
          (fun i => (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val)
          (fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).sExt) len)) ∧
    (out.incMode ≠ 1 → 2 * fe.tableCap1 < readRootInsCount fe s₀.mem u₁ + out.c1Ext)
  /-- Level-1 external count is at most `extLen`. -/
  c1_le : out.c1Ext ≤ extLen
  /-- Completed inner-slot invariants at every strict ancestor `2 ≤ j < ℓ₀`. -/
  inner : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt len t.mem
  /-- Completed waiting-list postconditions at every strict ancestor `2 ≤ j < ℓ₀`. -/
  wait : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncWaitPost h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt t.mem

/-! ## Section 3: Loop Cost and `coreView` Framing Helpers -/

section Helpers

private theorem p3a_loop_cost_eq {len extLen C : ℕ} {Uext : Finset (Fin len)}
    (hcard : Uext.card = extLen) :
    ∑ k ∈ Finset.range len, (12 + if k ∈ Uext.image Fin.val then C else 0) =
      12 * len + C * extLen := by
  have hflt : (Finset.range len).filter (fun k => k ∈ Uext.image Fin.val) =
      Uext.image Fin.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨And.right, fun ⟨i, hi, hk⟩ => ⟨lt_of_eq_of_lt hk.symm i.isLt, i, hi, hk⟩⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_filter, hflt,
    Finset.sum_const, smul_eq_mul, smul_eq_mul,
    Finset.card_image_of_injective _ Fin.val_injective, hcard, Nat.mul_comm len 12,
    Nat.mul_comm extLen C]

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev p3a_sreg (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w base).mm.streamBase
    ((canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w)

private def p3a_bodyFp (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    rg = .scratch ∨
    (∃ f : RootSlot, (f = .btree ∨ f = .keys ∨ f = .quots) ∧
      (rootSpanWith h .seeds u₁ f).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ f).bits) ∨
    ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (hlt : j < ℓ₀) (f : NodeSlot),
      (f = .wait ∨ f = .nodeMeta ∨ f = .payload) ∧
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).bits), ∅⟩

private def p3a_rootExtFp (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ) :
    StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    (∃ f : RootSlot, (f = .btree ∨ f = .keys ∨ f = .quots) ∧
      (rootSpanWith h .seeds u₁ f).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ f).bits) ∨
    ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits), ∅⟩

private theorem p3a_body_sub_anc (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} (rg : CoreRegion) :
    (p3a_bodyFp h ℓ₀ u₀ u₁).bits rg ⊆ (pass3AncFp h ℓ₀ u₀ u₁).bits rg :=
  fun _ hx => hx.imp id fun h1 => h1.imp (fun ⟨f, hf, hp, hi⟩ => ⟨f, .inr hf, hp, hi⟩) id

private theorem p3a_ancFp_empty (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {rg : CoreRegion}
    (hrg : rg = .clmul ∨ rg = .tabs ∨ rg = .seeds ∨ rg = .items ∨
      rg = .rootOverflowSlots ∨ rg = .rootPoolDir) (i : ℕ) :
    i ∉ (pass3AncFp h ℓ₀ u₀ u₁).bits rg := by
  rintro (hs | ⟨f, hf, hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, _, f, hf, hp, _⟩)
  · rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hs
  · rcases hf with rfl | rfl | rfl | rfl <;>
      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp
  · rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp
  · refine absurd hp ?_
    rcases hf with rfl | rfl | rfl <;> rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [nodeSpanWith] <;> (try split_ifs) <;> exact fun hx => by cases hx

private theorem p3a_read_span {w base off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State} (p : BitSpan CoreRegion)
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hfit : coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1))
    (hlo : coreStreamCut h p.port.toFin.val + p.off ≤ off)
    (hhi : off + k ≤ coreStreamCut h p.port.toFin.val + p.off + p.len)
    (hout : ∀ i ∈ p.bits, i ∉ F.bits p.port) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s'.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s.mem :=
  pass3Sub_read_fits h p.port hwf hwf' hmod ((Nat.le_add_right _ _).trans hlo) (hhi.trans hfit)
    fun _ _ => hout _ ⟨by omega, by omega⟩

private theorem p3a_pool_of_mod {w base V' : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {F : StoreFootprint CoreRegion}
    {cnts : ℕ → ℕ} {vs : ℕ → ℕ → ℕ} {s s' sRef : Memory.State}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe sRef)
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hdir : ∀ i, i ∉ F.bits .rootPoolDir)
    (hval : ∀ i ∈ (rootPoolValSpan h).bits, i ∉ F.bits .valStore)
    (hrep : RootPoolRep V' (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s.mem) :
    RootPoolRep V' (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s'.mem :=
  hrep.congr
    (fun _ hi => pass3Sub_read_fits h .rootPoolDir hwf hwf' hmod (Nat.le_add_right _ _)
      (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hi) _)).trans
        hv.pool.hdir_val) (fun _ _ => hdir _))
    (fun _ hp => p3a_read_span h (rootPoolValSpan h) hwf hwf' hmod
      (rootPoolValSpan_fit h) (Nat.le_add_right _ _)
      ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hp) _)) hval)

private theorem p3a_poolPot_of_anc {w base ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore (pass3AncFp h ℓ₀ u₀ u₁) (coreView h w base s.mem)
      (coreView h w base s'.mem)) (cnts' : ℕ → ℕ) :
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s'.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h2n⟩ := rootOff_le (canonicalTreeLayout h w base).fe
  refine Finset.sum_congr rfl fun u hu => congrArg (rootSlabPot _ _) ?_
  exact pass3Sub_read_fits h .rootPoolDir hwf hwf' hmod (Nat.le_add_right _ _)
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (mul_add_le_of_lt ((Nat.add_lt_add_left (Finset.mem_range.mp hu) 2).trans_le h2n)) _))
    (fun _ _ => p3a_ancFp_empty h (.inr (.inr (.inr (.inr (.inr rfl))))) _)

/-- Preserve `extractBTreeSlice` for root `u₁` across any `coreView` modification that does not
resize `.rootMeta` or touch `rootSpanWith h .seeds u₁ .btree`. -/
theorem pass3Anc_slice_of_mod {w base u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hu : u₁ < (canonicalSchedule h).numNodes 1)
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hres : .rootMeta ∉ F.resize)
    (hout : ∀ i ∈ (rootSpanWith h .seeds u₁ .btree).bits, i ∉ F.bits .rootMeta) :
    extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m' =
      extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m := by
  have h1 := extractBTreeSlice_core_eq h hU (le_refl (base + totalSpaceWords h w)) ⟨u₁, hu⟩ m
  have h2 := extractBTreeSlice_core_eq h hU (le_refl (base + totalSpaceWords h w)) ⟨u₁, hu⟩ m'
  dsimp only at h1 h2
  exact h2.symm.trans ((congrArg
    (fun x : Cslib.WordRAM.AddressSpace => extractBTreeSlice _ _ (x.packWords w))
    (BitSpan.get_eq_of_disjoint (rootSpanWith h .seeds u₁ .btree) hmod hres
      (Set.disjoint_left.mpr hout))).trans h1)

private theorem p3a_rootKQ_of_mod {w base u₁ sc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hsc : sc < (canonicalTreeLayout h w base).fe.tableCap1)
    (hk_out : ∀ i ∈ (rootSpanWith h .seeds u₁ .keys).bits, i ∉ F.bits .rootMeta)
    (hq_out : ∀ i ∈ (rootSpanWith h .seeds u₁ .quots).bits, i ∉ F.bits .rootMeta) :
    readRootKey (canonicalTreeLayout h w base).fe s'.mem u₁ sc =
        readRootKey (canonicalTreeLayout h w base).fe s.mem u₁ sc ∧
      readRootQuot (canonicalTreeLayout h w base).fe s'.mem u₁ sc =
        readRootQuot (canonicalTreeLayout h w base).fe s.mem u₁ sc := by
  obtain ⟨⟨hk1, hk2⟩, ⟨hq1, hq2⟩⟩ :=
    pass3Sub_rootKQ_in_span (w := w) (base := base) (u₁ := u₁) h hsc
  exact ⟨p3a_read_span h (rootSpanWith h .seeds u₁ .keys) hwf hwf' hmod
      (rootSpanWith_fit h (.inl rfl) hu .keys) hk1 hk2 hk_out,
    p3a_read_span h (rootSpanWith h .seeds u₁ .quots) hwf hwf' hmod
      (rootSpanWith_fit h (.inl rfl) hu .quots) hq1 hq2 hq_out⟩

private theorem p3a_root_ne_disj (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₁ u₂ : ℕ} {f₁ f₂ : RootSlot}
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (hu₂ : u₂ < (canonicalSchedule h).numNodes 1)
    (hne : f₁ ≠ f₂) (hp : (rootSpanWith h .seeds u₁ f₁).port = (rootSpanWith h .seeds u₂ f₂).port)
    {i : ℕ} (hi₁ : i ∈ (rootSpanWith h .seeds u₁ f₁).bits)
    (hi₂ : i ∈ (rootSpanWith h .seeds u₂ f₂).bits) : False :=
  Set.disjoint_left.mp (rootSpanWith_disjoint h (.inl rfl) hu₁ hu₂
    (fun he => hne (Prod.mk.inj he).2) hp) hi₁ hi₂

private theorem p3a_node_ne_disj (h : ValidRegime U V n R p_min q_min p_max q_max)
    {j₁ j₂ u₁ u₂ : ℕ} {f₁ f₂ : NodeSlot}
    (h2₁ : 2 ≤ j₁) (hd₁ : j₁ ≤ (canonicalSchedule h).depth)
    (h2₂ : 2 ≤ j₂) (hd₂ : j₂ ≤ (canonicalSchedule h).depth)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes j₁) (hu₂ : u₂ < (canonicalSchedule h).numNodes j₂)
    (hne : j₁ ≠ j₂ ∨ f₁ ≠ f₂)
    (hp : (nodeSpanWith h .seeds j₁ u₁ f₁).port = (nodeSpanWith h .seeds j₂ u₂ f₂).port)
    {i : ℕ} (hi₁ : i ∈ (nodeSpanWith h .seeds j₁ u₁ f₁).bits)
    (hi₂ : i ∈ (nodeSpanWith h .seeds j₂ u₂ f₂).bits) : False :=
  Set.disjoint_left.mp (nodeSpanWith_disjoint h (.inl rfl) h2₁ hd₁ h2₂ hd₂ hu₁ hu₂
    (fun he => hne.elim (fun hx => hx (Prod.mk.inj he).1)
      (fun hx => hx (Prod.mk.inj (Prod.mk.inj he).2).2)) hp) hi₁ hi₂

private theorem p3a_root_node_disj (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₁ j u : ℕ} {fr : RootSlot} {fn : NodeSlot}
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (h2 : 2 ≤ j)
    (hd : j ≤ (canonicalSchedule h).depth) (hu : u < (canonicalSchedule h).numNodes j)
    (hp : (rootSpanWith h .seeds u₁ fr).port = (nodeSpanWith h .seeds j u fn).port)
    {i : ℕ} (hi₁ : i ∈ (rootSpanWith h .seeds u₁ fr).bits)
    (hi₂ : i ∈ (nodeSpanWith h .seeds j u fn).bits) : False :=
  Set.disjoint_left.mp (rootSpan_disj_nodeSpan h (.inl rfl) hu₁ h2 hd hu hp) hi₁ hi₂

private theorem p3a_body_keep_hdr {w base ℓ₀ u₁ u : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hwf : Memory.WellFormed w t)
    (hmod : ModifiesStore (p3a_bodyFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem)
      (coreView h w base t.mem))
    (hu₁ : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hu : u < (canonicalTreeLayout h w base).fe.numRoots) :
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
        readRootCount (canonicalTreeLayout h w base).fe s₀.mem u ∧
      readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
        readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u := by
  let fe := (canonicalTreeLayout h w base).fe
  have hm0 : (2 * u) * fe.ptrBits = u * (2 * fe.ptrBits) := by rw [Nat.mul_comm 2 u, Nat.mul_assoc]
  have hm1 : (2 * u + 1) * fe.ptrBits = u * (2 * fe.ptrBits) + fe.ptrBits := by
    rw [Nat.succ_mul, hm0]
  have hout (i : ℕ) (hi : i ∈ (rootSpanWith h .seeds u .hdr).bits) :
      i ∉ (p3a_bodyFp h ℓ₀ u₀ u₁).bits .rootMeta := by
    rintro (hs | ⟨f, hf, hp, hj⟩ | ⟨hp, _⟩ | ⟨_, h2, hd, _, _, _, hp, hj⟩)
    · cases hs
    · exact p3a_root_ne_disj h hu₁ hu (by rcases hf with rfl | rfl | rfl <;> decide) hp hj hi
    · cases hp
    · exact p3a_root_node_disj h (fr := .hdr) hu h2 hd (Fin.isLt _) hp.symm hi hj
  have hrd (o : ℕ) (h1 : fe.forestBitOff + u * (2 * fe.ptrBits) ≤ o)
      (h2 : o + fe.ptrBits ≤ fe.forestBitOff + u * (2 * fe.ptrBits) + 2 * fe.ptrBits) :=
    p3a_read_span h (rootSpanWith h .seeds u .hdr) hwf₀ hwf hmod
      (rootSpanWith_fit h (.inl rfl) hu .hdr) h1 h2 hout
  exact ⟨hrd (fe.forestBitOff + (2 * u) * fe.ptrBits) (by omega) (by omega),
    hrd (fe.forestBitOff + (2 * u + 1) * fe.ptrBits) (by omega) (by omega)⟩

private theorem p3a_body_keep_static {w base ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hwf₀ : Memory.WellFormed w s₀) (hwf : Memory.WellFormed w t)
    (hmod : ModifiesStore (p3a_bodyFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem)
      (coreView h w base t.mem)) (hsd : SeedsAndDescReady h w base seeds s₀.mem) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    SeedsAndDescReady h w base seeds t.mem ∧
    (∀ i < workMaxSubtreeItems P,
      readItemTuple (canonicalItemBuf h w base) t.mem i =
        readItemTuple (canonicalItemBuf h w base) s₀.mem i) ∧
    (∀ r < workMaxSubtreeItems P, readExtEntry dec t.mem r = readExtEntry dec s₀.mem r) := by
  intro P dec
  have hemp (rg : CoreRegion) (hrg : rg = .clmul ∨ rg = .tabs ∨ rg = .seeds ∨ rg = .items ∨
      rg = .rootOverflowSlots ∨ rg = .rootPoolDir) (i : ℕ) :
      i ∉ (p3a_bodyFp h ℓ₀ u₀ u₁).bits rg :=
    fun hx => p3a_ancFp_empty h hrg i (p3a_body_sub_anc h rg hx)
  have hpw : (coreView h w base t.mem .clmul).packWords w =
      (coreView h w base s₀.mem .clmul).packWords w := funext fun _ => by
    dsimp only [Cslib.WordRAM.AddressSpace.packWords, Cslib.WordRAM.AddressSpace.readBits]
    rw [hmod.toBits_eq (Set.notMem_empty _) (hemp .clmul (.inl rfl))]
  dsimp only [coreView] at hpw
  have hcl := (clmulRep_core_iff h hU (le_refl (base + totalSpaceWords h w)) t.mem).mpr (by
    rw [hpw]
    exact (clmulRep_core_iff h hU (le_refl (base + totalSpaceWords h w)) s₀.mem).mp hsd.clmulRep)
  obtain ⟨hd_lo, hd_hi⟩ := desc_in_tabs P
  have hdesc := hsd.descRep.congr (mem' := t.mem) fun _ h1 h2 =>
    pass3Sub_read_fits h .tabs hwf₀ hwf hmod (hd_lo.trans h1) (h2.trans hd_hi)
      (fun _ _ => hemp .tabs (.inr (.inl rfl)) _)
  have hseeds := (extractAllSeeds_congr_reads P (useAlt := 0) fun _ _ h1 h2 =>
    pass3Sub_read_fits h .seeds hwf₀ hwf hmod h1 h2
      (fun _ _ => hemp .seeds (.inr (.inr (.inl rfl))) _)).trans hsd.seeds_eq
  refine ⟨⟨hcl, hdesc, hseeds⟩, fun i hi => readItemTuple_congr fun _ _ h1 h2 => ?_,
    fun r hr => SubtreePrePass.readExtEntry_congr fun _ _ h1 h2 => ?_⟩
  · have hw := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P (Nat.succ_le_of_lt hi)
    have hend : itemDoneBitOff (canonicalItemBuf h w base) i ≤ workBucketCntOffOf P := by
      dsimp only [itemDoneBitOff, canonicalItemBuf, P] at hw ⊢
      rw [Nat.succ_mul] at hw
      omega
    exact pass3Sub_read_fits h .items hwf₀ hwf hmod ((Nat.le_add_right _ _).trans h1)
      (h2.trans hend) (fun _ _ => hemp .items (.inr (.inr (.inr (.inl rfl)))) _)
  · exact pass3Sub_read_fits h .rootOverflowSlots hwf₀ hwf hmod ((Nat.le_add_right _ _).trans h1)
      (h2.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)) _).trans
        (canonical_extTab_end_le_workRKeys h)))
      (fun _ _ => hemp .rootOverflowSlots (.inr (.inr (.inr (.inr (.inl rfl))))) _)

end Helpers

/-! ## Section 4: Loop Invariants and Preservation Helpers -/

section Loop

variable {U V n R p_min q_min p_max q_max w base ℓ₀ u₁ len extLen opMode : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}
variable {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
variable {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
variable {seeds : (canonicalSchedule h).SeedAssignment}
variable {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
variable {Uext : Finset (Fin len)} {valOf : Fin len → Fin V}
variable {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ}
variable {tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
  StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
    ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
variable {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
  WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
    ((canonicalSchedule h).waitCap j)}
variable {s₀ : Memory.State}

private abbrev p3a_ext (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (s₀ : Memory.State) (r : ℕ) : ExtEntry :=
  readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r

private abbrev p3a_rootSet (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (Uext : Finset (Fin len)) (s₀ : Memory.State) : Finset (Fin len) :=
  Uext.filter fun i => (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = 1

private abbrev p3a_c1 (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ extLen : ℕ)
    (s₀ : Memory.State) : ℕ :=
  ((Finset.range extLen).filter fun r => (p3a_ext h w base u₁ s₀ r).jExt = 1).card

private noncomputable abbrev p3a_rmap (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ extLen : ℕ) (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (Uext : Finset (Fin len))
    (s₀ : Memory.State) (k : ℕ) : ℕ → Option ℕ :=
  pass3AncRootMapAt
    (clearedRootMap (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem
      (rootMapOf (canonicalTreeLayout h w base).fe s₀.mem u₁) extLen)
    (p3a_rootSet h w base u₁ Uext s₀)
    (fun i =>
      (seeds.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) (xk i)).val)
    (fun i => (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt) k

private abbrev p3a_arg (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len extLen opMode : ℕ) : Pass3AncArgs :=
  let tl := canonicalTreeLayout h w base
  ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff, tl.sp.memBits,
    tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩

private def P3AncRootInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (s₀ : Memory.State) (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let fe := (canonicalTreeLayout h w base).fe
  ∃ vs, RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vs mem ∧
    (∀ u < 2 * fe.numRoots, u ≠ u₁ → ∀ i < cnts u, vs u i = rawVals u i) ∧
    Pass3AncRootSlots h w base u₁ seeds xk Uext valOf cnts rawVals s₀ vs k mem

private structure P3AncInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ extLen incMode : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ : Memory.State) (k kw : ℕ) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : ModifiesStore (p3a_bodyFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem) (coreView h w base t.mem)
  root : P3AncRootInv h w base u₁ seeds xk Uext valOf cnts rawVals s₀ k t.mem
  slice : incMode = 1 →
    ValidRootSlice (canonicalSchedule h)
      (readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
        ((p3a_rootSet h w base u₁ Uext s₀).filter fun i => i.val < k).card)
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice t.mem)
      (p3a_rmap h w base u₁ extLen seeds xk Uext s₀ k)
  inner : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt k t.mem
  wait : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt kw t.mem

/-- Every level-1 external-table entry targets a slot strictly below `cnts u₁`. -/
theorem pass3Anc_root_slot_lt
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {r : ℕ} (hr : r < extLen)
    (hj : (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r).jExt = 1) :
    (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r).sExt < cnts u₁ := by
  have hcu := ctx.cnt_u
  rcases ctx.ext_root r hr hj with ⟨hlt, _, _⟩ | ⟨hop, heq, _⟩
  · exact hlt.trans_le ((Nat.le_add_right _ _).trans_eq hcu.symm)
  · rw [ite_eq_left hop] at hcu
    exact lt_of_eq_of_lt heq ((Nat.lt_succ_self _).trans_eq hcu.symm)

/-- Distinct external items in `Uext` target distinct `(jExt, sExt)` slots. -/
theorem pass3Anc_item_slot_inj
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {i₁ i₂ : Fin len} (h1 : i₁ ∈ Uext) (h2 : i₂ ∈ Uext)
    (hj : (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem
        (Uext.orderedRank i₁)).jExt =
      (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem
        (Uext.orderedRank i₂)).jExt)
    (hs : (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem
        (Uext.orderedRank i₁)).sExt =
      (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem
        (Uext.orderedRank i₂)).sExt) : i₁ = i₂ :=
  (Finset.orderedRank_strictMonoOn Uext).injOn h1 h2
    (ctx.ext_inj _ ((orderedRank_lt_card h1).trans_eq ctx.uext_card) _
      ((orderedRank_lt_card h2).trans_eq ctx.uext_card) hj hs)

private theorem p3a_inner_slot_lt
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {i : Fin len} {j : ℕ} (hi : i ∈ Uext) (h2 : 2 ≤ j)
    (hj : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j) :
    (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt < (canonicalSchedule h).tableCap j :=
  lt_of_lt_of_eq
    (ctx.ext_inner _ ((orderedRank_lt_card hi).trans_eq ctx.uext_card) (h2.trans_eq hj.symm))
    (congrArg (canonicalSchedule h).tableCap hj)

private theorem p3a_skip_lvl {k : Fin len} {j : ℕ}
    (hne : j ≠ (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt) (i : Fin len) (_ : i ∈ Uext)
    (hji : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j) :
    i.val < k.val + 1 ↔ i.val < k.val :=
  ⟨fun hlt => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun he => hne (hji.symm.trans
      (congrArg (fun x => (p3a_ext h w base u₁ s₀ (Uext.orderedRank x)).jExt) (Fin.ext he))),
    Nat.lt_succ_of_lt⟩

private theorem p3a_keep_root
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {F : StoreFootprint CoreRegion} {s t : Memory.State} {k k' : ℕ}
    (hk_iff : ∀ i ∈ Uext, (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = 1 →
      (i.val < k' ↔ i.val < k))
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w t)
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base t.mem))
    (hdir : ∀ i, i ∉ F.bits .rootPoolDir)
    (hval : ∀ i ∈ (rootPoolValSpan h).bits, i ∉ F.bits .valStore)
    (hk_out : ∀ i ∈ (rootSpanWith h .seeds u₁ .keys).bits, i ∉ F.bits .rootMeta)
    (hq_out : ∀ i ∈ (rootSpanWith h .seeds u₁ .quots).bits, i ∉ F.bits .rootMeta)
    (hr : P3AncRootInv h w base u₁ seeds xk Uext valOf cnts rawVals s₀ k s.mem) :
    P3AncRootInv h w base u₁ seeds xk Uext valOf cnts rawVals s₀ k' t.mem := by
  have hv₀ := canonical_rootForestEnvValid (base := base) h ctx.univ_le ctx.val_le ctx.frontier_le
  obtain ⟨vs, hrep, hsib, hdone, hfree⟩ := hr
  have hc_tc : cnts u₁ ≤ (canonicalTreeLayout h w base).fe.tableCap1 :=
    (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots ctx.root_lt)).1
  have hkq (sl : ℕ) (hsl : sl < cnts u₁) :=
    p3a_rootKQ_of_mod hwf hwf' hmod ctx.root_lt (hsl.trans_le hc_tc) hk_out hq_out
  refine ⟨vs, p3a_pool_of_mod hv₀ hwf hwf' hmod hdir hval hrep, hsib,
    fun i hi hlt hj => ?_, fun sl hsl hno => ?_⟩
  · obtain ⟨dk, dq, dv⟩ := hdone i hi ((hk_iff i hi hj).mp hlt) hj
    obtain ⟨ek, eq'⟩ :=
      hkq _ (pass3Anc_root_slot_lt ctx ((orderedRank_lt_card hi).trans_eq ctx.uext_card) hj)
    exact ⟨ek.trans dk, eq'.trans dq, dv⟩
  · obtain ⟨fk, fq, fv⟩ := hfree sl hsl fun i hi hlt hj => hno i hi ((hk_iff i hi hj).mpr hlt) hj
    obtain ⟨ek, eq'⟩ := hkq sl hsl
    exact ⟨ek.trans fk, eq'.trans fq, fv⟩

private theorem p3a_keep_inner
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {F : StoreFootprint CoreRegion} {s t : Memory.State} {j k k' : ℕ}
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (hk_iff : ∀ i ∈ Uext, (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j →
      (i.val < k' ↔ i.val < k))
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w t)
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base t.mem))
    (hout : ∀ f : NodeSlot, f = .nodeMeta ∨ f = .payload →
      let p := nodeSpanWith h .seeds j ((canonicalSchedule h).ancestorAt hlt.le u₀).val f
      ∀ i ∈ p.bits, i ∉ F.bits p.port)
    (hin : Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt k s.mem) :
    Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt k' t.mem := by
  let u := ((canonicalSchedule h).ancestorAt hlt.le u₀).val
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
  have hjd : j < (canonicalSchedule h).depth := hlt.trans_le hℓ₀
  have hu : u < (canonicalSchedule h).numNodes j := Fin.isLt _
  obtain ⟨hmo, hml⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w
    (canonicalTreeLayout h w base).mm.streamBase hjd u
  obtain ⟨hpo, hpl⟩ := (pass3Sub_node_spans_eq (w := w) (base := base) h).1 j u hjd
  have hmeq : readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w t.mem =
      readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w s.mem :=
    p3a_read_span h (nodeSpanWith h .seeds j u .nodeMeta) hwf hwf' hmod
      (nodeSpanWith_fit h (.inl rfl) h2 hjd.le hu .nodeMeta) hmo.le
      (congrArg₂ (· + ·) hmo hml).ge (hout .nodeMeta (.inl rfl))
  have hpeq (sl : ℕ) (hsl : sl < ie.cap) (o wd : ℕ)
      (h1 : ie.payloadBitOff + sl * innerSlotBits ie ≤ o)
      (h2' : o + wd ≤ ie.payloadBitOff + sl * innerSlotBits ie + innerSlotBits ie) :
      readBitsAt ie.streamBase o wd w t.mem = readBitsAt ie.streamBase o wd w s.mem :=
    p3a_read_span h (nodeSpanWith h .seeds j u .payload) hwf hwf' hmod
      (nodeSpanWith_fit h (.inl rfl) h2 hjd.le hu .payload)
      (hpo.le.trans ((Nat.le_add_right _ _).trans h1))
      ((h2'.trans ((Nat.add_assoc _ _ _).le.trans
        (Nat.add_le_add_left (mul_add_le_of_lt hsl) _))).trans_eq (congrArg₂ (· + ·) hpo hpl).symm)
      (hout .payload (.inr rfl))
  obtain ⟨hdone, hfree⟩ := hin
  refine ⟨fun i hi hik hj => ?_, fun sl hsl hno => ?_⟩
  · have hsc : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt < ie.cap :=
      p3a_inner_slot_lt ctx hi h2 hj
    obtain ⟨dl, dq, dv⟩ := hdone i hi ((hk_iff i hi hj).mp hik) hj
    exact ⟨(congrArg (fun x => laneGet _ x _) hmeq).trans dl,
      (hpeq _ hsc _ ie.quotBits le_rfl
        (Nat.add_le_add_left (Nat.le_add_right ie.quotBits ie.valBits) _)).trans dq,
      (hpeq _ hsc _ ie.valBits (Nat.le_add_right _ ie.quotBits)
        (Nat.add_assoc _ ie.quotBits ie.valBits).le).trans dv⟩
  · obtain ⟨fl, fp⟩ := hfree sl hsl fun i hi hik hj => hno i hi ((hk_iff i hi hj).mpr hik) hj
    exact ⟨(congrArg (fun x => laneGet _ x _) hmeq).trans fl,
      fun o wd h1 h2' => (hpeq sl hsl o wd h1 h2').trans (fp o wd h1 h2')⟩

private theorem p3a_keep_slice_skip {incMode : ℕ} {k : Fin len} {m m' : ℕ → ℕ}
    (hnot : k ∉ p3a_rootSet h w base u₁ Uext s₀)
    (hseq : extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m' =
      extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m)
    (hsl : incMode = 1 → ValidRootSlice (canonicalSchedule h)
      (readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
        ((p3a_rootSet h w base u₁ Uext s₀).filter fun i => i.val < k.val).card)
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m)
      (p3a_rmap h w base u₁ extLen seeds xk Uext s₀ k.val)) :
    incMode = 1 → ValidRootSlice (canonicalSchedule h)
      (readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
        ((p3a_rootSet h w base u₁ Uext s₀).filter fun i => i.val < k.val + 1).card)
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice m')
      (p3a_rmap h w base u₁ extLen seeds xk Uext s₀ (k.val + 1)) := fun hinc => by
  rw [Fin.card_filter_val_lt_succ k.isLt, ite_eq_right hnot, Nat.add_zero, hseq]
  dsimp only [p3a_rmap, pass3AncRootMapAt]
  rw [dite_eq_left k.isLt, ite_eq_right hnot]
  exact hsl hinc

/-! ## Section 5: External-Item Writeback, Outer Step, and `pass3AncLoop_spec` -/

private theorem p3a_writeRootExt_spec {incMode ins sc key q highV val : ℕ}
    {vs : ℕ → ℕ → ℕ} {mp : ℕ → Option ℕ} {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s)
    (hwf : Memory.WellFormed w s) (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s.mem)
    (hsc : sc < cnts u₁) (hk : key < 2 ^ (canonicalSchedule h).idBits 1)
    (hq : q < (canonicalSchedule h).quotUniv 1) (hval : val < V)
    (hhi : highV = val >>> valLowBitsOf h)
    (hlo : vs u₁ sc % 2 ^ valLowBitsOf h = val % 2 ^ valLowBitsOf h)
    (hins : incMode = 1 → ins ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1 ∧
      ValidRootSlice (canonicalSchedule h) ins
        (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
          (canonicalTreeLayout h w base).fe.nSlice s.mem) mp) :
    let fe := (canonicalTreeLayout h w base).fe
    let ra : P3RootItemArgs := ⟨fe, u₁, sc, key, q, highV, valLowBitsOf h, 1⟩
    P3AncWriteRootExtPre w (ra, incMode) s ∧
    Memory.FramedTriple w s (p3aWriteRootExtProg (ra, incMode)) 2382 (p3a_sreg h w base) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      ModifiesStore (p3a_rootExtFp h u₁) (coreView h w base s.mem) (coreView h w base t.mem) ∧
      RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts
        (Function.update vs u₁ (Function.update (vs u₁) sc val)) t.mem ∧
      readRootKey fe t.mem u₁ sc = key ∧ readRootQuot fe t.mem u₁ sc = q ∧
      (∀ s' < fe.tableCap1, s' ≠ sc → readRootKey fe t.mem u₁ s' = readRootKey fe s.mem u₁ s' ∧
        readRootQuot fe t.mem u₁ s' = readRootQuot fe s.mem u₁ s') ∧
      (incMode = 1 → ValidRootSlice (canonicalSchedule h) (ins + 1)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (Function.update mp key (some sc))) := by
  intro fe ra
  have hfr := (canonical_streamBase_add_eq (w := w) (base := base) h).symm.trans_le hv.frontier_le
  have hsc_tc := hsc.trans_le (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots hu)).1
  have hfit1 : Fits w 1 := Nat.one_lt_two_pow (canonical_preForest_ctx h hU).w_pos.ne'
  obtain ⟨hwp, hw_raw⟩ := pass3WriteRootItem_spec (opMode := 1) hv hwf hu hrep hsc hk hq hval hhi
    (fun hx => nomatch hx) (fun _ => hlo)
  obtain ⟨_, s₁, _, hst₁, hw_ft, _, hfr₁, hwf₁, hcm₁, hrep₁, hk₁, hq₁, hoth₁⟩ := hw_raw.exists_eq
  have hcm₁' : ModifiesStore (p3a_rootExtFp h u₁) (coreView h w base s.mem)
      (coreView h w base s₁.mem) :=
    hcm₁.mono (fun _ _ hx => hx.elim (fun ⟨hp, hi⟩ => .inl ⟨.keys, .inr (.inl rfl), hp, hi⟩)
      fun h2 => h2.elim (fun ⟨hp, hi⟩ => .inl ⟨.quots, .inr (.inr rfl), hp, hi⟩) .inr) subset_rfl
  dsimp only [p3aWriteRootExtProg]
  by_cases hinc : incMode = 1
  · obtain ⟨hins_le, hsl₀⟩ := hins hinc
    have hseq := pass3Anc_slice_of_mod hU hu hcm₁ (Set.notMem_empty _) fun _ hi hm =>
      hm.elim (fun ⟨hp, hj⟩ => p3a_root_ne_disj h hu hu (by decide) hp hj hi) fun h2 =>
        h2.elim (fun ⟨hp, hj⟩ => p3a_root_ne_disj h hu hu (by decide) hp hj hi)
          fun ⟨hp, _⟩ => nomatch hp
    rw [← hseq] at hsl₀
    have hv₁ : RootForestEnvValid w (layoutTotalBits h) V fe s₁ := hv.of_frontier hfr₁.ge
    have hsc_vl : sc < 2 ^ (rootSliceEnv fe u₁).valLaneBits :=
      hsc_tc.trans (Nat.lt_of_succ_lt hv₁.tableCap1_add_one_lt_pow)
    obtain ⟨hal, hns, hbrep, hval_sl⟩ :=
      rootSlice_insert_ready (h := h) (fe := fe) (u₁ := u₁) rfl hins_le hsl₀ hk hsc_vl
    obtain ⟨_, s₂, _, _, hbi_ft, hm₂, hwf₂, hfr₂, hsl₂, _, hdis₂, _⟩ :=
      (btreeInsertGenProg_framedTriple (hv₁.slice hu) hwf₁ hbrep hal hns hk hsc_vl).exists_eq
    obtain ⟨hbo, hbl⟩ := rootBTree_span_eq (w := w) (base := base) h u₁
    have hcm₂ : ModifiesStore (pass3PrepRootExtFp h u₁)
        (coreView h w base s₁.mem) (coreView h w base s₂.mem) :=
      coreModifies_of_stream_bits h (pass3PrepRootExtFp h u₁) hm₂ (hfr.trans_eq hfr₁.symm)
        fun o _ hcb => by
          have hs := coreSpan_disj_of_cb h hcb (rootSpanWith h .seeds u₁ .btree)
            (rootSpanWith_fit h (.inl rfl) hu .btree) fun _ hx => ⟨rfl, hx⟩
          rw [hbo, hbl] at hs
          exact hdis₂ o 1 hs
    have hkq2 (s' : ℕ) (hs' : s' < fe.tableCap1) := p3a_rootKQ_of_mod hwf₁ hwf₂ hcm₂ hu hs'
      (fun _ hi ⟨hp, hj⟩ => p3a_root_ne_disj h hu hu (by decide) hp hj hi)
      (fun _ hi ⟨hp, hj⟩ => p3a_root_ne_disj h hu hu (by decide) hp hj hi)
    have hrep₂ := p3a_pool_of_mod hv hwf₁ hwf₂ hcm₂
      (fun _ ⟨hp, _⟩ => nomatch hp) (fun _ _ ⟨hp, _⟩ => nomatch hp) hrep₁
    refine ⟨⟨hfit1, hwp, fun _ => ?_⟩, ?_⟩
    · rw [show (Memory.spec 0).clientState s (pass3WriteRootItemProg ra) = s₁ from hst₁]
      exact ⟨⟨layoutTotalBits h, V, hv₁, hu⟩,
        ⟨layoutTotalBits h, fe.nSlice, mp, hv₁.slice hu, hbrep, hal, hk, hsc_vl⟩⟩
    · refine hw_ft.call_eq (c₂ := 2360) subset_rfl ?_
      rw [ite_eq_left hinc, mkRootSliceEnvGenProg_eq, pure_bind]
      exact hbi_ft.call_eq_tail subset_rfl ⟨hfr₂.trans hfr₁, hwf₂,
        hcm₁'.trans (hcm₂.mono (fun _ _ ⟨hp, hi⟩ => .inl ⟨.btree, .inl rfl, hp, hi⟩) subset_rfl),
        hrep₂, (hkq2 sc hsc_tc).1.trans hk₁, (hkq2 sc hsc_tc).2.trans hq₁,
        fun s' hs' hne => ⟨(hkq2 s' hs').1.trans (hoth₁ s' hs' hne).1,
          (hkq2 s' hs').2.trans (hoth₁ s' hs' hne).2⟩, fun _ => by rwa [hsl₂]⟩
  · refine ⟨⟨hfit1, hwp, fun hx => (hinc hx).elim⟩, ?_⟩
    refine hw_ft.call_eq (c₂ := 2360) subset_rfl ?_
    rw [ite_eq_right hinc]
    exact Memory.FramedTriple.pure
      ⟨hfr₁, hwf₁, hcm₁', hrep₁, hk₁, hq₁, hoth₁, fun hx => (hinc hx).elim⟩

private theorem p3a_branch_root
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode : ℕ} {k : Fin len} {s₁ : Memory.State}
    (hinc_bd : incMode = 1 → readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
      p3a_c1 h w base u₁ extLen s₀ ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hk_mem : k ∈ Uext) (hj1 : (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt = 1)
    (hmid : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val (k.val + 1) s₁) :
    let P := canonicalSchedule h
    let e := p3a_ext h w base u₁ s₀ (Uext.orderedRank k)
    let ra : P3RootItemArgs := ⟨(canonicalTreeLayout h w base).fe, u₁, e.sExt,
      (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)).val,
      (seeds.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)).val,
      (valOf k).val >>> valLowBitsOf h, valLowBitsOf h, 1⟩
    P3AncWriteRootExtPre w (ra, incMode) s₁ ∧
    Memory.FramedTriple w s₁ (p3aWriteRootExtProg (ra, incMode)) 2382
      (subtreeStepModSet h w base) fun _ t =>
        P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
          (k.val + 1) (k.val + 1) t := by
  intro P e ra
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hv₁ := canonical_rootForestEnvValid (base := base) h ctx.univ_le ctx.val_le
    (ctx.frontier_le.trans_eq hmid.fr.symm)
  obtain ⟨vs, hrep, hsib, hdone, hfree⟩ := hmid.root
  have hc_tc : cnts u₁ ≤ (canonicalTreeLayout h w base).fe.tableCap1 :=
    (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots ctx.root_lt)).1
  have hsc : e.sExt < cnts u₁ :=
    pass3Anc_root_slot_lt ctx ((orderedRank_lt_card hk_mem).trans_eq ctx.uext_card) hj1
  obtain ⟨_, _, hvs_eq⟩ := hfree e.sExt hsc fun i hi hik hji heq =>
    Nat.ne_of_lt hik (congrArg Fin.val
      (pass3Anc_item_slot_inj ctx hi hk_mem (hji.trans hj1.symm) heq))
  have hrc : ((p3a_rootSet h w base u₁ Uext s₀).filter fun i => i.val < k.val).card ≤
      p3a_c1 h w base u₁ extLen s₀ := (Finset.card_filter_le _ _).trans_eq
        ((card_filter_orderedRank Uext fun r => (p3a_ext h w base u₁ s₀ r).jExt = 1).trans
          (congrArg (fun m => p3a_c1 h w base u₁ m s₀) ctx.uext_card))
  obtain ⟨hp, hft⟩ := p3a_writeRootExt_spec ctx.univ_le hv₁ hmid.wf ctx.root_lt hrep hsc
    (seeds.idAt 1 le_rfl h1d (xk k)).isLt (seeds.quotAt 1 le_rfl h1d (xk k)).isLt
    (valOf k).isLt rfl ((congrArg (· % _) hvs_eq).trans (ctx.root_low k hk_mem hj1))
    (fun hinc => ⟨(Nat.add_le_add_left hrc _).trans (hinc_bd hinc), hmid.slice hinc⟩)
  have hdisj (j : ℕ) (h2 : 2 ≤ j) (hd : j ≤ P.depth) (u : ℕ) (hu : u < P.numNodes j) (f : NodeSlot)
      (i : ℕ) (hi : i ∈ (nodeSpanWith h .seeds j u f).bits) :
      i ∉ (p3a_rootExtFp h u₁).bits (nodeSpanWith h .seeds j u f).port :=
    fun hm => hm.elim (fun ⟨_, _, hp', hj⟩ => p3a_root_node_disj h ctx.root_lt h2 hd hu hp' hj hi)
      fun ⟨hp', hj⟩ => Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j u f hp'.symm) hj hi
  refine ⟨hp, (hft.frame_mono Set.subset_union_right).mono le_rfl
    fun _ t ⟨hfr, hwf, hcm, hrep', hk', hq', hoth, hsl'⟩ =>
      ⟨hfr.trans hmid.fr, hwf, ?_,
        ⟨_, hrep', fun u hu hne i hi => (congrFun (Function.update_of_ne hne _ _) i).trans
            (hsib u hu hne i hi), fun i hi hik hji => ?_, fun sl hsl hno => ?_⟩,
        fun hinc => ?_, fun j h2 hlt => p3a_keep_inner ctx h2 hlt (p3a_skip_lvl (by omega))
          hmid.wf hwf hcm (fun f _ => hdisj j h2 (hlt.le.trans hℓ₀) _ (Fin.isLt _) f)
          (hmid.inner j h2 hlt),
        fun j h2 hlt => pass3Anc_waitAt_of_mod h2 hlt hcm (Set.notMem_empty _)
          (hdisj j h2 (hlt.le.trans hℓ₀) _ (Fin.isLt _) .wait) (hmid.wait j h2 hlt)⟩⟩
  · exact hmid.mod.trans (hcm.mono (fun _ _ hx => hx.elim (fun hr => .inr (.inl hr))
      (fun hv => .inr (.inr (.inl hv)))) subset_rfl)
  · by_cases heq : i = k
    · subst i
      exact ⟨hk', hq', by rw [Function.update_self, Function.update_self]⟩
    · have hsne : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt ≠ e.sExt :=
        fun hx => heq (pass3Anc_item_slot_inj ctx hi hk_mem (hji.trans hj1.symm) hx)
      have hsi := (pass3Anc_root_slot_lt ctx
        ((orderedRank_lt_card hi).trans_eq ctx.uext_card) hji).trans_le hc_tc
      obtain ⟨dk, dq, dv⟩ := hdone i hi
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hik) fun he => heq (Fin.ext he)) hji
      exact ⟨(hoth _ hsi hsne).1.trans dk, (hoth _ hsi hsne).2.trans dq,
        by rw [Function.update_self, Function.update_of_ne hsne, dv]⟩
  · have hsne : sl ≠ e.sExt := (hno k hk_mem (Nat.lt_succ_self _) hj1).symm
    obtain ⟨fk, fq, fv⟩ := hfree sl hsl fun i hi hik => hno i hi (Nat.lt_succ_of_lt hik)
    exact ⟨(hoth sl (hsl.trans_le hc_tc) hsne).1.trans fk,
      (hoth sl (hsl.trans_le hc_tc) hsne).2.trans fq,
      by rw [Function.update_self, Function.update_of_ne hsne, fv]⟩
  · have hkm : (⟨k.val, k.isLt⟩ : Fin len) ∈ p3a_rootSet h w base u₁ Uext s₀ :=
      Finset.mem_filter.mpr ⟨hk_mem, hj1⟩
    rw [Fin.card_filter_val_lt_succ k.isLt, ite_eq_left hkm, ← Nat.add_assoc]
    dsimp only [p3a_rmap, pass3AncRootMapAt]
    rw [dite_eq_left k.isLt, ite_eq_left hkm]
    exact hsl' hinc

private theorem p3a_upd_inner_self
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {k : Fin len} {s t : Memory.State} (hk_mem : k ∈ Uext)
    (h2 : 2 ≤ (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt)
    (hlt : (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt < ℓ₀)
    (heff :
      let e := p3a_ext h w base u₁ s₀ (Uext.orderedRank k)
      Pass3SubInnerEffect h w base e.jExt ((canonicalSchedule h).ancestorAt hlt.le u₀).val e.sExt
        (seeds.idAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val
        (seeds.quotAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val
        (valOf k).val s t)
    (hnode : Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀
      (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt h2 hlt k.val s.mem) :
    Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀
      (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt h2 hlt (k.val + 1) t.mem := by
  obtain ⟨_, _, _, _, hmw, hqr, hvr, hoth⟩ := heff
  let e := p3a_ext h w base u₁ s₀ (Uext.orderedRank k)
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase e.jExt
    ((canonicalSchedule h).ancestorAt hlt.le u₀).val
  have hk1 : (seeds.idAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val + 1 <
      2 ^ (ie.idBits + 4) := by
    have hlt_k : (seeds.idAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val <
        2 ^ ie.idBits := Fin.isLt _
    have hpow : 2 ^ (ie.idBits + 4) = 2 ^ ie.idBits * 16 := Nat.pow_add 2 ie.idBits 4
    omega
  obtain ⟨hdone, hfree⟩ := hnode
  refine ⟨fun i hi hik hji => ?_, fun sl hsl hno => ?_⟩
  · by_cases heq : i = k
    · subst i
      refine ⟨?_, hqr, hvr⟩
      rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_left rfl]
    · have hsne : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt ≠ e.sExt :=
        fun hx => heq (pass3Anc_item_slot_inj ctx hi hk_mem hji hx)
      have hsi : (p3a_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt < ie.cap :=
        p3a_inner_slot_lt ctx hi h2 hji
      obtain ⟨dl, dq, dv⟩ := hdone i hi
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hik) fun he => heq (Fin.ext he)) hji
      refine ⟨?_,
        (hoth _ hsi hsne _ ie.quotBits le_rfl
          (Nat.add_le_add_left (Nat.le_add_right ie.quotBits ie.valBits) _)).trans dq,
        (hoth _ hsi hsne _ ie.valBits (Nat.le_add_right _ ie.quotBits)
          (Nat.add_assoc _ ie.quotBits ie.valBits).le).trans dv⟩
      rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_right hsne]
      exact dl
  · have hsne : sl ≠ e.sExt := (hno k hk_mem (Nat.lt_succ_self _) rfl).symm
    obtain ⟨fl, fp⟩ := hfree sl hsl fun i hi hik => hno i hi (Nat.lt_succ_of_lt hik)
    refine ⟨?_, fun o wd h1 h2' => (hoth sl hsl hsne o wd h1 h2').trans (fp o wd h1 h2')⟩
    rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_right hsne]
    exact fl

private theorem p3a_branch_inner
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode : ℕ} {k : Fin len} {s₁ : Memory.State}
    (hk_mem : k ∈ Uext) (h2 : 2 ≤ (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt)
    (hlt : (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt < ℓ₀)
    (hsd₁ : SeedsAndDescReady h w base seeds s₁.mem)
    (hmid : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val (k.val + 1) s₁) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let e := p3a_ext h w base u₁ s₀ (Uext.orderedRank k)
    let ia : P3InnerItemArgs := ⟨innerParamsOf tl, sub3ParamsOf tl, e.jExt,
      (P.ancestorAt hlt.le u₀).val, e.sExt,
      (seeds.idAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val,
      (seeds.quotAt e.jExt (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk k)).val,
      (valOf k).val >>> valLowBitsOf h, valLowBitsOf h, 1⟩
    Pass3WriteInnerItemPre w ia s₁ ∧
    Memory.FramedTriple w s₁ (pass3WriteInnerItemProg ia) 2382
      (subtreeStepModSet h w base) fun _ t =>
        P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
          (k.val + 1) (k.val + 1) t := by
  intro P tl e ia
  let u := (P.ancestorAt hlt.le u₀).val
  have hjd : e.jExt < P.depth := hlt.trans_le hℓ₀
  have hsc : e.sExt < P.tableCap e.jExt :=
    ctx.ext_inner _ ((orderedRank_lt_card hk_mem).trans_eq ctx.uext_card) h2
  obtain ⟨_, hfp⟩ := (hmid.inner e.jExt h2 hlt).2 e.sExt hsc fun i hi hik hji heq =>
    Nat.ne_of_lt hik (congrArg Fin.val (pass3Anc_item_slot_inj ctx hi hk_mem hji heq))
  let ie := nodeInnerTableEnv h w tl.mm.streamBase e.jExt u
  have hlo := (hfp (ie.payloadBitOff + e.sExt * innerSlotBits ie + ie.quotBits) (valLowBitsOf h)
    (Nat.le_add_right _ ie.quotBits)
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (Nat.add_le_add_left (valLowBitsOf_le h).1 ie.quotBits) _))).trans
    (ctx.inner_low k hk_mem h2 hlt)
  obtain ⟨hp, hft⟩ := pass3WriteInnerItem_spec (opMode := 1) ctx.univ_le ctx.val_le
    (ctx.frontier_le.trans_eq hmid.fr.symm) hmid.wf hsd₁.descRep h2 hjd
    (P.ancestorAt hlt.le u₀).isLt hsc
    (seeds.idAt e.jExt (Nat.one_le_of_lt h2) hjd.le (xk k)).isLt
    (seeds.quotAt e.jExt (Nat.one_le_of_lt h2) hjd.le (xk k)).isLt
    (valOf k).isLt rfl (fun hx => nomatch hx) (fun _ => hlo)
  have hnf_sub (rg : CoreRegion) :
      (pass3SubNodeFp h e.jExt u).bits rg ⊆ (p3a_bodyFp h ℓ₀ u₀ u₁).bits rg := by
    rintro i ⟨f, hf, hp', hi⟩
    rcases hf with rfl | ⟨_, rfl⟩ | ⟨heq, _⟩
    · exact .inr (.inr (.inr ⟨e.jExt, h2, hjd.le, hlt, .payload, .inr (.inr rfl), hp', hi⟩))
    · exact .inr (.inr (.inr ⟨e.jExt, h2, hjd.le, hlt, .nodeMeta, .inr (.inl rfl), hp', hi⟩))
    · exact (Nat.ne_of_lt hjd heq).elim
  have hnf_root (fr : RootSlot) (i : ℕ) (hi : i ∈ (rootSpanWith h .seeds u₁ fr).bits) :
      i ∉ (pass3SubNodeFp h e.jExt u).bits (rootSpanWith h .seeds u₁ fr).port :=
    fun ⟨_, _, hp', hj⟩ => p3a_root_node_disj h ctx.root_lt h2 hjd.le (Fin.isLt _) hp'.symm hi hj
  refine ⟨hp, (hft.frame_mono Set.subset_union_right).mono (by decide) fun _ t heff => ?_⟩
  have ⟨hfr, hwf, hcm, _⟩ := heff
  refine ⟨hfr.trans hmid.fr, hwf, hmid.mod.trans (hcm.mono hnf_sub subset_rfl),
    p3a_keep_root ctx (p3a_skip_lvl (Nat.ne_of_lt h2)) hmid.wf hwf hcm
      (fun i hx => p3a_ancFp_empty h (.inr (.inr (.inr (.inr (.inr rfl))))) i
        (p3a_body_sub_anc h _ (hnf_sub _ hx)))
      (fun _ hi ⟨f, _, hp', hj⟩ =>
        Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h e.jExt u f hp') hi hj)
      (hnf_root .keys) (hnf_root .quots) hmid.root,
    p3a_keep_slice_skip (fun hm => Nat.ne_of_gt h2 (Finset.mem_filter.mp hm).2)
      (pass3Anc_slice_of_mod ctx.univ_le ctx.root_lt hcm (Set.notMem_empty _) (hnf_root .btree))
      hmid.slice,
    fun j h2j hjlt => ?_, fun j h2j hjlt => ?_⟩
  · rcases eq_or_ne j e.jExt with rfl | hne
    · exact p3a_upd_inner_self ctx hk_mem h2 hlt heff (hmid.inner _ h2 hlt)
    · exact p3a_keep_inner ctx h2j hjlt (p3a_skip_lvl hne) hmid.wf hwf hcm
        (fun _ _ _ hi ⟨_, _, hp', hj⟩ => p3a_node_ne_disj h h2 hjd.le h2j (hjlt.le.trans hℓ₀)
          (Fin.isLt _) (Fin.isLt _) (.inl hne.symm) hp' hj hi) (hmid.inner j h2j hjlt)
  · exact pass3Anc_waitAt_of_mod h2j hjlt hcm (Set.notMem_empty _)
      (fun _ hi ⟨f, hf, hp', hj⟩ => p3a_node_ne_disj h h2 hjd.le h2j (hjlt.le.trans hℓ₀)
        (Fin.isLt _) (Fin.isLt _)
        (.inr (by rcases hf with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)) hp' hj hi)
      (hmid.wait j h2j hjlt)

private theorem p3a_ext_dispatch
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode : ℕ} {k : Fin len} {s s₁ : Memory.State}
    {ws : Pass3AncWalkState}
    (hinc_bd : incMode = 1 → readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
      p3a_c1 h w base u₁ extLen s₀ ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hk_mem : k ∈ Uext)
    (hinv : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val k.val s)
    (hwc : ∀ (j : ℕ) (h1 : 1 ≤ j) (hd : j ≤ (canonicalSchedule h).depth),
      j = (p3a_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt →
      ws.coord = ⟨(seeds.nodeAt j hd (xk k)).val, (seeds.idAt j h1 hd (xk k)).val,
        (seeds.quotAt j h1 hd (xk k)).val⟩)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hsd₁ : SeedsAndDescReady h w base seeds s₁.mem)
    (hcm_w : ModifiesStore (pass3AncWalkFp h ℓ₀ u₀)
      (coreView h w base s.mem) (coreView h w base s₁.mem))
    (hwt₁ : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt (k.val + 1) s₁.mem) :
    let tl := canonicalTreeLayout h w base
    let e := p3a_ext h w base u₁ s₀ (Uext.orderedRank k)
    let hv := (valOf k).val >>> valLowBitsOf h
    let ra : P3RootItemArgs :=
      ⟨tl.fe, u₁, e.sExt, ws.coord.id, ws.coord.quot, hv, valLowBitsOf h, 1⟩
    let ia : P3InnerItemArgs := ⟨innerParamsOf tl, sub3ParamsOf tl, e.jExt, ws.coord.node, e.sExt,
      ws.coord.id, ws.coord.quot, hv, valLowBitsOf h, 1⟩
    (e.jExt = 1 → P3AncWriteRootExtPre w (ra, incMode) s₁) ∧
    (e.jExt ≠ 1 → Pass3WriteInnerItemPre w ia s₁) ∧
    Memory.FramedTriple w s₁
      (if e.jExt = 1 then p3aWriteRootExtProg (ra, incMode) else pass3WriteInnerItemProg ia)
      2382 (subtreeStepModSet h w base) (fun _ t => P3AncInv h w base u₁ extLen incMode hℓ₀ u₀
        seeds xk Uext valOf cnts rawVals wl₀ s₀ (k.val + 1) (k.val + 1) t) := by
  intro tl e hv ra ia
  have hwk_ne (rg : CoreRegion) (h1 : rg ≠ .scratch) (h2 : rg ≠ .wait) (i : ℕ) :
      i ∉ (pass3AncWalkFp h ℓ₀ u₀).bits rg :=
    fun hx => hx.elim h1 fun ⟨_, _, _, _, hp, _⟩ => h2 hp.symm
  have hmid : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val (k.val + 1) s₁ :=
    ⟨hfr₁.trans hinv.fr, hwf₁,
      hinv.mod.trans (hcm_w.mono (fun _ _ hx => hx.imp id fun ⟨j, h2, hd, hlt, hp, hi⟩ =>
        .inr (.inr ⟨j, h2, hd, hlt, .wait, .inl rfl, hp, hi⟩)) subset_rfl),
      p3a_keep_root ctx (fun _ _ _ => Iff.rfl) hinv.wf hwf₁ hcm_w
        (hwk_ne _ (by decide) (by decide)) (fun i _ => hwk_ne _ (by decide) (by decide) i)
        (fun i _ => hwk_ne _ (by decide) (by decide) i)
        (fun i _ => hwk_ne _ (by decide) (by decide) i) hinv.root,
      fun hinc => by
        rw [pass3Anc_slice_of_mod ctx.univ_le ctx.root_lt hcm_w (Set.notMem_empty _)
          (fun i _ => hwk_ne _ (by decide) (by decide) i)]
        exact hinv.slice hinc,
      fun j h2 hlt => p3a_keep_inner ctx h2 hlt (fun _ _ _ => Iff.rfl) hinv.wf hwf₁ hcm_w
        (fun f hf _ hi hx => hx.elim
          (by
            rcases hf with rfl | rfl <;> dsimp only [nodeSpanWith] <;> split_ifs <;>
              exact fun hs => by cases hs)
          fun ⟨_, h2', hd', _, hp, hj⟩ => p3a_node_ne_disj h h2' hd' h2 (hlt.le.trans hℓ₀)
            (Fin.isLt _) (Fin.isLt _) (.inr (by rcases hf with rfl | rfl <;> decide)) hp hj hi)
        (hinv.inner j h2 hlt), hwt₁⟩
  have ⟨hj1, hjlt⟩ : 1 ≤ e.jExt ∧ e.jExt < ℓ₀ :=
    ctx.ext_range _ ((orderedRank_lt_card hk_mem).trans_eq ctx.uext_card)
  dsimp only [ra, ia]
  by_cases he1 : e.jExt = 1
  · obtain ⟨hbp, hbft⟩ := p3a_branch_root ctx hinc_bd hk_mem he1 hmid
    rw [hwc 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) he1.symm,
      ite_eq_left he1]
    exact ⟨fun _ => hbp, fun hx => (hx he1).elim, hbft⟩
  · have h2 : 2 ≤ e.jExt := Nat.lt_of_le_of_ne hj1 (Ne.symm he1)
    have hanc : seeds.nodeAt e.jExt (hjlt.le.trans hℓ₀) (xk k) =
        (canonicalSchedule h).ancestorAt hjlt.le u₀ := by
      rw [← (ctx.item_ext k hk_mem).1, seeds.ancestorAt_nodeAt hjlt.le hℓ₀]
    obtain ⟨hbp, hbft⟩ := p3a_branch_inner ctx hk_mem h2 hjlt hsd₁ hmid
    rw [hwc e.jExt hj1 (hjlt.le.trans hℓ₀) rfl, hanc, ite_eq_right he1]
    exact ⟨fun hx => (he1 hx).elim, fun _ => hbp, hbft⟩

private theorem p3a_extBody_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode : ℕ} {k : Fin len} {s : Memory.State}
    (hinc_bd : incMode = 1 → readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
      p3a_c1 h w base u₁ extLen s₀ ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hk_mem : k ∈ Uext)
    (hinv : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val k.val s) :
    let P := canonicalSchedule h
    let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
    let env : Pass3AncLoopEnv :=
      ⟨p3a_arg h w base ℓ₀ u₁ len extLen opMode, P.idBits ℓ₀ / 4, valLowBitsOf h, incMode⟩
    let xi : P3AncExtItem := ⟨slotCodeSlot (P.idBits ℓ₀ / 4) it.f1, ⟨it.f3, it.f0, it.f2⟩, it.f5⟩
    P3AncExtBodyPre w (env, xi) s ∧
    Memory.FramedTriple w s (p3aExtBodyProg (env, xi)) (2386 + pass3AncWalkCost P ℓ₀)
      (subtreeStepModSet h w base) fun _ t => P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk
        Uext valOf cnts rawVals wl₀ s₀ (k.val + 1) (k.val + 1) t := by
  intro P it env xi
  let fb := descFieldBits P
  let r := Uext.orderedRank k
  let e := p3a_ext h w base u₁ s₀ r
  let b := workRootOverflowSlotsOffOf P + r * (4 * fb)
  let c0 : LevelCoordWord :=
    ⟨(seeds.nodeAt (ℓ₀ - 1) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val,
      (seeds.idAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val,
      (seeds.quotAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val⟩
  have hctx := canonical_preForest_ctx h ctx.univ_le
  have hfr := ctx.frontier_le.trans_eq hinv.fr.symm
  have hfr_f := canonical_forest_frontier hfr
  have hr_lt := (orderedRank_lt_card hk_mem).trans_eq ctx.uext_card
  have hr_wm : r < workMaxSubtreeItems P := hr_lt.trans_le (ctx.uext_card.symm.le.trans
    (((Finset.card_le_univ Uext).trans_eq (Fintype.card_fin len)).trans ctx.len_le))
  have hend : b + 4 * fb ≤ forestBitOffOf P :=
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hr_wm) _)).trans
      (canonical_extTab_end_le_forest h)
  have hfb1 : 1 ≤ fb := hctx.fb_pos
  have hfbo_lt : forestBitOffOf P < 2 ^ w := hctx.fit_fbo
  obtain ⟨hsd, _, hext_eq⟩ := p3a_body_keep_static ctx.univ_le ctx.wf hinv.wf hinv.mod ctx.ready
  have hre := hext_eq r hr_wm
  have hj_b : readBitsAt env.a.fe.streamBase b fb w s.mem = e.jExt := congrArg ExtEntry.jExt hre
  have hs_b : readBitsAt env.a.fe.streamBase (b + fb) fb w s.mem = e.sExt :=
    congrArg ExtEntry.sExt hre
  obtain ⟨_, hsc_eq, hf0, hf2, hf3, hf5⟩ := ctx.item_ext k hk_mem
  have hxi : xi = ⟨r, c0, (valOf k).val >>> valLowBitsOf h⟩ := by
    dsimp only [xi, it, P, r, c0]
    rw [hsc_eq, hf0, hf2, hf3, hf5]
  have ⟨_, hjlt⟩ : 1 ≤ e.jExt ∧ e.jExt < ℓ₀ := ctx.ext_range r hr_lt
  obtain ⟨hwk_s, hwk_raw⟩ := pass3AncWalk_spec ctx hfr hinv.wf hsd hk_mem hinv.wait
  obtain ⟨ws, s₁, hwr, hws, hwk_ft, _, hwc, hfr₁, hwf₁, hsd₁, hcm_w, hwt₁⟩ := hwk_raw.exists_eq
  obtain ⟨hbr1, hbr2, hbr_ft⟩ :=
    p3a_ext_dispatch ctx hinc_bd hk_mem hinv hwc hfr₁ hwf₁ hsd₁ hcm_w hwt₁
  have hba (o : ℕ) (ho : o < forestBitOffOf P) :
      BitAccessPre w ⟨env.a.fe.streamBase, o, fb, w⟩ s :=
    ⟨forestBitOffOf P, rfl, hctx.w_pos, hctx.fb_le_w, ho, hfr_f⟩
  rw [hxi]
  refine ⟨?_, ?_⟩
  · let wp := pass3AncWalkProg ((env.a.sw, ⟨env.a.lvl0 - 1, c0⟩), env.a.lvl0 - 1 - e.jExt)
    dsimp only [P3AncExtBodyPre]
    rw [show env.a.sw.de.descFieldBits = fb from rfl,
      show env.a.extTabBitOff + r * (4 * fb) = b from rfl, show env.a.fe.w = w from rfl, hj_b, hs_b,
      show pass3AncWalkProg ((env.a.sw, ⟨env.a.lvl0 - 1, c0⟩), env.a.lvl0 - 1 - e.jExt) = wp
        from rfl,
      show (Memory.spec 0).clientResult s wp = ws from hwr,
      show (Memory.spec 0).clientState s wp = s₁ from hws]
    exact ⟨show 4 < 2 ^ w by omega, show 4 * fb < 2 ^ w by omega, show b + fb < 2 ^ w by omega,
      Nat.one_le_of_lt h2₀, Nat.le_sub_one_of_lt hjlt, hba b (by omega),
      hba (b + fb) (by omega), hwk_s, hbr1, hbr2⟩
  · dsimp only [p3aExtBodyProg]
    refine (readBitsAtGenProg_framedTriple_bind (totalBits := forestBitOffOf P)
      (c₂ := 2 + (pass3AncWalkCost P ℓ₀ + 2382))
      hctx.w_pos env.a.fe.streamBase b fb (by omega) hfr_f ?_).mono (by omega) fun _ _ => id
    refine readBitsAtGenProg_framedTriple_bind (totalBits := forestBitOffOf P)
      (c₂ := pass3AncWalkCost P ℓ₀ + 2382)
      hctx.w_pos env.a.fe.streamBase (b + fb) fb (by omega) hfr_f ?_
    rw [hj_b, hs_b, pure_bind]
    exact hwk_ft.call_eq (c₂ := 2382) subset_rfl hbr_ft

private theorem p3a_step_skip
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode : ℕ} {k : Fin len} {s : Memory.State} (hnot : k ∉ Uext)
    (hinv : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k.val k.val s) :
    P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      (k.val + 1) (k.val + 1) s := by
  have hmr : ModifiesStore ⟨fun _ => ∅, ∅⟩ (coreView h w base s.mem) (coreView h w base s.mem) :=
    ModifiesStore.refl _ _
  have hiff (i : Fin len) (hi : i ∈ Uext) : i.val < k.val + 1 ↔ i.val < k.val :=
    ⟨fun hlt => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun he => hnot ((Fin.ext he : i = k) ▸ hi), Nat.lt_succ_of_lt⟩
  exact ⟨hinv.fr, hinv.wf, hinv.mod,
    p3a_keep_root ctx (fun i hi _ => hiff i hi) hinv.wf hinv.wf hmr Set.notMem_empty
      (fun _ _ => Set.notMem_empty _) (fun _ _ => Set.notMem_empty _)
      (fun _ _ => Set.notMem_empty _) hinv.root,
    p3a_keep_slice_skip (fun hm => hnot (Finset.mem_filter.mp hm).1) rfl hinv.slice,
    fun j h2 hlt => p3a_keep_inner ctx h2 hlt (fun i hi _ => hiff i hi) hinv.wf hinv.wf hmr
      (fun _ _ _ _ => Set.notMem_empty _) (hinv.inner j h2 hlt),
    fun j h2 hlt => pass3Anc_waitAt_skip hnot (hinv.wait j h2 hlt)⟩

private theorem p3a_step_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {incMode k : ℕ} {s : Memory.State}
    (hinc_bd : incMode = 1 → readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
      p3a_c1 h w base u₁ extLen s₀ ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hk : k < len)
    (hinv : P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
      k k s) :
    let P := canonicalSchedule h
    let env : Pass3AncLoopEnv :=
      ⟨p3a_arg h w base ℓ₀ u₁ len extLen opMode, P.idBits ℓ₀ / 4, valLowBitsOf h, incMode⟩
    P3AncStepPre w (env, k) s ∧
    Memory.FramedTriple w s (p3aStepProg (env, k))
      (12 + if k ∈ Uext.image Fin.val then 2386 + pass3AncWalkCost P ℓ₀ else 0)
      (subtreeStepModSet h w base) fun k' t => k' = k + 1 ∧
        P3AncInv h w base u₁ extLen incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀
          (k + 1) (k + 1) t := by
  intro P env
  let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k
  have hctx := canonical_preForest_ctx h ctx.univ_le
  have hfr_f := canonical_forest_frontier (ctx.frontier_le.trans_eq hinv.fr.symm)
  have hfb1 : 1 ≤ descFieldBits P := hctx.fb_pos
  have hst_lt : 6 * descFieldBits P + 1 < 2 ^ w := hctx.fits_stride
  have hw2 : 2 ≤ w := hctx.two_le_w
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  have hid_w : P.idBits ℓ₀ ≤ w :=
    (canonical_idBits_le_descFieldBits h h1₀ hℓ₀).2.trans hctx.fb_le_w
  have hd_fit : Fits w (P.depth + 1) :=
    (canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀).depth_succ_lt.trans
      (Nat.pow_lt_pow_right Nat.one_lt_two (show P.idBits ℓ₀ / 4 < w by omega))
  have hib := hctx.itemBuf_valid hfr_f (Nat.succ_le_of_lt (hk.trans_le ctx.len_le))
  have ⟨_, _, _, _, hbd, _, _⟩ := hib
  have hk_fit : Fits w (k + 1) :=
    ((Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos (6 * descFieldBits P))).trans
      ((Nat.le_add_left _ _).trans hbd)).trans_lt hctx.fit_fbo
  obtain ⟨_, hit_eq, _⟩ := p3a_body_keep_static ctx.univ_le ctx.wf hinv.wf hinv.mod ctx.ready
  obtain ⟨rit, s₁, hrr, hrs, hr_ft, _, hrite, hs₁e⟩ :=
    (readItemTupleGenProg_framedTriple (w := w) (e := canonicalItemBuf h w base) rfl hctx.w_pos rfl
      hbd hfr_f).exists_eq
  have hrit : rit = it := hrite.trans (hit_eq k (hk.trans_le ctx.len_le))
  have hbuf : (⟨env.a.fe.w, env.a.fe.streamBase, env.a.itemsBitOff, env.a.sw.de.descFieldBits,
      6 * env.a.sw.de.descFieldBits + 1⟩ : ItemBufEnv) = canonicalItemBuf h w base := rfl
  have hlc_e : it.f1 >>> (2 * env.qB) = slotCodeLevel (P.idBits ℓ₀ / 4) it.f1 :=
    Nat.shiftRight_eq_div_pow _ _
  have hsc_e : it.f1 &&& ((1 <<< env.qB) - 1) = slotCodeSlot (P.idBits ℓ₀ / 4) it.f1 :=
    (congrArg (fun x => it.f1 &&& (x - 1)) (Nat.one_shiftLeft _)).trans
      (Nat.and_two_pow_sub_one_eq_mod _ _)
  have hde : env.a.sw.depth = P.depth := rfl
  dsimp only [P3AncStepPre, p3aStepProg]
  rw [hbuf, hrr, hrs, hrit, hs₁e, hlc_e, hsc_e, hde]
  have h6 : Fits w 6 := show 6 < 2 ^ w by omega
  have hqb : 2 * env.qB < w := show 2 * (P.idBits ℓ₀ / 4) < w by omega
  by_cases hmem : (⟨k, hk⟩ : Fin len) ∈ Uext
  · obtain ⟨heb_p, heb_ft⟩ := p3a_extBody_spec ctx hinc_bd hmem hinv
    have hlc : slotCodeLevel (P.idBits ℓ₀ / 4) it.f1 = P.depth + 1 :=
      (ctx.item_ext_iff ⟨k, hk⟩).mpr hmem
    refine ⟨⟨h6, hctx.fits_stride, hqb, hd_fit, hk_fit, ⟨forestBitOffOf P, hib⟩, fun _ => heb_p⟩,
      hr_ft.call_eq (Set.empty_subset _) ?_⟩
    rw [hrit, hs₁e, pure_bind, pure_bind, pure_bind, hlc_e, hsc_e, ite_eq_left hlc,
      ite_eq_left (show k ∈ Uext.image Fin.val from Finset.mem_image_of_mem Fin.val hmem)]
    exact heb_ft.call (c₂ := 0) subset_rfl fun _ _ hi _ => Memory.FramedTriple.pure ⟨rfl, hi⟩
  · have hlc : slotCodeLevel (P.idBits ℓ₀ / 4) it.f1 ≠ P.depth + 1 :=
      mt (ctx.item_ext_iff ⟨k, hk⟩).mp hmem
    have hnim : k ∉ Uext.image Fin.val := fun hx =>
      let ⟨i, hi, he⟩ := Finset.mem_image.mp hx
      hmem ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)
    refine ⟨⟨h6, hctx.fits_stride, hqb, hd_fit, hk_fit, ⟨forestBitOffOf P, hib⟩,
        fun hx => (hlc hx).elim⟩, hr_ft.call_eq (Set.empty_subset _) ?_⟩
    rw [hrit, hs₁e, pure_bind, pure_bind, pure_bind, hlc_e, hsc_e, ite_eq_right hlc,
      ite_eq_right hnim]
    exact Memory.FramedTriple.pure ⟨rfl, p3a_step_skip ctx hmem hinv⟩

private theorem p3a_inv_zero
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {out : Pass3PrepRootExtOut} {s₁ : Memory.State}
    (hpp : Pass3PrepRootExtPost h w base u₁ extLen
      (rootMapOf (canonicalTreeLayout h w base).fe s₀.mem u₁) s₀ out s₁)
    (hinc_bd : out.incMode = 1 → readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
      out.c1Ext ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1) :
    P3AncInv h w base u₁ extLen out.incMode hℓ₀ u₀ seeds xk Uext valOf cnts rawVals wl₀ s₀ 0 0 s₁ :=
  ⟨hpp.frontier_eq, hpp.wf,
    hpp.modifies.mono (fun _ _ ⟨hp, hi⟩ => .inr (.inl ⟨.btree, .inl rfl, hp, hi⟩)) subset_rfl,
    p3a_keep_root ctx (fun _ _ _ => Iff.rfl) ctx.wf hpp.wf hpp.modifies
      (fun _ ⟨hp, _⟩ => nomatch hp) (fun _ _ ⟨hp, _⟩ => nomatch hp)
      (fun _ hi ⟨hp, hj⟩ => p3a_root_ne_disj h ctx.root_lt ctx.root_lt (by decide) hp hj hi)
      (fun _ hi ⟨hp, hj⟩ => p3a_root_ne_disj h ctx.root_lt ctx.root_lt (by decide) hp hj hi)
      ⟨rawVals, ctx.pool_rep, fun _ _ _ _ _ => rfl,
        fun _ _ hx => (Nat.not_lt_zero _ hx).elim, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩,
    fun h1 => by
      have hms := hpp.mode_spec
      dsimp only at hms
      rw [ite_eq_right (Nat.not_lt.mpr (hinc_bd h1))] at hms
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, Nat.add_zero]
      exact hms.2,
    fun j h2 hlt => p3a_keep_inner ctx h2 hlt (fun _ _ _ => Iff.rfl) ctx.wf hpp.wf hpp.modifies
      (fun _ _ _ hi ⟨hp, hj⟩ =>
        p3a_root_node_disj h ctx.root_lt h2 (hlt.le.trans hℓ₀) (Fin.isLt _) hp hj hi)
      ⟨fun _ _ hx => (Nat.not_lt_zero _ hx).elim, fun _ _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩⟩,
    fun j h2 hlt => pass3Anc_waitAt_of_mod h2 hlt hpp.modifies (Set.notMem_empty _)
      (fun _ hi ⟨hp, hj⟩ =>
        p3a_root_node_disj h ctx.root_lt h2 (hlt.le.trans hℓ₀) (Fin.isLt _) hp hj hi)
      (pass3Anc_waitAt_zero ctx j h2 hlt)⟩

/-- Every node slot `(j, u, f)` is disjoint from `pass3FinalizeRootFp h u₁ opMode`. -/
theorem pass3FinalizeRootFp_disj_node (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ opMode j u : ℕ) (f : NodeSlot) {i : ℕ}
    (hi : i ∈ (nodeSpanWith h .seeds j u f).bits) :
    i ∉ (pass3FinalizeRootFp h u₁ opMode).bits (nodeSpanWith h .seeds j u f).port := by
  rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, hdir | ⟨hp, hpv⟩⟩)
  · exact nodeSpan_port_ne_shared h j u f (.inr (.inr (.inl rfl))) hp.symm
  · exact nodeSpan_port_ne_shared h j u f (.inr (.inr (.inl rfl))) hp.symm
  · exact nodeSpan_port_ne_shared h j u f (.inr (.inr (.inr rfl))) hdir
  · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j u f hp.symm) hpv hi

/-- Transport `Pass3AncLoopPost`'s `coreView` footprint, `rootPoolPot`, inner-slot invariants, and
waiting-list postconditions across a no-pop root finalization (`pass3FinalizeRootFp h u₁ 0`). -/
theorem pass3Anc_frame_fin
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {out : Pass3PrepRootExtOut} {s₂ t : Memory.State}
    (hlp : Pass3AncLoopPost h w base ℓ₀ u₁ len extLen hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals wl₀ s₀ out s₂)
    (hwf : Memory.WellFormed w t)
    (hmod : ModifiesStore (pass3FinalizeRootFp h u₁ 0)
      (coreView h w base s₂.mem) (coreView h w base t.mem)) :
    ModifiesStore (pass3AncFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem) (coreView h w base t.mem) ∧
    (∀ cnts', rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s₀.mem) ∧
    (∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt len t.mem) ∧
    (∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      Pass3AncWaitPost h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt t.mem) := by
  have hmod_t : ModifiesStore (pass3AncFp h ℓ₀ u₀ u₁)
      (coreView h w base s₀.mem) (coreView h w base t.mem) :=
    hlp.mod.trans (hmod.mono (fun _ _ hx => by
      rcases hx with ⟨hp', hi⟩ | ⟨hp', hi⟩ | ⟨h02, _⟩
      · exact .inr (.inl ⟨.hdr, .inl rfl, hp', hi⟩)
      · exact .inr (.inl ⟨.btree, .inr (.inl rfl), hp', hi⟩)
      · exact absurd h02 (by decide)) subset_rfl)
  exact ⟨hmod_t, p3a_poolPot_of_anc ctx.wf hwf hmod_t,
    fun j h2 hlt => p3a_keep_inner ctx h2 hlt (fun _ _ _ => Iff.rfl) hlp.wf hwf hmod
      (fun f _ _ hi => pass3FinalizeRootFp_disj_node h u₁ 0 j _ f hi) (hlp.inner j h2 hlt),
    fun j h2 hlt => let ⟨wl, hwr, hrest⟩ := hlp.wait j h2 hlt
      ⟨wl, pass3Anc_wait_of_mod h2 (hlt.le.trans hℓ₀) _ hmod (Set.notMem_empty _)
        (fun _ hi => pass3FinalizeRootFp_disj_node h u₁ 0 j _ .wait hi) hwr, hrest⟩⟩

/-- Paired `SeedsAndDescReady`, `Pass3AncLoopPre`, and `Memory.FramedTriple` specification for
`pass3AncLoopProg` starting from `pass3PrepRootExt_spec`'s post-state `s₁`. -/
theorem pass3AncLoop_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {out : Pass3PrepRootExtOut} {s₁ : Memory.State}
    (hpp : Pass3PrepRootExtPost h w base u₁ extLen
      (rootMapOf (canonicalTreeLayout h w base).fe s₀.mem u₁) s₀ out s₁) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3AncArgs :=
      ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff, tl.sp.memBits,
        tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩
    let env : Pass3AncLoopEnv := ⟨arg, P.idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩
    SeedsAndDescReady h w base seeds s₁.mem ∧
    Pass3AncLoopPre w ((env, 0), len) s₁ ∧
    Memory.FramedTriple w s₁ (pass3AncLoopProg ((env, 0), len))
      (12 * len + (2386 + pass3AncWalkCost P ℓ₀) * extLen)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (fun _ t => Pass3AncLoopPost h w base ℓ₀ u₁ len extLen hℓ₀ u₀ seeds xk Uext valOf
        cnts rawVals wl₀ s₀ out t) := by
  intro P tl arg env
  have hc1 : out.c1Ext = p3a_c1 h w base u₁ extLen s₀ := hpp.c1Ext_eq
  have hms := hpp.mode_spec
  dsimp only at hms
  have hinc_bd : out.incMode = 1 →
      readRootInsCount tl.fe s₀.mem u₁ + out.c1Ext ≤ 2 * tl.fe.tableCap1 := fun h1 => by
    by_contra hgt
    rw [ite_eq_left (Nat.lt_of_not_ge hgt)] at hms
    exact absurd (hms.1.symm.trans h1) (by decide)
  have hinv₀ := p3a_inv_zero ctx hpp hinc_bd
  have hsd₁ := (p3a_body_keep_static ctx.univ_le ctx.wf hpp.wf hinv₀.mod ctx.ready).1
  obtain ⟨hsafe, hsum⟩ := Memory.FramedTriple.iterate_sum (w := w) (s := s₁) (d := env)
    (n := len) (a₀ := 0) (S := subtreeStepModSet h w base)
    (body := p3aStepProg) (safe := P3AncStepPre)
    (fun k => 12 + if k ∈ Uext.image Fin.val then 2386 + pass3AncWalkCost P ℓ₀ else 0)
    (fun k k' t => k' = k ∧ P3AncInv h w base u₁ extLen out.incMode hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals wl₀ s₀ k k t) ⟨rfl, hinv₀⟩
    (fun k hk k' t ⟨he, hi⟩ _ => by
      subst k'
      exact p3a_step_spec ctx (fun h1 => by
        rw [← hc1]
        exact hinc_bd h1) hk hi)
    (fun _ _ hx _ => hx.2)
  refine ⟨hsd₁, hsafe, hsum.mono (p3a_loop_cost_eq ctx.uext_card).le fun _ t hi => ?_⟩
  have hmod_a := hi.mod.mono (p3a_body_sub_anc h) subset_rfl
  refine ⟨hi.fr, hi.wf, hmod_a,
    fun u hu => p3a_body_keep_hdr ctx.wf hi.wf hi.mod ctx.root_lt hu,
    p3a_poolPot_of_anc ctx.wf hi.wf hmod_a, hi.root, ⟨fun h1 => ⟨hinc_bd h1, ?_⟩, fun hne => ?_⟩,
    hc1.le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range extLen)), hi.inner,
    fun j h2 hlt => pass3Anc_waitAt_to_post (hi.wait j h2 hlt)⟩
  · have hs := hi.slice h1
    dsimp only [p3a_rootSet] at hs
    rw [Finset.filter_true_of_mem (fun i _ => i.isLt),
      card_filter_orderedRank Uext (fun r => (p3a_ext h w base u₁ s₀ r).jExt = 1),
      ctx.uext_card] at hs
    rwa [hc1]
  · by_contra hle
    rw [ite_eq_right hle] at hms
    exact hne hms.1

end Loop

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
