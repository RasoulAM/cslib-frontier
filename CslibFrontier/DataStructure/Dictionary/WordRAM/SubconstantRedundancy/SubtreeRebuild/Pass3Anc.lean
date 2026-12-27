/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3AncSteps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Base

/-!
# Pass-3 Strict-Ancestor Writeback and Root Finalization (`2 ≤ ℓ₀ ≤ depth`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Re-exports `Pass3AncArgs`,
`encPass3AncArgs`, and `pass3AncFp` from `Pass3AncSteps.lean` (plus `pass3AncWalkCost`,
`Pass3AncCtx`, and `Pass3AncWaitPost` from `Pass3AncWalk.lean`), and implements the
`TreeMemRep`-free, parameter-free (`¬ReadsWidth`)
strict-ancestor Pass-3 kernel `pass3AncGenProg` (`36` words) under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`:

1. Calls `pass3PrepRootExtGenProg` to count level-1 external entries `c1Ext` and select incremental
   mode (`incMode = 1`, deleting every `jExt = 1 ∧ hasOld = 1` key from root `u₁`'s B+-tree slice)
   when `insCnt + c1Ext ≤ 2 * tableCap 1`, or deferred-rebuild mode (`incMode = 0`) otherwise.
2. Reads `P.idBits ℓ₀` via `readDescCbbCapProg`, sets `qB = idBits ℓ₀ / 4` and
   `lv = min fe.valBits memBits = valLowBitsOf h`, and runs `pass3AncLoopProg`.
3. Finalizes root `u₁`: when `opMode = 1`, increments `readRootCount` from `cntOld` to
   `cntOld + 1` (every `opMode ≠ 1`, including `0`, `2`, `3`, and `opMode ≥ 4`, keeps `cntOld`),
   then either updates `readRootInsCount` to `insCnt + c1Ext` (`incMode = 1`) or delegates to
   `pass3FinalizeRootLvl1GenProg` with `opMode = 0` (`incMode = 0`), narrowing
   `RootPoolRep (2 ^ fe.valBits)` back to `RootPoolRep V` over arbitrary `2 * fe.numRoots`-bucket
   counts `cnts` while leaving `.rootPoolDir`, all seeds, and overflow buckets untouched.

## Main definitions

* `SubtreeRebuild.pass3AncCost`, `SubtreeRebuild.pass3AncAmortCost`: worst-case and amortized
  memory-operation cost bounds for `pass3AncGenProg`.
* `SubtreeRebuild.pass3AncGenProg`, `SubtreeRebuild.Pass3AncPre`: non-exposed program and safety
  domain.
* `SubtreeRebuild.Pass3AncPost`: postcondition (including root `u₁`'s flat `rootNodeRep_core_iff`
  conjuncts, narrowed `RootPoolRep V`, `InnerTableRep`, `Pass3AncWaitPost`, `ModifiesStore`
  framing, and the guarded amortized `rootForestPot` bound).

## Main results

* `SubtreeRebuild.realizesBounded_pass3Anc`: uniform `RealizesBounded .exact` (`work = 0`)
  certificate for `pass3AncGenProg`.
* `SubtreeRebuild.pass3Anc_spec`: paired `Pass3AncPre` and `Memory.FramedTriple` specification
  (`cost ≤ pass3AncCost P ℓ₀ len extLen`, amortized `≤ pass3AncAmortCost P ℓ₀ len extLen`).

## Implementation notes

* Section 5 records an unconditional closed `private example` at `U = V = 2 ^ w` and `ℓ₀ = 3`
  (`4 ≤ depth`) exercising `pass3Anc_spec` for both `opMode = 3, len = 0, extLen = 0` and
  `opMode = 1, len = 1, extLen = 1` (`incMode = 1`, with the `forest_amort` guard discharged),
  alongside `realizesBounded_pass3Anc`.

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
open BitPackedArray Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc InnerStorageTable
open InnerStorageWait Layout Ops RootBTree RootPool RootStorage SubtreeHarvest SubtreeSample
open SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.ForMathlib.Finset (orderedRank_lt_card)

/-! ## Section 1: Costs, Finalization, Top-Level Program, and Realization -/

/-- Worst-case memory-operation cost bound for `pass3AncGenProg`. -/
@[expose] def pass3AncCost (P : TreeSchedule) (ℓ₀ len extLen : ℕ) : ℕ :=
  72 + 12 * len + (2676 + pass3AncWalkCost P ℓ₀) * extLen + 2362 * P.tableCap 1

/-- Amortized memory-operation cost bound for `pass3AncGenProg` against `rootForestPot`. -/
@[expose] def pass3AncAmortCost (P : TreeSchedule) (ℓ₀ len extLen : ℕ) : ℕ :=
  62 + 12 * len + (5176 + pass3AncWalkCost P ℓ₀) * extLen

private structure P3AncFinArgs where
  fe : RootForestEnv
  (rootU1 c1Ext incMode cntOrOp : ℕ)
  deriving DecidableEq
private word_enc_structure encP3AncFinArgs : P3AncFinArgs where
  fe : encRootForestEnv, rootU1 : wordWords, c1Ext : wordWords,
  incMode : wordWords, cntOrOp : wordWords
private instance : WordEncoding P3AncFinArgs := ⟨18, encP3AncFinArgs⟩

private def p3aFinTailProg (a : P3AncFinArgs) : Memory.Prog Unit :=
  if a.incMode = 1 then do
    let insCnt ← readRootHdrGenProg (a.fe, 2 * a.rootU1 + 1)
    writeRootHdrGenProg (a.fe, (2 * a.rootU1 + 1, insCnt + a.c1Ext))
  else pass3FinalizeRootLvl1GenProg ⟨a.fe, a.rootU1, a.cntOrOp, 0⟩

private def P3AncFinTailPre (w : ℕ) (a : P3AncFinArgs) (s : Memory.State) : Prop :=
  let rp := readRootHdrGenProg (a.fe, 2 * a.rootU1 + 1)
  let insCnt := (Memory.spec 0).clientResult s rp
  Fits w 2 ∧ Fits w (2 * a.rootU1 + 1) ∧
  (a.incMode = 1 → ReadRootHdrPre w (a.fe, 2 * a.rootU1 + 1) s ∧ Fits w (insCnt + a.c1Ext) ∧
    WriteRootHdrPre w (a.fe, (2 * a.rootU1 + 1, insCnt + a.c1Ext))
      ((Memory.spec 0).clientState s rp)) ∧
  (a.incMode ≠ 1 → Pass3FinalizeRootPre w ⟨a.fe, a.rootU1, a.cntOrOp, 0⟩ s)

private theorem realizesBounded_p3aFinTail :
    RealizesBounded .exact p3aFinTailProg encode encode P3AncFinTailPre (fun _ _ => 0) := by
  realize [realizesBounded_readRootHdrGen, realizesBounded_writeRootHdrGen,
    realizesBounded_pass3FinalizeRootLvl1]
  all_goals
    obtain ⟨_, _, hinc, hfin⟩ := h
    first
    | exact hfin (by omega) | omega | wram_omega
    | (obtain ⟨hrd, _, hwr⟩ := hinc (by omega)
       first | exact hrd | exact hwr)

private def p3aFinProg (a : P3AncFinArgs) : Memory.Prog Unit := do
  let cntOld ← readRootHdrGenProg (a.fe, 2 * a.rootU1)
  if a.cntOrOp = 1 then do
    writeRootHdrGenProg (a.fe, (2 * a.rootU1, cntOld + 1))
    p3aFinTailProg ⟨a.fe, a.rootU1, a.c1Ext, a.incMode, cntOld + 1⟩
  else p3aFinTailProg ⟨a.fe, a.rootU1, a.c1Ext, a.incMode, cntOld⟩

private def P3AncFinPre (w : ℕ) (a : P3AncFinArgs) (s : Memory.State) : Prop :=
  let rp := readRootHdrGenProg (a.fe, 2 * a.rootU1)
  let cntOld := (Memory.spec 0).clientResult s rp
  let s₁ := (Memory.spec 0).clientState s rp
  Fits w 2 ∧ Fits w (2 * a.rootU1) ∧ ReadRootHdrPre w (a.fe, 2 * a.rootU1) s ∧
  (a.cntOrOp = 1 → Fits w (cntOld + 1) ∧ WriteRootHdrPre w (a.fe, (2 * a.rootU1, cntOld + 1)) s₁ ∧
    P3AncFinTailPre w ⟨a.fe, a.rootU1, a.c1Ext, a.incMode, cntOld + 1⟩
      ((Memory.spec 0).clientState s₁ (writeRootHdrGenProg (a.fe, (2 * a.rootU1, cntOld + 1))))) ∧
  (a.cntOrOp ≠ 1 → P3AncFinTailPre w ⟨a.fe, a.rootU1, a.c1Ext, a.incMode, cntOld⟩ s₁)

private theorem realizesBounded_p3aFin :
    RealizesBounded .exact p3aFinProg encode encode P3AncFinPre (fun _ _ => 0) := by
  realize [realizesBounded_readRootHdrGen, realizesBounded_writeRootHdrGen,
    realizesBounded_p3aFinTail]
  all_goals
    obtain ⟨_, _, hrd, h1, hne⟩ := h
    first
    | exact hrd | exact hne (by omega) | omega | wram_omega
    | (obtain ⟨_, hwr, htl⟩ := h1 (by omega)
       first | exact hwr | exact htl)

private def p3aLoopAndFinProg : Pass3AncLoopEnv × ℕ → Memory.Prog Unit
  | (e, c1Ext) => do
    let _ ← pass3AncLoopProg ((e, 0), e.a.len)
    p3aFinProg ⟨e.a.fe, e.a.rootU1, c1Ext, e.incMode, e.a.opMode⟩

private def P3AncLoopAndFinPre (w : ℕ) : Pass3AncLoopEnv × ℕ → Memory.State → Prop
  | (e, c1Ext), s =>
    Pass3AncLoopPre w ((e, 0), e.a.len) s ∧
    P3AncFinPre w ⟨e.a.fe, e.a.rootU1, c1Ext, e.incMode, e.a.opMode⟩
      ((Memory.spec 0).clientState s (pass3AncLoopProg ((e, 0), e.a.len)))

private theorem realizesBounded_p3aLoopAndFin :
    RealizesBounded .exact p3aLoopAndFinProg encode encode P3AncLoopAndFinPre (fun _ _ => 0) := by
  realize [realizesBounded_pass3AncLoop, realizesBounded_p3aFin]
  all_goals
    rcases d with ⟨e, c1Ext⟩
    obtain ⟨_, _⟩ := h
    assumption

/-- Non-exposed parameter-free (`¬ReadsWidth`) Pass-3 strict-ancestor writeback, waiting-list
re-push, and level-1 root finalization program (`2 ≤ ℓ₀ ≤ depth`). Increments `readRootCount` by
`1` when `opMode = 1`; every `opMode ≠ 1` (including `0`, `2`, `3`, and `opMode ≥ 4`) keeps
`readRootCount` unchanged. -/
def pass3AncGenProg (a : Pass3AncArgs) : Memory.Prog Unit := do
  let out ← pass3PrepRootExtGenProg
    ⟨a.fe, a.extTabBitOff, a.sw.de.descFieldBits, a.rootU1, a.extLen⟩
  let d0 ← readDescCbbCapProg
    ⟨a.sw.de.sc.streamBase, a.sw.de.descBaseOff, a.sw.de.descFieldBits, a.sw.de.sc.w, a.lvl0⟩
  let qB ← pure (d0.idBits >>> 2)
  if a.fe.valBits < a.memBits then
    p3aLoopAndFinProg (⟨a, qB, a.fe.valBits, out.incMode⟩, out.c1Ext)
  else p3aLoopAndFinProg (⟨a, qB, a.memBits, out.incMode⟩, out.c1Ext)

/-- Non-exposed safety domain for `pass3AncGenProg`, discharged by `pass3Anc_spec`. -/
def Pass3AncPre (w : ℕ) (a : Pass3AncArgs) (s : Memory.State) : Prop :=
  let pa : Pass3PrepRootExtArgs :=
    ⟨a.fe, a.extTabBitOff, a.sw.de.descFieldBits, a.rootU1, a.extLen⟩
  let out := (Memory.spec 0).clientResult s (pass3PrepRootExtGenProg pa)
  let s₁ := (Memory.spec 0).clientState s (pass3PrepRootExtGenProg pa)
  let loc : LevelDescLoc :=
    ⟨a.sw.de.sc.streamBase, a.sw.de.descBaseOff, a.sw.de.descFieldBits, a.sw.de.sc.w, a.lvl0⟩
  let qB := ((Memory.spec 0).clientResult s₁ (readDescCbbCapProg loc)).idBits >>> 2
  let s₂ := (Memory.spec 0).clientState s₁ (readDescCbbCapProg loc)
  Fits w 2 ∧ Pass3PrepRootExtPre w pa s ∧ LevelDescAccessPre w loc s₁ ∧
  (a.fe.valBits < a.memBits →
    P3AncLoopAndFinPre w (⟨a, qB, a.fe.valBits, out.incMode⟩, out.c1Ext) s₂) ∧
  (¬ a.fe.valBits < a.memBits →
    P3AncLoopAndFinPre w (⟨a, qB, a.memBits, out.incMode⟩, out.c1Ext) s₂)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3AncGenProg`. -/
theorem realizesBounded_pass3Anc :
    RealizesBounded .exact pass3AncGenProg encode encode Pass3AncPre (fun _ _ => 0) := by
  realize [realizesBounded_pass3PrepRootExt, realizesBounded_readDescCbbCap,
    realizesBounded_p3aLoopAndFin]
  all_goals
    obtain ⟨h2, hpr, hrd, hlt, hge⟩ := h
    first
    | exact hpr | exact hrd | exact hlt (by omega) | exact hge (by omega) | exact h2

/-! ## Section 2: Bundled Postcondition -/

/-- Postcondition of `pass3Anc_spec` for `2 ≤ ℓ₀ ≤ depth`, exporting root `u₁`'s flat
`rootNodeRep_core_iff` conjuncts, narrowed `RootPoolRep V`, strict-ancestor `InnerTableRep` and
`Pass3AncWaitPost`, `ModifiesStore` framing, and the guarded amortized `rootForestPot` bound. -/
structure Pass3AncPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ u₁ len extLen opMode : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
        ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound)
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `pass3AncFp h ℓ₀ u₀ u₁`. -/
  modifies : ModifiesStore (pass3AncFp h ℓ₀ u₀ u₁)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Shared root-pool potential is unchanged for every count vector `cnts'`. -/
  poolPot_eq : ∀ cnts',
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s₀.mem
  /-- Final root count `cnts u₁` fits inside `tableCap 1`. -/
  count_le : cnts u₁ ≤ (canonicalSchedule h).tableCap 1
  /-- Root `u₁`'s stored count equals `cnts u₁`. -/
  count_eq : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = cnts u₁
  /-- Root `u₁`'s stored lazy insertion counter is at most `2 * tableCap 1`. -/
  insCount_le : readRootInsCount (canonicalTreeLayout h w base).fe t.mem u₁ ≤
    2 * (canonicalSchedule h).tableCap 1
  /-- Every other root's stored count is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Every other root's stored lazy insertion counter is unchanged. -/
  insCount_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Active root quotients on `[0, cnts u₁)` lie strictly below `quotUniv 1`. -/
  root_quot_lt : ∀ s < cnts u₁,
    readRootQuot (canonicalTreeLayout h w base).fe t.mem u₁ s < (canonicalSchedule h).quotUniv 1
  /-- Active root keys on `[0, cnts u₁)` are pairwise distinct. -/
  root_key_inj : ∀ s₁ < cnts u₁, ∀ s₂ < cnts u₁,
    readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ s₁ =
      readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ s₂ → s₁ = s₂
  /-- Root `u₁`'s B+-tree slice refines `rootMapPrefix` on `[0, cnts u₁)`. -/
  root_slice :
    let fe := (canonicalTreeLayout h w base).fe
    ValidRootSlice (canonicalSchedule h) (readRootInsCount fe t.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem) (rootMapPrefix fe t.mem u₁ (cnts u₁))
  /-- Narrowed `RootPoolRep V`, bounded sibling/overflow agreement, updated and kept root slots,
  and an abstract `StorageTable` matching `rootMapPrefix`. -/
  root_post :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∃ vals', RootPoolRep V (rootPoolEnv fe) cnts vals' t.mem ∧
      (∀ u < 2 * fe.numRoots, u ≠ u₁ → ∀ i < cnts u, vals' u i = rawVals u i) ∧
      (∀ i ∈ Uext,
        let e := readExtEntry dec s₀.mem (Uext.orderedRank i)
        e.jExt = 1 →
          readRootKey fe t.mem u₁ e.sExt =
            (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
          readRootQuot fe t.mem u₁ e.sExt =
            (seeds.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
          vals' u₁ e.sExt = (valOf i).val) ∧
      (∀ s < readRootCount fe s₀.mem u₁,
        (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 →
          (readExtEntry dec s₀.mem r).sExt ≠ s) →
        readRootKey fe t.mem u₁ s = readRootKey fe s₀.mem u₁ s ∧
        readRootQuot fe t.mem u₁ s = readRootQuot fe s₀.mem u₁ s ∧ vals' u₁ s = rawVals u₁ s) ∧
      ∃ tbl : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound,
        ∀ k : Fin (2 ^ P.idBits 1),
          (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
            (rootMapPrefix fe t.mem u₁ (cnts u₁) k.val).map fun idx =>
              (readRootQuot fe t.mem u₁ idx, vals' u₁ idx)
  /-- Each strict-ancestor inner node satisfies `InnerTableRep` with overwritten external slots,
  preserved non-external slots, and preserved domain cardinality when all targets were occupied. -/
  inner_post :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      ∃ tbl' : StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound,
        InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
          (P.ancestorAt hlt.le u₀).val) (P.quotUniv j) P.valBound tbl' t.mem ∧
        (∀ i ∈ Uext,
          let e := readExtEntry dec s₀.mem (Uext.orderedRank i)
          e.jExt = j → ∀ hs : e.sExt < P.tableCap j,
            tbl'.tableMeta.slots ⟨e.sExt, hs⟩ =
              some (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) ∧
            (tbl'.payload ⟨e.sExt, hs⟩).1 =
              seeds.quotAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i) ∧
            (tbl'.payload ⟨e.sExt, hs⟩).2.val = (valOf i).val) ∧
        (∀ sl : Fin (P.tableCap j),
          (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = j →
            (readExtEntry dec s₀.mem r).sExt ≠ sl.val) →
          tbl'.tableMeta.slots sl = (tbl₀ j h2 hlt).tableMeta.slots sl ∧
          tbl'.payload sl = (tbl₀ j h2 hlt).payload sl) ∧
        ((∀ r < extLen,
            let e := readExtEntry dec s₀.mem r
            e.jExt = j → ∀ hs : e.sExt < P.tableCap j,
              ((tbl₀ j h2 hlt).tableMeta.slots ⟨e.sExt, hs⟩).isSome) →
          tbl'.tableMeta.dom.card = (tbl₀ j h2 hlt).tableMeta.dom.card)
  /-- Each strict-ancestor waiting list satisfies `Pass3AncWaitPost`. -/
  wait_post : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncWaitPost h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt t.mem
  /-- Guarded amortized `rootForestPot` bound from the entry potential evaluated at `cnts` when
  `cnts` agrees with `rootCountsOf fe s₀.mem` on all buckets `u ≠ u₁` in `[0, 2 * fe.numRoots)`. -/
  forest_amort :
    let tl := canonicalTreeLayout h w base
    let fe := tl.fe
    let arg : Pass3AncArgs :=
      ⟨fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff, tl.sp.memBits,
        tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩
    (∀ u < 2 * fe.numRoots, u ≠ u₁ → cnts u = rootCountsOf fe s₀.mem u) →
    memoryCost (pass3AncGenProg arg) s₀ + rootForestPot fe t.mem ≤
      (100 * rootPoolPot (rootPoolEnv fe) cnts s₀.mem +
        2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₀.mem u) +
      pass3AncAmortCost (canonicalSchedule h) ℓ₀ len extLen

/-! ## Section 3: Root-Map Reconciliation and Abstract Inner-Table Assembly -/

section Assembly

private theorem p3a_rank_surj {len extLen : ℕ} {Uext : Finset (Fin len)}
    (hcard : Uext.card = extLen) {r : ℕ} (hr : r < extLen) :
    ∃ i ∈ Uext, Uext.orderedRank i = r := by
  have hm : r ∈ Finset.range extLen := Finset.mem_range.mpr hr
  rwa [← hcard, ← Finset.image_orderedRank Uext, Finset.mem_image] at hm

private theorem p3a_cleared_eq_some_iff (dec : SlotDecodeCfg) (mem : ℕ → ℕ)
    (mp : ℕ → Option ℕ) (k key s : ℕ) :
    clearedRootMap dec mem mp k key = some s ↔ mp key = some s ∧ ∀ r < k,
      (readExtEntry dec mem r).jExt = 1 → (readExtEntry dec mem r).hasOld = 1 →
        (readExtEntry dec mem r).oldId1 ≠ key := by
  induction k with
  | zero => exact ⟨fun h => ⟨h, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩, And.left⟩
  | succ k ih =>
    have hext (hk0 : (readExtEntry dec mem k).jExt = 1 →
        (readExtEntry dec mem k).hasOld = 1 → (readExtEntry dec mem k).oldId1 ≠ key) :
        clearedRootMap dec mem mp k key = some s ↔ mp key = some s ∧ ∀ r < k + 1,
          (readExtEntry dec mem r).jExt = 1 → (readExtEntry dec mem r).hasOld = 1 →
            (readExtEntry dec mem r).oldId1 ≠ key :=
      ih.trans (and_congr_right fun _ => ⟨fun h r hr =>
        (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (h r) (fun he => he.symm ▸ hk0),
        fun h r hr => h r (Nat.lt_succ_of_lt hr)⟩)
    dsimp only [clearedRootMap]
    by_cases hc : (readExtEntry dec mem k).jExt = 1 ∧ (readExtEntry dec mem k).hasOld = 1
    · rw [ite_eq_left hc]
      by_cases hk : key = (readExtEntry dec mem k).oldId1
      · rw [hk, Function.update_self]
        exact ⟨fun h => (nomatch h),
          fun ⟨_, hno⟩ => (hno k (Nat.lt_succ_self k) hc.1 hc.2 rfl).elim⟩
      · rw [Function.update_of_ne hk]
        exact hext fun _ _ he => hk he.symm
    · rw [ite_eq_right hc]
      exact hext fun hj ho _ => hc ⟨hj, ho⟩

private theorem p3a_rootMapAt_eq_some_iff {len : ℕ} (baseMap : ℕ → Option ℕ)
    (R : Finset (Fin len)) (keyOf slotOf : Fin len → ℕ)
    (hinj : ∀ i₁ ∈ R, ∀ i₂ ∈ R, keyOf i₁ = keyOf i₂ → i₁ = i₂) (k key s : ℕ) :
    pass3AncRootMapAt baseMap R keyOf slotOf k key = some s ↔
      (∃ i ∈ R, i.val < k ∧ keyOf i = key ∧ slotOf i = s) ∨
      (baseMap key = some s ∧ ∀ i ∈ R, i.val < k → keyOf i ≠ key) := by
  induction k with
  | zero => exact ⟨fun h => .inr ⟨h, fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩,
      fun h => h.elim (fun ⟨_, _, hi, _⟩ => (Nat.not_lt_zero _ hi).elim) And.left⟩
  | succ k ih =>
    have hskip (hno : ∀ i ∈ R, i.val = k → keyOf i ≠ key) :
        pass3AncRootMapAt baseMap R keyOf slotOf k key = some s ↔
          (∃ i ∈ R, i.val < k + 1 ∧ keyOf i = key ∧ slotOf i = s) ∨
          (baseMap key = some s ∧ ∀ i ∈ R, i.val < k + 1 → keyOf i ≠ key) :=
      ih.trans (or_congr
        ⟨fun ⟨i, hi, hlt, hx⟩ => ⟨i, hi, Nat.lt_succ_of_lt hlt, hx⟩,
          fun ⟨i, hi, hlt, hki, hsi⟩ => ⟨i, hi, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
            fun he => hno i hi he hki, hki, hsi⟩⟩
        (and_congr_right fun _ =>
          ⟨fun h i hi hlt => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (h i hi) (hno i hi),
            fun h i hi hlt => h i hi (Nat.lt_succ_of_lt hlt)⟩))
    dsimp only [pass3AncRootMapAt]
    by_cases hk : k < len
    · rw [dite_eq_left hk]
      by_cases hm : (⟨k, hk⟩ : Fin len) ∈ R
      · rw [ite_eq_left hm]
        by_cases hke : key = keyOf ⟨k, hk⟩
        · rw [hke, Function.update_self]
          refine ⟨fun h => .inl ⟨⟨k, hk⟩, hm, Nat.lt_succ_self k, rfl, Option.some.inj h⟩, ?_⟩
          rintro (⟨i, hi, _, hki, hsi⟩ | ⟨_, hno⟩)
          · exact congrArg some ((congrArg slotOf (hinj i hi ⟨k, hk⟩ hm hki)).symm.trans hsi)
          · exact (hno ⟨k, hk⟩ hm (Nat.lt_succ_self k) rfl).elim
        · rw [Function.update_of_ne hke]
          exact hskip fun i _ he hki => hke (hki.symm.trans (congrArg keyOf (Fin.ext he)))
      · rw [ite_eq_right hm]
        exact hskip fun i hi he _ => hm ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)
    · rw [dite_eq_right hk]
      exact hskip fun i _ he _ => hk (lt_of_eq_of_lt he.symm i.isLt)

private theorem p3a_card_dom_eq {I m : ℕ} (tm : StorageTableMeta I m) :
    tm.dom.card = (Finset.univ.filter fun sl : Fin m => (tm.slots sl).isSome).card := by
  have himg : tm.dom.image some =
      (Finset.univ.filter fun sl : Fin m => (tm.slots sl).isSome).image tm.slots := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      StorageTableMeta.mem_dom_iff, Option.isSome_iff_exists]
    exact ⟨fun ⟨k, ⟨sl, hsl⟩, hx⟩ => ⟨sl, ⟨k, hsl⟩, hsl.trans hx⟩,
      fun ⟨sl, ⟨k, hsl⟩, hx⟩ => ⟨k, ⟨sl, hsl⟩, hsl.symm.trans hx⟩⟩
  have h1 := Finset.card_image_of_injective tm.dom (Option.some_injective _)
  have h2 := Finset.card_image_of_injOn (f := tm.slots)
    (s := Finset.univ.filter fun sl : Fin m => (tm.slots sl).isSome) fun s₁ hs₁ s₂ _ heq =>
      let ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs₁).2
      tm.inj_slots s₁ s₂ k hk (heq.symm.trans hk)
  exact h1.symm.trans ((congrArg Finset.card himg).trans h2)

private theorem p3a_rootCountsOf_congr {fe : RootForestEnv} {m₁ m₂ : ℕ → ℕ} {u : ℕ}
    (hc : u < fe.numRoots → readRootCount fe m₁ u = readRootCount fe m₂ u) :
    rootCountsOf fe m₁ u = rootCountsOf fe m₂ u := by
  by_cases hlt : u < fe.numRoots
  · rw [rootCountsOf, rootCountsOf, ite_eq_left hlt, ite_eq_left hlt, hc hlt]
  · rw [rootCountsOf, rootCountsOf, ite_eq_right hlt, ite_eq_right hlt]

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

private abbrev p3af_ext (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (s₀ : Memory.State) (r : ℕ) : ExtEntry :=
  readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r

private abbrev p3af_arg (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len extLen opMode : ℕ) : Pass3AncArgs :=
  let tl := canonicalTreeLayout h w base
  ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff, tl.sp.memBits,
    tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩

private abbrev p3af_sreg (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w base).mm.streamBase
    ((canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w)

private theorem p3a_root_slot_cases
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {sl : ℕ} (hsl : sl < cnts u₁) :
    (∃ i ∈ Uext, (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = 1 ∧
      (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt = sl) ∨
    (sl < readRootCount (canonicalTreeLayout h w base).fe s₀.mem u₁ ∧
      ∀ r < extLen, (p3af_ext h w base u₁ s₀ r).jExt = 1 →
        (p3af_ext h w base u₁ s₀ r).sExt ≠ sl) := by
  by_cases hex : ∃ r < extLen, (p3af_ext h w base u₁ s₀ r).jExt = 1 ∧
      (p3af_ext h w base u₁ s₀ r).sExt = sl
  · obtain ⟨r, hr, hj, hs⟩ := hex
    obtain ⟨i, hi, rfl⟩ := p3a_rank_surj ctx.uext_card hr
    exact .inl ⟨i, hi, hj, hs⟩
  · refine .inr ⟨?_, fun r hr hj hs => hex ⟨r, hr, hj, hs⟩⟩
    have hcu := ctx.cnt_u
    by_cases hop : opMode = 1
    · rw [ite_eq_left hop] at hcu
      rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq hsl hcu) with hlt | rfl
      · exact hlt
      · exact (hex (ctx.ext_root_fresh hop)).elim
    · rw [ite_eq_right hop, Nat.add_zero] at hcu
      exact lt_of_lt_of_eq hsl hcu

private theorem p3a_root_final_props
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {mem : ℕ → ℕ} {vs : ℕ → ℕ → ℕ}
    (hrs : Pass3AncRootSlots h w base u₁ seeds xk Uext valOf cnts rawVals s₀ vs len mem) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    (∀ s < cnts u₁, readRootQuot fe mem u₁ s < P.quotUniv 1) ∧
    (∀ s < cnts u₁, vs u₁ s < V) ∧
    (∀ s₁ < cnts u₁, ∀ s₂ < cnts u₁,
      readRootKey fe mem u₁ s₁ = readRootKey fe mem u₁ s₂ → s₁ = s₂) ∧
    pass3AncRootMapAt (clearedRootMap dec s₀.mem (rootMapOf fe s₀.mem u₁) extLen)
        (Uext.filter fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = 1)
        (fun i => (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val)
        (fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).sExt) len =
      rootMapPrefix fe mem u₁ (cnts u₁) := by
  intro P fe dec
  let ex := p3af_ext h w base u₁ s₀
  obtain ⟨hdone, hfree⟩ := hrs
  have hle_c := (Nat.le_add_right _ _).trans_eq ctx.cnt_u.symm
  have hkeep (sl : ℕ) (h1 : sl < readRootCount fe s₀.mem u₁)
      (hno : ∀ r < extLen, (ex r).jExt = 1 → (ex r).sExt ≠ sl) :=
    hfree sl (h1.trans_le hle_c) fun i hi _ =>
      hno _ ((orderedRank_lt_card hi).trans_eq ctx.uext_card)
  have hinj : ∀ s₁ < cnts u₁, ∀ s₂ < cnts u₁,
      readRootKey fe mem u₁ s₁ = readRootKey fe mem u₁ s₂ → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ he => by
    rcases p3a_root_slot_cases ctx hs₁ with ⟨i₁, h1, j1, rfl⟩ | ⟨o1, n1⟩ <;>
      rcases p3a_root_slot_cases ctx hs₂ with ⟨i₂, h2, j2, rfl⟩ | ⟨o2, n2⟩
    · exact congrArg (fun i => (ex (Uext.orderedRank i)).sExt)
        (ctx.id_inj 1 le_rfl h2₀ i₁ h1 i₂ h2 (.inl ⟨j1, j2⟩) (Fin.ext
          ((hdone i₁ h1 i₁.isLt j1).1.symm.trans (he.trans (hdone i₂ h2 i₂.isLt j2).1))))
    · exact (ctx.root_fresh i₁ h1 j1 s₂ o2 n2
        ((hdone i₁ h1 i₁.isLt j1).1.symm.trans (he.trans (hkeep s₂ o2 n2).1))).elim
    · exact (ctx.root_fresh i₂ h2 j2 s₁ o1 n1
        ((hdone i₂ h2 i₂.isLt j2).1.symm.trans (he.symm.trans (hkeep s₁ o1 n1).1))).elim
    · exact ctx.root_key_inj s₁ o1 s₂ o2
        ((hkeep s₁ o1 n1).1.symm.trans (he.trans (hkeep s₂ o2 n2).1))
  have hqv (s : ℕ) (hs : s < cnts u₁) : readRootQuot fe mem u₁ s < P.quotUniv 1 ∧ vs u₁ s < V := by
    rcases p3a_root_slot_cases ctx hs with ⟨i, hi, hj, rfl⟩ | ⟨ho, hno⟩
    · obtain ⟨_, dq, dv⟩ := hdone i hi i.isLt hj
      exact ⟨lt_of_eq_of_lt dq (Fin.isLt _), lt_of_eq_of_lt dv (valOf i).isLt⟩
    · obtain ⟨_, fq, fv⟩ := hkeep s ho hno
      exact ⟨lt_of_eq_of_lt fq (ctx.root_keep s ho hno).1,
        lt_of_eq_of_lt fv (ctx.root_keep s ho hno).2⟩
  refine ⟨fun s hs => (hqv s hs).1, fun s hs => (hqv s hs).2, hinj,
    funext fun key => Option.ext fun sl => ?_⟩
  rw [p3a_rootMapAt_eq_some_iff _
      (Uext.filter fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = 1)
      (fun i => (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val) _
      (fun i₁ h1 i₂ h2 he =>
        let ⟨a1, b1⟩ := Finset.mem_filter.mp h1
        let ⟨a2, b2⟩ := Finset.mem_filter.mp h2
        ctx.id_inj 1 le_rfl h2₀ i₁ a1 i₂ a2 (.inl ⟨b1, b2⟩) (Fin.ext he)),
    p3a_cleared_eq_some_iff, rootMapOf, rootMapPrefix_eq_some_iff hinj,
    rootMapPrefix_eq_some_iff (fe := fe) (len := readRootCount fe s₀.mem u₁) ctx.root_key_inj]
  refine ⟨?_, fun ⟨hsl, hke⟩ => ?_⟩
  · rintro (⟨i, hif, _, hki, rfl⟩ | ⟨⟨⟨ho, hko⟩, hcl⟩, _⟩)
    · obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hif
      exact ⟨pass3Anc_root_slot_lt ctx ((orderedRank_lt_card hi).trans_eq ctx.uext_card) hj,
        (hdone i hi i.isLt hj).1.trans hki⟩
    · have hno (r : ℕ) (hr : r < extLen) (hj : (ex r).jExt = 1) : (ex r).sExt ≠ sl := fun hs =>
        (ctx.ext_root r hr hj).elim
          (fun ⟨_, hho, hid⟩ =>
            hcl r hr hj hho (hid.trans ((congrArg (readRootKey fe s₀.mem u₁) hs).trans hko)))
          (fun ⟨_, heq, _⟩ => Nat.ne_of_lt ho (hs.symm.trans heq))
      exact ⟨ho.trans_le hle_c, (hkeep sl ho hno).1.trans hko⟩
  · rcases p3a_root_slot_cases ctx hsl with ⟨i, hi, hj, rfl⟩ | ⟨ho, hno⟩
    · exact .inl ⟨i, Finset.mem_filter.mpr ⟨hi, hj⟩, i.isLt,
        (hdone i hi i.isLt hj).1.symm.trans hke, rfl⟩
    · have hko := (hkeep sl ho hno).1.symm.trans hke
      exact .inr ⟨⟨⟨ho, hko⟩, fun r hr hj hho hid => (ctx.ext_root r hr hj).elim
          (fun ⟨hro, _, hrid⟩ => hno r hr hj
            (ctx.root_key_inj _ hro sl ho (hrid.symm.trans (hid.trans hko.symm))))
          (fun ⟨_, _, hnh⟩ => hnh hho)⟩,
        fun i hif _ hki => let ⟨hi, hj⟩ := Finset.mem_filter.mp hif
          ctx.root_fresh i hi hj sl ho hno (hki.trans hko.symm)⟩

private def P3AncInnerSpec (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ extLen : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (s₀ : Memory.State)
    (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (t0 tbl' : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound) : Prop :=
  let P := canonicalSchedule h
  (∀ i ∈ Uext,
    let e := p3af_ext h w base u₁ s₀ (Uext.orderedRank i)
    e.jExt = j → ∀ hs : e.sExt < P.tableCap j,
      tbl'.tableMeta.slots ⟨e.sExt, hs⟩ =
        some (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) ∧
      (tbl'.payload ⟨e.sExt, hs⟩).1 =
        seeds.quotAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i) ∧
      (tbl'.payload ⟨e.sExt, hs⟩).2.val = (valOf i).val) ∧
  (∀ sl : Fin (P.tableCap j),
    (∀ r < extLen, (p3af_ext h w base u₁ s₀ r).jExt = j →
      (p3af_ext h w base u₁ s₀ r).sExt ≠ sl.val) →
    tbl'.tableMeta.slots sl = t0.tableMeta.slots sl ∧ tbl'.payload sl = t0.payload sl) ∧
  ((∀ r < extLen,
      let e := p3af_ext h w base u₁ s₀ r
      e.jExt = j → ∀ hs : e.sExt < P.tableCap j, (t0.tableMeta.slots ⟨e.sExt, hs⟩).isSome) →
    tbl'.tableMeta.dom.card = t0.tableMeta.dom.card)

private theorem p3a_no_ext_of_not_occ {j sv : ℕ} (hcard : Uext.card = extLen)
    (ho : ¬ ∃ i ∈ Uext, (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j ∧
      (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt = sv)
    (r : ℕ) (hr : r < extLen) (hj : (p3af_ext h w base u₁ s₀ r).jExt = j) :
    (p3af_ext h w base u₁ s₀ r).sExt ≠ sv := fun hs =>
  let ⟨i, hi, hri⟩ := p3a_rank_surj hcard hr
  ho ⟨i, hi, by rwa [hri], by rwa [hri]⟩

private theorem p3a_mk_inner_tbl
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {j : ℕ} (h2 : 2 ≤ j) (hlt : j < ℓ₀) :
    ∃ tbl', P3AncInnerSpec h w base u₁ extLen hℓ₀ seeds xk Uext valOf s₀ j h2 hlt
      (tbl₀ j h2 hlt) tbl' := by
  classical
  let P := canonicalSchedule h
  let t0 := tbl₀ j h2 hlt
  have h1j : 1 ≤ j := Nat.one_le_of_lt h2
  have hjd : j ≤ P.depth := hlt.le.trans hℓ₀
  let occ (sl : Fin (P.tableCap j)) : Prop :=
    ∃ i ∈ Uext, (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j ∧
      (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt = sl.val
  have hno_r (sl : Fin (P.tableCap j)) (ho : ¬ occ sl) := p3a_no_ext_of_not_occ ctx.uext_card ho
  let slots (sl : Fin (P.tableCap j)) : Option (Fin (2 ^ P.idBits j)) :=
    if ho : occ sl then some (seeds.idAt j h1j hjd (xk ho.choose)) else t0.tableMeta.slots sl
  let pay (sl : Fin (P.tableCap j)) : Fin (P.quotUniv j) × Fin P.valBound :=
    if ho : occ sl then (seeds.quotAt j h1j hjd (xk ho.choose),
      ⟨(valOf ho.choose).val, (valOf ho.choose).isLt.trans_eq (canonicalSchedule_valBound h).symm⟩)
    else t0.payload sl
  have hsinj : ∀ s₁ s₂ k, slots s₁ = some k → slots s₂ = some k → s₁ = s₂ :=
    fun s₁ s₂ k e₁ e₂ => by
      dsimp only [slots] at e₁ e₂
      by_cases o₁ : occ s₁ <;> by_cases o₂ : occ s₂
      · rw [dite_eq_left o₁] at e₁
        rw [dite_eq_left o₂] at e₂
        obtain ⟨m₁, j₁, c₁⟩ := o₁.choose_spec
        obtain ⟨m₂, j₂, c₂⟩ := o₂.choose_spec
        have he := ctx.id_inj j h1j hlt _ m₁ _ m₂ (.inl ⟨j₁, j₂⟩)
          (Option.some.inj (e₁.trans e₂.symm))
        rw [he] at c₁
        exact Fin.ext (c₁.symm.trans c₂)
      · rw [dite_eq_left o₁] at e₁
        rw [dite_eq_right o₂] at e₂
        obtain ⟨m₁, j₁, _⟩ := o₁.choose_spec
        exact (ctx.inner_fresh j h2 hlt _ m₁ j₁ s₂ (hno_r s₂ o₂) (e₂.trans e₁.symm)).elim
      · rw [dite_eq_right o₁] at e₁
        rw [dite_eq_left o₂] at e₂
        obtain ⟨m₂, j₂, _⟩ := o₂.choose_spec
        exact (ctx.inner_fresh j h2 hlt _ m₂ j₂ s₁ (hno_r s₁ o₁) (e₁.trans e₂.symm)).elim
      · rw [dite_eq_right o₁] at e₁
        rw [dite_eq_right o₂] at e₂
        exact t0.tableMeta.inj_slots s₁ s₂ k e₁ e₂
  refine ⟨⟨⟨slots, hsinj⟩, pay⟩, fun i hi hj hs => ?_, fun sl hno => ?_, fun hocc => ?_⟩
  · have ho : occ ⟨_, hs⟩ := ⟨i, hi, hj, rfl⟩
    obtain ⟨mi, ji, ci⟩ := ho.choose_spec
    have he : ho.choose = i := pass3Anc_item_slot_inj ctx mi hi (ji.trans hj.symm) ci
    simp only [slots, pay, dite_eq_left ho, he, and_self]
  · have ho : ¬ occ sl := fun ⟨i, hi, hj, hs⟩ =>
      hno _ ((orderedRank_lt_card hi).trans_eq ctx.uext_card) hj hs
    exact ⟨dite_eq_right ho, dite_eq_right ho⟩
  · rw [p3a_card_dom_eq, p3a_card_dom_eq]
    refine congrArg Finset.card (Finset.filter_congr fun sl _ => ?_)
    dsimp only [slots]
    by_cases ho : occ sl
    · obtain ⟨mi, ji, ci⟩ := ho.choose_spec
      rw [dite_eq_left ho, Option.isSome_some]
      have hs' := hocc _ ((orderedRank_lt_card mi).trans_eq ctx.uext_card) ji
        (lt_of_eq_of_lt ci sl.isLt)
      rw [show (⟨_, lt_of_eq_of_lt ci sl.isLt⟩ : Fin (P.tableCap j)) = sl from Fin.ext ci] at hs'
      exact ⟨fun _ => hs', fun _ => rfl⟩
    · rw [dite_eq_right ho]

private theorem p3a_build_inner_tbl
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {j : ℕ} (h2 : 2 ≤ j) (hlt : j < ℓ₀) {mem : ℕ → ℕ}
    (hnode : Pass3AncInnerInv h w base u₁ hℓ₀ u₀ seeds xk Uext valOf s₀ j h2 hlt len mem) :
    ∃ tbl', InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt.le u₀).val)
        ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound tbl' mem ∧
      P3AncInnerSpec h w base u₁ extLen hℓ₀ seeds xk Uext valOf s₀ j h2 hlt
        (tbl₀ j h2 hlt) tbl' := by
  let P := canonicalSchedule h
  let v := P.ancestorAt hlt.le u₀
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val
  have hjd : j < P.depth := hlt.trans_le hℓ₀
  obtain ⟨tbl', hspec⟩ := p3a_mk_inner_tbl ctx h2 hlt
  have ⟨hupd, hkp, _⟩ := hspec
  obtain ⟨hdone, hfree⟩ := hnode
  have hm0 := ctx.inner_meta j h2 hlt
  obtain ⟨_, _, hm_wth, _⟩ := buildNodeInnerEnv_raw_spec ctx.univ_le ctx.val_le
    (canonical_forest_frontier ctx.frontier_le) ctx.ready.descRep h2 hjd v
  have hq_le : P.quotUniv j ≤ 2 ^ w :=
    (Nat.le_mul_of_pos_left _ Nat.two_pos).trans
      ((two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt h2) hjd.le).le.trans ctx.univ_le)
  have hfp1 : forestBitOffOf P ≤ payloadBaseOffOf h := Nat.le_add_right _ _
  have hfp2 : payloadBaseOffOf h ≤ ie.payloadBitOff :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hqv (sl : Fin (P.tableCap j)) (hs : (tbl'.tableMeta.slots sl).isSome) :
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie) ie.quotBits w mem =
          (tbl'.payload sl).1.val ∧
        readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
          ie.valBits w mem = (tbl'.payload sl).2.val := by
    by_cases ho : ∃ i ∈ Uext, (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j ∧
        (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt = sl.val
    · obtain ⟨i, mi, ji, ci⟩ := ho
      obtain ⟨_, dq, dv⟩ := hdone i mi i.isLt ji
      obtain ⟨_, uq, uv⟩ := hupd i mi ji (lt_of_eq_of_lt ci sl.isLt)
      have hfe : (⟨_, lt_of_eq_of_lt ci sl.isLt⟩ : Fin (P.tableCap j)) = sl := Fin.ext ci
      rw [hfe] at uq uv
      rw [← ci, uq, uv]
      exact ⟨dq, dv⟩
    · have hno := p3a_no_ext_of_not_occ ctx.uext_card ho
      obtain ⟨ks, kp⟩ := hkp sl hno
      rw [ks] at hs
      obtain ⟨_, fp⟩ := hfree sl.val sl.isLt fun i hi _ hj he => ho ⟨i, hi, hj, he⟩
      obtain ⟨kq, kv⟩ := ctx.inner_keep j h2 hlt sl hno hs
      rw [kp]
      exact ⟨(fp _ ie.quotBits le_rfl
          (Nat.add_le_add_left (Nat.le_add_right ie.quotBits ie.valBits) _)).trans kq,
        (fp _ ie.valBits (Nat.le_add_right _ ie.quotBits)
          (Nat.add_assoc _ ie.quotBits ie.valBits).le).trans kv⟩
  refine ⟨tbl', ⟨⟨hm0.cap_le_pow, hm0.id_le_w, hm0.two_cap_le_w, fun sl => ?_⟩,
      Nat.le_pow_clog Nat.one_lt_two _, Nat.le_pow_clog Nat.one_lt_two _,
      Nat.clog_le_of_le_pow hq_le,
      Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).trans_le ctx.val_le),
      .inl ((hm_wth.trans (canonical_preForest_ctx h ctx.univ_le).wth_lt_fbo).le.trans
        (hfp1.trans hfp2)), fun sl hs => (hqv sl hs).1, fun sl hs => (hqv sl hs).2⟩, hspec⟩
  by_cases ho : ∃ i ∈ Uext, (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt = j ∧
      (p3af_ext h w base u₁ s₀ (Uext.orderedRank i)).sExt = sl.val
  · obtain ⟨i, mi, ji, ci⟩ := ho
    have us := (hupd i mi ji (lt_of_eq_of_lt ci sl.isLt)).1
    rw [show (⟨_, lt_of_eq_of_lt ci sl.isLt⟩ : Fin (P.tableCap j)) = sl from Fin.ext ci] at us
    rw [← ci, us]
    exact (hdone i mi i.isLt ji).1
  · rw [(hkp sl (p3a_no_ext_of_not_occ ctx.uext_card ho)).1]
    exact ((hfree sl.val sl.isLt fun i hi _ hj he => ho ⟨i, hi, hj, he⟩).1).trans (hm0.lane_eq sl)

/-! ## Section 4: Root Finalization and `pass3Anc_spec` -/

private structure P3AncFinReady (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ c1Ext incMode : ℕ) (cnts : ℕ → ℕ) (vs : ℕ → ℕ → ℕ) (s : Memory.State) : Prop where
  hU : U ≤ 2 ^ w
  hV : V ≤ 2 ^ w
  fr : base + totalSpaceWords h w ≤ s.frontier
  wf : Memory.WellFormed w s
  hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots
  rep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s.mem
  hq : ∀ i < cnts u₁,
    readRootQuot (canonicalTreeLayout h w base).fe s.mem u₁ i < (canonicalSchedule h).quotUniv 1
  hinj : ∀ i < cnts u₁, ∀ j < cnts u₁,
    readRootKey (canonicalTreeLayout h w base).fe s.mem u₁ i =
      readRootKey (canonicalTreeLayout h w base).fe s.mem u₁ j → i = j
  hv_u : ∀ i < cnts u₁, vs u₁ i < V
  hv_oth : ∀ u < 2 * (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ → ∀ i < cnts u, vs u i < V
  mode :
    let fe := (canonicalTreeLayout h w base).fe
    (incMode = 1 → readRootInsCount fe s.mem u₁ + c1Ext ≤ 2 * fe.tableCap1 ∧
      ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁ + c1Ext)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem)
        (rootMapPrefix fe s.mem u₁ (cnts u₁))) ∧
    (incMode ≠ 1 → 2 * fe.tableCap1 < readRootInsCount fe s.mem u₁ + c1Ext)

private structure P3AncFinPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ : ℕ) (cnts : ℕ → ℕ) (vs : ℕ → ℕ → ℕ) (s t : Memory.State) : Prop where
  fr : t.frontier = s.frontier
  wf : Memory.WellFormed w t
  mod : ModifiesStore (pass3FinalizeRootFp h u₁ 0)
    (coreView h w base s.mem) (coreView h w base t.mem)
  cnt_eq : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = cnts u₁
  ins_le : readRootInsCount (canonicalTreeLayout h w base).fe t.mem u₁ ≤
    2 * (canonicalSchedule h).tableCap 1
  hdr_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s.mem u ∧
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s.mem u
  kq : ∀ i < cnts u₁,
    readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootKey (canonicalTreeLayout h w base).fe s.mem u₁ i ∧
    readRootQuot (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootQuot (canonicalTreeLayout h w base).fe s.mem u₁ i
  pool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs t.mem
  slice :
    let fe := (canonicalTreeLayout h w base).fe
    ValidRootSlice (canonicalSchedule h) (readRootInsCount fe t.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem) (rootMapPrefix fe t.mem u₁ (cnts u₁))
  tbl :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    ∃ tbl : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound,
      ∀ k : Fin (2 ^ P.idBits 1),
        (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
          (rootMapPrefix fe t.mem u₁ (cnts u₁) k.val).map fun idx =>
            (readRootQuot fe t.mem u₁ idx, vs u₁ idx)

private structure P3AncHdrPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ hidx v : ℕ) (cnts : ℕ → ℕ) (vs : ℕ → ℕ → ℕ) (s t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  fr : t.frontier = s.frontier
  mod : ModifiesStore (pass3FinalizeRootFp h u₁ 0)
    (coreView h w base s.mem) (coreView h w base t.mem)
  self_eq :
    let fe := (canonicalTreeLayout h w base).fe
    readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits w t.mem = v
  oth_eq :
    let fe := (canonicalTreeLayout h w base).fe
    ∀ j < 2 * fe.numRoots, j ≠ hidx →
      readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w t.mem =
        readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s.mem
  slice_eq :
    extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice t.mem =
      extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice s.mem
  kq_eq : ∀ i,
    readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootKey (canonicalTreeLayout h w base).fe s.mem u₁ i ∧
    readRootQuot (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootQuot (canonicalTreeLayout h w base).fe s.mem u₁ i
  pool_rep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs t.mem
  pot_eq : ∀ c, rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) c t.mem =
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) c s.mem

private theorem p3a_writeHdr_step {hidx v : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s.mem)
    (hh : hidx = 2 * u₁ ∨ hidx = 2 * u₁ + 1)
    (hv_le : v ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1) :
    let fe := (canonicalTreeLayout h w base).fe
    v < 2 ^ fe.ptrBits ∧ Fits w v ∧ ∃ t,
      (Memory.spec 0).clientState s (writeRootHdrGenProg (fe, (hidx, v))) = t ∧
      Memory.FramedTriple w s (writeRootHdrGenProg (fe, (hidx, v))) 4 (p3af_sreg h w base)
        (fun r' t' => r' = () ∧ t' = t) ∧
      P3AncHdrPost h w base u₁ hidx v cnts vs s t := by
  intro fe
  have hlt : hidx < 2 * fe.numRoots := by
    dsimp only [fe]
    omega
  have hv_p : v < 2 ^ fe.ptrBits :=
    (Nat.lt_succ_of_lt (Nat.lt_succ_of_le hv_le)).trans hv.two_tableCap1_add_two_lt_pow
  have hv_w : Fits w v := hv_p.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le)
  obtain ⟨⟨⟩, t, _, hws, hw_ft, hm_w, hwf_t, hfr_t, hself, hoth, hdis⟩ :=
    (writeRootHdr_framedTriple hv hwf hlt hv_p).exists_eq
  obtain ⟨hsl_f, hkq_f, hpool_f, hpot_f⟩ :=
    hdr_write_frame (w := w) (V := 2 ^ fe.valBits) (fe := fe) (mem := s.mem) (mem' := t.mem) rfl
      fun o wd ho => hdis o wd (.inr ho)
  obtain ⟨hm0, hm1⟩ := rootHdr_mul u₁ fe.ptrBits
  have hcm : ModifiesStore (pass3FinalizeRootFp h u₁ 0)
      (coreView h w base s.mem) (coreView h w base t.mem) :=
    coreModifies_of_stream_bits h (pass3FinalizeRootFp h u₁ 0) hm_w hfr fun o _ hcb => by
      have hs : o + 1 ≤ fe.forestBitOff + u₁ * (2 * fe.ptrBits) ∨
          fe.forestBitOff + u₁ * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ o :=
        coreSpan_disj_of_cb h hcb (rootSpanWith h .seeds u₁ .hdr)
          (rootSpanWith_fit h (.inl rfl) hu .hdr) fun _ hj => Or.inl ⟨rfl, hj⟩
      rw [hws.symm.trans (clientState_writeRootHdrGenProg fe hidx v s)]
      have hw := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
      rcases hh with rfl | rfl <;> exact readBitsAt_writeBitsAt_of_disjoint hw (by omega) s.mem v
  exact ⟨hv_p, hv_w, t, hws, hw_ft,
    ⟨hwf_t, hfr_t, hcm, hself, hoth, hsl_f u₁ hu, hkq_f u₁ hu, hpool_f cnts vs hrep, hpot_f⟩⟩

private theorem p3a_fin_env {c1Ext incMode : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    {fe : RootForestEnv} (rd : P3AncFinReady h w base u₁ c1Ext incMode cnts vs s)
    (hfe : fe = (canonicalTreeLayout h w base).fe) :
    RootForestEnvValid w (layoutTotalBits h) V fe s ∧ 2 * fe.numRoots < 2 ^ w ∧
      u₁ < fe.numRoots ∧ cnts u₁ ≤ fe.tableCap1 := by
  subst fe
  have hv := canonical_rootForestEnvValid (base := base) h rd.hU rd.hV rd.fr
  obtain ⟨_, h2nr, _⟩ := rootForest_subterms_lt_pow hv
  exact ⟨hv, h2nr, rd.hu, (rd.rep.root_bounds u₁ (lt_rootPoolEnv_numRoots rd.hu)).1⟩

private theorem p3a_finTail_inc {c1Ext : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (rd : P3AncFinReady h w base u₁ c1Ext 1 cnts vs s)
    (hcnt_s : readRootCount (canonicalTreeLayout h w base).fe s.mem u₁ = cnts u₁) :
    let fe := (canonicalTreeLayout h w base).fe
    let a : P3AncFinArgs := ⟨fe, u₁, c1Ext, 1, cnts u₁⟩
    P3AncFinTailPre w a s ∧
    Memory.FramedTriple w s (p3aFinTailProg a) (2362 * (canonicalSchedule h).tableCap 1 + 16)
      (p3af_sreg h w base) fun _ t => P3AncFinPost h w base u₁ cnts vs s t ∧
        memoryCost (p3aFinTailProg a) s + rootForestPot fe t.mem ≤
          rootForestPot fe s.mem + 6 + 2500 * c1Ext := by
  intro fe a
  obtain ⟨hv, h2nr', hu', hc_tc'⟩ := p3a_fin_env (fe := fe) rd rfl
  obtain ⟨hins_le, hsl⟩ := rd.mode.1 rfl
  let ins := readRootInsCount fe s.mem u₁
  have h2u1 : 2 * u₁ + 1 < 2 * fe.numRoots := by omega
  have hr_raw := readRootHdr_framedTriple hv h2u1
  obtain ⟨_, hmc_r, _, _⟩ := framedTriple_iff_realization.mp hr_raw
  obtain ⟨ri, s₁, hrr, hrs, hr_ft, _, hrie, hs₁e⟩ := hr_raw.exists_eq
  have hri : ri = ins := hrie
  obtain ⟨hsp, hsw, t, _, hw_ft, wh⟩ :=
    p3a_writeHdr_step hv rd.fr rd.wf rd.hu rd.rep (.inr rfl) (v := ins + c1Ext) hins_le
  have hoth (j : ℕ) (hj : j < 2 * fe.numRoots) (hne : j ≠ 2 * u₁ + 1) := wh.oth_eq j hj hne
  have hho (u : ℕ) (hu₀ : u < fe.numRoots) (hne : u ≠ u₁) :
      readRootCount fe t.mem u = readRootCount fe s.mem u ∧
      readRootInsCount fe t.mem u = readRootInsCount fe s.mem u :=
    ⟨hoth (2 * u) (by omega) (by omega), hoth (2 * u + 1) (by omega) (by omega)⟩
  have hins_t : readRootInsCount fe t.mem u₁ = ins + c1Ext := wh.self_eq
  refine ⟨⟨show 2 < 2 ^ w by omega, show 2 * u₁ + 1 < 2 ^ w by omega, fun _ => ?_,
      fun hx => (hx rfl).elim⟩, ?_⟩
  · dsimp only [a]
    rw [hrr, hrs, hri, hs₁e]
    exact ⟨⟨layoutTotalBits h, V, hv, h2u1⟩, hsw, ⟨layoutTotalBits h, V, hv, h2u1, hsp⟩⟩
  · dsimp only [p3aFinTailProg, a]
    rw [ite_eq_left rfl]
    refine (hr_ft.call_eq (c₂ := 4) (Set.empty_subset _) ?_).mono (by omega) fun _ _ => id
    rw [hri, hs₁e]
    refine hw_ft.call_eq_tail subset_rfl ⟨⟨wh.fr, wh.wf, wh.mod,
      (hoth (2 * u₁) (by omega) (by omega)).trans hcnt_s, hins_t.le.trans hins_le, hho,
      fun i _ => wh.kq_eq i,
      RootPoolRep.rebound wh.pool_rep (fun u hu2 i hi => (eq_or_ne u u₁).elim
        (fun he => he.symm ▸ rd.hv_u i (he ▸ hi)) (fun hne => rd.hv_oth u hu2 hne i hi)), ?_,
      exists_root_storageTable hc_tc' (fun i hi => lt_of_eq_of_lt (wh.kq_eq i).2 (rd.hq i hi))
        (fun i hi j hj he => rd.hinj i hi j hj
          ((wh.kq_eq i).1.symm.trans (he.trans (wh.kq_eq j).1))) rd.hv_u⟩, ?_⟩
    · dsimp only [fe] at hins_t ⊢
      rw [hins_t, wh.slice_eq, rootMapPrefix_congr fun i _ => (wh.kq_eq i).1]
      exact hsl
    · have hrc_eq : rootCountsOf fe t.mem = rootCountsOf fe s.mem :=
        funext fun u => p3a_rootCountsOf_congr fun hlt => hoth (2 * u) (by omega) (by omega)
      have hsi := sum_insCount_update hu' fun u hu₀ hne => (hho u hu₀ hne).2
      rw [hins_t] at hsi
      rw [memoryCost_bind', hrr, hrs, hri, hs₁e, memoryCost_writeRootHdrGenProg,
        rootForestPot, rootForestPot, hrc_eq]
      dsimp only [ins, fe] at hsi hmc_r ⊢
      rw [wh.pot_eq]
      omega

private theorem p3a_finTail_spec {c1Ext incMode : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (rd : P3AncFinReady h w base u₁ c1Ext incMode cnts vs s)
    (hcnt_s : readRootCount (canonicalTreeLayout h w base).fe s.mem u₁ = cnts u₁) :
    let fe := (canonicalTreeLayout h w base).fe
    let a : P3AncFinArgs := ⟨fe, u₁, c1Ext, incMode, cnts u₁⟩
    P3AncFinTailPre w a s ∧
    Memory.FramedTriple w s (p3aFinTailProg a) (2362 * (canonicalSchedule h).tableCap 1 + 16)
      (p3af_sreg h w base) fun _ t => P3AncFinPost h w base u₁ cnts vs s t ∧
        ((∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s.mem u) →
          memoryCost (p3aFinTailProg a) s + rootForestPot fe t.mem ≤
            rootForestPot fe s.mem + 6 + 2500 * c1Ext) := by
  intro fe a
  rcases eq_or_ne incMode 1 with rfl | hinc
  · obtain ⟨hp, hft⟩ := p3a_finTail_inc rd hcnt_s
    exact ⟨hp, hft.mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  · obtain ⟨_, h2nr', hu', hc_tc⟩ := p3a_fin_env (fe := fe) rd rfl
    have hc_tc' : cnts u₁ ≤ (canonicalSchedule h).tableCap 1 := hc_tc
    have hgt : 2 * fe.tableCap1 < readRootInsCount fe s.mem u₁ + c1Ext := rd.mode.2 hinc
    obtain ⟨hfp, hf_raw⟩ := pass3FinalizeRootLvl1_spec (c1 := cnts u₁) (opMode := 0)
      rd.hU rd.hV rd.fr rd.wf rd.hu rd.rep rfl rd.hq rd.hinj rd.hv_u rd.hv_oth
    refine ⟨⟨show 2 < 2 ^ w by omega, show 2 * u₁ + 1 < 2 ^ w by omega,
        fun hx => (hinc hx).elim, fun _ => hfp⟩, ?_⟩
    dsimp only [p3aFinTailProg, a]
    rw [ite_eq_right hinc]
    refine hf_raw.mono ?_ fun _ t hp => ⟨⟨hp.frontier_eq, hp.wf, hp.modifies, hp.count_eq,
      hp.insCount_eq.le.trans (hc_tc.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)),
      fun u hu₀ hne => ⟨hp.count_oth u hu₀ hne, hp.insCount_oth u hu₀ hne⟩, hp.key_quot_eq,
      ?_, ?_, hp.exists_tbl⟩, fun hc0 => ?_⟩
    · rw [ite_eq_right (by decide : (0 : ℕ) ≠ 2)]
      omega
    · have hpr := hp.pool_rep
      rwa [Function.update_eq_self] at hpr
    · dsimp only
      rw [hp.insCount_eq]
      exact hp.slice_valid
    · have hfa := hp.forest_amort hc0
      dsimp only [fe] at hfa hgt hc_tc ⊢
      rw [ite_eq_right (by decide : (0 : ℕ) ≠ 2)] at hfa
      omega

private theorem p3a_fin_inc {c1Ext incMode : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (rd : P3AncFinReady h w base u₁ c1Ext incMode cnts vs s)
    (hcnt_s : readRootCount (canonicalTreeLayout h w base).fe s.mem u₁ + 1 = cnts u₁) :
    let fe := (canonicalTreeLayout h w base).fe
    let cOld := readRootCount fe s.mem u₁
    let wp := writeRootHdrGenProg (fe, (2 * u₁, cOld + 1))
    let tp := p3aFinTailProg ⟨fe, u₁, c1Ext, incMode, cOld + 1⟩
    Fits w (cOld + 1) ∧ WriteRootHdrPre w (fe, (2 * u₁, cOld + 1)) s ∧
    P3AncFinTailPre w ⟨fe, u₁, c1Ext, incMode, cOld + 1⟩ ((Memory.spec 0).clientState s wp) ∧
    Memory.FramedTriple w s (wp >>= fun _ => tp)
      (4 + (2362 * (canonicalSchedule h).tableCap 1 + 16))
      (p3af_sreg h w base) fun _ t => P3AncFinPost h w base u₁ cnts vs s t ∧
        ((∀ u < 2 * fe.numRoots, u ≠ u₁ → cnts u = rootCountsOf fe s.mem u) →
          memoryCost (wp >>= fun _ => tp) s + rootForestPot fe t.mem ≤
            (100 * rootPoolPot (rootPoolEnv fe) cnts s.mem +
              2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s.mem u) +
            10 + 2500 * c1Ext) := by
  intro fe cOld wp tp
  obtain ⟨hv, _, hu', hc_tc⟩ := p3a_fin_env (fe := fe) rd rfl
  have hcn : cOld + 1 = cnts u₁ := hcnt_s
  obtain ⟨hcp, hcw, s₂, hws, hw_ft, wh⟩ := p3a_writeHdr_step hv rd.fr rd.wf rd.hu rd.rep (.inl rfl)
    (v := cnts u₁) (hc_tc.trans (Nat.le_mul_of_pos_left _ Nat.two_pos))
  have hws' : (Memory.spec 0).clientState s (writeRootHdrGenProg (fe, (2 * u₁, cnts u₁))) = s₂ :=
    hws
  have hoth (j : ℕ) (hj : j < 2 * fe.numRoots) (hne : j ≠ 2 * u₁) := wh.oth_eq j hj hne
  have hins_eq (u : ℕ) (hu₀ : u < fe.numRoots) :
      readRootInsCount fe s₂.mem u = readRootInsCount fe s.mem u :=
    hoth (2 * u + 1) (by omega) (by omega)
  have rd₂ : P3AncFinReady h w base u₁ c1Ext incMode cnts vs s₂ :=
    ⟨rd.hU, rd.hV, rd.fr.trans_eq wh.fr.symm, wh.wf, rd.hu, wh.pool_rep,
      fun i hi => lt_of_eq_of_lt (wh.kq_eq i).2 (rd.hq i hi),
      fun i hi j hj he => rd.hinj i hi j hj
        ((wh.kq_eq i).1.symm.trans (he.trans (wh.kq_eq j).1)), rd.hv_u, rd.hv_oth, by
        have hi1 := hins_eq u₁ hu'
        dsimp only [fe] at hi1 ⊢
        rw [hi1, wh.slice_eq, rootMapPrefix_congr fun i _ => (wh.kq_eq i).1]
        exact rd.mode⟩
  obtain ⟨htp, ht_raw⟩ := p3a_finTail_spec rd₂ wh.self_eq
  dsimp only [wp, tp]
  rw [hcn]
  refine ⟨hcw, ⟨layoutTotalBits h, V, hv, by omega, hcp⟩, by rwa [hws'],
    hw_ft.call_eq subset_rfl (ht_raw.mono le_rfl fun _ t ⟨hp, ham⟩ =>
      ⟨⟨hp.fr.trans wh.fr, hp.wf, wh.mod.trans hp.mod, hp.cnt_eq, hp.ins_le,
        fun u hu₀ hne => ⟨(hp.hdr_oth u hu₀ hne).1.trans
            (hoth (2 * u) (Nat.mul_lt_mul_of_pos_left hu₀ Nat.two_pos) (by omega)),
          (hp.hdr_oth u hu₀ hne).2.trans (hins_eq u hu₀)⟩,
        fun i hi => ⟨(hp.kq i hi).1.trans (wh.kq_eq i).1, (hp.kq i hi).2.trans (wh.kq_eq i).2⟩,
        hp.pool, hp.slice, hp.tbl⟩, fun hc0 => ?_⟩)⟩
  have hc₂ (u : ℕ) (hu₂ : u < 2 * fe.numRoots) : cnts u = rootCountsOf fe s₂.mem u := by
    rw [rootCountsOf_update (m₀ := s.mem) (m₁ := s₂.mem) (c' := cnts u₁) hu' wh.self_eq
      fun u' hlt hne => hoth (2 * u') (by omega) (by omega)]
    rcases eq_or_ne u u₁ with rfl | hne
    · rw [Function.update_self]
    · exact (hc0 u hu₂ hne).trans (Function.update_of_ne hne _ _).symm
  have ha := ham hc₂
  have hrf : rootForestPot fe s₂.mem = 100 * rootPoolPot (rootPoolEnv fe) cnts s.mem +
      2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s.mem u := by
    rw [rootForestPot, ← rootPoolPot_congr_cnts (e := rootPoolEnv fe) hc₂,
      show rootPoolPot (rootPoolEnv fe) cnts s₂.mem = _ from wh.pot_eq cnts,
      show ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₂.mem u =
        ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s.mem u from
          Finset.sum_congr rfl fun u hu₀ => hins_eq u (Finset.mem_range.mp hu₀)]
  rw [memoryCost_bind', memoryCost_writeRootHdrGenProg, hws']
  dsimp only [fe] at ha hrf ⊢
  rw [hrf] at ha
  omega

private theorem p3a_fin_spec {c1Ext incMode : ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (rd : P3AncFinReady h w base u₁ c1Ext incMode cnts vs s)
    (hcnt_s : cnts u₁ = readRootCount (canonicalTreeLayout h w base).fe s.mem u₁ +
      if opMode = 1 then 1 else 0) :
    let fe := (canonicalTreeLayout h w base).fe
    let a : P3AncFinArgs := ⟨fe, u₁, c1Ext, incMode, opMode⟩
    P3AncFinPre w a s ∧
    Memory.FramedTriple w s (p3aFinProg a) (22 + 2362 * (canonicalSchedule h).tableCap 1)
      (p3af_sreg h w base) fun _ t => P3AncFinPost h w base u₁ cnts vs s t ∧
        ((∀ u < 2 * fe.numRoots, u ≠ u₁ → cnts u = rootCountsOf fe s.mem u) →
          memoryCost (p3aFinProg a) s + rootForestPot fe t.mem ≤
            (100 * rootPoolPot (rootPoolEnv fe) cnts s.mem +
              2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s.mem u) +
            12 + 2500 * c1Ext) := by
  intro fe a
  obtain ⟨hv, h2nr', hu', _⟩ := p3a_fin_env (fe := fe) rd rfl
  have h2u : 2 * u₁ < 2 * fe.numRoots := by omega
  have hr_raw := readRootHdr_framedTriple hv h2u
  obtain ⟨_, hmc_r, _, _⟩ := framedTriple_iff_realization.mp hr_raw
  obtain ⟨rc, s₁, hrr, hrs, hr_ft, _, hrce, hs₁e⟩ := hr_raw.exists_eq
  have hrc : rc = readRootCount fe s.mem u₁ := hrce
  dsimp only [P3AncFinPre, p3aFinProg, a]
  rw [hrr, hrs, hrc, hs₁e]
  by_cases hop : opMode = 1
  · rw [ite_eq_left hop] at hcnt_s
    obtain ⟨hfw, hwp, htp, hft⟩ := p3a_fin_inc rd hcnt_s.symm
    refine ⟨⟨show 2 < 2 ^ w by omega, h2u.trans h2nr', ⟨layoutTotalBits h, V, hv, h2u⟩,
        fun _ => ⟨hfw, hwp, htp⟩, fun hx => (hx hop).elim⟩, ?_⟩
    refine (hr_ft.call_eq (c₂ := 4 + (2362 * (canonicalSchedule h).tableCap 1 + 16))
      (Set.empty_subset _) ?_).mono (by omega) fun _ _ => id
    rw [hrc, hs₁e, ite_eq_left hop]
    refine hft.mono le_rfl fun _ t ⟨hp, ham⟩ => ⟨hp, fun hc0 => ?_⟩
    have ha := ham hc0
    rw [memoryCost_bind', hrr, hrs, hrc, hs₁e, ite_eq_left hop]
    dsimp only [fe] at ha hmc_r ⊢
    omega
  · rw [ite_eq_right hop, Nat.add_zero] at hcnt_s
    obtain ⟨htp, ht_raw⟩ := p3a_finTail_spec rd hcnt_s.symm
    have hcn : readRootCount fe s.mem u₁ = cnts u₁ := hcnt_s.symm
    refine ⟨⟨show 2 < 2 ^ w by omega, h2u.trans h2nr', ⟨layoutTotalBits h, V, hv, h2u⟩,
        fun hx => (hop hx).elim, fun _ => by rwa [hcn]⟩, ?_⟩
    refine (hr_ft.call_eq (c₂ := 2362 * (canonicalSchedule h).tableCap 1 + 16)
      (Set.empty_subset _) ?_).mono (by omega) fun _ _ => id
    rw [hrc, hs₁e, ite_eq_right hop, hcn]
    refine ht_raw.mono le_rfl fun _ t ⟨hp, ham⟩ => ⟨hp, fun hc0 => ?_⟩
    have hc₁ (u : ℕ) (hu₂ : u < 2 * fe.numRoots) : cnts u = rootCountsOf fe s.mem u :=
      (eq_or_ne u u₁).elim (fun he => by
        subst u
        rw [rootCountsOf, ite_eq_left hu', hcn]) (hc0 u hu₂)
    have ha := ham hc₁
    have hrf : rootForestPot fe s.mem = 100 * rootPoolPot (rootPoolEnv fe) cnts s.mem +
        2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s.mem u := by
      rw [rootForestPot, ← rootPoolPot_congr_cnts (e := rootPoolEnv fe) hc₁]
    rw [memoryCost_bind', hrr, hrs, hrc, hs₁e, ite_eq_right hop, hcn]
    dsimp only [fe] at ha hrf hmc_r ⊢
    rw [hrf] at ha
    omega

private theorem p3a_loopAndFin_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {out : Pass3PrepRootExtOut} {s₁ : Memory.State}
    (hlp_p : Pass3AncLoopPre w ((⟨p3af_arg h w base ℓ₀ u₁ len extLen opMode,
      (canonicalSchedule h).idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩, 0), len) s₁)
    (hlp_raw : Memory.FramedTriple w s₁
      (pass3AncLoopProg ((⟨p3af_arg h w base ℓ₀ u₁ len extLen opMode,
        (canonicalSchedule h).idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩, 0), len))
      (12 * len + (2386 + pass3AncWalkCost (canonicalSchedule h) ℓ₀) * extLen)
      (subtreeStepModSet h w base)
      (fun _ t => Pass3AncLoopPost h w base ℓ₀ u₁ len extLen hℓ₀ u₀ seeds xk Uext valOf
        cnts rawVals wl₀ s₀ out t))
    (hmc_pre :
      let arg := p3af_arg h w base ℓ₀ u₁ len extLen opMode
      let env : Pass3AncLoopEnv :=
        ⟨arg, (canonicalSchedule h).idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩
      memoryCost (pass3AncGenProg arg) s₀ ≤
        (290 * extLen + 2) + 48 + memoryCost (p3aLoopAndFinProg (env, out.c1Ext)) s₁) :
    let P := canonicalSchedule h
    let env : Pass3AncLoopEnv :=
      ⟨p3af_arg h w base ℓ₀ u₁ len extLen opMode, P.idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩
    P3AncLoopAndFinPre w (env, out.c1Ext) s₁ ∧
    Memory.FramedTriple w s₁ (p3aLoopAndFinProg (env, out.c1Ext))
      (12 * len + (2386 + pass3AncWalkCost P ℓ₀) * extLen + (22 + 2362 * P.tableCap 1))
      (subtreeStepModSet h w base) fun _ t => Pass3AncPost h w base ℓ₀ u₁ len extLen opMode hℓ₀ u₀
        seeds xk Uext valOf cnts rawVals tbl₀ wl₀ s₀ t := by
  intro P env
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨_, hmc_lp, _, _⟩ := framedTriple_iff_realization.mp hlp_raw
  obtain ⟨_, s₂, _, hst_lp, hlp_ft, _, hlp⟩ := hlp_raw.exists_eq
  obtain ⟨vs, hrep₂, hsib, hrs⟩ := hlp.root
  obtain ⟨hq₂, hvu₂, hinj₂, hmap₂⟩ := p3a_root_final_props ctx hrs
  obtain ⟨hdone, hfree⟩ := hrs
  have rd : P3AncFinReady h w base u₁ out.c1Ext out.incMode cnts vs s₂ :=
    ⟨ctx.univ_le, ctx.val_le, ctx.frontier_le.trans_eq hlp.fr.symm, hlp.wf, ctx.root_lt, hrep₂,
      hq₂, hinj₂, hvu₂,
      fun u hu hne i hi => lt_of_eq_of_lt (hsib u hu hne i hi) (ctx.vals_oth u hu hne i hi), by
        dsimp only
        rw [(hlp.hdr_eq u₁ ctx.root_lt).2, ← hmap₂]
        exact hlp.mode⟩
  obtain ⟨hfp, hf_raw⟩ := p3a_fin_spec (opMode := opMode) rd
    (by rw [ctx.cnt_u, (hlp.hdr_eq u₁ ctx.root_lt).1])
  have hst' : (Memory.spec 0).clientState s₁ (pass3AncLoopProg ((env, 0), env.a.len)) = s₂ := hst_lp
  refine ⟨⟨hlp_p, by rwa [hst']⟩, ?_⟩
  dsimp only [p3aLoopAndFinProg]
  refine hlp_ft.call_eq subset_rfl
    ((hf_raw.frame_mono Set.subset_union_right).mono le_rfl fun _ t ⟨hp, ham⟩ => ?_)
  obtain ⟨hmod_t, hpot_t, hinn_t, hwt_t⟩ := pass3Anc_frame_fin ctx hlp hp.wf hp.mod
  have hc_tc : cnts u₁ ≤ P.tableCap 1 :=
    (hrep₂.root_bounds u₁ (lt_rootPoolEnv_numRoots ctx.root_lt)).1
  refine ⟨hp.fr.trans hlp.fr, hp.wf, hmod_t, hpot_t, hc_tc, hp.cnt_eq, hp.ins_le,
    fun u hu hne => (hp.hdr_oth u hu hne).1.trans (hlp.hdr_eq u hu).1,
    fun u hu hne => (hp.hdr_oth u hu hne).2.trans (hlp.hdr_eq u hu).2,
    fun s hs => lt_of_eq_of_lt (hp.kq s hs).2 (hq₂ s hs),
    fun a ha b hb he => hinj₂ a ha b hb ((hp.kq a ha).1.symm.trans (he.trans (hp.kq b hb).1)),
    hp.slice, ⟨vs, hp.pool, hsib, fun i hi hj => ?_, fun s hs hno => ?_, hp.tbl⟩,
    fun j h2 hlt => p3a_build_inner_tbl ctx h2 hlt (hinn_t j h2 hlt), hwt_t, fun hc0 => ?_⟩
  · obtain ⟨dk, dq, dv⟩ := hdone i hi i.isLt hj
    obtain ⟨ek, eq'⟩ :=
      hp.kq _ (pass3Anc_root_slot_lt ctx ((orderedRank_lt_card hi).trans_eq ctx.uext_card) hj)
    exact ⟨ek.trans dk, eq'.trans dq, dv⟩
  · have hsc : s < cnts u₁ := hs.trans_le ((Nat.le_add_right _ _).trans_eq ctx.cnt_u.symm)
    obtain ⟨fk, fq, fv⟩ := hfree s hsc fun i hi _ =>
      hno _ ((orderedRank_lt_card hi).trans_eq ctx.uext_card)
    obtain ⟨ek, eq'⟩ := hp.kq s hsc
    exact ⟨ek.trans fk, eq'.trans fq, fv⟩
  · have ha := ham fun u hu₂ hne => (hc0 u hu₂ hne).trans
      (p3a_rootCountsOf_congr fun hlt => (hlp.hdr_eq u hlt).1.symm)
    have hsum : ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₂.mem u =
        ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₀.mem u :=
      Finset.sum_congr rfl fun u hu => (hlp.hdr_eq u (Finset.mem_range.mp hu)).2
    have hmc_lf : memoryCost (p3aLoopAndFinProg (env, out.c1Ext)) s₁ =
        memoryCost (pass3AncLoopProg ((env, 0), len)) s₁ +
          memoryCost (p3aFinProg ⟨fe, u₁, out.c1Ext, out.incMode, opMode⟩) s₂ := by
      dsimp only [p3aLoopAndFinProg]
      rewrite [memoryCost_bind', hst']
      rfl
    have hmul : 290 * extLen + (2386 + pass3AncWalkCost P ℓ₀) * extLen + 2500 * extLen =
        (5176 + pass3AncWalkCost P ℓ₀) * extLen := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have hc1_le := hlp.c1_le
    dsimp only [pass3AncAmortCost, p3af_arg, env, P, fe] at hmc_pre hmc_lf hmc_lp ha hmul hsum ⊢
    rw [hlp.poolPot_eq cnts, hsum] at ha
    omega

/-- Paired safety and `Memory.FramedTriple` specification for `pass3AncGenProg` at
`2 ≤ ℓ₀ ≤ depth` under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`, with worst-case cost
`pass3AncCost P ℓ₀ len extLen` and guarded amortized cost `pass3AncAmortCost P ℓ₀ len extLen`. -/
theorem pass3Anc_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3AncArgs :=
      ⟨tl.fe, stepWaitCtxOf tl, sub3ParamsOf tl, tl.dl.payloadBaseOff, tl.sp.memBits,
        tl.wl.workSubtreeItemsOff, tl.wl.workRootOverflowSlotsOff, ℓ₀, u₁, len, extLen, opMode⟩
    Pass3AncPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3AncGenProg arg) (pass3AncCost P ℓ₀ len extLen)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => Pass3AncPost h w base ℓ₀ u₁ len extLen opMode hℓ₀ u₀ seeds xk Uext valOf
        cnts rawVals tbl₀ wl₀ s₀ t := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h ctx.univ_le
  have hfit2 : Fits w 2 := lt_of_le_of_lt hctx.two_le_w Nat.lt_two_pow_self
  have hext_le : extLen ≤ workMaxSubtreeItems P := ctx.uext_card.symm.le.trans
    (((Finset.card_le_univ Uext).trans_eq (Fintype.card_fin len)).trans ctx.len_le)
  obtain ⟨hpp_p, hpp_raw⟩ := pass3PrepRootExt_spec ctx.univ_le ctx.val_le ctx.frontier_le ctx.wf
    ctx.root_lt hext_le ctx.root_ins_le ctx.root_slice fun r hr hj hho =>
      (ctx.ext_root r hr hj).elim (fun ⟨_, _, hid⟩ => lt_of_eq_of_lt hid (readBitsAt_lt _ _ _ _ _))
        (fun ⟨_, _, hnh⟩ => (hnh hho).elim)
  obtain ⟨_, hmc_p, _, _⟩ := framedTriple_iff_realization.mp hpp_raw
  obtain ⟨out, s₁, hpr, hps, hpp_ft, _, hpp⟩ := hpp_raw.exists_eq
  let pa : Pass3PrepRootExtArgs :=
    ⟨arg.fe, arg.extTabBitOff, arg.sw.de.descFieldBits, arg.rootU1, arg.extLen⟩
  have hpr' : (Memory.spec 0).clientResult s₀ (pass3PrepRootExtGenProg pa) = out := hpr
  have hps' : (Memory.spec 0).clientState s₀ (pass3PrepRootExtGenProg pa) = s₁ := hps
  have hmc_p' : memoryCost (pass3PrepRootExtGenProg pa) s₀ ≤ 290 * extLen + 2 := hmc_p
  obtain ⟨hsd₁, hlp_p, hlp_raw⟩ := pass3AncLoop_spec ctx hpp
  let loc : LevelDescLoc := ⟨arg.sw.de.sc.streamBase, arg.sw.de.descBaseOff,
    arg.sw.de.descFieldBits, arg.sw.de.sc.w, arg.lvl0⟩
  obtain ⟨hdp, hd_raw⟩ := readDescCbbCap_spec (w := w) (loc := loc) rfl hctx.fb_le_w hsd₁.descRep
    hctx.desc_le_fbo hctx.fit_fbo
    (canonical_forest_frontier (ctx.frontier_le.trans_eq hpp.frontier_eq.symm)) hℓ₀
  obtain ⟨_, hmc_d, _, _⟩ := framedTriple_iff_realization.mp hd_raw
  obtain ⟨d0, s₂, hdr, hds, hd_ft, _, hd0e, hs₂e⟩ := hd_raw.exists_eq
  dsimp only [pa, loc] at hpr' hps' hmc_p' hdr hds hmc_d
  have hqb : d0.idBits >>> 2 = P.idBits ℓ₀ / 4 := by
    rw [hd0e]
    dsimp only [loc, arg]
    rw [ite_eq_left (Nat.one_le_of_lt h2₀)]
    exact Nat.shiftRight_eq_div_pow _ _
  have hlt_eq (hlt : arg.fe.valBits < arg.memBits) : arg.fe.valBits = valLowBitsOf h :=
    (Nat.min_eq_left hlt.le).symm
  have hge_eq (hge : ¬ arg.fe.valBits < arg.memBits) : arg.memBits = valLowBitsOf h :=
    (Nat.min_eq_right (Nat.le_of_not_lt hge)).symm
  have hmc_pre : memoryCost (pass3AncGenProg arg) s₀ ≤ (290 * extLen + 2) + 48 +
      memoryCost (p3aLoopAndFinProg
        (⟨arg, P.idBits ℓ₀ / 4, valLowBitsOf h, out.incMode⟩, out.c1Ext)) s₁ := by
    dsimp only [pass3AncGenProg]
    rw [memoryCost_bind', hpr', hps', memoryCost_bind', hdr, hds, hs₂e, pure_bind, hqb]
    by_cases hlt : arg.fe.valBits < arg.memBits
    · rw [ite_eq_left hlt, hlt_eq hlt]
      omega
    · rw [ite_eq_right hlt, hge_eq hlt]
      omega
  obtain ⟨hlf_p, hlf_ft⟩ := p3a_loopAndFin_spec ctx hlp_p hlp_raw hmc_pre
  refine ⟨?_, ?_⟩
  · dsimp only [Pass3AncPre]
    rw [hpr', hps', hdr, hds, hs₂e, hqb]
    exact ⟨hfit2, hpp_p, hdp, fun hlt => by rwa [hlt_eq hlt], fun hge => by rwa [hge_eq hge]⟩
  · dsimp only [pass3AncGenProg]
    refine (hpp_ft.call_eq (c₂ := 48 + (12 * len + (2386 + pass3AncWalkCost P ℓ₀) * extLen +
      (22 + 2362 * P.tableCap 1))) Set.subset_union_right ?_).mono ?_ (fun _ _ => id)
    · refine hd_ft.call_eq (Set.empty_subset _) ?_
      rw [hs₂e, pure_bind, hqb]
      by_cases hlt : arg.fe.valBits < arg.memBits
      · rwa [ite_eq_left hlt, hlt_eq hlt]
      · rwa [ite_eq_right hlt, hge_eq hlt]
    · dsimp only [pass3AncCost, P]
      rw [Nat.add_mul, Nat.add_mul]
      omega

end Assembly

/-! ## Section 5: Closed Unconditional Non-Vacuity Witness (`U = V = 2 ^ w`, `ℓ₀ = 3`) -/

section Witness

private noncomputable abbrev p3a_wit_tup {L : ℕ}
    (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
    (h3d : 3 ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (x : Fin (canonicalSchedule h).paddedUniv) : ItemTuple :=
  let P := canonicalSchedule h
  let c2 := seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_lt h3d) x
  ⟨c2.id.val, packSlotCode (P.idBits 3 / 4) (P.depth + 1) 0 0, c2.quot.val, c2.node.val, 0, 0⟩

private structure P3AncWitBase {L : ℕ}
    (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
    (h3d : 3 ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (x : Fin (canonicalSchedule h).paddedUniv) (s : Memory.State) : Prop where
  fr : 0 + totalSpaceWords h (2 * L) ≤ s.frontier
  wf : Memory.WellFormed (2 * L) s
  ready : SeedsAndDescReady h (2 * L) 0 seeds s.mem
  node3 : seeds.nodeAt 3 h3d x = ⟨0, (canonicalSchedule h).numNodes_pos 3⟩
  wait2 :
    let P := canonicalSchedule h
    let u₂ := P.ancestorAt (by decide : 2 ≤ 3) ⟨0, P.numNodes_pos 3⟩
    WaitingListRep (nodeWaitEnv P (2 * L) (canonicalTreeLayout h (2 * L) 0).mm.streamBase 2 u₂.val)
      (WaitingList.empty (P.idBits 2) (P.idBits 1) (P.waitCap 2)) s.mem
  meta2 :
    let P := canonicalSchedule h
    let u₂ := P.ancestorAt (by decide : 2 ≤ 3) ⟨0, P.numNodes_pos 3⟩
    InnerTableMetaRep
      (nodeInnerTableEnv h (2 * L) (canonicalTreeLayout h (2 * L) 0).mm.streamBase 2 u₂.val)
      (StorageTableMeta.empty (P.idBits 2) (P.tableCap 2)) s.mem

private theorem p3a_wit_mk_base {L : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    (h3d : 3 ≤ (canonicalSchedule h).depth) {s₀ : Memory.State}
    (hfr₀ : 0 + totalSpaceWords h (2 * L) ≤ s₀.frontier) (hwf₀ : Memory.WellFormed (2 * L) s₀)
    (hdesc₀ : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h (2 * L) 0).mm.streamBase
      (canonicalTreeLayout h (2 * L) 0).dfs.descBaseOff
      (canonicalTreeLayout h (2 * L) 0).dfs.descFieldBits (2 * L)
      (canonicalSchedule h).cap s₀.mem) :
    ∃ seeds x s, P3AncWitBase h h3d seeds x s := by
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have h2d : 2 < P.depth := h3d
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := s₀) hwf₀
    ((Nat.le_add_right _ _).trans ((canonical_streamBase_add_eq h).trans_le hfr₀))
  obtain ⟨_, s₁, _, hs₁, _, _, hfr₁, hwf₁, hcl₁⟩ := hinit.exists_eq
  have hdesc₁ := hdesc₀.congr (mem' := s₁.mem) fun _ _ _ => readBitsAt_congr_ge fun a ha => by
    rw [← (clientState_width w _ s₀).trans hs₁]
    exact hinit.mem_eq_of_frontier_eq hinit.post.1 a fun hS =>
      Nat.not_le.mpr (show a < tl.mm.streamBase from hS.2) ha
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s₁.mem
  let u₀ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
  let u₂ := P.ancestorAt (by decide : 2 ≤ 3) u₀
  let x := (seeds.levelCoordEquiv 3 (by decide) h3d).symm
    ⟨u₀, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.quotUniv_pos 3⟩⟩
  have hfr₁' : 0 + totalSpaceWords h w ≤ s₁.frontier := hfr₀.trans_eq hfr₁.symm
  have hfr₁f := canonical_forest_frontier hfr₁'
  have hsw := canonical_swar_width_bounds (w := w) h le_rfl (by decide : 2 ≤ 2) h2d.le
  obtain ⟨_, _, hwbd⟩ := buildNodeWaitEnv_raw_spec le_rfl hfr₁f hdesc₁ le_rfl h2d.le u₂
  have hip : 1 ≤ P.idBits 1 := (P.branchBits_pos 1 (by omega)).trans
    ((Nat.le_add_right _ _).trans (P.idBits_step_le 1 le_rfl (by omega)))
  obtain ⟨_, s₂, _, _, _, hm₂, ⟨hfr₂, hwl₂, hout₂⟩, hwf₂⟩ :=
    ((waitClear_framedTriple (w := w) (e := nodeWaitEnv P w tl.mm.streamBase 2 u₂.val) rfl hwf₁
      (Nat.le_pow_clog Nat.one_lt_two (P.waitCap 2 + 1)) hip hsw.wait_cnt_le_w
      hsw.two_wait_keys_le_w hsw.wait_vals_le_w (hwbd.trans hctx.wth_lt_fbo) hfr₁f).wellFormed
      hwf₁).exists_eq
  obtain ⟨hwe_lo, hwe_hi⟩ := waitSlice_bounds_canonical P w tl.mm.streamBase 2 le_rfl h2d.le u₂
  have hsd₂ := ready_of_scratch_stream_mod (seeds := seeds) ⟨hcl₁, hdesc₁, rfl⟩
    ((Nat.le_add_right _ _).trans hfr₁f) (hm₂.mono Set.subset_union_right) fun _ _ hhi =>
      hout₂ _ _ (.inl (hhi.trans ((coreStreamCut_mono h (by decide : 5 ≤ 6)).trans hwe_lo)))
  have hfr₂f := hfr₁f.trans_eq hfr₂.symm
  obtain ⟨_, _, hmbd, _⟩ := buildNodeInnerEnv_raw_spec le_rfl le_rfl hfr₂f hsd₂.descRep
    le_rfl h2d u₂
  have hcap_le : P.tableCap 2 ≤ 2 ^ (P.idBits 2 + 4) :=
    ((P.tableCap_le_nLow le_rfl h2d.le).trans (P.nLow_le (by decide) h2d.le).2).trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ 4))
  obtain ⟨_, s₃, _, _, _, hm₃, ⟨hfr₃, hmt₃, hout₃⟩, hwf₃⟩ :=
    ((innerClearMeta_framedTriple (w := w) (e := nodeInnerTableEnv h w tl.mm.streamBase 2 u₂.val)
      rfl hwf₂ hcap_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.two_pos (Nat.succ_pos _))).trans
        hsw.two_table_keys_le_w)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))).trans
        hsw.two_table_keys_le_w)
      (((Nat.le_add_right _ _).trans_lt hmbd).trans hctx.wth_lt_fbo) hfr₂f).wellFormed
      hwf₂).exists_eq
  have hme_lo := (innerMeta_bounds h w tl.mm.streamBase le_rfl h2d u₂).1
  refine ⟨seeds, x, s₃, hfr₁'.trans_eq (hfr₃.trans hfr₂).symm, hwf₃,
    ready_of_scratch_stream_mod hsd₂ ((Nat.le_add_right _ _).trans hfr₂f)
      (hm₃.mono Set.subset_union_right) (fun _ _ hhi => hout₃ _ _
        (.inl (hhi.trans ((coreStreamCut_mono h (by decide : 5 ≤ 7)).trans hme_lo)))), ?_,
    hwl₂.congr fun _ _ _ hhi => hout₃ _ _ (.inl (hhi.trans (hwe_hi.trans hme_lo))), hmt₃⟩
  rw [← seeds.levelCoordEquiv_node (by decide) h3d]
  dsimp only [x]
  rw [Equiv.apply_symm_apply]

private theorem p3a_wit_base_congr {L hi : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s s' : Memory.State}
    (hb : P3AncWitBase h h3d seeds x s) (hfr : s'.frontier = s.frontier)
    (hwf : Memory.WellFormed (2 * L) s')
    (hmod : Memory.Modifies (Set.Ico (canonicalTreeLayout h (2 * L) 0).mm.streamBase hi) s s')
    (hpre : ∀ o wd, o + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h (2 * L) 0).mm.streamBase o wd (2 * L) s'.mem =
        readBitsAt (canonicalTreeLayout h (2 * L) 0).mm.streamBase o wd (2 * L) s.mem) :
    P3AncWitBase h h3d seeds x s' := by
  let P := canonicalSchedule h
  let u₂ := P.ancestorAt (by decide : 2 ≤ 3) ⟨0, P.numNodes_pos 3⟩
  have hfrf := canonical_forest_frontier hb.fr
  obtain ⟨_, _, hwbd⟩ := buildNodeWaitEnv_raw_spec le_rfl hfrf hb.ready.descRep le_rfl
    (Nat.le_of_lt h3d) u₂
  obtain ⟨_, _, hmbd, _⟩ := buildNodeInnerEnv_raw_spec le_rfl le_rfl hfrf hb.ready.descRep
    le_rfl h3d u₂
  exact ⟨hb.fr.trans_eq hfr.symm, hwf,
    ready_of_scratch_stream_mod hb.ready ((Nat.le_add_right _ _).trans hfrf)
      (hmod.mono Set.subset_union_right)
      (fun _ _ hhi => hpre _ _ (hhi.trans (coreStreamCut_mono h (by decide : 5 ≤ 11)))),
    hb.node3, hb.wait2.congr fun _ _ _ hhi => hpre _ _ (hhi.trans hwbd.le),
    hb.meta2.congr le_rfl rfl rfl (hpre _ _ hmbd.le)⟩

private theorem p3a_wit_item0_end {L : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    (hwm : 1 ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    itemDoneBitOff (canonicalItemBuf h (2 * L) 0) 0 ≤ workBucketCntOffOf (canonicalSchedule h) := by
  have hw := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf _ hwm
  dsimp only [itemDoneBitOff, canonicalItemBuf] at hw ⊢
  omega

private theorem p3a_wit_keep_pre {L hi : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s s' : Memory.State}
    (hb : P3AncWitBase h h3d seeds x s)
    (hit : readItemTuple (canonicalItemBuf h (2 * L) 0) s.mem 0 = p3a_wit_tup h h3d seeds x)
    (hext : readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s.mem 0 = ⟨1, 0, 0, 0⟩)
    (hfr : s'.frontier = s.frontier) (hwf : Memory.WellFormed (2 * L) s')
    (hmod : Memory.Modifies (Set.Ico (canonicalTreeLayout h (2 * L) 0).mm.streamBase hi) s s')
    (hbf : ∀ o wd, o + wd ≤ forestBitOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h (2 * L) 0).mm.streamBase o wd (2 * L) s'.mem =
        readBitsAt (canonicalTreeLayout h (2 * L) 0).mm.streamBase o wd (2 * L) s.mem) :
    P3AncWitBase h h3d seeds x s' ∧
    readItemTuple (canonicalItemBuf h (2 * L) 0) s'.mem 0 = p3a_wit_tup h h3d seeds x ∧
    readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s'.mem 0 = ⟨1, 0, 0, 0⟩ := by
  have hctx := canonical_preForest_ctx (w := 2 * L) h le_rfl
  exact ⟨p3a_wit_base_congr hb hfr hwf hmod
      (fun _ _ hhi => hbf _ _ (hhi.trans (coreStreamCut_mono h (by decide : 11 ≤ 23)))),
    (readItemTuple_congr fun _ _ _ hhi => hbf _ _
      (hhi.trans ((p3a_wit_item0_end hctx.wm_pos).trans hctx.bc_le_fbo))).trans hit,
    (SubtreePrePass.readExtEntry_congr fun _ _ _ hhi => hbf _ _
      (hhi.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hctx.wm_pos) _).trans
        (canonical_extTab_end_le_forest h)))).trans hext⟩

private theorem p3a_wit_mk_ready {L : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s₃ : Memory.State}
    (hb₃ : P3AncWitBase h h3d seeds x s₃) :
    let w := 2 * L
    let fe := (canonicalTreeLayout h w 0).fe
    ∃ s₆ vals₆, P3AncWitBase h h3d seeds x s₆ ∧
      readItemTuple (canonicalItemBuf h w 0) s₆.mem 0 = p3a_wit_tup h h3d seeds x ∧
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 0 0) s₆.mem 0 = ⟨1, 0, 0, 0⟩ ∧
      RootForestCoreRep h fe vals₆ s₆.mem ∧
      (∀ u < fe.numRoots, readRootCount fe s₆.mem u = 0) ∧ readRootInsCount fe s₆.mem 0 = 0 := by
  intro w fe
  let P := canonicalSchedule h
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hfr₃f := canonical_forest_frontier hb₃.fr
  have ⟨_, _, hfb_w, _, hbd, _, _⟩ := hctx.itemBuf_valid (cap := 1) hfr₃f hctx.wm_pos
  obtain ⟨hid_lt, hq_lt, hn_lt⟩ := canonical_coord_lt_descFieldBits h (by decide)
    (Nat.le_of_lt h3d) (seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_lt h3d) x)
  have hcode_lt := canonical_packSlotCode_lt h (by decide) h3d
    (canonical_slotCode_parts_lt_shiftBits h (by decide) h3d).depth_succ_lt
    (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨_, s₄, _, _, _, hm₄, _, hfr₄, hwf₄, hit₄, hout₄⟩ :=
    (writeItemTupleGenProg_framedTriple (w := w) (e := canonicalItemBuf h w 0) (idx := 0)
      (t := p3a_wit_tup h h3d seeds x) rfl hfb_w rfl hbd hb₃.wf hfr₃f
      ⟨hid_lt, hcode_lt, hq_lt, hn_lt, Nat.two_pow_pos _, Nat.two_pow_pos _⟩).exists_eq
  have hb₄ := p3a_wit_base_congr hb₃ hfr₄ hwf₄ hm₄ fun _ _ hhi => hout₄ _ _
    (.inl (hhi.trans ((coreStreamCut_mono h (by decide : 11 ≤ 16)).trans (Nat.le_add_right _ _))))
  obtain ⟨_, hwe_raw⟩ := SubtreePrePass.writeExtEntry_canonical_spec (w := w) (base := 0) (ℓ₀ := 0)
    (rootU1 := 0) (subRoot := 0) (idx := 0) le_rfl (canonical_forest_frontier hb₄.fr) hwf₄
    hctx.wm_pos ⟨1, 0, 0, 0⟩ (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hctx.fb_pos))
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨_, s₅, _, _, _, hm₅, hp₅⟩ := hwe_raw.exists_eq
  have hb₅ := p3a_wit_base_congr hb₄ hp₅.frontier_eq hp₅.wf hm₅ fun _ _ hhi => hp₅.outside_eq _ _
    (.inl (hhi.trans ((coreStreamCut_mono h (by decide : 11 ≤ 21)).trans (Nat.le_add_right _ _))))
  have hit₅ := (readItemTuple_congr fun _ _ _ hhi => hp₅.outside_eq _ _ (.inl (hhi.trans
    ((p3a_wit_item0_end hctx.wm_pos).trans ((coreStreamCut_mono h (by decide : 17 ≤ 21)).trans
      (Nat.le_add_right _ _)))))).trans hit₄
  have hv₅ : RootForestEnvValid w (layoutTotalBits h) (2 ^ w) fe s₅ :=
    canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hb₅.fr
  obtain ⟨_, s₆, _, _, _, hm₆, hwf₆, hfr₆, hpot₆, hrep₆, hout₆⟩ :=
    (rootInitAllGenProg_framedTriple hv₅ hb₅.wf rfl).exists_eq
  have ⟨vals₆, hcore, _⟩ := hrep₆
  obtain ⟨hb₆, hit₆, hext₆⟩ := p3a_wit_keep_pre hb₅ hit₅ hp₅.read_eq hfr₆ hwf₆ hm₆
    fun _ _ hhi => hout₆ _ _ (.inl hhi)
  have hcnt0 (u : ℕ) (hu : u < fe.numRoots) : readRootCount fe s₆.mem u = 0 := by
    rw [hrep₆.count_eq_card_dom ⟨u, hu⟩, StorageTable.dom_empty, Finset.card_empty]
  have hpot' : 100 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s₆.mem) s₆.mem +
      2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₆.mem u = 0 := hpot₆
  exact ⟨s₆, vals₆, hb₆, hit₆, hext₆, hcore, hcnt0, Finset.sum_eq_zero_iff.mp
    (show ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₆.mem u = 0 by omega) 0
    (Finset.mem_range.mpr (P.numNodes_pos 1))⟩

private theorem p3a_wit_wait_empty {L extLen : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s : Memory.State}
    (hb : P3AncWitBase h h3d seeds x s) (hext : extLen ≤ 1)
    (j : ℕ) (h2 : 2 ≤ j) (hlt : j < 3) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0
    WaitingListRep (nodeWaitEnv P (2 * L) (canonicalTreeLayout h (2 * L) 0).mm.streamBase j
      (P.ancestorAt hlt.le ⟨0, P.numNodes_pos 3⟩).val)
      (WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)) s.mem ∧
    (WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)).entries.length +
      ((Finset.range extLen).filter fun r => (readExtEntry dec s.mem r).jExt < j).card ≤
        P.waitCap j ∧
    ∀ k, k ∉ (WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)).dom := by
  obtain rfl : j = 2 := by omega
  dsimp only
  have hnil := (WaitingList.entries_eq_nil_iff_dom_empty
    (WaitingList.empty ((canonicalSchedule h).idBits 2) ((canonicalSchedule h).idBits (2 - 1))
      ((canonicalSchedule h).waitCap 2))).mpr WaitingList.dom_empty
  have hcf : ((Finset.range extLen).filter fun r =>
      (readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s.mem r).jExt < 2).card ≤ 1 :=
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range extLen)).trans hext
  refine ⟨hb.wait2, ?_, fun k hk => ?_⟩
  · rw [hnil, List.length_nil, Nat.zero_add]
    exact hcf.trans ((delta_pos_of_le_depth h (Nat.le_of_lt h3d)).trans
      (Nat.le_mul_of_pos_left _ Nat.two_pos))
  · rw [WaitingList.dom_empty] at hk
    exact Finset.notMem_empty k hk

private theorem p3a_wit_ctx1_of {L : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s₇ : Memory.State}
    {cnts₇ : ℕ → ℕ} {vals₆ : ℕ → ℕ → ℕ} (hb₇ : P3AncWitBase h h3d seeds x s₇)
    (hit₇ : readItemTuple (canonicalItemBuf h (2 * L) 0) s₇.mem 0 = p3a_wit_tup h h3d seeds x)
    (hext₇ : readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s₇.mem 0 = ⟨1, 0, 0, 0⟩)
    (hrep₇ : RootPoolRep (2 ^ (2 * L)) (rootPoolEnv (canonicalTreeLayout h (2 * L) 0).fe) cnts₇
      (Function.update vals₆ 0 (Function.update (vals₆ 0) 0 0)) s₇.mem)
    (hcnt7 : cnts₇ 0 = 1) (hc7 : readRootCount (canonicalTreeLayout h (2 * L) 0).fe s₇.mem 0 = 0)
    (hi7 : readRootInsCount (canonicalTreeLayout h (2 * L) 0).fe s₇.mem 0 = 0)
    (hsl7 : ValidRootSlice (canonicalSchedule h)
      (readRootInsCount (canonicalTreeLayout h (2 * L) 0).fe s₇.mem 0)
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h (2 * L) 0).fe 0)
        (canonicalTreeLayout h (2 * L) 0).fe.nSlice s₇.mem)
      (rootMapOf (canonicalTreeLayout h (2 * L) 0).fe s₇.mem 0)) :
    Pass3AncCtx h (2 * L) 0 3 0 1 1 1 (by decide) h3d ⟨0, (canonicalSchedule h).numNodes_pos 3⟩
      seeds (fun _ => x) {0} (fun _ => ⟨0, Nat.two_pow_pos (2 * L)⟩) cnts₇
      (Function.update vals₆ 0 (Function.update (vals₆ 0) 0 0))
      (fun j _ _ => ⟨StorageTableMeta.empty _ _,
        fun _ => (⟨0, (canonicalSchedule h).quotUniv_pos j⟩, ⟨0, (canonicalSchedule h).val_pos⟩)⟩)
      (fun _ _ _ => WaitingList.empty _ _ _) s₇ := by
  let P := canonicalSchedule h
  have hv₇ := canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hb₇.fr
  have hrk0 (i : Fin 1) : ({0} : Finset (Fin 1)).orderedRank i = 0 :=
    Nat.lt_one_iff.mp ((orderedRank_lt_card
      (Finset.mem_singleton.mpr (Fin.eq_zero i))).trans_eq (Finset.card_singleton 0))
  have he (r : ℕ) (hr : r < 1) :
      readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s₇.mem r = ⟨1, 0, 0, 0⟩ := by
    rwa [Nat.lt_one_iff.mp hr]
  have hno (s : ℕ) (hs : s < readRootCount (canonicalTreeLayout h (2 * L) 0).fe s₇.mem 0) : False :=
    Nat.not_lt_zero s (hs.trans_eq hc7)
  have hbd (u : ℕ) (hu : u < 2 * (canonicalTreeLayout h (2 * L) 0).fe.numRoots) :
      ∀ i < cnts₇ u, Function.update vals₆ 0 (Function.update (vals₆ 0) 0 0) u i < 2 ^ (2 * L) :=
    let ⟨_, _, _, hb⟩ := hrep₇.root_bounds u hu
    hb
  obtain ⟨hsc_p, _, hlc_p⟩ := slotCode_packSlotCode (qB := P.idBits 3 / 4) (ℓ := P.depth + 1)
    (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  refine
    { univ_le := le_rfl, val_le := le_rfl, frontier_le := hb₇.fr, wf := hb₇.wf, ready := hb₇.ready
      root_lt := P.numNodes_pos 1, len_le := (canonical_preForest_ctx (w := 2 * L) h le_rfl).wm_pos
      uext_card := Finset.card_singleton 0
      item_ext_iff := fun i => by
        rw [Fin.eq_zero i, Fin.val_zero, hit₇]
        exact ⟨fun _ => Finset.mem_singleton_self 0, fun _ => hlc_p⟩
      item_ext := fun i _ => by
        dsimp only
        rw [Fin.eq_zero i, Fin.val_zero, hit₇, hrk0 0, Nat.zero_shiftRight]
        dsimp only [p3a_wit_tup]
        rw [seeds.levelCoordEquiv_node (by decide) (Nat.le_of_lt h3d)]
        exact ⟨hb₇.node3, hsc_p, rfl, rfl, rfl, rfl⟩
      ext_range := fun r hr => ⟨(congrArg ExtEntry.jExt (he r hr)).ge,
        lt_of_eq_of_lt (congrArg ExtEntry.jExt (he r hr)) (by decide)⟩
      ext_inj := fun _ h1 _ h2 _ _ => (Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm
      ext_root := fun r hr _ => .inr ⟨rfl, (congrArg ExtEntry.sExt (he r hr)).trans hc7.symm,
        fun hx => absurd ((congrArg ExtEntry.hasOld (he r hr)).symm.trans hx) (by decide)⟩
      ext_root_fresh := fun _ => ⟨0, Nat.zero_lt_one, congrArg ExtEntry.jExt hext₇,
        (congrArg ExtEntry.sExt hext₇).trans hc7.symm⟩
      pool_rep := RootPoolRep.rebound hrep₇ fun u hu i hi => (hbd u hu i hi).trans_le hv₇.pool.hV_vb
      cnt_u := by rw [hcnt7, hc7, ite_eq_left rfl]
      vals_oth := fun u hu _ => hbd u hu, root_ins_le := hi7.le.trans (Nat.zero_le _)
      root_key_inj := fun s hs => (hno s hs).elim, root_slice := hsl7
      root_keep := fun s hs => (hno s hs).elim, root_fresh := fun _ _ _ s hs => (hno s hs).elim
      root_low := fun i _ _ => by
        dsimp only
        rw [hrk0 i, hext₇, Function.update_self, Function.update_self]
      id_inj := fun _ _ _ i₁ _ i₂ _ _ _ => (Fin.eq_zero i₁).trans (Fin.eq_zero i₂).symm
      ext_inner := fun r hr h2 =>
        absurd (h2.trans_eq (congrArg ExtEntry.jExt (he r hr))) (by decide)
      inner_meta := fun j h2 hlt => ?_
      inner_keep := fun _ _ _ sl _ hs =>
        nomatch (congrArg Option.isSome (StorageTableMeta.slots_empty sl)).symm.trans hs
      inner_low := fun i _ h2 => absurd (h2.trans_eq
        (congrArg ExtEntry.jExt (he _ (lt_of_eq_of_lt (hrk0 i) Nat.zero_lt_one)))) (by decide)
      inner_fresh := fun _ _ _ _ _ _ sl _ hx =>
        nomatch (StorageTableMeta.slots_empty sl).symm.trans hx
      wait_init := fun j h2 hlt =>
        let ⟨a, b, c⟩ := p3a_wit_wait_empty hb₇ le_rfl j h2 hlt
        ⟨a, b, fun _ _ _ => c _⟩ }
  obtain rfl : j = 2 := by omega
  exact hb₇.meta2

private theorem p3a_wit_mk_ctx1 {L : ℕ}
    {h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1}
    {h3d : 3 ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {x : Fin (canonicalSchedule h).paddedUniv} {s₆ : Memory.State} {vals₆ : ℕ → ℕ → ℕ}
    (hb₆ : P3AncWitBase h h3d seeds x s₆)
    (hit₆ : readItemTuple (canonicalItemBuf h (2 * L) 0) s₆.mem 0 = p3a_wit_tup h h3d seeds x)
    (hext₆ : readExtEntry (mkCanonicalSlotDecodeCfg h (2 * L) 0 0 0 0) s₆.mem 0 = ⟨1, 0, 0, 0⟩)
    (hcore : RootForestCoreRep h (canonicalTreeLayout h (2 * L) 0).fe vals₆ s₆.mem)
    (hcnt0 : ∀ u < (canonicalTreeLayout h (2 * L) 0).fe.numRoots,
      readRootCount (canonicalTreeLayout h (2 * L) 0).fe s₆.mem u = 0)
    (hins0 : readRootInsCount (canonicalTreeLayout h (2 * L) 0).fe s₆.mem 0 = 0) :
    let w := 2 * L
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let cnts₇ := Function.update (rootCountsOf fe s₆.mem) 0 1
    ∃ s₇, readRootInsCount fe s₇.mem 0 + 1 ≤ 2 * fe.tableCap1 ∧
      (∀ u < 2 * fe.numRoots, u ≠ 0 → cnts₇ u = rootCountsOf fe s₇.mem u) ∧
      Pass3AncCtx h w 0 3 0 1 1 1 (by decide) h3d ⟨0, P.numNodes_pos 3⟩ seeds
        (fun _ => x) {0} (fun _ => ⟨0, Nat.two_pow_pos w⟩) cnts₇
        (Function.update vals₆ 0 (Function.update (vals₆ 0) 0 0))
        (fun j _ _ => ⟨StorageTableMeta.empty _ _,
          fun _ => (⟨0, P.quotUniv_pos j⟩, ⟨0, P.val_pos⟩)⟩)
        (fun _ _ _ => WaitingList.empty _ _ _) s₇ := by
  intro w P fe cnts₇
  have hv₆ := canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hb₆.fr
  have hu0 : 0 < fe.numRoots := P.numNodes_pos 1
  obtain ⟨htc1, hpc1⟩ := canonical_root_caps_pos h
  have hrc0 (u : ℕ) : rootCountsOf fe s₆.mem u = 0 := by
    by_cases hu : u < fe.numRoots
    · rw [rootCountsOf, ite_eq_left hu, hcnt0 u hu]
    · rw [rootCountsOf, ite_eq_right hu]
  have hsum0 : ∑ u ∈ Finset.range (2 * fe.numRoots), rootCountsOf fe s₆.mem u = 0 :=
    Finset.sum_eq_zero fun u _ => hrc0 u
  obtain ⟨_, s₇, _, _, _, hm₇, hfr₇, hwf₇, _, hrep₇, hdis₇⟩ :=
    (poolPushBack_framedTriple (count_b := 0) (val := 0) hv₆.pool hb₆.wf hv₆.frontier_le
      (rootPoolPtrBounds_of_valid hv₆) hcore.pool (lt_rootPoolEnv_numRoots hu0) (hrc0 0).symm htc1
      ((congrArg (· + 1) hsum0).le.trans hpc1) hv₆.V_pos).exists_eq
  obtain ⟨hb₇, hit₇, hext₇⟩ := p3a_wit_keep_pre hb₆ hit₆ hext₆ hfr₇ hwf₇ hm₇ fun _ _ hhi =>
    hdis₇ _ _ (.inl (hhi.trans (coreStreamCut_mono h (by decide : 23 ≤ 24))))
  obtain ⟨hrc_eq, hhdr, hsl, _⟩ :=
    pool_write_frame (w := w) (fe := fe) (mem := s₆.mem) (mem' := s₇.mem) rfl
      fun o wd _ hhi => hdis₇ o wd (.inl hhi)
  have hc7 : readRootCount fe s₇.mem 0 = 0 := (hhdr 0 hu0).1.trans (hcnt0 0 hu0)
  have hi7 : readRootInsCount fe s₇.mem 0 = 0 := (hhdr 0 hu0).2.trans hins0
  have hrm7 : rootMapOf fe s₇.mem 0 = rootMapOf fe s₆.mem 0 := by
    rewrite [rootMapOf, rootMapOf, hc7, hcnt0 0 hu0]
    rfl
  have hsl7 : ValidRootSlice P (readRootInsCount fe s₇.mem 0)
      (extractBTreeSlice (rootSliceEnv fe 0) fe.nSlice s₇.mem) (rootMapOf fe s₇.mem 0) := by
    rw [(hhdr 0 hu0).2, hsl 0 hu0, hrm7]
    exact hcore.slice_valid 0 hu0
  refine ⟨s₇, ?_, fun u _ hne => (Function.update_of_ne hne _ _).trans (congrFun hrc_eq.symm u),
    p3a_wit_ctx1_of hb₇ hit₇ hext₇ hrep₇ (Function.update_self _ _ _) hc7 hi7 hsl7⟩
  rw [hi7, Nat.zero_add]
  exact htc1.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)

/-- Closed, unconditional witness at `U = V = 2 ^ w` and `ℓ₀ = 3` (`4 ≤ depth`) exercising
`pass3Anc_spec` for `opMode = 3, len = 0, extLen = 0` and for `opMode = 1, len = 1, extLen = 1`
(in incremental mode `incMode = 1` with the `forest_amort` guard discharged), alongside
`realizesBounded_pass3Anc`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (h3d : 3 ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
      (x : Fin (canonicalSchedule h).paddedUniv) (s₆ s₇ t₇ : Memory.State) (vals₆ : ℕ → ℕ → ℕ),
      let w := 2 * L
      let P := canonicalSchedule h
      let fe := (canonicalTreeLayout h w 0).fe
      let cnts₆ := rootCountsOf fe s₆.mem
      let cnts₇ := Function.update cnts₆ 0 1
      let vals₇ := Function.update vals₆ 0 (Function.update (vals₆ 0) 0 0)
      let tbl₀ := fun j (_ : 2 ≤ j) (_ : j < 3) =>
        (⟨StorageTableMeta.empty (P.idBits j) (P.tableCap j),
          fun _ => (⟨0, P.quotUniv_pos j⟩, ⟨0, P.val_pos⟩)⟩ :
          StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound)
      let wl₀ := fun j (_ : 2 ≤ j) (_ : j < 3) =>
        WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)
      Pass3AncPre w (p3af_arg h w 0 3 0 0 0 3) s₆ ∧
      Memory.FramedTriple w s₆ (pass3AncGenProg (p3af_arg h w 0 3 0 0 0 3))
        (pass3AncCost P 3 0 0) (subtreeStepModSet h w 0)
        (fun _ t => Pass3AncPost h w 0 3 0 0 0 3 h3d ⟨0, P.numNodes_pos 3⟩ seeds
          Fin.elim0 ∅ Fin.elim0 cnts₆ vals₆ tbl₀ wl₀ s₆ t) ∧
      Pass3AncPre w (p3af_arg h w 0 3 0 1 1 1) s₇ ∧
      readRootInsCount fe s₇.mem 0 + 1 ≤ 2 * fe.tableCap1 ∧
      Pass3AncPost h w 0 3 0 1 1 1 h3d ⟨0, P.numNodes_pos 3⟩ seeds
        (fun _ => x) {0} (fun _ => ⟨0, Nat.two_pow_pos w⟩) cnts₇ vals₇ tbl₀ wl₀ s₇ t₇ ∧
      memoryCost (pass3AncGenProg (p3af_arg h w 0 3 0 1 1 1)) s₇ + rootForestPot fe t₇.mem ≤
        (100 * rootPoolPot (rootPoolEnv fe) cnts₇ s₇.mem +
          2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₇.mem u) +
        pass3AncAmortCost P 3 1 1 ∧
      RealizesBounded .exact pass3AncGenProg encode encode Pass3AncPre (fun _ _ => 0) := by
  obtain ⟨L, h, s₀, hd4, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  have h3d : 3 ≤ (canonicalSchedule h).depth := Nat.le_of_succ_le hd4
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h (2 * L) 0).fe
  have hu0 : 0 < fe.numRoots := P.numNodes_pos 1
  obtain ⟨seeds, x, s₃, hb₃⟩ := p3a_wit_mk_base h3d hfr₀ hwf₀ hdesc₀
  obtain ⟨s₆, vals₆, hb₆, hit₆, hext₆, hcore, hcnt0, hins0⟩ := p3a_wit_mk_ready hb₃
  have hv₆ := canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hb₆.fr
  have hno (s : ℕ) (hs : s < readRootCount fe s₆.mem 0) : False :=
    Nat.not_lt_zero s (hs.trans_eq (hcnt0 0 hu0))
  have hbd (u : ℕ) (hu : u < 2 * fe.numRoots) :
      ∀ i < rootCountsOf fe s₆.mem u, vals₆ u i < 2 ^ (2 * L) :=
    let ⟨_, _, _, hb⟩ := hcore.pool.root_bounds u hu
    hb
  have hctx₀ : Pass3AncCtx h (2 * L) 0 3 0 0 0 3 (by decide) h3d ⟨0, P.numNodes_pos 3⟩ seeds
      Fin.elim0 ∅ Fin.elim0 (rootCountsOf fe s₆.mem) vals₆
      (fun j _ _ => ⟨StorageTableMeta.empty _ _, fun _ => (⟨0, P.quotUniv_pos j⟩, ⟨0, P.val_pos⟩)⟩)
      (fun _ _ _ => WaitingList.empty _ _ _) s₆ :=
    { univ_le := le_rfl, val_le := le_rfl, frontier_le := hb₆.fr, wf := hb₆.wf, ready := hb₆.ready
      root_lt := hu0, len_le := Nat.zero_le _, uext_card := Finset.card_empty
      item_ext_iff := fun i => i.elim0, item_ext := fun i => i.elim0
      ext_range := fun _ hr => (Nat.not_lt_zero _ hr).elim
      ext_inj := fun _ hr => (Nat.not_lt_zero _ hr).elim
      ext_root := fun _ hr => (Nat.not_lt_zero _ hr).elim
      ext_root_fresh := fun hx => absurd hx (by decide)
      pool_rep := RootPoolRep.rebound hcore.pool fun u hu i hi =>
        (hbd u hu i hi).trans_le hv₆.pool.hV_vb
      cnt_u := by rw [rootCountsOf, ite_eq_left hu0, ite_eq_right (by decide), Nat.add_zero]
      vals_oth := fun u hu _ => hbd u hu, root_ins_le := hcore.insCount_le 0 hu0
      root_key_inj := fun s hs => (hno s hs).elim, root_slice := hcore.slice_valid 0 hu0
      root_keep := fun s hs => (hno s hs).elim, root_low := fun i => i.elim0
      id_inj := fun _ _ _ i => i.elim0, root_fresh := fun i => i.elim0
      ext_inner := fun _ hr => (Nat.not_lt_zero _ hr).elim
      inner_meta := fun j h2 hlt => by
        obtain rfl : j = 2 := by omega
        exact hb₆.meta2
      inner_keep := fun _ _ _ sl _ hs =>
        nomatch (congrArg Option.isSome (StorageTableMeta.slots_empty sl)).symm.trans hs
      inner_low := fun i => i.elim0, inner_fresh := fun _ _ _ i => i.elim0
      wait_init := fun j h2 hlt =>
        let ⟨a, b, _⟩ := p3a_wit_wait_empty hb₆ (Nat.zero_le 1) j h2 hlt
        ⟨a, b, fun i => i.elim0⟩ }
  obtain ⟨hp₀, hft₀⟩ := pass3Anc_spec hctx₀
  obtain ⟨s₇, hinc₇, hgrd₇, hctx₁⟩ := p3a_wit_mk_ctx1 hb₆ hit₆ hext₆ hcore hcnt0 hins0
  obtain ⟨hp₁, hft₁⟩ := pass3Anc_spec hctx₁
  obtain ⟨_, t₇, _, _, _, _, hpost₁⟩ := hft₁.exists_eq
  exact ⟨L, h, h3d, seeds, x, s₆, s₇, t₇, vals₆, hp₀, hft₀, hp₁, hinc₇, hpost₁,
    hpost₁.forest_amort hgrd₇, realizesBounded_pass3Anc⟩

end Witness

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
