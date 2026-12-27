/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.DrainAnc
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Insert
import CslibFrontier.Tactic.StrideOmega

/-!
# Subtree-Root Waiting-List Drain Loop (`SubtreePrePass.Drain`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Composes `InnerStorageWait.waitPopGenProg` with the three single-key
subroutines of `SubtreePrePass.DrainAnc` (`drainAncWalkGenProg`, `drainLocateAncGenProg`, and
`drainWriteAndEmitGenProg`) to drain the entire waiting list of a rebuilt subtree root `(ℓ₀, u₀)`
(`2 ≤ ℓ₀ ≤ depth`), populating `extTab[0 .. wLen - 1]` and appending the `wLen` harvested items to
`canonicalItemBuf` starting at `acc₀.length`:

1. **Drained external-slot record, prefix, and decoding**: defines `DrainedExtInfo` (with
   `DrainedExtInfo.congr` and `DrainedExtInfo.readExtSlotLvl_eq`),
   the prefix predicate `DrainedExtPrefix` (with `DrainedExtPrefix.congr` and
   `DrainedExtPrefix.snoc`, mirroring `EmitPrefixOk`), and `drainedEmitRecs`; derives
   `SubtreeHarvest.ExtTabValid` from pairwise-distinct drained keys (`extTabValid_of_drained`, with
   no `TreeMemRep` or `RootForestCoreRep` premise); and proves low-bit readback of `decodeSlotOff`
   on every drained external code (`drainedExtInfo_decodeLowBits_eq`, reusing
   `SubtreeHarvest.decodeSlotOff_canonical_ext`, `SubtreeHarvest.decodePoolSlotOff_lowBits_of_rep`,
   and `SubtreeHarvest.innerSlot_valLow_bounds`, with no `0 < w` premise).
2. **Outer drain loop and realization**: defines the `79`-word `DrainWaitRootArgs`,
   `drainWaitRootStepCost`, the non-exposed `drainWaitRootLoopGenProg` (starting `idxExt` at `0`
   and returning the final `emitIdx`), its non-exposed `DrainWaitRootLoopPre`, and
   `realizesBounded_drainWaitRootLoopGen` (`work = 0`, discharging `RealizesBounded.iterate₀` via
   `one_le_memoryCost_bind_right`, `one_le_memoryCost_bind_left`, and
   `memoryCost_drainLocateAnc_pos`).
3. **Canonical frame and specification**: defines the unbounded disjoint-slice frame
   `DrainRootFrame` (with `DrainRootFrame.regions`), bundles
   semantic preconditions in `DrainWaitRootCtx` and postconditions in `DrainWaitRootPost`, and
   proves `drainWaitRootLoop_spec` (`cost ≤ drainWaitRootStepCost P ℓ₀ * wl₀.entries.length`, frame
   `Ops.queryModSet h w base`, exercising `DrainBaseCtx.of_frame` and `drainLocateAnc_spec` on
   every popped key, and establishing `WaitingList.empty` at `(ℓ₀, u₀)`, exact `List.filter` order
   on every strict-ancestor waiting list, and exact head-pop key order
   `ys.map (idAt ℓ₀) = wl₀.entries.map Prod.fst`).

## Main definitions

* `SubtreePrePass.DrainedExtInfo`, `SubtreePrePass.DrainedExtPrefix`,
  `SubtreePrePass.drainedEmitRecs`: per-entry and list-prefix invariants pairing drained keys
  stored at strict-ancestor levels `1 ≤ m < ℓ₀` with their `SubtreeRebuild.readExtEntry` records,
  and the corresponding list of `EmittedRec` items tagged with external slot codes.
* `SubtreePrePass.DrainWaitRootArgs`, `SubtreePrePass.encDrainWaitRootArgs`: 79-word argument
  record `(env, we0, emit0, count)` for `drainWaitRootLoopGenProg` and its faithful register
  encoding.
* `SubtreePrePass.drainWaitRootStepCost`: per-item worst-case memory-cost bound
  `424 + 170 * (ℓ₀ - 1) + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P 1 ℓ₀`.
* `SubtreePrePass.drainWaitRootLoopGenProg`, `SubtreePrePass.DrainWaitRootLoopPre`: non-exposed
  outer waiting-list drain loop and its non-exposed safety precondition.
* `SubtreePrePass.DrainRootFrame`, `SubtreePrePass.DrainWaitRootCtx`,
  `SubtreePrePass.DrainWaitRootPost`: unbounded disjoint-slice frame predicate and named semantic
  precondition and postcondition bundles for `drainWaitRootLoop_spec`.

## Main results

* `DrainedExtInfo.congr`, `DrainedExtInfo.readExtSlotLvl_eq`, `DrainedExtPrefix.congr`,
  `DrainedExtPrefix.snoc`: slice congruence, stored-level extraction, and prefix congruence and
  append rules for `DrainedExtPrefix`.
* `extTabValid_of_drained`, `drainedExtInfo_decodeLowBits_eq`: `ExtTabValid` derivation for
  pairwise-distinct drained keys and low-bit `decodeSlotOff` readback for drained external slot
  codes.
* `realizesBounded_drainWaitRootLoopGen`, `DrainRootFrame.regions`, `drainWaitRootLoop_spec`:
  `RealizesBounded .exact` (`work = 0`), static/mid-workspace/`workPath`/post-forest region
  extraction for `DrainRootFrame`, and canonical `Memory.FramedTriple`
  (`cost ≤ drainWaitRootStepCost P ℓ₀ * wl₀.entries.length`) for `drainWaitRootLoopGenProg`.

## Implementation notes

* `drainWaitRootLoopGenProg` fixes the initial external-table cursor to `0` and returns only the
  final item-buffer cursor `emit0 + count`, matching both insertion-triggered and
  deletion-triggered subtree-rehash callers without exporting a separate loop-state record or
  internal step program.
* `DrainWaitRootCtx` takes only `ClmulTabRep` rather than a full `SeedsAndDescReady` (since
  `LevelDescTableRep` and primary-bank seeds follow from `base_ctx.rep_base` and
  `base_ctx.agrees.low_bits`), and requires ID injectivity only at `2 ≤ m ≤ ℓ₀` (`m = 1`
  injectivity is needed only in `extTabValid_of_drained`).
* `DrainRootFrame` places no `off + width ≤ layoutTotalBits h` cap on preserved bitstream slices,
  because every underlying write is confined strictly below `forestBitOffOf P` with an unbounded
  disjoint-slice frame.
* Section 4 records three unconditional closed `private example` witnesses built from
  `SubtreeHarvest.exists_canonical_desc_witness`: the first runs `rootInitAllGenProg_framedTriple`,
  `rootInsertGenProg_framedTriple`, and `writeExtEntry_canonical_spec` to exercise
  `DrainedExtInfo`, `DrainedExtInfo.congr`, `DrainedExtInfo.readExtSlotLvl_eq`,
  `DrainedExtPrefix.snoc`, `DrainRootFrame.regions`,
  `extTabValid_of_drained` (on `[x]`), and `drainedExtInfo_decodeLowBits_eq` (on a live inserted
  root slot with value `1`); the second exercises `SubtreeHarvest.decodeSlotOff_canonical_ext`
  (inner branch at `jExt = 2`, `ℓ₀ = 3`), `WordEncoding.width DrainWaitRootArgs`, and
  `drainWaitRootLoopGenProg` at the `count = 0` boundary (`DrainWaitRootLoopPre` and a `0`-call
  `Memory.FramedTriple`); the third exercises `WaitListActiveInv.pop` and
  `WaitListActiveInv.eq_empty_of_nil` on a singleton waiting list. `drainLocateAnc_spec` and
  `DrainBaseCtx.of_frame` are exercised
  inside `drainWaitRootLoop_spec`; because no unconditional `TreeMemRep` witness exists yet under
  `#5349`, `drainWaitRootLoop_spec`, `drainLocateAnc_spec`, and `DrainBaseCtx.of_frame` are not
  instantiated unconditionally by those examples.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

variable {U V n R p_min q_min p_max q_max : ℕ}

/-! ## Section 1: Drained External-Slot Record, Prefix, `ExtTabValid`, and Low-Bit Decoding -/

/-- Record of a single occupied external strict-ancestor slot at `extTab[idxExt]`, recorded for
later reuse and paired with the popped waiting key `y` stored at level `1 ≤ m < ℓ₀`. The drain
removes waiting-list entries and writes the external table and item buffer, while
`DrainRootFrame.regions` preserves the forest and payload regions, so slot ownership has not
changed yet (in particular, a level-1 slot still maps to its old live key in the root lookup after
the drain). Only `readExtEntry` inspects the evolving memory `mem`; root-map and inner-payload
witnesses refer to `mem_base`. Both cases set `hasOld = 1` to mark an occupied external slot;
`oldId1` is populated and read only when `jExt = 1 ∧ hasOld = 1`. -/
structure DrainedExtInfo (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_base : (canonicalSchedule h).TreeState) (vals_pre : ℕ → ℕ → ℕ)
    (mem_base mem : ℕ → ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (idxExt : ℕ) (y : Fin (canonicalSchedule h).paddedUniv)
    (vy : Fin (canonicalSchedule h).valBound) (m : ℕ) : Prop where
  /-- Storage level `m` is at least `1`. -/
  m_ge_one : 1 ≤ m
  /-- Storage level `m` is strictly above `ℓ₀`. -/
  m_lt_lvl0 : m < ℓ₀
  /-- Root (`m = 1`) occupied external slot witness recorded for later reuse (`hasOld = 1`,
  `oldId1 = id1.val`); ownership is unchanged and the slot still maps to its old live key in the
  root lookup after the drain. -/
  lvl1_case : m = 1 →
    let tl := canonicalTreeLayout h w base
    let h1₀ := m_ge_one.trans m_lt_lvl0.le
    let u₁ := (canonicalSchedule h).ancestorAt h1₀ u₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    let id1 := st_base.seeds.idAt 1 le_rfl (h1₀.trans hℓ₀) y
    ∃ sExt < readRootCount tl.fe mem_base u₁.val,
      rootMapOf tl.fe mem_base u₁.val id1.val = some sExt ∧
      vals_pre u₁.val sExt = vy.val ∧
      readExtEntry dec mem idxExt = ⟨1, sExt, 1, id1.val⟩
  /-- Inner (`2 ≤ m < ℓ₀`) occupied external slot witness recorded for later reuse (`hasOld = 1`,
  `oldId1 = 0`); ownership and the inner-table payload remain unchanged after the drain. -/
  inner_case : ∀ h2m : 2 ≤ m,
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (m_ge_one.trans m_lt_lvl0.le) u₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    let uM := P.ancestorAt m_lt_lvl0.le u₀
    let ie := nodeInnerTableEnv h w tl.mm.streamBase m uM.val
    let idM := st_base.seeds.idAt m m_ge_one (m_lt_lvl0.le.trans hℓ₀) y
    ∃ sExt, ∃ hsExt : sExt < P.tableCap m,
      (st_base.inner m h2m (m_lt_lvl0.trans_le hℓ₀) uM).table.tableMeta.slots ⟨sExt, hsExt⟩ =
        some idM ∧
      readBitsAt tl.mm.streamBase (ie.payloadBitOff + sExt * innerSlotBits ie + ie.quotBits)
        (valLowBitsOf h) w mem_base = vy.val % 2 ^ valLowBitsOf h ∧
      readExtEntry dec mem idxExt = ⟨m, sExt, 1, 0⟩

/-- Prefix invariant asserting that `extTab[0 .. ys.length - 1]` satisfies `DrainedExtInfo` for the
corresponding drained keys `ys` under storage-level map `sl` and value map `valOf`. -/
@[expose] def DrainedExtPrefix (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_base : (canonicalSchedule h).TreeState) (vals_pre : ℕ → ℕ → ℕ)
    (mem_base mem : ℕ → ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (ys : List (Fin (canonicalSchedule h).paddedUniv)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < ys.length),
    DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ idx
      (ys[idx]'hidx) (valOf (ys[idx]'hidx)) (sl (ys[idx]'hidx))

/-- Pure `EmittedRec` list produced by draining keys `ys` into external-table slots
`0, …, ys.length - 1` at subtree root level `ℓ₀`. -/
@[expose] def drainedEmitRecs (P : TreeSchedule) (ℓ₀ : ℕ)
    (valOf : Fin P.paddedUniv → Fin P.valBound) (ys : List (Fin P.paddedUniv)) :
    List (EmittedRec P) :=
  ys.mapIdx fun idx y => ⟨y, packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idx, valOf y⟩

/-- Append one drained key `y` (emitted at `buf[acc₀.length + ys.length]` with external slot code
index `ys.length`) to `EmitPrefixOk` on `acc₀ ++ drainedEmitRecs P ℓ₀ valOf ys`. -/
private theorem emitPrefixOk_snoc_drained {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {mem mem' : ℕ → ℕ}
    {acc₀ : List (EmittedRec (canonicalSchedule h))}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)} {y : Fin (canonicalSchedule h).paddedUniv}
    (hacc : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem
      (acc₀ ++ drainedEmitRecs (canonicalSchedule h) ℓ₀ valOf ys))
    (hframe : ∀ off wd,
      let buf := canonicalItemBuf h w base
      buf.itemsBitOff ≤ off → off + wd ≤ itemSlotBitOff buf (acc₀.length + ys.length) →
      readBitsAt buf.streamBase off wd w mem' = readBitsAt buf.streamBase off wd w mem)
    (hlast :
      let P := canonicalSchedule h
      EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ mem' (acc₀.length + ys.length) y
        (packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 ys.length) (valOf y)) :
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem'
      (acc₀ ++ drainedEmitRecs (canonicalSchedule h) ℓ₀ valOf (ys ++ [y])) := by
  simp only [drainedEmitRecs, List.mapIdx_append, List.mapIdx_singleton, Nat.zero_add,
    ← List.append_assoc]
  exact hacc.snoc (fun o wd ha hb => hframe o wd ha (by grind [drainedEmitRecs]))
    (by simpa only [List.length_append, drainedEmitRecs, List.length_mapIdx] using hlast)

section DrainedExt

variable {w base ℓ₀ : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {st_base : (canonicalSchedule h).TreeState}
  {vals_pre : ℕ → ℕ → ℕ} {mem_base mem : ℕ → ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}

/-- Transport `DrainedExtInfo` across memory updates preserving `extTab[idxExt]`'s
`4 * descFieldBits P`-bit span. -/
theorem DrainedExtInfo.congr {idxExt m : ℕ} {mem' : ℕ → ℕ}
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hd : DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ idxExt y vy m)
    (hext : ∀ off wd,
      let P := canonicalSchedule h
      let extOff := workRootOverflowSlotsOffOf P
      extOff + idxExt * (4 * descFieldBits P) ≤ off →
      off + wd ≤ extOff + (idxExt + 1) * (4 * descFieldBits P) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem' u₀ idxExt y vy m where
  m_ge_one := hd.m_ge_one
  m_lt_lvl0 := hd.m_lt_lvl0
  lvl1_case h1 :=
    let ⟨sExt, hc, hm, hv, hr⟩ := hd.lvl1_case h1
    ⟨sExt, hc, hm, hv, (readExtEntry_congr hext).trans hr⟩
  inner_case h2m :=
    let ⟨sExt, hs, hsl, hv, hr⟩ := hd.inner_case h2m
    ⟨sExt, hs, hsl, hv, (readExtEntry_congr hext).trans hr⟩

/-- Extract `readExtSlotLvl dec mem idxExt = m` from `DrainedExtInfo`. -/
theorem DrainedExtInfo.readExtSlotLvl_eq {idxExt m : ℕ}
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hd : DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ idxExt y vy m) :
    let u₁ := (canonicalSchedule h).ancestorAt (hd.m_ge_one.trans hd.m_lt_lvl0.le) u₀
    readExtSlotLvl (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val) mem idxExt = m := by
  by_cases hm1 : m = 1
  · obtain ⟨_, _, _, _, hr⟩ := hd.lvl1_case hm1
    exact (congrArg ExtEntry.jExt hr).trans hm1.symm
  · obtain ⟨_, _, _, _, hr⟩ := hd.inner_case (Nat.lt_of_le_of_ne hd.m_ge_one (Ne.symm hm1))
    exact congrArg ExtEntry.jExt hr

/-- Combine `DrainLocPost` and `DrainWriteEmitPost` at strict-ancestor level `m` into
`DrainedExtInfo` at `extTab[idxExt]`. -/
private theorem DrainedExtInfo.of_loc_write {idxExt emitIdx m res : ℕ} {h1m : 1 ≤ m}
    {hm_lt : m < ℓ₀} {s_loc s_we s' : Memory.State} {out : DrainLocOut}
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hloc : DrainLocPost h w base ℓ₀ m hℓ₀ h1m hm_lt st_base vals_pre u₀ y vy mem_base
      s_loc out s_we)
    (hwe : DrainWriteEmitPost h w base ℓ₀ m idxExt emitIdx out.sExt hℓ₀ h1m hm_lt
      st_base.seeds u₀ y vy s_we res s') :
    DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base s'.mem u₀ idxExt y vy m :=
  ⟨h1m, hm_lt, fun hm1 => match m, h1m, hm_lt, hwe, hm1, hloc.lvl1_case hm1 with
      | 1, _, _, hw, rfl, ⟨c, mp, v⟩ => ⟨_, c, mp, v, by simpa only [↓reduceIte] using hw.ext_eq⟩,
    fun h2 => match hloc.inner_case h2 with
      | ⟨s, hs, v⟩ => ⟨_, s, hs, v, by simpa only [Nat.ne_of_gt h2, ↓reduceIte] using hwe.ext_eq⟩⟩

/-- Slice congruence for `DrainedExtPrefix` when all slices in
`[extOff, extOff + ys.length * (4 * descFieldBits P))` agree. -/
theorem DrainedExtPrefix.congr {mem' : ℕ → ℕ}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)}
    (hdr : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ sl valOf ys)
    (hframe : ∀ off wd,
      let P := canonicalSchedule h
      let extOff := workRootOverflowSlotsOffOf P
      extOff ≤ off → off + wd ≤ extOff + ys.length * (4 * descFieldBits P) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem' u₀ sl valOf ys := by
  intro idx hidx
  refine (hdr idx hidx).congr fun off wd hlo hhi =>
    hframe off wd ((Nat.le_add_right _ _).trans hlo) ?_
  stride_omega

/-- Append rule for `DrainedExtPrefix`: preserving `[extOff, extOff + ys.length * (4 * fb))` and
establishing `DrainedExtInfo` for `y` at `ys.length` yields `DrainedExtPrefix` for `ys ++ [y]`. -/
theorem DrainedExtPrefix.snoc {mem' : ℕ → ℕ}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)}
    {y : Fin (canonicalSchedule h).paddedUniv}
    (hdr : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ sl valOf ys)
    (hframe : ∀ off wd,
      let P := canonicalSchedule h
      let extOff := workRootOverflowSlotsOffOf P
      extOff ≤ off → off + wd ≤ extOff + ys.length * (4 * descFieldBits P) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem)
    (hlast : DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem' u₀ ys.length
      y (valOf y) (sl y)) :
    DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem' u₀ sl valOf (ys ++ [y]) := by
  intro idx hidx
  rw [List.length_append, List.length_singleton] at hidx
  rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
  · simpa only [List.getElem_append_left hlt] using hdr.congr hframe idx hlt
  · simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] using hlast

/-- Derive `SubtreeHarvest.ExtTabValid` for `extLen = ys.length` and
`count1 = readRootCount tl.fe mem_base u₁.val` from pairwise-distinct drained strict-ancestor
keys `ys` (no `TreeMemRep` or `RootForestCoreRep` required, since `rootMapOf` already witnesses
`readRootKey = id1` via `RootStorage.of_rootMapPrefix_eq_some`). -/
theorem extTabValid_of_drained
    {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hinj_anc : ∀ (m : ℕ) (h1m : 1 ≤ m) (hm_lt : m < ℓ₀),
      Set.InjOn (st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀))
        (st_base.seeds.activeAt S_dom m (hm_lt.le.trans hℓ₀)
          ((canonicalSchedule h).ancestorAt hm_lt.le u₀)))
    {ys : List (Fin (canonicalSchedule h).paddedUniv)}
    (hnd : ys.Nodup) (hlen_dl : ys.length ≤ 2 * (canonicalSchedule h).delta ℓ₀ + 2)
    (hys_act : ∀ y ∈ ys, y ∈ st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀)
    (hdr : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ sl valOf ys) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt h1₀ u₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    ExtTabValid P dec ℓ₀ (readRootCount tl.fe mem_base u₁.val) ys.length mem := by
  intro P tl u₁ dec
  refine ⟨hlen_dl, fun i hi => ?_, fun i₁ hi₁ i₂ hi₂ hl_eq hs_eq => ?_⟩
  · have hd := hdr i hi
    have hli : readExtSlotLvl dec mem i = sl (ys[i]'hi) := hd.readExtSlotLvl_eq
    refine ⟨hd.m_ge_one.trans_eq hli.symm, lt_of_eq_of_lt hli hd.m_lt_lvl0,
      fun hm1 => ?_, fun h2m => ?_⟩
    · obtain ⟨_, hc, _, _, hr⟩ := hd.lvl1_case (hli.symm.trans hm1)
      exact lt_of_eq_of_lt (congrArg ExtEntry.sExt hr) hc
    · obtain ⟨_, hs, _, _, hr⟩ := hd.inner_case (h2m.trans_eq hli)
      exact (lt_of_eq_of_lt (congrArg ExtEntry.sExt hr) hs).trans_eq
        (congrArg P.tableCap hli.symm)
  · have hd₁ := hdr i₁ hi₁
    have hsl_eq : sl (ys[i₁]'hi₁) = sl (ys[i₂]'hi₂) :=
      hd₁.readExtSlotLvl_eq.symm.trans (hl_eq.trans (hdr i₂ hi₂).readExtSlotLvl_eq)
    have hd₂ : DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ i₂
        (ys[i₂]'hi₂) (valOf (ys[i₂]'hi₂)) (sl (ys[i₁]'hi₁)) := hsl_eq.symm ▸ hdr i₂ hi₂
    have hanc {m : ℕ} (hm : m < ℓ₀) {i : ℕ} (hi : i < ys.length) :=
      st_base.seeds.activeAt_subset_ancestor hm.le hℓ₀ u₀ (hys_act _ (List.getElem_mem hi))
    have hy_eq : ys[i₁]'hi₁ = ys[i₂]'hi₂ := by
      by_cases hm1 : sl (ys[i₁]'hi₁) = 1
      · obtain ⟨s₁, _, hm₁, _, hr₁⟩ := hd₁.lvl1_case hm1
        obtain ⟨s₂, _, hm₂, _, hr₂⟩ := hd₂.lvl1_case hm1
        have hss : s₁ = s₂ :=
          (congrArg ExtEntry.sExt hr₁).symm.trans (hs_eq.trans (congrArg ExtEntry.sExt hr₂))
        subst s₂
        have h1lt : 1 < ℓ₀ := hm1 ▸ hd₁.m_lt_lvl0
        exact hinj_anc 1 le_rfl h1lt (hanc h1lt hi₁) (hanc h1lt hi₂)
          (Fin.ext ((of_rootMapPrefix_eq_some hm₁).2.symm.trans (of_rootMapPrefix_eq_some hm₂).2))
      · have h2m : 2 ≤ sl (ys[i₁]'hi₁) := Nat.lt_of_le_of_ne hd₁.m_ge_one (Ne.symm hm1)
        obtain ⟨s₁, _, hsl₁, _, hr₁⟩ := hd₁.inner_case h2m
        obtain ⟨s₂, _, hsl₂, _, hr₂⟩ := hd₂.inner_case h2m
        have hss : s₁ = s₂ :=
          (congrArg ExtEntry.sExt hr₁).symm.trans (hs_eq.trans (congrArg ExtEntry.sExt hr₂))
        subst s₂
        exact hinj_anc _ hd₁.m_ge_one hd₁.m_lt_lvl0 (hanc hd₁.m_lt_lvl0 hi₁)
          (hanc hd₁.m_lt_lvl0 hi₂) (Option.some.inj (hsl₁.symm.trans hsl₂))
    exact (hnd.getElem_inj_iff (hi := hi₁) (hj := hi₂)).mp hy_eq

/-- Decode the low `valLowBitsOf h` bits of a drained external slot code
`packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idx` from `DrainedExtInfo`, requiring only the
premises of the active storage-level branch: `V ≤ 2 ^ w`, `RootPoolRep`, and the root-count bound
when `m = 1`, and `LevelDescTableRep` plus inner-payload agreement on
`[payloadBaseOffOf h, leafSlotsBaseOffOf h)` when `2 ≤ m` (no `0 < w`, `TreeMemRep`,
`ClmulTabRep`, or frontier bound required). -/
theorem drainedExtInfo_decodeLowBits_eq {idx m : ℕ}
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hd : DrainedExtInfo h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ idx y vy m)
    (hidx_dl : idx < 2 * (canonicalSchedule h).delta ℓ₀ + 2)
    (hroot : m = 1 →
      let tl := canonicalTreeLayout h w base
      let u₁ := (canonicalSchedule h).ancestorAt (hd.m_ge_one.trans hd.m_lt_lvl0.le) u₀
      V ≤ 2 ^ w ∧ ∃ counts_pre : ℕ → ℕ,
        RootPoolRep V (rootPoolEnv tl.fe) counts_pre vals_pre mem ∧
        readRootCount tl.fe mem_base u₁.val ≤ counts_pre u₁.val)
    (hinner : 2 ≤ m →
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap mem ∧
      ∀ off wd, payloadBaseOffOf h ≤ off → off + wd ≤ leafSlotsBaseOffOf h →
        readBitsAt tl.mm.streamBase off wd w mem =
          readBitsAt tl.mm.streamBase off wd w mem_base) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let u₁ := P.ancestorAt (hd.m_ge_one.trans hd.m_lt_lvl0.le) u₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁.val u₀.val
    readBitsAt tl.mm.streamBase
      (decodeSlotOff dec mem (packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idx))
      (valLowBitsOf h) w mem = vy.val % 2 ^ valLowBitsOf h := by
  intro P tl u₁ dec
  have h1₀ : 1 ≤ ℓ₀ := hd.m_ge_one.trans hd.m_lt_lvl0.le
  have hidx_qb := hidx_dl.trans (canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀).extBound_lt
  obtain ⟨hdec1, hdec2⟩ := decodeSlotOff_canonical_ext (w := w) (base := base)
    (rootU1 := u₁.val) (u₀ := u₀.val) (mem := mem) h hidx_qb
  have hj : readExtSlotLvl dec mem idx = m := hd.readExtSlotLvl_eq
  by_cases hm1 : m = 1
  · obtain ⟨hV, _, hpool, hcnt_le⟩ := hroot hm1
    obtain ⟨sExt, hs_cnt, _, hv_eq, hrec⟩ := hd.lvl1_case hm1
    have hs : readExtSlotIdx dec mem idx = sExt := congrArg ExtEntry.sExt hrec
    have hoff := hdec1 (hj.trans hm1).le
    rw [hs] at hoff
    rw [hoff, decodePoolSlotOff_lowBits_of_rep hV hpool u₁.isLt (hs_cnt.trans_le hcnt_le), hv_eq]
  · have h2m : 2 ≤ m := Nat.lt_of_le_of_ne hd.m_ge_one (Ne.symm hm1)
    obtain ⟨hdesc, hpay_eq⟩ := hinner h2m
    have hmlt_d : m < P.depth := hd.m_lt_lvl0.trans_le hℓ₀
    obtain ⟨sExt, hs_tc, _, hv_low, hrec⟩ := hd.inner_case h2m
    let uM := P.ancestorAt hd.m_lt_lvl0.le u₀
    have hs : readExtSlotIdx dec mem idx = sExt := congrArg ExtEntry.sExt hrec
    have hanc : u₀.val >>> (P.cumBranchBits ℓ₀ - P.cumBranchBits m) = uM.val :=
      (Nat.shiftRight_eq_div_pow _ _).trans (P.ancestorAt_val hd.m_lt_lvl0.le u₀).symm
    have hoff := hdec2 (h2m.trans_eq hj.symm) (hj.trans_le hmlt_d.le) hdesc
    dsimp only at hoff
    rw [hj, hs, hanc] at hoff
    obtain ⟨hp_lo, hp_hi⟩ := innerSlot_valLow_bounds (w := w) (streamBase := tl.mm.streamBase)
      h h2m hmlt_d uM.isLt hs_tc
    rw [hoff, hpay_eq _ _ hp_lo hp_hi]
    exact hv_low

end DrainedExt

/-! ## Section 2: Outer Drain Loop (`drainWaitRootLoopGenProg`) and Realization -/

/-- `79`-word argument record for `drainWaitRootLoopGenProg` (`DrainWaitEnv` [70] + `WaitListEnv`
[7] + `emit0` [1] + `count` [1]). -/
structure DrainWaitRootArgs where
  /-- Shared strict-ancestor drain environment. -/
  env : DrainWaitEnv
  /-- Waiting-list environment of the rebuilt subtree root `(ℓ₀, u₀)`. -/
  we0 : WaitListEnv
  /-- Starting record index in `env.emitEnv.buf` (`acc₀.length`). -/
  emit0 : ℕ
  /-- Number of entries to pop from `we0` (`wl₀.entries.length`). -/
  count : ℕ
  deriving DecidableEq

/-- Faithful `79`-word register encoding of `DrainWaitRootArgs`. -/
word_enc_structure encDrainWaitRootArgs : DrainWaitRootArgs where
  env : encDrainWaitEnv, we0 : encWaitListEnv, emit0 : wordWords, count : wordWords

instance : WordEncoding DrainWaitRootArgs := ⟨79, encDrainWaitRootArgs⟩

/-- Per-item worst-case memory-cost bound for `drainWaitRootLoopGenProg` at level `ℓ₀`:
`18` (`waitPopGenProg`) + `170 * (ℓ₀ - 1)` (`drainAncWalkGenProg`) + `270`
(`drainLocateAncGenProg`) + `136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P 1 ℓ₀`
(`drainWriteAndEmitGenProg`). -/
@[expose] def drainWaitRootStepCost (P : TreeSchedule) (ℓ₀ : ℕ) : ℕ :=
  424 + 170 * (ℓ₀ - 1) + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P 1 ℓ₀

private def drainWaitRootStepProg :
    (DrainWaitEnv × WaitListEnv) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((env, we0), (idxExt, emitIdx)) => do
    let pop ← waitPopGenProg we0
    let wk ← drainAncWalkGenProg ((env.wp, env.workPathOff), (env.emitEnv.lvl0 - 1, pop.2))
    let lc ← drainLocateAncGenProg (env, wk)
    let emitIdx' ← drainWriteAndEmitGenProg ((env.dec, env.emitEnv),
      ⟨idxExt, emitIdx, wk.lvl, lc.sExt, lc.val,
        ⟨if wk.lvl = 1 then env.dec.rootU1 else wk.node, wk.idVal, lc.quot⟩⟩)
    pure (idxExt + 1, emitIdx')

private def DrainWaitRootStepPre (w : ℕ) :
    (DrainWaitEnv × WaitListEnv) × (ℕ × ℕ) → Memory.State → Prop
  | ((env, we0), (idxExt, emitIdx)), s =>
    let pop := (Memory.spec 0).clientResult s (waitPopGenProg we0)
    let s₁ := (Memory.spec 0).clientState s (waitPopGenProg we0)
    let p_wk := drainAncWalkGenProg ((env.wp, env.workPathOff), (env.emitEnv.lvl0 - 1, pop.2))
    let wk := (Memory.spec 0).clientResult s₁ p_wk
    let s₂ := (Memory.spec 0).clientState s₁ p_wk
    let p_lc := drainLocateAncGenProg (env, wk)
    let lc := (Memory.spec 0).clientResult s₂ p_lc
    let s₃ := (Memory.spec 0).clientState s₂ p_lc
    1 ≤ env.emitEnv.lvl0 ∧
    Fits w (idxExt + 1) ∧
    WaitPopPre w we0 s ∧
    DrainAncWalkPre w ((env.wp, env.workPathOff), (env.emitEnv.lvl0 - 1, pop.2)) s₁ ∧
    DrainLocateAncPre w (env, wk) s₂ ∧
    DrainWriteAndEmitPre w ((env.dec, env.emitEnv),
      ⟨idxExt, emitIdx, wk.lvl, lc.sExt, lc.val,
        ⟨if wk.lvl = 1 then env.dec.rootU1 else wk.node, wk.idVal, lc.quot⟩⟩) s₃

private theorem realizesBounded_drainWaitRootStep :
    RealizesBounded .exact drainWaitRootStepProg WordEncoding.encode WordEncoding.encode
      DrainWaitRootStepPre (fun _ _ => 0) := by
  realize [realizesBounded_waitPopGen, realizesBounded_drainAncWalkGen,
    realizesBounded_drainLocateAncGen, realizesBounded_drainWriteAndEmitGen]
  all_goals
    rcases d with ⟨⟨env, we0⟩, ⟨idxExt, emitIdx⟩⟩
    obtain ⟨hl1, hfit, hpop, hwk, hlc, hwe⟩ := h
    first | exact hl1 | exact hfit | exact hpop | exact hwk | exact hlc | exact hwe | wram_omega

private def drainWaitRootIterProg :
    ((DrainWaitEnv × WaitListEnv) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ) :=
  fun ((e, st₀), fuel) => iterate drainWaitRootStepProg e fuel st₀

private theorem realizesBounded_drainWaitRootIter :
    RealizesBounded .exact drainWaitRootIterProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, st₀), fuel) s =>
        iterationSafe drainWaitRootStepProg DrainWaitRootStepPre w e fuel st₀ s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (WordEncoding.encode (α := DrainWaitEnv × WaitListEnv))
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_drainWaitRootStep
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ =>
      one_le_memoryCost_bind_right fun _ _ =>
        one_le_memoryCost_bind_right fun _ _ =>
          one_le_memoryCost_bind_left (memoryCost_drainLocateAnc_pos _ _)

/-- Non-exposed outer waiting-list drain loop: pops `a.count` entries from `a.we0`, walks each
down its strict-ancestor chain, records its external slot in `extTab[0 .. a.count - 1]`, emits its
primitive item tuple starting at `a.emit0`, and returns the final item-buffer cursor
(`cost ≤ drainWaitRootStepCost P ℓ₀ * wl₀.entries.length` canonically). -/
def drainWaitRootLoopGenProg (a : DrainWaitRootArgs) : Memory.Prog ℕ := do
  let out ← drainWaitRootIterProg (((a.env, a.we0), (0, a.emit0)), a.count)
  pure out.2

/-- Non-exposed safety precondition for `drainWaitRootLoopGenProg`, discharged canonically by
`drainWaitRootLoop_spec`. -/
def DrainWaitRootLoopPre (w : ℕ) (a : DrainWaitRootArgs) (s : Memory.State) : Prop :=
  iterationSafe drainWaitRootStepProg DrainWaitRootStepPre w (a.env, a.we0) a.count (0, a.emit0) s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`drainWaitRootLoopGenProg`. -/
theorem realizesBounded_drainWaitRootLoopGen :
    RealizesBounded .exact drainWaitRootLoopGenProg WordEncoding.encode WordEncoding.encode
      DrainWaitRootLoopPre (fun _ _ => 0) := by
  realize [realizesBounded_drainWaitRootIter]
  exact h

/-! ## Section 3: Canonical Frame and Specification (`drainWaitRootLoop_spec`) -/

/-- Unbounded bitstream-slice agreement between `mem` and `mem₀` outside the ancestor waiting lists
`2 ≤ m ≤ ℓ₀` of `u₀`, the item-buffer window `buf[accLen .. accLen + wLen)`, and the
external-table window `extTab[0 .. wLen)`. -/
@[expose] def DrainRootFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ accLen wLen : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (mem₀ mem : ℕ → ℕ) : Prop :=
  ∀ off width,
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let buf := canonicalItemBuf h w base
    let extOff := workRootOverflowSlotsOffOf P
    (∀ (m : ℕ) (_ : 2 ≤ m) (hm_le : m ≤ ℓ₀),
      let wem := nodeWaitEnv P w tl.mm.streamBase m (P.ancestorAt hm_le u₀).val
      off + width ≤ wem.waitBitOff ∨ wem.waitBitOff + waitSliceBits wem ≤ off) →
    (off + width ≤ itemSlotBitOff buf accLen ∨ itemSlotBitOff buf (accLen + wLen) ≤ off) →
    (off + width ≤ extOff ∨ extOff + wLen * (4 * descFieldBits P) ≤ off) →
    readBitsAt tl.mm.streamBase off width w mem = readBitsAt tl.mm.streamBase off width w mem₀

private structure DrainRegionBounds (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base accLen wLen : ℕ) : Prop where
  alt_w : altSeedRegionOffOf (canonicalSchedule h) ≤ waitRegionOffOf (canonicalSchedule h)
  w_m : waitRegionOffOf (canonicalSchedule h) ≤ metaRegionOffOf (canonicalSchedule h)
  meta_wth : metaRegionOffOf (canonicalSchedule h) ≤ workTmpHdrOffOf (canonicalSchedule h)
  wth_ra : workTmpHdrOffOf (canonicalSchedule h) ≤ workRadixArrOffOf (canonicalSchedule h)
  meta_wp : metaRegionOffOf (canonicalSchedule h) ≤ workPathOffOf (canonicalSchedule h)
  meta_lt_fbo : metaRegionOffOf (canonicalSchedule h) < forestBitOffOf (canonicalSchedule h)
  meta_it : metaRegionOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  meta_ext : metaRegionOffOf (canonicalSchedule h) ≤
    workRootOverflowSlotsOffOf (canonicalSchedule h)
  ra_it : workRadixArrOffOf (canonicalSchedule h) ≤
    itemSlotBitOff (canonicalItemBuf h w base) accLen
  it_end_ext : itemSlotBitOff (canonicalItemBuf h w base) (accLen + wLen) ≤
    workRootOverflowSlotsOffOf (canonicalSchedule h)
  ext_end_fbo : workRootOverflowSlotsOffOf (canonicalSchedule h) +
    wLen * (4 * descFieldBits (canonicalSchedule h)) ≤ forestBitOffOf (canonicalSchedule h)
  wLen_le_fbo :
    1 ≤ descFieldBits (canonicalSchedule h) → wLen ≤ forestBitOffOf (canonicalSchedule h)
  slot_in_win : ∀ k < wLen,
    let buf := canonicalItemBuf h w base
    itemSlotBitOff buf accLen ≤ itemSlotBitOff buf (accLen + k) ∧
    itemDoneBitOff buf (accLen + k) ≤ itemSlotBitOff buf (accLen + wLen) ∧
    (k + 1) * (4 * descFieldBits (canonicalSchedule h)) ≤
      wLen * (4 * descFieldBits (canonicalSchedule h))

private theorem drain_region_bounds {w base accLen wLen : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hcap : accLen + wLen ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    DrainRegionBounds h w base accLen wLen := by
  have hro := canonical_region_order h
  have hwo := canonical_prePassWorkOrder h
  have hm_wth := hro.m_s3.trans (hro.s3_l2.trans (hro.l2_lsh.trans hro.lsh_lt_wth.le))
  have hwth_wp : workTmpHdrOffOf (canonicalSchedule h) ≤ workPathOffOf (canonicalSchedule h) :=
    Nat.le_add_right _ _
  have hwth_ra := hwth_wp.trans ((Nat.le_add_right _ _).trans hwo.path_radix)
  have hm_it := (hm_wth.trans hwth_ra).trans hwo.radix_items
  have hit_ext := (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf _ hcap).trans hwo.bucket_ext
  have hext_max := hwo.ext_forest
  have hext_fbo : workRootOverflowSlotsOffOf (canonicalSchedule h) +
      wLen * (4 * descFieldBits (canonicalSchedule h)) ≤ forestBitOffOf (canonicalSchedule h) := by
    stride_omega
  refine ⟨hro.alt_w, hro.w_m, hm_wth, hwth_ra, hm_wth.trans hwth_wp,
    (hm_wth.trans hwth_wp).trans_lt hro.wth_fbo, hm_it,
    hm_it.trans ((Nat.le_add_right _ _).trans hit_ext),
    hwo.radix_items.trans (Nat.le_add_right _ _), hit_ext, hext_fbo,
    fun hfb => (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) hfb)).trans
      ((Nat.le_add_left _ _).trans hext_fbo),
    fun k hk => ?_⟩
  dsimp only [itemSlotBitOff, itemDoneBitOff, canonicalItemBuf]
  refine ⟨by stride_omega, by stride_omega, by stride_omega⟩

private theorem DrainRootFrame.trans {w base ℓ₀ accLen wLen : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (h₁ : DrainRootFrame h w base ℓ₀ accLen wLen u₀ mem₀ mem₁)
    (h₂ : DrainRootFrame h w base ℓ₀ accLen wLen u₀ mem₁ mem₂) :
    DrainRootFrame h w base ℓ₀ accLen wLen u₀ mem₀ mem₂ :=
  fun o wd hw hb he => (h₂ o wd hw hb he).trans (h₁ o wd hw hb he)

/-- Extend `DrainRootFrame` across a write confined to `buf[accLen + k]` (before its `done` bit)
and `extTab[k]` (`k < wLen`), also returning preservation of slices ending at or before
`metaRegionOffOf P`, slices ending at or before `itemSlotBitOff buf (accLen + k)`, and prior
external-table slices in `[extOff, extOff + k * (4 * descFieldBits P))`. -/
private theorem DrainRootFrame.step_slot {w base ℓ₀ accLen wLen k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {mem₀ mem mem' : ℕ → ℕ}
    (hf : DrainRootFrame h w base ℓ₀ accLen wLen u₀ mem₀ mem)
    (hrb : DrainRegionBounds h w base accLen wLen) (hk : k < wLen)
    (hout : ∀ off wd,
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w base
      let extOff := workRootOverflowSlotsOffOf P
      (off + wd ≤ itemSlotBitOff buf (accLen + k) ∨ itemDoneBitOff buf (accLen + k) ≤ off) →
      (off + wd ≤ extOff + k * (4 * descFieldBits P) ∨
        extOff + (k + 1) * (4 * descFieldBits P) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let extOff := workRootOverflowSlotsOffOf P
    DrainRootFrame h w base ℓ₀ accLen wLen u₀ mem₀ mem' ∧
    (∀ o wd, o + wd ≤ metaRegionOffOf P → readBitsAt sb o wd w mem' = readBitsAt sb o wd w mem) ∧
    (∀ o wd, o + wd ≤ itemSlotBitOff (canonicalItemBuf h w base) (accLen + k) →
      readBitsAt sb o wd w mem' = readBitsAt sb o wd w mem) ∧
    (∀ o wd, extOff ≤ o → o + wd ≤ extOff + k * (4 * descFieldBits P) →
      readBitsAt sb o wd w mem' = readBitsAt sb o wd w mem) := by
  obtain ⟨hlo, hhi, heh⟩ := hrb.slot_in_win k hk
  have hde := hhi.trans hrb.it_end_ext
  have hpi o wd (hb : o + wd ≤ _) := hout o wd (.inl hb)
    (.inl (hb.trans ((Nat.le_add_right _ _).trans (hde.trans (Nat.le_add_right _ _)))))
  exact ⟨hf.trans fun o wd _ hb he => hout o wd (by omega) (by omega),
    fun o wd hb => hpi o wd (hb.trans (hrb.meta_it.trans (Nat.le_add_right _ _))),
    hpi, fun o wd ha hb => hout o wd (.inr (hde.trans ha)) (.inl hb)⟩

/-- Extract `AgreesStaticWith`, agreement on `[metaRegionOffOf P, workRadixArrOffOf P)`,
preservation of every staged `workPath` field (`m ≤ depth`, `fld < 4`), and unbounded agreement at
or above `forestBitOffOf P` from `DrainRootFrame`. -/
theorem DrainRootFrame.regions {w base ℓ₀ accLen wLen : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hcap : accLen + wLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hfr : t.frontier = s₀.frontier) (hwf : Memory.WellFormed w t)
    (hf : DrainRootFrame h w base ℓ₀ accLen wLen u₀ s₀.mem t.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let sb := tl.mm.streamBase
    AgreesStaticWith h w base s₀ t ∧
    (∀ o wd, metaRegionOffOf P ≤ o → o + wd ≤ workRadixArrOffOf P →
      readBitsAt sb o wd w t.mem = readBitsAt sb o wd w s₀.mem) ∧
    (∀ m ≤ P.depth, ∀ fld < 4,
      readBitsAt sb (workPathBitOff (nodeSubEnvOf tl) m fld) (descFieldBits P) w t.mem =
        readBitsAt sb (workPathBitOff (nodeSubEnvOf tl) m fld) (descFieldBits P) w s₀.mem) ∧
    (∀ o wd, forestBitOffOf P ≤ o →
      readBitsAt sb o wd w t.mem = readBitsAt sb o wd w s₀.mem) := by
  intro P tl sb
  have hrb := drain_region_bounds (w := w) (base := base) h hcap
  have hra_ext : workRadixArrOffOf P ≤ workRootOverflowSlotsOffOf P :=
    (canonical_prePassWorkOrder h).radix_items.trans ((Nat.le_add_right _ _).trans hrb.it_end_ext)
  have hw_ra := hrb.w_m.trans (hrb.meta_wth.trans hrb.wth_ra)
  have hmid (o wd : ℕ) (ha : metaRegionOffOf P ≤ o) (hb : o + wd ≤ workRadixArrOffOf P) :=
    hf o wd (fun m h2m hm => Or.inr
        ((waitSlice_bounds_canonical P w sb m h2m (hm.trans hℓ₀) _).2.trans ha))
      (Or.inl (hb.trans hrb.ra_it)) (Or.inl (hb.trans hra_ext))
  exact
    ⟨⟨hfr, hwf, fun o wd hb => hf o wd
        (fun m h2m hm => Or.inl
          (hb.trans (waitSlice_bounds_canonical P w sb m h2m (hm.trans hℓ₀) _).1))
        (Or.inl (hb.trans (hw_ra.trans hrb.ra_it)))
        (Or.inl (hb.trans (hw_ra.trans hra_ext))),
      fun o wd ha hb => hmid o wd ha (hb.trans hrb.wth_ra)⟩,
     hmid,
     fun _ hm _ hf => match workPathBitOff_bounds h w base hm hf with
       | ⟨ha, hb, _⟩ => hmid _ _ (hrb.meta_wp.trans ha) hb,
     fun o wd ha => hf o wd
       (fun m h2m hm => Or.inr
         ((waitSlice_bounds_canonical P w sb m h2m (hm.trans hℓ₀) _).2.trans
           (hrb.meta_lt_fbo.le.trans ha)))
       (Or.inr (hrb.it_end_ext.trans ((Nat.le_add_right _ _).trans (hrb.ext_end_fbo.trans ha))))
       (Or.inr (hrb.ext_end_fbo.trans ha))⟩

/-- Semantic precondition bundle for `drainWaitRootLoop_spec` at subtree root `(ℓ₀, u₀)`
(`2 ≤ ℓ₀ ≤ depth`). -/
structure DrainWaitRootCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st_base : (canonicalSchedule h).TreeState) (counts_pre : ℕ → ℕ) (vals_pre : ℕ → ℕ → ℕ)
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (wl₀ : WaitingList ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
      ((canonicalSchedule h).waitCap ℓ₀))
    (acc₀ : List (EmittedRec (canonicalSchedule h))) (s_base s₀ : Memory.State) : Prop where
  /-- Base-state and entry-state root/payload context. -/
  base_ctx : DrainBaseCtx h w base padCard ℓ₀ (Nat.one_le_of_lt h2₀) scheme st_base counts_pre
    vals_pre u₀ s_base s₀
  /-- Four-Russians `clmul` table holds at `s₀` (descriptors and primary-bank seeds follow from
  `base_ctx.rep_base` and `base_ctx.agrees.low_bits`). -/
  clmul_rep : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w s₀.mem
  /-- Staged `workPath` field `0` stores the strict-ancestor node index at each `2 ≤ m < ℓ₀`. -/
  wp_nodes : ∀ (m : ℕ) (_ : 2 ≤ m) (hm_lt : m < ℓ₀),
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) m 0)
      (descFieldBits (canonicalSchedule h)) w s₀.mem =
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val
  /-- Per-level ID injectivity on active keys at every waiting-list level `2 ≤ m ≤ ℓ₀`. -/
  inj_le : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_le : m ≤ ℓ₀),
    Set.InjOn (st_base.seeds.idAt m (Nat.one_le_of_lt h2m) (hm_le.trans hℓ₀))
      (st_base.seeds.activeAt S_dom m (hm_le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hm_le u₀))
  /-- Subtree-root waiting list `wl₀` is represented at `(ℓ₀, u₀)` in `s₀.mem`. -/
  wl0_rep : WaitingListRep
    (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
    wl₀ s₀.mem
  /-- Subtree-root waiting list `wl₀` holds all active keys at `(ℓ₀, u₀)` with `sl < ℓ₀`. -/
  wl0_inv : WaitListActiveInv st_base.seeds S_dom sl ℓ₀ h2₀ hℓ₀ u₀ ∅ wl₀
  /-- Every strict-ancestor waiting list `2 ≤ m < ℓ₀` holds its full active waiting set in `s₀`. -/
  anc_init : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
    ∃ wl : WaitingList ((canonicalSchedule h).idBits m) ((canonicalSchedule h).idBits (m - 1))
        ((canonicalSchedule h).waitCap m),
      WaitingListRep
        (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase m
          ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val) wl s₀.mem ∧
      WaitListActiveInv st_base.seeds S_dom sl m h2m (hm_lt.le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀) ∅ wl
  /-- Every active key at `(ℓ₀, u₀)` with `sl y < ℓ₀` is stored at `1 ≤ sl y` with `valOf y`. -/
  query_wait : ∀ y ∈ st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀, ∀ hsl_lt : sl y < ℓ₀,
    ∃ hsl1 : 1 ≤ sl y,
      st_base.nodeQuery scheme (sl y) hsl1 (hsl_lt.le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hsl_lt.le u₀)
        (st_base.seeds.idAt (sl y) hsl1 (hsl_lt.le.trans hℓ₀) y) =
        some (st_base.seeds.quotAt (sl y) hsl1 (hsl_lt.le.trans hℓ₀) y, valOf y)
  /-- Existing emitted prefix `acc₀` is valid in `s₀.mem`. -/
  acc_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ st_base.seeds u₀ s₀.mem acc₀
  /-- Appending `wl₀.entries.length` items fits in `workMaxSubtreeItems P`. -/
  emit_cap : acc₀.length + wl₀.entries.length ≤ workMaxSubtreeItems (canonicalSchedule h)

/-- Postcondition of `drainWaitRootLoop_spec` after draining all `wl₀.entries.length` entries from
`WaitingList(ℓ₀, u₀)`. -/
structure DrainWaitRootPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_base : (canonicalSchedule h).TreeState) (vals_pre : ℕ → ℕ → ℕ)
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (wl₀ : WaitingList ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
      ((canonicalSchedule h).waitCap ℓ₀))
    (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (s_base s₀ : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Returned cursor equals `acc₀.length + wl₀.entries.length`. -/
  result_eq : res = acc₀.length + wl₀.entries.length
  /-- Static-region agreement with `s_base` (including frontier and `Memory.WellFormed w`). -/
  agrees : AgreesStaticWith h w base s_base s'
  /-- `SeedsAndDescReady` holds at `s'`. -/
  ready : SeedsAndDescReady h w base st_base.seeds s'.mem
  /-- Subtree-root waiting list `(ℓ₀, u₀)` is now empty. -/
  wl0_empty :
    let P := canonicalSchedule h
    WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
      (WaitingList.empty (P.idBits ℓ₀) (P.idBits (ℓ₀ - 1)) (P.waitCap ℓ₀)) s'.mem
  /-- Every strict-ancestor waiting list `2 ≤ m < ℓ₀` has the full waiting set `W_set` drained. -/
  anc_ok :
    let W_set := (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x => sl x < ℓ₀
    ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
      AncWaitAt h w base ℓ₀ hℓ₀ st_base.seeds S_dom sl u₀ m h2m hm_lt W_set s₀.mem s'.mem
  /-- Drained key list `ys` in exact head-pop order with emitted prefix and `DrainedExtPrefix`. -/
  drained :
    let P := canonicalSchedule h
    let W_set := (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x => sl x < ℓ₀
    ∃ ys : List (Fin P.paddedUniv),
      ys.Nodup ∧ ys.length = wl₀.entries.length ∧ ys.toFinset = W_set ∧
      EmitPrefixOk h w base ℓ₀ hℓ₀ st_base.seeds u₀ s'.mem
        (acc₀ ++ drainedEmitRecs P ℓ₀ valOf ys) ∧
      DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre s_base.mem s'.mem u₀ sl valOf ys ∧
      ys.map (st_base.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) = wl₀.entries.map Prod.fst
  /-- Unbounded disjoint-slice preservation relative to `s₀`. -/
  outside_eq : DrainRootFrame h w base ℓ₀ acc₀.length wl₀.entries.length u₀ s₀.mem s'.mem

private structure DrainRootInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (st_base : (canonicalSchedule h).TreeState) (vals_pre : ℕ → ℕ → ℕ)
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (wl₀ : WaitingList ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
      ((canonicalSchedule h).waitCap ℓ₀))
    (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (s_base s₀ : Memory.State) (k : ℕ) (cur : ℕ × ℕ) (t : Memory.State) : Prop where
  cur_eq : cur = (k, acc₀.length + k)
  fr_eq : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  ready : SeedsAndDescReady h w base st_base.seeds t.mem
  frame : DrainRootFrame h w base ℓ₀ acc₀.length wl₀.entries.length u₀ s₀.mem t.mem
  state :
    let P := canonicalSchedule h
    let W_set := (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x => sl x < ℓ₀
    ∃ (ys : List (Fin P.paddedUniv))
      (wl : WaitingList (P.idBits ℓ₀) (P.idBits (ℓ₀ - 1)) (P.waitCap ℓ₀)),
      ys.Nodup ∧ ys.length = k ∧ ys.toFinset ⊆ W_set ∧
      WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
        wl t.mem ∧
      wl.entries.length = wl₀.entries.length - k ∧
      WaitListActiveInv st_base.seeds S_dom sl ℓ₀ h2₀ hℓ₀ u₀ ys.toFinset wl ∧
      ys.map (st_base.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) ++ wl.entries.map Prod.fst =
        wl₀.entries.map Prod.fst ∧
      (∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
        AncWaitAt h w base ℓ₀ hℓ₀ st_base.seeds S_dom sl u₀ m h2m hm_lt ys.toFinset s₀.mem
          t.mem) ∧
      EmitPrefixOk h w base ℓ₀ hℓ₀ st_base.seeds u₀ t.mem
        (acc₀ ++ drainedEmitRecs P ℓ₀ valOf ys) ∧
      DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre s_base.mem t.mem u₀ sl valOf ys

section LoopSpec

open TreeSchedule (ancestorAt_refl)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

variable {w base padCard ℓ₀ : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme
    (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st_base : (canonicalSchedule h).TreeState} {counts_pre : ℕ → ℕ} {vals_pre : ℕ → ℕ → ℕ}
  {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {wl₀ : WaitingList ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
    ((canonicalSchedule h).waitCap ℓ₀)}
  {acc₀ : List (EmittedRec (canonicalSchedule h))} {s_base s₀ : Memory.State}

private theorem drain_step_inv {res : ℕ} {t s₁ s₂ s₄ : Memory.State}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)}
    {wl wl' : WaitingList ((canonicalSchedule h).idBits ℓ₀) ((canonicalSchedule h).idBits (ℓ₀ - 1))
      ((canonicalSchedule h).waitCap ℓ₀)}
    {y : Fin (canonicalSchedule h).paddedUniv} {hsl1 : 1 ≤ sl y} {hsl_lt : sl y < ℓ₀}
    {wk : DrainWalkOut} {lc : DrainLocOut}
    (hrb : DrainRegionBounds h w base acc₀.length wl₀.entries.length)
    (hk : ys.length < wl₀.entries.length) (hfr₂ : s₂.frontier = s₀.frontier)
    (hf₂ : DrainRootFrame h w base ℓ₀ acc₀.length wl₀.entries.length u₀ s₀.mem s₂.mem)
    (hnd : ys.Nodup)
    (hsub : ys.toFinset ⊆ (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x => sl x < ℓ₀)
    (hy_W : y ∈ (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x => sl x < ℓ₀)
    (hy_nD : y ∉ ys.toFinset) (hwl_len : wl.entries.length = wl₀.entries.length - ys.length)
    (hcons : wl.entries = (st_base.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ y,
      st_base.seeds.idAt (ℓ₀ - 1) (Nat.le_sub_one_of_lt h2₀) ((Nat.sub_le ℓ₀ 1).trans hℓ₀) y) ::
      wl'.entries)
    (hinv' : WaitListActiveInv st_base.seeds S_dom sl ℓ₀ h2₀ hℓ₀ u₀ (insert y ys.toFinset) wl')
    (hpref : ys.map (st_base.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) ++
      wl.entries.map Prod.fst = wl₀.entries.map Prod.fst)
    (hrep₁ : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val)
      wl' s₁.mem)
    (hwe0 :
      let we0 := nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val
      we0.waitBitOff + waitSliceBits we0 ≤ metaRegionOffOf (canonicalSchedule h))
    (hfrm₁ : ∀ o wd,
      let we0 := nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val
      (o + wd ≤ we0.waitBitOff ∨ we0.waitBitOff + waitSliceBits we0 ≤ o) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t.mem)
    (hacc : EmitPrefixOk h w base ℓ₀ hℓ₀ st_base.seeds u₀ t.mem
      (acc₀ ++ drainedEmitRecs (canonicalSchedule h) ℓ₀ valOf ys))
    (hdr : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre s_base.mem t.mem u₀ sl valOf ys)
    (hp₂ : DrainWalkPost h w base ℓ₀ hℓ₀ st_base.seeds S_dom ys.toFinset sl u₀ y hsl1 hsl_lt
      s₀.mem s₁ wk s₂)
    (hp₃ : DrainLocPost h w base ℓ₀ (sl y) hℓ₀ hsl1 hsl_lt st_base vals_pre u₀ y (valOf y)
      s_base.mem s₂ lc s₂)
    (hp₄ : DrainWriteEmitPost h w base ℓ₀ (sl y) ys.length (acc₀.length + ys.length) lc.sExt hℓ₀
      hsl1 hsl_lt st_base.seeds u₀ y (valOf y) s₂ res s₄) :
    DrainRootInv h w base ℓ₀ h2₀ hℓ₀ st_base vals_pre S_dom sl valOf u₀ wl₀ acc₀ s_base s₀
      (ys.length + 1) (ys.length + 1, res) s₄ := by
  obtain ⟨hf₄, hbl, hpi, hpe⟩ := hf₂.step_slot hrb hk hp₄.outside_eq
  have hge o wd (ha : metaRegionOffOf (canonicalSchedule h) ≤ o) := (hp₂.outside_eq o wd
    (AncWaitDisj.of_outside hℓ₀ (.inr ha))).trans (hfrm₁ o wd (.inr (hwe0.trans ha)))
  have hfs : (ys ++ [y]).toFinset = insert y ys.toFinset := by grind [List.mem_toFinset]
  exact ⟨by grind [hp₄.coord.result_eq], hp₄.coord.frontier_eq.trans hfr₂, hp₄.coord.wf,
    hp₄.coord.ready, hf₄, ys ++ [y], wl',
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton y, by grind [List.mem_toFinset]⟩, by grind,
    hfs ▸ Finset.insert_subset hy_W hsub, (hrep₁.congr fun o wd ha _ => hp₂.outside_eq o wd
      fun m h2 hm => .inr ((waitSlice_end_le _ w _ h2 (hm.le.trans hℓ₀) hm _).trans
        ((Nat.le_add_right _ _).trans ha))).congr fun o wd _ hb => hbl o wd (hb.trans hwe0),
    by grind, hfs ▸ hinv', by grind, fun m h2 hm => hfs ▸ (hp₂.anc_ok m h2 hm).congr fun o d _ b =>
      hbl o d (b.trans (waitSlice_bounds_canonical _ w _ m h2 (hm.le.trans hℓ₀) _).2),
    emitPrefixOk_snoc_drained hacc (fun o wd ha hb =>
      (hpi o wd hb).trans (hge o wd (hrb.meta_it.trans ha))) hp₄.emitted,
    hdr.snoc (fun o wd ha hb => (hpe o wd ha hb).trans (hge o wd (hrb.meta_ext.trans ha)))
      (DrainedExtInfo.of_loc_write hp₃ hp₄)⟩

private theorem drainWaitRootStep_spec {k : ℕ} {t : Memory.State} {cur : ℕ × ℕ}
    (hctx : DrainWaitRootCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_base counts_pre vals_pre
      S_dom sl valOf u₀ wl₀ acc₀ s_base s₀)
    (hpf : CanonicalPreForestCtx h w) (hU : U ≤ 2 ^ w)
    (hcap : acc₀.length + wl₀.entries.length ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hrb : DrainRegionBounds h w base acc₀.length wl₀.entries.length)
    (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hsd₀ : SeedsAndDescReady h w base st_base.seeds s₀.mem)
    (hcnt : readRootCount (canonicalTreeLayout h w base).fe s_base.mem
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val ≤
      (canonicalSchedule h).tableCap 1)
    (hinj0 : Set.InjOn (st_base.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀)
      (st_base.seeds.activeAt S_dom ℓ₀ hℓ₀ u₀))
    (hk : k < wl₀.entries.length)
    (hi : DrainRootInv h w base ℓ₀ h2₀ hℓ₀ st_base vals_pre S_dom sl valOf u₀ wl₀ acc₀
      s_base s₀ k cur t) :
    DrainWaitRootStepPre w ((canonicalDrainWaitEnv h w base ℓ₀ (Nat.one_le_of_lt h2₀) u₀,
      nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val),
      cur) t ∧
    Memory.FramedTriple w t (drainWaitRootStepProg
      ((canonicalDrainWaitEnv h w base ℓ₀ (Nat.one_le_of_lt h2₀) u₀,
        nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val),
        cur))
      (drainWaitRootStepCost (canonicalSchedule h) ℓ₀) (queryModSet h w base)
      (DrainRootInv h w base ℓ₀ h2₀ hℓ₀ st_base vals_pre S_dom sl valOf u₀ wl₀ acc₀
        s_base s₀ (k + 1)) := by
  obtain ⟨rfl, hfr, hwf, hrd, hf₀, ys, wl, hnd, rfl, hsb, hrp, hwl, hiv, hp, hanc, hacc, hdr⟩ := hi
  have hfr_f := canonical_forest_frontier (hfr₀.trans_eq hfr.symm)
  have hwe0 := (waitSlice_bounds_canonical _ w 0 ℓ₀ h2₀ hℓ₀ u₀).2
  have hne := Finset.card_pos.mp ((Nat.sub_pos_of_lt hk).trans_eq (wl.card_dom.trans hwl).symm)
  obtain ⟨y, wl', hyW, hyn, hpop, hcons, hiv'⟩ := hiv.pop hinj0 hne
  obtain ⟨hya, hlt⟩ := Finset.mem_filter.mp hyW
  obtain ⟨h1, hqy⟩ := hctx.query_wait y hya hlt
  obtain ⟨_, s₁, hr₁, hs₁, hwp_eq, hmod₁, hp₁, hwf₁⟩ := ((waitPop_framedTriple (w := w) rfl hwf
    hrp (hwe0.trans_lt hrb.meta_lt_fbo) hfr_f hne).wellFormed hwf).exists_eq
  simp only [nodeWaitEnv, hpop] at hp₁
  obtain ⟨hfr₁, rfl, hrp₁, hfm₁⟩ := hp₁
  have hf₁ := hf₀.trans fun o d hw _ _ => hfm₁ o d (ancestorAt_refl _ u₀ ▸ hw ℓ₀ h2₀ le_rfl)
  obtain ⟨hagr₁, _, hwp₁, _⟩ := hf₁.regions hℓ₀ hcap (hfr₁.trans hfr) hwf₁
  obtain ⟨pwk, hwk_ft⟩ := drainAncWalk_spec hU (hfr_f.trans_eq hfr₁.symm) hwf₁
    (hsd₀.descRep.congr fun o _ hb => hagr₁.low_bits o _ (hb.trans hpf.desc_le_wait)) hℓ₀ u₀
    (fun m h2 hm => (hwp₁ m (hm.le.trans hℓ₀) 0 (by decide)).trans (hctx.wp_nodes m h2 hm))
    (fun m h2 hm => hctx.inj_le m h2 hm.le)
    (fun m h2 hm => (hanc m h2 hm).congr_of_wait_ne h2₀ hℓ₀ u₀ hm.ne hfm₁) hya hyn h1 hlt
  obtain ⟨wk, s₂, hr₂, hs₂, hwk_eq, hmod₂, hp₂⟩ := hwk_ft.exists_eq
  have hf₂ := hf₁.trans fun o wd hw _ _ => hp₂.outside_eq o wd fun m h2 hm => hw m h2 hm.le
  have hfr₂ := hp₂.frontier_eq.trans (hfr₁.trans hfr)
  obtain ⟨hagr₂, _, _, hhi₂⟩ := hf₂.regions hℓ₀ hcap hfr₂ hp₂.wf
  obtain ⟨plc, hlc_ft⟩ := drainLocateAnc_spec hℓ₀ h1 hlt
    (hctx.base_ctx.of_frame hagr₂ hhi₂) hqy hp₂.result_lvl hp₂.result_id hp₂.result_node
  obtain ⟨lc, s₃, hr₃, hs₃, hlc_eq, _, hp₃⟩ := hlc_ft.exists_eq
  obtain rfl : s₃ = s₂ := hp₃.state_eq
  have hsd₂ := hsd₀.congr (clmul_of_stream_modifies hU (hfr₀.trans_eq hfr.symm)
    hrd.clmulRep (hmod₁.trans hmod₂)) fun o wd hb => hagr₂.low_bits o wd (hb.trans hrb.alt_w)
  obtain ⟨pwe, hwe_ft⟩ := drainWriteAndEmit_spec (emitIdx := acc₀.length + ys.length) hU
    (hfr₀.trans_eq hfr₂.symm) hp₂.wf hsd₂ hℓ₀ u₀ h1 hlt (mem_activeAt_iff.mp hya).2 (valOf y)
    (hp₃.sExt_lt_tableCap fun _ => hcnt) (Nat.lt_add_right 2 (hk.trans_le wl₀.len_le)) (by omega)
  obtain ⟨_, _, _, _, hwe_eq, _, hp₄⟩ := hwe_ft.exists_eq
  rw [← hp₂.node_or_root, ← hp₂.result_id, ← hp₃.quot_eq, ← hp₃.val_eq] at pwe hwe_eq
  simp only [← hp₂.result_lvl] at pwe hwe_eq
  refine ⟨?_, ?_⟩
  · simp only [DrainWaitRootStepPre, canonicalDrainWaitEnv, mkDrainWaitEnv,
      mkCanonicalSlotDecodeCfg, canonicalEmitCoordEnv] at hr₃ hs₃ ⊢
    simp only [hr₁, hs₁, hr₂, hs₂, hr₃, hs₃]
    exact ⟨by omega, (Nat.le_trans hk (hrb.wLen_le_fbo hpf.fb_pos)).trans_lt hpf.fit_fbo,
      ⟨_, wl, rfl, hne, hrp, hwe0.trans_lt hrb.meta_lt_fbo, hpf.fit_fbo, hfr_f⟩, pwk, plc, pwe⟩
  · have hcost : drainStepDownCost (canonicalSchedule h) wk.lvl ℓ₀ ≤ drainStepDownCost _ 1 ℓ₀ :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (h1.trans_eq hp₂.result_lvl.symm))
    replace hwp_eq := hwp_eq.frame_mono (S' := queryModSet h w base) Set.subset_union_right
    replace hwk_eq := hwk_eq.frame_mono (S' := queryModSet h w base) Set.subset_union_right
    dsimp only [drainWaitRootStepProg, drainWaitRootStepCost]
    framed_walk
    exact drain_step_inv hrb hk hfr₂ hf₂ hnd hsb hyW hyn hwl hcons hiv' hp hrp₁ hwe0 hfm₁ hacc hdr
      hp₂ hp₃ hp₄

/-- Canonical specification for `drainWaitRootLoopGenProg`: pops all `wl₀.entries.length` entries
from `WaitingList(ℓ₀, u₀)` (`2 ≤ ℓ₀ ≤ depth`), walks each down its strict-ancestor chain, records
its external slot in `extTab[0 .. wLen - 1]`, and appends the `wLen` harvested items starting at
`buf[acc₀.length]` (`cost ≤ drainWaitRootStepCost P ℓ₀ * wl₀.entries.length`, frame
`Ops.queryModSet h w base`). -/
theorem drainWaitRootLoop_spec
    (hctx : DrainWaitRootCtx h w base padCard ℓ₀ h2₀ hℓ₀ scheme st_base counts_pre vals_pre
      S_dom sl valOf u₀ wl₀ acc₀ s_base s₀) :
    let P := canonicalSchedule h
    let arg : DrainWaitRootArgs :=
      ⟨canonicalDrainWaitEnv h w base ℓ₀ (Nat.one_le_of_lt h2₀) u₀,
        nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase ℓ₀ u₀.val,
        acc₀.length, wl₀.entries.length⟩
    DrainWaitRootLoopPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (drainWaitRootLoopGenProg arg)
      (drainWaitRootStepCost P ℓ₀ * wl₀.entries.length) (queryModSet h w base)
      (DrainWaitRootPost h w base ℓ₀ h2₀ hℓ₀ st_base vals_pre S_dom sl valOf u₀ wl₀ acc₀
        s_base s₀) := by
  have bc := hctx.base_ctx
  have hrb := drain_region_bounds (w := w) (base := base) h hctx.emit_cap
  have hsd₀ := (SeedsAndDescReady.of_treeMemRep bc.rep_base).congr hctx.clmul_rep
    fun o wd hb => bc.agrees.low_bits o wd (hb.trans hrb.alt_w)
  have ⟨_, hcb, _⟩ := bc.rep_base.rootRep
  simp only [drainWaitRootLoopGenProg, drainWaitRootIterProg, bind_pure_comp]
  refine (FramedTriple.iterate _ ⟨rfl, rfl, bc.agrees.wf, hsd₀, fun _ _ _ _ _ => rfl,
      [], wl₀, .nil, rfl, Finset.empty_subset _, hctx.wl0_rep, Nat.sub_zero _, hctx.wl0_inv, rfl,
      fun m h2m hm => match hctx.anc_init m h2m hm with | ⟨_, r, i⟩ => AncWaitAt.of_empty r i,
      (List.append_nil acc₀).symm ▸ hctx.acc_ok, fun _ hi => nomatch hi⟩
    (fun _ hk _ _ hi _ => drainWaitRootStep_spec hctx (canonical_preForest_ctx h bc.u_le) bc.u_le
      hctx.emit_cap hrb (bc.fr_base.trans_eq bc.agrees.fr_eq.symm) hsd₀
      (rootCount_le_tc hcb (Fin.isLt _)) (ancestorAt_refl _ u₀ ▸ hctx.inj_le ℓ₀ h2₀ le_rfl) hk hi)
    fun _ _ hi _ => ?_).imp_right (FramedTriple.map Prod.snd)
  obtain ⟨ys, wl, hnd, hlen, hsub, hrep, hwl_len, hinv, hp, hanc, hacc, hdr⟩ := hi.state
  have hnil := List.eq_nil_of_length_eq_zero (hwl_len.trans (Nat.sub_self _))
  obtain ⟨hweq, hys⟩ := hinv.eq_empty_of_nil hsub hnil
  exact ⟨congrArg Prod.snd hi.cur_eq, bc.agrees.trans (hi.frame.regions hℓ₀ hctx.emit_cap
    hi.fr_eq hi.wf).1, hi.ready, by simpa only [← hweq] using hrep,
    fun m h2m hm => hys ▸ hanc m h2m hm, ⟨ys, hnd, hlen, hys, hacc, hdr, by grind⟩, hi.frame⟩

end LoopSpec

/-! ## Section 4: Closed Non-Vacuity Witnesses -/

private def witnessEmptyTreeState (P : TreeSchedule) (sd : P.SeedAssignment) : P.TreeState :=
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let hnl_le : P.nLow P.depth ≤ 2 ^ P.idBits P.depth :=
    (ite_eq_right (Nat.ne_of_gt h1d)).trans_le
      ((Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans
        (P.nHigh_le_two_pow_idBits P.depth h1d le_rfl)))
  let hhdr_pos : 0 < Minimap.headerUniv (2 ^ P.idBits P.depth) (P.nLow P.depth)
      (P.quotUniv P.depth * P.valBound) (P.nLow P.depth) :=
    Nat.mul_pos (Nat.choose_pos hnl_le)
      (Nat.pow_pos (Spillover.spillUniv_pos (Nat.mul_pos (P.quotUniv_pos P.depth) P.val_pos) _))
  { topSeed := sd.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
    roots := fun u => ⟨sd.seed 1 h1d u, StorageTable.empty _ _ (P.quotUniv_pos 1) P.val_pos⟩
    inner := fun ℓ _ hlt u => ⟨sd.seed ℓ hlt.le u, WaitingList.empty _ _ _,
      StorageTable.empty _ _ (P.quotUniv_pos ℓ) P.val_pos⟩
    leaves := fun u => ⟨⟨sd.seed P.depth le_rfl u, WaitingList.empty _ _ _, ⟨0, hhdr_pos⟩⟩,
      fun _ => ⟨0, Nat.two_pow_pos _⟩⟩
    sentCount := 0 }

private theorem witness_root_insert_one {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s₀ : Memory.State}
    (hv₀ : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe s₀)
    (hwf₀ : Memory.WellFormed w s₀) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (id1 : Fin (2 ^ (canonicalSchedule h).idBits 1))
    (q1 : Fin ((canonicalSchedule h).quotUniv 1)) (vy : Fin (canonicalSchedule h).valBound) :
    let fe := (canonicalTreeLayout h w 0).fe
    ∃ (s₁ : Memory.State) (vals : ℕ → ℕ → ℕ) (sExt : ℕ),
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      RootForestCoreRep h fe vals s₁.mem ∧ sExt < readRootCount fe s₁.mem u₁.val ∧
      sExt = 0 ∧ rootMapOf fe s₁.mem u₁.val id1.val = some sExt ∧
      vals u₁.val sExt = vy.val := by
  intro fe
  obtain ⟨_, s_i, _, _, _, _, hwf_i, hfr_i, _, hrep_i, _⟩ :=
    (rootInitAllGenProg_framedTriple hv₀ hwf₀ rfl).exists_eq
  obtain ⟨htc1, hpc1⟩ := canonical_root_caps_pos h
  obtain ⟨_, s₁, _, _, _, _, hwf₁, hfr₁, _, hrep₁, _⟩ :=
    (rootInsertGenProg_framedTriple (hv₀.of_frontier hfr_i.ge) hwf_i hrep_i u₁ id1 (q1, vy)
      (by
        rw [StorageTable.dom_empty, Finset.card_empty]
        exact htc1)
      (by simpa only [StorageTable.dom_empty] using Finset.notMem_empty id1)
      (by simpa only [StorageTable.dom_empty, Finset.card_empty, Finset.sum_const_zero,
        Nat.zero_add] using hpc1)).exists_eq
  have ⟨vals, hcore₁, hq_tbl⟩ := hrep₁
  have hqm := hq_tbl u₁ id1
  rw [Function.update_self, StorageTable.query_insert, Function.update_self] at hqm
  rcases hmap : rootMapOf (canonicalTreeLayout h w 0).fe s₁.mem u₁.val id1.val with _ | sExt
  · simp only [hmap, Option.map_some, Option.map_none, reduceCtorEq] at hqm
  rw [hmap] at hqm
  have hs_cnt := (of_rootMapPrefix_eq_some hmap).1
  have hcnt1 : readRootCount fe s₁.mem u₁.val = 1 := by
    rw [hrep₁.count_eq_card_dom u₁, Function.update_self, StorageTable.dom_insert,
      StorageTable.dom_empty, Finset.card_insert_of_notMem (Finset.notMem_empty _),
      Finset.card_empty]
  exact ⟨s₁, vals, sExt, hwf₁, hfr₁.trans hfr_i, hcore₁, hs_cnt,
    Nat.lt_one_iff.mp (hcnt1 ▸ hs_cnt), hmap, (Prod.mk.inj (Option.some.inj hqm)).2.symm⟩

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s₁ s₂ : Memory.State) (st_base : (canonicalSchedule h).TreeState)
      (vals : ℕ → ℕ → ℕ) (x : Fin (canonicalSchedule h).paddedUniv)
      (vy : Fin (canonicalSchedule h).valBound),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let h2 : 2 ≤ P.depth := P.two_le_depth
      let u₀ := st_base.seeds.nodeAt 2 h2 x
      let u₁ := P.ancestorAt (by decide : 1 ≤ 2) u₀
      let dec := mkCanonicalSlotDecodeCfg h w 0 2 u₁.val u₀.val
      DrainedExtInfo h w 0 2 h2 st_base vals s₁.mem s₂.mem u₀ 0 x vy 1 ∧
      readExtSlotLvl dec s₂.mem 0 = 1 ∧
      ExtTabValid P dec 2 (readRootCount tl.fe s₁.mem u₁.val) 1 s₂.mem ∧
      readBitsAt tl.mm.streamBase
        (decodeSlotOff dec s₂.mem (packSlotCode (P.idBits 2 / 4) (P.depth + 1) 0 0))
        (valLowBitsOf h) w s₂.mem = 1 % 2 ^ valLowBitsOf h := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, _, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have h2 : 2 ≤ P.depth := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt h2
  have hpf := canonical_preForest_ctx h (le_refl (2 ^ w))
  let st_base := witnessEmptyTreeState P (extractAllSeeds P 0 tl.mm.streamBase P.cap w s₀.mem)
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  let vy : Fin P.valBound :=
    ⟨1, (Nat.one_lt_two_pow hpf.w_pos.ne').trans_eq (canonicalSchedule_valBound h).symm⟩
  let u₀ := st_base.seeds.nodeAt 2 h2 x
  let u₁ := P.ancestorAt (by decide : 1 ≤ 2) u₀
  let id1 := st_base.seeds.idAt 1 le_rfl h1d x
  obtain ⟨s₁, vals, sExt, hwf₁, hfr₁, hcore₁, hs_cnt, hs0, hmap, hv_eq⟩ :=
    witness_root_insert_one h (canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hfr₀)
      hwf₀ u₁ id1 (st_base.seeds.quotAt 1 le_rfl h1d x) vy
  have h1_fb : 1 < 2 ^ descFieldBits P := Nat.one_lt_two_pow (Nat.ne_of_gt hpf.fb_pos)
  obtain ⟨_, hwe_ft⟩ := writeExtEntry_canonical_spec (ℓ₀ := 2) (rootU1 := u₁.val)
    (subRoot := u₀.val) (idx := 0) le_rfl
    (canonical_forest_frontier (hfr₀.trans_eq hfr₁.symm)) hwf₁ hpf.wm_pos ⟨1, sExt, 1, id1.val⟩
    h1_fb (lt_of_eq_of_lt hs0 (Nat.two_pow_pos _)) h1_fb
    (id1.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos
      (canonical_idBits_le_descFieldBits h le_rfl h1d).2))
  obtain ⟨_, s₂, _, _, _, _, hp₂⟩ := hwe_ft.exists_eq
  have hcap1 : 0 + 1 ≤ workMaxSubtreeItems P := by simpa only [Nat.zero_add] using hpf.wm_pos
  obtain ⟨hfrm, _, _, hpe⟩ := DrainRootFrame.step_slot (ℓ₀ := 2) (u₀ := u₀)
    (fun _ _ _ _ _ => rfl) (drain_region_bounds h hcap1) Nat.zero_lt_one
    (fun o wd _ he => hp₂.outside_eq o wd he)
  obtain ⟨_, _, _, hhi⟩ := hfrm.regions h2 hcap1 hp₂.frontier_eq hp₂.wf
  obtain ⟨ho1, ho2, ho3, ho4, _⟩ := rootOff_le tl.fe
  have hpool₂ := rootPool_mem_congr hcore₁.pool fun o wd ha =>
    hhi o wd ((ho1.trans (ho2.trans (ho3.trans ho4))).trans ha)
  have hd : DrainedExtInfo h w 0 2 h2 st_base vals s₁.mem s₂.mem u₀ 0 x vy 1 :=
    DrainedExtInfo.congr ⟨le_rfl, Nat.one_lt_two,
      fun _ => ⟨sExt, hs_cnt, hmap, hv_eq, hp₂.read_eq⟩,
      fun h2m => absurd h2m (by decide)⟩ (fun _ _ _ _ => rfl)
  have hdr : DrainedExtPrefix h w 0 2 h2 st_base vals s₁.mem s₂.mem u₀ (fun _ => 1)
      (fun _ => vy) [x] :=
    DrainedExtPrefix.snoc (ys := []) (mem := s₁.mem) (fun _ hi => nomatch hi) hpe hd
  have hext := extTabValid_of_drained (S_dom := {x}) (by decide) h2 u₀
    (fun _ _ _ a ha b hb _ =>
      (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha).1).trans
        (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb).1).symm)
    (List.nodup_singleton x) (show 1 ≤ 2 * P.delta 2 + 2 by omega)
    (fun y hy => TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨Finset.mem_singleton.mpr (List.mem_singleton.mp hy),
        congrArg _ (List.mem_singleton.mp hy)⟩) hdr
  have hu₁ : u₁.val < tl.fe.numRoots := u₁.isLt
  exact ⟨L, h, s₁, s₂, st_base, vals, x, vy, hd, hd.readExtSlotLvl_eq, hext,
    drainedExtInfo_decodeLowBits_eq hd (Nat.add_pos_right _ Nat.two_pos)
      (fun _ => ⟨le_rfl, _, hpool₂, by rw [rootCountsOf, ite_eq_left hu₁]⟩)
      (fun h2m => absurd h2m (by decide))⟩

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s₁ : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₀ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      let dec := mkCanonicalSlotDecodeCfg h w 0 3 0 0
      let ie := nodeInnerTableEnv h w tl.mm.streamBase 2 0
      let arg0 : DrainWaitRootArgs :=
        ⟨canonicalDrainWaitEnv h w 0 3 (by decide) u₀,
          nodeWaitEnv P w tl.mm.streamBase 3 0, 3, 0⟩
      WordEncoding.width DrainWaitRootArgs = 79 ∧
      decodeSlotOff dec s₁.mem (packSlotCode (P.idBits 3 / 4) (P.depth + 1) 0 0) =
        ie.payloadBitOff + 0 * (ie.quotBits + ie.valBits) + ie.quotBits ∧
      DrainWaitRootLoopPre w arg0 s₁ ∧
      Memory.FramedTriple w s₁ (drainWaitRootLoopGenProg arg0) 0 ∅
        (fun r t => r = 3 ∧ t = s₁) := by
  obtain ⟨L, h, s₀, hd4, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hpf := canonical_preForest_ctx h (le_refl (2 ^ w))
  have h3d : 3 ≤ P.depth := le_trans (by decide) hd4
  have h2_fb : 2 < 2 ^ descFieldBits P :=
    (show 2 < P.depth + 1 by omega).trans
      ((canonical_slotCode_parts_lt_shiftBits h (by decide) h3d).depth_succ_lt.trans_le
        (Nat.pow_le_pow_right Nat.two_pos ((Nat.div_le_self _ 4).trans
          (canonical_idBits_le_descFieldBits h (by decide) h3d).2)))
  obtain ⟨_, hwe_ft⟩ := writeExtEntry_canonical_spec (ℓ₀ := 3) (rootU1 := 0) (subRoot := 0)
    (idx := 0) le_rfl (canonical_forest_frontier hfr₀) hwf₀ hpf.wm_pos ⟨2, 0, 1, 0⟩
    h2_fb (Nat.two_pow_pos _) (Nat.lt_trans Nat.one_lt_two h2_fb) (Nat.two_pow_pos _)
  obtain ⟨_, s₁, _, _, _, _, hp₁⟩ := hwe_ft.exists_eq
  have hcap1 : 0 + 1 ≤ workMaxSubtreeItems P := by simpa only [Nat.zero_add] using hpf.wm_pos
  obtain ⟨hfrm, _, _, _⟩ := DrainRootFrame.step_slot (ℓ₀ := 3) (u₀ := ⟨0, P.numNodes_pos 3⟩)
    (fun _ _ _ _ _ => rfl) (drain_region_bounds h hcap1) Nat.zero_lt_one
    (fun o wd _ he => hp₁.outside_eq o wd he)
  obtain ⟨hagr, _, _, _⟩ := hfrm.regions h3d hcap1 hp₁.frontier_eq hp₁.wf
  have hdesc₁ := hdesc₀.congr fun o _ hb => hagr.low_bits o _ (hb.trans hpf.desc_le_wait)
  have hj : readExtSlotLvl (mkCanonicalSlotDecodeCfg h w 0 3 0 0) s₁.mem 0 = 2 :=
    congrArg ExtEntry.jExt hp₁.read_eq
  have hs : readExtSlotIdx (mkCanonicalSlotDecodeCfg h w 0 3 0 0) s₁.mem 0 = 0 :=
    congrArg ExtEntry.sExt hp₁.read_eq
  have hoff := (decodeSlotOff_canonical_ext (w := w) (base := 0) (ℓ₀ := 3) (rootU1 := 0) (u₀ := 0)
    h (Nat.two_pow_pos _)).2 (le_of_eq hj.symm) (hj.trans_le (le_trans (by decide) hd4)) hdesc₁
  dsimp only at hoff
  rw [hj, hs, Nat.zero_shiftRight] at hoff
  exact ⟨L, h, s₁, rfl, hoff, trivial, by
    dsimp only [drainWaitRootLoopGenProg, drainWaitRootIterProg, iterate]
    rw [pure_bind]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩⟩

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (sd : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
      (wl' : WaitingList ((canonicalSchedule h).idBits 2) ((canonicalSchedule h).idBits 1)
        ((canonicalSchedule h).waitCap 2)),
      let P := canonicalSchedule h
      wl' = WaitingList.empty (P.idBits 2) (P.idBits 1) (P.waitCap 2) ∧
      WaitListActiveInv sd {x} (fun _ => 1) 2 le_rfl P.two_le_depth
        (sd.nodeAt 2 P.two_le_depth x) {x} wl' := by
  obtain ⟨L, h, s₀, _, _, _, _, _, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let sd := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w s₀.mem
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  have h2d := P.two_le_depth
  let emp := WaitingList.empty (P.idBits 2) (P.idBits 1) (P.waitCap 2)
  have hemp : emp.entries = [] := emp.entries_eq_nil_iff_dom_empty.mpr WaitingList.dom_empty
  have hwc : emp.entries.length + 1 ≤ P.waitCap 2 := by
    have hd2 := delta_pos_of_le_depth h h2d
    simp only [hemp, List.length_nil, TreeSchedule.waitCap, P]
    omega
  let wl := emp.push (sd.idAt 2 (by decide) h2d x) (sd.idAt 1 le_rfl (Nat.one_le_of_lt h2d) x) hwc
    (by simpa only [emp, WaitingList.dom_empty] using Finset.notMem_empty _)
  have hW : (sd.activeAt {x} 2 h2d (sd.nodeAt 2 h2d x)).filter (fun _ => 1 < 2) = {x} :=
    Finset.ext fun z => by
      simp only [Finset.mem_filter, TreeSchedule.SeedAssignment.mem_activeAt_iff,
        Finset.mem_singleton, Nat.one_lt_two, and_true, and_iff_left_iff_imp]
      rintro rfl
      rfl
  have hinv : WaitListActiveInv sd {x} (fun _ => 1) 2 le_rfl h2d (sd.nodeAt 2 h2d x) ∅ wl :=
    ⟨by
       simp only [wl, emp, WaitingList.dom_push, WaitingList.dom_empty, hW, Finset.sdiff_empty,
         Finset.image_singleton]
       rfl,
     fun z hz _ => by
       obtain rfl := Finset.mem_singleton.mp (hW ▸ hz)
       simp only [wl, WaitingList.lookup_push, Function.update_self]⟩
  obtain ⟨y, wl', hy_W, _, _, hcons, hinv'⟩ := hinv.pop (fun a ha b hb _ =>
    (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha).1).trans
      (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb).1).symm)
    (Finset.card_pos.mp (by simp only [wl.card_dom, wl, WaitingList.entries_push, hemp,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one]))
  obtain rfl := Finset.mem_singleton.mp (hW ▸ hy_W)
  have hwl'_nil : wl'.entries = [] := by
    simpa only [wl, WaitingList.entries_push, hemp, List.cons.injEq, true_and] using hcons.symm
  exact ⟨L, h, sd, x, wl', (hinv'.eq_empty_of_nil (Finset.singleton_subset_iff.mpr hy_W)
    hwl'_nil).1, hinv'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
