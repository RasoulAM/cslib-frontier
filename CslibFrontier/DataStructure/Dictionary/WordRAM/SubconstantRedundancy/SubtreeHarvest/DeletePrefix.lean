/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps.Delete
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Prefix Deletion Above a Rehashed Subtree Root (`SubtreeHarvest.DeletePrefix`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.3, Algorithm 3 `DeleteAndGetQuotient`, and Section 5.5, Algorithm 4 `Rehash`). Provides
the deterministic (`0` `rand` calls) Word-RAM prefix-deletion subroutine `deletePrefixAtGenProg`
for deleting a present padded key `z` ahead of a localized subtree rehash rooted at
`(ℓ₀, nodeAt ℓ₀ z)` with `2 ≤ ℓ₀ ≤ P.depth`.

Rather than duplicating the two-pass deletion loops, `deletePrefixAtGenProg` composes
`DeleteOps.recordKeyPathGenProg`, a read-only waiting-list probe at `ℓ₀` (`cost ≤ 158`: three
`workPathOff` reads costing `6`, `buildNodeWaitEnvGenProg` costing `144`, `waitLookupGenProg`
costing `6`, and an optional `waitPeekPrevGenProg` costing `2`), a single call to
`DeleteOps.deleteFromGenProg` at `m₀ = ℓ₀ - 1 < P.depth` (zero leaf-relocation rounds), a single
forward coordinate step `Ops.stepGlobalCoordFwdGenProg` (`cost ≤ maxEdgeCost P + 96`), and
`DeleteOps.nodeRemoveWaitSubGenProg` (`cost ≤ 162`). The fixed level-`ℓ₀` overhead is
`416 = 158 + 96 + 162` plus `maxEdgeCost P`.

## Main definitions

* `DeletePrefixArgs`, `encDeletePrefixArgs`: `68`-word argument record
  `(env, mmRep, lvl0, tag, idx)` and its faithful register encoding.
* `DeletePrefixOutput`, `encDeletePrefixOutput`: `6`-word output record
  `(rootU1, subRoot, mode0, yId0, yQ0, yVal)` and its faithful register encoding.
* `deletePrefixAtCost`: exposed memory-cost bound
  `P.depth * (maxEdgeCost P + 104) + deleteFromCost P (ℓ₀ - 1) rootCost 0 + (maxEdgeCost P + 416)`.
* `deletePrefixAtGenProg`, `DeletePrefixAtPre`: non-exposed prefix-deletion program and its
  non-exposed safety domain.
* `DeletePrefixPostBundle`: bundled postcondition extending
  `TreeSchedule.TreeState.DeletePreSplicePost` with `TreeMemRep`, returned coordinates, preserved
  `workPathOff` node/ID slices, and the `mode0 = 0` / `mode0 = 1` branch disjunction.

## Main results

* `realizesBounded_deletePrefixAtGen`: uniform parameter-free `RealizesBounded .exact` (`work = 0`)
  certificate for `deletePrefixAtGenProg`.
* `deletePrefixAt_spec`: canonical `DeletePrefixAtPre` and `Memory.FramedTriple` specification for
  `2 ≤ ℓ₀ ≤ P.depth` under `Fits w U` and `V < 2 ^ w`, with worst-case cost
  `deletePrefixAtCost P ℓ₀ (36 * P.rootSlabSize + 852)` and amortized cost
  `deletePrefixAtCost P ℓ₀ 1044` against `rootForestPot`.

## Implementation notes

* The forward step and `nodeRemoveWaitSubGenProg` run uniformly on the removed key `y` (`y = z` when
  `mode0 = 0`, the popped waiting-list head when `mode0 = 1`), matching the `mode0 = 1` cost bound
  while keeping `deletePrefixAtGenProg` branch-free after the read-only probe.
* Matching `TreeSchedule.TreeState.deleteAndGetQuotient_spec` and `DeleteOps.deleteFrom_spec`,
  `deletePrefixAt_spec` requires only strict lower-load slack
  `P.nLow j < #(activeAt (P.paddedDom d) j (nodeAt j z))` at levels `2 ≤ j ≤ ℓ₀` (no level-`0`
  cardinality bound or post-deletion ancestor-seed premise).
* A closing `private example` (reusing `Ops.exists_validRegime_three_le_depth`) unconditionally
  witnesses `realizesBounded_deletePrefixAtGen`, `3 ≤ P.depth`, `Fits w U`, `V < 2 ^ w`,
  leaf-round-free `deletePrefixAtCost` values at `ℓ₀ = 2` and `ℓ₀ = P.depth`, and concrete
  `embedReal 0` and `sentinelKey 0` keys; the `deletePrefixAt_spec` instantiations at `ℓ₀ = 2`
  (`tag = 0`) and `ℓ₀ = P.depth` (`tag = 1`) are conditional on `TreeMemRep`, `WellFormedPadded`,
  and the stated frontier, `Memory.WellFormed`, membership, and strict lower-load premises because
  `recordKeyPathGenProg` begins with coordinate routing requiring `ClmulTabRep`,
  `TrinomialParamsValid`, and encoded `LevelDesc` rows not constructed in this module.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.DynamicMatching (rounds)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.SeedAssignment (idAt quotAt)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
  (DeletePreSplicePost rehashSubtreeDelete_preSplice_spec)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

/-! ## Section 1: Arguments, Output, Cost Bound, Program, and Realizability -/

/-- `68`-word argument record `(env, mmRep, lvl0, tag, idx)` for `deletePrefixAtGenProg`. -/
structure DeletePrefixArgs where
  /-- External dictionary environment (`60` words). -/
  env : QueryEnv
  /-- Shared leaf minimap transition and relocation sub-table layout (`5` words). -/
  mmRep : MinimapReplaceLayout
  /-- Target subtree root level `ℓ₀` (`2 ≤ lvl0 ≤ depth`). -/
  lvl0 : ℕ
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `68`-word register encoding of `DeletePrefixArgs`. -/
word_enc_structure encDeletePrefixArgs : DeletePrefixArgs where
  env : encQueryEnv, mmRep : encMinimapReplaceLayout,
  lvl0 : wordWords, tag : wordWords, idx : wordWords
instance : WordEncoding DeletePrefixArgs := ⟨68, encDeletePrefixArgs⟩

/-- `6`-word output record returned by `deletePrefixAtGenProg`. -/
structure DeletePrefixOutput where
  /-- Level-`1` ancestor root index `(nodeAt 1 z).val`. -/
  rootU1 : ℕ
  /-- Target subtree root node index `(nodeAt lvl0 z).val`. -/
  subRoot : ℕ
  /-- Branch flag (`0` if `z` was in `WaitingList(lvl0, subRoot)`, `1` if the head was popped). -/
  mode0 : ℕ
  /-- Level-`lvl0` ID of the removed prefix key (`y` when `mode0 = 1`, `z` when `mode0 = 0`). -/
  yId0 : ℕ
  /-- Level-`lvl0` quotient of the removed prefix key (`y` when `mode0 = 1`, `z` when `mode0 = 0`).
  -/
  yQ0 : ℕ
  /-- Stored value of the removed prefix key (`y` when `mode0 = 1`, `z` when `mode0 = 0`). -/
  yVal : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `DeletePrefixOutput`. -/
word_enc_structure encDeletePrefixOutput : DeletePrefixOutput where
  rootU1 : wordWords, subRoot : wordWords, mode0 : wordWords,
  yId0 : wordWords, yQ0 : wordWords, yVal : wordWords
instance : WordEncoding DeletePrefixOutput := ⟨6, encDeletePrefixOutput⟩

/-- Memory-cost bound for `deletePrefixAtGenProg` at subtree root level `ℓ₀` (`2 ≤ ℓ₀ ≤ P.depth`),
parameterized by the level-`1` root-deletion cost `rootCost` (`1044` amortized or
`36 * P.rootSlabSize + 852` worst-case). Because `deleteFromGenProg` runs at `ℓ₀ - 1 < P.depth`,
no leaf-relocation rounds are charged. -/
@[expose] def deletePrefixAtCost (P : TreeSchedule) (ℓ₀ rootCost : ℕ) : ℕ :=
  P.depth * (maxEdgeCost P + 104) + deleteFromCost P (ℓ₀ - 1) rootCost 0 + (maxEdgeCost P + 416)

private structure DelPrefixProbe where
  uPrev : ℕ
  u0 : ℕ
  mode0 : ℕ
  prevId : ℕ
  deriving DecidableEq

private word_enc_structure encDelPrefixProbe : DelPrefixProbe where
  uPrev : wordWords, u0 : wordWords, mode0 : wordWords, prevId : wordWords
private instance : WordEncoding DelPrefixProbe := ⟨4, encDelPrefixProbe⟩

private def delPrefixProbeGenProg : NodeSubEnv × ℕ → Memory.Prog DelPrefixProbe
  | (ns, lvl0) => do
    let uPrev ← readWorkPathFieldGenProg ⟨ns, lvl0 - 1, 0⟩
    let u0 ← readWorkPathFieldGenProg ⟨ns, lvl0, 0⟩
    let zId0 ← readWorkPathFieldGenProg ⟨ns, lvl0, 1⟩
    let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub ns, lvl0), u0)
    let lk ← waitLookupGenProg (we, zId0)
    if lk.1 = 1 then
      pure ⟨uPrev, u0, 0, lk.2⟩
    else do
      let prev ← waitPeekPrevGenProg we
      pure ⟨uPrev, u0, 1, prev⟩

private def DelPrefixProbePre (w : ℕ) : NodeSubEnv × ℕ → Memory.State → Prop
  | (ns, lvl0), s =>
    let u0 := (Memory.spec 0).clientResult s (readWorkPathFieldGenProg ⟨ns, lvl0, 0⟩)
    let zId0 := (Memory.spec 0).clientResult s (readWorkPathFieldGenProg ⟨ns, lvl0, 1⟩)
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub ns, lvl0), u0))
    let pl := waitLookupGenProg (we, zId0)
    1 ≤ lvl0 ∧
    WorkPathFieldPre w ⟨ns, lvl0 - 1, 0⟩ s ∧
    WorkPathFieldPre w ⟨ns, lvl0, 0⟩ s ∧
    WorkPathFieldPre w ⟨ns, lvl0, 1⟩ s ∧
    BuildNodeWaitEnvPre w ((waitParamsOfSub ns, lvl0), u0) s ∧
    WaitKeyPre w (we, zId0) s ∧
    (((Memory.spec 0).clientResult s pl).1 ≠ 1 → WaitPopPre w we ((Memory.spec 0).clientState s pl))

private theorem realizesBounded_delPrefixProbeGen :
    RealizesBounded .exact delPrefixProbeGenProg WordEncoding.encode WordEncoding.encode
      DelPrefixProbePre (fun _ _ => 0) := by
  realize [realizesBounded_readWorkPathFieldGen, realizesBounded_buildNodeWaitEnvGen,
    realizesBounded_waitLookupGen, realizesBounded_waitPeekPrevGen]
  all_goals
    rcases d with ⟨ns, lvl0⟩
    obtain ⟨h1, hrp, hr0, hr1, hwe, hlk, hpk⟩ := h
    have ⟨h4, _⟩ := workPathFieldPre_arith hr0
    repeat rw [clientState_readWorkPathFieldGenProg] at *
    repeat rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1] at *
    first
    | exact h1 | exact hrp | exact hr0 | exact hr1 | exact hwe | exact hlk | exact hpk ‹_›
    | (change _ < 2 ^ w
       omega)

/-- Prefix deletion across levels `1 .. a.lvl0` (`2 ≤ a.lvl0 ≤ depth`) ahead of a localized subtree
rehash ([LiLiangYuZhou2024, Sections 5.3 & 5.5, Algorithms 3–4]): records `(a.tag, a.idx)`'s path,
probes `WaitingList(a.lvl0, u₀)`, deletes the selected prefix key from level `a.lvl0 - 1` via
`deleteFromGenProg`, steps its coordinate forward to `a.lvl0`, and removes it from
`WaitingList(a.lvl0, u₀)` (`0` `rand` calls). -/
def deletePrefixAtGenProg (a : DeletePrefixArgs) : Memory.Prog DeletePrefixOutput := do
  let rk ← recordKeyPathGenProg ⟨a.env.coordOne.sub, a.env.univ, a.env.branchBits0, a.tag, a.idx⟩
  let pr ← delPrefixProbeGenProg (a.env.coordOne.sub.ns, a.lvl0)
  let qv ← deleteFromGenProg ⟨a.env.coordOne, a.mmRep, a.lvl0 - 1, rk.1, pr.prevId⟩
  let cy ← stepGlobalCoordFwdGenProg
    ⟨a.env.coordOne.sub.descEnv, a.lvl0 - 1, ⟨pr.uPrev, pr.prevId, qv.1⟩⟩
  nodeRemoveWaitSubGenProg ⟨a.env.coordOne.sub.ns, a.lvl0, pr.u0, cy.id⟩
  pure ⟨rk.1, pr.u0, pr.mode0, cy.id, cy.quot, qv.2⟩

/-- Non-exposed safety domain for `deletePrefixAtGenProg`: path-recording safety, read-only
level-`a.lvl0` probe safety, `DeleteFromPre` at `a.lvl0 - 1`, forward-step safety, and
waiting-list removal safety at `a.lvl0`. -/
def DeletePrefixAtPre (w : ℕ) (a : DeletePrefixArgs) (s : Memory.State) : Prop :=
  let ra : RecordKeyPathArgs := ⟨a.env.coordOne.sub, a.env.univ, a.env.branchBits0, a.tag, a.idx⟩
  let prk := recordKeyPathGenProg ra
  let rk := (Memory.spec 0).clientResult s prk
  let s₁ := (Memory.spec 0).clientState s prk
  let ppr := delPrefixProbeGenProg (a.env.coordOne.sub.ns, a.lvl0)
  let pr := (Memory.spec 0).clientResult s₁ ppr
  let s₂ := (Memory.spec 0).clientState s₁ ppr
  let da : DeleteFromArgs := ⟨a.env.coordOne, a.mmRep, a.lvl0 - 1, rk.1, pr.prevId⟩
  let pdf := deleteFromGenProg da
  let qv := (Memory.spec 0).clientResult s₂ pdf
  let s₃ := (Memory.spec 0).clientState s₂ pdf
  let sa : EdgeStepArg := ⟨a.env.coordOne.sub.descEnv, a.lvl0 - 1, ⟨pr.uPrev, pr.prevId, qv.1⟩⟩
  let pst := stepGlobalCoordFwdGenProg sa
  let cy := (Memory.spec 0).clientResult s₃ pst
  let s₄ := (Memory.spec 0).clientState s₃ pst
  RecordKeyPathPre w ra s ∧
  DelPrefixProbePre w (a.env.coordOne.sub.ns, a.lvl0) s₁ ∧
  DeleteFromPre w da s₂ ∧
  StepGlobalCoordFwdPre w sa s₃ ∧
  NodeRemoveWaitSubPre w ⟨a.env.coordOne.sub.ns, a.lvl0, pr.u0, cy.id⟩ s₄

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`deletePrefixAtGenProg`. -/
theorem realizesBounded_deletePrefixAtGen :
    RealizesBounded .exact deletePrefixAtGenProg WordEncoding.encode WordEncoding.encode
      DeletePrefixAtPre (fun _ _ => 0) := by
  realize [realizesBounded_recordKeyPathGen, realizesBounded_delPrefixProbeGen,
    realizesBounded_deleteFromGen, realizesBounded_stepGlobalCoordFwdGen,
    realizesBounded_nodeRemoveWaitSubGen]
  all_goals
    obtain ⟨hrk, hpr, hdf, hst, hrm⟩ := h
    first | exact hrk | exact hpr | exact hdf | exact hst | exact hrm | exact hpr.1

/-! ## Section 2: Postcondition and Canonical Specification -/

/-- Bundled postcondition for `deletePrefixAt_spec`, extending `DeletePreSplicePost` with the
canonical `TreeMemRep` of `st_post`, the returned `rootU1` and `subRoot` indices, the preserved
`workPathOff` field-`0` nodes (`1 ≤ j ≤ depth`) and field-`1` key IDs (`ℓ₀ ≤ j ≤ depth`), and the
`mode0 = 0` (waiting-list hit) vs `mode0 = 1` (popped replacement `y`) disjunction. -/
structure DeletePrefixPostBundle {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st_post : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl storeLvl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (z : Fin (canonicalSchedule h).paddedUniv)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (out : DeletePrefixOutput) (s' : Memory.State) : Prop
    extends DeletePreSplicePost scheme st st_post d storeLvl storeLvl_pre z h2₀ hℓ₀ where
  /-- Post-state memory canonically represents `st_post`. -/
  treeRep : TreeMemRep h w base scheme st_post padCard s'.mem
  /-- Returned `rootU1` equals `(nodeAt 1 z).val`. -/
  out_rootU1 : out.rootU1 =
    (st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) z).val
  /-- Returned `subRoot` equals `(nodeAt ℓ₀ z).val`. -/
  out_subRoot : out.subRoot = (st.seeds.nodeAt ℓ₀ hℓ₀ z).val
  /-- `workPathOff` field `0` holds `(nodeAt j z).val` for every `1 ≤ j ≤ depth`. -/
  nodes_ok : ∀ j, 1 ≤ j → ∀ (hj : j ≤ (canonicalSchedule h).depth),
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) j 0)
      (descFieldBits (canonicalSchedule h)) w s'.mem =
      (st.seeds.nodeAt j hj z).val
  /-- `workPathOff` field `1` holds `(idAt j z).val` for every `ℓ₀ ≤ j ≤ depth`. -/
  ids_ok : ∀ j, (h0j : ℓ₀ ≤ j) → ∀ (hj : j ≤ (canonicalSchedule h).depth),
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) j 1)
      (descFieldBits (canonicalSchedule h)) w s'.mem =
      (st.seeds.idAt j ((Nat.one_le_of_lt h2₀).trans h0j) hj z).val
  /-- Branch disjunction (`mode0 = 0` waiting-list hit vs `mode0 = 1` popped replacement `y`). -/
  mode_cases :
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ z
    (out.mode0 = 0 ∧ storeLvl z < ℓ₀ ∧
      ∀ x ∈ st.seeds.activeAt (((canonicalSchedule h).paddedDom d).erase z) ℓ₀ hℓ₀ u₀,
        ∀ j, ℓ₀ ≤ j → (storeLvl_pre x = j ↔ storeLvl x = j)) ∨
    (out.mode0 = 1 ∧ ℓ₀ ≤ storeLvl z ∧
      ∃ (y : Fin (canonicalSchedule h).paddedUniv) (vy : Fin (canonicalSchedule h).valBound),
        y ≠ z ∧ Function.update d z none y = some vy ∧
        y ∈ st.seeds.activeAt (((canonicalSchedule h).paddedDom d).erase z) ℓ₀ hℓ₀ u₀ ∧
        storeLvl y < ℓ₀ ∧ storeLvl_pre y = ℓ₀ ∧
        (st.seeds.idAt ℓ₀ (by omega) hℓ₀ y).val = out.yId0 ∧
        (st.seeds.quotAt ℓ₀ (by omega) hℓ₀ y).val = out.yQ0 ∧
        vy.val = out.yVal ∧
        ∀ x ∈ (st.seeds.activeAt (((canonicalSchedule h).paddedDom d).erase z) ℓ₀ hℓ₀ u₀).erase y,
          ∀ j, ℓ₀ ≤ j → (storeLvl_pre x = j ↔ storeLvl x = j))

private theorem dp_cost_le {P : TreeSchedule} {m₀ : ℕ} (hm₀ : m₀ < P.depth)
    (rc lr : ℕ) :
    P.depth * (maxEdgeCost P + 104) + (158 + (deleteFromCost P m₀ rc lr +
      ((96 + (routerRoundCostBound P m₀ P.cap + idCompressorCostBound P (m₀ + 1) P.cap)) +
        (162 + 0)))) ≤ deletePrefixAtCost P (m₀ + 1) rc := by
  have he := edgeCost_le_maxEdgeCost P hm₀
  simp only [deletePrefixAtCost, deleteFromCost, Nat.add_one_sub_one, ite_eq_right hm₀.ne]
  omega

private theorem delPrefixProbe_spec {U V n R p_min q_min p_max q_max w base padCard m₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ m₀ + 1) (hm₀ : m₀ < (canonicalSchedule h).depth)
    (z : Fin (canonicalSchedule h).paddedUniv)
    (hpath : InsPathOk h w base st.seeds z (canonicalSchedule h).depth s.mem)
    {prevId : Fin (2 ^ (canonicalSchedule h).idBits m₀)}
    (hsome : ∀ pv, (st.nodeWait (m₀ + 1) h2 hm₀
        (st.seeds.nodeAt (m₀ + 1) hm₀ z)).lookup
        (st.seeds.idAt (m₀ + 1) (Nat.succ_pos m₀) hm₀ z) = some pv → prevId = pv)
    (hnone : (st.nodeWait (m₀ + 1) h2 hm₀
        (st.seeds.nodeAt (m₀ + 1) hm₀ z)).lookup
        (st.seeds.idAt (m₀ + 1) (Nat.succ_pos m₀) hm₀ z) = none →
      ∃ hne : (st.nodeWait (m₀ + 1) h2 hm₀
          (st.seeds.nodeAt (m₀ + 1) hm₀ z)).dom.Nonempty,
        prevId = ((st.nodeWait (m₀ + 1) h2 hm₀
          (st.seeds.nodeAt (m₀ + 1) hm₀ z)).popEntry hne).2) :
    let u₀ := st.seeds.nodeAt (m₀ + 1) hm₀ z
    let idz := st.seeds.idAt (m₀ + 1) (Nat.succ_pos m₀) hm₀ z
    let ns := nodeSubEnvOf (canonicalTreeLayout h w base)
    DelPrefixProbePre w (ns, m₀ + 1) s ∧
    Memory.FramedTriple w s (delPrefixProbeGenProg (ns, m₀ + 1)) 158 ∅ fun r t =>
      r = ⟨(st.seeds.nodeAt m₀ hm₀.le z).val, u₀.val,
        if ((st.nodeWait (m₀ + 1) h2 hm₀ u₀).lookup idz).isSome then 0 else 1, prevId.val⟩ ∧
      t = s := by
  intro u₀ idz ns
  have hfr_st := canonical_forest_frontier hfr
  obtain ⟨_, _, hfbo⟩ := forestBitOff_slack_and_lt h
  obtain ⟨hpp, hfp⟩ := readWorkPathField_spec hU hfr_st hm₀.le (fld := 0) (by decide)
  obtain ⟨hp0, hf0⟩ := readWorkPathField_spec hU hfr_st (ℓ := m₀ + 1) hm₀ (fld := 0) (by decide)
  obtain ⟨hp1, hf1⟩ := readWorkPathField_spec hU hfr_st (ℓ := m₀ + 1) hm₀ (fld := 1) (by decide)
  obtain ⟨hbp, hbft, hbb⟩ := buildNodeWaitEnv_raw_spec hU hfr_st hrep.descRep h2 hm₀ u₀
  obtain ⟨_, _, _, hr0, _⟩ := framedTriple_iff_realization.mp hf0
  obtain ⟨_, _, _, hr1, _⟩ := framedTriple_iff_realization.mp hf1
  obtain ⟨_, _, _, hbr, _⟩ := framedTriple_iff_realization.mp hbft
  have hbd := (hbb.trans_le (Nat.le_add_right _ _)).trans (canonical_workTmpHdr_bounds h).1
  have hwr := hrep.waitRep (m₀ + 1) h2 hm₀ u₀
  have hwl := waitLookup_framedTriple (w := w) rfl hwr hbd hfr_st idz
  obtain ⟨_, _, _, hls, hlo⟩ := framedTriple_iff_realization.mp hwl
  obtain ⟨hu0, hid0⟩ := hpath (m₀ + 1) (Nat.succ_pos m₀) hm₀ hm₀
  refine ⟨?_, hfp.call_eq (c₂ := 156) subset_rfl (hf0.call_eq (c₂ := 154) subset_rfl
    (hf1.call_eq (c₂ := 152) subset_rfl ?_))⟩
  · dsimp only [DelPrefixProbePre, nodeWaitEnv] at hlo ⊢
    rw [hr0.trans hu0, hr1.trans hid0,
      show waitParamsOfSub ns = waitParamsOf (canonicalTreeLayout h w base) from rfl, hbr, hls]
    refine ⟨Nat.succ_pos m₀, hpp, hp0, hp1, hbp,
      ⟨_, _, rfl, idz.isLt, hwr, hbd, hfbo.trans_le hU, hfr_st⟩, fun hne1 => ?_⟩
    rcases hlk : (st.nodeWait (m₀ + 1) h2 hm₀ u₀).lookup idz with _ | pv
    · exact ⟨_, _, rfl, (hnone hlk).1, hwr, hbd, hfbo.trans_le hU, hfr_st⟩
    · exact (hne1 (congrArg Prod.fst (a₂ := (1, pv.val)) (by rwa [hlk] at hlo))).elim
  · rw [(hpath m₀ (Nat.le_of_succ_le_succ h2) hm₀.le hm₀.le).1, hu0, hid0]
    refine hbft.call_eq (c₂ := 8) subset_rfl (hwl.call (c₂ := 2) subset_rfl ?_)
    rintro lk t ⟨ht, ho⟩ _
    subst t
    dsimp only [nodeWaitEnv] at ho
    rcases hlk : (st.nodeWait (m₀ + 1) h2 hm₀ u₀).lookup idz with _ | pv
    · obtain ⟨hne, hpv⟩ := hnone hlk
      rw [show lk = (0, 0) by rwa [hlk] at ho, ite_eq_right Nat.zero_ne_one]
      refine FramedTriple.call (c₂ := 0) (waitPeekPrev_framedTriple rfl hwr (lt_of_le_of_lt (by
          simp only [waitValsOff, waitSliceBits, ← Nat.add_assoc, Nat.le_add_right]) hbd)
        hfr_st hne) subset_rfl fun o t ⟨hop, ht⟩ _ => by
          framed_triple_step
          rw [hop, hpv]
          exact ⟨rfl, ht⟩
    · rw [show lk = (1, pv.val) by rwa [hlk] at ho, ite_eq_left rfl]
      exact FramedTriple.pure ⟨by simp only [hsome pv hlk, Option.isSome_some, ↓reduceIte, u₀], rfl⟩

/-- Canonical `DeletePrefixAtPre` and `Memory.FramedTriple` specification for
`deletePrefixAtGenProg` ([LiLiangYuZhou2024, Sections 5.3 & 5.5, Algorithms 3–4]): for any
`2 ≤ ℓ₀ ≤ P.depth` and present padded key `z` (`tag = 0` for `idx < U`, `tag = 1` for `U + idx`
with `idx < n`) whose path nodes at levels `2 ≤ j ≤ ℓ₀` strictly exceed `P.nLow j`, establishes
`DeletePrefixPostBundle` under strict `Fits w U` and `V < 2 ^ w`, confining writes to scratch and
the canonical bitstream, with worst-case cost `deletePrefixAtCost P ℓ₀ (36 * P.rootSlabSize + 852)`
and amortized cost `deletePrefixAtCost P ℓ₀ 1044` against `rootForestPot`. -/
theorem deletePrefixAt_spec {U V n R p_min q_min p_max q_max w base padCard ℓ₀ tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : (tag = 0 ∧ idx < U ∧ z.val = idx) ∨ (tag = 1 ∧ idx < n ∧ z.val = U + idx))
    (hz : z ∈ (canonicalSchedule h).paddedDom d)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hloads : ∀ j, 2 ≤ j → (hj : j ≤ ℓ₀) → (canonicalSchedule h).nLow j <
      (st.seeds.activeAt ((canonicalSchedule h).paddedDom d) j (hj.trans hℓ₀)
        (st.seeds.nodeAt j (hj.trans hℓ₀) z)).card) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : DeletePrefixArgs := ⟨queryEnvOf tl, tl.mmRep, ℓ₀, tag, idx⟩
    DeletePrefixAtPre w arg s ∧ Memory.FramedTriple w s (deletePrefixAtGenProg arg)
      (deletePrefixAtCost P ℓ₀ (36 * P.rootSlabSize + 852))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun out t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        memoryCost (deletePrefixAtGenProg arg) s + rootForestPot tl.fe t.mem ≤
          rootForestPot tl.fe s.mem + deletePrefixAtCost P ℓ₀ 1044 ∧
        ∃ st_post storeLvl_pre,
          DeletePrefixPostBundle h w base padCard scheme st st_post d storeLvl storeLvl_pre z
            h2₀ hℓ₀ out t := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, ℓ₀ = m₀ + 1 := ⟨ℓ₀ - 1, by omega⟩
  obtain ⟨h1₀, hm₀⟩ : 1 ≤ m₀ ∧ m₀ < (canonicalSchedule h).depth := ⟨by omega, hℓ₀⟩
  obtain ⟨y, vy, sl_pre, hy_in, hsly, hny, hres_sd, hq, hv, hsome, hnone, hpure⟩ :=
    rehashSubtreeDelete_preSplice_spec hwfp hz h2₀ hℓ₀ hloads
  dsimp only [Nat.add_one_sub_one] at hres_sd hq hv hsome hnone hpure
  obtain ⟨hrkp, rkft⟩ := recordKeyPath_spec hfitU hfr hwf hrep z hz_key
  obtain ⟨_, rkmc, _, ⟨rkr, rkf, rkw, rkrp, rkp⟩, hp⟩ := framedTriple_iff_realization.mp rkft
  have hfr1 := hfr.trans_eq rkf.symm
  obtain ⟨hprp, prft⟩ := delPrefixProbe_spec hfitU.le hfr1 rkrp h2₀ hm₀ z hp
    (fun pv hlk => (hsome pv hlk).1) (fun hlk => (hnone hlk).1)
  obtain ⟨_, prmc, _, prr, prs⟩ := framedTriple_iff_realization.mp prft
  obtain ⟨hdfp, dfft⟩ := deleteFrom_spec hfitU.le hV hfr1 rkw rkrp hwfp h1₀ hm₀.le y hy_in
    (Nat.lt_succ_iff.mp hsly) (fun j h2 hj => (hny j (by omega)).symm ▸ hloads j h2 (by omega))
    fun j h1 hj => (hny j (by omega)).symm ▸ (hp j h1 (by omega) (by omega)).1
  rw [hny 1 (by omega), hny m₀ (by omega)] at dfft
  obtain ⟨_, _, _, ⟨dfr, dff, dfw, dfrp, dfam, dw⟩⟩ := framedTriple_iff_realization.mp dfft
  rw [hq, hv] at dfr
  have hfr2 := hfr1.trans_eq dff.symm
  obtain ⟨hsp, sft, hfr3⟩ := canonical_step_fwd hfitU.le hfr2 dfw dfrp h1₀ hm₀ y
  rw [hres_sd, st.seeds.levelCoordEquiv_node h1₀ hm₀.le y, hny m₀ (Nat.le_succ m₀)] at hsp sft hfr3
  obtain ⟨_, smc, sm, sr, sfr, swf, srep, spot⟩ := framedTriple_iff_realization.mp sft
  obtain ⟨hrmp, rmft⟩ := nodeRemoveWaitSub_spec hfitU.le hfr3 swf srep h2₀ hm₀
    (st.seeds.nodeAt (m₀ + 1) hm₀ z) (st.seeds.idAt (m₀ + 1) (Nat.succ_pos m₀) hm₀ y)
  obtain ⟨_, rmmc, _, ⟨rmf, rmw, rmrp, rmp, rpw⟩⟩ := framedTriple_iff_realization.mp rmft
  dsimp only [queryEnvOf, queryCoordOneEnvOf, subQueryEnvOf, idAt, quotAt]
    at rkmc rkr rkp prmc prr prs dfr dfam smc sr spot rmmc rmp rkft prft dfft sft rmft ⊢
  refine ⟨?_, Memory.FramedTriple.mono ?_ (dp_cost_le hm₀ _
    (rounds scheme (st.leaves (st.seeds.nodeAt _ le_rfl y)).dom)) fun _ _ q => q⟩
  · dsimp only [DeletePrefixAtPre]
    rw [Nat.add_one_sub_one, rkr, prr, prs, dfr, sr]
    exact ⟨hrkp, hprp, hny 1 (by omega) ▸ hdfp, hsp, hrmp⟩
  · refine rkft.seq (Set.union_subset_union_right _ (forest_ico_subset_stream h)) ?_
    rw [rkr]
    refine prft.call_eq (Set.empty_subset _) (dfft.seq subset_rfl ?_)
    rw [dfr]
    refine sft.seq Set.subset_union_left ?_
    rw [sr]
    refine rmft.seq (c₂ := 0) ((forest_ico_subset_stream h).trans Set.subset_union_right) ?_
    framed_triple_step
    have hwp {j f} (hj : j ≤ (canonicalSchedule h).depth) (hf : f < 4) (hc : f = 0 ∨ m₀ < j) :=
      let ⟨hlo, hhi, hrf⟩ := workPathBitOff_bounds h w base hj hf
      (rpw _ _ ((Nat.le_add_right _ _).trans hlo)).trans ((readBitsAt_of_scratch_modifies hfitU.le
        hfr2 sm (hhi.trans hrf)).trans (dw j f hj hf (hc.imp_right Or.inr)))
    refine ⟨((rmf.trans sfr).trans dff).trans rkf, rmw, ?_, _, sl_pre, ⟨hpure, rmrp, rfl, rfl,
      fun j h1 hj => (hwp (f := 0) hj (by decide) (.inl rfl)).trans (hp j h1 hj hj).1,
      fun j h0 hj => (hwp (f := 1) hj (by decide) (.inr h0)).trans (hp j (by omega) hj hj).2, ?_⟩⟩
    · prog_cost [deletePrefixAtGenProg]
      rw [Nat.add_one_sub_one, rkr, prr, prs, dfr, sr, rmp, spot, ← rkp]
      dsimp only
      have := dp_cost_le hm₀ 1044 (rounds scheme (st.leaves (st.seeds.nodeAt _ le_rfl y)).dom)
      omega
    · by_cases hs : ((st.nodeWait (m₀ + 1) h2₀ hm₀ (st.seeds.nodeAt (m₀ + 1) hm₀ z)).lookup
          (st.seeds.idAt (m₀ + 1) (Nat.succ_pos m₀) hm₀ z)).isSome = true
      · exact .inl ⟨ite_eq_left hs, (Option.isSome_iff_exists.mp hs).elim fun _ q => (hsome _ q).2⟩
      · obtain ⟨_, hge, hyz, hdy', hyA, hsy, hif⟩ := hnone (Option.not_isSome_iff_eq_none.mp hs)
        exact Or.inr ⟨ite_eq_right hs, hge, y, vy, hyz, hdy', hyA, hsly, hsy, rfl, rfl, rfl, hif⟩

/-! ## Section 3: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` witness (reusing `Ops.exists_validRegime_three_le_depth`).
Unconditionally certifies `realizesBounded_deletePrefixAtGen`, `3 ≤ P.depth`, `Fits w U`,
`V < 2 ^ w`, the leaf-round-free `deletePrefixAtCost` values at `ℓ₀ = 2` and `ℓ₀ = P.depth`, and
concrete `embedReal 0` and `sentinelKey 0`. The `deletePrefixAt_spec` conclusions at `ℓ₀ = 2`
(`tag = 0`) and `ℓ₀ = P.depth` (`tag = 1`) are conditional on `TreeMemRep`, `WellFormedPadded`,
and the stated frontier, `Memory.WellFormed`, membership, and strict lower-load premises because
`recordKeyPathGenProg` begins with coordinate routing requiring `ClmulTabRep`,
`TrinomialParamsValid`, and encoded `LevelDesc` rows not built in this module. -/
private example :
    RealizesBounded .exact deletePrefixAtGenProg WordEncoding.encode WordEncoding.encode
      DeletePrefixAtPre (fun _ _ => 0) ∧
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      3 ≤ P.depth ∧ Fits w U ∧ V < 2 ^ w ∧
      deletePrefixAtCost P 2 1044 = P.depth * (maxEdgeCost P + 104) + 1044 + (maxEdgeCost P + 416) ∧
      deletePrefixAtCost P P.depth 1044 = P.depth * (maxEdgeCost P + 104) +
        ((P.depth - 2) * (maxEdgeCost P + 606) + 1044) + (maxEdgeCost P + 416) ∧
      ∃ (xr xs : Fin P.paddedUniv), xr.val = 0 ∧ xs.val = U ∧
        ∀ scheme st d storeLvl padCard s, totalSpaceWords h w ≤ s.frontier →
          Memory.WellFormed w s → TreeMemRep h w 0 scheme st padCard s.mem →
          st.WellFormedPadded scheme d storeLvl →
          (xr ∈ P.paddedDom d →
            (∀ j, 2 ≤ j → (hj : j ≤ 2) → P.nLow j <
              (st.seeds.activeAt (P.paddedDom d) j (hj.trans P.two_le_depth)
                (st.seeds.nodeAt j (hj.trans P.two_le_depth) xr)).card) →
            DeletePrefixAtPre w ⟨queryEnvOf tl, tl.mmRep, 2, 0, 0⟩ s) ∧
          (xs ∈ P.paddedDom d →
            (∀ j, 2 ≤ j → (hj : j ≤ P.depth) → P.nLow j <
              (st.seeds.activeAt (P.paddedDom d) j hj (st.seeds.nodeAt j hj xs)).card) →
            DeletePrefixAtPre w ⟨queryEnvOf tl, tl.mmRep, P.depth, 1, 0⟩ s) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  let w := 2 * L + 1
  have hfitU : Fits w (2 ^ (2 * L)) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 < 2 ^ w := (h.two_le_n.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans
    h.two_mul_n_le_univ)).trans_lt hfitU
  let P := canonicalSchedule h
  let xr : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  let xs : Fin P.paddedUniv :=
    P.sentinelKey ⟨0, (Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm⟩
  refine ⟨realizesBounded_deletePrefixAtGen, 2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, h3, hfitU, hV,
    ?_, ?_, xr, xs, rfl, canonicalSchedule_univ h, fun _ _ _ _ _ s hfr hwf hrep hwfp => ?_⟩
  · dsimp only [deletePrefixAtCost, deleteFromCost]
    rw [ite_eq_right (show 2 - 1 ≠ (canonicalSchedule h).depth by omega),
      show 2 - 1 - 1 = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  · dsimp only [deletePrefixAtCost, deleteFromCost]
    rw [ite_eq_right (show (canonicalSchedule h).depth - 1 ≠ (canonicalSchedule h).depth by omega),
      Nat.sub_sub, Nat.add_zero]
  · have hfr0 : 0 + totalSpaceWords h w ≤ s.frontier := (Nat.zero_add _).le.trans hfr
    exact ⟨fun hm hl => (deletePrefixAt_spec hfitU hV hfr0 hwf hrep hwfp xr
        (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩) hm le_rfl P.two_le_depth hl).1,
      fun hm hl => (deletePrefixAt_spec hfitU hV hfr0 hwf hrep hwfp xs
        (Or.inr ⟨rfl, Nat.two_pow_pos _, canonicalSchedule_univ h⟩) hm P.two_le_depth le_rfl hl).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

end
