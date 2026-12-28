/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Init
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Ports
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Levels
import Mathlib.Tactic.Ring

/-!
# Two-Port Distributional Subtree Rehash (`SubtreeRehash`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Re-exports `SubtreeRehash.Base`, `SubtreeRehash.Tail`, and
`SubtreeRehash.Init` (including `subtreeSeedPMF`, `maxLevelStepCost`, and
`exists_initRootSubtree_core` for `opMode = 0`) and
composes `SubtreePrePass.subtreePrePass` with the shared `emitTail` (`sample`-then-`rebuild`) into
the parameter-free, width-free (`¬ReadsWidth`) `coreSig` `CodeExecDist` emitter
`exists_subtreeRehash_core` (`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2, 3}`) at `base = 0`.

Taking the `7`-word `PrePassArgs` under strict `Fits w U` and `Fits w V` (no `Fits w (U + n)`
required), `exists_subtreeRehash_core` threads the deleted value word `delVal` into `tmp 0`
(carrying the deleted key's value at `ℓ₀ = 1, opMode = 2`, and `0` whenever `2 ≤ ℓ₀`, even for
`opMode = 2`) before sampling and rebuild, and bundles two specifications on one emitter with exact
initial-frontier peaks and a single `K`-independent expected-time bound `T`:

1. **Relaxed level-`1` (`opMode ∈ {1, 2, 3}`)**: arbitrary `cnts` on `[0, 2 * P.numNodes 1)`,
   relaxed load window `[nLow 1 - 2 * delta 1, nHigh 1]`, `keyTag ∈ {0, 1, 2}` via
   `PrePassLvl1Mode`, `rehashLvl1Fp` framing, guarded `subtreeSeedPMF` law, an unamortized
   (potential-free) expected step bound `T ≤ cPot * B`, and both `100 * rootPoolPot` and guarded
   `rootForestPot` amortized expected bounds for
   `B = cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2`.
2. **Full-tree (`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2}`)**: `TreeStoreRep` / `WellFormedPadded` /
   `waitEntriesOf` splice (reusing `RebuildSpliceOut`), `subtreeSeedPMF` law, coupling to
   `TreeSchedule.stepIdealTrunc` when `(ℓ₀, u₀)` is bad on `P.paddedDom d'`, and `rootForestPot`
   amortized expected bound for `B = cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2`.

## Main definitions

* `SubtreeRehash.RehashLvl1Ctx`: memory-only relaxed level-`1` entry context (`opMode ∈ {1, 2, 3}`,
  root value row fixed to `vals u₁.val`, reusing `PrePassLvl1Mode`).
* `SubtreeRehash.RehashFullMode`, `SubtreeRehash.RehashFullCtx`, `SubtreeRehash.RehashFullPost`:
  full-tree (`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2}`) update mode, entry context, and exit contract.

## Main results

* `SubtreeRehash.exists_subtreeRehash_core`: parameter-free, width-free `coreSig` emitter bundling
  relaxed level-`1` (`opMode ∈ {1, 2, 3}`) and full-tree (`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2}`)
  subtree rehashing with `delVal` returned in `tmp 0` (`0` whenever `2 ≤ ℓ₀`, even for `opMode = 2`;
  source registers in `src` may alias).

## Implementation notes

* **Configuration slots**: `exists_subtreeRehash_core` consumes `73` of the `95`
  `canonicalCfgWord` slots (`loadCfgSlice 93 0` physically reads the `93` slots `0..92`,
  `loadCfgSlice 92 1` reads `92` slots `1..92`, Pass 2's `loadCfgSlice 31 2` reads `31` slots
  `2..32` including slots `30` and `32`, and sampling reads `20` slots).
* **Framing scope**: `rehashLvl1Fp` frames `hdr`, `tabs`, `altSeeds`, `tmpHdr`, `rootPref`,
  `bridgeSeed`, and `rootOverflowSlots` at `ℓ₀ = 1` only; at `2 ≤ ℓ₀`, the pre-pass writes
  `rootOverflowSlots` as the external-slot table and `opMode = 2` prefix deletion provides no
  `CoreRegion` frame. Source registers in `src` may alias; `Fits w (x.addressSpaces .core).frontier`
  is required via `CoreRehashReady`.
* **Witnesses (`§6`)**: the first `private example` checks `CoreFlatRegs.mkContiguous` +
  `compilePhysToFlat_not_readsWidth` (with an aliased `src` on `exists_subtreeRehash_core`), paired
  with conditional `RehashLvl1Ctx` and `RehashFullCtx` clauses (not closed inhabitants of those
  contexts) tying the compiled code to `RehashLvl1Post` and `RehashFullPost`. The second is a
  closed `private example` covering the `U = 2 ^ w - 1` (`¬Fits w (U + n)`, `V ∈ {1, 2 ^ w - 1}`)
  boundary at `thresholdLogN 1 2` (without unfolding `thresholdLogN`) with `CfgRep`,
  `Fits w (coreWords h w)`, `rehashLvl1Fp_subset_rootSubtreeWriteFp`, and `keyTag = 2`
  `PrePassLvl1Key` via `liftPrimOne`.
  A third *conditional* `private example` (not a closed non-vacuity witness) verifies the
  `26 + 3 * T` flat lowering and `3 * K * rootForestPot` potential step via
  `compilePhysToFlat_execDist`, `RepInv.map_eq`, and `tsum_map_mul`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

open Cslib.Probability.PMF (tsum_map_mul)
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak HasPackHeaderAt)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_op)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open TreeSchedule.SeedAssignment (activeAt_congr_ancestors mem_activeAt_iff)
open Bitstream DfsCoordSpec Layout LeafMinimap RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open scoped ENNReal

/-! ## Section 1: Public Contracts (`opMode ∈ {1, 2, 3}`) -/

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Memory-only relaxed level-`1` entry context for `exists_subtreeRehash_core`
(`opMode ∈ {1, 2, 3}`, strict `Fits w U` and `Fits w V`, arbitrary `cnts` on
`[0, 2 * P.numNodes 1)`, root value row fixed to `vals u₁.val`, and `keyTag ∈ {0, 1, 2}` via
`PrePassLvl1Mode`). -/
structure RehashLvl1Ctx (h : ValidRegime U V n R p_min q_min p_max q_max) (w delValExp : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (a : PrePassArgs) (mem : ℕ → ℕ) : Prop where
  u_lt : Fits w U
  v_lt : Fits w V
  lvl_eq : a.lvl0 = 1
  ready : SeedsAndDescReady h w 0 seeds mem
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme mem
  choose_rep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ (cnts u₁.val)
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w 0 mem)) (vals u₁.val)
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w 0 mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem))
  node_sem : ∀ j (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree 1 u₁ j v →
    NodeStoreSem seeds S_dom sl valOf h1j hjd v
      (st.nodeDom j h1j hjd v) (st.nodeQuery scheme j h1j hjd v)
  sl_bounds : ∀ x ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
    1 ≤ sl x ∧ sl x ≤ (canonicalSchedule h).depth
  cnt_add :
    let P := canonicalSchedule h
    cnts u₁.val + P.branchFactor 1 * P.nLow 2 =
      (seeds.activeAt S_dom 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
  len_bounds :
    let P := canonicalSchedule h
    let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
    P.nLow 1 - 2 * P.delta 1 ≤ len ∧ len ≤ P.nHigh 1
  pool_cap : a.opMode = 1 →
    let P := canonicalSchedule h
    (∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u) + 1 ≤ P.rootValPoolCap
  mode : PrePassLvl1Mode h w seeds u₁ S_dom S_new valOf valNew a delValExp

/-- Single-key full-tree update mode (`opMode ∈ {1, 2}`): `1` inserts fresh `key` with value
`a.insVal < V` and post-size at most `P.nHigh 0`; `2` deletes present `key` with post-size at least
`P.nLow 0` (the opposite root-window bound follows from `WellFormedPadded.goodSeeds`). -/
@[expose] def RehashFullMode (h : ValidRegime U V n R p_min q_min p_max q_max)
    (d d' : (canonicalSchedule h).PaddedDict) (key : Fin (canonicalSchedule h).paddedUniv)
    (a : PrePassArgs) : Prop :=
  let P := canonicalSchedule h
  (a.opMode = 1 ∧ key ∉ P.paddedDom d ∧
    (∃ hv : a.insVal < V, d' = Function.update d key
      (some ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩)) ∧
    (P.paddedDom d').card ≤ P.nHigh 0) ∨
  (a.opMode = 2 ∧ key ∈ P.paddedDom d ∧ d' = Function.update d key none ∧
    P.nLow 0 ≤ (P.paddedDom d').card)

/-- Memory-only full-tree entry context for `exists_subtreeRehash_core` (`1 ≤ ℓ₀ ≤ depth`,
`opMode ∈ {1, 2}`). Strict `Fits w U` is carried by `key_enc : PrePassPaddedKey`. -/
structure RehashFullCtx (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (key : Fin (canonicalSchedule h).paddedUniv) (a : PrePassArgs) (mem : ℕ → ℕ) : Prop where
  v_lt : Fits w V
  lvl_pos : 1 ≤ ℓ₀
  lvl_eq : a.lvl0 = ℓ₀
  tree_rep : TreeStoreRep h w scheme st padCard (coreView h w 0 mem)
  wf_padded : st.WellFormedPadded scheme d storeLvl
  key_enc : PrePassPaddedKey U n w a key.val
  mode : RehashFullMode h d d' key a
  below_good :
    let P := canonicalSchedule h
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
    ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (st.seeds.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (st.seeds.primSetAt (P.paddedDom d') j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))

/-- Full-tree per-outcome postcondition for `exists_subtreeRehash_core` (`1 ≤ ℓ₀ ≤ depth`,
`opMode ∈ {1, 2}`), pairing `RebuildSpliceOut` at `coreSeedsOf h w mem` with the `delVal` word
returned in `tmp 0` (`0` whenever `2 ≤ ℓ₀`, even for `opMode = 2`). -/
structure RehashFullPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w padCard ℓ₀ opMode : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d d' : (canonicalSchedule h).PaddedDict)
    (key : Fin (canonicalSchedule h).paddedUniv) (delVal : ℕ) (mem : ℕ → ℕ) : Prop where
  splice : RebuildSpliceOut h w padCard ℓ₀ opMode h1₀ hℓ₀ scheme st
    (coreSeedsOf h w mem) d d' key mem
  delVal_eq : delVal = if ℓ₀ = 1 ∧ opMode = 2 then (d key).elim 0 Fin.val else 0

end Contracts

/-! ## Section 2: Pre-Pass Stage and Register Routing -/

private abbrev CoreData (r : ℕ) := Cslib.WordRAM.AddressSpace.Data CorePort r
private abbrev CoreCode (r : ℕ) := Cslib.WordRAM.AddressSpace.Code coreSig .exact r
private abbrev coreFr {r : ℕ} (x : CoreData r) : CorePort → ℕ :=
  fun t => (x.addressSpaces t).frontier

private def rehashSampSrc {nWork r : ℕ} (src : Fin 7 → Fin r)
    (tmp : Fin (1 + (6 + nWork)) → Fin r) (i : Fin 4) : Fin r :=
  match i.val with
  | 0 => src 0
  | 1 => tmp ⟨2, by omega⟩
  | 2 => tmp ⟨3, by omega⟩
  | _ + 3 => tmp ⟨6, by omega⟩

private def rehashRebSrc {nWork r : ℕ} (src : Fin 7 → Fin r)
    (tmp : Fin (1 + (6 + nWork)) → Fin r) (i : Fin 7) : Fin r :=
  match i.val with
  | 0 => src 0
  | 1 => tmp ⟨1, by omega⟩
  | 2 => tmp ⟨2, by omega⟩
  | 3 => tmp ⟨3, by omega⟩
  | 4 => tmp ⟨4, by omega⟩
  | 5 => tmp ⟨5, by omega⟩
  | _ + 6 => src 1

private structure RehashBundle where
  nPre : ℕ
  cPre : ℕ
  emitPre : ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (6 + nPre + 1) → Fin r) → CoreCode r
  nSamp : ℕ
  cSamp : ℕ
  emitSamp : SampEmit nSamp
  nReb : ℕ
  cReb : ℕ
  emitReb : RebEmit nReb
  hPre : Store.Realizes.Spec coreSig .exact subtreePrePass
    WordEncoding.encode WordEncoding.encode PrePassStorePre (fun _ _ => 0) nPre cPre emitPre
  hSamp : SampSpec nSamp cSamp emitSamp
  hReb : RebSpec nReb cReb emitReb

private abbrev RehashBundle.nTail (E : RehashBundle) : ℕ := max E.nSamp (E.nReb + 1)
private abbrev RehashBundle.nWork (E : RehashBundle) : ℕ := max (E.nPre + 1) E.nTail
private abbrev RehashBundle.nScr (E : RehashBundle) : ℕ := 6 + E.nWork
private abbrev RehashBundle.cPot (E : RehashBundle) : ℕ := max 1 (max E.cPre E.cReb)
private abbrev RehashBundle.cTot (E : RehashBundle) : ℕ := 20658 + 3 * E.cSamp

private theorem RehashBundle.nScr_slot_lt (E : RehashBundle) {i : ℕ} (hi : i < 7) :
    i < 1 + E.nScr := by
  dsimp only [RehashBundle.nScr]
  omega

private theorem RehashBundle.nScr_pre_le (E : RehashBundle) :
    1 + (6 + E.nPre + 1) ≤ 1 + E.nScr := by
  dsimp only [RehashBundle.nScr, RehashBundle.nWork]
  omega

private theorem RehashBundle.nScr_pre_lt (E : RehashBundle) (j : Fin (6 + E.nPre + 1)) :
    1 + j.val < 1 + E.nScr :=
  (Nat.add_lt_add_left j.isLt 1).trans_le E.nScr_pre_le

private theorem RehashBundle.nScr_tail_le (E : RehashBundle) :
    7 + E.nTail ≤ 1 + E.nScr := by
  dsimp only [RehashBundle.nScr, RehashBundle.nWork]
  omega

private theorem RehashBundle.nScr_tail_lt (E : RehashBundle) (j : Fin E.nTail) :
    7 + j.val < 1 + E.nScr :=
  (Nat.add_lt_add_left j.isLt 7).trans_le E.nScr_tail_le

private def RehashBundle.emitPreStage (E : RehashBundle) {r : ℕ} (src : Fin 7 → Fin r)
    (tmp : Fin (1 + E.nScr) → Fin r) : CoreCode r :=
  .seq (E.emitPre src (fun j => tmp ⟨1 + j.val, E.nScr_pre_lt j⟩))
    (.seq (.op (.copy (tmp ⟨0, E.nScr_slot_lt (by decide)⟩) (tmp ⟨6, E.nScr_slot_lt (by decide)⟩)))
      (.op (.const (tmp ⟨6, E.nScr_slot_lt (by decide)⟩) 0)))

private def RehashBundle.emit (E : RehashBundle) {r : ℕ} (src : Fin 7 → Fin r)
    (tmp : Fin (1 + E.nScr) → Fin r) : CoreCode r :=
  .seq (E.emitPreStage src tmp)
    (emitTail E.emitSamp E.emitReb (rehashSampSrc src tmp) (rehashRebSrc src tmp)
      (fun j => tmp ⟨7 + j.val, E.nScr_tail_lt j⟩))

private theorem RehashBundle.tail_disj (E : RehashBundle) {r : ℕ} {src : Fin 7 → Fin r}
    {tmp : Fin (1 + E.nScr) → Fin r} (htmp : Function.Injective tmp)
    (hdisj : ∀ i j, src i ≠ tmp j) :
    let wk : Fin E.nTail → Fin r := fun j => tmp ⟨7 + j.val, E.nScr_tail_lt j⟩
    Function.Injective wk ∧ (∀ i j, rehashSampSrc src tmp i ≠ wk j) ∧
      (∀ i j, rehashRebSrc src tmp i ≠ wk j) := by
  have htne {a b : Fin (1 + E.nScr)} (hne : a.val ≠ b.val) : tmp a ≠ tmp b :=
    fun he => hne (congrArg Fin.val (htmp he))
  refine ⟨slice_inj (off := 7) (k := E.nTail) htmp E.nScr_tail_le,
    fun i j => ?_, fun i j => ?_⟩
  · rcases i with ⟨_ | _ | _ | _, _⟩ <;> dsimp only [rehashSampSrc]
    · exact hdisj 0 _
    · exact htne (show 2 ≠ 7 + j.val by omega)
    · exact htne (show 3 ≠ 7 + j.val by omega)
    · exact htne (show 6 ≠ 7 + j.val by omega)
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> dsimp only [rehashRebSrc]
    · exact hdisj 0 _
    · exact htne (show 1 ≠ 7 + j.val by omega)
    · exact htne (show 2 ≠ 7 + j.val by omega)
    · exact htne (show 3 ≠ 7 + j.val by omega)
    · exact htne (show 4 ≠ 7 + j.val by omega)
    · exact htne (show 5 ≠ 7 + j.val by omega)
    · exact hdisj 1 _

/-! ## Section 3: Buffer Transport and Shared Pre-Pass-to-Tail Runner -/

private theorem canonicalActiveCode_ne_zero {P : TreeSchedule} {qB ℓ₀ count1 extLen code : ℕ}
    (hc : CanonicalActiveCode P qB ℓ₀ count1 extLen code) : code ≠ 0 := by
  rcases hc with ⟨-, _, -, rfl⟩ | ⟨_, _, _, h2, -, -, -, -, rfl⟩ |
      ⟨_, _, -, -, rfl⟩ | ⟨-, _, -, rfl⟩
  · exact packSlotCode_ne_zero le_rfl
  · exact packSlotCode_ne_zero (Nat.one_le_of_lt h2)
  · exact packSlotCode_ne_zero (Nat.one_le_of_lt P.two_le_depth)
  · exact packSlotCode_ne_zero (Nat.succ_pos _)

private theorem add_cost_le {a b c₁ c₂ K s : ℕ}
    (ha : a ≤ c₁ * K * s) (hb : b ≤ c₂ * K * s) (hc : c₁ + c₂ ≤ 20613) :
    a + b ≤ 20613 * (K * s) :=
  calc a + b ≤ c₁ * K * s + c₂ * K * s := Nat.add_le_add ha hb
    _ = (c₁ + c₂) * (K * s) := by ring
    _ ≤ 20613 * (K * s) := Nat.mul_le_mul_right _ hc

private theorem full_valNew_ins {P : TreeSchedule} {d d' : P.PaddedDict}
    {key : Fin P.paddedUniv} {v : Fin P.valBound} (hd' : d' = Function.update d key (some v))
    (y : Fin P.paddedUniv) :
    Function.update (fun k => (d k).getD ⟨0, P.val_pos⟩) key v y =
      (d' y).getD ⟨0, P.val_pos⟩ := by
  by_cases hy : y = key
  · subst hy
    rw [hd', Function.update_self, Function.update_self, Option.getD_some]
  · rw [hd', Function.update_of_ne hy, Function.update_of_ne hy]

private theorem full_valNew_del {P : TreeSchedule} {d d' : P.PaddedDict}
    {key : Fin P.paddedUniv} (hd' : d' = Function.update d key none)
    {y : Fin P.paddedUniv} (hy : y ∈ P.paddedDom d') :
    (d y).getD ⟨0, P.val_pos⟩ = (d' y).getD ⟨0, P.val_pos⟩ := by
  rw [hd', P.paddedDom_update_none] at hy
  rw [hd', Function.update_of_ne (Finset.mem_erase.mp hy).1]

section Builders

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem runRehashPre (E : RehashBundle) {r w c : ℕ} {src : Fin 7 → Fin r}
    {tmp : Fin (1 + E.nScr) → Fin r} {a : PrePassArgs} {x : CoreData r}
    {Q : PrePassOut → AddressSpaceStore CorePort → Prop}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = WordEncoding.encode a)
    (hsafe : PrePassStorePre w a x.addressSpaces)
    (hst : Store.StoreTriple w x.addressSpaces (subtreePrePass a) c (StoreFootprint.only {.core})
      fun out s' => s' .cfg = x.addressSpaces .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (x.addressSpaces .core).frontier →
          (s' .core).mem idx = (x.addressSpaces .core).mem idx) ∧ Q out s') :
    ∃ (out : PrePassOut) (x₂ : CoreData r),
      CodeExecDist w (E.emitPreStage src tmp) x (coreFr x)
        ((E.cPre * (Store.cost (subtreePrePass a) x.addressSpaces + 1) + 2 : ℕ) : ℝ≥0∞)
        (PMF.pure x₂) ∧
      CoreRehashFrame h w tmp x x₂ ∧
      x₂.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) = out.delVal ∧
      x₂.regs ∘ rehashSampSrc src tmp =
        WordEncoding.encode (⟨a.lvl0, out.subRoot, out.len, 0⟩ : SampleSubtreeArgs) ∧
      x₂.regs ∘ rehashRebSrc src tmp = WordEncoding.encode
        (⟨a.lvl0, out.rootU1, out.subRoot, out.len, out.extLen, out.freshValLow,
          a.opMode⟩ : RebuildArgs) ∧
      Store.cost (subtreePrePass a) x.addressSpaces ≤ c ∧ Q out x₂.addressSpaces := by
  have htne {p q : Fin (1 + E.nScr)} (hne : p.val ≠ q.val) : tmp p ≠ tmp q :=
    fun he => hne (congrArg Fin.val (htmp he))
  obtain ⟨out, x₁, hpk₁, hf₁, hout, hcost, ⟨-, -, hQ⟩⟩ := runStoreStep (k := 7) (l := 6)
    (tmp := fun j => tmp ⟨1 + j.val, E.nScr_pre_lt j⟩) E.hPre
    (slice_inj (off := 1) (k := 6 + E.nPre + 1) htmp E.nScr_pre_le)
    (fun i _ => hdisj i _) hx hin hsafe hst (fun _ _ hq => hq.1) (fun _ _ ⟨_, ht, _⟩ => ht)
  let i0 : Fin (1 + E.nScr) := ⟨0, E.nScr_slot_lt (by decide)⟩
  let i6 : Fin (1 + E.nScr) := ⟨6, E.nScr_slot_lt (by decide)⟩
  let x₂ := (x₁.set (tmp i0) (x₁.regs (tmp i6))).set (tmp i6) 0
  have hpk := hpk₁.seq_eq_same (fun t => (hf₁.fr_eq t).ge)
    ((CodeExecPeak.copy (σ := coreSig) (B := .exact) (x := x₁) (d := tmp i0)
      (s := tmp i6)).seq_eq_same (fun _ => le_rfl) (CodeExecPeak.const (d := tmp i6) (fits_zero w)))
  have hk2 (i : Fin r) (h0 : i ≠ tmp i0) (h6 : i ≠ tmp i6) : x₂.regs i = x₁.regs i :=
    Eq.trans (Function.update_of_ne h6 0 _) (Function.update_of_ne h0 _ x₁.regs)
  have hkeep (i : Fin r) (hi : ∀ j, tmp j ≠ i) : x₂.regs i = x.regs i :=
    (hk2 i (hi i0).symm (hi i6).symm).trans (hf₁.regs_eq i fun _ => hi _)
  have ht (k : Fin 6) (hk : k.val < 5) :
      x₂.regs (tmp ⟨1 + k.val, E.nScr_slot_lt (by omega)⟩) = encPrePassOut out k :=
    (hk2 (tmp ⟨1 + k.val, E.nScr_slot_lt (by omega)⟩)
      (htne (show 1 + k.val ≠ 0 by omega)) (htne (show 1 + k.val ≠ 6 by omega))).trans (hout k)
  have ht0 : x₂.regs (tmp i0) = out.delVal :=
    Eq.trans (Function.update_of_ne (htne (p := i0) (q := i6) (show (0 : ℕ) ≠ 6 by decide)) 0 _)
      (Eq.trans (Function.update_self _ _ x₁.regs) ((hout 5).trans (encPrePassOut_coord_5 out)))
  have ht6 : x₂.regs (tmp i6) = 0 := Function.update_self _ _ _
  have hs0 : x₂.regs (src 0) = a.lvl0 :=
    (hkeep (src 0) fun j => (hdisj 0 j).symm).trans
      ((congrFun hin 0).trans (encPrePassArgs_coord_0 a))
  have hs1 : x₂.regs (src 1) = a.opMode :=
    (hkeep (src 1) fun j => (hdisj 1 j).symm).trans
      ((congrFun hin 1).trans (encPrePassArgs_coord_1 a))
  refine ⟨out, x₂, .of_codeExecPeak (hpk.mono (fun _ _ ⟨hz, hp⟩ =>
      ⟨hz, fun t => ((hp t).trans (hf₁.fr_eq t)).le⟩) le_rfl),
    ⟨(hf₁.bounded.set (hf₁.bounded.1 _)).set (fits_zero w), hf₁.cfg_eq, hf₁.width_eq,
      hf₁.frontier_eq, hkeep, hf₁.tail_eq⟩, ht0, ?_, ?_, hcost, hQ⟩
  · change x₂.regs ∘ rehashSampSrc src tmp = encSampleSubtreeArgs ⟨a.lvl0, out.subRoot, out.len, 0⟩
    exact funext fun i : Fin 4 => match i with
      | ⟨0, _⟩ => hs0.trans (encSampleSubtreeArgs_coord_0 ⟨a.lvl0, out.subRoot, out.len, 0⟩).symm
      | ⟨1, _⟩ => ((ht 1 (by decide)).trans (encPrePassOut_coord_1 out)).trans
          (encSampleSubtreeArgs_coord_1 ⟨a.lvl0, out.subRoot, out.len, 0⟩).symm
      | ⟨2, _⟩ => ((ht 2 (by decide)).trans (encPrePassOut_coord_2 out)).trans
          (encSampleSubtreeArgs_coord_2 ⟨a.lvl0, out.subRoot, out.len, 0⟩).symm
      | ⟨3, _⟩ => ht6.trans (encSampleSubtreeArgs_coord_3 ⟨a.lvl0, out.subRoot, out.len, 0⟩).symm
      | ⟨m + 4, hi⟩ => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 4 m))
  · let ra : RebuildArgs :=
      ⟨a.lvl0, out.rootU1, out.subRoot, out.len, out.extLen, out.freshValLow, a.opMode⟩
    change x₂.regs ∘ rehashRebSrc src tmp = encRebuildArgs ra
    exact funext fun i : Fin 7 => match i with
      | ⟨0, _⟩ => hs0.trans (encRebuildArgs_coord_0 ra).symm
      | ⟨1, _⟩ => ((ht 0 (by decide)).trans (encPrePassOut_coord_0 out)).trans
          (encRebuildArgs_coord_1 ra).symm
      | ⟨2, _⟩ => ((ht 1 (by decide)).trans (encPrePassOut_coord_1 out)).trans
          (encRebuildArgs_coord_2 ra).symm
      | ⟨3, _⟩ => ((ht 2 (by decide)).trans (encPrePassOut_coord_2 out)).trans
          (encRebuildArgs_coord_3 ra).symm
      | ⟨4, _⟩ => ((ht 3 (by decide)).trans (encPrePassOut_coord_3 out)).trans
          (encRebuildArgs_coord_4 ra).symm
      | ⟨5, _⟩ => ((ht 4 (by decide)).trans (encPrePassOut_coord_4 out)).trans
          (encRebuildArgs_coord_5 ra).symm
      | ⟨6, _⟩ => hs1.trans (encRebuildArgs_coord_6 ra).symm
      | ⟨m + 7, hi⟩ => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 7 m))

private abbrev emitLoopCtx (h : ValidRegime U V n R p_min q_min p_max q_max) (w ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (items : List (EmittedRec (canonicalSchedule h))) : SubtreeLoopCtx h :=
  { w := w, base := 0, lvl0 := ℓ₀, len := items.length, useAlt := 0, u₀ := u₀, S := S
    origKey := fun k => (items[k.val]'k.isLt).key
    origTags := fun k =>
      ((items[k.val]'k.isLt).code, (items[k.val]'k.isLt).val.val >>> valLowBitsOf h)
    modSet := Set.univ }

private def SampledBuf (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ rootU1 len count1 extLen fresh : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOut : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let g := coreSeedsOf h w mem
  let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ rootU1 u₀.val
  ∃ (xk : Fin len → Fin P.paddedUniv) (oldCode : Fin len → ℕ),
    Function.Injective xk ∧ Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀ ∧
    Monotone (fun k => (g.nodeAt P.depth le_rfl (xk k)).val) ∧
    (∀ k : Fin len,
      let t := readItemTuple (canonicalItemBuf h w 0) mem k.val
      t.f0 = (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
      t.f2 = (g.quotAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
      t.f3 = (g.nodeAt P.depth le_rfl (xk k)).val ∧
      t.f4 = oldCode k ∧ t.f5 = (valOut (xk k)).val >>> valLowBitsOf h) ∧
    Function.Injective oldCode ∧
    ∀ k : Fin len,
      (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits ℓ₀ / 4) ℓ₀ count1 extLen (oldCode k)) ∧
      (if oldCode k = 0 then fresh
        else readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (decodeSlotOff dec mem (oldCode k)) (valLowBitsOf h) w mem) =
        (valOut (xk k)).val % 2 ^ valLowBitsOf h

private structure SampledStep (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv)) (mem₂ mem_y : ℕ → ℕ) : Prop where
  ready : SeedsAndDescReady h w 0 (coreSeedsOf h w mem_y) mem_y
  bit_frame : SubtreeBitFrame h w 0 ℓ₀ u₀ 0 mem₂ mem_y
  seed_off : ∀ j (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
    (coreSeedsOf h w mem_y).seed j hj v = seeds.seed j hj v
  seed_good : ∀ j (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
    (canonicalSchedule h).IsGoodNodeSeed j ((coreSeedsOf h w mem_y).seed j hj v)
      ((coreSeedsOf h w mem_y).primSetAt S j hj v)

private theorem sampleBuf_of_prePass {w ℓ₀ rootU1 count1 extLen fresh : ℕ}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {seeds : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {valNew valOut : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    {items : List (EmittedRec (canonicalSchedule h))}
    (hcnt1 : count1 ≤ counts rootU1)
    (hsd : SeedsAndDescReady h w 0 seeds mem₀)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) counts vals mem₀)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ rootU1 u₀.val) ℓ₀ count1 extLen mem₀)
    (hcnodup : (items.map (·.code)).Nodup)
    (htoFinset : (items.map (·.key)).toFinset = seeds.activeAt S ℓ₀ hℓ₀ u₀)
    (hval_eq : ∀ x ∈ S, valNew x = valOut x)
    (hitems : ∀ it ∈ items, it.val = valNew it.key ∧
      ((it.code = 0 ∧ fresh = it.val.val % 2 ^ valLowBitsOf h) ∨
        (CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
            ℓ₀ count1 extLen it.code ∧
          readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
            (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ rootU1 u₀.val) mem₀ it.code)
            (valLowBitsOf h) w mem₀ = it.val.val % 2 ^ valLowBitsOf h)))
    (hpre : SampleSubtreeCorePre (emitLoopCtx h w ℓ₀ u₀ S items) mem₀)
    (hmp : SampleSubtreeMemPost (emitLoopCtx h w ℓ₀ u₀ S items) mem₀ mem₁) :
    SampledBuf h w ℓ₀ rootU1 items.length count1 extLen fresh hℓ₀ u₀ S valOut mem₁ := by
  let c := emitLoopCtx h w ℓ₀ u₀ S items
  obtain ⟨σ, hmono, hbuf⟩ := hmp.buf
  have hcode_inj : Function.Injective (fun k : Fin items.length => (items[k.val]'k.isLt).code) :=
    fun i j hij => Fin.ext ((hcnodup.getElem_inj_iff (i := i.val) (j := j.val)
      (hi := by simpa only [List.length_map] using i.isLt)
      (hj := by simpa only [List.length_map] using j.isLt)).mp
      (by simpa only [List.getElem_map] using hij))
  have hmem (k : Fin items.length) : items[(σ k).val]'(σ k).isLt ∈ items :=
    List.mem_iff_getElem.mpr ⟨(σ k).val, (σ k).isLt, rfl⟩
  have hveq (k : Fin items.length) :
      (items[(σ k).val]'(σ k).isLt).val = valOut (items[(σ k).val]'(σ k).isLt).key := by
    have hin : (items[(σ k).val]'(σ k).isLt).key ∈ seeds.activeAt S ℓ₀ hℓ₀ u₀ :=
      htoFinset ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem k, rfl⟩)
    exact (hitems _ (hmem k)).1.trans (hval_eq _ (mem_activeAt_iff.mp hin).1)
  refine ⟨c.origKey ∘ (σ : Fin items.length → Fin items.length),
    (fun k : Fin items.length => (items[k.val]'k.isLt).code) ∘ σ,
    hpre.origKey_inj.comp σ.injective, ?_, hmono, fun k => ?_,
    hcode_inj.comp σ.injective, fun k => ?_⟩
  · dsimp only [c]
    rw [Finset.image_comp, Finset.image_univ_equiv σ, hpre.img_eq]
    exact (activeAt_congr_ancestors (s₁ := coreSeedsOf h w mem₁) (s₂ := c.seeds mem₀) S hℓ₀ u₀
      fun i hi => hmp.seed_off i (hi.le.trans hℓ₀) _ fun ⟨h0i, _⟩ => Nat.not_le_of_lt hi h0i).symm
  · have ht := hbuf k
    exact ⟨ht.f0_eq, ht.f2_eq, ht.f3_eq, congrArg Prod.fst ht.tags_eq,
      (congrArg Prod.snd ht.tags_eq).trans
        (congrArg (fun v : Fin (canonicalSchedule h).valBound => v.val >>> valLowBitsOf h)
          (hveq k))⟩
  · dsimp only [Function.comp_apply, c, emitLoopCtx]
    rcases (hitems _ (hmem k)).2 with ⟨hc0, hfl⟩ | ⟨hcan, hlow⟩
    · exact ⟨Or.inl hc0, by rw [ite_eq_left hc0, hfl, hveq k]⟩
    · refine ⟨Or.inr hcan, ?_⟩
      rw [ite_eq_right (canonicalActiveCode_ne_zero hcan),
        decodeSlotOff_lowBits_of_subtreeBitFrame hU hV h1 hℓ₀ hru hcnt1 hsd.descRep
          hpool hext hmp.bit_frame hcan, hlow, hveq k]

private theorem pool_cnt_le_two_mul_nFloor {w : ℕ} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals mem) :
    cnts u₁.val ≤ 2 * (canonicalSchedule h).nFloor 1 := by
  have h1 : cnts u₁.val ≤ (canonicalSchedule h).tableCap 1 :=
    (hpool.root_bounds u₁.val (lt_rootPoolEnv_numRoots (fe := (canonicalTreeLayout h w 0).fe)
      u₁.isLt)).1
  have h2 : (canonicalSchedule h).tableCap 1 ≤ (canonicalSchedule h).nHigh 1 := by
    dsimp only [TreeSchedule.tableCap]
    rw [ite_eq_left rfl]
    exact Nat.sub_le _ _
  exact h1.trans (h2.trans ((canonicalSchedule h).nHigh_le_two_mul_nFloor
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)))

private theorem rehash_cost_le {ℓ₀ cSamp aPre aReb : ℕ}
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hA : aPre + aReb ≤
      20613 * ((maxLevelStepCost q_min p_max + 1) * (canonicalSchedule h).nFloor ℓ₀ ^ 2)) :
    let P := canonicalSchedule h
    (aPre + 3) + ((41 + cSamp * ∑ j ∈ Finset.Icc ℓ₀ P.depth,
        subtreeCount P ℓ₀ j * subtreeNodeCost P j) + aReb + 1) ≤
      (20658 + 3 * cSamp) * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2 := by
  intro P
  let K := maxLevelStepCost q_min p_max + 1
  let nf := P.nFloor ℓ₀
  let unit := K * nf ^ 2
  have hu1 : 1 ≤ unit := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 _ (P.nFloor_pos ℓ₀ hℓ₀))
  have hd_nf : P.depth ≤ nf := (Nat.le_succ _).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (depth_succ_sq_le_nFloor h ℓ₀))
  have hs : (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * subtreeNodeCost P j) ≤ 3 * unit :=
    (sampleSubtreeCost_le h h1).trans
      ((Nat.mul_le_mul_right nf (Nat.mul_le_mul_left (3 * K) hd_nf)).trans_eq (by
        dsimp only [unit]
        ring))
  have hcs : cSamp * (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * subtreeNodeCost P j) ≤
      3 * cSamp * unit := (Nat.mul_le_mul_left cSamp hs).trans_eq (by ring)
  have hA' : aPre + aReb ≤ 20613 * unit := hA
  have hrhs : (20658 + 3 * cSamp) * K * nf ^ 2 = 20658 * unit + 3 * cSamp * unit := by
    dsimp only [unit]
    ring
  change _ ≤ (20658 + 3 * cSamp) * K * nf ^ 2
  omega

private theorem runRehashFromPre (E : RehashBundle) {r w ℓ₀ rootU1 count1 : ℕ}
    {src : Fin 7 → Fin r} {tmp : Fin (1 + E.nScr) → Fin r} {a : PrePassArgs} {out : PrePassOut}
    {x x₂ : CoreData r} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {valNew valOut : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {Ppost : CoreData r → CoreData r → ℕ → Prop}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x)
    (hdist_pre : CodeExecDist w (E.emitPreStage src tmp) x (coreFr x)
      ((E.cPre * (Store.cost (subtreePrePass a) x.addressSpaces + 1) + 2 : ℕ) : ℝ≥0∞) (PMF.pure x₂))
    (hf_pre : CoreRehashFrame h w tmp x x₂)
    (hdel : x₂.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) = out.delVal)
    (hsIn : x₂.regs ∘ rehashSampSrc src tmp =
      WordEncoding.encode (⟨a.lvl0, out.subRoot, out.len, 0⟩ : SampleSubtreeArgs))
    (hrIn : x₂.regs ∘ rehashRebSrc src tmp = WordEncoding.encode
      (⟨a.lvl0, out.rootU1, out.subRoot, out.len, out.extLen, out.freshValLow,
        a.opMode⟩ : RebuildArgs))
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hlvl : a.lvl0 = ℓ₀) (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    (hcnt1 : count1 ≤ counts rootU1)
    (hsd₂ : SeedsAndDescReady h w 0 seeds (x₂.addressSpaces .core).mem)
    (hpool₂ : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) counts vals
      (x₂.addressSpaces .core).mem)
    (hbuf : PrePassBufPost h w 0 ℓ₀ hℓ₀ seeds rootU1 u₀ count1 S_new valNew out
      (x₂.addressSpaces .core).mem)
    (hval_eq : ∀ y ∈ S_new, valNew y = valOut y)
    (hlvl1 : ℓ₀ = 1 →
      (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤
          (seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card ∧
        (seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card ≤ (canonicalSchedule h).nHigh 1)
    (hanc : ∀ i, 1 ≤ i → ∀ (hi : i < ℓ₀),
      (canonicalSchedule h).IsGoodNodeSeed i
        (seeds.seed i (hi.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hi.le u₀))
        (seeds.primSetAt S_new i (hi.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hi.le u₀)))
    (hcont : ∀ (len : ℕ) (y : CoreData r),
      len = (seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card → CoreRehashReady h w y →
      SampledStep h w ℓ₀ u₀ seeds S_new (x₂.addressSpaces .core).mem (y.addressSpaces .core).mem →
      SampledBuf h w ℓ₀ rootU1 len count1 out.extLen out.freshValLow hℓ₀ u₀ S_new valOut
        (y.addressSpaces .core).mem →
      RebCont h w ⟨ℓ₀, rootU1, u₀.val, len, out.extLen, out.freshValLow, a.opMode⟩ y Ppost) :
    let P := canonicalSchedule h
    let card := (seeds.activeAt S_new ℓ₀ hℓ₀ u₀).card
    out.len = card ∧ ∃ (μ : PMF (CoreData r)) (T : ℝ≥0∞),
      CodeExecDist w (E.emit src tmp) x (coreFr x) T μ ∧
      ((ℓ₀ = 1 → P.nLow 1 ≤ card) →
        μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
          subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S_new ℓ₀ u₀ seeds) ∧
      (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
        z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) = out.delVal ∧
        ∃ y mc, Ppost y z mc) ∧
      (∀ (Φ₁ Φ₂ : CoreData r → ℕ) (φ₀ aPre aReb K : ℕ), E.cPot ≤ K →
        Store.cost (subtreePrePass a) x.addressSpaces + Φ₁ x₂ ≤ φ₀ + aPre →
        aPre + aReb ≤ 20613 * ((maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) →
        (∀ y z mc, Ppost y z mc → Φ₁ y = Φ₁ x₂ ∧ mc + Φ₂ z ≤ Φ₁ y + aReb) →
        T + ∑' z, μ z * ((K * Φ₂ z : ℕ) : ℝ≥0∞) ≤
          ((K * φ₀ + K * (E.cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) : ℕ) :
            ℝ≥0∞)) := by
  intro P card
  obtain ⟨items, hlen, hkn, hcn, htf, hemit, hitems⟩ := hbuf.items
  have hcard : items.length = card := prePass_len_eq_card_of_nodup hkn htf
  have hspre := sampleCorePre_of_emitPrefix hU hV h1 hℓ₀ hsd₂
    (fun he => ⟨(hlvl1 he).1.trans_eq hcard.symm, hcard.trans_le (hlvl1 he).2⟩)
    hanc hkn htf hemit
  rw [hlvl, hbuf.subRoot_eq, ← hlen] at hsIn
  rw [hlvl, hbuf.rootU1_eq, hbuf.subRoot_eq, ← hlen] at hrIn
  obtain ⟨hwk, hsD, hrD⟩ := E.tail_disj htmp hdisj
  obtain ⟨μ, T, hdist, hlaw, hsup, hpot⟩ := runDetThenTail (tmp := tmp) (Ppost := Ppost)
    E.hSamp E.hReb hwk hsD hrD
    (fun j => ⟨⟨7 + j.val, E.nScr_tail_lt j⟩, rfl⟩) (emitLoopCtx h w ℓ₀ u₀ S_new items)
    ⟨ℓ₀, rootU1, u₀.val, items.length, out.extLen, out.freshValLow, a.opMode⟩
    x x₂ seeds rfl hx hdist_pre hf_pre hsd₂.seeds_eq hsIn hrIn hspre fun y hy hmp =>
      hcont items.length y hcard hy
        ⟨⟨hmp.clmul, hmp.desc, rfl⟩, hmp.bit_frame,
          fun j hj v hn => (hmp.seed_off j hj v hn).trans
            (congrArg (fun sa : P.SeedAssignment => sa.seed j hj v) hsd₂.seeds_eq),
          hmp.seed_good⟩
        (sampleBuf_of_prePass hU hV h1 hℓ₀ hru hcnt1 hsd₂ hpool₂
          hbuf.ext_valid hcn htf hval_eq hitems hspre hmp)
  refine ⟨hlen.symm.trans hcard, μ, T, hdist,
    fun hG => hlaw (fun he => (hG he).trans_eq hcard.symm), fun z hz => ?_,
    fun Φ₁ Φ₂ φ₀ aPre aReb K hK ham_pre hA hrel => ?_⟩
  · obtain ⟨hf, hreg, hpp⟩ := hsup z hz
    exact ⟨hf, (hreg (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) fun j he =>
      absurd (congrArg Fin.val (htmp he))
        (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 7) j.val))).trans hdel, hpp⟩
  · have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
    have hKP : E.cPre ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
    have hKR : E.cReb ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
    refine hpot Φ₁ Φ₂ φ₀ (aPre + 3) aReb
      (E.cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) K hK1 hKR ?_
      (rehash_cost_le (cSamp := E.cSamp) h1 hℓ₀ hA) hrel
    let mcp := Store.cost (subtreePrePass a) x.addressSpaces
    calc E.cPre * (mcp + 1) + 2 + K * Φ₁ x₂
        ≤ K * (mcp + 1) + 2 * K + K * Φ₁ x₂ :=
          Nat.add_le_add_right
            (Nat.add_le_add (Nat.mul_le_mul_right _ hKP) (Nat.le_mul_of_pos_right 2 hK1)) _
      _ = K * (mcp + Φ₁ x₂ + 3) := by ring
      _ ≤ K * (φ₀ + aPre + 3) := Nat.mul_le_mul_left K (Nat.add_le_add_right ham_pre 3)
      _ = K * φ₀ + K * (aPre + 3) := by ring

/-! ## Section 4: Relaxed Level-`1` and Full-Tree Mode Runners -/

private structure Lvl1PreOut (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (op fresh : ℕ) (mem₀ mem₂ : ℕ → ℕ) : Prop where
  modifies : ModifiesStore (prePassFp h 1 op u₁) (coreView h w 0 mem₀) (coreView h w 0 mem₂)
  hdr_eq : ∀ u < (canonicalSchedule h).numNodes 1,
    readRootCount (canonicalTreeLayout h w 0).fe mem₂ u =
      readRootCount (canonicalTreeLayout h w 0).fe mem₀ u ∧
    readRootInsCount (canonicalTreeLayout h w 0).fe mem₂ u =
      readRootInsCount (canonicalTreeLayout h w 0).fe mem₀ u
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w 0 mem₂ .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem₂))
  root_count_eq : readRootCount (canonicalTreeLayout h w 0).fe mem₂ u₁.val = cnts u₁.val
  fresh_lt : fresh < 2 ^ valLowBitsOf h

section Lvl1

variable {r w delValExp : ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf valNew valOut : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {a : PrePassArgs} {x : Cslib.WordRAM.AddressSpace.Data CorePort r}

private theorem mkPrePassLvl1Ctx
    (hx : CoreRehashReady h w x) (hU : U ≤ 2 ^ w) (hV : Fits w V) (hlvl : a.lvl0 = 1)
    (hrdy : SeedsAndDescReady h w 0 seeds (x.addressSpaces .core).mem)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w 0).mm
      (leafX (canonicalSchedule h)) scheme (x.addressSpaces .core).mem)
    (hch : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
      (chooseTabOffOf (canonicalSchedule h)) (x.addressSpaces .core).mem)
    (hsub : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ (cnts u₁.val)
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get
        (coreView h w 0 (x.addressSpaces .core).mem)) (vals u₁.val))
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 (x.addressSpaces .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 (x.addressSpaces .core).mem)))
    (hns : ∀ j (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree 1 u₁ j v →
      NodeStoreSem seeds S_dom sl valOf h1j hjd v
        (st.nodeDom j h1j hjd v) (st.nodeQuery scheme j h1j hjd v))
    (hsl : ∀ y ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
      1 ≤ sl y ∧ sl y ≤ (canonicalSchedule h).depth)
    (hhi : (seeds.activeAt S_new 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card ≤
      (canonicalSchedule h).nHigh 1)
    (hmode : PrePassLvl1Mode h w seeds u₁ S_dom S_new valOf valNew a delValExp) :
    PrePassLvl1Ctx h w 0 (cnts u₁.val) delValExp scheme st cnts (vals u₁.val) vals seeds u₁
      S_dom S_new sl valOf valNew a
      ⟨(x.addressSpaces .core).mem, (x.addressSpaces .core).frontier⟩ :=
  let P := canonicalSchedule h
  let h1d := Nat.one_le_of_lt P.two_le_depth
  let hs₁ := hns 1 le_rfl h1d u₁ (P.inSubtree_refl u₁)
  ⟨hU, hV, hx.space_le, hx.wf, hlvl, hrdy, hmm, hch, hsub, hpool, le_rfl, fun _ _ => rfl,
    ⟨(st.nodeDom_one le_rfl h1d u₁).symm.trans hs₁.dom_eq,
      fun y hy hsy => (st.nodeQuery_one scheme le_rfl h1d u₁ _).symm.trans
        (hs₁.query_eq y hy hsy)⟩,
    fun j h2j hlt v hin =>
      let hs := hns j (Nat.one_le_of_lt h2j) hlt.le v hin
      ⟨(st.nodeDom_inner _ h2j hlt _ v).symm.trans hs.dom_eq,
        fun y hy hsy =>
          (st.nodeQuery_inner scheme _ h2j hlt _ v _).symm.trans (hs.query_eq y hy hsy)⟩,
    fun v hin =>
      let hs := hns P.depth h1d le_rfl v hin
      ⟨(st.nodeDom_depth _ _ v).symm.trans hs.dom_eq,
        fun y hy hsy => (st.nodeQuery_depth scheme _ _ v _).symm.trans (hs.query_eq y hy hsy)⟩,
    hsl, hhi.trans (nHigh_le_workMax P le_rfl h1d), hmode⟩

private theorem lvl1_mode_counts {len : ℕ}
    (hmode : PrePassLvl1Mode h w seeds u₁ S_dom S_new valOf valNew a delValExp)
    (hadd : cnts u₁.val + (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 =
      (seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card)
    (hlo : (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ len)
    (hlen : len =
      (seeds.activeAt S_new 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card) :
    let c1 := len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
    a.opMode ≠ 0 ∧ a.opMode ≤ 3 ∧
      (a.opMode = 0 → cnts u₁.val = 0) ∧ (a.opMode = 1 → cnts u₁.val + 1 = c1) ∧
      (a.opMode = 2 → cnts u₁.val = c1 + 1) ∧ (a.opMode = 3 → cnts u₁.val = c1) := by
  have hbp := (canonical_bridge_pool_params h).1
  rcases hmode with ⟨hop, -, y, -, -, hyn, hyS, hS, -⟩ |
      ⟨hop, z, -, hz, -, hS, -, -⟩ | ⟨hop, -, -, hS, -⟩
  · rw [hS, ← hyn, seeds.activeAt_insert_self,
      Finset.card_insert_of_notMem (fun hm => hyS (mem_activeAt_iff.mp hm).1), hyn] at hlen
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [hS, seeds.activeAt_erase] at hlen
    have hce := Finset.card_erase_add_one hz
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [hS] at hlen
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem runRehashLvl1 (E : RehashBundle)
    {src : Fin 7 → Fin r} {tmp : Fin (1 + E.nScr) → Fin r}
    {Ppost : (ℕ → ℕ) → CoreData r → CoreData r → ℕ → Prop}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = WordEncoding.encode a)
    (hu_lt : Fits w U) (hv_lt : Fits w V) (hlvl : a.lvl0 = 1)
    (hlen_bds :
      let P := canonicalSchedule h
      let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
      P.nLow 1 - 2 * P.delta 1 ≤ len ∧ len ≤ P.nHigh 1)
    (pctx : PrePassLvl1Ctx h w 0 (cnts u₁.val) delValExp scheme st cnts (vals u₁.val) vals seeds u₁
      S_dom S_new sl valOf valNew a
      ⟨(x.addressSpaces .core).mem, (x.addressSpaces .core).frontier⟩)
    (hveq : ∀ y ∈ S_new, valNew y = valOut y)
    (hcont : ∀ (mem₂ : ℕ → ℕ) (fresh : ℕ) (y : CoreData r),
      let P := canonicalSchedule h
      let h1d := Nat.one_le_of_lt P.two_le_depth
      let len := (seeds.activeAt S_new 1 h1d u₁).card
      Lvl1PreOut h w cnts vals u₁ a.opMode fresh (x.addressSpaces .core).mem mem₂ →
      CoreRehashReady h w y →
      SampledStep h w 1 u₁ seeds S_new mem₂ (y.addressSpaces .core).mem →
      SampledBuf h w 1 u₁.val len (cnts u₁.val) 0 fresh h1d u₁ S_new valOut
        (y.addressSpaces .core).mem →
      RebCont h w ⟨1, u₁.val, u₁.val, len, 0, fresh, a.opMode⟩ y (Ppost mem₂)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let pe := rootPoolEnv fe
    let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
    let B := E.cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2
    ∃ (x₂ : CoreData r) (μ : PMF (CoreData r)) (T : ℝ≥0∞),
      rootCountsOf fe (x₂.addressSpaces .core).mem = rootCountsOf fe (x.addressSpaces .core).mem ∧
      rootPoolPot pe cnts (x₂.addressSpaces .core).mem =
        rootPoolPot pe cnts (x.addressSpaces .core).mem ∧
      rootForestPot fe (x₂.addressSpaces .core).mem = rootForestPot fe (x.addressSpaces .core).mem ∧
      CodeExecDist w (E.emit src tmp) x (coreFr x) T μ ∧
      (P.nLow 1 ≤ len → μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
        subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S_new 1 u₁ seeds) ∧
      (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
        z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) = delValExp ∧
        ∃ y mc, Ppost (x₂.addressSpaces .core).mem y z mc) ∧
      (∀ (Φ₁ Φ₂ : CoreData r → ℕ) {aReb cReb : ℕ} (K : ℕ), E.cPot ≤ K →
        Φ₁ x₂ = Φ₁ x → aReb ≤ cReb * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2 →
        1565 + cReb ≤ 20613 →
        (∀ y z mc, Ppost (x₂.addressSpaces .core).mem y z mc →
          Φ₁ y = Φ₁ x₂ ∧ mc + Φ₂ z ≤ Φ₁ y + aReb) →
        T + ∑' z, μ z * ((K * Φ₂ z : ℕ) : ℝ≥0∞) ≤ ((K * Φ₁ x + K * B : ℕ) : ℝ≥0∞)) := by
  intro P fe pe len B
  have hU : U ≤ 2 ^ w := Nat.le_of_lt hu_lt
  have hV : V ≤ 2 ^ w := Nat.le_of_lt hv_lt
  obtain ⟨hsafe, hst⟩ := subtreePrePass_lvl1_storeTriple hx.cfg hx.width_eq hu_lt pctx
  obtain ⟨out, x₂, hdp, hfp, hdel, hsIn, hrIn, hc_pre, hpp⟩ :=
    runRehashPre E htmp hdisj hx hin hsafe hst
  have hmod_p := hpp.core_frame (0 + totalSpaceWords h w) hx.space_le
  obtain ⟨hrc_p, hhdr_p, -, -⟩ :=
    rootMeta_and_pot_of_coreModifies hU hmod_p rfl (by
      dsimp only [prePassFp]
      rw [ite_eq_right (by omega)])
  have hpool₂ := (sharedRootPoolRep_core_iff h hU hV (le_refl _) cnts vals _).mpr hpp.pool_rep
  obtain ⟨-, μ, T, hdist, hlaw, hsup, hpot⟩ := runRehashFromPre E htmp hdisj hx hdp hfp hdel
    hsIn hrIn hU hV le_rfl (Nat.one_le_of_lt P.two_le_depth) hlvl u₁.isLt le_rfl hpp.ready
    hpool₂ hpp.buf hveq (fun _ => hlen_bds)
    (fun _ h1 hi => absurd (h1.trans_lt hi) (Nat.lt_irrefl 1))
    (Ppost := Ppost (x₂.addressSpaces .core).mem)
    fun l y hl hy hss hsb => by
      rw [hpp.extLen_eq] at hsb ⊢
      subst hl
      exact hcont (x₂.addressSpaces .core).mem out.freshValLow y
        ⟨hmod_p, hhdr_p, hpp.pool_rep, hpp.root_count_eq, hpp.buf.fresh_lt⟩ hy hss hsb
  have hcp := prePassLvl1Cost_le h a.opMode (pool_cnt_le_two_mul_nFloor u₁ hpool₂)
  exact ⟨x₂, μ, T, hrc_p, hpp.pool_pot_eq cnts, hpp.forest_pot_eq, hdist,
    fun hG => hlaw fun _ => hG,
    fun z hz => match hsup z hz with | ⟨hf, hd, hp⟩ => ⟨hf, hd.trans hpp.delVal_eq, hp⟩,
    fun Φ₁ Φ₂ {aReb _} K hK hφ hcr hsum hrel =>
      hpot Φ₁ Φ₂ (Φ₁ x) (93 + prePassLvl1Cost P a.opMode (cnts u₁.val)) aReb K hK
        ((Nat.add_le_add hc_pre hφ.le).trans_eq (Nat.add_comm _ _))
        (add_cost_le hcp hcr hsum) hrel⟩

private theorem lvl1_run (E : RehashBundle)
    {src : Fin 7 → Fin r} {tmp : Fin (1 + E.nScr) → Fin r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = WordEncoding.encode a)
    (ctx : RehashLvl1Ctx h w delValExp scheme st cnts vals seeds u₁ S_dom S_new sl valOf valNew a
      (x.addressSpaces .core).mem) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let pe := rootPoolEnv fe
    let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
    let c1 := len - P.branchFactor 1 * P.nLow 2
    let B := E.cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2
    ∃ (μ : PMF (CoreData r)) (T : ℝ≥0∞),
      CodeExecDist w (E.emit src tmp) x (coreFr x) T μ ∧
      (P.nLow 1 ≤ len → μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
        subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S_new 1 u₁ seeds) ∧
      (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
        z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩) = delValExp ∧
        RehashLvl1Post h w a.opMode len scheme seeds S_new u₁ valNew cnts vals
          (x.addressSpaces .core).mem (z.addressSpaces .core).mem) ∧
      T ≤ ((E.cPot * B : ℕ) : ℝ≥0∞) ∧
      (∀ K, E.cPot ≤ K → T + ∑' z, μ z *
          ((K * (100 * rootPoolPot pe (Function.update cnts u₁.val c1)
            (z.addressSpaces .core).mem) : ℕ) : ℝ≥0∞) ≤
        ((K * (100 * rootPoolPot pe cnts (x.addressSpaces .core).mem) + K * B : ℕ) : ℝ≥0∞)) ∧
      ((∀ u < 2 * P.numNodes 1, cnts u = rootCountsOf fe (x.addressSpaces .core).mem u) →
        ∀ K, E.cPot ≤ K → T + ∑' z, μ z *
            ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
          ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞)) := by
  intro P fe pe len c1 B
  have hU : U ≤ 2 ^ w := Nat.le_of_lt ctx.u_lt
  obtain ⟨hne0, hle3, hcnt_e⟩ := lvl1_mode_counts ctx.mode ctx.cnt_add ctx.len_bounds.1 rfl
  obtain ⟨_, μ, T, hrc_p, hpp_p, hrf_p, hdist, hlaw, hsup, hpot⟩ := runRehashLvl1 E
    (Ppost := fun (mem₂ : ℕ → ℕ) (y z : CoreData r) (mc : ℕ) =>
      Lvl1TailPost h w a.opMode len scheme seeds S_new u₁ valNew cnts
        vals (x.addressSpaces .core).mem mem₂ (y.addressSpaces .core).mem
        (z.addressSpaces .core).mem mc)
    htmp hdisj hx hin ctx.u_lt ctx.v_lt ctx.lvl_eq ctx.len_bounds
    (mkPrePassLvl1Ctx hx hU ctx.v_lt ctx.lvl_eq ctx.ready ctx.mm_rep ctx.choose_rep
      ctx.subtree_rep ctx.pool_rep ctx.node_sem ctx.sl_bounds ctx.len_bounds.2 ctx.mode)
    (fun _ _ => rfl) fun _ _ _ hpo hy hss hsb => by
      obtain ⟨_, _, hxi, hxm, hmo, hbf', hoi, hok⟩ := hsb
      exact lvl1_tail_cont hU ctx.v_lt hle3 hy
        (hpo.modifies.mono (prePassFp_subset_rehashLvl1Fp hne0 u₁) Set.Subset.rfl)
        ctx.mm_rep ctx.choose_rep hpo.pool_rep ctx.len_bounds.2 (fun _ => hpo.root_count_eq)
        hcnt_e (fun h01 => h01.elim (fun h0 => (hne0 h0).elim) fun h1 => by
          simp only [rebuildStage1Add, h1, Nat.one_ne_zero, ↓reduceIte]
          exact ctx.pool_cap h1)
        hss.ready hss.bit_frame hss.seed_off hss.seed_good hxi hxm hmo hbf'
        (fun h0 => (hne0 h0).elim) (fun _ => ⟨hpo.fresh_lt, hoi, hok⟩)
  obtain ⟨hcr_w, hcr_p, hcr_f⟩ := rebuildLvl1OpCost_le h a.opMode
    (ctx.len_bounds.2.trans (P.nHigh_le_two_mul_nFloor (Nat.one_le_of_lt P.two_le_depth)))
  exact ⟨μ, T, hdist, hlaw,
    fun z hz => match hsup z hz with | ⟨hf, hd, _, _, ht⟩ => ⟨hf, hd, ht.post⟩,
    le_self_add.trans ((hpot (fun _ => 0) (fun _ => 0) E.cPot le_rfl rfl hcr_w (by decide)
      (fun _ _ _ ht => ⟨rfl, (Nat.add_zero _).trans_le
        (ht.wc.trans_eq (Nat.zero_add _).symm)⟩)).trans_eq (by rw [Nat.mul_zero, Nat.zero_add])),
    fun K hK => hpot (fun q => 100 * rootPoolPot pe cnts (q.addressSpaces .core).mem)
      (fun q => 100 * rootPoolPot pe (Function.update cnts u₁.val c1) (q.addressSpaces .core).mem)
      K hK (congrArg (fun v : ℕ => 100 * v) hpp_p) hcr_p (by decide)
      (fun _ _ _ ht => ⟨congrArg (fun v : ℕ => 100 * v) ht.pool_eq, ht.pool_am⟩),
    fun hce K hK => hpot (fun q => rootForestPot fe (q.addressSpaces .core).mem)
      (fun q => rootForestPot fe (q.addressSpaces .core).mem) K hK hrf_p hcr_f (by decide)
      (fun _ _ _ ht => ⟨ht.forest_eq,
        ht.forest_am fun u hu => (hce u hu).trans (congrFun hrc_p u).symm⟩)⟩

end Lvl1

private def FullRunOut (E : RehashBundle) {r : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d d' : (canonicalSchedule h).PaddedDict)
    (key : Fin (canonicalSchedule h).paddedUniv) (a : PrePassArgs)
    (src : Fin 7 → Fin r) (tmp : Fin (1 + E.nScr) → Fin r) (x : CoreData r) : Prop :=
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let B := E.cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2
  ∃ (μ : PMF (CoreData r)) (T : ℝ≥0∞),
    CodeExecDist w (E.emit src tmp) x (coreFr x) T μ ∧
    μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
      subtreeSeedPMF P (canonicalSchedule_concentrationReady h) (P.paddedDom d') ℓ₀
        (st.seeds.nodeAt ℓ₀ hℓ₀ key) st.seeds ∧
    (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
      RehashFullPost h w padCard ℓ₀ a.opMode h1₀ hℓ₀ scheme st d d' key
        (z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos E.nScr⟩)) (z.addressSpaces .core).mem) ∧
    (∀ K, E.cPot ≤ K → T + ∑' z, μ z *
        ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞))

section Full

variable {r w padCard ℓ₀ : ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {d d' : (canonicalSchedule h).PaddedDict}
  {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {key : Fin (canonicalSchedule h).paddedUniv} {a : PrePassArgs}

private theorem full_mode_facts {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {mem : ℕ → ℕ}
    (ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a mem) :
    let P := canonicalSchedule h
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
    (P.nLow 0 ≤ (P.paddedDom d').card ∧ (P.paddedDom d').card ≤ P.nHigh 0) ∧
    RebuildFullMode P d d' key a.opMode ∧
    (∀ y, (y ∈ P.paddedDom d' ↔ y ∈ P.paddedDom d) ∨ y = key) ∧
    (∀ j (hj : j ≤ ℓ₀),
      P.nLow j ≤ (st.seeds.activeAt (P.paddedDom d') j (hj.trans hℓ₀) (P.ancestorAt hj u₀)).card ∧
      (st.seeds.activeAt (P.paddedDom d') j (hj.trans hℓ₀) (P.ancestorAt hj u₀)).card ≤
        P.nHigh j) := by
  intro P u₀
  obtain ⟨hlo0, hhi0⟩ := ctx.wf_padded.goodSeeds.1
  have hpr : (P.nLow 0 ≤ (P.paddedDom d').card ∧ (P.paddedDom d').card ≤ P.nHigh 0) ∧
      RebuildFullMode P d d' key a.opMode := by
    rcases ctx.mode with ⟨hop, hnk, ⟨hv, hd'⟩, hhi⟩ | ⟨hop, hk, hd', hlo⟩
    · refine ⟨⟨?_, hhi⟩, Or.inl ⟨hop, hnk, _, hd'⟩⟩
      rw [hd', P.paddedDom_update_some]
      exact hlo0.trans (Finset.card_le_card (Finset.subset_insert _ _))
    · refine ⟨⟨hlo, ?_⟩, Or.inr (Or.inl ⟨hop, hk, hd'⟩)⟩
      rw [hd', P.paddedDom_update_none]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hhi0
  obtain ⟨-, -, hdeq, -, -, -⟩ := rebuild_mode_dom hpr.2
  refine ⟨hpr.1, hpr.2, fun y => ?_, fun j hj => ?_⟩
  · by_cases hy : y = key
    · exact Or.inr hy
    · refine Or.inl ?_
      rewrite [P.mem_paddedDom_iff, P.mem_paddedDom_iff, hdeq y hy]
      exact Iff.rfl
  · obtain ⟨-, hbds, -⟩ := st.seeds.ancestorsGood_invariants hpr.1 j (hj.trans hℓ₀)
      (P.ancestorAt hj u₀) fun i hi => by
        rw [P.ancestorAt_trans hi.le hj u₀]
        exact ctx.below_good i (hi.trans_le hj)
    exact hbds

private theorem full_lvl1_mode {h1d : 1 ≤ (canonicalSchedule h).depth} {mem : ℕ → ℕ}
    (ctx : RehashFullCtx h w padCard 1 h1d scheme st d d' storeLvl key a mem) :
    let P := canonicalSchedule h
    let dv := if 1 = 1 ∧ a.opMode = 2 then (d key).elim 0 Fin.val else 0
    ∃ valNew : Fin P.paddedUniv → Fin P.valBound,
      (∀ y ∈ P.paddedDom d', valNew y = (d' y).getD ⟨0, P.val_pos⟩) ∧
      PrePassLvl1Mode h w st.seeds (st.seeds.nodeAt 1 h1d key) (P.paddedDom d) (P.paddedDom d')
        (fun k => (d k).getD ⟨0, P.val_pos⟩) valNew a dv := by
  intro P dv
  rcases ctx.mode with ⟨hop, hnk, ⟨hv, hd'⟩, -⟩ | ⟨hop, hk, hd', -⟩
  · refine ⟨Function.update (fun k => (d k).getD ⟨0, P.val_pos⟩) key
      ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩,
      fun y _ => full_valNew_ins hd' y,
      Or.inl ⟨hop, ?_, key, hv, Or.inl ctx.key_enc, rfl, hnk,
        (congrArg P.paddedDom hd').trans (P.paddedDom_update_some d key _), rfl⟩⟩
    dsimp only [dv]
    rw [ite_eq_right (by omega)]
  · refine ⟨fun k => (d k).getD ⟨0, P.val_pos⟩, fun _ hy => full_valNew_del hd' hy,
      Or.inr (Or.inl ⟨hop, key, Or.inl ctx.key_enc, mem_activeAt_iff.mpr ⟨hk, rfl⟩,
        fun _ h1j hjd => st.seeds.injOn_idAt_activeAt ctx.wf_padded.goodSeeds h1j hjd _,
        (congrArg P.paddedDom hd').trans (P.paddedDom_update_none d key), rfl,
        ?_⟩)⟩
    dsimp only [dv]
    rw [ite_eq_left (show 1 = 1 ∧ a.opMode = 2 from ⟨rfl, hop⟩)]
    cases d key <;> rfl

private theorem full_sample_prep {u₁ : ℕ} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {mem₀ mem_pre mem₂ mem_y : ℕ → ℕ}
    (ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a mem₀)
    (hpost : (canonicalSchedule h).nLow 0 ≤ ((canonicalSchedule h).paddedDom d').card ∧
      ((canonicalSchedule h).paddedDom d').card ≤ (canonicalSchedule h).nHigh 0)
    (hdiff : ∀ q, (q ∈ (canonicalSchedule h).paddedDom d' ↔
      q ∈ (canonicalSchedule h).paddedDom d) ∨ q = key)
    (hu₁ : ℓ₀ = 1 → (st.seeds.nodeAt ℓ₀ hℓ₀ key).val = u₁)
    (hmod_p : ModifiesStore (prePassFp h ℓ₀ a.opMode (st.seeds.nodeAt ℓ₀ hℓ₀ key))
      (coreView h w 0 mem_pre) (coreView h w 0 mem₂))
    (hss : SampledStep h w ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) st.seeds
      ((canonicalSchedule h).paddedDom d') mem₂ mem_y) :
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
    ModifiesStore (sampleFp h ℓ₀ u₀) (coreView h w 0 mem₂) (coreView h w 0 mem_y) ∧
    ModifiesStore (preRebuildFp h ℓ₀ u₀ u₁) (coreView h w 0 mem_pre) (coreView h w 0 mem_y) ∧
    (coreSeedsOf h w mem_y).AllGoodSeeds ((canonicalSchedule h).paddedDom d') := by
  have hmod_s := subtreeBitFrame_to_coreModifies ctx.lvl_pos hss.bit_frame
  exact ⟨hmod_s,
    (hmod_p.mono (prePassFp_subset_preRebuildFp hℓ₀ _) Set.Subset.rfl).trans
      (hmod_s.mono (sampleFp_subset_preRebuildFp _ ctx.lvl_pos hu₁) Set.Subset.rfl),
    allGoodSeeds_of_subtree_sample hℓ₀ _ ctx.wf_padded.goodSeeds.2 hpost
      (fun q => (hdiff q).imp_right (congrArg (st.seeds.nodeAt ℓ₀ hℓ₀)))
      ctx.below_good hss.seed_off hss.seed_good⟩

private theorem full_rebCont_of_triple {cWc : ℕ}
    {h1₀ : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {rebA : RebuildArgs} {y : CoreData r} {Q : CoreData r → CoreData r → ℕ → Prop}
    (hU : U ≤ 2 ^ w)
    (hsr : RebuildStorePre w rebA y.addressSpaces)
    (hstr : Store.StoreTriple w y.addressSpaces (subtreeRebuild rebA) cWc
      (StoreFootprint.only {.core}) fun _ s' =>
        RebuildFullPost h w padCard ℓ₀ h1₀ hℓ₀ scheme st
          (coreSeedsOf h w (y.addressSpaces .core).mem) d d' u₀ key rebA y.addressSpaces s')
    (hQ : ∀ z : CoreData r, RebuildFullPost h w padCard ℓ₀ h1₀ hℓ₀ scheme st
        (coreSeedsOf h w (y.addressSpaces .core).mem) d d' u₀ key rebA y.addressSpaces
        z.addressSpaces → Q y z (Store.cost (subtreeRebuild rebA) y.addressSpaces)) :
    RebCont h w rebA y fun y' z mc =>
      RebuildSpliceOut h w padCard ℓ₀ rebA.opMode h1₀ hℓ₀ scheme st
        (coreSeedsOf h w (z.addressSpaces .core).mem) d d' key (z.addressSpaces .core).mem ∧
      Q y' z mc := by
  refine ⟨cWc, _, hsr, hstr, fun _ _ hp => hp.cfg_eq, fun _ _ hp => hp.tail_eq,
    fun z _ _ hp => ?_⟩
  obtain ⟨st', _, hseeds, -, hts, -⟩ := hp.splice
  have htm := (treeMemRep_iff_treeStoreRep h hU le_rfl scheme st' _).mpr hts
  have hg : coreSeedsOf h w (z.addressSpaces .core).mem =
      coreSeedsOf h w (y.addressSpaces .core).mem :=
    (extractAllSeeds_eq_of_treeMemRep htm).trans hseeds
  refine ⟨hg, ?_, hQ z hp⟩
  rw [hg]
  exact hp.splice

private theorem full_lvl1_run (E : RehashBundle) {h1d : 1 ≤ (canonicalSchedule h).depth}
    {src : Fin 7 → Fin r} {tmp : Fin (1 + E.nScr) → Fin r} {x : CoreData r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = WordEncoding.encode a)
    (ctx : RehashFullCtx h w padCard 1 h1d scheme st d d' storeLvl key a
      (x.addressSpaces .core).mem) :
    FullRunOut E h w padCard 1 le_rfl h1d scheme st d d' key a src tmp x := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let u₁ := st.seeds.nodeAt 1 h1d key
  let len := (st.seeds.activeAt (P.paddedDom d') 1 h1d u₁).card
  have hU : U ≤ 2 ^ w := Nat.le_of_lt ctx.key_enc.1
  obtain ⟨hpost, hrm, hdiff, hanc_bds⟩ := full_mode_facts ctx
  have hb1 : P.nLow 1 ≤ len ∧ len ≤ P.nHigh 1 := by
    have hb := hanc_bds 1 le_rfl
    rwa [P.ancestorAt_refl u₁] at hb
  obtain ⟨valNew, hveq, hmode⟩ := full_lvl1_mode ctx
  have htm := (treeMemRep_iff_treeStoreRep h hU (le_refl _) scheme st _).mpr ctx.tree_rep
  obtain ⟨cnts, vals, hpool₀, -, hsub⟩ := ctx.tree_rep.forest
  obtain ⟨_, μ, T, -, -, hrf_p, hdist, hlaw, hsup, hpot⟩ := runRehashLvl1 E
    (Ppost := fun (mem₂ : ℕ → ℕ) (y z : CoreData r) (mc : ℕ) =>
      RebuildSpliceOut h w padCard 1 a.opMode le_rfl h1d scheme st
        (coreSeedsOf h w (z.addressSpaces .core).mem) d d' key (z.addressSpaces .core).mem ∧
      rootForestPot fe (y.addressSpaces .core).mem = rootForestPot fe mem₂ ∧
      mc + rootForestPot fe (z.addressSpaces .core).mem ≤
        rootForestPot fe (y.addressSpaces .core).mem +
          rebuildLvl1ForestAmortCost P len a.opMode)
    htmp hdisj hx hin ctx.key_enc.1 ctx.v_lt ctx.lvl_eq ⟨(Nat.sub_le _ _).trans hb1.1, hb1.2⟩
    (mkPrePassLvl1Ctx (valOf := fun k => (d k).getD ⟨0, P.val_pos⟩)
      hx hU ctx.v_lt ctx.lvl_eq (SeedsAndDescReady.of_treeMemRep htm)
      htm.mmTabRep htm.chooseRep (hsub u₁) hpool₀
      (fun j h1j hjd v _ => ⟨ctx.wf_padded.dom_eq j h1j hjd v, fun y hy hsl => by
        obtain ⟨hyd, hyn⟩ := mem_activeAt_iff.mp hy
        obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d y).mp hyd)
        exact ctx.wf_padded.query_eq_of_storeLvl j h1j hjd v y ((d y).getD ⟨0, P.val_pos⟩)
          (by rw [hvl, Option.getD_some]) hyn hsl⟩)
      (fun _ hy => ctx.wf_padded.storeLvl_bounds _ (mem_activeAt_iff.mp hy).1) hb1.2 hmode)
    hveq fun _ fresh _ hpo hy hss hsb => by
      have hcu : cnts u₁.val = readRootCount fe (x.addressSpaces .core).mem u₁.val :=
        hpo.root_count_eq.symm.trans (hpo.hdr_eq u₁.val u₁.isLt).1
      rw [hcu] at hsb
      obtain ⟨xk, oc, hxi, hxm, hmo, hbf', hoi, hok⟩ := hsb
      obtain ⟨hmod_s, hmod_ps, hgn⟩ := full_sample_prep (u₁ := u₁.val) ctx hpost hdiff
        (fun _ => rfl) hpo.modifies hss
      obtain ⟨-, -, -, hrf_s⟩ := rootMeta_and_pot_of_coreModifies hU hmod_s rfl rfl
      obtain ⟨hsr, hstr⟩ := subtreeRebuild_lvl1_full_storeTriple
        (a := ⟨1, u₁.val, u₁.val, len, 0, fresh, a.opMode⟩)
        ⟨hU, ctx.v_lt, hy.cfg, hy.width_eq, (Nat.zero_add _).symm.trans_le hy.space_le, hy.wf,
          rfl, rfl, rfl, htm, ctx.wf_padded, hrm, rfl, hgn, hmod_ps,
          hss.ready, hxi, hxm, hmo, hbf', hpo.fresh_lt, hoi, hok⟩
      refine full_rebCont_of_triple hU hsr hstr fun _ hp => ⟨hrf_s, ?_⟩
      have hfa := hp.forest_amort
      dsimp only at hfa
      rw [ite_eq_left rfl] at hfa
      exact (Nat.le_add_right _ _).trans hfa
  obtain ⟨-, -, hcr_f⟩ := rebuildLvl1OpCost_le h a.opMode
    (hb1.2.trans (P.nHigh_le_two_mul_nFloor h1d))
  exact ⟨μ, T, hdist, hlaw hb1.1,
    fun z hz => match hsup z hz with | ⟨hf, hd, _, _, hsp, _⟩ => ⟨hf, ⟨hsp, hd⟩⟩,
    fun K hK => hpot (fun q => rootForestPot fe (q.addressSpaces .core).mem)
      (fun q => rootForestPot fe (q.addressSpaces .core).mem) K hK hrf_p hcr_f (by decide)
      (fun _ _ _ ⟨_, he, ha⟩ => ⟨he, ha⟩)⟩

private theorem full_ge2_mode (h2₀ : 2 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {mem : ℕ → ℕ}
    (ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a mem)
    (hanc_bds : ∀ j (hj : j ≤ ℓ₀),
      (canonicalSchedule h).nLow j ≤
          (st.seeds.activeAt ((canonicalSchedule h).paddedDom d') j (hj.trans hℓ₀)
            ((canonicalSchedule h).ancestorAt hj (st.seeds.nodeAt ℓ₀ hℓ₀ key))).card ∧
        (st.seeds.activeAt ((canonicalSchedule h).paddedDom d') j (hj.trans hℓ₀)
            ((canonicalSchedule h).ancestorAt hj (st.seeds.nodeAt ℓ₀ hℓ₀ key))).card ≤
          (canonicalSchedule h).nHigh j) :
    let P := canonicalSchedule h
    ∃ valNew : Fin P.paddedUniv → Fin P.valBound,
      (∀ y ∈ P.paddedDom d', valNew y = (d' y).getD ⟨0, P.val_pos⟩) ∧
      PrePassGe2Mode h w ℓ₀ h2₀ hℓ₀ st.seeds (st.seeds.nodeAt ℓ₀ hℓ₀ key) d
        (rebuildPreDom P d key a.opMode) (P.paddedDom d') valNew a := by
  intro P
  rcases ctx.mode with ⟨hop, hnk, ⟨hv, hd'⟩, hhi⟩ | ⟨hop, hk, hd', -⟩
  · have hdom : P.paddedDom d' = insert key (P.paddedDom d) :=
      (congrArg P.paddedDom hd').trans (P.paddedDom_update_some d key _)
    have hcap : (P.paddedDom d).card < P.cap := by
      have hhi' : (P.paddedDom d').card ≤ P.nHigh 0 := hhi
      rw [hdom, Finset.card_insert_of_notMem hnk, P.nHigh_zero_eq] at hhi'
      exact Nat.lt_of_succ_le hhi'
    have h1lt : (st.seeds.activeAt (P.paddedDom d) 1 (Nat.one_le_of_lt P.two_le_depth)
        (P.ancestorAt (Nat.one_le_of_lt h2₀) (st.seeds.nodeAt ℓ₀ hℓ₀ key))).card < P.nHigh 1 := by
      have hb := (hanc_bds 1 (Nat.one_le_of_lt h2₀)).2
      rw [hdom, st.seeds.ancestorAt_nodeAt (Nat.one_le_of_lt h2₀) hℓ₀ key,
        st.seeds.activeAt_insert_self,
        Finset.card_insert_of_notMem (fun hm => hnk (mem_activeAt_iff.mp hm).1)] at hb
      rw [st.seeds.ancestorAt_nodeAt (Nat.one_le_of_lt h2₀) hℓ₀ key]
      exact Nat.lt_of_succ_le hb
    refine ⟨Function.update (fun k => (d k).getD ⟨0, P.val_pos⟩) key
      ⟨a.insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩,
      fun y _ => full_valNew_ins hd' y,
      Or.inl ⟨hop, key, hv, ctx.key_enc, rfl, hnk, hcap, h1lt,
        ?_, hdom, rfl⟩⟩
    dsimp only [rebuildPreDom]
    rw [ite_eq_right (by omega)]
  · have hdom : P.paddedDom d' = (P.paddedDom d).erase key :=
      (congrArg P.paddedDom hd').trans (P.paddedDom_update_none d key)
    refine ⟨fun k => (d k).getD ⟨0, P.val_pos⟩, fun _ hy => full_valNew_del hd' hy,
      Or.inr (Or.inl ⟨hop, key, ctx.key_enc, rfl, hk,
        fun j _ hj => ?_, ?_, hdom, rfl⟩)⟩
    · have hb := (hanc_bds j hj).1
      rw [hdom, st.seeds.ancestorAt_nodeAt hj hℓ₀ key, st.seeds.activeAt_erase] at hb
      have hce := Finset.card_erase_add_one
        ((mem_activeAt_iff (seeds := st.seeds) (hℓ := hj.trans hℓ₀)).mpr ⟨hk, rfl⟩)
      exact Nat.lt_of_succ_le ((Nat.add_le_add_right hb 1).trans_eq hce)
    · dsimp only [rebuildPreDom]
      rw [ite_eq_left hop]

private theorem full_ge2_cont {l : ℕ} (h2₀ : 2 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {st_pre : (canonicalSchedule h).TreeState} {sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {out : PrePassOut} {s₀ s₂ s_pre : Memory.State} {vals_pre : ℕ → ℕ → ℕ}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)} {y : CoreData r}
    (hps : PrePassGe2PreState h w 0 padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl
      (st.seeds.nodeAt ℓ₀ hℓ₀ key) (rebuildPreDom (canonicalSchedule h) d key a.opMode)
      ((canonicalSchedule h).paddedDom d') valNew a s₀ out s₂ s_pre st_pre sl_pre vals_pre ys)
    (ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a s₀.mem)
    (hsp₀ : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hpost : (canonicalSchedule h).nLow 0 ≤ ((canonicalSchedule h).paddedDom d').card ∧
      ((canonicalSchedule h).paddedDom d').card ≤ (canonicalSchedule h).nHigh 0)
    (hrm : RebuildFullMode (canonicalSchedule h) d d' key a.opMode)
    (hdiff : ∀ q, (q ∈ (canonicalSchedule h).paddedDom d' ↔
      q ∈ (canonicalSchedule h).paddedDom d) ∨ q = key)
    (hfit₂ : ∀ idx, Fits w (s₂.mem idx)) (hy : CoreRehashReady h w y)
    (hl : l = (st.seeds.activeAt ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀
      (st.seeds.nodeAt ℓ₀ hℓ₀ key)).card)
    (hss : SampledStep h w ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) st.seeds
      ((canonicalSchedule h).paddedDom d') s₂.mem (y.addressSpaces .core).mem)
    (hsb : SampledBuf h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) (st.seeds.nodeAt ℓ₀ hℓ₀ key)).val l
      (prePassCounts (canonicalTreeLayout h w 0).fe a.opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) (st.seeds.nodeAt ℓ₀ hℓ₀ key)).val
        s_pre.mem
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) (st.seeds.nodeAt ℓ₀ hℓ₀ key)).val)
      out.extLen out.freshValLow hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key)
      ((canonicalSchedule h).paddedDom d')
      (fun k => (d' k).getD ⟨0, (canonicalSchedule h).val_pos⟩) (y.addressSpaces .core).mem) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let h1₀ := Nat.one_le_of_lt h2₀
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
    let u₁ := P.ancestorAt h1₀ u₀
    RebCont h w ⟨ℓ₀, u₁.val, u₀.val, l, out.extLen, out.freshValLow, a.opMode⟩ y fun y' z mc =>
      RebuildSpliceOut h w padCard ℓ₀ a.opMode h1₀ hℓ₀ scheme st
        (coreSeedsOf h w (z.addressSpaces .core).mem) d d' key (z.addressSpaces .core).mem ∧
      prePassForestPot fe (prePassCounts fe a.opMode u₁.val (y'.addressSpaces .core).mem)
          (y'.addressSpaces .core).mem =
        prePassForestPot fe (prePassCounts fe a.opMode u₁.val s₂.mem) s₂.mem ∧
      mc + rootForestPot fe (z.addressSpaces .core).mem ≤
        prePassForestPot fe (prePassCounts fe a.opMode u₁.val (y'.addressSpaces .core).mem)
          (y'.addressSpaces .core).mem +
        rebuildGe2ForestAmortCost P ℓ₀ (st.seeds.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card
          out.extLen := by
  intro P fe h1₀ u₀ u₁
  subst hl
  have hne1 : ℓ₀ ≠ 1 := Nat.ne_of_gt h2₀
  have hU : U ≤ 2 ^ w := Nat.le_of_lt ctx.key_enc.1
  have hV : V ≤ 2 ^ w := Nat.le_of_lt ctx.v_lt
  obtain ⟨xk, oc, hxi, hxm, hmo, hbf', hoi, hok⟩ := hsb
  obtain ⟨hmod_s, hmod_ps, hgn⟩ := full_sample_prep (u₁ := u₁.val) ctx hpost hdiff
    (fun h1 => (hne1 h1).elim)
    (hps.core_frame (0 + totalSpaceWords h w) (hsp₀.trans_eq hps.pre_frontier_eq.symm)) hss
  obtain ⟨hrc_s, hhdr_s, hpp_s, -⟩ := rootMeta_and_pot_of_coreModifies hU hmod_s rfl rfl
  have hext_cap : out.extLen ≤ workMaxSubtreeItems P := hps.buf.ext_valid.len_le_cap h1₀ hℓ₀
  have hys_le : ys.length ≤ workMaxSubtreeItems P :=
    (Nat.le_add_right _ _).trans (hps.extLen_eq.symm.trans_le hext_cap)
  have hpb : RebuildGe2PreBundle h w padCard ℓ₀ out.extLen a.opMode h2₀ hℓ₀ scheme st st_pre
      (coreSeedsOf h w (y.addressSpaces .core).mem) d d' storeLvl sl_pre u₀ key vals_pre ys
      s_pre.mem (y.addressSpaces .core).mem :=
    ⟨hps.tree_rep, ctx.wf_padded, hrm, rfl, hgn, fun hop2 => by
        obtain ⟨z, hzk, -, -, -, hdl, -⟩ := hps.prefix_del hop2
        have hze : z = key := Fin.ext (by
          rcases hzk.2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
            rcases ctx.key_enc.2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
        subst z
        exact hdl,
      fun hne => match hps.prefix_keep hne with | ⟨_, hs, hsl, _⟩ => ⟨hs, hsl⟩,
      hmod_ps, hps.vals_agree, hps.ys_toFinset, hps.ys_ids, hps.extLen_eq,
      drainedExtPrefix_of_sampleFp hfit₂ hy.wf.mem_fits hmod_s hys_le hps.drained_ext,
      fun hop1 => by
        have hlt : ys.length < workMaxSubtreeItems P := by
          have he := hps.extLen_eq
          rw [ite_eq_left hop1] at he
          omega
        exact (rebuild_ext_of_mod (ℓ₀ := ℓ₀) (u₁ := u₁.val) (u₀ := u₀.val)
          (s := ⟨s₂.mem, 0⟩) (s' := ⟨(y.addressSpaces .core).mem, 0⟩) h
          ⟨Nat.two_pow_pos w, hfit₂⟩ ⟨Nat.two_pow_pos w, hy.wf.mem_fits⟩ hmod_s
          (fun _ => Set.notMem_empty _) hlt).trans (hps.fresh_ext hop1)⟩
  obtain ⟨hsr, hstr⟩ := subtreeRebuild_ge2_storeTriple
    (a := ⟨ℓ₀, u₁.val, u₀.val, (st.seeds.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card, out.extLen,
      out.freshValLow, a.opMode⟩)
    ⟨hU, ctx.v_lt, hy.cfg, hy.width_eq, (Nat.zero_add _).symm.trans_le hy.space_le, hy.wf,
      rfl, rfl, rfl, hpb,
      fun m h2m hml => ancWaitAt_of_sampleFp hfit₂ hy.wf.mem_fits hmod_s (hps.anc_ok m h2m hml),
      rebuild_pool_of_mod h hU hV hmod_s (fun _ => Set.notMem_empty _)
        (fun _ _ => Set.notMem_empty _) hps.pool_rep,
      hss.ready, hxi, hxm, hmo, hbf', hps.buf.fresh_lt, hoi, hok⟩
  refine full_rebCont_of_triple hU hsr hstr fun _ hp => ⟨?_, ?_⟩
  · dsimp only [prePassForestPot, prePassCounts, fe]
    rw [hrc_s, (hhdr_s u₁.val u₁.isLt).1]
    exact congrArg₂ (fun p q : ℕ => 100 * p + 2500 * q) (hpp_s _)
      (Finset.sum_congr rfl fun u hu => (hhdr_s u (Finset.mem_range.mp hu)).2)
  · have hfa := hp.forest_amort
    dsimp only at hfa
    rwa [ite_eq_right hne1] at hfa

private theorem full_ge2_run (E : RehashBundle) (h2₀ : 2 ≤ ℓ₀)
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {src : Fin 7 → Fin r} {tmp : Fin (1 + E.nScr) → Fin r} {x : CoreData r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = WordEncoding.encode a)
    (ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a
      (x.addressSpaces .core).mem) :
    FullRunOut E h w padCard ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ scheme st d d' key a src tmp x := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  have h1₀ : 1 ≤ ℓ₀ := Nat.one_le_of_lt h2₀
  have hne1 : ℓ₀ ≠ 1 := Nat.ne_of_gt h2₀
  let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
  let u₁ := P.ancestorAt h1₀ u₀
  have hU : U ≤ 2 ^ w := Nat.le_of_lt ctx.key_enc.1
  have hV : V ≤ 2 ^ w := Nat.le_of_lt ctx.v_lt
  obtain ⟨hpost, hrm, hdiff, hanc_bds⟩ := full_mode_facts ctx
  obtain ⟨valNew, hveq, hmode⟩ := full_ge2_mode h2₀ ctx hanc_bds
  have htm := (treeMemRep_iff_treeStoreRep h hU (le_refl _) scheme st _).mpr ctx.tree_rep
  obtain ⟨hsafe, -, hst⟩ := subtreePrePass_ge2_storeTriple hx.cfg hx.width_eq ctx.key_enc.1
    ⟨hU, ctx.v_lt, hx.space_le, hx.wf, ctx.lvl_eq, htm, ctx.wf_padded, hmode⟩
  obtain ⟨out, x₂, hdp, hfp, hdel, hsIn, hrIn, -, ⟨ham_pre, hpp⟩⟩ :=
    runRehashPre E htmp hdisj hx hin hsafe hst
  obtain ⟨s_pre, st_pre, sl_pre, vals_pre, ys, hps⟩ := hpp.pre
  obtain ⟨hout_len, μ, T, hdist, hlaw, hsup, hpot⟩ := runRehashFromPre E htmp hdisj hx hdp hfp
    hdel hsIn hrIn hU hV h1₀ hℓ₀ ctx.lvl_eq u₁.isLt le_rfl hpp.ready hps.pool_rep hps.buf hveq
    (fun h1 => (hne1 h1).elim) (fun i _ hi => ctx.below_good i hi)
    fun _ _ hl hy hss hsb =>
      full_ge2_cont h2₀ hps ctx hx.space_le hpost hrm hdiff (hfp.toReady hx).wf.mem_fits hy hl
        hss hsb
  have hlen2 : (st.seeds.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card ≤ 2 * P.nFloor ℓ₀ := by
    have hb := (hanc_bds ℓ₀ le_rfl).2
    rw [P.ancestorAt_refl u₀] at hb
    exact hb.trans (P.nHigh_le_two_mul_nFloor hℓ₀)
  have hext2 : out.extLen ≤ 2 * P.nFloor ℓ₀ :=
    ((Nat.le_add_right _ _).trans_eq (hpp.ext_add_nLow.trans hout_len)).trans hlen2
  exact ⟨μ, T, hdist, hlaw fun h1 => (hne1 h1).elim,
    fun z hz => match hsup z hz with
      | ⟨hf, hd, _, _, hsp, _⟩ =>
        ⟨hf, ⟨hsp, hd.trans (hpp.delVal_eq.trans
          (Eq.symm (ite_eq_right (show ¬(ℓ₀ = 1 ∧ a.opMode = 2) from fun hc => hne1 hc.1))))⟩⟩,
    fun K hK => hpot
      (fun q => prePassForestPot fe (prePassCounts fe a.opMode u₁.val (q.addressSpaces .core).mem)
        (q.addressSpaces .core).mem)
      (fun q => rootForestPot fe (q.addressSpaces .core).mem)
      (rootForestPot fe (x.addressSpaces .core).mem)
      (93 + prePassGe2Cost P ℓ₀ a.opMode 1044 200)
      (rebuildGe2ForestAmortCost P ℓ₀ (st.seeds.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card
        out.extLen) K hK ham_pre
      (add_cost_le (prePassGe2Cost_le h a.opMode hℓ₀)
        (rebuildGe2AmortCost_le h hℓ₀ hlen2 hext2) (by decide))
      (fun _ _ _ ⟨_, he, ha⟩ => ⟨he, ha⟩)⟩

end Full

end Builders

/-! ## Section 5: Public Unified `coreSig` Distributional Emitter -/

/-- Parameter-free, width-free (`¬ReadsWidth`) two-port `coreSig` emitter for subtree rehashing at
`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2, 3}`, returning `delVal` in `tmp 0` (the deleted key's value at
`ℓ₀ = 1, opMode = 2`, and `0` whenever `2 ≤ ℓ₀`, even for `opMode = 2`) and bundling the relaxed
level-`1` contract (`opMode ∈ {1, 2, 3}`, including an unamortized, potential-free expected step
bound `T ≤ cPot * B` alongside `100 * rootPoolPot` and guarded `rootForestPot` amortized expected
bounds) with the full-tree contract (`1 ≤ ℓ₀ ≤ depth`, `opMode ∈ {1, 2}`, coupled to
`TreeSchedule.stepIdealTrunc` when `(ℓ₀, u₀)` is bad on `P.paddedDom d'`). Consumes `73` of the
`95` `canonicalCfgWord` slots (`loadCfgSlice 93 0` physically reads `93` slots `0..92`,
`loadCfgSlice 92 1` reads `92` slots `1..92`, Pass 2's `loadCfgSlice 31 2` reads `31` slots
`2..32` including slots `30` and `32`, and sampling reads `20`). Source registers in `src` may
alias. -/
theorem exists_subtreeRehash_core :
    ∃ (nScr cPot cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (1 + nScr) → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (src : Fin 7 → Fin r) (tmp : Fin (1 + nScr) → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        (∀ {U V n R p_min q_min p_max q_max w delValExp : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          {scheme : DynamicMatching.Scheme
            (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
            ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
          {st : (canonicalSchedule h).TreeState} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
          {seeds : (canonicalSchedule h).SeedAssignment}
          {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
          {S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
          {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
          {valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
          {a : PrePassArgs} (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          CoreRehashReady h w x →
          x.regs ∘ src = WordEncoding.encode a →
          RehashLvl1Ctx h w delValExp scheme st cnts vals seeds u₁ S_dom S_new sl valOf valNew a
            (x.addressSpaces .core).mem →
          let P := canonicalSchedule h
          let fe := (canonicalTreeLayout h w 0).fe
          let pe := rootPoolEnv fe
          let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
          let c1 := len - P.branchFactor 1 * P.nLow 2
          let B := cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2
          ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r)) (T : ℝ≥0∞),
            CodeExecDist w (emit src tmp) x (fun t => (x.addressSpaces t).frontier) T μ ∧
            (P.nLow 1 ≤ len → μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
              subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S_new 1 u₁ seeds) ∧
            (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
              z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos nScr⟩) = delValExp ∧
              RehashLvl1Post h w a.opMode len scheme seeds S_new u₁ valNew cnts vals
                (x.addressSpaces .core).mem (z.addressSpaces .core).mem) ∧
            T ≤ ((cPot * B : ℕ) : ℝ≥0∞) ∧
            (∀ K, cPot ≤ K → T + ∑' z, μ z *
                ((K * (100 * rootPoolPot pe (Function.update cnts u₁.val c1)
                  (z.addressSpaces .core).mem) : ℕ) : ℝ≥0∞) ≤
              ((K * (100 * rootPoolPot pe cnts (x.addressSpaces .core).mem) + K * B : ℕ) :
                ℝ≥0∞)) ∧
            ((∀ u < 2 * P.numNodes 1, cnts u = rootCountsOf fe (x.addressSpaces .core).mem u) →
              ∀ K, cPot ≤ K → T + ∑' z, μ z *
                  ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
                ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞))) ∧
        (∀ {U V n R p_min q_min p_max q_max w padCard ℓ₀ : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
          {scheme : DynamicMatching.Scheme
            (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
            ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
          {st : (canonicalSchedule h).TreeState} {d d' : (canonicalSchedule h).PaddedDict}
          {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
          {key : Fin (canonicalSchedule h).paddedUniv} {a : PrePassArgs}
          (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          CoreRehashReady h w x →
          x.regs ∘ src = WordEncoding.encode a →
          ∀ ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a
            (x.addressSpaces .core).mem,
          let P := canonicalSchedule h
          let hcr := canonicalSchedule_concentrationReady h
          let fe := (canonicalTreeLayout h w 0).fe
          let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
          let B := cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2
          ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r)) (T : ℝ≥0∞),
            CodeExecDist w (emit src tmp) x (fun t => (x.addressSpaces t).frontier) T μ ∧
            μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
              subtreeSeedPMF P hcr (P.paddedDom d') ℓ₀ u₀ st.seeds ∧
            (¬ P.IsGoodNodeSeed ℓ₀ (st.seeds.seed ℓ₀ hℓ₀ u₀)
                (st.seeds.primSetAt (P.paddedDom d') ℓ₀ hℓ₀ u₀) →
              μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
                Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                  (P.stepIdealTrunc (P.depth + 1) le_rfl (P.paddedDom d')
                    (P.truncOfSeeds (P.depth + 1) st.seeds) >>= fun res => pure res.seeds.toFull)) ∧
            (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
              RehashFullPost h w padCard ℓ₀ a.opMode ctx.lvl_pos hℓ₀ scheme st d d' key
                (z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos nScr⟩))
                (z.addressSpaces .core).mem) ∧
            (∀ K, cPot ≤ K → T + ∑' z, μ z *
                ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
              ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞))) := by
  obtain ⟨nPre, cPre, emitPre, hPre⟩ := realizes_subtreePrePass
  obtain ⟨nSamp, cSamp, emitSamp, hSamp⟩ := exists_sampleSubtreeSeeds_core
  obtain ⟨nReb, cReb, emitReb, hReb⟩ := realizes_subtreeRebuild
  let E : RehashBundle := ⟨nPre, cPre, emitPre, nSamp, cSamp, emitSamp, nReb, cReb, emitReb,
    hPre, hSamp, hReb⟩
  refine ⟨E.nScr, E.cPot, E.cTot, fun src tmp => E.emit src tmp, fun src tmp htmp hdisj => ?_⟩
  obtain ⟨hwk, hsD, hrD⟩ := E.tail_disj htmp hdisj
  have hnw_pre := (E.hPre src (fun j => tmp ⟨1 + j.val, E.nScr_pre_lt j⟩)
    (slice_inj (off := 1) (k := 6 + E.nPre + 1) htmp E.nScr_pre_le)
    (fun i _ => hdisj i _)).1
  refine ⟨nrw_seq
      (nrw_seq hnw_pre (nrw_seq (mt (readsWidth_op _).mp id) (mt (readsWidth_op _).mp id)))
      (emitTail_nrw E.hSamp E.hReb hwk hsD hrD),
    fun _ hx hin ctx => lvl1_run E htmp hdisj hx hin ctx, ?_⟩
  intro U V n R p_min q_min p_max q_max w padCard ℓ₀ h hℓ₀ scheme st d d' storeLvl key a
    x hx hin ctx P hcr fe u₀ B
  obtain ⟨hpost, -, hdiff, -⟩ := full_mode_facts ctx
  have hout : FullRunOut E h w padCard ℓ₀ ctx.lvl_pos hℓ₀ scheme st d d' key a src tmp x := by
    rcases eq_or_lt_of_le ctx.lvl_pos with h1 | h2
    · subst h1
      exact full_lvl1_run E htmp hdisj hx hin ctx
    · exact full_ge2_run E h2 htmp hdisj hx hin ctx
  obtain ⟨μ, T, hdist, hlaw, hsup, hpot⟩ := hout
  refine ⟨μ, T, hdist, hlaw, fun hbad => ?_, hsup, hpot⟩
  exact eq_evalWith_stepIdealTrunc_of_subtreeSeedDensity hcr
    ⟨P.paddedDom d, P.paddedDom d', key, hdiff, hpost⟩ st.seeds ctx.wf_padded.goodSeeds hℓ₀
    hbad ctx.below_good fun g => by rw [hlaw, subtreeSeedPMF_apply]

/-! ## Section 6: Witnesses -/

/-- Witness checking `CoreFlatRegs.mkContiguous`, `¬ReadsWidth`, and
`compilePhysToFlat_not_readsWidth` on `exists_subtreeRehash_core` with an aliased `src` (slots
`4, 5, 6` sharing register `4`), paired with conditional `RehashLvl1Ctx` and `RehashFullCtx`
clauses (not closed inhabitants of those contexts) tying the compiled code to `RehashLvl1Post` and
`RehashFullPost`. -/
private example :
    ∃ (n₁ : ℕ) (code : CoreCode (7 + (1 + n₁))),
      let srcAlias : Fin 7 → Fin (7 + (1 + n₁)) := fun i => ⟨min i.val 4, by omega⟩
      let tmp : Fin (1 + n₁) → Fin (7 + (1 + n₁)) := Fin.natAdd 7
      ¬(compilePhysToFlat exactAdditiveSimExact (CoreFlatRegs.mkContiguous (7 + (1 + n₁)))
        (code.mapPort CorePort.toPhys coreSig_le_physSig)).ReadsWidth ∧
      (∀ {U V n R p_min q_min p_max q_max w delValExp : ℕ}
        {h : ValidRegime U V n R p_min q_min p_max q_max}
        scheme st cnts vals seeds u₁ S_dom S_new sl valOf valNew (a : PrePassArgs)
        (x : CoreData (7 + (1 + n₁))),
        CoreRehashReady h w x → x.regs ∘ srcAlias = WordEncoding.encode a →
        RehashLvl1Ctx h w delValExp scheme st cnts vals seeds u₁ S_dom S_new sl valOf valNew a
          (x.addressSpaces .core).mem →
        ∃ μ T, CodeExecDist w code x (coreFr x) T μ ∧
          ∀ z ∈ μ.support, RehashLvl1Post h w a.opMode
            (seeds.activeAt S_new 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card
            scheme seeds S_new u₁ valNew cnts vals
            (x.addressSpaces .core).mem (z.addressSpaces .core).mem) ∧
      (∀ {U V n R p_min q_min p_max q_max w padCard ℓ₀ : ℕ}
        {h : ValidRegime U V n R p_min q_min p_max q_max}
        {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
        scheme st d d' storeLvl key (a : PrePassArgs) (x : CoreData (7 + (1 + n₁))),
        CoreRehashReady h w x → x.regs ∘ srcAlias = WordEncoding.encode a →
        ∀ ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a
          (x.addressSpaces .core).mem,
        ∃ μ T, CodeExecDist w code x (coreFr x) T μ ∧
          ∀ z ∈ μ.support, RehashFullPost h w padCard ℓ₀ a.opMode ctx.lvl_pos hℓ₀ scheme st d d'
            key (z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos n₁⟩))
            (z.addressSpaces .core).mem) := by
  obtain ⟨n₁, _, _, emit₁, h₁⟩ := exists_subtreeRehash_core
  let srcAlias : Fin 7 → Fin (7 + (1 + n₁)) := fun i => ⟨min i.val 4, by omega⟩
  obtain ⟨hnw₁, hlvl₁, hfull₁⟩ := h₁ srcAlias (Fin.natAdd 7)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    (fun i j he => absurd (congrArg Fin.val he) (show min i.val 4 ≠ 7 + j.val by omega))
  refine ⟨n₁, emit₁ srcAlias (Fin.natAdd 7),
    compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw₁),
    fun _ _ _ _ _ _ _ _ _ _ _ _ x hx hin ctx => ?_,
    fun _ _ _ _ _ _ _ x hx hin ctx => ?_⟩
  · obtain ⟨μ, T, hd, -, hs, -, -, -⟩ := hlvl₁ x hx hin ctx
    exact ⟨μ, T, hd, fun z hz => match hs z hz with | ⟨_, _, hp⟩ => hp⟩
  · obtain ⟨μ, T, hd, -, -, hs, -⟩ := hfull₁ x hx hin ctx
    exact ⟨μ, T, hd, fun z hz => (hs z hz).2⟩

/-- Closed witness at `L = thresholdLogN 1 2` (without unfolding `thresholdLogN`) covering
`U = 2 ^ w - 1`, `w = 2 * L + 1` (`Fits w U`, `¬Fits w (U + n)`, `V ∈ {1, 2 ^ w - 1}`), checking
`Fits w V`, `Fits w (coreWords h w)`, `CfgRep`, `rehashLvl1Fp_subset_rootSubtreeWriteFp`, and
`keyTag = 2` `PrePassLvl1Key` via `liftPrimOne`. -/
private example :
    let L := thresholdLogN 1 2
    let n := 2 ^ L
    let w := 2 * L + 1
    Fits w (2 ^ w - 1) ∧ ¬ Fits w (2 ^ w - 1 + n) ∧
    ∀ V, (V = 1 ∨ V = 2 ^ w - 1) → ∃ h : ValidRegime (2 ^ w - 1) V n n 1 1 2 1,
      let P := canonicalSchedule h
      let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let s₀ := coreSeedsOf h w (fun _ => 0)
      Fits w V ∧ Fits w (coreWords h w) ∧
      CfgRep h w (Cslib.WordRAM.AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)) ∧
      (∀ op rg, (rehashLvl1Fp h op u₁).bits rg ⊆ (rootSubtreeWriteFp h u₁).bits rg) ∧
      ∃ (a : PrePassArgs) (key : Fin P.paddedUniv),
        a.keyTag = 2 ∧ PrePassLvl1Key h w s₀ a key := by
  intro L n w
  have h4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 2
  have hn1 : 1 ≤ n := Nat.two_pow_pos L
  have hlt : 2 ^ (2 * L) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have h2 : 2 < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (show 1 < w by omega)
  refine ⟨Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos, Nat.not_lt_of_ge (by omega), fun V hV => ?_⟩
  have hVpos : 1 ≤ V := hV.elim (fun he => he.symm.le) fun he => by omega
  have hVlt : Fits w V :=
    hV.elim (fun he => show V < 2 ^ w by omega) fun he => show V < 2 ^ w by omega
  have hreg : ValidRegime (2 ^ w - 1) V n n 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, hVpos, (thresholdN_eq 1 2).le,
      by
        dsimp only [n]
        rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L (1 + 1)]
        change 2 ^ (2 * L) ≤ 2 ^ w - 1
        omega,
      by
        dsimp only [n]
        rw [pow_one, ← Nat.pow_mul]
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)),
      hn1, le_rfl,
      by
        dsimp only [n]
        rw [Nat.log_pow Nat.one_lt_two]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule hreg
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hr_pos : 0 < P.idCompRightUniv 1 := by
    dsimp only [TreeSchedule.idCompRightUniv]
    rw [ite_eq_left (Nat.le_refl 1)]
    exact P.quotOne_pos
  let p : P.PrimId 1 := (⟨0, Nat.two_pow_pos _⟩, ⟨0, hr_pos⟩)
  let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let s₀ := coreSeedsOf hreg w (fun _ => 0)
  have hpc := primCoordAt_one_liftPrimOne s₀ h1d u₁ p
  have hpc1 : (s₀.primCoordAt 1 h1d (liftPrimOne s₀ u₁ p)).1 = u₁ := congrArg Prod.fst hpc
  have hpc2 : (s₀.primCoordAt 1 h1d (liftPrimOne s₀ u₁ p)).2 = p := congrArg Prod.snd hpc
  exact ⟨hreg, hVlt, (physPrefixLens_le_fullSpaceWords hreg w ⟨1, by decide⟩).trans_lt
      (fits_fullSpaceWords (w := w) hreg (Nat.sub_le _ _) (Nat.le_of_lt hVlt)).2,
    ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    fun op rg => rehashLvl1Fp_subset_rootSubtreeWriteFp op u₁ rg,
    ⟨1, 1, 2, primXL p, primXR p, u₁.val, 0⟩, liftPrimOne s₀ u₁ p, rfl,
    Or.inr ⟨rfl, (congrArg Fin.val hpc1).symm,
      (congrArg (primXL (P := P) (j := 1)) hpc2).symm,
      (congrArg (primXR (P := P) (j := 1)) hpc2).symm⟩⟩

/-- Conditional witness (not a closed non-vacuity witness): lifts a `coreSig` `CodeExecDist`
amortized expected-potential bound (as returned by `exists_subtreeRehash_core`) through
`CodeExecDist.mapPort` and `compilePhysToFlat_execDist`, yielding `26 + 3 * T` expected steps and
the `3 * K * rootForestPot` flat-potential inequality via `RepInv.map_eq` and `tsum_map_mul`. -/
private example {U V n R p_min q_min p_max q_max r_c w base L K B : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (code : Cslib.WordRAM.AddressSpace.Code coreSig .exact r_c)
    (x₀ : Cslib.WordRAM.Data (r_c + 2 * 6 + 2 + 1 + 2))
    (T : ℝ≥0∞) (μ_c : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r_c))
    (hx₀ : x₀.Bounded w)
    (hb0 : x₀.regs ((CoreFlatRegs.mkContiguous r_c).rm (CoreFlatRegs.mkContiguous r_c).rBase0) =
      base)
    (hLen : x₀.regs (CoreFlatRegs.mkContiguous r_c).rLen = L)
    (hW : x₀.regs (CoreFlatRegs.mkContiguous r_c).rW = w)
    (hhdr : HasPackHeaderAt base (physPrefixLens h w)
      (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem)) :
    let rg := CoreFlatRegs.mkContiguous r_c
    let st₀ := decodePhysStore h w base L x₀.mem
    let x_c : Cslib.WordRAM.AddressSpace.Data CorePort r_c :=
      ⟨x₀.regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
    let fe := (canonicalTreeLayout h w 0).fe
    CodeExecDist w code x_c (fun t => (x_c.addressSpaces t).frontier) T μ_c →
    T + ∑' y, μ_c y * ((K * rootForestPot fe (y.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((K * rootForestPot fe (x_c.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞) →
    ∃ ν : PMF (Cslib.WordRAM.Data (r_c + 2 * 6 + 2 + 1 + 2)),
      ExecCodeDistBounded w L
        (compilePhysToFlat exactAdditiveSimExact rg
          (code.mapPort CorePort.toPhys coreSig_le_physSig)) x₀ ν (26 + 3 * T) ∧
      (26 + 3 * T) + ∑' z, ν z *
          ((3 * K * rootForestPot fe (decodePhysStore h w base L z.mem .core).mem : ℕ) : ℝ≥0∞) ≤
        ((3 * K * rootForestPot fe (st₀ .core).mem + 26 + 3 * K * B : ℕ) : ℝ≥0∞) := by
  intro rg st₀ x_c fe hcore hpot
  have hext : Function.extend CorePort.toPhys (st₀ ∘ CorePort.toPhys) st₀ = st₀ :=
    funext fun p => (Classical.em (∃ q, CorePort.toPhys q = p)).elim
      (fun ⟨q, hq⟩ => hq ▸ CorePort.toPhys_injective.extend_apply _ _ q)
      (Function.extend_apply' _ _ p)
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ = decodePhysData h w base L rg x₀
    from Cslib.WordRAM.AddressSpace.Data.ext rfl hext] at hmap
  obtain ⟨ν, hflat, hrep⟩ := compilePhysToFlat_execDist h exactAdditiveSimExact rg hx₀
    hb0 hLen hW hhdr hmap
  let Φp (q : Cslib.WordRAM.AddressSpace.Data PhysPort r_c) : ℝ≥0∞ :=
    ((K * rootForestPot fe (q.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
  have hts : (∑' z, ν z *
        ((3 * K * rootForestPot fe (decodePhysStore h w base L z.mem .core).mem : ℕ) : ℝ≥0∞)) =
      3 * ∑' y, μ_c y * ((K * rootForestPot fe (y.addressSpaces .core).mem : ℕ) : ℝ≥0∞) := by
    have h0 : (∑' z, ν z * Φp (decodePhysData h w base L rg z)) =
        ∑' y, μ_c y * ((K * rootForestPot fe (y.addressSpaces .core).mem : ℕ) : ℝ≥0∞) := by
      rw [← tsum_map_mul ν (decodePhysData h w base L rg) Φp, hrep.map_eq, tsum_map_mul]
      refine tsum_congr fun y => congrArg (fun b : Cslib.WordRAM.AddressSpace =>
        μ_c y * ((K * rootForestPot fe b.mem : ℕ) : ℝ≥0∞)) ?_
      exact CorePort.toPhys_injective.extend_apply y.addressSpaces st₀ CorePort.core
    rw [← h0, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    dsimp only [Φp, decodePhysData]
    rw [Nat.mul_assoc 3, Nat.cast_mul 3, (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
      mul_left_comm (ν z) 3]
  refine ⟨ν, hflat, ?_⟩
  calc (26 + 3 * T) + ∑' z, ν z *
          ((3 * K * rootForestPot fe (decodePhysStore h w base L z.mem .core).mem : ℕ) : ℝ≥0∞)
      = 26 + 3 * (T + ∑' y, μ_c y * ((K * rootForestPot fe (y.addressSpaces .core).mem : ℕ) :
          ℝ≥0∞)) := by rw [hts, add_assoc, ← mul_add]
    _ ≤ 26 + 3 * ((K * rootForestPot fe (x_c.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞) :=
        add_le_add le_rfl (mul_le_mul_right hpot 3)
    _ = ((3 * K * rootForestPot fe (st₀ .core).mem + 26 + 3 * K * B : ℕ) : ℝ≥0∞) := by
        rw [← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26),
          ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3), ← Nat.cast_mul 3, ← Nat.cast_add 26]
        refine congrArg Nat.cast ?_
        dsimp only [x_c, Function.comp_apply, CorePort.toPhys]
        ring

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

end
