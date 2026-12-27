/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Leaf
public import CslibFrontier.Foundations.Data.Finset.Rank
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Frame
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared Pass-1 Scan Invariants and Unified Overflow Step for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides the level-generic invariants, cursor-reset helper,
and unified overflow step shared across Pass-1 bottom-up subtree-rebuild scans (leaf and inner
levels):

1. `FiberCursorInv`, `resetCursorProg`, and `pass1ExtCount`: constant-state monotone-scan cursor
   tracking `Finset.orderedRank` within each fiber of a key function monotone on `U`, a `0`-call
   cursor-reset program, and the running external-slot counter for overflowing items.
2. `SubtreeWaitInv` and `SubtreeWaitRow`: prefix-push waiting-list invariant (matching the
   reverse-filtered `List.finRange` order of `LeafSort.rawWaitFromSorted`) and contiguous
   per-level waiting-list row invariant with skip transport.
3. `pass1InnerOverflowProg`: invokes `stepAndPushWaitProg` at level `j` (`2 ≤ j ≤ depth`) and
   rewrites item `idx` with its level-`(j - 1)` coordinates, storing `f1 = 0` when `lvl0 < j` and
   `f1 = packSlotCode qB (depth + 1) 0 extCur` (incrementing `extCur`) otherwise, with a uniform
   `RealizesBounded .exact` certificate (`work = 0`), a single-node `Memory.FramedTriple`
   (`pass1InnerOverflow_seeds_spec`), and a subtree-row scan `Memory.FramedTriple`
   (`pass1InnerOverflow_row_spec`) under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`).

## Main definitions

* `SubtreeRebuild.FiberCursorInv`: monotone-scan cursor invariant for `Finset.orderedRank`.
* `SubtreeRebuild.resetCursorProg`: `0`-call program returning `cnt` when `a = b` and `0`
  otherwise.
* `SubtreeRebuild.pass1ExtCount`: running external-slot count (`0` when `lvl0 < j`, otherwise the
  number of indices in `ov` strictly below `k`).
* `SubtreeRebuild.SubtreeWaitInv`, `SubtreeRebuild.SubtreeWaitRow`: single-node and contiguous
  per-level waiting-list invariants for increasing-index overflow pushes.
* `SubtreeRebuild.Pass1OverflowArgs`, `SubtreeRebuild.encPass1OverflowArgs`: `26`-word argument
  record for `pass1InnerOverflowProg` and its faithful register encoding.
* `SubtreeRebuild.pass1InnerOverflowProg`, `SubtreeRebuild.Pass1InnerOverflowPre`,
  `SubtreeRebuild.Pass1InnerOverflowPost`, `SubtreeRebuild.Pass1OverflowRowPost`: unified Pass-1
  overflow program, its non-exposed safety domain, and its single-node and subtree-row postcondition
  records (both extending `SeedsCoordPost`).

## Main results

* `SubtreeRebuild.fiberCursorInv_zero`, `SubtreeRebuild.fiberCursorInv_skip`,
  `SubtreeRebuild.fiberCursorInv_step`: initialization, skip, and monotone step transitions for
  `FiberCursorInv`.
* `SubtreeRebuild.resetCursorProg_eq_pure`, `SubtreeRebuild.resetCursor_framedTriple`,
  `SubtreeRebuild.realizesBounded_resetCursor`: `pure` equation, cost-`0` `Memory.FramedTriple`, and
  exact realization for `resetCursorProg`.
* `SubtreeRebuild.pass1ExtCount_zero`, `SubtreeRebuild.pass1ExtCount_skip`: initial value and
  non-overflow step for `pass1ExtCount`.
* `SubtreeRebuild.subtreeWaitInv_empty`, `SubtreeRebuild.subtreeWaitInv_skip`,
  `SubtreeRebuild.subtreeWaitInv_push`, `SubtreeRebuild.subtreeWaitRow_skip`: empty, skip, and push
  transitions for `SubtreeWaitInv`, and contiguous waiting-list row transport across non-overflow
  steps.
* `SubtreeRebuild.realizesBounded_pass1InnerOverflow`,
  `SubtreeRebuild.one_le_memoryCost_pass1InnerOverflow`,
  `SubtreeRebuild.pass1InnerOverflow_seeds_spec`,
  `SubtreeRebuild.pass1InnerOverflow_row_spec`: exact realization, positive memory-cost lower
  bound, and single-node and subtree-row `SeedsAndDescReady`-based `Memory.FramedTriple`
  specifications for `pass1InnerOverflowProg`.

## Implementation notes

`pass1InnerOverflow_row_spec` takes `lvl0 ≤ j` and derives the external-slot width bound
automatically when `lvl0 = j` from `subtreeCount P j j = 1` and the single-fiber `waitCap j`
bound, so both leaf and inner Pass-1 scans share one overflow-step proof. Three closing
unconditional `private example`s exercise (1) `FiberCursorInv` (`zero`, `skip`, and both the
same-fiber and reset branches of `step`), `pass1ExtCount` (`zero`, `skip`), and both branches of
`resetCursor_framedTriple`, and, at `U = 2 ^ (2 * L)` (sharing a private witness built from
`SubtreeHarvest.exists_canonical_desc_witness` and
`ClmulTabProg.initClmulTabGenProg_framedTriple`, without `TreeMemRep`, using
`subtreeWaitInv_empty`), (2) `pass1InnerOverflow_row_spec` for every `2 ≤ j ≤ P.depth` and
`lvl0 ≤ j` (both `lvl0 < j` and `lvl0 = j`), `one_le_memoryCost_pass1InnerOverflow`, and
`subtreeWaitRow_skip` (via `subtreeWaitInv_skip`), and (3) `pass1InnerOverflow_seeds_spec` for every
`2 ≤ j ≤ P.depth` and `lvl0' ≤ P.depth` (including `j < lvl0' ≤ P.depth`) together with
`subtreeWaitInv_push`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Monotone-Fiber Cursor, `resetCursorProg`, and External-Slot Counter -/

/-- Monotone-scan cursor invariant maintaining `(curU, placedU)` after scanning indices `< k` of
`U` under a key function `f : Fin len → ℕ`. -/
structure FiberCursorInv {len : ℕ} (U : Finset (Fin len)) (f : Fin len → ℕ)
    (k curU placedU : ℕ) : Prop where
  /-- Every already-scanned element of `U` has key at most `curU`. -/
  max_le : ∀ i ∈ U, i.val < k → f i ≤ curU
  /-- Either `curU = 0` or some already-scanned element of `U` attains `curU`. -/
  cur_le : curU = 0 ∨ ∃ i ∈ U, i.val < k ∧ f i = curU
  /-- `placedU` counts already-scanned elements of `U` in the `curU` fiber. -/
  count_eq : placedU = ((U.filter fun i => f i = curU).filter fun i => i.val < k).card

/-- Initial cursor `(0, 0)` satisfies `FiberCursorInv` at scan index `0`. -/
theorem fiberCursorInv_zero {len : ℕ} (U : Finset (Fin len)) (f : Fin len → ℕ) :
    FiberCursorInv U f 0 0 0 :=
  ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), Or.inl rfl, by
    rw [Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _, Finset.card_empty]⟩

/-- Advance `FiberCursorInv` from `k` to `k + 1` unchanged when `⟨k, hk⟩ ∉ U`. -/
theorem fiberCursorInv_skip {len k curU placedU : ℕ} {U : Finset (Fin len)} {f : Fin len → ℕ}
    (hk : k < len) (hnot : (⟨k, hk⟩ : Fin len) ∉ U)
    (hinv : FiberCursorInv U f k curU placedU) :
    FiberCursorInv U f (k + 1) curU placedU :=
  ⟨fun i hi hlt => hinv.max_le i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun he => hnot ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)),
   hinv.cur_le.imp id fun ⟨i, hi, hlt, hf⟩ => ⟨i, hi, Nat.lt_succ_of_lt hlt, hf⟩,
   by rw [Fin.card_filter_val_lt_succ hk,
     ite_eq_right fun hm => hnot (Finset.mem_filter.mp hm).1, Nat.add_zero, hinv.count_eq]⟩

/-- Stepping a `FiberCursorInv` across `kFin = ⟨k, hk⟩ ∈ U` for `f` monotone on `U` computes the
exact `Finset.orderedRank` of `kFin` inside its fiber, bounds it by `k`, and advances the cursor to
`(f kFin, placed0 + 1)`. -/
theorem fiberCursorInv_step {len k curU placedU : ℕ} {U : Finset (Fin len)} {f : Fin len → ℕ}
    (hmono : MonotoneOn f U) (hk : k < len) (hmem : (⟨k, hk⟩ : Fin len) ∈ U)
    (hinv : FiberCursorInv U f k curU placedU) :
    let kFin : Fin len := ⟨k, hk⟩
    let placed0 := if f kFin = curU then placedU else 0
    placed0 = (U.filter fun i => f i = f kFin).orderedRank kFin ∧
    placed0 ≤ k ∧
    FiberCursorInv U f (k + 1) (f kFin) (placed0 + 1) := by
  intro kFin placed0
  let F := U.filter fun i => f i = f kFin
  have hcur_le : curU ≤ f kFin := hinv.cur_le.elim (fun h0 => h0 ▸ Nat.zero_le _)
    fun ⟨i, hiU, hilt, hfi⟩ => hfi ▸ hmono hiU hmem (Fin.le_def.mpr hilt.le)
  have hfilt_eq : F.filter (fun i => i.val < k) = F.filter (· < kFin) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  have hp0 : placed0 = F.orderedRank kFin := by
    dsimp only [placed0, Finset.orderedRank]
    by_cases heq : f kFin = curU
    · rw [ite_eq_left heq, hinv.count_eq, ← hfilt_eq]
      dsimp only [F]
      rw [heq]
    · rw [ite_eq_right heq, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hiF hilt
      obtain ⟨hiU, hfi⟩ := Finset.mem_filter.mp hiF
      have hle := hinv.max_le i hiU hilt
      omega
  have hp0_le : placed0 ≤ k := by
    rw [hp0, Finset.orderedRank]
    exact (Finset.card_le_card fun i hi => Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2).trans_eq
      (Fin.card_Iio kFin)
  refine ⟨hp0, hp0_le, fun i hiU hilt => hmono hiU hmem (Fin.le_def.mpr (Nat.lt_succ_iff.mp hilt)),
    Or.inr ⟨kFin, hmem, Nat.lt_succ_self k, rfl⟩, ?_⟩
  change placed0 + 1 = (F.filter fun i => i.val < k + 1).card
  rw [Fin.card_filter_val_lt_succ hk,
    ite_eq_left (show ⟨k, hk⟩ ∈ F from Finset.mem_filter.mpr ⟨hmem, rfl⟩),
    hfilt_eq, hp0, Finset.orderedRank]

/-- Return `cnt` when `a = b` and `0` otherwise (`0` memory calls), letting Pass-1 scan steps reset
their per-fiber counter without duplicating the downstream branch continuation. -/
def resetCursorProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((a, b), cnt) => if a = b then pure cnt else pure 0

/-- `resetCursorProg` equals `pure (if a = b then cnt else 0)`. -/
theorem resetCursorProg_eq_pure (a b cnt : ℕ) :
    resetCursorProg ((a, b), cnt) = pure (if a = b then cnt else 0) := by
  dsimp only [resetCursorProg]
  split_ifs <;> rfl

/-- Cost-`0` read-only `Memory.FramedTriple` specification for `resetCursorProg`. -/
theorem resetCursor_framedTriple {w : ℕ} (a b cnt : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (resetCursorProg ((a, b), cnt)) 0 ∅ fun r t =>
      r = (if a = b then cnt else 0) ∧ t = s := by
  rw [resetCursorProg_eq_pure]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`resetCursorProg`. -/
theorem realizesBounded_resetCursor :
    RealizesBounded .exact resetCursorProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Running external-slot counter after scanning indices `< k` at level `j` of a subtree rooted at
`lvl0`: `0` when `lvl0 < j`, and the count of overflow indices in `ov` below `k` otherwise. -/
@[expose] def pass1ExtCount {len : ℕ} (lvl0 j : ℕ) (ov : Finset (Fin len)) (k : ℕ) : ℕ :=
  if lvl0 < j then 0 else (ov.filter fun i => i.val < k).card

/-- `pass1ExtCount` starts at `0` at scan index `0`. -/
theorem pass1ExtCount_zero {len : ℕ} (lvl0 j : ℕ) (ov : Finset (Fin len)) :
    pass1ExtCount lvl0 j ov 0 = 0 := by
  dsimp only [pass1ExtCount]
  rw [Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _, Finset.card_empty, ite_self]

/-- `pass1ExtCount` is unchanged from `k` to `k + 1` when `⟨k, hk⟩ ∉ ov`. -/
theorem pass1ExtCount_skip {len k : ℕ} (lvl0 j : ℕ) {ov : Finset (Fin len)}
    (hk : k < len) (hnot : (⟨k, hk⟩ : Fin len) ∉ ov) :
    pass1ExtCount lvl0 j ov (k + 1) = pass1ExtCount lvl0 j ov k := by
  dsimp only [pass1ExtCount]
  rw [Fin.card_filter_val_lt_succ hk, ite_eq_right hnot, Nat.add_zero]

/-! ## Section 2: Prefix-Push Waiting-List and Row Invariants -/

private theorem filter_finRange_lt_succ_of_mem {len k : ℕ} {S : Finset (Fin len)}
    (hk : k < len) (hmem : (⟨k, hk⟩ : Fin len) ∈ S) :
    (List.finRange len).filter (fun i => decide (i ∈ S ∧ i.val < k + 1)) =
      (List.finRange len).filter (fun i => decide (i ∈ S ∧ i.val < k)) ++ [⟨k, hk⟩] := by
  apply ((List.sortedLT_finRange len).pairwise.filter _).sortedLT.eq_of_mem_iff
    (List.pairwise_append.mpr ⟨(List.sortedLT_finRange len).pairwise.filter _,
      List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]
        exact (of_decide_eq_true (List.mem_filter.mp ha).2).2⟩).sortedLT
  intro i
  simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_singleton, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  exact ⟨fun ⟨hi, h⟩ => h.imp (And.intro hi) id,
    fun h => h.elim (fun ⟨hi, hlt⟩ => ⟨hi, Or.inl hlt⟩)
      fun he => ⟨(Fin.ext he : i = ⟨k, hk⟩).symm ▸ hmem, Or.inr he⟩⟩

/-- Waiting-list invariant after pushing all overflow indices in `ov` with `i.val < kBound` in
increasing index order at level `j` (`2 ≤ j ≤ P.depth`). -/
structure SubtreeWaitInv {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (ov : Finset (Fin len)) (kBound : ℕ)
    (wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)) : Prop where
  /-- Entry count equals the number of overflow indices below `kBound`. -/
  len_eq : wl.entries.length = (ov.filter fun i => i.val < kBound).card
  /-- Key domain equals the image of level-`j` IDs of overflow indices below `kBound`. -/
  dom_eq : wl.dom =
    (ov.filter fun i => i.val < kBound).image (fun i => g.idAt j (Nat.le_of_succ_le h2) hj (xk i))
  /-- Every pushed overflow index maps its level-`j` ID to its level-`(j - 1)` ID. -/
  lookup_eq : ∀ i ∈ ov, i.val < kBound →
    wl.lookup (g.idAt j (Nat.le_of_succ_le h2) hj (xk i)) =
      some (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk i))
  /-- Exact entry list in reverse-index (LIFO push) order. -/
  entries_eq : wl.entries =
    ((List.finRange len).filter fun i => decide (i ∈ ov ∧ i.val < kBound)).reverse.map
      fun i => (g.idAt j (Nat.le_of_succ_le h2) hj (xk i),
        g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk i))

/-- `WaitingList.empty` satisfies `SubtreeWaitInv` at prefix bound `0`. -/
theorem subtreeWaitInv_empty {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (ov : Finset (Fin len)) :
    SubtreeWaitInv g xk j h2 hj ov 0
      (WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)) := by
  have hemp : ov.filter (fun i => i.val < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _
  have hnil : (WaitingList.empty (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)).entries = [] :=
    (WaitingList.entries_eq_nil_iff_dom_empty _).mpr WaitingList.dom_empty
  have hfnil : (List.finRange len).filter (fun i => decide (i ∈ ov ∧ i.val < 0)) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => by
      simp only [Nat.not_lt_zero, and_false, decide_false, Bool.false_eq_true, not_false_eq_true]
  exact ⟨by rw [hnil, List.length_nil, hemp, Finset.card_empty],
    by rw [hemp, Finset.image_empty, WaitingList.dom_empty],
    fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    by rw [hnil, hfnil, List.reverse_nil, List.map_nil]⟩

/-- Advance `SubtreeWaitInv` from `k` to `k + 1` unchanged when `⟨k, hk⟩ ∉ ov`. -/
theorem subtreeWaitInv_skip {P : TreeSchedule} {g : P.SeedAssignment} {len j k : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {h2 : 2 ≤ j} {hj : j ≤ P.depth}
    {ov : Finset (Fin len)} (hk : k < len) (hnot : (⟨k, hk⟩ : Fin len) ∉ ov)
    {wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)}
    (hinv : SubtreeWaitInv g xk j h2 hj ov k wl) :
    SubtreeWaitInv g xk j h2 hj ov (k + 1) wl := by
  have hiff (i : Fin len) (hi : i ∈ ov) : i.val < k + 1 ↔ i.val < k :=
    ⟨fun hlt => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun he => hnot ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi), Nat.lt_succ_of_lt⟩
  have hfeq : ov.filter (fun i => i.val < k + 1) = ov.filter (fun i => i.val < k) :=
    Finset.filter_congr hiff
  have hleq : (List.finRange len).filter (fun i => decide (i ∈ ov ∧ i.val < k + 1)) =
      (List.finRange len).filter (fun i => decide (i ∈ ov ∧ i.val < k)) :=
    List.filter_congr fun i _ => decide_eq_decide.mpr (and_congr_right (hiff i))
  exact ⟨hfeq ▸ hinv.len_eq, hfeq ▸ hinv.dom_eq,
    fun i hi hlt => hinv.lookup_eq i hi ((hiff i hi).mp hlt), hleq ▸ hinv.entries_eq⟩

/-- Advance `SubtreeWaitInv` from `k` to `k + 1` by pushing `⟨k, hk⟩ ∈ ov`, discharging both
capacity and freshness from `ov.card ≤ P.waitCap j` and level-`j` ID injectivity on `ov`. -/
theorem subtreeWaitInv_push {P : TreeSchedule} {g : P.SeedAssignment} {len j k : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {h2 : 2 ≤ j} {hj : j ≤ P.depth}
    {ov : Finset (Fin len)} (hk : k < len) (hmem : (⟨k, hk⟩ : Fin len) ∈ ov)
    (hinj : Set.InjOn (fun i : Fin len => g.idAt j (Nat.le_of_succ_le h2) hj (xk i)) ov)
    (hcap : ov.card ≤ P.waitCap j)
    {wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)}
    (hinv : SubtreeWaitInv g xk j h2 hj ov k wl) :
    let kFin : Fin len := ⟨k, hk⟩
    ∃ (hlen : wl.entries.length + 1 ≤ P.waitCap j)
      (hfresh : g.idAt j (Nat.le_of_succ_le h2) hj (xk kFin) ∉ wl.dom),
      SubtreeWaitInv g xk j h2 hj ov (k + 1)
        (wl.push (g.idAt j (Nat.le_of_succ_le h2) hj (xk kFin))
          (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk kFin))
          hlen hfresh) := by
  intro kFin
  have hcard : (ov.filter fun i => i.val < k + 1).card =
      (ov.filter fun i => i.val < k).card + 1 := by
    rw [Fin.card_filter_val_lt_succ hk, ite_eq_left hmem]
  have hlen_ok : wl.entries.length + 1 ≤ P.waitCap j := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun i : Fin len => i.val < k + 1) ov)
    rw [hcard, ← hinv.len_eq] at hle
    exact hle.trans hcap
  have hfresh_ok : g.idAt j (Nat.le_of_succ_le h2) hj (xk kFin) ∉ wl.dom := by
    rw [hinv.dom_eq, Finset.mem_image]
    rintro ⟨i, hif, heq⟩
    obtain ⟨hi_ov, hilt⟩ := Finset.mem_filter.mp hif
    exact Nat.ne_of_lt hilt (congrArg Fin.val (hinj hi_ov hmem heq))
  have hins : ov.filter (fun i => i.val < k + 1) =
      insert kFin (ov.filter fun i => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, kFin]
    exact ⟨fun ⟨hi, h⟩ => h.elim (fun hlt => Or.inr ⟨hi, hlt⟩) Or.inl,
      fun h => h.elim (fun he => ⟨(Fin.ext he : i = ⟨k, hk⟩).symm ▸ hmem, Or.inr he⟩)
        fun ⟨hi, hlt⟩ => ⟨hi, Or.inl hlt⟩⟩
  refine ⟨hlen_ok, hfresh_ok,
    by rw [WaitingList.entries_push, List.length_cons, hinv.len_eq, hcard],
    by rw [WaitingList.dom_push, hinv.dom_eq, hins, Finset.image_insert],
    fun i hi hlt => ?_, ?_⟩
  · by_cases hik : i = kFin
    · rw [hik, WaitingList.lookup_push, Function.update_self]
    · rw [WaitingList.lookup_push, Function.update_of_ne fun he => hik (hinj hi hmem he)]
      exact hinv.lookup_eq i hi
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun he => hik (Fin.ext he))
  · rw [WaitingList.entries_push, filter_finRange_lt_succ_of_mem hk hmem, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, hinv.entries_eq]

/-- Contiguous per-level waiting-list row invariant across nodes `[baseU, baseU + cnt)` at level
`j`, each tracking its overflow subset `ovOf r` up to prefix bound `kBound`. -/
@[expose] def SubtreeWaitRow {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (w sb j baseU cnt : ℕ) (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (ovOf : ℕ → Finset (Fin len)) (kBound : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ r < cnt, ∃ wl,
    WaitingListRep (nodeWaitEnv P w sb j (baseU + r)) wl mem ∧
    SubtreeWaitInv g xk j h2 hj (ovOf r) kBound wl

private theorem nodeWaitSlice_in_row (P : TreeSchedule) (w sb j : ℕ) {baseU cnt u : ℕ}
    (hlo : baseU ≤ u) (hhi : u < baseU + cnt) :
    let we := nodeWaitEnv P w sb j u
    waitBaseOffOf P j + baseU * nodeWaitSliceBits P j ≤ we.waitBitOff ∧
    we.waitBitOff + waitSliceBits we ≤ waitBaseOffOf P j + (baseU + cnt) * nodeWaitSliceBits P j :=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hlo) _,
   show waitBaseOffOf P j + u * nodeWaitSliceBits P j + nodeWaitSliceBits P j ≤
     waitBaseOffOf P j + (baseU + cnt) * nodeWaitSliceBits P j by stride_omega⟩

/-- Transport `SubtreeWaitRow` from `k` to `k + 1` when `⟨k, hk⟩` belongs to no `ovOf r` and
`mem'` agrees with `mem` on every slice inside
`[waitBaseOffOf P j + baseU * nodeWaitSliceBits P j,
  waitBaseOffOf P j + (baseU + cnt) * nodeWaitSliceBits P j)`. -/
theorem subtreeWaitRow_skip {P : TreeSchedule} {g : P.SeedAssignment}
    {len w sb j baseU cnt k : ℕ} {xk : Fin len → Fin P.paddedUniv}
    {h2 : 2 ≤ j} {hj : j ≤ P.depth} {ovOf : ℕ → Finset (Fin len)} {mem mem' : ℕ → ℕ}
    (hrow : SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf k mem)
    (hk : k < len) (hnot : ∀ r < cnt, (⟨k, hk⟩ : Fin len) ∉ ovOf r)
    (hframe : ∀ off wd,
      waitBaseOffOf P j + baseU * nodeWaitSliceBits P j ≤ off →
      off + wd ≤ waitBaseOffOf P j + (baseU + cnt) * nodeWaitSliceBits P j →
      readBitsAt sb off wd w mem' = readBitsAt sb off wd w mem) :
    SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf (k + 1) mem' := fun r hr => by
  obtain ⟨wl, hrep, hinv⟩ := hrow r hr
  obtain ⟨h1, h2'⟩ := nodeWaitSlice_in_row P w sb j (Nat.le_add_right baseU r)
    (Nat.add_lt_add_left hr baseU)
  exact ⟨wl, hrep.congr fun off wd hlo hhi => hframe off wd (h1.trans hlo) (hhi.trans h2'),
    subtreeWaitInv_skip hk (hnot r hr) hinv⟩

private theorem subtreeWaitRow_push_at {P : TreeSchedule} {g : P.SeedAssignment}
    {len w sb j baseU cnt rK k : ℕ} {xk : Fin len → Fin P.paddedUniv}
    {h2 : 2 ≤ j} {hj : j ≤ P.depth} {ovOf : ℕ → Finset (Fin len)} {mem mem' : ℕ → ℕ}
    {wl' : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)}
    (hrow : SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf k mem)
    (hk : k < len)
    (hrep' : WaitingListRep (nodeWaitEnv P w sb j (baseU + rK)) wl' mem')
    (hinv' : SubtreeWaitInv g xk j h2 hj (ovOf rK) (k + 1) wl')
    (hnot : ∀ r < cnt, r ≠ rK → (⟨k, hk⟩ : Fin len) ∉ ovOf r)
    (hframe :
      let we := nodeWaitEnv P w sb j (baseU + rK)
      ∀ off wd,
        off + wd ≤ waitBaseOffOf P j + (baseU + cnt) * nodeWaitSliceBits P j →
        (off + wd ≤ we.waitBitOff ∨ we.waitBitOff + waitSliceBits we ≤ off) →
        readBitsAt sb off wd w mem' = readBitsAt sb off wd w mem) :
    SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf (k + 1) mem' := fun r hr => by
  by_cases hrr : r = rK
  · exact hrr ▸ ⟨wl', hrep', hinv'⟩
  · obtain ⟨wl, hrep, hinv⟩ := hrow r hr
    obtain ⟨-, hrow_hi⟩ := nodeWaitSlice_in_row P w sb j (Nat.le_add_right baseU r)
      (Nat.add_lt_add_left hr baseU)
    refine ⟨wl, hrep.congr fun off wd hlo hhi => hframe off wd (hhi.trans hrow_hi) ?_,
      subtreeWaitInv_skip hk (hnot r hr hrr) hinv⟩
    exact UpdateOps.level_slot_disj (baseOf := waitBaseOffOf P) (strideOf := nodeWaitSliceBits P)
      (j := j) (ℓ := j) (v := baseU + r) (u := baseU + rK)
      (fun hlt => absurd hlt (Nat.lt_irrefl j)) (fun hgt => absurd hgt (Nat.lt_irrefl j))
      (fun _ he => hrr (Nat.add_left_cancel he)) hlo hhi

/-! ## Section 3: Waiting-List Offset Bounds -/

private theorem canonical_wait_bounds_items {U V n R p_min q_min p_max q_max w sb j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hctx : CanonicalPreForestCtx h w)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes j)) :
    let P := canonicalSchedule h
    let we := nodeWaitEnv P w sb j u.val
    altSeedRegionOffOf P ≤ we.waitBitOff ∧
    we.waitBitOff + waitSliceBits we ≤ workSubtreeItemsOffOf P ∧
    waitBaseOffOf P j + P.numNodes j * nodeWaitSliceBits P j ≤ workSubtreeItemsOffOf P ∧
    altSeedRegionOffOf P ≤ workSubtreeItemsOffOf P := by
  obtain ⟨hwe, hlvl⟩ := canonical_waitLevel_bounds (w := w) (streamBase := sb) h h2j hj u
  have hwth_it := hctx.wth_le_arr.trans hctx.arr_le_items
  have halt_we := (canonical_region_order h).alt_w.trans
    (waitSlice_bounds_canonical (canonicalSchedule h) w sb j h2j hj u).1
  have hwe_it := hwe.le.trans hwth_it
  exact ⟨halt_we, hwe_it, hlvl.le.trans hwth_it,
    halt_we.trans ((Nat.le_add_right _ _).trans hwe_it)⟩

/-! ## Section 4: Unified Pass-1 Overflow Step -/

/-- `26`-word runtime argument record for `pass1InnerOverflowProg`. -/
structure Pass1OverflowArgs where
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Packed subtree-item buffer environment (`5` words). -/
  buf : ItemBufEnv
  /-- Per-component slot-code shift width (`P.idBits lvl0 / 4`). -/
  qB : ℕ
  /-- Root level `lvl0` of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Current overflowing level `j` (`2 ≤ j ≤ sw.depth`). -/
  level : ℕ
  /-- Next unassigned external-slot index. -/
  extCur : ℕ
  /-- Index `k` of the overflowing item in `buf`. -/
  idx : ℕ
  /-- Current `6`-field item record `(id_j, f1, quot_j, node_j, oldCode, highVal)` (`6` words). -/
  item : ItemTuple
  deriving DecidableEq

/-- Faithful `26`-word register encoding of `Pass1OverflowArgs`. -/
word_enc_structure encPass1OverflowArgs : Pass1OverflowArgs where
  sw : encStepWaitCtx, buf : encItemBufEnv, qB : wordWords, lvl0 : wordWords, level : wordWords,
  extCur : wordWords, idx : wordWords, item : encItemTuple

instance : WordEncoding Pass1OverflowArgs := ⟨26, encPass1OverflowArgs⟩

/-- Handle an overflowing item during Pass 1: run `stepAndPushWaitProg` on
`⟨a.item.f3, a.item.f0, a.item.f2⟩`, then overwrite record `a.idx` with parent coordinates
`(r.id, code, r.quot, r.node, a.item.f4, a.item.f5)`, where `code = 0` (returning `a.extCur`) when
`a.lvl0 < a.level` and `code = packSlotCode a.qB (a.sw.depth + 1) 0 a.extCur` (returning
`a.extCur + 1`) otherwise. -/
def pass1InnerOverflowProg (a : Pass1OverflowArgs) : Memory.Prog ℕ := do
  let r ← stepAndPushWaitProg ⟨a.sw, a.level, ⟨a.item.f3, a.item.f0, a.item.f2⟩⟩
  if a.lvl0 < a.level then
    writeItemTupleGenProg ((a.buf, a.idx), ⟨r.id, 0, r.quot, r.node, a.item.f4, a.item.f5⟩)
    pure a.extCur
  else
    let code ← packSlotCodeGenProg ⟨a.qB, a.sw.depth + 1, 0, a.extCur⟩
    writeItemTupleGenProg ((a.buf, a.idx), ⟨r.id, code, r.quot, r.node, a.item.f4, a.item.f5⟩)
    pure (a.extCur + 1)

/-- Non-exposed safety domain for `pass1InnerOverflowProg`, discharged by
`pass1InnerOverflow_seeds_spec` and `pass1InnerOverflow_row_spec`. -/
def Pass1InnerOverflowPre (w : ℕ) (a : Pass1OverflowArgs) (s : Memory.State) : Prop :=
  let spArg : StepAndPushWaitArgs := ⟨a.sw, a.level, ⟨a.item.f3, a.item.f0, a.item.f2⟩⟩
  let s₁ := (Memory.spec 0).clientState s (stepAndPushWaitProg spArg)
  StepAndPushWaitPre w spArg s ∧
  ReadItemTuplePre w (a.buf, a.idx) s₁ ∧
  (¬ a.lvl0 < a.level →
    Fits w (a.sw.depth + 1) ∧ Fits w (a.extCur + 1) ∧
    Fits w (packSlotCode a.qB (a.sw.depth + 1) 0 a.extCur))

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1InnerOverflowProg`. -/
theorem realizesBounded_pass1InnerOverflow :
    RealizesBounded .exact pass1InnerOverflowProg WordEncoding.encode WordEncoding.encode
      Pass1InnerOverflowPre (fun _ _ => 0) := by
  realize [realizesBounded_stepAndPushWait, realizesBounded_packSlotCodeGen,
    realizesBounded_writeItemTupleGen]
  all_goals
    obtain ⟨hsp, hrt, hge⟩ := h
    try rw [packSlotCodeGenProg_eq_pure, StateTransitionSpec.clientState_pure]
    first
    | assumption
    | (obtain ⟨hd1, hext1, hcode⟩ := hge (by omega)
       assumption)

/-- Every execution of `pass1InnerOverflowProg` performs at least one memory operation. -/
theorem one_le_memoryCost_pass1InnerOverflow (a : Pass1OverflowArgs) (s : Memory.State) :
    1 ≤ memoryCost (pass1InnerOverflowProg a) s := by
  dsimp only [pass1InnerOverflowProg]
  rw [memoryCost_bind']
  exact (one_le_memoryCost_stepAndPushWait _ s).trans (Nat.le_add_right _ _)

private theorem pass1InnerOverflowProg_eq (a : Pass1OverflowArgs) :
    let code := if a.lvl0 < a.level then 0 else packSlotCode a.qB (a.sw.depth + 1) 0 a.extCur
    pass1InnerOverflowProg a =
      stepAndPushWaitProg ⟨a.sw, a.level, ⟨a.item.f3, a.item.f0, a.item.f2⟩⟩ >>= fun r =>
        writeItemTupleGenProg ((a.buf, a.idx), ⟨r.id, code, r.quot, r.node, a.item.f4, a.item.f5⟩)
          >>= fun _ => pure (if a.lvl0 < a.level then a.extCur else a.extCur + 1) := by
  dsimp only [pass1InnerOverflowProg]
  by_cases hbr : a.lvl0 < a.level <;>
    simp only [hbr, ↓reduceIte, packSlotCodeGenProg_eq_pure, pure_bind]

private theorem overflow_ext_code_bounds {U V n R p_min q_min p_max q_max w lvl0 j extCur : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hctx : CanonicalPreForestCtx h w)
    (h2j : 2 ≤ j) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hext_bd : ¬ lvl0 < j → extCur < 2 ^ ((canonicalSchedule h).idBits lvl0 / 4)) :
    let P := canonicalSchedule h
    let qB := P.idBits lvl0 / 4
    let code := if lvl0 < j then 0 else packSlotCode qB (P.depth + 1) 0 extCur
    code < 2 ^ descFieldBits P ∧
    (¬ lvl0 < j → Fits w (P.depth + 1) ∧ Fits w (extCur + 1) ∧
      Fits w (packSlotCode qB (P.depth + 1) 0 extCur)) := by
  dsimp only
  by_cases hbr : lvl0 < j
  · exact ⟨(ite_eq_left hbr).symm ▸ Nat.two_pow_pos _, fun hge => absurd hbr hge⟩
  · have h1l : 1 ≤ lvl0 := by omega
    have hd1 := (canonical_slotCode_parts_lt_shiftBits h h1l hlvl0_d).depth_succ_lt
    have hid_fb := (canonical_idBits_le_descFieldBits h h1l hlvl0_d).2
    have hfb1 := hctx.fb_pos
    have hfbw := hctx.fb_le_w
    have hq_lt_w : 2 ^ ((canonicalSchedule h).idBits lvl0 / 4) < 2 ^ w :=
      Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hlt := canonical_packSlotCode_lt h h1l hlvl0_d hd1 (Nat.two_pow_pos _) (hext_bd hbr)
    exact ⟨(ite_eq_right hbr).symm ▸ hlt, fun _ =>
      ⟨hd1.trans hq_lt_w, (Nat.succ_le_of_lt (hext_bd hbr)).trans_lt hq_lt_w,
       hlt.trans_le (Nat.pow_le_pow_right Nat.two_pos hfbw)⟩⟩

/-- Postcondition of `pass1InnerOverflow_seeds_spec`, extending `SeedsCoordPost` with the updated
waiting list `wl'`, rewritten item record `k`, unchanged records `i ≠ k`, and disjoint-bitstream
preservation. -/
structure Pass1InnerOverflowPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 j extCur k : ℕ)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (wl' : WaitingList ((canonicalSchedule h).idBits j)
      ((canonicalSchedule h).idBits (j - 1)) ((canonicalSchedule h).waitCap j))
    (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop extends
    SeedsCoordPost h w base seeds s (if lvl0 < j then extCur else extCur + 1) res s' where
  /-- Waiting list of `(j, seeds.nodeAt j hj x)` represents `wl'`. -/
  wait_rep :
    WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        j (seeds.nodeAt j hj x).val) wl' s'.mem
  /-- Item record `k` holds the level-`(j - 1)` coordinates of `x`, the new `f1` code, and the
  original `f4` and `f5` fields. -/
  item_eq :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let t₀ := readItemTuple buf s.mem k
    let code := if lvl0 < j then 0 else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 extCur
    readItemTuple buf s'.mem k =
      ⟨(seeds.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) x).val, code,
       (seeds.quotAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) x).val,
       (seeds.nodeAt (j - 1) ((Nat.sub_le j 1).trans hj) x).val, t₀.f4, t₀.f5⟩
  /-- Every distinct item record `i ≠ k` is unchanged from `s.mem`. -/
  other_eq :
    let buf := canonicalItemBuf h w base
    ∀ i, i ≠ k → readItemTuple buf s'.mem i = readItemTuple buf s.mem i
  /-- Every bitstream slice disjoint from both the pushed waiting-list slice and
  `[itemSlotBitOff buf k, itemDoneBitOff buf k)` is unchanged from `s.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let buf := canonicalItemBuf h w base
    let we := nodeWaitEnv P w tl.mm.streamBase j (seeds.nodeAt j hj x).val
    ∀ off width,
      (off + width ≤ we.waitBitOff ∨ we.waitBitOff + waitSliceBits we ≤ off) →
      (off + width ≤ itemSlotBitOff buf k ∨ itemDoneBitOff buf k ≤ off) →
      readBitsAt tl.mm.streamBase off width w s'.mem =
        readBitsAt tl.mm.streamBase off width w s.mem

/-- Unified single-node seed-only `Memory.FramedTriple` specification for `pass1InnerOverflowProg`
across `2 ≤ j ≤ depth` and `lvl0 ≤ depth` (covering both `lvl0 < j` and `¬ lvl0 < j`), for any
item index `k < workMaxSubtreeItems P`, under `U ≤ 2 ^ w` and `SeedsAndDescReady` (no `TreeMemRep`
or `V ≤ 2 ^ w`). -/
theorem pass1InnerOverflow_seeds_spec
    {U V n R p_min q_min p_max q_max w base lvl0 j extCur k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hk : k < workMaxSubtreeItems (canonicalSchedule h))
    (x : Fin (canonicalSchedule h).paddedUniv)
    {wl : WaitingList ((canonicalSchedule h).idBits j)
      ((canonicalSchedule h).idBits (j - 1)) ((canonicalSchedule h).waitCap j)}
    (hwl : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        j (seeds.nodeAt j hj x).val) wl s.mem)
    (hwl_len : wl.entries.length + 1 ≤ (canonicalSchedule h).waitCap j)
    (hwl_fresh : seeds.idAt j (Nat.le_of_succ_le h2j) hj x ∉ wl.dom)
    (hext_bd : ¬ lvl0 < j → extCur < 2 ^ ((canonicalSchedule h).idBits lvl0 / 4))
    (ht_coord :
      let t := readItemTuple (canonicalItemBuf h w base) s.mem k
      t.f0 = (seeds.idAt j (Nat.le_of_succ_le h2j) hj x).val ∧
      t.f2 = (seeds.quotAt j (Nat.le_of_succ_le h2j) hj x).val ∧
      t.f3 = (seeds.nodeAt j hj x).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let buf := canonicalItemBuf h w base
    let arg : Pass1OverflowArgs :=
      ⟨stepWaitCtxOf tl, buf, P.idBits lvl0 / 4, lvl0, j, extCur, k, readItemTuple buf s.mem k⟩
    Pass1InnerOverflowPre w arg s ∧
    Memory.FramedTriple w s (pass1InnerOverflowProg arg)
      (282 + (idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (Pass1InnerOverflowPost h w base lvl0 j extCur k h2j hj seeds x
        (wl.push (seeds.idAt j (Nat.le_of_succ_le h2j) hj x)
          (seeds.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) x)
          hwl_len hwl_fresh) s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt h2j)
  intro P tl buf arg
  have hctx := canonical_preForest_ctx h hU
  have hm1 : 1 ≤ m := Nat.le_of_succ_le_succ h2j
  let cnext := seeds.levelCoordEquiv (m + 1) (Nat.le_of_succ_le h2j) hj x
  let cm := seeds.levelCoordEquiv m hm1 (Nat.le_of_succ_le hj) x
  have hc_n : cnext.node = seeds.nodeAt (m + 1) hj x := seeds.levelCoordEquiv_node _ hj x
  have hcm_n : cm.node = seeds.nodeAt m (Nat.le_of_succ_le hj) x :=
    seeds.levelCoordEquiv_node hm1 _ x
  have hcm_eq : (seeds.stepCoordEquiv hm1 hj).symm cnext = cm := by
    dsimp only [cnext, cm]
    rw [seeds.levelCoordEquiv_succ hm1 hj, Equiv.trans_apply, Equiv.symm_apply_apply]
  obtain ⟨hf0, hf2, hf3⟩ := ht_coord
  have hcoord : (⟨(readItemTuple (canonicalItemBuf h w base) s.mem k).f3,
      (readItemTuple (canonicalItemBuf h w base) s.mem k).f0,
      (readItemTuple (canonicalItemBuf h w base) s.mem k).f2⟩ : LevelCoordWord) =
      ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩ := by
    rw [hf3, hf0, hf2, ← hc_n]
    rfl
  obtain ⟨hsp_pre, hsp_ft⟩ := stepAndPushWait_seeds_spec hU hfr hwf hsd hm1 hj cnext
    (hc_n.symm ▸ hwl) hwl_len hwl_fresh
  rw [hcm_eq] at hsp_ft
  obtain ⟨r₁, s₁, -, hs₁, hsp_eq, -, hp₁⟩ := hsp_ft.exists_eq
  obtain rfl : r₁ = ⟨cm.node.val, cm.id.val, cm.quot.val⟩ := hp₁.result_eq
  have hfr₁ := hfr.trans_eq hp₁.frontier_eq.symm
  have hbuf₁ := hctx.itemBuf_valid (canonical_forest_frontier hfr₁) hk
  have ⟨_, _, hfb_w, _, hbd₁, _, hfr₁_f⟩ := hbuf₁
  obtain ⟨hcode_lt, hge_pre⟩ := overflow_ext_code_bounds h hctx h2j hlvl0_d hext_bd
  obtain ⟨hid_lt, hq_lt, hn_lt⟩ := canonical_coord_lt_descFieldBits h hm1 (Nat.le_of_succ_le hj) cm
  obtain ⟨-, -, -, -, hf4_lt, hf5_lt⟩ := readItemTuple_ltPow buf s.mem k
  obtain ⟨⟨⟩, s₂, -, -, hwr_eq, hmod₂, -, hfr₂, hwf₂, hrd₂, hout₂⟩ :=
    ((writeItemTupleGenProg_framedTriple (w := w) (e := buf) (idx := k)
      (t := ⟨cm.id.val,
        if lvl0 < m + 1 then 0 else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 extCur,
        cm.quot.val, cm.node.val, (readItemTuple buf s.mem k).f4, (readItemTuple buf s.mem k).f5⟩)
      rfl hfb_w rfl hbd₁ hp₁.wf hfr₁_f ⟨hid_lt, hcode_lt, hq_lt, hn_lt, hf4_lt, hf5_lt⟩).frame_mono
      (S' := Ops.queryModSet h w base) Set.subset_union_right).exists_eq
  obtain ⟨-, hwe_it, -, halt_it⟩ := canonical_wait_bounds_items (sb := tl.mm.streamBase)
    h hctx h2j hj (seeds.nodeAt (m + 1) hj x)
  refine ⟨?_, ?_⟩
  · dsimp only [Pass1InnerOverflowPre, arg, tl, buf]
    rw [hcoord, hs₁]
    exact ⟨hsp_pre, ⟨forestBitOffOf P, hbuf₁⟩, hge_pre⟩
  · rw [pass1InnerOverflowProg_eq]
    dsimp only [arg, P, tl, buf, Nat.add_one_sub_one]
    rw [hcoord]
    framed_walk
    refine ⟨⟨rfl, hfr₂.trans hp₁.frontier_eq, hwf₂,
        ready_of_scratch_stream_mod hp₁.ready ((Nat.le_add_right _ _).trans hfr₁_f) hmod₂
          fun _ _ hhi => hout₂ _ _ (Or.inl (hhi.trans (halt_it.trans (Nat.le_add_right _ _))))⟩,
      (hc_n ▸ hp₁.wait_rep).congr fun _ _ _ hhi =>
        hout₂ _ _ (Or.inl (hhi.trans (hwe_it.trans (Nat.le_add_right _ _)))), hcm_n ▸ hrd₂,
      fun i hi => readItemTuple_congr fun _ _ hlo hhi =>
        (hout₂ _ _ ((itemSlot_disjoint_of_ne (e := buf) rfl hi).imp
          (fun h1 => hhi.trans (Nat.le_of_succ_le h1))
          (fun h2 => (Nat.le_of_succ_le h2).trans hlo))).trans (hp₁.outside_eq _ _
            (hc_n.symm ▸ Or.inr (hwe_it.trans ((Nat.le_add_right _ _).trans hlo)))),
      fun o d hw hi => (hout₂ o d hi).trans (hp₁.outside_eq o d (hc_n.symm ▸ hw))⟩

/-- Postcondition of `pass1InnerOverflow_row_spec`, extending `SeedsCoordPost` with the advanced
`pass1ExtCount`, updated `SubtreeWaitRow`, rewritten item record `k` (indexed by
`ov.orderedRank ⟨k, hk⟩` when `lvl0 = j`), unchanged records `i ≠ k`, and preservation outside the
subtree's level-`j` waiting-list row and the `len`-record item-buffer prefix. -/
structure Pass1OverflowRowPost {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot j k : ℕ)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) (hk : k < len)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (ov : Finset (Fin len))
    (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop extends
    SeedsCoordPost h w base seeds s (pass1ExtCount lvl0 j ov (k + 1)) res s' where
  /-- The subtree's contiguous level-`j` waiting-list row advances to prefix bound `k + 1`. -/
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    SubtreeWaitRow seeds xk w (canonicalTreeLayout h w base).mm.streamBase j b
      (subtreeCount P lvl0 j) h2j hj
      (fun r => ov.filter fun i => (seeds.nodeAt j hj (xk i)).val = b + r) (k + 1) s'.mem
  /-- Item record `k` holds the level-`(j - 1)` coordinates of `xk ⟨k, hk⟩`, `f1 = 0` (when
  `lvl0 < j`) or its external slot code indexed by `ov.orderedRank ⟨k, hk⟩` (when `lvl0 = j`), and
  its original `f4` and `f5` fields. -/
  item_eq :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let t₀ := readItemTuple buf s.mem k
    let x := xk ⟨k, hk⟩
    let code := if lvl0 < j then 0
      else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (ov.orderedRank ⟨k, hk⟩)
    readItemTuple buf s'.mem k =
      ⟨(seeds.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) x).val, code,
       (seeds.quotAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) x).val,
       (seeds.nodeAt (j - 1) ((Nat.sub_le j 1).trans hj) x).val, t₀.f4, t₀.f5⟩
  /-- Every distinct item record `i ≠ k` is unchanged from `s.mem`. -/
  other_eq :
    let buf := canonicalItemBuf h w base
    ∀ i, i ≠ k → readItemTuple buf s'.mem i = readItemTuple buf s.mem i
  /-- Every bitstream slice disjoint from both the subtree's level-`j` waiting-list row and
  `[workSubtreeItemsOffOf P, workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1))` is
  unchanged from `s.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    let c := subtreeCount P lvl0 j
    ∀ off width,
      (off + width ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∨
        waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ off) →
      (off + width ≤ workSubtreeItemsOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem

/-- Subtree-row `Memory.FramedTriple` specification for `pass1InnerOverflowProg` at level `j`
(`2 ≤ j ≤ depth`, `lvl0 ≤ j`), advancing `SubtreeWaitRow` and `pass1ExtCount` from `k` to `k + 1`
for an overflowing index `⟨k, hk⟩ ∈ ov` and deriving the `lvl0 = j` external-slot width bound from
the single-fiber `waitCap j` bound. -/
theorem pass1InnerOverflow_row_spec
    {U V n R p_min q_min p_max q_max w base lvl0 subRoot j len k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {ov : Finset (Fin len)} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (hlvl0_j : lvl0 ≤ j)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)) (hk : k < len)
    (hov_range : ∀ i ∈ ov,
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      b ≤ (seeds.nodeAt j hj (xk i)).val ∧
        (seeds.nodeAt j hj (xk i)).val < b + subtreeCount P lvl0 j)
    (hk_ov : (⟨k, hk⟩ : Fin len) ∈ ov)
    (hinj :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      let rK := (seeds.nodeAt j hj (xk ⟨k, hk⟩)).val - b
      Set.InjOn (fun i : Fin len => seeds.idAt j (Nat.le_of_succ_le h2j) hj (xk i))
        (ov.filter fun i => (seeds.nodeAt j hj (xk i)).val = b + rK))
    (hcap :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      let rK := (seeds.nodeAt j hj (xk ⟨k, hk⟩)).val - b
      (ov.filter fun i => (seeds.nodeAt j hj (xk i)).val = b + rK).card ≤ P.waitCap j)
    (hrow :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      SubtreeWaitRow seeds xk w (canonicalTreeLayout h w base).mm.streamBase j b
        (subtreeCount P lvl0 j) h2j hj
        (fun r => ov.filter fun i => (seeds.nodeAt j hj (xk i)).val = b + r) k s.mem)
    (ht_coord :
      let t := readItemTuple (canonicalItemBuf h w base) s.mem k
      t.f0 = (seeds.idAt j (Nat.le_of_succ_le h2j) hj (xk ⟨k, hk⟩)).val ∧
      t.f2 = (seeds.quotAt j (Nat.le_of_succ_le h2j) hj (xk ⟨k, hk⟩)).val ∧
      t.f3 = (seeds.nodeAt j hj (xk ⟨k, hk⟩)).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let buf := canonicalItemBuf h w base
    let arg : Pass1OverflowArgs :=
      ⟨stepWaitCtxOf tl, buf, P.idBits lvl0 / 4, lvl0, j, pass1ExtCount lvl0 j ov k, k,
        readItemTuple buf s.mem k⟩
    Pass1InnerOverflowPre w arg s ∧
    Memory.FramedTriple w s (pass1InnerOverflowProg arg)
      (282 + (idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (Pass1OverflowRowPost h w base lvl0 subRoot j k h2j hj hk seeds xk ov s) := by
  intro P tl buf _
  let kF : Fin len := ⟨k, hk⟩
  let b := subtreeBase P lvl0 subRoot j
  let c := subtreeCount P lvl0 j
  let rK := (seeds.nodeAt j hj (xk kF)).val - b
  obtain ⟨hk_lo, hk_hi⟩ := hov_range kF hk_ov
  have hrK : rK < c := Nat.sub_lt_left_of_lt_add hk_lo hk_hi
  have hn_eq : (seeds.nodeAt j hj (xk kF)).val = b + rK := (Nat.add_sub_of_le hk_lo).symm
  obtain ⟨wl, hwl_rep, hwl_inv⟩ := hrow rK hrK
  obtain ⟨hwl_len, hwl_fr, hwl_inv'⟩ := subtreeWaitInv_push hk
    (Finset.mem_filter.mpr ⟨hk_ov, hn_eq⟩) hinj hcap hwl_inv
  have hext_bd : ¬ lvl0 < j → pass1ExtCount lvl0 j ov k < 2 ^ (P.idBits lvl0 / 4) := fun hnj => by
    have hlj : lvl0 = j := Nat.le_antisymm hlvl0_j (Nat.le_of_not_lt hnj)
    have hc1 : subtreeCount (canonicalSchedule h) lvl0 j = 1 := by
      simp only [subtreeCount, cumBranchFrom, hlj, Nat.sub_self, pow_zero]
    have hov_sub : ov ⊆ ov.filter fun i => (seeds.nodeAt j hj (xk i)).val = b + rK :=
      fun i hi => Finset.mem_filter.mpr ⟨hi, by
        obtain ⟨hilo, hihi⟩ := hov_range i hi
        have hr0 : rK = 0 := Nat.lt_one_iff.mp (hc1 ▸ hrK)
        dsimp only [b, P]
        omega⟩
    have hle : pass1ExtCount lvl0 j ov k ≤ 2 * P.delta lvl0 := by
      rw [pass1ExtCount, ite_eq_right hnj, hlj]
      exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card hov_sub).trans hcap)
    exact (Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_right Nat.two_pos)).trans
      (canonical_slotCode_parts_lt_shiftBits h (hlj ▸ Nat.le_of_succ_le h2j)
        (hlvl0_j.trans hj)).extBound_lt
  obtain ⟨hpre, hft⟩ := pass1InnerOverflow_seeds_spec (lvl0 := lvl0)
    (extCur := pass1ExtCount lvl0 j ov k) hU hfr hwf hsd h2j hj (hlvl0_j.trans hj)
    (hk.trans_le hlen) (xk kF) (hn_eq.symm ▸ hwl_rep) hwl_len hwl_fr hext_bd ht_coord
  obtain ⟨-, -, hlvl_it, -⟩ := canonical_wait_bounds_items (sb := tl.mm.streamBase)
    h (canonical_preForest_ctx h hU) h2j hj (seeds.nodeAt j hj (xk kF))
  have hu₀ : subRoot < P.numNodes lvl0 := Nat.lt_of_mul_lt_mul_right (hk_lo.trans_lt
    ((seeds.nodeAt j hj (xk kF)).isLt.trans_eq (numNodes_eq_mul_two_pow_cumBranchFrom P hlvl0_j)))
  have hwHi_it : waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ workSubtreeItemsOffOf P :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (subtreeBase_add_count_le P hlvl0_j ⟨subRoot, hu₀⟩)) _).trans hlvl_it
  obtain ⟨hwe_lo, hwe_hi⟩ := nodeWaitSlice_in_row P w tl.mm.streamBase j hk_lo hk_hi
  have hdone_le : itemDoneBitOff buf k ≤
      workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) := by
    change workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1) + 6 * descFieldBits P ≤ _
    stride_omega
  have hrk_eq : (ov.filter fun i => i.val < k).card = ov.orderedRank kF :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  refine ⟨hpre, hft.mono le_rfl fun _ _ hp => ⟨⟨hp.result_eq.trans ?_, hp.frontier_eq, hp.wf,
      hp.ready⟩,
    subtreeWaitRow_push_at (rK := rK) hrow hk (hn_eq ▸ hp.wait_rep) hwl_inv'
      (fun _ _ hne hm => hne (Nat.add_left_cancel ((Finset.mem_filter.mp hm).2.symm.trans hn_eq)))
      (fun _ _ hhi hdw => hp.outside_eq _ _ (hn_eq.symm ▸ hdw)
        (Or.inl (hhi.trans (hwHi_it.trans (Nat.le_add_right _ _))))),
    hp.item_eq.trans ?_, hp.other_eq,
    fun o d hw hi => hp.outside_eq o d (hw.imp (·.trans hwe_lo) hwe_hi.trans)
      (hi.imp (·.trans (Nat.le_add_right _ _)) hdone_le.trans)⟩⟩
  · dsimp only [pass1ExtCount]
    split_ifs
    · rfl
    · rw [Fin.card_filter_val_lt_succ hk, ite_eq_left hk_ov]
  · rw [pass1ExtCount, hrk_eq]
    split_ifs <;> rfl

/-! ## Section 5: Non-Vacuity Witnesses -/

private theorem exists_overflow_witness :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (seeds : (canonicalSchedule h).SeedAssignment),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      4 ≤ P.depth ∧ 1 ≤ workMaxSubtreeItems P ∧
      ∀ (lvl0 j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth), lvl0 ≤ j →
        ∃ (s : Memory.State) (x : Fin P.paddedUniv),
          let t := readItemTuple (canonicalItemBuf h w 0) s.mem 0
          0 + totalSpaceWords h w ≤ s.frontier ∧
          Memory.WellFormed w s ∧
          SeedsAndDescReady h w 0 seeds s.mem ∧
          (seeds.nodeAt j hj x).val = 0 ∧
          (t.f0 = (seeds.idAt j (Nat.le_of_succ_le h2j) hj x).val ∧
            t.f2 = (seeds.quotAt j (Nat.le_of_succ_le h2j) hj x).val ∧
            t.f3 = (seeds.nodeAt j hj x).val) ∧
          (Finset.univ : Finset (Fin 1)).card ≤ P.waitCap j ∧
          ∀ ovOf : ℕ → Finset (Fin 1),
            SubtreeWaitRow seeds (fun _ : Fin 1 => x) w tl.mm.streamBase j
              (subtreeBase P lvl0 0 j) (subtreeCount P lvl0 j) h2j hj ovOf 0 s.mem := by
  obtain ⟨L, h, s₀, hd4, -, hfr₀, hwf₀, hdesc₀, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let sb := tl.mm.streamBase
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hsb₀ := (Nat.le_add_right _ _).trans (canonical_forest_frontier hfr₀)
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) hwf₀ hsb₀
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  let s₁ := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  have hst (off wd : ℕ) : readBitsAt sb off wd w s₁.mem = readBitsAt sb off wd w s₀.mem :=
    readBitsAt_congr_ge fun a ha =>
      hinit.mem_eq_of_frontier_eq hfr₁ a fun hS => Nat.not_lt_of_ge ha hS.2
  let seeds := extractAllSeeds P 0 sb P.cap w s₁.mem
  have hsd₁ : SeedsAndDescReady h w 0 seeds s₁.mem :=
    ⟨hcl₁, hdesc₀.congr fun _ _ _ => hst _ _, rfl⟩
  refine ⟨L, h, seeds, hd4, hctx.wm_pos, fun lvl0 j h2j hj hlvl0_j => ?_⟩
  let b := subtreeBase P lvl0 0 j
  let c := subtreeCount P lvl0 j
  have hc_pos : 0 < c := Nat.two_pow_pos _
  have hbc := subtreeBase_add_count_le P hlvl0_j ⟨0, P.numNodes_pos lvl0⟩
  obtain ⟨halt_b, -, hlvl_it, halt_it⟩ := canonical_wait_bounds_items (sb := sb)
    h hctx h2j hj ⟨b, (Nat.lt_add_of_pos_right hc_pos).trans_le hbc⟩
  have hf₁ := hfr₀.trans_eq hfr₁.symm
  obtain ⟨⟨⟩, s₂, -, -, -, hmod₂, hp₂⟩ := (clearWaitRange_raw_spec (w := w) (baseU := b) (cnt := c)
    le_rfl (canonical_forest_frontier hf₁) hwf₁ hsd₁.descRep h2j hj hbc).2.exists_eq
  have hsd₂ := ready_of_scratch_stream_mod hsd₁ (hsb₀.trans_eq hfr₁.symm)
    (hmod₂.mono Set.subset_union_right) fun _ _ hh => hp₂.outside_eq _ _ (Or.inl (hh.trans halt_b))
  obtain ⟨-, -, hfb_w, -, hbd, -, hfr₂_f⟩ :=
    hctx.itemBuf_valid (canonical_forest_frontier (hf₁.trans_eq hp₂.frontier_eq.symm)) hctx.wm_pos
  have hz := Nat.two_pow_pos (descFieldBits P)
  obtain ⟨⟨⟩, s₃, -, -, -, hmod₃, -, hfr₃, hwf₃, hrd₃, hout₃⟩ :=
    (writeItemTupleGenProg_framedTriple (w := w) (e := canonicalItemBuf h w 0) (idx := 0)
      (t := ⟨0, 0, 0, 0, 0, 0⟩) rfl hfb_w rfl hbd hp₂.wf hfr₂_f ⟨hz, hz, hz, hz, hz, hz⟩).exists_eq
  have hfr₃_t := (hf₁.trans_eq hp₂.frontier_eq.symm).trans_eq hfr₃.symm
  have hsd₃ := ready_of_scratch_stream_mod hsd₂ ((Nat.le_add_right _ _).trans hfr₂_f)
    (hmod₃.mono Set.subset_union_right)
    fun _ _ hhi => hout₃ _ _ (Or.inl (hhi.trans (halt_it.trans (Nat.le_add_right _ _))))
  have hwHi_it := (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _).trans hlvl_it
  let c0 : P.LevelCoord j := ⟨⟨0, P.numNodes_pos j⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.quotUniv_pos j⟩⟩
  let x := (seeds.levelCoordEquiv j (Nat.le_of_succ_le h2j) hj).symm c0
  have hcx := (seeds.levelCoordEquiv j (Nat.le_of_succ_le h2j) hj).apply_symm_apply c0
  have hxn : (seeds.nodeAt j hj x).val = 0 := congrArg Fin.val
    ((seeds.levelCoordEquiv_node _ hj x).symm.trans (congrArg (fun q => q.node) hcx))
  have ht := And.intro ((congrArg ItemTuple.f0 hrd₃).trans (congrArg (fun q => q.id.val) hcx).symm)
    (And.intro ((congrArg ItemTuple.f2 hrd₃).trans (congrArg (fun q => q.quot.val) hcx).symm)
      ((congrArg ItemTuple.f3 hrd₃).trans hxn.symm))
  have hcap : (Finset.univ : Finset (Fin 1)).card ≤ P.waitCap j := (Finset.card_fin 1).le.trans
    ((delta_pos_of_le_depth h hj).trans (Nat.le_mul_of_pos_left _ Nat.two_pos))
  exact ⟨s₃, x, hfr₃_t, hwf₃, hsd₃, hxn, ht, hcap, fun _ r hr =>
    ⟨_, (hp₂.cleared r hr).congr fun _ _ _ hhi => hout₃ _ _ (Or.inl (hhi.trans
        ((nodeWaitSlice_in_row P w sb j (Nat.le_add_right b r) (Nat.add_lt_add_left hr b)).2.trans
          (hwHi_it.trans (Nat.le_add_right _ _))))), subtreeWaitInv_empty seeds _ j h2j hj _⟩⟩

/-- Unconditional closed witness exercising `FiberCursorInv` (`zero`, `skip`, and both the
same-fiber and reset branches of `step`), `pass1ExtCount` (`zero`, `skip`), and both branches of
`resetCursor_framedTriple`. -/
private example :
    let s : Memory.State := { mem := fun _ => 0, frontier := 0 }
    FiberCursorInv (Finset.univ : Finset (Fin 2)) Fin.val 1 0 1 ∧
    FiberCursorInv (Finset.univ : Finset (Fin 2)) Fin.val 2 1 1 ∧
    FiberCursorInv (∅ : Finset (Fin 1)) (fun _ => 0) 1 0 0 ∧
    pass1ExtCount 2 2 (∅ : Finset (Fin 1)) 1 = 0 ∧
    Memory.FramedTriple 4 s (resetCursorProg ((1, 1), 3)) 0 ∅ (fun r t => r = 3 ∧ t = s) ∧
    Memory.FramedTriple 4 s (resetCursorProg ((2, 1), 3)) 0 ∅ (fun r t => r = 0 ∧ t = s) := by
  intro s
  have hmono : MonotoneOn (Fin.val : Fin 2 → ℕ) (Finset.univ : Finset (Fin 2)) :=
    fun _ _ _ _ hij => hij
  obtain ⟨-, -, hcur₁⟩ := fiberCursorInv_step hmono Nat.two_pos (Finset.mem_univ _)
    (fiberCursorInv_zero Finset.univ _)
  obtain ⟨-, -, hcur₂⟩ := fiberCursorInv_step hmono Nat.one_lt_two (Finset.mem_univ _) hcur₁
  exact ⟨hcur₁, hcur₂,
    fiberCursorInv_skip Nat.one_pos (Finset.notMem_empty _) (fiberCursorInv_zero ∅ _),
    (pass1ExtCount_skip 2 2 Nat.one_pos (Finset.notMem_empty _)).trans (pass1ExtCount_zero 2 2 ∅),
    (resetCursor_framedTriple 1 1 3 s).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ⟨hr.trans (ite_eq_left rfl), ht⟩,
    (resetCursor_framedTriple 2 1 3 s).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ⟨hr.trans (ite_eq_right (by decide)), ht⟩⟩

/-- Unconditional closed witness at `U = 2 ^ (2 * L)` exercising `pass1InnerOverflow_row_spec` for
every `2 ≤ j ≤ P.depth` and `lvl0 ≤ j` (both `lvl0 < j` and `lvl0 = j`),
`one_le_memoryCost_pass1InnerOverflow`, and `subtreeWaitRow_skip`, without `TreeMemRep`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (seeds : (canonicalSchedule h).SeedAssignment),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let buf := canonicalItemBuf h w 0
      let S := Set.Ico 0 (0 + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
      4 ≤ P.depth ∧
      ∀ (lvl0 j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth), lvl0 ≤ j →
        ∃ (s : Memory.State) (x : Fin P.paddedUniv),
          let arg : Pass1OverflowArgs :=
            ⟨stepWaitCtxOf tl, buf, P.idBits lvl0 / 4, lvl0, j,
              pass1ExtCount lvl0 j (Finset.univ : Finset (Fin 1)) 0, 0, readItemTuple buf s.mem 0⟩
          let cost := 282 + (idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap)
          Pass1InnerOverflowPre w arg s ∧
          1 ≤ memoryCost (pass1InnerOverflowProg arg) s ∧
          Memory.FramedTriple w s (pass1InnerOverflowProg arg) cost S
            (Pass1OverflowRowPost h w 0 lvl0 0 j 0 h2j hj Nat.one_pos seeds (fun _ => x)
              Finset.univ s) ∧
          SubtreeWaitRow seeds (fun _ : Fin 1 => x) w tl.mm.streamBase j
            (subtreeBase P lvl0 0 j) (subtreeCount P lvl0 j) h2j hj (fun _ => ∅) 1 s.mem := by
  obtain ⟨L, h, seeds, hd4, hwm, hmk⟩ := exists_overflow_witness
  refine ⟨L, h, seeds, hd4, fun lvl0 j h2j hj hlvl0_j => ?_⟩
  obtain ⟨s, x, hfr, hwf, hsd, hxn, ht, hcap, hrow0⟩ := hmk lvl0 j h2j hj hlvl0_j
  have hb0 : subtreeBase (canonicalSchedule h) lvl0 0 j = 0 := Nat.zero_mul _
  have hc_pos : 0 < subtreeCount (canonicalSchedule h) lvl0 j := Nat.two_pow_pos _
  obtain ⟨hpre, hft⟩ := pass1InnerOverflow_row_spec (w := 2 * L) (lvl0 := lvl0) (subRoot := 0)
    (xk := fun _ => x) (ov := Finset.univ) le_rfl hfr hwf hsd h2j hj hlvl0_j hwm
    Nat.one_pos (fun _ _ => ⟨(hb0.trans hxn.symm).le,
      (hxn.trans hb0.symm).trans_lt (Nat.lt_add_of_pos_right hc_pos)⟩) (Finset.mem_univ _)
    (fun a _ a' _ _ => Subsingleton.elim a a') ((Finset.card_filter_le _ _).trans hcap) (hrow0 _) ht
  exact ⟨s, x, hpre, one_le_memoryCost_pass1InnerOverflow _ s, hft,
    subtreeWaitRow_skip (hrow0 _) Nat.one_pos (fun _ _ => Finset.notMem_empty _) fun _ _ _ _ => rfl⟩

/-- Unconditional closed witness at `U = 2 ^ (2 * L)` exercising `pass1InnerOverflow_seeds_spec` for
every `2 ≤ j ≤ P.depth` and `lvl0' ≤ P.depth` (including `j < lvl0' ≤ P.depth`) together with
`subtreeWaitInv_push`, without `TreeMemRep`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (seeds : (canonicalSchedule h).SeedAssignment),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let buf := canonicalItemBuf h w 0
      let S := Set.Ico 0 (0 + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
      4 ≤ P.depth ∧
      ∀ (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth),
        ∃ (s : Memory.State) (x : Fin P.paddedUniv),
          let cost := 282 + (idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap)
          ∀ lvl0' ≤ P.depth, ∃ wl',
            let arg' : Pass1OverflowArgs :=
              ⟨stepWaitCtxOf tl, buf, P.idBits lvl0' / 4, lvl0', j, 0, 0, readItemTuple buf s.mem 0⟩
            Pass1InnerOverflowPre w arg' s ∧
            Memory.FramedTriple w s (pass1InnerOverflowProg arg') cost S
              (Pass1InnerOverflowPost h w 0 lvl0' j 0 0 h2j hj seeds x wl' s) := by
  obtain ⟨L, h, seeds, hd4, hwm, hmk⟩ := exists_overflow_witness
  refine ⟨L, h, seeds, hd4, fun j h2j hj => ?_⟩
  obtain ⟨s, x, hfr, hwf, hsd, hxn, ht, hcap, hrow0⟩ := hmk j j h2j hj le_rfl
  have hb0 : subtreeBase (canonicalSchedule h) j 0 j = 0 := Nat.zero_mul _
  have hc_pos : 0 < subtreeCount (canonicalSchedule h) j j := Nat.two_pow_pos _
  obtain ⟨_, hwl0, hwi0⟩ := hrow0 (fun _ => Finset.univ) 0 hc_pos
  obtain ⟨hlen0, hfr0, -⟩ := subtreeWaitInv_push (xk := fun _ : Fin 1 => x) Nat.one_pos
    (Finset.mem_univ _) (fun a _ a' _ _ => Subsingleton.elim a a') hcap hwi0
  exact ⟨s, x, fun lvl0' hl' => ⟨_, pass1InnerOverflow_seeds_spec (w := 2 * L) (lvl0 := lvl0')
    (extCur := 0) (k := 0) le_rfl hfr hwf hsd h2j hj hl' hwm x
    ((show subtreeBase (canonicalSchedule h) j 0 j + 0 = (seeds.nodeAt j hj x).val from
      hb0.trans hxn.symm) ▸ hwl0)
    hlen0 hfr0 (fun _ => Nat.two_pow_pos _) ht⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
