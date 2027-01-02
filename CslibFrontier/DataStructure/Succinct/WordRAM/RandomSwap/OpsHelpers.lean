/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.RealizeLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Succinct.RandomSwap.Resize
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.FinCases

/-!
# Helper Lemmas for Word-RAM Random-Swap Split-Tape Execution

Internal supporting definitions and pure lemmas for Word-RAM split-tape random-swap execution
(#5349), covering the register helper `origSlotProg`, argument bundles (`RmwBitsArgs`,
`SwapStageArgs`, `TapeLensArgs`), `StoreTriple`/`Store.peak` composition lemmas,
and `SplitTape` history, cost, and peak-bit identities for
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). Low-bit masks and `Store.satSubProg` reuse
`CslibFrontier/DataStructure/WordRAM/AddressSpace/Realize.lean` and
`CslibFrontier/DataStructure/WordRAM/AddressSpace/RealizeLoop.lean`. All definitions and results
are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.OrigSlotArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encOrigSlotArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.origSlotProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwOpArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encRmwOpArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwBitsArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encRmwBitsArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapStageArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encSwapStageArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.TapeLensArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encTapeLensArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.rmwBitsProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwBitsPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.repeatOpProg`: internal argument bundles
  and pure/generic helper programs for split-tape execution and `RandomSwap.OpsResize`.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_origSlot`: zero-work exact-basis
  realization of `origSlotProg`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.rmwBitsProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.rmwBitsProg_peak_le`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_rmwBits`: `StoreTriple` simulation,
  per-port peak-frontier bound, and zero-work realization for `rmwBitsProg`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.repeatOpProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.repeatOpProg_peak_le`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_repeatOp`: `StoreTriple` simulation,
  indexed peak-frontier bound, and zero-work realization for `repeatOpProg`.

## Implementation notes

Supporting simplifications and `SplitTape` recurrence lemmas:
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.origSlotProg_eq`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.splitCall_totalCost`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peakBits_allocWord_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peakBits_allocBit_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.splitBind_cost_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.splitProg_bind_storeTriple`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.splitCall_bind`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.splitCall_bind_unit`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.swapInfo_short_iff`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.swapInfo_ite_slot_eq`, and
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.slowResize_ite_masks_eq`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)
open Cslib.DataStructure.Succinct (SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed origSlotFrom isShort step_allocWord_totalBits step_allocBit_totalBits)

universe u

/-- Five-word argument bundle for `origSlotProg`. -/
structure OrigSlotArgs where
  /-- Pre-resize word-tape length `lw₀`. -/
  lw0 : ℕ
  /-- Saved word at index `lw₀ - 1`. -/
  wPrev : ℕ
  /-- Unswapped slot `lw₀`. -/
  lo : ℕ
  /-- Unswapped slot `lw₀ + 1`. -/
  hi : ℕ
  /-- Target slot index. -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `OrigSlotArgs`. -/
word_enc_structure encOrigSlotArgs : OrigSlotArgs where
  lw0 : wordWords, wPrev : wordWords, lo : wordWords, hi : wordWords, idx : wordWords

instance : WordEncoding OrigSlotArgs := ⟨5, encOrigSlotArgs⟩

/-- Pure register program computing `origSlotFrom`. -/
def origSlotProg {ι : Type u} {σ : AddressSpaceSig ι} (a : OrigSlotArgs) :
    Store.Prog σ ℕ :=
  if a.idx < a.lw0 then
    if a.idx + 1 = a.lw0 then pure a.wPrev else pure 0
  else if a.idx = a.lw0 then
    pure a.lo
  else if a.lw0 + 1 = a.idx then
    pure a.hi
  else
    pure 0

/-- `origSlotProg` evaluates to `pure (origSlotFrom ...)`. -/
theorem origSlotProg_eq {ι : Type u} {σ : AddressSpaceSig ι} (a : OrigSlotArgs) :
    origSlotProg (σ := σ) a = pure (origSlotFrom a.lw0 a.wPrev ⟨a.lo, a.hi⟩ a.idx) := by
  simp only [origSlotProg, origSlotFrom]
  split_ifs <;> first
    | rfl
    | exact False.elim (by omega)

private def wOrigLw0 : Wire (fun a : OrigSlotArgs => a.lw0) :=
  { ix := fun _ => ⟨0, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

private def wOrigIdx : Wire (fun a : OrigSlotArgs => a.idx) :=
  { ix := fun _ => ⟨4, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

/-- Zero-work exact-basis realization of `origSlotProg`. -/
theorem realizes_origSlot {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact origSlotProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.lt_of_le_of_lt (by omega) (wOrigLw0.encode_word d ▸ hwords (wOrigLw0.ix 0))
    | exact Nat.lt_of_le_of_lt (by omega) (wOrigIdx.encode_word d ▸ hwords (wOrigIdx.ix 0))

/-- Four-word argument bundle for `rmwBitsProg`. -/
structure RmwBitsArgs where
  /-- Starting bit-tape offset. -/
  off : ℕ
  /-- Number of bits to read-modify-write. -/
  len : ℕ
  /-- Bitmask over the `len`-bit slice. -/
  mask : ℕ
  /-- Replacement bits over the `len`-bit slice. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful four-word encoding of `RmwBitsArgs`. -/
word_enc_structure encRmwBitsArgs : RmwBitsArgs where
  off : wordWords, len : wordWords, mask : wordWords, val : wordWords

instance : WordEncoding RmwBitsArgs := ⟨4, encRmwBitsArgs⟩

/-- Eight-word argument bundle for `unswapProg` and `reswapProg`. -/
structure SwapStageArgs where
  /-- Cell bit width `wCell`. -/
  wCell : ℕ
  /-- Logical bit length `M`. -/
  bitLen : ℕ
  /-- Precomputed `SwapInfo` at `bitLen`. -/
  info : SwapInfo
  deriving DecidableEq

/-- Faithful eight-word encoding of `SwapStageArgs`. -/
word_enc_structure encSwapStageArgs : SwapStageArgs where
  wCell : wordWords, bitLen : wordWords, info : encSwapInfo

instance : WordEncoding SwapStageArgs := ⟨8, encSwapStageArgs⟩

/-- Four-word argument bundle for `resizeTapesProg`. -/
structure TapeLensArgs where
  /-- Pre-resize word-tape length. -/
  lw0 : ℕ
  /-- Pre-resize extra-bit tape length. -/
  lb0 : ℕ
  /-- Post-resize word-tape length. -/
  lw1 : ℕ
  /-- Post-resize extra-bit tape length. -/
  lb1 : ℕ
  deriving DecidableEq

/-- Faithful four-word encoding of `TapeLensArgs`. -/
word_enc_structure encTapeLensArgs : TapeLensArgs where
  lw0 : wordWords, lb0 : wordWords, lw1 : wordWords, lb1 : wordWords

instance : WordEncoding TapeLensArgs := ⟨4, encTapeLensArgs⟩

/-- Total cost of a single `SplitTape.call o` equals `opCost e o`. -/
theorem splitCall_totalCost {wCell : ℕ}
    (opCost : SplitTape.State wCell → SplitOp → ℕ) (e : SplitTape.State wCell) (o : SplitOp) :
    (SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call o)) =
      opCost e o := by
  change (SplitTape.spec wCell).totalCost opCost e [o] = opCost e o
  simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, Nat.add_zero]

/-- Extract `e.totalBits + wCell ≤ maxTotal` from a `peakBits` bound on `.allocWord >>= k`. -/
theorem peakBits_allocWord_le {wCell maxTotal : ℕ} {α : Type} {e : SplitTape.State wCell}
    {k : Unit → SplitTape.Prog α}
    (hpk : SplitTape.peakBits wCell (SplitTape.call .allocWord >>= k) e ≤ maxTotal) :
    e.totalBits + wCell ≤ maxTotal := by
  rw [SplitTape.peakBits_bind, SplitTape.peakBits_call, step_allocWord_totalBits] at hpk
  exact (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hpk)

/-- Extract `e.totalBits + 1 ≤ maxTotal` from a `peakBits` bound on `.allocBit >>= k`. -/
theorem peakBits_allocBit_le {wCell maxTotal : ℕ} {α : Type} {e : SplitTape.State wCell}
    {k : Unit → SplitTape.Prog α} (hv : SplitTape.valid wCell e .allocBit)
    (hpk : SplitTape.peakBits wCell (SplitTape.call .allocBit >>= k) e ≤ maxTotal) :
    e.totalBits + 1 ≤ maxTotal := by
  rw [SplitTape.peakBits_bind, SplitTape.peakBits_call, step_allocBit_totalBits e hv] at hpk
  exact (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hpk)

/-- Cost additivity inequality for sequential `SplitTape.Prog` bind. -/
theorem splitBind_cost_le {wCell : ℕ} {α β : Type}
    (opCost : SplitTape.State wCell → SplitOp → ℕ) (e : SplitTape.State wCell)
    (p : SplitTape.Prog α) (q : α → SplitTape.Prog β) :
    (SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p) +
      (SplitTape.spec wCell).totalCost opCost ((SplitTape.spec wCell).clientState e p)
        ((SplitTape.spec wCell).clientHistory ((SplitTape.spec wCell).clientState e p)
          (q ((SplitTape.spec wCell).clientResult e p))) ≤
      (SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (p >>= q)) := by
  rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append,
    StateTransitionSpec.run_runClient]

/-- Sequential bind helper pairing `Store.Prog` with `SplitTape.Prog`. -/
theorem splitProg_bind_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α β : Type} {w wCell : ℕ} {s : AddressSpaceStore ι} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {p : Store.Prog σ α} {q : α → Store.Prog σ β}
    {ps : SplitTape.Prog α} {qs : α → SplitTape.Prog β}
    (hp : StoreTriple w s p
      ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e ps)) F
      fun r s' => r = (SplitTape.spec wCell).clientResult e ps ∧
        Rep ((SplitTape.spec wCell).clientState e ps) s')
    (hq : ∀ s', Rep ((SplitTape.spec wCell).clientState e ps) s' →
      StoreTriple w s' (q ((SplitTape.spec wCell).clientResult e ps))
        ((SplitTape.spec wCell).totalCost opCost ((SplitTape.spec wCell).clientState e ps)
          ((SplitTape.spec wCell).clientHistory ((SplitTape.spec wCell).clientState e ps)
            (qs ((SplitTape.spec wCell).clientResult e ps)))) F
        fun r s'' => r = (SplitTape.spec wCell).clientResult
          ((SplitTape.spec wCell).clientState e ps)
          (qs ((SplitTape.spec wCell).clientResult e ps)) ∧
          Rep ((SplitTape.spec wCell).clientState ((SplitTape.spec wCell).clientState e ps)
            (qs ((SplitTape.spec wCell).clientResult e ps))) s'') :
    StoreTriple w s (p >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (ps >>= qs))) F
      fun r s'' => r = (SplitTape.spec wCell).clientResult e (ps >>= qs) ∧
        Rep ((SplitTape.spec wCell).clientState e (ps >>= qs)) s'' := by
  refine Store.storeTriple_bind_same hp (fun r s' hr => ?_) (splitBind_cost_le opCost _ _ _)
  rw [hr.1]
  have h1 := hq s' hr.2
  simpa only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind] using h1

/-- Compose a single `SplitTape.call o` `StoreTriple` with a continuation `q`. -/
theorem splitCall_bind {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} {w wCell : ℕ} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {o : SplitOp}
    {p : Store.Prog σ o.Result} {q : o.Result → Store.Prog σ α}
    {qs : o.Result → SplitTape.Prog Unit}
    (hp : StoreTriple (σ := σ) w s p (opCost e o) F fun r s' =>
      r = (SplitTape.step wCell e o).2 ∧ Rep (SplitTape.step wCell e o).1 s')
    (hq : ∀ s', Rep (SplitTape.step wCell e o).1 s' →
      StoreTriple (σ := σ) w s' (q (SplitTape.step wCell e o).2)
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e o).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e o).1
            (qs (SplitTape.step wCell e o).2)))
        F fun _ s'' =>
          Rep ((SplitTape.spec wCell).clientState (SplitTape.step wCell e o).1
            (qs (SplitTape.step wCell e o).2)) s'') :
    StoreTriple (σ := σ) w s (p >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call o >>= qs)))
      F fun _ s'' =>
        Rep ((SplitTape.spec wCell).clientState e (SplitTape.call o >>= qs)) s'' := by
  rw [← splitCall_totalCost opCost] at hp
  refine Store.storeTriple_bind_same hp (fun r s' hr => ?_)
    (splitBind_cost_le opCost e (SplitTape.call o) qs)
  rw [hr.1]
  refine (hq s' hr.2).mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ hs'' => ?_
  have hcs : (SplitTape.spec wCell).clientState e (SplitTape.call o) =
      (SplitTape.step wCell e o).1 := rfl
  have hcr : (SplitTape.spec wCell).clientResult e (SplitTape.call o) =
      (SplitTape.step wCell e o).2 := rfl
  rw [StateTransitionSpec.clientState_bind, hcs, hcr]
  exact hs''

/-- Specialized `splitCall_bind` for `Unit`-returning `Store.Prog` calls. -/
theorem splitCall_bind_unit {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} {w wCell : ℕ} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {o : SplitOp}
    {p : Store.Prog σ Unit} {q : Store.Prog σ α} {qs : SplitTape.Prog Unit}
    (hp : StoreTriple (σ := σ) w s p (opCost e o) F fun _ s' =>
      Rep (SplitTape.step wCell e o).1 s')
    (hq : ∀ s', Rep (SplitTape.step wCell e o).1 s' →
      StoreTriple (σ := σ) w s' q
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e o).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e o).1 qs))
        F fun _ s'' =>
          Rep ((SplitTape.spec wCell).clientState (SplitTape.step wCell e o).1 qs) s'') :
    StoreTriple (σ := σ) w s (p >>= fun _ => q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call o >>= fun _ => qs)))
      F fun _ s'' =>
        Rep ((SplitTape.spec wCell).clientState e (SplitTape.call o >>= fun _ => qs)) s'' := by
  rw [← splitCall_totalCost opCost] at hp
  refine Store.storeTriple_bind_same hp (fun _ s' hr => ?_)
    (splitBind_cost_le opCost e (SplitTape.call o) (fun _ => qs))
  have hcs : (SplitTape.spec wCell).clientState e (SplitTape.call o) =
      (SplitTape.step wCell e o).1 := rfl
  simpa only [StateTransitionSpec.clientState_bind, hcs] using hq s' hr

/-- Equivalence between `info.shortFlag = 1` and `isShort wCell sd M = true`. -/
theorem swapInfo_short_iff {wCell K M : ℕ} {info : SwapInfo} {sd : Seed wCell K}
    (hi : info = SwapInfo.ofSeed wCell sd M) :
    info.shortFlag = 1 ↔ isShort wCell sd M = true := by
  rw [hi]
  dsimp only [SwapInfo.ofSeed]
  cases h : isShort wCell sd M <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_ne_one, Bool.false_eq_true]

/-- Simplify `if info.shortFlag = 1 then info.slot2 else info.slot1` to seed slots. -/
theorem swapInfo_ite_slot_eq {wCell K M : ℕ} {info : SwapInfo} {sd : Seed wCell K}
    (hi : info = SwapInfo.ofSeed wCell sd M) :
    (if info.shortFlag = 1 then info.slot2 else info.slot1) =
      if isShort wCell sd M then sd.slot2 (M / wCell) else sd.slot1 (M / wCell) := by
  by_cases hsh : isShort wCell sd M = true
  · rw [ite_eq_left hsh, ite_eq_left ((swapInfo_short_iff hi).mpr hsh), hi]
    rfl
  · rw [ite_eq_right hsh, ite_eq_right (fun h => hsh ((swapInfo_short_iff hi).mp h)), hi]
    rfl

private theorem slowResize_masks_eq {wCell K M' : ℕ} (hw1 : 1 ≤ wCell) (sd : Seed wCell K) :
    let lw := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M'
    let full := 2 ^ wCell - 1
    let lo1 := 2 ^ (M' % wCell) - 1
    2 ^ slotWidth wCell M' lw - 1 = (if isShort wCell sd M' then full else lo1) ∧
      2 ^ slotWidth wCell M' (lw + 1) - 1 = (if isShort wCell sd M' then lo1 else 0) := by
  intro lw full lo1
  by_cases hsh : isShort wCell sd M' = true
  · have h : sd.lrVal < M' / wCell ∧ M' % wCell ≤ sd.a.val := of_decide_eq_true hsh
    have hpos : 1 ≤ M' / wCell := by omega
    have hlw : lw = M' / wCell - 1 := by
      dsimp only [lw, Cslib.DataStructure.Succinct.RandomSwap.wordLen]
      rw [ite_eq_left hsh]
    have hlt : lw < M' / wCell := by omega
    have heq : lw + 1 = M' / wCell := by omega
    rw [ite_eq_left hsh, ite_eq_left hsh, slotWidth_of_lt hlt, heq, slotWidth_of_eq hw1]
    exact ⟨rfl, rfl⟩
  · have hlw : lw = M' / wCell := by
      dsimp only [lw, Cslib.DataStructure.Succinct.RandomSwap.wordLen]
      rw [ite_eq_right hsh]
    have hgt : M' / wCell < lw + 1 := by omega
    rw [ite_eq_right hsh, ite_eq_right hsh, slotWidth_of_gt hgt, hlw, slotWidth_of_eq hw1,
      Nat.pow_zero, Nat.sub_self]
    exact ⟨rfl, rfl⟩

/-- Simplify the slow-path `shortFlag` masks directly to `slotWidth` masks. -/
theorem slowResize_ite_masks_eq {wCell K M' : ℕ} {info : SwapInfo} (hw1 : 1 ≤ wCell)
    (sd : Seed wCell K) (hi : info = SwapInfo.ofSeed wCell sd M') :
    let lw := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M'
    (if info.shortFlag = 1 then 2 ^ wCell - 1 else 2 ^ (M' % wCell) - 1) =
        2 ^ slotWidth wCell M' lw - 1 ∧
      (if info.shortFlag = 1 then 2 ^ (M' % wCell) - 1 else 0) =
        2 ^ slotWidth wCell M' (lw + 1) - 1 := by
  obtain ⟨hm0, hm1⟩ := slowResize_masks_eq hw1 sd
  by_cases hsh : isShort wCell sd M' = true
  · refine ⟨?_, ?_⟩
    · rw [hm0]
      simp only [ite_eq_left hsh, ite_eq_left ((swapInfo_short_iff hi).mpr hsh)]
    · rw [hm1]
      simp only [ite_eq_left hsh, ite_eq_left ((swapInfo_short_iff hi).mpr hsh)]
  · refine ⟨?_, ?_⟩
    · rw [hm0]
      simp only [ite_eq_right hsh, ite_eq_right (fun h => hsh ((swapInfo_short_iff hi).mp h))]
    · rw [hm1]
      simp only [ite_eq_right hsh, ite_eq_right (fun h => hsh ((swapInfo_short_iff hi).mp h))]

private theorem rmwBits_history_succ {wCell : ℕ} (e : SplitTape.State wCell) (off n m v : ℕ) :
    (SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits off (n + 1) m v) =
      (SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits off n m v) ++
        [.rmwBit (off + n) ((m >>> n) &&& 1) ((v >>> n) &&& 1)] := by
  induction n generalizing e off m v with
  | zero => rfl
  | succ n ih =>
    have hrm : SplitTape.rmwBits off (n + 1 + 1) m v =
        (do
          let b ← SplitTape.call (.rmwBit off (m &&& 1) (v &&& 1))
          let rest ← SplitTape.rmwBits (off + 1) (n + 1) (m >>> 1) (v >>> 1)
          pure (b ||| (rest <<< 1))) := rfl
    have hr1 : SplitTape.rmwBits off (n + 1) m v =
        (do
          let b ← SplitTape.call (.rmwBit off (m &&& 1) (v &&& 1))
          let rest ← SplitTape.rmwBits (off + 1) n (m >>> 1) (v >>> 1)
          pure (b ||| (rest <<< 1))) := rfl
    conv_lhs => rw [hrm]
    conv_rhs => rw [hr1]
    simp only [client_simps, List.append_nil]
    rw [ih _ (off + 1) (m >>> 1) (v >>> 1), List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n,
      ← Nat.shiftRight_add, ← Nat.shiftRight_add]
    have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [h1n]

private theorem rmwBits_valid_lt {wCell : ℕ} {e : SplitTape.State wCell} {off n m v : ℕ}
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits off n m v)))
    (hn : 1 ≤ n) : off + n ≤ e.bitLen := by
  induction n generalizing e off m v with
  | zero => omega
  | succ n ih =>
    simp only [SplitTape.rmwBits, client_simps] at hv
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact Nat.succ_le_of_lt hv.1.1.1
    · have hle := ih hv.2.1 hn'
      have hbl : ((SplitTape.spec wCell).clientState e
          (SplitTape.call (.rmwBit off (m &&& 1) (v &&& 1)))).bitLen = e.bitLen :=
        congrArg (fun t => t.frontier)
          (SplitTape.step_rmwBit_bits e (m &&& 1) (v &&& 1) hv.1.1.1)
      rw [hbl] at hle
      omega

private theorem rmwBits_step_eq {wCell : ℕ} (e : SplitTape.State wCell) (off k m v : ℕ) :
    let ek := (SplitTape.spec wCell).clientState e (SplitTape.rmwBits off k m v)
    let op := SplitOp.rmwBit (off + k) ((m >>> k) &&& 1) ((v >>> k) &&& 1)
    (SplitTape.spec wCell).clientState e (SplitTape.rmwBits off (k + 1) m v) =
      (SplitTape.step wCell ek op).1 ∧
    ∀ opCost,
      (SplitTape.spec wCell).totalCost opCost e
          ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits off (k + 1) m v)) =
        (SplitTape.spec wCell).totalCost opCost e
          ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits off k m v)) +
          opCost ek op := by
  intro ek op
  refine ⟨?_, fun opCost => ?_⟩
  · dsimp only [ek]
    rw [← StateTransitionSpec.run_runClient, rmwBits_history_succ,
      StateTransitionSpec.run_append, StateTransitionSpec.run_runClient]
    rfl
  · rw [rmwBits_history_succ, StateTransitionSpec.totalCost_append,
      StateTransitionSpec.run_runClient]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, Nat.add_zero]
    rfl

private theorem rmwBits_result_succ {wCell : ℕ} (e : SplitTape.State wCell) (off k m v : ℕ) :
    let ek := (SplitTape.spec wCell).clientState e (SplitTape.rmwBits off k m v)
    let op := SplitOp.rmwBit (off + k) ((m >>> k) &&& 1) ((v >>> k) &&& 1)
    (SplitTape.spec wCell).clientResult e (SplitTape.rmwBits off (k + 1) m v) =
      ((SplitTape.spec wCell).clientResult e (SplitTape.rmwBits off k m v)) |||
        ((SplitTape.step wCell ek op).2 <<< k) := by
  intro ek op
  rw [SplitTape.rmwBits_result, SplitTape.rmwBits_result]
  have hb : (SplitTape.step wCell ek op).2 = (e.extraBit (off + k)).toNat := by
    by_cases hk : off + k < e.bitLen
    · have hst := (SplitTape.rmwBits_state e off k m v (by omega)).2.2 (off + k)
      rw [ite_eq_right (by omega)] at hst
      change (ek.store .bits).mem (off + k) = _
      rw [← ek.toNat_extraBit (off + k), hst]
    · have hbl : ek.bitLen = e.bitLen := (SplitTape.rmwBits_lens e off k m v).2
      have h0 : (ek.store .bits).mem (off + k) = 0 :=
        (ek.bounded .bits).zero_above (by
          change ek.bitLen ≤ off + k
          rw [hbl]
          exact Nat.le_of_not_lt hk)
      have h1 : e.extraBit (off + k) = false := by
        dsimp only [SplitTape.State.extraBit]
        rw [(e.bounded .bits).zero_above (Nat.le_of_not_lt hk)]
        decide
      rw [h1, Bool.toNat_false]
      exact h0
  rw [hb]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hnk : ¬ k ≤ i := Nat.not_le_of_gt hik
    rw [Nat.testBit_ofBits_lt _ _ (Nat.lt_succ_of_lt hik), Nat.testBit_ofBits_lt _ _ hik,
      decide_eq_false hnk, Bool.false_and, Bool.or_false]
  · by_cases heq : i = k
    · subst heq
      rw [Nat.testBit_ofBits_lt _ _ (Nat.lt_succ_self i),
        Nat.testBit_ofBits_ge _ _ le_rfl, decide_eq_true le_rfl, Nat.sub_self,
        Bool.true_and, Bool.false_or, Nat.testBit_zero]
      cases e.extraBit (off + i) <;> rfl
    · have hgt : k < i := by omega
      have hsub : 1 ≤ i - k := by omega
      have hbt : (e.extraBit (off + k)).toNat < 2 := by
        cases e.extraBit (off + k) <;> decide
      have hlt2 : (e.extraBit (off + k)).toNat < 2 ^ (i - k) :=
        hbt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hsub)
      rw [Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_ofBits_ge _ _ (by omega),
        Nat.testBit_lt_two_pow hlt2, Bool.and_false, Bool.false_or]

private theorem repeatProg_history_succ {wCell : ℕ} (e : SplitTape.State wCell)
    (p : SplitTape.Prog Unit) (k : ℕ) :
    (SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg p (k + 1)) =
      (SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg p k) ++
        (SplitTape.spec wCell).clientHistory
          ((SplitTape.spec wCell).clientState e (SplitTape.repeatProg p k)) p := by
  induction k generalizing e with
  | zero =>
    simp only [SplitTape.repeatProg, client_simps, List.append_nil]
    rfl
  | succ k ih =>
    have hp1 : SplitTape.repeatProg p (k + 1 + 1) = (do
        p
        SplitTape.repeatProg p (k + 1)) := rfl
    have hp0 : SplitTape.repeatProg p (k + 1) = (do
        p
        SplitTape.repeatProg p k) := rfl
    conv_lhs => rw [hp1]
    conv_rhs => rw [hp0]
    simp only [client_simps]
    rw [ih ((SplitTape.spec wCell).clientState e p), List.append_assoc]

private theorem repeatProg_state_succ {wCell : ℕ} (e : SplitTape.State wCell)
    (p : SplitTape.Prog Unit) (k : ℕ) :
    (SplitTape.spec wCell).clientState e (SplitTape.repeatProg p (k + 1)) =
      (SplitTape.spec wCell).clientState
        ((SplitTape.spec wCell).clientState e (SplitTape.repeatProg p k)) p := by
  rw [← StateTransitionSpec.run_runClient, repeatProg_history_succ,
    StateTransitionSpec.run_append, StateTransitionSpec.run_runClient,
    StateTransitionSpec.run_runClient]

private theorem repeatProg_valid_prefix {wCell : ℕ} {e : SplitTape.State wCell}
    {p : SplitTape.Prog Unit} {n : ℕ}
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg p n))) :
    ∀ k < n,
      (SplitTape.spec wCell).ValidHistory
        ((SplitTape.spec wCell).clientState e (SplitTape.repeatProg p k))
        ((SplitTape.spec wCell).clientHistory
          ((SplitTape.spec wCell).clientState e (SplitTape.repeatProg p k)) p) := by
  induction n generalizing e with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    simp only [SplitTape.repeatProg, client_simps] at hv
    cases k with
    | zero => exact hv.1
    | succ k =>
      have hp0 : SplitTape.repeatProg p (k + 1) = (p >>= fun _ => SplitTape.repeatProg p k) := rfl
      rw [hp0, StateTransitionSpec.clientState_bind]
      exact ih hv.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem repeatProg_peakBits_le {wCell : ℕ} (e : SplitTape.State wCell)
    (p : SplitTape.Prog Unit) {k n : ℕ} (hk : k < n) :
    SplitTape.peakBits wCell p ((SplitTape.spec wCell).clientState e (SplitTape.repeatProg p k)) ≤
      SplitTape.peakBits wCell (SplitTape.repeatProg p n) e := by
  induction n generalizing e k with
  | zero => omega
  | succ n ih =>
    have hp0 : SplitTape.repeatProg p (n + 1) = (p >>= fun _ => SplitTape.repeatProg p n) := rfl
    rw [hp0, SplitTape.peakBits_bind]
    cases k with
    | zero => exact Nat.le_max_left _ _
    | succ k =>
      have hpk : SplitTape.repeatProg p (k + 1) = (p >>= fun _ => SplitTape.repeatProg p k) := rfl
      rw [hpk, StateTransitionSpec.clientState_bind]
      exact (ih _ (Nat.lt_of_succ_lt_succ hk)).trans (Nat.le_max_right _ _)

/-- Three-word `(idx, mask, val)` argument bundle for internal split-tape RMW calls. -/
structure RmwOpArgs where
  /-- Cell index on the word or bit tape. -/
  idx : ℕ
  /-- Bitmask selecting which bits to overwrite. -/
  mask : ℕ
  /-- Replacement bits. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful three-word encoding of `RmwOpArgs`. -/
word_enc_structure encRmwOpArgs : RmwOpArgs where
  idx : wordWords, mask : wordWords, val : wordWords

instance : WordEncoding RmwOpArgs := ⟨3, encRmwOpArgs⟩

private def rmwBitsBodyProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ) : ((RmwBitsArgs × Ctx) × ℕ) × ℕ → Store.Prog σ ℕ
  | (((a, ctx), i), acc) => do
    let mb ← pure ((a.mask >>> i) &&& 1)
    let vb ← pure ((a.val >>> i) &&& 1)
    let b ← rmwBit (ctx, ⟨a.off + i, mb, vb⟩)
    pure (acc ||| ((b &&& 1) <<< i))

/-- Execute `SplitTape.rmwBits` over any `rmwBit` primitive. -/
def rmwBitsProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ) : RmwBitsArgs × Ctx → Store.Prog σ ℕ
  | (a, ctx) => Store.forRangeFold (rmwBitsBodyProg rmwBit) (a, ctx) a.len 0

/-- Exact-basis precondition for `rmwBitsProg`. -/
@[expose] def RmwBitsPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ)
    (safeBit : ℕ → Ctx × RmwOpArgs → AddressSpaceStore ι → Prop)
    (w : ℕ) (x : RmwBitsArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (wCell : ℕ) (F : StoreFootprint ι) (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) (e : SplitTape.State wCell),
    1 ≤ w ∧ x.1.len ≤ w ∧ x.1.off + x.1.len ≤ 2 ^ w ∧
      (∀ e' s' p m v, Rep e' s' → SplitTape.valid wCell e' (.rmwBit p m v) →
        safeBit w (x.2, ⟨p, m, v⟩) s' ∧
          StoreTriple (σ := σ) w s' (rmwBit (x.2, ⟨p, m, v⟩)) (opCost e' (.rmwBit p m v)) F
            fun r s'' => r = (SplitTape.step wCell e' (.rmwBit p m v)).2 ∧
              Rep (SplitTape.step wCell e' (.rmwBit p m v)).1 s'') ∧
      Rep e s ∧
      (SplitTape.spec wCell).ValidHistory e
        ((SplitTape.spec wCell).clientHistory e
          (SplitTape.rmwBits x.1.off x.1.len x.1.mask x.1.val))

private theorem rmwBitsProg_storeTriple_core {ι : Type u} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {Ctx : Type}
    {rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ}
    {safeBit : ℕ → Ctx × RmwOpArgs → AddressSpaceStore ι → Prop}
    {w wCell : ℕ} {a : RmwBitsArgs} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (bodySafe : ℕ → ((RmwBitsArgs × Ctx) × ℕ) × ℕ → AddressSpaceStore ι → Prop)
    (hrmw : ∀ e' s' p m v, Rep e' s' → SplitTape.valid wCell e' (.rmwBit p m v) →
      safeBit w (ctx, ⟨p, m, v⟩) s' ∧
        StoreTriple (σ := σ) w s' (rmwBit (ctx, ⟨p, m, v⟩)) (opCost e' (.rmwBit p m v)) F
          fun r s'' => r = (SplitTape.step wCell e' (.rmwBit p m v)).2 ∧
            Rep (SplitTape.step wCell e' (.rmwBit p m v)).1 s'')
    (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits a.off a.len a.mask a.val)))
    (hsafe : ∀ k < a.len, ∀ acc s',
      let ek := (SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off k a.mask a.val)
      Rep ek s' →
      safeBit w (ctx, ⟨a.off + k, (a.mask >>> k) &&& 1, (a.val >>> k) &&& 1⟩) s' →
      bodySafe w (((a, ctx), k), acc) s') :
    let p := SplitTape.rmwBits a.off a.len a.mask a.val
    Store.forRangeFoldSafe (rmwBitsBodyProg rmwBit) bodySafe w (a, ctx) a.len 0 s ∧
      StoreTriple (σ := σ) w s (rmwBitsProg rmwBit (a, ctx))
        ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p))
        F fun r s' =>
          r = (SplitTape.spec wCell).clientResult e p ∧
            Rep ((SplitTape.spec wCell).clientState e p) s' := by
  let ek : ℕ → SplitTape.State wCell := fun k =>
    (SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off k a.mask a.val)
  let op : ℕ → SplitOp := fun k =>
    .rmwBit (a.off + k) ((a.mask >>> k) &&& 1) ((a.val >>> k) &&& 1)
  have hsum := Store.forRangeFold_storeTriple_sum (body := rmwBitsBodyProg rmwBit)
    (bodySafe := bodySafe) (w := w) (n := a.len) (F := F) (env := (a, ctx)) (init := 0)
    (s₀ := s) (stepCost := fun k => opCost (ek k) (op k))
    (inv := fun k acc t =>
      acc = (SplitTape.spec wCell).clientResult e (SplitTape.rmwBits a.off k a.mask a.val) ∧
        Rep (ek k) t)
    ⟨rfl, hrep⟩
    (fun k hk acc t ⟨hacc, hrt⟩ _ => by
      have hle := rmwBits_valid_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
      have hbl : (ek k).bitLen = e.bitLen := (SplitTape.rmwBits_lens e a.off k _ _).2
      have hvalk : SplitTape.valid wCell (ek k) (op k) :=
        ⟨hbl.symm ▸ by omega, Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2 ^ 1),
          Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2 ^ 1)⟩
      obtain ⟨hsb, htr⟩ := hrmw (ek k) t _ _ _ hrt hvalk
      refine ⟨hsafe k hk acc t hrt hsb, ?_⟩
      dsimp only [rmwBitsBodyProg]
      rw [pure_bind, pure_bind]
      refine Store.storeTriple_bind_same htr (fun b s₃ ⟨hb, hr3⟩ => .pure ⟨?_, ?_⟩)
        (Nat.add_zero _).le
      · have hlt2 : b < 2 := hb ▸ (ek k).bits_mem_lt_two _
        have hand : b &&& 1 = b := by
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
        rw [hacc, hand, hb, rmwBits_result_succ]
      · dsimp only [ek]
        rwa [(rmwBits_step_eq e a.off k a.mask a.val).1])
    (fun acc t h _ => h)
  have hcost_eq : (∑ k ∈ Finset.range a.len, opCost (ek k) (op k)) =
      (SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits a.off a.len a.mask a.val)) := by
    clear hsum
    induction a.len with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, (rmwBits_step_eq e a.off n a.mask a.val).2]
  refine ⟨hsum.1, ?_⟩
  rw [hcost_eq] at hsum
  exact hsum.2

/-- `StoreTriple` simulation for `rmwBitsProg`. -/
theorem rmwBitsProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ}
    {w wCell : ℕ} {a : RmwBitsArgs} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hrmw : ∀ e' s' p m v, Rep e' s' → SplitTape.valid wCell e' (.rmwBit p m v) →
      StoreTriple (σ := σ) w s' (rmwBit (ctx, ⟨p, m, v⟩)) (opCost e' (.rmwBit p m v)) F
        fun r s'' => r = (SplitTape.step wCell e' (.rmwBit p m v)).2 ∧
          Rep (SplitTape.step wCell e' (.rmwBit p m v)).1 s'')
    (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e
        (SplitTape.rmwBits a.off a.len a.mask a.val))) :
    let p := SplitTape.rmwBits a.off a.len a.mask a.val
    StoreTriple (σ := σ) w s (rmwBitsProg rmwBit (a, ctx))
      ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p))
      F fun r s' =>
        r = (SplitTape.spec wCell).clientResult e p ∧
          Rep ((SplitTape.spec wCell).clientState e p) s' :=
  (rmwBitsProg_storeTriple_core (safeBit := fun _ _ _ => True) (fun _ _ _ => True)
    (fun e' s' p m v hrt hv' => ⟨trivial, hrmw e' s' p m v hrt hv'⟩) hrep hv
    fun _ _ _ _ _ _ => trivial).2

/-- Per-port peak-frontier bound for `rmwBitsProg`. -/
theorem rmwBitsProg_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ}
    {wCell bound : ℕ} {a : RmwBitsArgs} {ctx : Ctx}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {q : ι}
    (hfr : ∀ e' s', Rep e' s' → e'.wordLen = e.wordLen → e'.bitLen = e.bitLen →
      (s' q).frontier ≤ bound)
    (hbit : ∀ e' s' p m v, Rep e' s' → e'.wordLen = e.wordLen → e'.bitLen = e.bitLen →
      SplitTape.valid wCell e' (.rmwBit p m v) →
      Store.peak (rmwBit (ctx, ⟨p, m, v⟩)) s' q ≤ bound ∧
        Rep (SplitTape.step wCell e' (.rmwBit p m v)).1
          ((Store.spec σ 0).clientState s' (rmwBit (ctx, ⟨p, m, v⟩))))
    (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e
        (SplitTape.rmwBits a.off a.len a.mask a.val))) :
    Store.peak (rmwBitsProg rmwBit (a, ctx)) s q ≤ bound := by
  let ek : ℕ → SplitTape.State wCell := fun k =>
    (SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off k a.mask a.val)
  let op : ℕ → SplitOp := fun k =>
    .rmwBit (a.off + k) ((a.mask >>> k) &&& 1) ((a.val >>> k) &&& 1)
  refine Store.forRangeFold_peak_le
    (fun k _ t => Rep (ek k) t ∧ k ≤ a.len) ⟨hrep, Nat.zero_le _⟩
    (fun k _ _ t ⟨hrt, _⟩ =>
      let hl := SplitTape.rmwBits_lens e a.off k a.mask a.val
      hfr (ek k) t hrt hl.1 hl.2)
    (fun k hk acc t ⟨hrt, _⟩ => ?_)
  have hlt : k < a.len := hk
  have hle : a.off + a.len ≤ e.bitLen :=
    rmwBits_valid_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
  obtain ⟨hwl, hbl⟩ := SplitTape.rmwBits_lens e a.off k a.mask a.val
  have hvalk : SplitTape.valid wCell (ek k) (op k) :=
    ⟨hbl.symm ▸ by omega, Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2 ^ 1),
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2 ^ 1)⟩
  obtain ⟨hpk, hpost⟩ := hbit (ek k) t _ _ _ hrt hwl hbl hvalk
  rw [← (rmwBits_step_eq e a.off k a.mask a.val).1] at hpost
  obtain ⟨hwl', hbl'⟩ := SplitTape.rmwBits_lens e a.off (k + 1) a.mask a.val
  refine ⟨?_, ?_, Nat.succ_le_of_lt hlt⟩
  · dsimp only [rmwBitsBodyProg]
    rw [pure_bind, pure_bind]
    change Store.peak ((rmwBit _).bind fun b => pure (acc ||| ((b &&& 1) <<< k))) t q ≤ bound
    rw [Store.peak_bind]
    exact Nat.max_le.mpr ⟨hpk, hfr _ _ hpost hwl' hbl'⟩
  · simp only [rmwBitsBodyProg, pure_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    exact hpost

private def rmwBitsArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    RmwBitsArgs × ℕ → Store.Prog σ RmwOpArgs
  | (a, i) => pure ⟨a.off + i, (a.mask >>> i) &&& 1, (a.val >>> i) &&& 1⟩

private theorem realizes_rmwBitsArg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact rmwBitsArgProg WordEncoding.encode WordEncoding.encode
      (fun w (a, i) _ => 1 ≤ w ∧ i < w ∧ a.off + i < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact h.2.2
    | fits

private def rmwBitsAccProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (ℕ × ℕ) × ℕ → Store.Prog σ ℕ
  | ((i, acc), b) => pure (acc ||| ((b &&& 1) <<< i))

private theorem realizes_rmwBitsAcc {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact rmwBitsAccProg WordEncoding.encode WordEncoding.encode
      (fun w ((i, _), _) _ => i < w) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow (by omega)
    | exact Nat.or_lt_two_pow
        ((Wire.snd.comp (Wire.fst : Wire (Prod.fst : (ℕ × ℕ) × ℕ → ℕ × ℕ))).encode_word d ▸
          hwords _)
        (by
          change (d.2 &&& 1) <<< d.1.1 < 2 ^ w
          rw [Nat.shiftLeft_eq]
          exact (Nat.mul_le_mul_right _ (@Nat.and_le_right d.2 1)).trans_lt
            (by
              rw [Nat.one_mul]
              exact Nat.pow_lt_pow_right (by decide) h))

private def wRmwLen : Wire (fun a : RmwBitsArgs => a.len) :=
  { ix := fun _ => ⟨1, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

/-- Zero-work exact-basis realization of `rmwBitsProg`. -/
theorem realizes_rmwBits {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] {rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ}
    {safeBit : ℕ → Ctx × RmwOpArgs → AddressSpaceStore ι → Prop}
    (hbit : Store.Realizes σ .exact rmwBit WordEncoding.encode WordEncoding.encode
      safeBit (fun _ _ => 0))
    (hcost : ∀ w x s, safeBit w x s → 1 ≤ Store.cost (rmwBit x) s) :
    Store.Realizes σ .exact (rmwBitsProg rmwBit) WordEncoding.encode WordEncoding.encode
      (RmwBitsPre rmwBit safeBit) (fun _ _ => 0) := by
  let bodySafe : ℕ → ((RmwBitsArgs × Ctx) × ℕ) × ℕ → AddressSpaceStore ι → Prop :=
    fun w (((a, ctx), i), _) s =>
      1 ≤ w ∧ i < w ∧ a.off + i < 2 ^ w ∧
        safeBit w (ctx, ⟨a.off + i, (a.mask >>> i) &&& 1, (a.val >>> i) &&& 1⟩) s
  let wArgs : Wire (fun x : ((RmwBitsArgs × Ctx) × ℕ) × ℕ => (x.1.1.1, x.1.2)) :=
    (Wire.fst.comp (Wire.fst.comp Wire.fst)).prod (Wire.snd.comp Wire.fst)
  let wCall : Wire (fun x : (((RmwBitsArgs × Ctx) × ℕ) × ℕ) × RmwOpArgs =>
      (x.1.1.1.2, x.2)) :=
    ((Wire.snd.comp (Wire.fst.comp Wire.fst)).comp Wire.fst).prod Wire.snd
  let wAcc : Wire (fun x : (((RmwBitsArgs × Ctx) × ℕ) × ℕ) × ℕ =>
      ((x.1.1.2, x.1.2), x.2)) :=
    (((Wire.snd.comp Wire.fst).comp Wire.fst).prod (Wire.snd.comp Wire.fst)).prod Wire.snd
  have h1 := Store.storeWire wArgs (realizes_rmwBitsArg (σ := σ))
  have h2 := Store.storeBind₀ h1 (Store.storeWire wCall hbit)
  have h3 : Store.Realizes σ .exact (rmwBitsBodyProg rmwBit) WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        ((1 ≤ w ∧ d.1.2 < w ∧ d.1.1.1.off + d.1.2 < 2 ^ w) ∧
          safeBit w (d.1.1.2,
            ⟨d.1.1.1.off + d.1.2, (d.1.1.1.mask >>> d.1.2) &&& 1,
              (d.1.1.1.val >>> d.1.2) &&& 1⟩)
            ((Store.spec σ 0).clientState s (rmwBitsArgProg (d.1.1.1, d.1.2)))) ∧
          d.1.2 < w) (fun _ _ => 0) :=
    (Store.storeBind₀ h2 (Store.storeWire wAcc (realizes_rmwBitsAcc (σ := σ)))).congr
      (fun ⟨⟨⟨a, ctx⟩, i⟩, acc⟩ => by
        dsimp only [rmwBitsBodyProg, rmwBitsArgProg, rmwBitsAccProg]
        simp only [pure_bind]
        rfl)
  have hbody : Store.Realizes σ .exact (rmwBitsBodyProg rmwBit) WordEncoding.encode
      WordEncoding.encode bodySafe (fun _ _ => 0) :=
    h3.consequence_valid fun w ⟨⟨⟨a, ctx⟩, i⟩, acc⟩ s _ _ _ ⟨hw1, hiw, hbd, hsb⟩ => by
      refine ⟨⟨⟨hw1, hiw, hbd⟩, ?_⟩, hiw⟩
      simpa only [rmwBitsArgProg, StateTransitionSpec.clientState_pure] using hsb
  have hbody_cost : ∀ w x s, bodySafe w x s → 1 ≤ Store.cost (rmwBitsBodyProg rmwBit x) s := by
    rintro w ⟨⟨⟨a, ctx⟩, i⟩, acc⟩ s ⟨_, _, _, hsb⟩
    dsimp only [rmwBitsBodyProg]
    rw [pure_bind, pure_bind]
    change 1 ≤ Store.cost (PFunctor.FreeM.bind (rmwBit _) _) s
    rw [Store.cost_bind]
    have h1 := hcost w _ s hsb
    omega
  let wFor : Wire (fun x : (RmwBitsArgs × Ctx) × ℕ => (((x.1.1, x.1.2), x.1.1.len), x.2)) :=
    (Wire.fst.prod ((wRmwLen.comp Wire.fst).comp Wire.fst)).prod Wire.snd
  refine ((Store.storeBind₀ (Store.storePureConst (σ := σ) 0)
    (Store.storeWire wFor (Store.Realizes.forRangeFold₀ hbody hbody_cost))).congr
      (fun ⟨a, ctx⟩ => rfl)).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ ⟨wCell, F, opCost, Rep, e, hw1, hlen, hbd, hrmw, hrep, hv⟩
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  exact (rmwBitsProg_storeTriple_core bodySafe hrmw hrep hv fun k hk _ _ _ hsb =>
    ⟨hw1, hk.trans_le hlen, by omega, hsb⟩).1

/-- Repeat a unit-returning step program `n` times via `Store.forRangeFold`. -/
def repeatOpProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (step : Ctx → Store.Prog σ Unit) : Ctx × ℕ → Store.Prog σ Unit
  | (ctx, n) => Store.forRangeFold (fun ((c, _), _) => step c) ctx n ()

/-- `StoreTriple` simulation for `repeatOpProg`. -/
theorem repeatOpProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {step : Ctx → Store.Prog σ Unit}
    {stepSafe : ℕ → Ctx → AddressSpaceStore ι → Prop}
    {stepSpec : SplitTape.Prog Unit} {w wCell maxTotal n : ℕ} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hstep : ∀ e' s', Rep e' s' →
      (SplitTape.spec wCell).ValidHistory e'
        ((SplitTape.spec wCell).clientHistory e' stepSpec) →
      SplitTape.peakBits wCell stepSpec e' ≤ maxTotal →
      stepSafe w ctx s' ∧
        StoreTriple (σ := σ) w s' (step ctx)
          ((SplitTape.spec wCell).totalCost opCost e'
            ((SplitTape.spec wCell).clientHistory e' stepSpec)) F fun _ s'' =>
          Rep ((SplitTape.spec wCell).clientState e' stepSpec) s'')
    (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg stepSpec n)))
    (hpk : SplitTape.peakBits wCell (SplitTape.repeatProg stepSpec n) e ≤ maxTotal) :
    let p := SplitTape.repeatProg stepSpec n
    Store.forRangeFoldSafe (fun ((c, _), _) => step c)
      (fun w' ((c, _), _) t => stepSafe w' c t) w ctx n () s ∧
      StoreTriple (σ := σ) w s (repeatOpProg step (ctx, n))
        ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p))
        F fun _ s' => Rep ((SplitTape.spec wCell).clientState e p) s' := by
  let ek : ℕ → SplitTape.State wCell := fun k =>
    (SplitTape.spec wCell).clientState e (SplitTape.repeatProg stepSpec k)
  have hsum := Store.forRangeFold_storeTriple_sum
    (body := fun ((c, _), _) => step c)
    (bodySafe := fun w' ((c, _), _) t => stepSafe w' c t)
    (w := w) (n := n) (F := F) (env := ctx) (init := ()) (s₀ := s)
    (stepCost := fun k =>
      (SplitTape.spec wCell).totalCost opCost (ek k)
        ((SplitTape.spec wCell).clientHistory (ek k) stepSpec))
    (inv := fun k _ t => Rep (ek k) t)
    hrep
    (fun k hk _ t hrt _ => by
      obtain ⟨hsafe, htr⟩ := hstep (ek k) t hrt (repeatProg_valid_prefix hv k hk)
        ((repeatProg_peakBits_le e stepSpec hk).trans hpk)
      refine ⟨hsafe, htr.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
        fun _ _ _ hr => ?_⟩
      dsimp only [ek] at hr ⊢
      rwa [repeatProg_state_succ])
    (fun _ _ h _ => h)
  have hcost_eq : ∀ m,
      (∑ k ∈ Finset.range m,
        (SplitTape.spec wCell).totalCost opCost (ek k)
          ((SplitTape.spec wCell).clientHistory (ek k) stepSpec)) =
        (SplitTape.spec wCell).totalCost opCost e
          ((SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg stepSpec m)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, repeatProg_history_succ,
        StateTransitionSpec.totalCost_append, StateTransitionSpec.run_runClient]
  refine ⟨hsum.1, ?_⟩
  rw [hcost_eq n] at hsum
  exact hsum.2

/-- Indexed per-port peak-frontier bound for `repeatOpProg`. -/
theorem repeatOpProg_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {step : Ctx → Store.Prog σ Unit} {stepSpec : SplitTape.Prog Unit}
    {wCell maxTotal n bound : ℕ} {ctx : Ctx}
    {Inv : ℕ → SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {q : ι}
    (hfr : ∀ k ≤ n, ∀ e' s', Inv k e' s' → (s' q).frontier ≤ bound)
    (hstep : ∀ k < n, ∀ e' s', Inv k e' s' →
      (SplitTape.spec wCell).ValidHistory e'
        ((SplitTape.spec wCell).clientHistory e' stepSpec) →
      SplitTape.peakBits wCell stepSpec e' ≤ maxTotal →
      Store.peak (step ctx) s' q ≤ bound ∧
        Inv (k + 1) ((SplitTape.spec wCell).clientState e' stepSpec)
          ((Store.spec σ 0).clientState s' (step ctx)))
    (hrep : Inv 0 e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.repeatProg stepSpec n)))
    (hpk : SplitTape.peakBits wCell (SplitTape.repeatProg stepSpec n) e ≤ maxTotal) :
    Store.peak (repeatOpProg step (ctx, n)) s q ≤ bound := by
  let ek : ℕ → SplitTape.State wCell := fun k =>
    (SplitTape.spec wCell).clientState e (SplitTape.repeatProg stepSpec k)
  refine Store.forRangeFold_peak_le (fun k _ t => Inv k (ek k) t) hrep
    (fun k hk _ t ht => hfr k hk _ t ht) fun k hk _ t ht => ?_
  obtain ⟨hpk', hrep'⟩ := hstep k hk (ek k) t ht (repeatProg_valid_prefix hv k hk)
    ((repeatProg_peakBits_le e stepSpec hk).trans hpk)
  refine ⟨hpk', ?_⟩
  dsimp only [ek] at hrep' ⊢
  rwa [repeatProg_state_succ]

/-- Zero-work exact-basis realization of `repeatOpProg`. -/
theorem realizes_repeatOp {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] {step : Ctx → Store.Prog σ Unit}
    {stepSafe : ℕ → Ctx → AddressSpaceStore ι → Prop}
    (hstep : Store.Realizes σ .exact step WordEncoding.encode WordEncoding.encode
      stepSafe (fun _ _ => 0))
    (hcost : ∀ w c s, stepSafe w c s → 1 ≤ Store.cost (step c) s) :
    Store.Realizes σ .exact (repeatOpProg step) WordEncoding.encode WordEncoding.encode
      (fun w (ctx, n) s =>
        Store.forRangeFoldSafe (fun ((c, _), _) => step c)
          (fun w' ((c, _), _) t => stepSafe w' c t) w ctx n () s)
      (fun _ _ => 0) := by
  have hbody : Store.Realizes σ .exact (fun ((c, _), _) => step c : (Ctx × ℕ) × Unit → _)
      WordEncoding.encode WordEncoding.encode
      (fun w' ((c, _), _) t => stepSafe w' c t) (fun _ _ => 0) :=
    Store.storeWire (Wire.fst.comp Wire.fst) hstep
  exact (Store.Realizes.forRangeFold₀ hbody fun w x s hs => hcost w x.1.1 s hs).reindex
    (fun x : Ctx × ℕ => (x, ())) (WordEncoding.encode (α := Ctx × ℕ))
    (Fin.castLE le_rfl) fun x i => by
      have hi : i = Fin.castAdd (WordEncoding.width Unit) (Fin.castLE le_rfl i) := Fin.ext rfl
      change Cslib.WordRAM.Realization.appendWords
          (WordEncoding.encode (α := Ctx × ℕ)) (WordEncoding.encode (α := Unit)) (x, ()) i =
        WordEncoding.encode x (Fin.castLE le_rfl i)
      conv_lhs => rw [hi]
      rw [Cslib.WordRAM.Realization.appendWords_castAdd]

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
