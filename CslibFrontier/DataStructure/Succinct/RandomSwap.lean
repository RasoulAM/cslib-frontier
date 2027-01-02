/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import CslibFrontier.DataStructure.Succinct.RandomSwap.Encoding
import CslibFrontier.DataStructure.Succinct.RandomSwap.Resize
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.BlockDiv

/-!
# Random-swap resize clients and deterministic refinement

This module completes the deterministic, fixed-seed random-swap transformation of Tianxiao Li,
Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per
Key* ([LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). Building on `CslibFrontier/DataStructure/Succinct/RandomSwap/Encoding.lean`
(publicly imported here), it defines the fast/slow single-step resize client and constructs
`RandomSwap.refinement` from `TailedSpace.spec wCell (ValidLen wCell K)` to `SplitTape.spec wCell`,
together with exact data-oblivious operation counts, zero-potential `Refinement.Amortized`
certificates, and peak-bit bounds `wCell * L_word + L_bit ≤ max M M'`.

The seed distribution, seed-cardinality bound, and expected operation-count bounds of Lemma 4.3(a)
and (b) are omitted from this module (tracked under #5349), keeping it free of real numbers and
probability mass functions.

## Resize ordering and scope

* **Fast path:** When `scaleIdx` is unchanged and either `isShort` is unchanged (including the
  word-resize tail shift) or a `1`-bit resize wraps between `T = wCell - 1` and `T = 0`,
  `resizeClient` issues `3` or `4` weighted `SplitOp`s without scanning the bit tape; all six
  fast-path branches also emit `rmw` operations before allocating or releasing cells.
* **Slow path and read-before-release:** Otherwise, `slowResize` unswaps into a two-register
  `TailBuf`, reads `wordTape[L_word - 1]` before any word-tape shrink (so `s_k = L_word - 1` is
  safe and no freed cell is ever read, departing from Lemma 4.3(b)'s prose ordering that lists
  allocation/release operations before accesses), performs both shrinks before
  both grows so `L_bit < 2 * wCell` and `wCell * L_word + L_bit ≤ max M M'` hold at every
  intermediate step, writes `wordTape[L_word]` when `L_word < L_word'`, and reswaps.
* **Scope:** This module proves exact `StateTransitionSpec` refinement and abstract `SplitOp`
  counts; Word-RAM instruction counts and randomized seed sampling are separate (#5349).

## Main definitions

* `RandomSwap.TailBuf`, `RandomSwap.origSlotFrom`, `RandomSwap.isFastResize`, `RandomSwap.unswap`,
  `RandomSwap.resizeTapes`, `RandomSwap.reswap`, `RandomSwap.slowResize`,
  `RandomSwap.resizeClient`, `RandomSwap.resizeOps`: two-register slow path, unified fast/slow
  resize client, and exact weighted resize operation count.
* `RandomSwap.readTotalBits`, `RandomSwap.methods`, `RandomSwap.opBound`, `RandomSwap.refinement`:
  weight-zero length lookup, method table, per-operation charge bound, and `Refinement`.

## Main results

* `RandomSwap.resizeOps_le_of_fast`, `RandomSwap.resizeOps_le_of_step`,
  `RandomSwap.not_isFastResize_cases`: fast-path, general single-step, and slow-path event bounds.
* `RandomSwap.resizeClient_cost`, `RandomSwap.resizeClient_spec`: exact resize operation count,
  admissibility, correctness under `encode`, and intermediate peak-bit bound.
* `RandomSwap.methods_opWeight`, `RandomSwap.methods_length`,
  `RandomSwap.methods_rmw_resizeWeight`, `RandomSwap.methods_peakBits_le`,
  `RandomSwap.refinement_amortized`, `RandomSwap.refinement_calls_amortized`: exact method costs,
  peak-bit bound, and zero-potential amortized certificates.

## Implementation notes

* `RandomSwap.unswap_lens`, `RandomSwap.reswap_lens`: pure `wordLen` and `bitLen` preservation
  for `unswap` and `reswap`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.RandomSwap

open Cslib.WordRAM (Fits fits_zero)
open Cslib.ForMathlib.Nat (div_mod_add_one_of_eq div_mod_add_one_of_lt div_mod_add_tail
  div_mod_lt_of_lt_mul div_mod_of_mul_le_lt div_ne_of_mul_le mul_pred_add
  testBit_and_two_pow_sub_one_ge testBit_and_two_pow_sub_one_lt two_pow_sub_one_lt_two_pow)

private theorem clientState_call {wCell : ℕ} (s : SplitTape.State wCell) (o : SplitOp) :
    (SplitTape.spec wCell).clientState s (SplitTape.call o) = (SplitTape.step wCell s o).1 := rfl

private theorem fits_and_loMask {wCell : ℕ} (x T : ℕ) (hT : T ≤ wCell) :
    Fits wCell (x &&& (2 ^ T - 1)) :=
  (Nat.and_two_pow_sub_one_lt x T).trans_le (Nat.pow_le_pow_right Nat.two_pos hT)

private theorem fits_one_shiftLeft {wCell T : ℕ} (hT : T < wCell) : Fits wCell (1 <<< T) :=
  Nat.one_shiftLeft T ▸ Nat.pow_lt_pow_right Nat.one_lt_two hT

private theorem fits_full {wCell : ℕ} : Fits wCell (2 ^ wCell - 1) :=
  two_pow_sub_one_lt_two_pow le_rfl

private theorem four_le_div_of_isShort {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) : 4 ≤ M / wCell := by
  have h := (of_decide_eq_true hsh).1
  have hlr := sd.lrVal_bounds.1
  omega

/-! ## Fast-path and slow-path resize clients -/

/-- Two `wCell`-bit registers holding the unswapped logical slots `L_word` and `L_word + 1` during
the slow-path resize. -/
structure TailBuf where
  /-- Logical slot at index `L_word` (the last complete word in short-tail, else the tail). -/
  lo : ℕ
  /-- Logical slot at index `L_word + 1` (the tail in short-tail, else `0`). -/
  hi : ℕ
  deriving DecidableEq, Repr

/-- Recover pre-resize logical slot `j` (for `j + 1 ≥ lw₀`) from the saved last word `wPrev` at
`lw₀ - 1` and the two-register `TailBuf` at `(lw₀, lw₀ + 1)`. -/
@[expose] def origSlotFrom (lw₀ wPrev : ℕ) (buf : TailBuf) (j : ℕ) : ℕ :=
  if j + 1 = lw₀ then wPrev
  else if j = lw₀ then buf.lo
  else if j = lw₀ + 1 then buf.hi
  else 0

/-- Whether resizing from `M` to `M'` takes the `O(1)`-operation fast path: `scaleIdx` is unchanged
and either `isShort` is unchanged or a `1`-bit resize wraps between `T = wCell - 1` and `T = 0`. -/
@[expose] def isFastResize (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M M' : ℕ) : Bool :=
  decide (sd.scaleIdx (M / wCell) = sd.scaleIdx (M' / wCell) ∧
    (isShort wCell sd M = isShort wCell sd M' ∨
      (M' = M + 1 ∧ M % wCell = wCell - 1) ∨
      (M = M' + 1 ∧ M % wCell = 0)))

/-- Slow-path stage 1: read the bit tape into at most two `wCell`-bit words, restore the swapped
word-tape cells so `wordTape[0..L_word)` holds the raw logical slots, and return slots
`(L_word, L_word + 1)`. -/
@[expose] def unswap (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) :
    SplitTape.Prog TailBuf :=
  let L := M / wCell
  let T := M % wCell
  let loMask := 2 ^ T - 1
  if isShort wCell sd M then do
    let b0 ← SplitTape.rmwBits 0 wCell 0 0
    let b1 ← SplitTape.rmwBits wCell T 0 0
    let w0 ← SplitTape.call (.rmwWord (sd.slot1 L) (2 ^ wCell - 1) b0)
    let old2 ← SplitTape.call (.rmwWord (sd.slot2 L) loMask b1)
    pure ⟨w0, old2 &&& loMask⟩
  else do
    let b0 ← SplitTape.rmwBits 0 T 0 0
    let old1 ← SplitTape.call (.rmwWord (sd.slot1 L) loMask b0)
    pure ⟨old1 &&& loMask, 0⟩

/-- Slow-path stage 2: resize both tapes from `(lw₀, lb₀)` to `(lw₁, lb₁)`, performing both shrinks
before both grows so `L_bit < 2 * wCell` and total bits never exceed `max M M'`. -/
@[expose] def resizeTapes (lw₀ lb₀ lw₁ lb₁ : ℕ) : SplitTape.Prog Unit := do
  SplitTape.repeatProg (SplitTape.call .releaseWord) (lw₀ - lw₁)
  SplitTape.repeatProg (SplitTape.call .releaseBit) (lb₀ - lb₁)
  SplitTape.repeatProg (SplitTape.call .allocWord) (lw₁ - lw₀)
  SplitTape.repeatProg (SplitTape.call .allocBit) (lb₁ - lb₀)

/-- Slow-path stage 3: given raw logical slots in `wordTape[0..L_word')` and `buf` holding slots
`(L_word', L_word' + 1)`, apply the new layout's swaps and write the displaced bits to the bit
tape. -/
@[expose] def reswap (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M' : ℕ) (buf : TailBuf) :
    SplitTape.Prog Unit :=
  let L' := M' / wCell
  let T' := M' % wCell
  let loMask := 2 ^ T' - 1
  if isShort wCell sd M' then do
    let b0 ← SplitTape.call (.rmwWord (sd.slot1 L') (2 ^ wCell - 1) buf.lo)
    let b1 ← SplitTape.call (.rmwWord (sd.slot2 L') loMask buf.hi)
    let _ ← SplitTape.rmwBits 0 wCell (2 ^ wCell - 1) b0
    let _ ← SplitTape.rmwBits wCell T' loMask b1
    pure ()
  else do
    let b0 ← SplitTape.call (.rmwWord (sd.slot1 L') loMask buf.lo)
    let _ ← SplitTape.rmwBits 0 T' loMask b0
    pure ()

/-- Slow-path resize: unswap, save `wordTape[lw₀ - 1]` before any word-tape shrink, shrink before
grow, populate `wordTape[lw₀]` when `lw₀ < lw₁`, and reswap. -/
@[expose] def slowResize (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M M' : ℕ) :
    SplitTape.Prog Unit :=
  let lw₀ := wordLen wCell sd M
  let lb₀ := bitLen wCell sd M
  let lw₁ := wordLen wCell sd M'
  let lb₁ := bitLen wCell sd M'
  do
    let buf ← unswap wCell sd M
    let wPrev ←
      if lw₁ < lw₀ then SplitTape.call (.rmwWord (lw₀ - 1) 0 0)
      else pure 0
    resizeTapes lw₀ lb₀ lw₁ lb₁
    let _ ←
      if lw₀ < lw₁ then SplitTape.call (.rmwWord lw₀ (2 ^ wCell - 1) buf.lo)
      else pure 0
    let n0 := origSlotFrom lw₀ wPrev buf lw₁ &&& (2 ^ slotWidth wCell M' lw₁ - 1)
    let n1 := origSlotFrom lw₀ wPrev buf (lw₁ + 1) &&& (2 ^ slotWidth wCell M' (lw₁ + 1) - 1)
    reswap wCell sd M' ⟨n0, n1⟩

/-- Resize an encoded tape from `M` to `M'` bits (for `ResizeStep wCell M M'`), taking the fast
path when `isFastResize` holds and `slowResize` otherwise. -/
@[expose] def resizeClient (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M M' : ℕ) :
    SplitTape.Prog Unit :=
  let full := 2 ^ wCell - 1
  if isFastResize wCell sd M M' then
    if M' = M + 1 then
      let L₀ := M / wCell
      let T₀ := M % wCell
      let slot := if isShort wCell sd M then sd.slot2 L₀ else sd.slot1 L₀
      do
        let old ← SplitTape.call (.rmwWord slot (1 <<< T₀) 0)
        SplitTape.call .allocBit
        let _ ← SplitTape.call (.rmwBit (bitLen wCell sd M) 1 ((old >>> T₀) &&& 1))
        pure ()
    else if M = M' + 1 then
      let L₁ := M' / wCell
      let T₁ := M' % wCell
      let slot := if isShort wCell sd M' then sd.slot2 L₁ else sd.slot1 L₁
      do
        let b ← SplitTape.call (.rmwBit (bitLen wCell sd M') 0 0)
        SplitTape.call .releaseBit
        let _ ← SplitTape.call (.rmwWord slot (1 <<< T₁) (b <<< T₁))
        pure ()
    else if M' = M + wCell then
      let L₀ := M / wCell
      let lo := 2 ^ (M % wCell) - 1
      if isShort wCell sd M then do
        let old2 ← SplitTape.call (.rmwWord (sd.slot2 L₀) lo 0)
        let oldLast ← SplitTape.call (.rmwWord (sd.slot1 L₀) full (old2 &&& lo))
        SplitTape.call .allocWord
        let _ ← SplitTape.call (.rmwWord (L₀ - 1) full oldLast)
        pure ()
      else do
        let old1 ← SplitTape.call (.rmwWord (sd.slot1 L₀) lo 0)
        SplitTape.call .allocWord
        let _ ← SplitTape.call (.rmwWord L₀ full (old1 &&& lo))
        pure ()
    else
      let L₀ := M / wCell
      let lo := 2 ^ (M % wCell) - 1
      if isShort wCell sd M then do
        let prev ← SplitTape.call (.rmwWord (L₀ - 2) 0 0)
        SplitTape.call .releaseWord
        let oldLast ← SplitTape.call (.rmwWord (sd.slot1 L₀) full prev)
        let _ ← SplitTape.call (.rmwWord (sd.slot2 L₀) lo oldLast)
        pure ()
      else do
        let last ← SplitTape.call (.rmwWord (L₀ - 1) 0 0)
        SplitTape.call .releaseWord
        let _ ← SplitTape.call (.rmwWord (sd.slot1 L₀) lo last)
        pure ()
  else
    slowResize wCell sd M M'

/-- Exact number of weighted `SplitOp` calls (accesses plus allocations/releases) issued by
`resizeClient wCell sd M M'`. -/
@[expose] def resizeOps (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M M' : ℕ) : ℕ :=
  let sh₀ := isShort wCell sd M
  let sh₁ := isShort wCell sd M'
  if isFastResize wCell sd M M' then
    if M' = M + 1 then 3
    else if M = M' + 1 then 3
    else if sh₀ then 4 else 3
  else
    let lw₀ := wordLen wCell sd M
    let lb₀ := bitLen wCell sd M
    let lw₁ := wordLen wCell sd M'
    let lb₁ := bitLen wCell sd M'
    lb₀ + (if sh₀ then 2 else 1) +
      (if lw₁ < lw₀ then 1 else 0) +
      (lw₀ - lw₁) + (lb₀ - lb₁) + (lw₁ - lw₀) + (lb₁ - lb₀) +
      (if lw₀ < lw₁ then 1 else 0) +
      (if sh₁ then 2 else 1) + lb₁

/-- Every fast-path resize issues at most `4` weighted operations. -/
theorem resizeOps_le_of_fast {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hf : isFastResize wCell sd M M' = true) : resizeOps wCell sd M M' ≤ 4 := by
  simp only [resizeOps, hf, ↓reduceIte]
  split_ifs <;> omega

/-- Every single-step resize issues at most `6 + 2 * max L_bit L_bit'` weighted operations. -/
theorem resizeOps_le_of_step {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hstep : ResizeStep wCell M M') :
    resizeOps wCell sd M M' ≤ 6 + 2 * max (bitLen wCell sd M) (bitLen wCell sd M') := by
  obtain ⟨hd1, hd2⟩ := wordLen_diff_le_one sd hstep
  dsimp only [resizeOps]
  split_ifs <;> omega

private theorem a_eq_min_of_isShort_ne {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hdiv : M / wCell = M' / wCell) (hmod : M' % wCell = M % wCell + 1)
    (hne : isShort wCell sd M ≠ isShort wCell sd M') :
    sd.a.val = min (M % wCell) (M' % wCell) := by
  dsimp only [isShort] at hne
  by_cases h1 : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val <;>
    by_cases h2 : sd.lrVal < M' / wCell ∧ M' % wCell ≤ sd.a.val <;>
    simp only [h1, h2, decide_false, ne_eq, not_true_eq_false] at hne <;> omega

private theorem lrVal_eq_min_of_isShort_ne {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hdiv : M' / wCell = M / wCell + 1) (hmod : M % wCell = M' % wCell)
    (hne : isShort wCell sd M ≠ isShort wCell sd M') :
    sd.lrVal = min (M / wCell) (M' / wCell) := by
  dsimp only [isShort] at hne
  by_cases h1 : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val <;>
    by_cases h2 : sd.lrVal < M' / wCell ∧ M' % wCell ≤ sd.a.val <;>
    simp only [h1, h2, decide_false, ne_eq, not_true_eq_false] at hne <;> omega

/-- Whenever a single-step resize misses the fast path, it crosses a scale threshold, the few-word
threshold `L_r`, or the short-tail cutoff `a`. -/
theorem not_isFastResize_cases {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hstep : ResizeStep wCell M M') (hf : isFastResize wCell sd M M' = false) :
    (M / wCell ≠ M' / wCell ∧ sd.scaleIdx (M / wCell) ≠ sd.scaleIdx (M' / wCell)) ∨
      (M / wCell ≠ M' / wCell ∧ sd.lrVal = min (M / wCell) (M' / wCell)) ∨
      (M / wCell = M' / wCell ∧ sd.a.val = min (M % wCell) (M' % wCell)) := by
  by_cases hw : 1 ≤ wCell
  · have hnot := of_decide_eq_false hf
    by_cases hsc : sd.scaleIdx (M / wCell) = sd.scaleIdx (M' / wCell)
    · have hne : isShort wCell sd M ≠ isShort wCell sd M' := fun he => hnot ⟨hsc, Or.inl he⟩
      rcases hstep with rfl | rfl | rfl | rfl
      · have hlt : M % wCell < wCell - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt
          (Nat.mod_lt M hw)) fun hw1 => hnot ⟨hsc, Or.inr (Or.inl ⟨rfl, hw1⟩)⟩
        obtain ⟨hd, hm⟩ := div_mod_add_one_of_lt hlt
        exact Or.inr (Or.inr ⟨hd.symm, a_eq_min_of_isShort_ne sd hd.symm hm hne⟩)
      · have hnw : M' % wCell < wCell - 1 := by_contra fun hnot_lt =>
          have hmod := Nat.mod_lt M' hw
          hnot ⟨hsc, Or.inr (Or.inr ⟨rfl, (div_mod_add_one_of_eq hw (by omega)).2⟩)⟩
        obtain ⟨hd, hm⟩ := div_mod_add_one_of_lt hnw
        exact Or.inr (Or.inr
          ⟨hd, (Nat.min_comm _ _) ▸ a_eq_min_of_isShort_ne sd hd.symm hm hne.symm⟩)
      · exact Or.inr (Or.inl ⟨(Nat.add_div_right M hw).symm ▸ (Nat.lt_succ_self _).ne,
          lrVal_eq_min_of_isShort_ne sd (Nat.add_div_right M hw)
            (Nat.add_mod_right M wCell).symm hne⟩)
      · exact Or.inr (Or.inl ⟨fun h => (Nat.lt_succ_self (M' / wCell)).ne
            (h.symm.trans (Nat.add_div_right M' hw)),
          (Nat.min_comm _ _) ▸ lrVal_eq_min_of_isShort_ne sd (Nat.add_div_right M' hw)
            (Nat.add_mod_right M' wCell).symm hne.symm⟩)
    · exact Or.inl ⟨fun he => hsc (congrArg sd.scaleIdx he), hsc⟩
  · have hw0 : wCell = 0 := by omega
    subst hw0
    exact absurd (hf.symm.trans (by simp only [isFastResize, isShort, Nat.div_zero,
      Nat.not_lt_zero, false_and, decide_false, true_or, and_self, decide_true]))
      Bool.false_ne_true

/-! ### Resize correctness and cost contracts -/

private theorem fast_scaleIdx_eq {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hf : isFastResize wCell sd M M' = true) :
    sd.scaleIdx (M / wCell) = sd.scaleIdx (M' / wCell) := (of_decide_eq_true hf).1

private theorem slot1_eq_of_fast {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hf : isFastResize wCell sd M M' = true) :
    sd.slot1 (M' / wCell) = sd.slot1 (M / wCell) := by
  rw [Seed.slot1, Seed.slot1, fast_scaleIdx_eq sd hf]

private theorem slot2_eq_of_fast {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hf : isFastResize wCell sd M M' = true) :
    sd.slot2 (M' / wCell) = sd.slot2 (M / wCell) := by
  rw [Seed.slot2, Seed.slot2, Seed.slot1, Seed.slot1, fast_scaleIdx_eq sd hf]

private theorem fast_isShort_eq {wCell K M M' : ℕ} (sd : Seed wCell K)
    (hf : isFastResize wCell sd M M' = true)
    (h1 : ¬(M' = M + 1 ∧ M % wCell = wCell - 1))
    (h2 : ¬(M = M' + 1 ∧ M % wCell = 0)) : isShort wCell sd M = isShort wCell sd M' :=
  (of_decide_eq_true hf).2.elim id (fun h => h.elim (absurd · h1) (absurd · h2))

private theorem isFastResize_symm {wCell K M M' : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K) :
    isFastResize wCell sd M M' = isFastResize wCell sd M' M := by
  have hs : ∀ A B : ℕ, (B = A + 1 ∧ A % wCell = wCell - 1) ↔
      (B = A + 1 ∧ B % wCell = 0) := fun A B =>
    ⟨fun ⟨hB, hm⟩ => ⟨hB, hB ▸ (div_mod_add_one_of_eq hw hm).2⟩, fun ⟨hB, hm⟩ => ⟨hB, by_contra
      fun hne => (Nat.succ_ne_zero (A % wCell) ((hB ▸ (div_mod_add_one_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (Nat.mod_lt A hw)) hne)).2).symm.trans hm)).elim⟩⟩
  have imp : ∀ A B, isFastResize wCell sd A B = true → isFastResize wCell sd B A = true :=
    fun A B h => decide_eq_true <| by
      rcases of_decide_eq_true h with ⟨h1, h2 | h2 | h2⟩
      · exact ⟨h1.symm, Or.inl h2.symm⟩
      · exact ⟨h1.symm, Or.inr (Or.inr ((hs A B).mp h2))⟩
      · exact ⟨h1.symm, Or.inr (Or.inl ((hs B A).mpr h2))⟩
  exact decide_eq_decide.mpr ⟨fun h => of_decide_eq_true (imp M M' (decide_eq_true h)),
    fun h => of_decide_eq_true (imp M' M (decide_eq_true h))⟩

/-- `unswap` preserves both `wordLen` and `bitLen`. -/
theorem unswap_lens {wCell K M : ℕ} (sd : Seed wCell K) (e : SplitTape.State wCell) :
    let e' := (SplitTape.spec wCell).clientState e (unswap wCell sd M)
    e'.wordLen = e.wordLen ∧ e'.bitLen = e.bitLen := by
  dsimp only [unswap]
  by_cases hsh : isShort wCell sd M = true
  · simp only [ite_eq_left hsh, client_simps]
    obtain ⟨hw1, hb1⟩ := SplitTape.rmwBits_lens e 0 wCell 0 0
    obtain ⟨hw2, hb2⟩ := SplitTape.rmwBits_lens _ wCell (M % wCell) 0 0
    obtain ⟨hw3, hb3⟩ := ite_rmwWord_lens True (sd.slot1 (M / wCell)) (2 ^ wCell - 1) _ _
    obtain ⟨hw4, hb4⟩ := ite_rmwWord_lens True (sd.slot2 (M / wCell)) (2 ^ (M % wCell) - 1) _ _
    exact ⟨(hw4.trans hw3).trans (hw2.trans hw1), (hb4.trans hb3).trans (hb2.trans hb1)⟩
  · simp only [ite_eq_right hsh, client_simps]
    obtain ⟨hw1, hb1⟩ := SplitTape.rmwBits_lens e 0 (M % wCell) 0 0
    obtain ⟨hw2, hb2⟩ := ite_rmwWord_lens True (sd.slot1 (M / wCell)) (2 ^ (M % wCell) - 1) _ _
    exact ⟨hw2.trans hw1, hb2.trans hb1⟩

private theorem unswap_cost {wCell K : ℕ} (e : SplitTape.State wCell) (sd : Seed wCell K)
    (M : ℕ) :
    let hist := (SplitTape.spec wCell).clientHistory e (unswap wCell sd M)
    let c := bitLen wCell sd M + (if isShort wCell sd M then 2 else 1)
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist = c ∧ hist.length = c := by
  have hcall : ∀ (t : SplitTape.State wCell) (o : SplitOp),
      (SplitTape.spec wCell).clientHistory t (SplitTape.call o) = [o] := fun _ _ => rfl
  by_cases hsh : isShort wCell sd M = true
  · simp only [unswap, bitLen, hsh, ↓reduceIte, client_simps, hcall, List.length_append]
    obtain ⟨hc1, _, hl1, _⟩ := SplitTape.rmwBits_cost e 0 wCell 0 0
    obtain ⟨hc2, _, hl2, _⟩ := SplitTape.rmwBits_cost _ wCell (M % wCell) 0 0
    rw [hc1, hc2, hl1, hl2]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      List.length_cons, List.length_nil, SplitOp.opWeight, SplitOp.accessWeight,
      SplitOp.resizeWeight]
    omega
  · simp only [unswap, bitLen, ite_eq_right hsh, client_simps, hcall, List.length_append]
    obtain ⟨hc1, _, hl1, _⟩ := SplitTape.rmwBits_cost e 0 (M % wCell) 0 0
    rw [hc1, hl1]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      List.length_cons, List.length_nil, SplitOp.opWeight, SplitOp.accessWeight,
      SplitOp.resizeWeight, and_self]

private theorem swapWord_id_short {wCell K : ℕ} (sd : Seed wCell K) {M j k : ℕ}
    (hsh : isShort wCell sd M = true) (hj : j < M / wCell - 1) (h1 : j ≠ sd.slot1 (M / wCell))
    (h2 : ¬ (j = sd.slot2 (M / wCell) ∧ k < M % wCell)) : swapWord wCell sd M j k = j := by
  rw [swapWord, ite_eq_left hsh, ite_eq_right h1, ite_eq_right hj.ne, ite_eq_right h2,
    ite_eq_right fun h => hj.ne' (by omega)]

private theorem swapWord_id_not_short {wCell K : ℕ} (sd : Seed wCell K) {M j k : ℕ}
    (hsh : isShort wCell sd M = false) (hj : j < M / wCell)
    (h1 : ¬ (j = sd.slot1 (M / wCell) ∧ k < M % wCell)) : swapWord wCell sd M j k = j := by
  rw [swapWord, ite_eq_right (hsh.symm ▸ Bool.false_ne_true), ite_eq_right h1,
    ite_eq_right fun h => hj.ne h.1]

private theorem swapWord_s1_not_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = false) (hk : k < M % wCell) :
    swapWord wCell sd M (sd.slot1 (M / wCell)) k = M / wCell := by
  simp only [swapWord, hsh, Bool.false_eq_true, ↓reduceIte, hk, and_self]

private theorem swapWord_tail_not_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = false) (h1 : M / wCell ≠ sd.slot1 (M / wCell))
    (hk : k < M % wCell) : swapWord wCell sd M (M / wCell) k = sd.slot1 (M / wCell) := by
  rw [swapWord, ite_eq_right (hsh.symm ▸ Bool.false_ne_true), ite_eq_right fun h => h1 h.1,
    ite_eq_left ⟨rfl, hk⟩]

private theorem swapWord_s1_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) :
    swapWord wCell sd M (sd.slot1 (M / wCell)) k = M / wCell - 1 := by
  simp only [swapWord, hsh, ↓reduceIte]

private theorem swapWord_s2_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) (hne : sd.slot1 (M / wCell) ≠ sd.slot2 (M / wCell))
    (hs2 : sd.slot2 (M / wCell) < M / wCell - 1) (hk : k < M % wCell) :
    swapWord wCell sd M (sd.slot2 (M / wCell)) k = M / wCell := by
  simp only [swapWord, hsh, ↓reduceIte, ite_eq_right hne.symm, ite_eq_right hs2.ne, hk, and_self]

private theorem swapWord_pred_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) (hs1 : M / wCell - 1 ≠ sd.slot1 (M / wCell)) :
    swapWord wCell sd M (M / wCell - 1) k = sd.slot1 (M / wCell) := by
  simp only [swapWord, hsh, ↓reduceIte, ite_eq_right hs1]

private theorem swapWord_tail_short {wCell K M k : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) (hlo : 2 ≤ M / wCell)
    (hs1 : M / wCell ≠ sd.slot1 (M / wCell)) (hs2 : M / wCell ≠ sd.slot2 (M / wCell))
    (hk : k < M % wCell) : swapWord wCell sd M (M / wCell) k = sd.slot2 (M / wCell) := by
  rw [swapWord, ite_eq_left hsh, ite_eq_right hs1, ite_eq_right (by omega : M / wCell ≠ M / wCell
    - 1), ite_eq_right fun h => hs2 h.1, ite_eq_left ⟨rfl, hk⟩]

private theorem unswap_spec_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 2 ≤ s.bitLen / wCell) (hhi : s.bitLen / wCell ≤ 2 ^ K)
    (hsh : isShort wCell sd s.bitLen = true) :
    let e := encode wCell (by omega) sd s
    let lw := wordLen wCell sd s.bitLen
    RunsTo e (unswap wCell sd s.bitLen) s.bitLen fun e' buf =>
      e'.wordLen = lw ∧ e'.bitLen = bitLen wCell sd s.bitLen ∧
      (∀ q < wCell * lw, e'.flatBit q = s.bit q) ∧
      buf = ⟨s.readSlot wCell lw, s.readSlot wCell (lw + 1)⟩ := by
  let e := encode wCell (by omega) sd s
  let L := s.bitLen / wCell
  let T := s.bitLen % wCell
  let s1 := sd.slot1 L
  let s2 := sd.slot2 L
  have hT : T < wCell := Nat.mod_lt _ (by omega)
  have h4 := four_le_div_of_isShort hw sd hsh
  have hne12 := sd.slot1_ne_slot2 (by omega) hhi
  obtain ⟨hs1_lt, hs2_lt⟩ := slots_lt_wordLen sd hlo
  rw [wordLen_short sd hsh] at hs1_lt hs2_lt
  have hlw : e.wordLen = L - 1 := wordLen_short sd hsh
  have hbe : e.bitLen = wCell + T := bitLen_short sd hsh
  have htot : e.totalBits = s.bitLen := encode_totalBits wCell (by omega) sd s
  have hb0_eq : (Nat.ofBits fun k : Fin wCell => e.flatBit (wCell * e.wordLen + 0 + k.val)) =
      s.readSlot wCell s1 := (ofBits_encode_extra (by omega) sd s 0 wCell s1 fun k => by
    rw [Nat.zero_add, extraBit_encode_short (by omega) sd s
      hsh (k.isLt.trans_le (Nat.le_add_right _ _)), ite_eq_left k.isLt]).trans
    (Nat.and_two_pow_sub_one_of_lt_two_pow (s.readSlot_fits _ _))
  have hb1_eq : (Nat.ofBits fun k : Fin T => e.flatBit (wCell * e.wordLen + wCell + k.val)) =
      s.readSlot wCell s2 &&& (2 ^ T - 1) := ofBits_encode_extra (by omega) sd s wCell T s2
    fun k => by rw [extraBit_encode_short (by omega) sd s
      hsh (Nat.add_lt_add_left k.isLt wCell), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [unswap, ite_eq_left hsh]
  refine runsTo_rmwBits_read (by omega : 0 + wCell ≤ e.bitLen) (hb0_eq ▸
    runsTo_rmwBits_read hbe.ge (hb1_eq ▸ runsTo_rmwWord (hlw ▸ hs1_lt)
      fits_full (s.readSlot_fits wCell s1) (runsTo_rmwWord
      ((step_rmwWord_wordLen e _ _ _).trans hlw ▸ hs2_lt) (two_pow_sub_one_lt_two_pow hT.le)
      (fits_and_loMask _ T hT.le)
      (runsTo_pure _ (by rw [step_rmwWord_totalBits, step_rmwWord_totalBits, htot])
      ⟨(step_rmwWord_wordLen _ _ _ _).trans (step_rmwWord_wordLen _ _ _ _), rfl, fun q hq => by
      obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul (wordLen_short sd hsh ▸ hq)
      rw [step_rmwWord_flatBit_loMask _ ((step_rmwWord_wordLen e _ _ _).trans hlw ▸ hs2_lt) q,
        step_rmwWord_flatBit_full e (hlw.symm ▸ hs1_lt) q]
      by_cases hqs2 : q / wCell = s2 ∧ q % wCell < T
      · rw [ite_eq_left hqs2, testBit_and_two_pow_sub_one_lt _ T _ hqs2.2,
          testBit_readSlot_of_lt s hqr, ← hqs2.1, hqeq]
      · rw [ite_eq_right hqs2]
        by_cases hqs1 : q / wCell = s1
        · rw [ite_eq_left hqs1, testBit_readSlot_of_lt s hqr, ← hqs1, hqeq]
        · rw [ite_eq_right hqs1, flatBit_encode (by omega) sd s (lt_of_lt_mul_wordLen sd hq),
            swapIdx, swapWord_id_short sd hsh hqdiv hqs1 hqs2, hqeq], by
      rw [word_encode_short (by omega) sd s hsh (sd.slot1_lt_pred hlo), ite_eq_left rfl,
        step_rmwWord_word_of_ne e hne12.symm, word_encode_short (by omega) sd s hsh
        (sd.slot2_lt_pred hlo), ite_eq_right hne12.symm, ite_eq_left rfl, maskUpdate_and_lo,
        readSlot_and_tail_eq s wCell, wordLen_short sd hsh, show L - 1 + 1 = L by omega]⟩))))

private theorem unswap_spec_not_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 2 ≤ s.bitLen / wCell)
    (hsh : isShort wCell sd s.bitLen = false) :
    let e := encode wCell (by omega) sd s
    let lw := wordLen wCell sd s.bitLen
    RunsTo e (unswap wCell sd s.bitLen) s.bitLen fun e' buf => e'.wordLen = lw ∧
      e'.bitLen = bitLen wCell sd s.bitLen ∧ (∀ q < wCell * lw, e'.flatBit q = s.bit q) ∧
      buf = ⟨s.readSlot wCell lw, s.readSlot wCell (lw + 1)⟩ := by
  let e := encode wCell (by omega) sd s
  let L := s.bitLen / wCell
  let T := s.bitLen % wCell
  let s1 := sd.slot1 L
  have hT : T < wCell := Nat.mod_lt _ (by omega)
  obtain ⟨hs1_lt, _⟩ := slots_lt_wordLen sd hlo
  rw [wordLen_not_short sd hsh] at hs1_lt
  have hlw : e.wordLen = L := wordLen_not_short sd hsh
  have hbe : e.bitLen = T := bitLen_not_short sd hsh
  have htot : e.totalBits = s.bitLen := encode_totalBits wCell (by omega) sd s
  have hb0_eq : (Nat.ofBits fun k : Fin T => e.flatBit (wCell * e.wordLen + 0 + k.val)) =
      s.readSlot wCell s1 &&& (2 ^ T - 1) :=
    ofBits_encode_extra (by omega) sd s 0 T s1 fun k => by
      rw [Nat.zero_add, extraBit_encode_not_short (by omega) sd s hsh k.isLt]
  rw [unswap, ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]
  refine runsTo_rmwBits_read (by rw [hbe, Nat.zero_add])
    (hb0_eq ▸ runsTo_rmwWord (hlw ▸ hs1_lt) (two_pow_sub_one_lt_two_pow hT.le)
      (fits_and_loMask _ T hT.le) (runsTo_pure _
      ((step_rmwWord_totalBits e _ _ _).trans htot).le
      ⟨step_rmwWord_wordLen _ _ _ _, rfl, fun q hq => by
      obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul (wordLen_not_short sd hsh ▸ hq)
      rw [step_rmwWord_flatBit_loMask e (hlw.symm ▸ hs1_lt) q]
      by_cases hqs1 : q / wCell = s1 ∧ q % wCell < T
      · rw [ite_eq_left hqs1, testBit_and_two_pow_sub_one_lt _ T _ hqs1.2,
          testBit_readSlot_of_lt s hqr, ← hqs1.1, hqeq]
      · rw [ite_eq_right hqs1, flatBit_encode (by omega) sd s (lt_of_lt_mul_wordLen sd hq),
          swapIdx, swapWord_id_not_short sd hsh hqdiv hqs1, hqeq], by
      rw [word_encode_not_short (by omega) sd s hsh (by omega : s1 < L), ite_eq_left rfl,
        maskUpdate_and_lo, readSlot_and_tail_eq s wCell, wordLen_not_short sd hsh,
        s.readSlot_eq_zero_of_gt (by omega : L < L + 1)]⟩))

private theorem unswap_spec {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 2 ≤ s.bitLen / wCell) (hhi : s.bitLen / wCell ≤ 2 ^ K) :
    let e := encode wCell (by omega) sd s
    let lw := wordLen wCell sd s.bitLen
    RunsTo e (unswap wCell sd s.bitLen) s.bitLen fun e' buf =>
      e'.wordLen = lw ∧ e'.bitLen = bitLen wCell sd s.bitLen ∧
      (∀ q < wCell * lw, e'.flatBit q = s.bit q) ∧
      buf = ⟨s.readSlot wCell lw, s.readSlot wCell (lw + 1)⟩ := by
  cases hsh : isShort wCell sd s.bitLen with
  | true => exact unswap_spec_short hw sd s hlo hhi hsh
  | false => exact unswap_spec_not_short hw sd s hlo hsh

private theorem resizeTapes_cost {wCell : ℕ} (e : SplitTape.State wCell) (lw₀ lb₀ lw₁ lb₁ : ℕ) :
    let hist := (SplitTape.spec wCell).clientHistory e (resizeTapes lw₀ lb₀ lw₁ lb₁)
    let c := (lw₀ - lw₁) + (lb₀ - lb₁) + (lw₁ - lw₀) + (lb₁ - lb₀)
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist = c ∧ hist.length = c := by
  have hc : ∀ (o : SplitOp), o.opWeight = 1 → ∀ t : SplitTape.State wCell,
      (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) t
        ((SplitTape.spec wCell).clientHistory t (SplitTape.call o)) = 1 ∧
      ((SplitTape.spec wCell).clientHistory t (SplitTape.call o)).length = 1 := fun o ho t =>
    ⟨by rw [show (SplitTape.spec wCell).clientHistory t (SplitTape.call o) = [o] from rfl,
      StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, ho, Nat.add_zero], rfl⟩
  simp only [resizeTapes, client_simps, List.length_append]
  obtain ⟨hc1, hl1⟩ := SplitTape.repeatProg_call_cost e _ (lw₀ - lw₁) 1 _ (hc .releaseWord rfl)
  obtain ⟨hc2, hl2⟩ := SplitTape.repeatProg_call_cost _ _ (lb₀ - lb₁) 1 _ (hc .releaseBit rfl)
  obtain ⟨hc3, hl3⟩ := SplitTape.repeatProg_call_cost _ _ (lw₁ - lw₀) 1 _ (hc .allocWord rfl)
  obtain ⟨hc4, hl4⟩ := SplitTape.repeatProg_call_cost _ _ (lb₁ - lb₀) 1 _ (hc .allocBit rfl)
  rw [hc1, hc2, hc3, hc4, hl1, hl2, hl3, hl4]
  omega

private theorem resizeTapes_spec {wCell : ℕ} (e : SplitTape.State wCell)
    {lw₀ lb₀ lw₁ lb₁ : ℕ} (hlw : e.wordLen = lw₀) (hlb : e.bitLen = lb₀) (hlt : lb₁ < 2 * wCell) :
    RunsTo e (resizeTapes lw₀ lb₀ lw₁ lb₁)
      (max (wCell * lw₀ + lb₀) (wCell * lw₁ + lb₁)) fun e' _ =>
        e'.wordLen = lw₁ ∧ e'.bitLen = lb₁ ∧
          ∀ q < wCell * min lw₀ lw₁, e'.flatBit q = e.flatBit q := by
  obtain ⟨h1v, h1wl, h1w, h1b, h1pk⟩ :=
    SplitTape.repeatProg_releaseWord e (n := lw₀ - lw₁) (hlw ▸ Nat.sub_le lw₀ lw₁)
  let e1 := (SplitTape.spec wCell).clientState e
    (SplitTape.repeatProg (SplitTape.call .releaseWord) (lw₀ - lw₁))
  have he1_bl : e1.bitLen = lb₀ := (congrArg (·.frontier) h1b).trans hlb
  have he1_wl : e1.wordLen = lw₀ - (lw₀ - lw₁) := h1wl.trans (congrArg (· - _) hlw)
  obtain ⟨h2v, h2w, h2bl, _, h2pk⟩ :=
    SplitTape.repeatProg_releaseBit e1 (n := lb₀ - lb₁) (he1_bl ▸ Nat.sub_le lb₀ lb₁)
  let e2 := (SplitTape.spec wCell).clientState e1
    (SplitTape.repeatProg (SplitTape.call .releaseBit) (lb₀ - lb₁))
  have he2_wl : e2.wordLen = min lw₀ lw₁ := ((congrArg (·.frontier) h2w).trans he1_wl).trans
    (by omega)
  have he2_bl : e2.bitLen = min lb₀ lb₁ := h2bl.trans (he1_bl ▸ by omega)
  obtain ⟨h3v, h3wl, h3w, h3b, h3pk⟩ := SplitTape.repeatProg_allocWord e2 (lw₁ - lw₀)
  let e3 := (SplitTape.spec wCell).clientState e2
    (SplitTape.repeatProg (SplitTape.call .allocWord) (lw₁ - lw₀))
  have he3_wl : e3.wordLen = lw₁ := h3wl.trans (he2_wl ▸ by omega)
  have he3_bl : e3.bitLen = min lb₀ lb₁ := (congrArg (·.frontier) h3b).trans he2_bl
  obtain ⟨h4v, h4w, h4bl, _, h4pk⟩ :=
    SplitTape.repeatProg_allocBit e3 (n := lb₁ - lb₀) (he3_bl ▸ by omega)
  let e4 := (SplitTape.spec wCell).clientState e3
    (SplitTape.repeatProg (SplitTape.call .allocBit) (lb₁ - lb₀))
  have hwl4 : e4.wordLen = lw₁ := (congrArg (·.frontier) h4w).trans he3_wl
  have hbl4 : e4.bitLen = lb₁ := h4bl.trans (he3_bl ▸ by omega)
  simp only [RunsTo, resizeTapes, client_simps, SplitTape.peakBits_bind]
  refine ⟨⟨h1v, h2v, h3v, h4v⟩, ?_, hwl4, hbl4, fun q hq => ?_⟩
  · dsimp only [SplitTape.State.totalBits] at *
    rw [h1pk, h2pk, h3pk, h4pk, hlw, hlb, he1_wl, he1_bl, he2_wl, he2_bl, he3_wl, he3_bl,
      show min lw₀ lw₁ + (lw₁ - lw₀) = lw₁ by omega]
    have hmul1 : wCell * (lw₀ - (lw₀ - lw₁)) ≤ wCell * lw₀ := Nat.mul_le_mul_left wCell (by omega)
    omega
  · obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul hq
    have hfl1 := e4.flatBit_word (hwl4 ▸ hqdiv.trans_le (Nat.min_le_right _ _)) hqr
    have hfl2 := e.flatBit_word (hlw ▸ hqdiv.trans_le (Nat.min_le_left _ _)) hqr
    rw [hqeq] at hfl1 hfl2
    rw [hfl1, hfl2]
    exact congrArg (·.testBit (q % wCell)) ((congrArg (·.mem (q / wCell)) h4w).trans ((h3w
      (q / wCell)).trans ((congrArg (·.mem (q / wCell)) h2w).trans (h1w (q / wCell) (hlw.symm ▸
      hqdiv.trans_le (by omega))))))

/-- `reswap` preserves both `wordLen` and `bitLen`. -/
theorem reswap_lens {wCell K M' : ℕ} (sd : Seed wCell K) (buf : TailBuf)
    (e : SplitTape.State wCell) :
    let e' := (SplitTape.spec wCell).clientState e (reswap wCell sd M' buf)
    e'.wordLen = e.wordLen ∧ e'.bitLen = e.bitLen := by
  dsimp only [reswap]
  by_cases hsh : isShort wCell sd M' = true
  · simp only [ite_eq_left hsh, client_simps]
    obtain ⟨hw1, hb1⟩ := ite_rmwWord_lens True (sd.slot1 (M' / wCell)) (2 ^ wCell - 1) buf.lo e
    obtain ⟨hw2, hb2⟩ := ite_rmwWord_lens True (sd.slot2 (M' / wCell)) (2 ^ (M' % wCell) - 1)
      buf.hi _
    obtain ⟨hw3, hb3⟩ := SplitTape.rmwBits_lens _ 0 wCell (2 ^ wCell - 1) _
    obtain ⟨hw4, hb4⟩ := SplitTape.rmwBits_lens _ wCell (M' % wCell) (2 ^ (M' % wCell) - 1) _
    exact ⟨(hw4.trans hw3).trans (hw2.trans hw1), (hb4.trans hb3).trans (hb2.trans hb1)⟩
  · simp only [ite_eq_right hsh, client_simps]
    obtain ⟨hw1, hb1⟩ := ite_rmwWord_lens True (sd.slot1 (M' / wCell))
      (2 ^ (M' % wCell) - 1) buf.lo e
    obtain ⟨hw2, hb2⟩ := SplitTape.rmwBits_lens _ 0 (M' % wCell) (2 ^ (M' % wCell) - 1) _
    exact ⟨hw2.trans hw1, hb2.trans hb1⟩

private theorem reswap_cost {wCell K : ℕ} (e : SplitTape.State wCell) (sd : Seed wCell K)
    (M' : ℕ) (buf : TailBuf) :
    let hist := (SplitTape.spec wCell).clientHistory e (reswap wCell sd M' buf)
    let c := (if isShort wCell sd M' then 2 else 1) + bitLen wCell sd M'
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist = c ∧ hist.length = c := by
  have hcall : ∀ (t : SplitTape.State wCell) (o : SplitOp),
      (SplitTape.spec wCell).clientHistory t (SplitTape.call o) = [o] := fun _ _ => rfl
  have hrun : ∀ (t : SplitTape.State wCell) (o : SplitOp),
      ((SplitTape.spec wCell).run t [o]).1 = (SplitTape.step wCell t o).1 := fun _ _ => rfl
  by_cases hsh : isShort wCell sd M' = true
  · simp only [reswap, bitLen, hsh, ↓reduceIte, client_simps, hcall, hrun, List.length_append]
    repeat rw [clientState_call]
    rw [StateTransitionSpec.run_runClient]
    obtain ⟨hc1, _, hl1, _⟩ := SplitTape.rmwBits_cost _ 0 wCell (2 ^ wCell - 1) _
    obtain ⟨hc2, _, hl2, _⟩ := SplitTape.rmwBits_cost _ wCell (M' % wCell) (2 ^ (M' % wCell) - 1) _
    rw [hc1, hc2, hl1, hl2]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      List.length_cons, List.length_nil, SplitOp.opWeight, SplitOp.accessWeight,
      SplitOp.resizeWeight]
    omega
  · simp only [reswap, bitLen, ite_eq_right hsh, client_simps, hcall, hrun, List.length_append]
    repeat rw [clientState_call]
    obtain ⟨hc1, _, hl1, _⟩ := SplitTape.rmwBits_cost _ 0 (M' % wCell) (2 ^ (M' % wCell) - 1) _
    rw [hc1, hl1]
    simp only [StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
      List.length_cons, List.length_nil, SplitOp.opWeight, SplitOp.accessWeight,
      SplitOp.resizeWeight]
    omega

private theorem reswap_spec_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s' : TailedSpace.State) (e : SplitTape.State wCell) (hlo : 2 ≤ s'.bitLen / wCell)
    (hhi : s'.bitLen / wCell ≤ 2 ^ K) (hlw : e.wordLen = wordLen wCell sd s'.bitLen)
    (hlb : e.bitLen = bitLen wCell sd s'.bitLen)
    (hflat : ∀ q < wCell * wordLen wCell sd s'.bitLen, e.flatBit q = s'.bit q)
    (hsh : isShort wCell sd s'.bitLen = true) :
    let lw' := wordLen wCell sd s'.bitLen
    RunsTo e (reswap wCell sd s'.bitLen ⟨s'.readSlot wCell lw', s'.readSlot wCell (lw' + 1)⟩)
      s'.bitLen fun e' _ => e' = encode wCell (by omega) sd s' := by
  let L' := s'.bitLen / wCell
  let T' := s'.bitLen % wCell
  let s1 := sd.slot1 L'
  let s2 := sd.slot2 L'
  have hT := Nat.mod_lt s'.bitLen (by omega : 0 < wCell)
  have h4 := four_le_div_of_isShort hw sd hsh
  have hne12 := sd.slot1_ne_slot2 (by omega) hhi
  obtain ⟨hs1_lt, hs2_lt⟩ := slots_lt_wordLen sd hlo
  have hlw_eq := wordLen_short sd hsh
  have hs1_lt' : s1 < L' := (hlw_eq ▸ hs1_lt).trans_le (Nat.sub_le _ 1)
  have hs2_lt' : s2 < L' := (hlw_eq ▸ hs2_lt).trans_le (Nat.sub_le _ 1)
  let e1 := (SplitTape.step wCell e (.rmwWord s1 (2 ^ wCell - 1) (s'.readSlot wCell (L' - 1)))).1
  let e2 := (SplitTape.step wCell e1 (.rmwWord s2 (2 ^ T' - 1) (s'.readSlot wCell L'))).1
  have hw1 : e1.wordLen = wordLen wCell sd s'.bitLen := (step_rmwWord_wordLen e _ _ _).trans hlw
  have hw2 : e2.wordLen = L' - 1 := (step_rmwWord_wordLen e1 _ _ _).trans (hw1.trans hlw_eq)
  have hb2 : e2.bitLen = wCell + T' := hlb.trans (bitLen_short sd hsh)
  dsimp only [reswap]
  rw [ite_eq_left hsh, hlw_eq, show L' - 1 + 1 = L' by omega]
  have hst3 := SplitTape.rmwBits_lens e2 0 wCell (2 ^ wCell - 1) (e.word s1)
  refine runsTo_rmwWord (hlw.symm ▸ hs1_lt) (two_pow_sub_one_lt_two_pow le_rfl)
    (s'.readSlot_fits wCell _) (runsTo_rmwWord (hw1 ▸ hs2_lt)
    (two_pow_sub_one_lt_two_pow hT.le) (s'.readSlot_fits wCell _)
    (runsTo_rmwBits (by omega : 0 + wCell ≤ e2.bitLen)
    (runsTo_rmwBits_encode (by omega) sd s' _ wCell T' (2 ^ T' - 1) (e1.word s2)
    (hst3.2.trans hb2).ge (hst3.1.trans (hw2.trans hlw_eq.symm))
    (hst3.2.trans (hb2.trans (bitLen_short sd hsh).symm)) fun q hq => by
    rw [hst3.1, hw2, rmwBits_flatBit e2 _ _ _ _ (by omega : 0 + wCell ≤ e2.bitLen) q,
      step_rmwWord_flatBit_loMask e1 (hw1 ▸ hs2_lt) q,
      step_rmwWord_flatBit_full e (hlw.symm ▸ hs1_lt) q, hw2, Nat.add_zero]
    have hdm : wCell * L' + T' = s'.bitLen := Nat.div_add_mod s'.bitLen wCell
    by_cases hqw : q < wCell * (L' - 1)
    · obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul hqw
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hqs2 : q / wCell = s2 ∧ q % wCell < T'
      · rw [ite_eq_left hqs2, testBit_readSlot_of_lt s' hqr, swapIdx, hqs2.1,
          swapWord_s2_short sd hsh hne12 (hlw_eq ▸ hs2_lt) hqs2.2]
      · rw [ite_eq_right hqs2]
        by_cases hqs1 : q / wCell = s1
        · rw [ite_eq_left hqs1, testBit_readSlot_of_lt s' hqr, swapIdx, hqs1,
            swapWord_s1_short sd hsh]
        · rw [ite_eq_right hqs1, hflat q (hlw_eq ▸ hqw), swapIdx, swapWord_id_short sd hsh hqdiv
            hqs1 hqs2, hqeq]
    · have hqr := Nat.mod_lt q (by omega : 0 < wCell)
      have hmp := mul_pred_add wCell L' (by omega)
      by_cases hqb1 : q < wCell * (L' - 1) + wCell
      · obtain ⟨hqdiv, hqmod⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) hqb1
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, hqb1,
            (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true (hqmod ▸ hqr))⟩, ← hqmod,
          testBit_word_of_flatBit e s' (hlw.symm ▸ hs1_lt) hqr (hlw ▸ hflat), swapIdx,
          hqdiv, swapWord_pred_short sd hsh (hlw_eq ▸ hs1_lt).ne', hqmod]
      · obtain ⟨hqdiv, hqmod⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt (hmp ▸ hqb1)) (by omega)
        have hqt : q - wCell * L' < T' := by omega
        rw [hmp, ite_eq_left ⟨by omega, by omega,
            (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hqt)⟩, ← hqmod,
          step_rmwWord_word_of_ne e hne12.symm, testBit_word_of_flatBit e s' (hlw.symm ▸ hs2_lt)
          ((hqmod ▸ hqt).trans hT) (hlw ▸ hflat), swapIdx, hqdiv, swapWord_tail_short sd hsh
          hlo hs1_lt'.ne' hs2_lt'.ne' (hqmod ▸ hqt), hqmod])))

private theorem reswap_spec_not_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s' : TailedSpace.State) (e : SplitTape.State wCell) (hlo : 2 ≤ s'.bitLen / wCell)
    (hlw : e.wordLen = wordLen wCell sd s'.bitLen)
    (hlb : e.bitLen = bitLen wCell sd s'.bitLen)
    (hflat : ∀ q < wCell * wordLen wCell sd s'.bitLen, e.flatBit q = s'.bit q)
    (hsh : isShort wCell sd s'.bitLen = false) :
    let lw' := wordLen wCell sd s'.bitLen
    RunsTo e (reswap wCell sd s'.bitLen ⟨s'.readSlot wCell lw', s'.readSlot wCell (lw' + 1)⟩)
      s'.bitLen fun e' _ => e' = encode wCell (by omega) sd s' := by
  let L' := s'.bitLen / wCell
  let T' := s'.bitLen % wCell
  let s1 := sd.slot1 L'
  have hT := Nat.mod_lt s'.bitLen (by omega : 0 < wCell)
  obtain ⟨hs1_lt, _⟩ := slots_lt_wordLen sd hlo
  have hlw_eq := wordLen_not_short sd hsh
  have hbl_eq : e.bitLen = T' := hlb.trans (bitLen_not_short sd hsh)
  have hs1_lt' : s1 < L' := (hs1_lt : s1 < wordLen wCell sd s'.bitLen).trans_eq hlw_eq
  let e1 := (SplitTape.step wCell e (.rmwWord s1 (2 ^ T' - 1) (s'.readSlot wCell L'))).1
  have he1_wl : e1.wordLen = L' := (step_rmwWord_wordLen _ _ _ _).trans (hlw.trans hlw_eq)
  dsimp only [reswap]
  rw [ite_eq_right (hsh.symm ▸ Bool.false_ne_true), hlw_eq]
  refine runsTo_rmwWord (hlw.symm ▸ hs1_lt) (two_pow_sub_one_lt_two_pow hT.le)
    (s'.readSlot_fits wCell L') (runsTo_rmwBits_encode (by omega) sd s' e1 0 T'
    (2 ^ T' - 1) (e.word s1) (by
      rw [Nat.zero_add]
      exact hbl_eq.ge)
    (he1_wl.trans hlw_eq.symm) hlb fun q hq => by
    rw [step_rmwWord_flatBit_loMask e (hlw.symm ▸ hs1_lt) q, he1_wl, Nat.add_zero]
    have hdm : wCell * L' + T' = s'.bitLen := Nat.div_add_mod s'.bitLen wCell
    by_cases hqw : q < wCell * L'
    · obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul hqw
      rw [ite_eq_right (by omega)]
      by_cases hqs1 : q / wCell = s1 ∧ q % wCell < T'
      · rw [ite_eq_left hqs1, testBit_readSlot_of_lt s' hqr, swapIdx, swapWord,
          ite_eq_right (hsh.symm ▸ Bool.false_ne_true), ite_eq_left hqs1]
      · rw [ite_eq_right hqs1, hflat q (hlw_eq ▸ hqw), swapIdx,
          swapWord_id_not_short sd hsh hqdiv hqs1, hqeq]
    · obtain ⟨hqdiv, hqmod⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) (by omega)
      have hqt : q - wCell * L' < T' := by omega
      rw [ite_eq_left ⟨Nat.le_of_not_lt hqw, by omega, by
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true hqt]⟩, ← hqmod,
        testBit_word_of_flatBit e s' (hlw.symm ▸ hs1_lt) ((hqmod ▸ hqt).trans hT)
          (hlw ▸ hflat), swapIdx, hqdiv, swapWord_tail_not_short sd hsh hs1_lt'.ne'
          (hqmod ▸ hqt), hqmod])

private theorem reswap_spec {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s' : TailedSpace.State) (e : SplitTape.State wCell) (hlo : 2 ≤ s'.bitLen / wCell)
    (hhi : s'.bitLen / wCell ≤ 2 ^ K) (hlw : e.wordLen = wordLen wCell sd s'.bitLen)
    (hlb : e.bitLen = bitLen wCell sd s'.bitLen)
    (hflat : ∀ q < wCell * wordLen wCell sd s'.bitLen, e.flatBit q = s'.bit q) :
    let lw' := wordLen wCell sd s'.bitLen
    RunsTo e (reswap wCell sd s'.bitLen ⟨s'.readSlot wCell lw', s'.readSlot wCell (lw' + 1)⟩)
      s'.bitLen fun e' _ => e' = encode wCell (by omega) sd s' := by
  cases hsh : isShort wCell sd s'.bitLen with
  | true => exact reswap_spec_short hw sd s' e hlo hhi hlw hlb hflat hsh
  | false => exact reswap_spec_not_short hw sd s' e hlo hlw hlb hflat hsh

private theorem origSlotFrom_eq_readSlot {wCell K M' : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 2 ≤ s.bitLen / wCell) (hstep : ResizeStep wCell s.bitLen M')
    {j : ℕ} (hj : wordLen wCell sd M' ≤ j) :
    origSlotFrom (wordLen wCell sd s.bitLen) (s.readSlot wCell (wordLen wCell sd s.bitLen - 1))
        ⟨s.readSlot wCell (wordLen wCell sd s.bitLen),
          s.readSlot wCell (wordLen wCell sd s.bitLen + 1)⟩ j &&&
        (2 ^ slotWidth wCell M' j - 1) =
      (s.resize M').readSlot wCell j := by
  let lw₀ := wordLen wCell sd s.bitLen
  obtain ⟨hd, _⟩ := wordLen_diff_le_one sd hstep
  have h1 := wordLen_pos sd hlo
  have hle : s.bitLen / wCell ≤ lw₀ + 1 := by
    dsimp only [lw₀, wordLen]
    split_ifs <;> omega
  rw [TailedSpace.State.readSlot_resize]
  dsimp only [origSlotFrom]
  split_ifs with hc1 hc2 hc3
  · rw [show lw₀ - 1 = j by omega]
  · rw [hc2]
  · rw [hc3]
  · rw [Nat.zero_and, s.readSlot_eq_zero_of_gt (by omega), Nat.zero_and]

private theorem slowResize_origSlot_eq {wCell K M' : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) (e1 : SplitTape.State wCell) (hlo : 2 ≤ s.bitLen / wCell)
    (hstep : ResizeStep wCell s.bitLen M') (he1w : e1.wordLen = wordLen wCell sd s.bitLen)
    (he1f : ∀ q < wCell * wordLen wCell sd s.bitLen, e1.flatBit q = s.bit q)
    {wPrev j : ℕ} (hj : wordLen wCell sd M' ≤ j)
    (hwp : wordLen wCell sd M' < wordLen wCell sd s.bitLen →
      wPrev = e1.word (wordLen wCell sd s.bitLen - 1)) :
    origSlotFrom (wordLen wCell sd s.bitLen) wPrev
        ⟨s.readSlot wCell (wordLen wCell sd s.bitLen),
          s.readSlot wCell (wordLen wCell sd s.bitLen + 1)⟩ j &&&
        (2 ^ slotWidth wCell M' j - 1) =
      (s.resize M').readSlot wCell j := by
  let lw₀ := wordLen wCell sd s.bitLen
  have h1 := wordLen_pos sd hlo
  by_cases hlt : wordLen wCell sd M' < lw₀
  · have hw_eq : wPrev = s.readSlot wCell (lw₀ - 1) := (hwp hlt).trans (word_eq_readSlot_of_flatBit
      e1 s (he1w.symm ▸ Nat.sub_lt h1 Nat.one_pos) (he1w ▸ he1f))
    exact hw_eq ▸ origSlotFrom_eq_readSlot sd s hlo hstep hj
  · dsimp only [origSlotFrom]
    rw [ite_eq_right (by omega : j + 1 ≠ lw₀), ← origSlotFrom_eq_readSlot sd s hlo hstep hj,
      origSlotFrom, ite_eq_right (by omega : j + 1 ≠ lw₀)]

private theorem slowResize_spec {wCell K M' : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen) (hv' : ValidLen wCell K M')
    (hstep : ResizeStep wCell s.bitLen M') :
    let e := encode wCell (by omega) sd s
    let p := slowResize wCell sd s.bitLen M'
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (SplitTape.spec wCell).clientState e p = encode wCell (by omega) sd (s.resize M') ∧
      SplitTape.peakBits wCell p e ≤ max s.bitLen M' := by
  obtain ⟨hlo, hhi, _⟩ := hv
  obtain ⟨hlo', hhi', _⟩ := hv'
  let lw₀ := wordLen wCell sd s.bitLen
  let lw₁ := wordLen wCell sd M'
  obtain ⟨_, _⟩ := wordLen_diff_le_one sd hstep
  refine resizeOk_of_runsTo (p := slowResize wCell sd s.bitLen M') (pk := max s.bitLen M') ?_
    le_rfl
  dsimp only [slowResize]
  refine RunsTo.bind_pk (unswap_spec hw sd s hlo hhi) (le_max_left _ _)
      fun e1 buf ⟨he1w, he1b, he1f, hbuf⟩ =>
    RunsTo.ite_bind (lw₁ < lw₀) _ _ _ _ _ _ (RunsTo.bind_pk (RunsTo.ite_rmwWord (lw₁ < lw₀) e1
        (lw₀ - 1) 0 0 (fun _ => ⟨he1w ▸ Nat.sub_lt (wordLen_pos sd hlo) Nat.one_pos,
          fits_zero _, fits_zero _⟩)) ((totalBits_eq_of_lens he1w he1b).symm ▸ le_max_left _ _)
        fun e2 wPrev ⟨he2w, he2b, he2f, hwPrev⟩ =>
      RunsTo.bind_pk (resizeTapes_spec e2 (lw₀ := lw₀) (lb₀ := bitLen wCell sd s.bitLen)
          (he2w.trans he1w) (he2b.trans he1b) (bitLen_lt (by omega : 1 ≤ wCell) sd M'))
          (by rw [mul_wordLen_add_bitLen, mul_wordLen_add_bitLen]) fun e3 _ ⟨he3w, he3b, he3f⟩ =>
      RunsTo.ite_bind (lw₀ < lw₁) _ _ _ _ _ _ (RunsTo.bind_pk (RunsTo.ite_rmwWord (lw₀ < lw₁) e3
          lw₀ (2 ^ wCell - 1) buf.lo (fun hlt => ⟨he3w ▸ hlt, two_pow_sub_one_lt_two_pow le_rfl,
            hbuf ▸ s.readSlot_fits wCell lw₀⟩))
          ((totalBits_eq_of_lens he3w he3b).symm ▸ le_max_right _ _)
          fun e4 _ ⟨he4w, he4b, he4f, _⟩ => by
        have hflat : ∀ q < wCell * lw₁, e4.flatBit q = (s.resize M').bit q := fun q hq => by
          obtain ⟨hqdiv, hqr, hqeq⟩ := div_mod_lt_of_lt_mul hq
          rw [he4f q, TailedSpace.State.bit_resize s M' q]
          by_cases hlt : q < wCell * min lw₀ lw₁
          · have hqdiv_lt := lt_min_iff.mp (div_mod_lt_of_lt_mul hlt).1
            rw [ite_eq_right (fun _ => by omega), he3f q hlt, he2f q, ite_eq_right fun h =>
                Bool.false_ne_true (Nat.zero_testBit (q % wCell) ▸ h.2.2), he1f q (hlt.trans_le
                (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))),
              ite_eq_left (lt_of_lt_mul_wordLen sd hq)]
          · have hmin_le : min lw₀ lw₁ ≤ q / wCell := (Nat.le_div_iff_mul_le (by omega)).mpr
              (Nat.mul_comm wCell _ ▸ Nat.le_of_not_lt hlt)
            have hq_lw₀ : lw₀ < lw₁ ∧ q / wCell = lw₀ := by omega
            dsimp only [lw₀] at hq_lw₀
            rw [ite_eq_left ⟨hq_lw₀.1, hq_lw₀.2, by
                rw [Nat.testBit_two_pow_sub_one, decide_eq_true hqr]⟩, hbuf,
              TailedSpace.State.testBit_readSlot, slotWidth]
            simp only [lt_min_iff, and_iff_right hqr, Nat.lt_sub_iff_add_lt]
            rw [← hq_lw₀.2, Nat.mul_comm (q / wCell) wCell, Nat.add_comm (q % wCell),
              Nat.div_add_mod, ite_eq_left (lt_of_lt_mul_wordLen sd hq)]
            by_cases hqb : q < s.bitLen
            · rw [ite_eq_left hqb]
            · rw [ite_eq_right hqb, s.bit_eq_false_of_ge (Nat.le_of_not_lt hqb)]
        have hres := (reswap_spec hw sd (s.resize M') e4 hlo' hhi' (he4w.trans he3w)
          (he4b.trans he3b) hflat).weaken (le_max_right s.bitLen M') fun _ _ h => h
        rw [hbuf, slowResize_origSlot_eq sd s e1 hlo hstep he1w he1f le_rfl hwPrev,
          slowResize_origSlot_eq sd s e1 hlo hstep he1w he1f (Nat.le_succ _) hwPrev]
        exact hres.weaken le_rfl fun e5 _ he5 => ⟨he5 ▸ rfl, he5 ▸ rfl, fun q hq =>
          he5 ▸ flatBit_encode (by omega) sd (s.resize M') hq⟩))

private theorem swapIdx_fast_succ_wrap {wCell K A : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hv : ValidLen wCell K A) (hf : isFastResize wCell sd A (A + 1) = true)
    (ht : A % wCell = wCell - 1) :
    let slot := if isShort wCell sd A then sd.slot2 (A / wCell) else sd.slot1 (A / wCell)
    wordLen wCell sd (A + 1) = wordLen wCell sd A ∧
      bitLen wCell sd (A + 1) = bitLen wCell sd A + 1 ∧
      slot < wordLen wCell sd A ∧ bitLen wCell sd A + 1 < 2 * wCell ∧
      (∀ q < A, swapIdx wCell sd (A + 1) q =
        if q / wCell = slot ∧ q % wCell = A % wCell then A else swapIdx wCell sd A q) ∧
      swapIdx wCell sd (A + 1) A = slot * wCell + A % wCell := by
  obtain ⟨hlo, _, hst⟩ := hv
  obtain ⟨hs1_lt, _⟩ := slots_lt_wordLen sd hlo
  obtain ⟨hshA, hshB⟩ := isShort_wrap_of_tail_pred (by omega) sd hst ht
  obtain ⟨hdiv, hmod⟩ := div_mod_add_one_of_eq (by omega : 1 ≤ wCell) ht
  have hs1L : sd.slot1 (A / wCell) < A / wCell := wordLen_not_short sd hshA ▸ hs1_lt
  have hsc1' : sd.slot1 (A / wCell + 1) = sd.slot1 (A / wCell) := hdiv ▸ slot1_eq_of_fast sd hf
  refine ⟨(wordLen_short sd hshB).trans (by rw [hdiv, Nat.add_sub_cancel, wordLen_not_short sd
    hshA]), by
      rw [bitLen_short sd hshB, hmod, bitLen_not_short sd hshA, ht]
      omega,
    by simp only [hshA, Bool.false_eq_true, ↓reduceIte, wordLen_not_short sd hshA, hs1L], by
      rw [bitLen_not_short sd hshA, ht]
      omega, fun q hq => ?_, ?_⟩
  · simp only [hshA, Bool.false_eq_true, ↓reduceIte, ht]
    have hdmA := Nat.div_add_mod A wCell
    obtain ⟨_, hqr, hqeq⟩ := div_mod_lt_of_lt_mul
      (Nat.mul_succ wCell (A / wCell) ▸ by omega : q < wCell * (A / wCell + 1))
    have hneL : ¬ (q / wCell = A / wCell ∧ q % wCell = wCell - 1) := fun ⟨h1, h2⟩ => by
      have := h1 ▸ h2 ▸ hqeq
      have := Nat.mul_comm (A / wCell) wCell
      omega
    rw [swapIdx, swapIdx, swapWord, swapWord]
    simp only [hshA, hshB, Bool.false_eq_true, ↓reduceIte, hdiv, hmod, Nat.add_sub_cancel, hsc1',
      Nat.not_lt_zero, and_false]
    by_cases hqs1 : q / wCell = sd.slot1 (A / wCell)
    · by_cases hqr_last : q % wCell = wCell - 1
      · rw [ite_eq_left hqs1, ite_eq_left ⟨hqs1, hqr_last⟩, hqr_last, ← ht,
          Nat.mul_comm (A / wCell) wCell, Nat.div_add_mod]
      · rw [ite_eq_left hqs1, ite_eq_right fun h => hqr_last h.2, ht,
          ite_eq_left ⟨hqs1, (by omega : q % wCell < wCell - 1)⟩]
    · rw [ite_eq_right hqs1, ite_eq_right fun h : _ ∧ _ => hqs1 h.1,
        ite_eq_right fun h : _ ∧ _ => hqs1 h.1]
      by_cases hqL : q / wCell = A / wCell
      · rw [ite_eq_left hqL, ht,
          ite_eq_left ⟨hqL, Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hqr) fun h => hneL ⟨hqL, h⟩⟩]
      · rw [ite_eq_right hqL, ite_eq_right fun h : _ ∧ _ => hqL h.1]
  · simp only [swapIdx, swapWord, hshA, hshB, Bool.false_eq_true, ↓reduceIte, hdiv,
      Nat.add_sub_cancel, hsc1', ht, ite_eq_right hs1L.ne']

private theorem swapIdx_fast_succ_same {wCell K A : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hv : ValidLen wCell K A) (hf : isFastResize wCell sd A (A + 1) = true)
    (ht : A % wCell ≠ wCell - 1) :
    let slot := if isShort wCell sd A then sd.slot2 (A / wCell) else sd.slot1 (A / wCell)
    wordLen wCell sd (A + 1) = wordLen wCell sd A ∧
      bitLen wCell sd (A + 1) = bitLen wCell sd A + 1 ∧
      slot < wordLen wCell sd A ∧ bitLen wCell sd A + 1 < 2 * wCell ∧
      (∀ q < A, swapIdx wCell sd (A + 1) q =
        if q / wCell = slot ∧ q % wCell = A % wCell then A else swapIdx wCell sd A q) ∧
      swapIdx wCell sd (A + 1) A = slot * wCell + A % wCell := by
  obtain ⟨hlo, hhi, _⟩ := hv
  obtain ⟨hs1_lt, hs2_lt⟩ := slots_lt_wordLen sd hlo
  have hT := Nat.mod_lt A (by omega : 0 < wCell)
  obtain ⟨hdiv, hmod⟩ := div_mod_add_one_of_lt
    (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hT) ht)
  have hsh_eq := fast_isShort_eq sd hf (fun h => ht h.2) (by omega)
  have hlt_tail : ∀ q < A, (q / wCell = A / wCell ∧ q % wCell < A % wCell + 1) ↔
      (q / wCell = A / wCell ∧ q % wCell < A % wCell) := fun q hq =>
    ⟨fun ⟨hd, _⟩ => ⟨hd, by
      have := hd ▸ Nat.div_add_mod q wCell
      have := Nat.div_add_mod A wCell
      omega⟩, fun ⟨hd, hr⟩ => ⟨hd, Nat.lt_succ_of_lt hr⟩⟩
  have hlt_ne : ∀ q i, ¬ (q / wCell = i ∧ q % wCell = A % wCell) →
      ((q / wCell = i ∧ q % wCell < A % wCell + 1) ↔ (q / wCell = i ∧ q % wCell < A % wCell)) :=
    fun q i hne => ⟨fun ⟨hd, hr⟩ => ⟨hd, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) fun h =>
      hne ⟨hd, h⟩⟩, fun ⟨hd, hr⟩ => ⟨hd, Nat.lt_succ_of_lt hr⟩⟩
  cases hsh : isShort wCell sd A
  · have hshB := hsh_eq.symm.trans hsh
    have hs1L : sd.slot1 (A / wCell) < A / wCell := wordLen_not_short sd hsh ▸ hs1_lt
    refine ⟨(wordLen_not_short sd hshB).trans (hdiv.trans (wordLen_not_short sd hsh).symm),
      (bitLen_not_short sd hshB).trans (hmod.trans (congrArg (· + 1) (bitLen_not_short sd
        hsh).symm)), by simp only [Bool.false_eq_true, ↓reduceIte, wordLen_not_short sd hsh, hs1L],
      (bitLen_not_short sd hsh).symm ▸ by omega, fun q hq => ?_, by
        simp only [swapIdx, swapWord, hshB, Bool.false_eq_true, ↓reduceIte, hdiv, hmod,
          Nat.lt_succ_self, and_true, ite_eq_right hs1L.ne']⟩
    rw [swapIdx, swapIdx, swapWord, swapWord]
    simp only [hsh, hshB, Bool.false_eq_true, ↓reduceIte, hdiv, hmod]
    by_cases hqs1 : q / wCell = sd.slot1 (A / wCell) ∧ q % wCell = A % wCell
    · rw [ite_eq_left hqs1, ite_eq_left ⟨hqs1.1, by omega⟩, hqs1.2, Nat.mul_comm, Nat.div_add_mod]
    · simp only [ite_eq_right hqs1, hlt_tail q hq, hlt_ne q _ hqs1]
  · have hshB := hsh_eq.symm.trans hsh
    have h4 := four_le_div_of_isShort hw sd hsh
    have hne12 := sd.slot1_ne_slot2 (by omega) hhi
    rw [wordLen_short sd hsh] at hs1_lt hs2_lt
    refine ⟨(wordLen_short sd hshB).trans (hdiv.symm ▸ (wordLen_short sd hsh).symm),
      (bitLen_short sd hshB).trans (by rw [hmod, bitLen_short sd hsh, Nat.add_assoc]),
      by simp only [↓reduceIte, wordLen_short sd hsh, hs2_lt],
      (bitLen_short sd hsh).symm ▸ by omega, fun q hq => ?_, by
        simp only [swapIdx, swapWord, hshB, ↓reduceIte, hdiv, hmod, Nat.lt_succ_self, and_true,
          ite_eq_right (by omega : A / wCell ≠ sd.slot1 (A / wCell)),
          ite_eq_right (by omega : A / wCell ≠ A / wCell - 1),
          ite_eq_right (by omega : A / wCell ≠ sd.slot2 (A / wCell))]⟩
    rw [swapIdx, swapIdx, swapWord, swapWord]
    simp only [hsh, hshB, ↓reduceIte, hdiv, hmod]
    by_cases hqs2 : q / wCell = sd.slot2 (A / wCell) ∧ q % wCell = A % wCell
    · rw [ite_eq_left hqs2, ite_eq_right fun h => hne12 (h.symm.trans hqs2.1),
        ite_eq_right fun h => by omega, ite_eq_left ⟨hqs2.1, by omega⟩, hqs2.2, Nat.mul_comm,
        Nat.div_add_mod]
    · simp only [ite_eq_right hqs2, hlt_tail q hq, hlt_ne q _ hqs2]

private theorem swapIdx_fast_succ {wCell K A : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hv : ValidLen wCell K A) (hf : isFastResize wCell sd A (A + 1) = true) :
    let slot := if isShort wCell sd A then sd.slot2 (A / wCell) else sd.slot1 (A / wCell)
    wordLen wCell sd (A + 1) = wordLen wCell sd A ∧
      bitLen wCell sd (A + 1) = bitLen wCell sd A + 1 ∧
      slot < wordLen wCell sd A ∧ bitLen wCell sd A + 1 < 2 * wCell ∧
      (∀ q < A, swapIdx wCell sd (A + 1) q =
        if q / wCell = slot ∧ q % wCell = A % wCell then A else swapIdx wCell sd A q) ∧
      swapIdx wCell sd (A + 1) A = slot * wCell + A % wCell := by
  by_cases ht : A % wCell = wCell - 1
  · exact swapIdx_fast_succ_wrap hw sd hv hf ht
  · exact swapIdx_fast_succ_same hw sd hv hf ht

private theorem swapWord_slot_self {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hv : ValidLen wCell K M) :
    let slot := if isShort wCell sd M then sd.slot2 (M / wCell) else sd.slot1 (M / wCell)
    swapWord wCell sd M slot (M % wCell) = slot := by
  obtain ⟨hlo, hhi, _⟩ := hv
  obtain ⟨hs1_lt, hs2_lt⟩ := slots_lt_wordLen sd hlo
  cases hsh : isShort wCell sd M
  · dsimp only
    rw [ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]
    exact swapWord_id_not_short sd hsh (wordLen_not_short sd hsh ▸ hs1_lt) fun h =>
      Nat.lt_irrefl (M % wCell) h.2
  · have h4 := four_le_div_of_isShort hw sd hsh
    rw [wordLen_short sd hsh] at hs2_lt
    dsimp only
    simp only [↓reduceIte]
    exact swapWord_id_short sd hsh hs2_lt (sd.slot1_ne_slot2 (by omega) hhi).symm fun h =>
      Nat.lt_irrefl (M % wCell) h.2

private abbrev ResizeOk (wCell : ℕ) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) (M' : ℕ) (hw : 1 ≤ wCell) : Prop :=
  let e := encode wCell hw sd s
  let p := resizeClient wCell sd s.bitLen M'
  (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
    (SplitTape.spec wCell).clientState e p = encode wCell hw sd (s.resize M') ∧
    SplitTape.peakBits wCell p e ≤ max s.bitLen M'

private theorem testBit_one_shiftLeft (T k : ℕ) : (1 <<< T).testBit k = true ↔ k = T := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

private theorem fastAllocBit_spec {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen)
    (hf : isFastResize wCell sd s.bitLen (s.bitLen + 1) = true) :
    ResizeOk wCell sd s (s.bitLen + 1) (by omega) := by
  let M := s.bitLen
  let T := M % wCell
  let slot := if isShort wCell sd M then sd.slot2 (M / wCell) else sd.slot1 (M / wCell)
  let e := encode wCell (by omega) sd s
  obtain ⟨hwl, hbl, hsl_lt, hbl_lt, hsw, hswM⟩ := swapIdx_fast_succ hw sd hv hf
  have hew : e.wordLen = wordLen wCell sd M := rfl
  have htot : e.totalBits = M := encode_totalBits wCell (by omega) sd s
  have hT : T < wCell := Nat.mod_lt M (by omega)
  have hbl1 :
      (SplitTape.step wCell e (.rmwWord slot (1 <<< T) 0)).1.bitLen + 1 < 2 * wCell := hbl_lt
  have hb_step := step_allocBit_lens (SplitTape.step wCell e (.rmwWord slot (1 <<< T) 0)).1 hbl1
  have hlt2 : bitLen wCell sd M < (SplitTape.step wCell (SplitTape.step wCell e (.rmwWord slot
      (1 <<< T) 0)).1 .allocBit).1.bitLen :=
    hb_step.2.symm ▸ Nat.lt_succ_self _
  have hwl2 := hb_step.1.trans ((step_rmwWord_wordLen e _ _ _).trans hew)
  dsimp only [ResizeOk]
  rw [resizeClient, ite_eq_left hf, ite_eq_left rfl]
  refine resizeOk_of_runsTo (pk := M + 1) (runsTo_rmwWord (hew ▸ hsl_lt) (fits_one_shiftLeft hT)
    (fits_zero _) (runsTo_allocBit hbl1 (runsTo_rmwBit hlt2 Nat.one_lt_two
    (Nat.and_one_is_mod _ ▸ Nat.mod_lt _ Nat.two_pos) (runsTo_pure _
    (by rw [step_rmwBit_totalBits, step_allocBit_totalBits _ hbl1, step_rmwWord_totalBits, htot])
    ⟨hwl2.trans hwl.symm, (SplitTape.step_rmwBit_bitLen _ _ _ _).trans (hb_step.2.trans
      hbl.symm), fun q hq => by
      rw [step_rmwBit_flatBit _ hlt2 q, step_allocBit_flatBit, step_rmwWord_flatBit e
        (hew ▸ hsl_lt) q, hwl2]
      by_cases hqM : q = M
      · subst hqM
        rw [ite_eq_left ⟨(mul_wordLen_add_bitLen wCell sd M).symm, rfl⟩, hswM,
          TailedSpace.State.bit_resize _ _ _, ite_eq_left (Nat.lt_succ_of_lt (lt_of_lt_mul_wordLen
          sd (by simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hsl_lt hT))),
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero,
          (show (1 : ℕ).testBit 0 = true from rfl), Bool.and_true, testBit_encode_word (by omega)
          sd s hsl_lt hT, swapWord_slot_self hw sd hv, Nat.mul_comm slot wCell]
      · have hq_lt : q < M := by omega
        rw [ite_eq_right fun ⟨h, _⟩ => hqM (h.trans (mul_wordLen_add_bitLen wCell sd M)),
          hsw q hq_lt, TailedSpace.State.bit_resize _ _ _]
        by_cases hqs : q / wCell = slot ∧ q % wCell = T
        · rw [ite_eq_left hqs, ite_eq_left ⟨hqs.1, (testBit_one_shiftLeft _ _).mpr hqs.2⟩,
            Nat.zero_testBit, ite_eq_left (Nat.lt_succ_self M), s.bit_eq_false_of_ge le_rfl]
        · rw [ite_eq_right hqs, ite_eq_right fun ⟨h1, h2⟩ => hqs ⟨h1,
            (testBit_one_shiftLeft _ _).mp h2⟩, ite_eq_left ((swapIdx_lt sd hq_lt).trans
            (Nat.lt_succ_self _)), flatBit_encode (by omega) sd s hq_lt]⟩)))) (by omega)

private theorem fastReleaseBit_spec {wCell K M' : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hM : s.bitLen = M' + 1) (hv' : ValidLen wCell K M')
    (hf : isFastResize wCell sd s.bitLen M' = true) :
    ResizeOk wCell sd s M' (by omega) := by
  let T := M' % wCell
  let slot := if isShort wCell sd M' then sd.slot2 (M' / wCell) else sd.slot1 (M' / wCell)
  let e := encode wCell (by omega) sd s
  obtain ⟨hwl, hbl, hsl_lt, _, hsw, hswM⟩ :=
    swapIdx_fast_succ hw sd hv' (hM ▸ isFastResize_symm (by omega) sd ▸ hf)
  have hT : T < wCell := Nat.mod_lt M' (by omega)
  have htot : e.totalBits = M' + 1 := (encode_totalBits wCell (by omega) sd s).trans hM
  have hwlM : e.wordLen = wordLen wCell sd M' := (congrArg (wordLen wCell sd) hM).trans hwl
  have hblM : e.bitLen = bitLen wCell sd M' + 1 := (congrArg (bitLen wCell sd) hM).trans hbl
  have hf_lt : ∀ {b : ℕ}, b < 2 → Fits wCell (b <<< T) := fun {b} hb =>
    Nat.shiftLeft_eq b T ▸ (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos T)).trans_le
      (Nat.mul_comm 2 (2 ^ T) ▸ Nat.pow_succ 2 T ▸ Nat.pow_le_pow_right Nat.two_pos hT)
  have hbp : 1 ≤ (SplitTape.step wCell e (.rmwBit (bitLen wCell sd M') 0 0)).1.bitLen :=
    (SplitTape.step_rmwBit_bitLen e _ _ _).symm ▸ hblM ▸ Nat.le_add_left 1 _
  have htot1 : (SplitTape.step wCell e (.rmwBit (bitLen wCell sd M') 0 0)).1.totalBits = M' + 1 :=
    (step_rmwBit_totalBits e _ _ _).trans htot
  have htot2 : _ ≤ M' + 1 := (step_releaseBit_totalBits_le _).trans htot1.le
  dsimp only [ResizeOk]
  rw [resizeClient, ite_eq_left hf, ite_eq_right (by omega : M' ≠ s.bitLen + 1), ite_eq_left hM]
  refine resizeOk_of_runsTo (pk := M' + 1) (runsTo_rmwBit (hblM ▸ Nat.lt_succ_self _) (fits_zero _)
    (fits_zero _) (runsTo_releaseBit hbp htot1.le (runsTo_rmwWord (hwlM ▸ hsl_lt)
    (fits_one_shiftLeft hT) (hf_lt (Bool.toNat_lt _)) (runsTo_pure _
    ((step_rmwWord_totalBits _ _ _ _).trans_le htot2) ⟨(step_rmwWord_wordLen _ _ _ _).trans hwlM,
    by
      change (SplitTape.step wCell (SplitTape.step wCell e (.rmwBit (bitLen wCell sd M') 0 0)).1
        .releaseBit).1.bitLen = bitLen wCell sd M'
      rw [(step_releaseBit_lens _).2, SplitTape.step_rmwBit_bitLen e _ _ _, hblM,
        Nat.add_sub_cancel], fun q hq => by
      rw [step_rmwWord_flatBit _ (hwlM ▸ hsl_lt) q, step_releaseBit_flatBit _ (htot1 ▸ hq),
        step_rmwBit_flatBit e ((Nat.lt_succ_self _).trans_eq hblM.symm) q, ite_eq_right (fun h :
        q = wCell * e.wordLen + bitLen wCell sd M' ∧ (0 : ℕ).testBit 0 = true =>
        Bool.false_ne_true h.2), TailedSpace.State.bit_resize _ _ _, ite_eq_left (swapIdx_lt sd hq)]
      by_cases hqs : q / wCell = slot ∧ q % wCell = T
      · have hq_eq : slot * wCell + T = q := by rw [← hqs.1, ← hqs.2, Nat.mul_comm, Nat.div_add_mod]
        rw [ite_eq_left ⟨hqs.1, (testBit_one_shiftLeft _ _).mpr hqs.2⟩, hqs.2,
          Nat.testBit_shiftLeft, decide_eq_true (le_refl T), Bool.true_and, Nat.sub_self, (show
          ∀ b : Bool, b.toNat.testBit 0 = b from fun b => by cases b <;> rfl), ← e.flatBit_extra
          (bitLen wCell sd M'), show wCell * e.wordLen + bitLen wCell sd M' = M' by rw [hwlM,
          mul_wordLen_add_bitLen], flatBit_encode (by omega) sd s (by omega), hM, hswM, hq_eq,
          swapIdx, hqs.1, hqs.2, swapWord_slot_self hw sd hv', show (if isShort wCell sd M' = true
          then sd.slot2 (M' / wCell) else sd.slot1 (M' / wCell)) = slot from rfl, hq_eq]
      · rw [ite_eq_right fun ⟨h1, h2⟩ => hqs ⟨h1, (testBit_one_shiftLeft _ _).mp h2⟩,
          flatBit_encode (by omega) sd s (by omega), hM, hsw q hq, ite_eq_right hqs]⟩)))) (by omega)

private theorem swapIdx_add_wCell_not_short {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hlo : 2 ≤ M / wCell) (hf : isFastResize wCell sd M (M + wCell) = true)
    (hsh : isShort wCell sd M = false) :
    let L := M / wCell
    let T := M % wCell
    let s1 := sd.slot1 L
    isShort wCell sd (M + wCell) = false ∧
      wordLen wCell sd (M + wCell) = L + 1 ∧ bitLen wCell sd (M + wCell) = T ∧
      wordLen wCell sd M = L ∧ bitLen wCell sd M = T ∧
      sd.slot1 (L + 1) = s1 ∧ s1 < L ∧
      (∀ q < M + wCell, swapIdx wCell sd (M + wCell) q =
        if q < wCell * L then
          if q / wCell = s1 ∧ q % wCell < T then (L + 1) * wCell + q % wCell
          else swapIdx wCell sd M q
        else if q < wCell * (L + 1) then q
        else swapIdx wCell sd M (q - wCell)) := by
  have hw0 : 0 < wCell := by omega
  have hdiv : (M + wCell) / wCell = M / wCell + 1 := Nat.add_div_right M hw0
  have hmod : (M + wCell) % wCell = M % wCell := Nat.add_mod_right M wCell
  have hsh' : isShort wCell sd (M + wCell) = false :=
    (fast_isShort_eq sd hf (by omega) (by omega)).symm.trans hsh
  have hsc1 : sd.slot1 (M / wCell + 1) = sd.slot1 (M / wCell) := hdiv ▸ slot1_eq_of_fast sd hf
  have hs1L : sd.slot1 (M / wCell) < M / wCell :=
    wordLen_not_short sd hsh ▸ (slots_lt_wordLen sd hlo).1
  refine ⟨hsh', (wordLen_not_short sd hsh').trans hdiv, (bitLen_not_short sd hsh').trans hmod,
    wordLen_not_short sd hsh, bitLen_not_short sd hsh, hsc1, hs1L, fun q hq => ?_⟩
  have hqeq : q / wCell * wCell + q % wCell = q := by rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases hqw : q < wCell * (M / wCell)
  · obtain ⟨hqdiv, _, _⟩ := div_mod_lt_of_lt_mul hqw
    rw [ite_eq_left hqw]
    dsimp only [swapIdx, swapWord]
    simp only [hsh, hsh', Bool.false_eq_true, ↓reduceIte, hdiv, hmod, hsc1]
    by_cases hqs1 : q / wCell = sd.slot1 (M / wCell) ∧ q % wCell < M % wCell
    · rw [ite_eq_left hqs1, ite_eq_left hqs1, Nat.mul_comm (M / wCell + 1)]
    · rw [ite_eq_right hqs1, ite_eq_right hqs1, ite_eq_right hqs1,
        ite_eq_right (by omega : ¬ (q / wCell = M / wCell + 1 ∧ _)),
        ite_eq_right (by omega : ¬ (q / wCell = M / wCell ∧ _)), hqeq]
  · rw [ite_eq_right hqw]
    have hm1 : wCell * (M / wCell + 1) = wCell * (M / wCell) + wCell := Nat.mul_succ _ _
    by_cases hqw1 : q < wCell * (M / wCell + 1)
    · obtain ⟨hqdiv, _⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) (hm1 ▸ hqw1)
      rw [ite_eq_left hqw1, swapIdx, swapWord]
      simp only [hsh', Bool.false_eq_true, ↓reduceIte, hdiv, hmod, hsc1, hqdiv,
        ite_eq_right (fun h : M / wCell = sd.slot1 (M / wCell) ∧ q % wCell < M % wCell =>
          hs1L.ne' h.1), ite_eq_right (fun h : M / wCell = M / wCell + 1 ∧ q % wCell < M % wCell
            => by omega)]
      rw [← hqdiv, hqeq]
    · obtain ⟨hqdiv, hqdiv', hqrem, hqrem_lt⟩ :=
        div_mod_add_tail hw0 (hm1 ▸ Nat.le_of_not_lt hqw1) hq
      rw [ite_eq_right hqw1, swapIdx, swapIdx, swapWord, swapWord]
      simp only [hsh, hsh', Bool.false_eq_true, ↓reduceIte, hdiv, hmod, hsc1, hqdiv, hqdiv',
        true_and, ← hqrem, ite_eq_right (fun h : M / wCell + 1 = sd.slot1 (M / wCell) ∧
          q % wCell < M % wCell => by omega), ite_eq_left hqrem_lt, ite_eq_right (fun h :
          M / wCell = sd.slot1 (M / wCell) ∧ q % wCell < M % wCell => hs1L.ne' h.1)]

private theorem swapIdx_add_wCell_short {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hlo : 2 ≤ M / wCell) (hhi : M / wCell ≤ 2 ^ K)
    (hf : isFastResize wCell sd M (M + wCell) = true) (hsh : isShort wCell sd M = true) :
    let L := M / wCell
    let T := M % wCell
    let s1 := sd.slot1 L
    let s2 := sd.slot2 L
    isShort wCell sd (M + wCell) = true ∧ wordLen wCell sd (M + wCell) = L ∧
      bitLen wCell sd (M + wCell) = wCell + T ∧ wordLen wCell sd M = L - 1 ∧
      bitLen wCell sd M = wCell + T ∧ sd.slot1 (L + 1) = s1 ∧ sd.slot2 (L + 1) = s2 ∧
      s1 < L - 1 ∧ s2 < L - 1 ∧ s1 ≠ s2 ∧
      (∀ q < M + wCell, swapIdx wCell sd (M + wCell) q =
        if q < wCell * (L - 1) then
          if q / wCell = s1 then L * wCell + q % wCell
          else if q / wCell = s2 ∧ q % wCell < T then (L + 1) * wCell + q % wCell
          else swapIdx wCell sd M q
        else if q < wCell * L then q else swapIdx wCell sd M (q - wCell)) := by
  have hdiv : (M + wCell) / wCell = M / wCell + 1 := Nat.add_div_right M (by omega)
  have hmod : (M + wCell) % wCell = M % wCell := Nat.add_mod_right M wCell
  have hsh' := (fast_isShort_eq sd hf (by omega) (by omega)).symm.trans hsh
  have hsc1 : sd.slot1 (M / wCell + 1) = sd.slot1 (M / wCell) := hdiv ▸ slot1_eq_of_fast sd hf
  have hsc2 : sd.slot2 (M / wCell + 1) = sd.slot2 (M / wCell) := hdiv ▸ slot2_eq_of_fast sd hf
  have h4 := four_le_div_of_isShort hw sd hsh
  have hne12 := sd.slot1_ne_slot2 (by omega) hhi
  obtain ⟨hs1_lt, hs2_lt⟩ := slots_lt_wordLen sd hlo
  rw [wordLen_short sd hsh] at hs1_lt hs2_lt
  have hmp := mul_pred_add wCell (M / wCell) (by omega)
  refine ⟨hsh', (wordLen_short sd hsh').trans (by rw [hdiv, Nat.add_sub_cancel]),
    (bitLen_short sd hsh').trans (by rw [hmod]), wordLen_short sd hsh, bitLen_short sd hsh,
    hsc1, hsc2, hs1_lt, hs2_lt, hne12, fun q hq => ?_⟩
  have hqeq : q / wCell * wCell + q % wCell = q := by rw [Nat.mul_comm, Nat.div_add_mod]
  by_cases hqw : q < wCell * (M / wCell - 1)
  · obtain ⟨hqdiv, _, _⟩ := div_mod_lt_of_lt_mul hqw
    rw [ite_eq_left hqw, swapIdx, swapIdx, swapWord, swapWord]
    simp only [hsh, hsh', ↓reduceIte, hdiv, hmod, Nat.add_sub_cancel, hsc1, hsc2]
    by_cases hqs1 : q / wCell = sd.slot1 (M / wCell)
    · rw [ite_eq_left hqs1, ite_eq_left hqs1]
    · by_cases hqs2 : q / wCell = sd.slot2 (M / wCell) ∧ q % wCell < M % wCell
      · rw [ite_eq_right hqs1, ite_eq_left hqs2, ite_eq_right hqs1,
          ite_eq_right (by omega : q / wCell ≠ M / wCell), ite_eq_left hqs2]
      · simp only [ite_eq_right hqs1, ite_eq_right hqs2, ite_eq_right (fun h : q / wCell =
            M / wCell + 1 ∧ q % wCell < M % wCell => by omega), ite_eq_right (fun h :
            q / wCell = M / wCell ∧ q % wCell < M % wCell => by omega), ite_eq_right hqdiv.ne,
          ite_eq_right (by omega : q / wCell ≠ M / wCell), hqeq]
  · rw [ite_eq_right hqw]
    by_cases hqw1 : q < wCell * (M / wCell)
    · obtain ⟨hqdiv, _⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) (hmp ▸ hqw1)
      rw [ite_eq_left hqw1, swapIdx, swapWord]
      simp only [hsh', ↓reduceIte, hdiv, hmod, Nat.add_sub_cancel, hsc1, hsc2, hqdiv,
        ite_eq_right hs1_lt.ne', ite_eq_right (by omega : M / wCell - 1 ≠ M / wCell),
        ite_eq_right (fun h : M / wCell - 1 = sd.slot2 (M / wCell) ∧ q % wCell < M % wCell =>
          hs2_lt.ne' h.1), ite_eq_right (fun h : M / wCell - 1 = M / wCell + 1 ∧
          q % wCell < M % wCell => by omega)]
      rw [← hqdiv, hqeq]
    · have hdm := Nat.div_add_mod M wCell
      have hMT := Nat.mod_lt M (by omega : 0 < wCell)
      have hqrem : q % wCell = (q - wCell) % wCell := Nat.mod_eq_sub_mod (by omega)
      rw [ite_eq_right hqw1]
      by_cases hqw2 : q < wCell * (M / wCell) + wCell
      · obtain ⟨hqdiv, _⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw1) hqw2
        obtain ⟨hqdiv', _⟩ :=
          div_mod_of_mul_le_lt (by omega : wCell * (M / wCell - 1) ≤ q - wCell) (by omega)
        rw [swapIdx, swapIdx, swapWord, swapWord]
        simp only [hsh, hsh', ↓reduceIte, hdiv, Nat.add_sub_cancel, hsc1, hqdiv, hqdiv', ← hqrem,
          ite_eq_right (by omega : M / wCell ≠ sd.slot1 (M / wCell)), ite_eq_right hs1_lt.ne']
      · obtain ⟨hqdiv, hqdiv', _, hqr_lt⟩ :=
          div_mod_add_tail (by omega) (Nat.le_of_not_lt hqw2) hq
        rw [swapIdx, swapIdx, swapWord, swapWord]
        simp only [hsh, hsh', ↓reduceIte, hdiv, hmod, Nat.add_sub_cancel, hsc1, hsc2, hqdiv,
          hqdiv', true_and, ← hqrem, ite_eq_right (by omega : M / wCell + 1 ≠
            sd.slot1 (M / wCell)), ite_eq_right (by omega : M / wCell + 1 ≠ M / wCell),
          ite_eq_right (fun h : M / wCell + 1 = sd.slot2 (M / wCell) ∧ q % wCell < M % wCell =>
            by omega), ite_eq_left hqr_lt, ite_eq_right (by omega : M / wCell ≠
            sd.slot1 (M / wCell)), ite_eq_right (by omega : M / wCell ≠ M / wCell - 1),
          ite_eq_right (fun h : M / wCell = sd.slot2 (M / wCell) ∧ q % wCell < M % wCell =>
            by omega)]

private theorem fastAllocWord_not_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen)
    (hf : isFastResize wCell sd s.bitLen (s.bitLen + wCell) = true)
    (hsh : isShort wCell sd s.bitLen = false) :
    ResizeOk wCell sd s (s.bitLen + wCell) (by omega) := by
  dsimp only [ResizeOk]
  set M := s.bitLen
  let e := encode wCell (by omega) sd s
  obtain ⟨_, hwl', hbl', hwl, hbl, _, hs1_lt, hsw⟩ :=
    swapIdx_add_wCell_not_short hw sd hv.1 hf hsh
  have hwl_e : e.wordLen = M / wCell := hwl
  have htot : e.totalBits = M := encode_totalBits wCell (by omega) sd s
  have hT := Nat.mod_lt M (by omega : 0 < wCell)
  have hw1 :=
    (step_rmwWord_wordLen e (sd.slot1 (M / wCell)) (2 ^ (M % wCell) - 1) 0).trans hwl_e
  have hw2 := (step_allocWord_lens _).1.trans (congrArg (· + 1) hw1)
  rw [resizeClient, ite_eq_left hf, ite_eq_right (by omega : M + wCell ≠ M + 1), ite_eq_right
    (by omega : M ≠ M + wCell + 1), ite_eq_left rfl, ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]
  refine resizeOk_of_runsTo (pk := M + wCell) (runsTo_rmwWord (hwl_e ▸ hs1_lt)
    (two_pow_sub_one_lt_two_pow hT.le) (fits_zero _)
    (runsTo_allocWord (runsTo_rmwWord (hw2 ▸ Nat.lt_succ_self _)
    (two_pow_sub_one_lt_two_pow le_rfl) (fits_and_loMask _ _ hT.le) (runsTo_pure _
    (by rw [step_rmwWord_totalBits, step_allocWord_totalBits, step_rmwWord_totalBits, htot])
    ⟨(step_rmwWord_wordLen _ _ _ _).trans (hw2.trans hwl'.symm), hbl.trans hbl'.symm,
    fun q hq => by
    rw [step_rmwWord_flatBit_full _ (hw2 ▸ Nat.lt_succ_self (M / wCell)) q,
      step_allocWord_flatBit _ q, step_rmwWord_flatBit_loMask e (hwl_e ▸ hs1_lt) q, hw1, hsw q hq,
      TailedSpace.State.bit_resize _ _ _]
    have hdm : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
    have hm1 : wCell * (M / wCell + 1) = wCell * (M / wCell) + wCell := Nat.mul_succ _ _
    have hmul_L : (M / wCell + 1) * wCell = wCell * (M / wCell) + wCell :=
      (Nat.mul_comm _ _).trans hm1
    by_cases hqw : q < wCell * (M / wCell)
    · rw [ite_eq_right (div_mod_lt_of_lt_mul hqw).1.ne, ite_eq_left hqw, ite_eq_left hqw]
      by_cases hqs1 : q / wCell = sd.slot1 (M / wCell) ∧ q % wCell < M % wCell
      · simp only [ite_eq_left hqs1, Nat.zero_testBit, ite_eq_left (by omega :
            (M / wCell + 1) * wCell + q % wCell < M + wCell),
          s.bit_eq_false_of_ge (by omega : M ≤ (M / wCell + 1) * wCell + q % wCell)]
      · have hqM := lt_of_lt_mul_wordLen sd (show q < wCell * wordLen wCell sd M from hwl ▸ hqw)
        simp only [ite_eq_right hqs1, ite_eq_left ((swapIdx_lt sd hqM).trans_le
          (Nat.le_add_right _ _))]
        rw [flatBit_encode _ sd s hqM]
    · by_cases hqw1 : q < wCell * (M / wCell + 1)
      · obtain ⟨hqdiv, hqmod⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) (hm1 ▸ hqw1)
        have hqr := Nat.mod_lt q (by omega : 0 < wCell)
        rw [ite_eq_right hqw, ite_eq_right hqw, ite_eq_left hqw1, ite_eq_left hqw1,
          ite_eq_left hqdiv]
        by_cases hqT : q % wCell < M % wCell
        · rw [testBit_and_two_pow_sub_one_lt _ (M % wCell) _ hqT, ite_eq_left hq,
            testBit_encode_word (by omega) sd s (hwl ▸ hs1_lt) hqr, swapWord_s1_not_short sd hsh
            hqT, hqmod, Nat.mul_comm (M / wCell) wCell, Nat.add_sub_of_le (Nat.le_of_not_lt hqw)]
        · have hqdm := hqdiv ▸ Nat.div_add_mod q wCell
          rw [testBit_and_two_pow_sub_one_ge _ (M % wCell) _ (Nat.le_of_not_lt hqT), ite_eq_left hq,
            s.bit_eq_false_of_ge (by omega : M ≤ q)]
      · have hge : wCell * (M / wCell) + wCell ≤ q := hm1 ▸ Nat.le_of_not_lt hqw1
        have hq_sub : q - wCell < M := by omega
        rw [ite_eq_right hqw, ite_eq_right hqw1, ite_eq_right (div_ne_of_mul_le (by omega)
            (Nat.lt_succ_self (M / wCell)) hge), ite_eq_right hqw, ite_eq_right hqw1,
          step_rmwWord_flatBit_of_mul_le e hs1_lt (Nat.le_sub_of_add_le hge),
          flatBit_encode _ sd s hq_sub, ite_eq_left ((swapIdx_lt sd hq_sub).trans_le
          (Nat.le_add_right _ _))]⟩)))) (by omega)

private theorem fastAllocWord_short {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen)
    (hf : isFastResize wCell sd s.bitLen (s.bitLen + wCell) = true)
    (hsh : isShort wCell sd s.bitLen = true) :
    ResizeOk wCell sd s (s.bitLen + wCell) (by omega) := by
  let M := s.bitLen
  let L := M / wCell
  let T := M % wCell
  let e := encode wCell (by omega) sd s
  obtain ⟨_, hwl', hbl', hwl, hbl, _, _, hs1_lt, hs2_lt, hne12, hsw⟩ :=
    swapIdx_add_wCell_short hw sd hv.1 hv.2.1 hf hsh
  have ⟨hew, hT, hL1, htot⟩ : e.wordLen = L - 1 ∧ T < wCell ∧ 1 ≤ L ∧ e.totalBits = M :=
    ⟨hwl, Nat.mod_lt M (by omega), Nat.le_of_succ_le hv.1, encode_totalBits wCell (by omega) sd s⟩
  have hmp := mul_pred_add wCell L hL1
  let e2 := (SplitTape.step wCell (SplitTape.step wCell e (.rmwWord (sd.slot2 L) (2 ^ T - 1) 0)).1
    (.rmwWord (sd.slot1 L) (2 ^ wCell - 1) (e.word (sd.slot2 L) &&& (2 ^ T - 1)))).1
  have ⟨hw3, ht2⟩ : (SplitTape.step wCell e2 .allocWord).1.wordLen = L ∧ e2.totalBits = M :=
    ⟨by rw [(step_allocWord_lens e2).1, step_rmwWord_wordLen, step_rmwWord_wordLen, hew,
      Nat.sub_add_cancel hL1], by rw [step_rmwWord_totalBits, step_rmwWord_totalBits, htot]⟩
  rw [ResizeOk, resizeClient, ite_eq_left hf, ite_eq_right (by omega : M + wCell ≠ M + 1),
    ite_eq_right (by omega : M ≠ M + wCell + 1), ite_eq_left rfl, ite_eq_left hsh]
  refine resizeOk_of_runsTo (pk := M + wCell) (runsTo_rmwWord (hew ▸ hs2_lt)
    (two_pow_sub_one_lt_two_pow hT.le) (fits_zero _)
    (runsTo_rmwWord (step_rmwWord_wordLen e _ _ _ ▸ hew ▸ hs1_lt) fits_full
    (fits_and_loMask _ T hT.le) (runsTo_allocWord (runsTo_rmwWord (hw3 ▸ Nat.sub_lt hL1 Nat.one_pos)
    fits_full (step_rmwWord_word_of_ne e hne12 ▸ e.word_fits (sd.slot1 L))
    (runsTo_pure _ (by rw [step_rmwWord_totalBits, step_allocWord_totalBits, ht2])
    ⟨(step_rmwWord_wordLen _ _ _ _).trans (hw3.trans hwl'.symm), hbl.trans hbl'.symm, fun q hq => by
    rw [step_rmwWord_flatBit_full _ (hw3 ▸ Nat.sub_lt hL1 Nat.one_pos) q, step_rmwWord_word_of_ne
      e hne12, step_allocWord_flatBit e2 q, step_rmwWord_wordLen, step_rmwWord_wordLen, hew,
      Nat.sub_add_cancel hL1, step_rmwWord_flatBit_full _ (step_rmwWord_wordLen e _ _ _ ▸ hew ▸
      hs1_lt) q, step_rmwWord_flatBit_loMask e (hew ▸ hs2_lt) q, hsw q hq,
      TailedSpace.State.bit_resize _ _ _, show s.bitLen / wCell = L from rfl,
      show s.bitLen % wCell = T from rfl, show e = encode wCell (by omega) sd s from rfl]
    have hdm : L * wCell + T = M := by rw [Nat.mul_comm, Nat.div_add_mod]
    by_cases hqw : q < wCell * (L - 1)
    · obtain ⟨hqdiv, hqr, _⟩ := div_mod_lt_of_lt_mul hqw
      simp only [ite_eq_right hqdiv.ne, ite_eq_left hqw]
      by_cases hqs1 : q / wCell = sd.slot1 L
      · simp only [ite_eq_left hqs1, ite_eq_left (by omega :
          L * wCell + q % wCell < s.bitLen + wCell)]
        by_cases hqT : q % wCell < T
        · rw [testBit_and_two_pow_sub_one_lt _ T _ hqT, testBit_encode_word (by omega) sd s
            (hwl ▸ hs2_lt) hqr, swapWord_s2_short sd hsh hne12 hs2_lt hqT]
        · rw [testBit_and_two_pow_sub_one_ge _ T _ (by omega), s.bit_eq_false_of_ge (by omega)]
      · by_cases hqs2 : q / wCell = sd.slot2 L ∧ q % wCell < T
        · simp only [ite_eq_right hqs1, ite_eq_left hqs2, Nat.zero_testBit, Nat.succ_mul L wCell,
            ite_eq_left (by omega : L * wCell + wCell + q % wCell < s.bitLen + wCell),
            s.bit_eq_false_of_ge (by omega : s.bitLen ≤ L * wCell + wCell + q % wCell)]
        · simp only [ite_eq_right hqs1, ite_eq_right hqs2, flatBit_encode (by omega) sd s
            (lt_of_lt_mul_wordLen sd (hwl ▸ hqw)), ite_eq_left ((swapIdx_lt sd
            (lt_of_lt_mul_wordLen sd (hwl ▸ hqw))).trans_le (Nat.le_add_right _ _))]
    · by_cases hqw1 : q < wCell * L
      · obtain ⟨hqdiv, hqmod⟩ := div_mod_of_mul_le_lt (Nat.le_of_not_lt hqw) (hmp ▸ hqw1)
        simp only [ite_eq_right hqw, ite_eq_left hqw1, ite_eq_left hqdiv, ite_eq_left hq]
        rw [testBit_encode_word (by omega) sd s (hwl ▸ hs1_lt) (Nat.mod_lt q (by omega)),
          swapWord_s1_short sd hsh, Nat.mul_comm _ _, hqmod, Nat.add_sub_of_le (Nat.not_lt.mp hqw)]
      · have hle := Nat.le_of_not_lt hqw1
        have hsub := Nat.sub_lt_right_of_lt_add ((Nat.le_mul_of_pos_right wCell hL1).trans hle) hq
        rw [ite_eq_right hqw, ite_eq_right hqw1, ite_eq_right (div_ne_of_mul_le (by omega)
          (Nat.sub_lt hL1 Nat.one_pos) hle), step_rmwWord_flatBit_of_mul_le _ hs1_lt
          (Nat.le_sub_of_add_le (hmp ▸ hle)), step_rmwWord_flatBit_of_mul_le _ hs2_lt
          (Nat.le_sub_of_add_le (hmp ▸ hle)), flatBit_encode _ sd s hsub, ite_eq_right hqw,
          ite_eq_right hqw1, ite_eq_left (Nat.lt_add_right _ (swapIdx_lt sd hsub))]⟩))))) (by omega)

private theorem fastReleaseWord_not_short {wCell K M' : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hM : s.bitLen = M' + wCell) (hv' : ValidLen wCell K M')
    (hf : isFastResize wCell sd s.bitLen M' = true)
    (hsh : isShort wCell sd s.bitLen = false) :
    ResizeOk wCell sd s M' (by omega) := by
  let L₁ := M' / wCell
  let T := M' % wCell
  let s1 := sd.slot1 L₁
  let e := encode wCell (by omega) sd s
  obtain ⟨_, hwl, hbl, hwl', hbl', hsc1, hs1_lt, hsw⟩ := swapIdx_add_wCell_not_short hw sd hv'.1
    (hM ▸ isFastResize_symm (by omega) sd ▸ hf)
    ((fast_isShort_eq sd hf (by omega) (by omega)).symm.trans hsh)
  have hT : T < wCell := Nat.mod_lt M' (by omega)
  have htot : e.totalBits = M' + wCell := (encode_totalBits wCell (by omega) sd s).trans hM
  have hwlM : e.wordLen = L₁ + 1 := (congrArg (wordLen wCell sd) hM).trans hwl
  have hwl_pos : 1 ≤ e.wordLen := hwlM ▸ Nat.le_add_left 1 _
  have hdivM : s.bitLen / wCell = M' / wCell + 1 := hM ▸ Nat.add_div_right M' (by omega)
  have hmodM : s.bitLen % wCell = M' % wCell := hM ▸ Nat.add_mod_right M' wCell
  have hwp : 1 ≤ (SplitTape.step wCell e (.rmwWord L₁ 0 0)).1.wordLen :=
    (step_rmwWord_wordLen e L₁ 0 0).symm ▸ hwl_pos
  have hw2 := (step_releaseWord_lens (SplitTape.step wCell e (.rmwWord L₁ 0 0)).1).1.trans
    (by rw [step_rmwWord_wordLen, hwlM, Nat.add_sub_cancel])
  have htot2 : _ ≤ M' + wCell :=
    (totalBits_rmw_releaseWord e L₁ 0 0 hwl_pos).trans_le (htot ▸ Nat.sub_le _ _)
  dsimp only [ResizeOk]
  rw [resizeClient, ite_eq_left hf, ite_eq_right (by omega : M' ≠ s.bitLen + 1), ite_eq_right
    (by omega : s.bitLen ≠ M' + 1), ite_eq_right (by omega : M' ≠ s.bitLen + wCell),
    ite_eq_right (hsh.symm ▸ Bool.false_ne_true), hdivM, hmodM, Nat.add_sub_cancel, hsc1]
  refine resizeOk_of_runsTo (pk := M' + wCell) (runsTo_rmwWord (hwlM ▸ Nat.lt_succ_self _)
    (fits_zero _) (fits_zero _) (runsTo_releaseWord hwp (by rw [step_rmwWord_totalBits, htot])
    (runsTo_rmwWord (hw2 ▸ hs1_lt) (two_pow_sub_one_lt_two_pow hT.le) (e.word_fits L₁)
    (runsTo_pure _ ((step_rmwWord_totalBits _ _ _ _).trans_le htot2)
    ⟨(step_rmwWord_wordLen _ _ _ _).trans (hw2.trans hwl'.symm),
    (congrArg (bitLen wCell sd) hM).trans (hbl.trans hbl'.symm), fun q hq => by
    rw [step_rmwWord_flatBit_loMask _ (hw2 ▸ hs1_lt) q, step_releaseWord_flatBit _ hwp q,
      step_rmwWord_wordLen, hwlM, Nat.add_sub_cancel, SplitTape.step_rmwWord_zero e L₁ 0,
      TailedSpace.State.bit_resize _ _ _]
    by_cases hqw : q < wCell * L₁
    · obtain ⟨_, hqr, _⟩ := div_mod_lt_of_lt_mul hqw
      rw [ite_eq_left hqw]
      by_cases hqs1 : q / wCell = s1 ∧ q % wCell < T
      · have hshM' := (fast_isShort_eq sd hf (by omega) (by omega)).symm.trans hsh
        rw [ite_eq_left hqs1, testBit_encode_word (by omega) sd s (hM ▸ hwl ▸ Nat.lt_succ_self _)
          hqr, hM, swapWord_id_not_short sd (hM ▸ hsh) (Nat.add_div_right M' (by omega : 0 < wCell)
          ▸ Nat.lt_succ_self _) fun h => hs1_lt.ne' (hsc1 ▸ Nat.add_div_right M' (by omega : 0 <
          wCell) ▸ h.1), ite_eq_left (swapIdx_lt sd hq), swapIdx, hqs1.1,
          swapWord_s1_not_short sd hshM' hqs1.2, Nat.mul_comm L₁ wCell]
      · rw [ite_eq_right hqs1, flatBit_encode (by omega) sd s (by omega), hM, hsw q (by omega),
          ite_eq_left hqw, ite_eq_right hqs1, ite_eq_left ((swapIdx_lt sd hq).trans_le (by omega))]
    · rw [ite_eq_right fun h => div_ne_of_mul_le (by omega) hs1_lt (Nat.le_of_not_lt hqw) h.1,
        ite_eq_right hqw, flatBit_encode (by omega) sd s (by omega), hM, hsw (q + wCell) (by omega),
        ite_eq_right (by omega : ¬ q + wCell < wCell * L₁), ite_eq_right (Nat.mul_succ wCell L₁ ▸
        by omega : ¬ q + wCell < wCell * (L₁ + 1)), Nat.add_sub_cancel, ite_eq_left ((swapIdx_lt sd
        hq).trans_le (by omega))]⟩)))) (by omega)

private theorem fastReleaseWord_short {wCell K M' : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hM : s.bitLen = M' + wCell) (hv' : ValidLen wCell K M')
    (hf : isFastResize wCell sd s.bitLen M' = true)
    (hsh : isShort wCell sd s.bitLen = true) :
    ResizeOk wCell sd s M' (by omega) := by
  let L₁ := M' / wCell
  let s1 := sd.slot1 L₁
  let e := encode wCell (by omega) sd s
  have hshM' := (fast_isShort_eq sd hf (by omega) (by omega)).symm.trans hsh
  obtain ⟨_, hwl, hbl, hwl', hbl', hsc1, hsc2, hs1_lt, hs2_lt, hne12, hsw⟩ :=
    swapIdx_add_wCell_short hw sd hv'.1 hv'.2.1 (hM ▸ isFastResize_symm (by omega) sd ▸ hf) hshM'
  have hwlM : e.wordLen = L₁ := (congrArg (wordLen wCell sd) hM).trans hwl
  have ⟨hdiv, hL1, htot⟩ := And.intro (Nat.add_div_right M' (by omega : 0 < wCell))
    (And.intro (Nat.le_of_succ_le hv'.1) ((encode_totalBits _ (by omega) sd s).trans hM))
  let e1 := (SplitTape.step wCell e (.rmwWord (L₁ - 1) 0 0)).1
  have he1 : e1 = e := SplitTape.step_rmwWord_zero e (L₁ - 1) 0
  have hwp : 1 ≤ e1.wordLen := he1.symm ▸ hwlM ▸ hL1
  let e2 := (SplitTape.step wCell e1 .releaseWord).1
  have h2_wl : e2.wordLen = L₁ - 1 := (step_releaseWord_lens e1).1.trans (by rw [he1, hwlM])
  have htot2 : e2.totalBits ≤ M' + wCell :=
    (totalBits_rmw_releaseWord e (L₁ - 1) 0 0 (hwlM ▸ hL1)).trans_le (htot ▸ Nat.sub_le _ _)
  have he2_s1 : e2.word s1 = e.word s1 := (congrArg (fun x => (SplitTape.step wCell x
    .releaseWord).1.word s1) he1).trans ((congrArg (·.mem s1) (SplitTape.step_releaseWord_words
    e (hwlM ▸ hL1))).trans (Function.update_of_ne (hwlM.symm ▸ hs1_lt.ne) 0 _))
  rw [ResizeOk, resizeClient, ite_eq_left hf, ite_eq_right (by omega : M' ≠ s.bitLen + 1),
    ite_eq_right (by omega : s.bitLen ≠ M' + 1), ite_eq_right (by omega : M' ≠ s.bitLen + wCell),
    ite_eq_left hsh, (congrArg (· / wCell) hM).trans hdiv, (congrArg (· % wCell) hM).trans
    (Nat.add_mod_right M' wCell), show L₁ + 1 - 2 = L₁ - 1 by omega, hsc1, hsc2]
  refine resizeOk_of_runsTo (pk := M' + wCell) (runsTo_rmwWord ((Nat.sub_lt hL1
    Nat.one_pos).trans_eq hwlM.symm) (fits_zero _) (fits_zero _) (runsTo_releaseWord hwp
    ((step_rmwWord_totalBits e _ _ _).trans_le htot.le) (runsTo_rmwWord (hs1_lt.trans_eq
    h2_wl.symm) fits_full (e.word_fits (L₁ - 1)) (runsTo_rmwWord (hs2_lt.trans_eq
    ((step_rmwWord_wordLen e2 _ _ _).trans h2_wl).symm) (two_pow_sub_one_lt_two_pow (Nat.mod_lt M'
    (by omega)).le) (he2_s1 ▸ e.word_fits s1)
    (runsTo_pure _ ((step_rmwWord_totalBits _ _ _ _).trans_le ((step_rmwWord_totalBits e2 _ _
    _).trans_le htot2)) ⟨(step_rmwWord_wordLen _ _ _ _).trans ((step_rmwWord_wordLen e2 _ _
    _).trans (h2_wl.trans hwl'.symm)), (hM ▸ hbl).trans hbl'.symm, fun q hq => by
    rw [step_rmwWord_flatBit_loMask _ (hs2_lt.trans_eq ((step_rmwWord_wordLen e2 _ _ _).trans
      h2_wl).symm) q, he2_s1, step_rmwWord_flatBit_full _ (hs1_lt.trans_eq h2_wl.symm) q,
      step_releaseWord_flatBit e1 hwp q, he1, hwlM, TailedSpace.State.bit_resize _ _ _,
      show M' / wCell = L₁ from rfl, show e = encode wCell (by omega) sd s from rfl]
    by_cases hqw : q < wCell * (L₁ - 1)
    · obtain ⟨_, hqr, _⟩ := div_mod_lt_of_lt_mul hqw
      simp only [ite_eq_left hqw]
      by_cases hqs2 : q / wCell = sd.slot2 L₁ ∧ q % wCell < M' % wCell
      · rw [ite_eq_left hqs2, testBit_encode_word (by omega) sd s ((hs1_lt.trans (Nat.sub_lt hL1
          Nat.one_pos)).trans_eq hwlM.symm) hqr, hM, ← hsc1, ← hdiv, swapWord_s1_short sd
          (hM ▸ hsh), hdiv, Nat.add_sub_cancel, swapIdx, hqs2.1, swapWord_s2_short sd hshM' hne12
          (hwl' ▸ hs2_lt) hqs2.2]
        simp only [ite_eq_left (Nat.div_add_mod' M' wCell ▸ Nat.add_lt_add_left hqs2.2 _)]
      · by_cases hqs1 : q / wCell = sd.slot1 L₁
        · rw [ite_eq_right hqs2, ite_eq_left hqs1, testBit_encode_word (by omega) sd s
            ((Nat.sub_lt hL1 Nat.one_pos).trans_eq hwlM.symm) hqr, hM,
            ite_eq_left (swapIdx_lt sd hq), swapWord_id_short sd (hM ▸ hsh) (hdiv ▸
            Nat.sub_lt hL1 Nat.one_pos) (fun h => hs1_lt.ne' (hsc1 ▸ hdiv ▸ h))
            (fun h => hs2_lt.ne' (hsc2 ▸ hdiv ▸ h.1)), swapIdx, hqs1, swapWord_s1_short sd hshM']
        · rw [ite_eq_right hqs2, ite_eq_right hqs1, flatBit_encode (by omega) sd s (hM ▸
            Nat.lt_add_right wCell hq), hM, hsw q (Nat.lt_add_right wCell hq), ite_eq_left hqw,
            ite_eq_right hqs1, ite_eq_right hqs2, ite_eq_left (swapIdx_lt sd hq)]
    · rw [ite_eq_right fun ⟨h, _⟩ => div_ne_of_mul_le (by omega) hs2_lt (Nat.le_of_not_lt hqw) h,
        ite_eq_right (div_ne_of_mul_le (by omega) hs1_lt (Nat.le_of_not_lt hqw)), ite_eq_right hqw,
        flatBit_encode (by omega) sd s (hM ▸ Nat.add_lt_add_right hq wCell), hM, hsw (q + wCell)
        (Nat.add_lt_add_right hq wCell), ite_eq_right (by omega : ¬ q + wCell < wCell * (L₁ - 1)),
        ite_eq_right (mul_pred_add wCell L₁ hL1 ▸ by omega : ¬ q + wCell < wCell * L₁),
        Nat.add_sub_cancel, ite_eq_left (swapIdx_lt sd hq)]⟩))))) (by omega)

/-- Exact weighted operation count and total call count of `resizeClient`. -/
theorem resizeClient_cost {wCell K : ℕ} (e : SplitTape.State wCell) (sd : Seed wCell K)
    (M M' : ℕ) :
    let hist := (SplitTape.spec wCell).clientHistory e (resizeClient wCell sd M M')
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist = resizeOps wCell sd M M' ∧
      hist.length = resizeOps wCell sd M M' := by
  have hcall : ∀ (t : SplitTape.State wCell) (o : SplitOp),
      (SplitTape.spec wCell).clientHistory t (SplitTape.call o) = [o] := fun _ _ => rfl
  have hrun : ∀ (t : SplitTape.State wCell) (o : SplitOp),
      ((SplitTape.spec wCell).run t [o]).1 = (SplitTape.step wCell t o).1 := fun _ _ => rfl
  dsimp only [resizeClient, resizeOps]
  by_cases hf : isFastResize wCell sd M M' = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    split_ifs <;>
      · simp only [client_simps, hcall, List.length_append, List.length_cons, List.length_nil,
          StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, SplitOp.opWeight,
          SplitOp.accessWeight, SplitOp.resizeWeight, and_self]
  · rw [ite_eq_right hf, ite_eq_right hf]
    by_cases hlt1 : wordLen wCell sd M' < wordLen wCell sd M <;>
      by_cases hlt2 : wordLen wCell sd M < wordLen wCell sd M'
    all_goals
      simp only [slowResize, hlt1, hlt2, ite_true, ite_false, client_simps, hcall,
        StateTransitionSpec.run_nil, List.length_append, StateTransitionSpec.totalCost_cons,
        StateTransitionSpec.totalCost_nil, List.length_cons, List.length_nil, SplitOp.opWeight,
        SplitOp.accessWeight, SplitOp.resizeWeight]
      repeat rw [clientState_call]
      repeat rw [hrun]
      try rw [StateTransitionSpec.run_runClient]
      rw [(unswap_cost e sd M).1, (unswap_cost e sd M).2, (resizeTapes_cost _ _ _ _ _).1,
        (resizeTapes_cost _ _ _ _ _).2, (reswap_cost _ sd M' _).1, (reswap_cost _ sd M' _).2]
      omega

/-- `resizeClient` is admissible, realizes `s.resize M'` under `encode`, and keeps every
intermediate total bit length at most `max s.bitLen M'`. -/
theorem resizeClient_spec {wCell K M' : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen) (hv' : ValidLen wCell K M')
    (hstep : ResizeStep wCell s.bitLen M') :
    let e := encode wCell (by omega) sd s
    let p := resizeClient wCell sd s.bitLen M'
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (SplitTape.spec wCell).clientState e p = encode wCell (by omega) sd (s.resize M') ∧
      SplitTape.peakBits wCell p e ≤ max s.bitLen M' := by
  cases hf : isFastResize wCell sd s.bitLen M' with
  | false =>
    simp only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte]
    exact slowResize_spec hw sd s hv hv' hstep
  | true =>
    rcases hstep with rfl | hM | rfl | hM
    · exact fastAllocBit_spec hw sd s hv hf
    · exact fastReleaseBit_spec hw sd s hM hv' hf
    · cases hsh : isShort wCell sd s.bitLen
      · exact fastAllocWord_not_short hw sd s hv hf hsh
      · exact fastAllocWord_short hw sd s hv hf hsh
    · cases hsh : isShort wCell sd s.bitLen
      · exact fastReleaseWord_not_short hw sd s hM hv' hf hsh
      · exact fastReleaseWord_short hw sd s hM hv' hf hsh

/-! ## Method table, refinement, and amortized cost certificates -/

/-- Query both tape lengths at weight zero and return `wCell * L_word + L_bit`. -/
@[expose] def readTotalBits (wCell : ℕ) : SplitTape.Prog ℕ := do
  let lw ← SplitTape.call .lenWord
  let lb ← SplitTape.call .lenBit
  pure (wCell * lw + lb)

/-- Method table implementing `TailedSpace.spec wCell (ValidLen wCell K)` over
`SplitTape.spec wCell` for a fixed seed `sd`. -/
@[expose] def methods (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) :
    Methods (TailedSpace.spec wCell (ValidLen wCell K)) (SplitTape.spec wCell)
  | .rmw i m v => readTotalBits wCell >>= fun M => execRmwPlan (rmwPlan wCell sd M i) m v
  | .len => readTotalBits wCell
  | .allocBit => readTotalBits wCell >>= fun M => resizeClient wCell sd M (M + 1)
  | .releaseBit => readTotalBits wCell >>= fun M => resizeClient wCell sd M (M - 1)
  | .allocWord => readTotalBits wCell >>= fun M => resizeClient wCell sd M (M + wCell)
  | .releaseWord => readTotalBits wCell >>= fun M => resizeClient wCell sd M (M - wCell)

/-- Exact weighted `SplitOp` count charged to each `TailedOp` at abstract state `s`. -/
@[expose] def opBound (wCell : ℕ) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) : TailedOp → ℕ
  | .rmw i _ _ => rmwCount wCell sd s.bitLen i
  | .len => 0
  | .allocBit => resizeOps wCell sd s.bitLen (s.bitLen + 1)
  | .releaseBit => resizeOps wCell sd s.bitLen (s.bitLen - 1)
  | .allocWord => resizeOps wCell sd s.bitLen (s.bitLen + wCell)
  | .releaseWord => resizeOps wCell sd s.bitLen (s.bitLen - wCell)

private theorem readTotalBits_spec {wCell : ℕ} (e : SplitTape.State wCell) :
    let p := readTotalBits wCell
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (SplitTape.spec wCell).clientState e p = e ∧
      (SplitTape.spec wCell).clientResult e p = e.totalBits ∧
      (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e
        ((SplitTape.spec wCell).clientHistory e p) = 0 ∧
      (SplitTape.spec wCell).totalCost (fun _ => SplitOp.resizeWeight) e
        ((SplitTape.spec wCell).clientHistory e p) = 0 ∧
      ((SplitTape.spec wCell).clientHistory e p).length = 2 ∧
      SplitTape.peakBits wCell p e = e.totalBits := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by
    change max e.totalBits (max e.totalBits e.totalBits) = e.totalBits
    omega⟩
  change (SplitTape.spec wCell).ValidHistory e [.lenWord, .lenBit]
  simp only [StateTransitionSpec.validHistory_cons, StateTransitionSpec.validHistory_nil,
    SplitTape.valid, and_self]

private theorem methods_resize_aux {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    {e : SplitTape.State wCell} (s : TailedSpace.State) (he : e = encode wCell (by omega) sd s)
    (hv : ValidLen wCell K s.bitLen) (f : ℕ → ℕ) (hv' : ValidLen wCell K (f s.bitLen))
    (hstep : ResizeStep wCell s.bitLen (f s.bitLen)) :
    let p := readTotalBits wCell >>= fun M => resizeClient wCell sd M (f M)
    let e' := (SplitTape.spec wCell).clientState e p
    let a := (SplitTape.spec wCell).clientResult e p
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (s.resize (f s.bitLen), ()) = (decode wCell sd e', a) ∧ Inv wCell K sd e' ∧
      SplitTape.peakBits wCell p e ≤ max e.totalBits (s.resize (f s.bitLen)).bitLen := by
  have ⟨hlo', hhi', _⟩ := hv'
  obtain ⟨hr_v, hr_st, hr_res, _, _, _, hr_pk⟩ := readTotalBits_spec e
  have htot : e.totalBits = s.bitLen := he ▸ encode_totalBits wCell (by omega) sd s
  obtain ⟨hrc_v, hrc_st, hrc_pk⟩ := resizeClient_spec hw sd s hv hv' hstep
  rw [← he] at hrc_v hrc_st hrc_pk
  simp only [client_simps, hr_st, hr_res, htot, SplitTape.peakBits_bind, hr_pk]
  refine ⟨⟨hr_v, hrc_v⟩, by rw [hrc_st, decode_encode (by omega) sd (s.resize (f s.bitLen)) hhi'],
    hrc_st ▸ inv_encode (by omega) sd (s.resize (f s.bitLen)) hv',
    max_le (le_max_left _ _) (htot ▸ hrc_pk)⟩

private theorem methods_spec {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    {e : SplitTape.State wCell} (o : TailedOp) (hi : Inv wCell K sd e)
    (hv : TailedSpace.valid wCell (ValidLen wCell K) (decode wCell sd e) o) :
    let p := methods wCell sd o
    let e' := (SplitTape.spec wCell).clientState e p
    let a := (SplitTape.spec wCell).clientResult e p
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      TailedSpace.step wCell (decode wCell sd e) o = (decode wCell sd e', a) ∧
      Inv wCell K sd e' ∧ SplitTape.peakBits wCell p e ≤
        max e.totalBits (TailedSpace.step wCell (decode wCell sd e) o).1.bitLen := by
  have ⟨hval, henc, hsub⟩ := hi
  have ⟨hlo, hhi, _⟩ := hval
  let s := decode wCell sd e
  have he : e = encode wCell (by omega) sd s := (encode_decode (by omega) sd e hhi henc).symm
  have htot : e.totalBits = s.bitLen := he ▸ encode_totalBits wCell (by omega) sd s
  cases o with
  | rmw i m v =>
    obtain ⟨hidx, _, hvf⟩ := hv
    obtain ⟨hr_v, hr_st, hr_res, _, _, _, hr_pk⟩ := readTotalBits_spec e
    obtain ⟨hrmw_v, hrmw_res, hrmw_st⟩ :=
      execRmwPlan_spec (by omega) sd s (htot ▸ by omega) (htot ▸ hhi) hidx hvf
    obtain ⟨_, _, _, hrmw_pk⟩ := execRmwPlan_cost e (rmwPlan wCell sd s.bitLen i) m v
    rw [← he] at hrmw_v hrmw_res hrmw_st
    simp only [methods, TailedSpace.step, client_simps, hr_st, hr_res, htot,
      SplitTape.peakBits_bind, hr_pk]
    refine ⟨⟨hr_v, hrmw_v⟩, by rw [hrmw_st, hrmw_res, decode_encode (by omega) sd
      (s.rmwSlot wCell i m v) (htot ▸ hhi)], hrmw_st ▸ inv_encode (by omega) sd
      (s.rmwSlot wCell i m v) hval, by
      rw [hrmw_pk, htot, max_self]
      exact le_max_left _ _⟩
  | len =>
    obtain ⟨hr_v, hr_st, hr_res, _, _, _, hr_pk⟩ := readTotalBits_spec e
    simp only [methods, TailedSpace.step, hr_st, hr_res, hr_pk]
    exact ⟨hr_v, rfl, ⟨hval, henc, hsub⟩, le_max_left _ _⟩
  | allocBit => exact methods_resize_aux hw sd s he hval (· + 1) hv (Or.inl rfl)
  | releaseBit =>
    exact methods_resize_aux hw sd s he hval (· - 1) hv.2
      (Or.inr (Or.inl (Nat.sub_add_cancel hv.1).symm))
  | allocWord =>
    exact methods_resize_aux hw sd s he hval (· + wCell) hv (Or.inr (Or.inr (Or.inl rfl)))
  | releaseWord =>
    exact methods_resize_aux hw sd s he hval (· - wCell) hv.2
      (Or.inr (Or.inr (Or.inr (Nat.sub_add_cancel hv.1).symm)))

/-- Deterministic refinement of `TailedSpace.spec wCell (ValidLen wCell K)` into
`SplitTape.spec wCell` for any fixed seed `sd` at `192 ≤ wCell`
([LiLiangYuZhou2024, Lemma 4.3 and Appendix A, Algorithm 5]). -/
@[expose] def refinement (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : Seed wCell K) :
    Refinement (TailedSpace.spec wCell (ValidLen wCell K)) (SplitTape.spec wCell) :=
  Refinement.ofFn (methods wCell sd) (Inv wCell K sd) (decode wCell sd)
    (fun o hi hv => by exact (methods_spec hw sd o hi hv).1)
    (fun o hi hv => by
      obtain ⟨_, hstep, hinv, _⟩ := methods_spec hw sd o hi hv
      exact ⟨hstep, hinv⟩)

private theorem cost_bind_readTotalBits {wCell : ℕ} (e : SplitTape.State wCell)
    {α : Type} (k : ℕ → SplitTape.Prog α) :
    let p := readTotalBits wCell >>= k
    let hist := (SplitTape.spec wCell).clientHistory e p
    let hist_k := (SplitTape.spec wCell).clientHistory e (k e.totalBits)
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist =
        (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist_k ∧
      (SplitTape.spec wCell).totalCost (fun _ => SplitOp.resizeWeight) e hist =
        (SplitTape.spec wCell).totalCost (fun _ => SplitOp.resizeWeight) e hist_k ∧
      hist.length = hist_k.length + 2 := by
  obtain ⟨_, hr_st, hr_res, hr_ow, hr_rw, hr_len, _⟩ := readTotalBits_spec e
  simp only [client_simps, hr_st, hr_res, hr_ow, hr_rw, List.length_append, hr_len, Nat.zero_add]
  exact ⟨trivial, trivial, Nat.add_comm 2 _⟩

private theorem methods_cost_resize {wCell K : ℕ} (sd : Seed wCell K)
    (e : SplitTape.State wCell) (f : ℕ → ℕ) :
    let p := readTotalBits wCell >>= fun M => resizeClient wCell sd M (f M)
    let hist := (SplitTape.spec wCell).clientHistory e p
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist =
        resizeOps wCell sd e.totalBits (f e.totalBits) ∧
      hist.length = resizeOps wCell sd e.totalBits (f e.totalBits) + 2 := by
  obtain ⟨hc, _, hl⟩ := cost_bind_readTotalBits e (fun M => resizeClient wCell sd M (f M))
  obtain ⟨hrc_c, hrc_l⟩ := resizeClient_cost e sd e.totalBits (f e.totalBits)
  exact ⟨hc.trans hrc_c, hl.trans (congrArg (· + 2) hrc_l)⟩

private theorem methods_cost {wCell K : ℕ} (sd : Seed wCell K)
    (e : SplitTape.State wCell) (o : TailedOp) :
    let hist := (SplitTape.spec wCell).clientHistory e (methods wCell sd o)
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist =
        opBound wCell sd (decode wCell sd e) o ∧
      hist.length = opBound wCell sd (decode wCell sd e) o + 2 := by
  cases o with
  | rmw i m v =>
    obtain ⟨hc, _, hl⟩ :=
      cost_bind_readTotalBits e (fun M => execRmwPlan (rmwPlan wCell sd M i) m v)
    obtain ⟨hrmw_c, _, hrmw_l, _⟩ := execRmwPlan_cost e (rmwPlan wCell sd e.totalBits i) m v
    exact ⟨hc.trans hrmw_c, hl.trans (congrArg (· + 2) hrmw_l)⟩
  | len =>
    obtain ⟨_, _, _, hr_ow, _, hr_len, _⟩ := readTotalBits_spec e
    exact ⟨hr_ow, hr_len⟩
  | allocBit => exact methods_cost_resize sd e (· + 1)
  | releaseBit => exact methods_cost_resize sd e (· - 1)
  | allocWord => exact methods_cost_resize sd e (· + wCell)
  | releaseWord => exact methods_cost_resize sd e (· - wCell)

/-- Every method issues `opBound wCell sd (decode wCell sd e) o` weighted `SplitOp`s. -/
theorem methods_opWeight {wCell K : ℕ} (sd : Seed wCell K) (e : SplitTape.State wCell)
    (o : TailedOp) :
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e
        ((SplitTape.spec wCell).clientHistory e (methods wCell sd o)) =
      opBound wCell sd (decode wCell sd e) o :=
  (methods_cost sd e o).1

/-- Every method issues `opBound + 2` total `SplitOp` calls (including the two weight-zero length
queries). -/
theorem methods_length {wCell K : ℕ} (sd : Seed wCell K) (e : SplitTape.State wCell)
    (o : TailedOp) :
    ((SplitTape.spec wCell).clientHistory e (methods wCell sd o)).length =
      opBound wCell sd (decode wCell sd e) o + 2 :=
  (methods_cost sd e o).2

/-- The `rmw` method performs zero allocations or releases. -/
theorem methods_rmw_resizeWeight {wCell K : ℕ} (sd : Seed wCell K)
    (e : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.resizeWeight) e
        ((SplitTape.spec wCell).clientHistory e (methods wCell sd (.rmw i m v))) = 0 := by
  obtain ⟨_, hc, _⟩ := cost_bind_readTotalBits e (fun M => execRmwPlan (rmwPlan wCell sd M i) m v)
  obtain ⟨_, hrmw, _, _⟩ := execRmwPlan_cost e (rmwPlan wCell sd e.totalBits i) m v
  exact hc.trans hrmw

/-- Every admissible method run keeps total allocated bits at most the maximum of the pre- and
post-operation bit lengths. -/
theorem methods_peakBits_le {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    {e : SplitTape.State wCell} (o : TailedOp) (hi : Inv wCell K sd e)
    (hv : TailedSpace.valid wCell (ValidLen wCell K) (decode wCell sd e) o) :
    SplitTape.peakBits wCell (methods wCell sd o) e ≤
      max e.totalBits (TailedSpace.step wCell (decode wCell sd e) o).1.bitLen := by
  obtain ⟨_, _, _, hpk⟩ := methods_spec hw sd o hi hv
  exact hpk

/-- Zero-potential amortized certificate for weighted `SplitOp` counts. -/
theorem refinement_amortized (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : Seed wCell K) :
    (refinement wCell hw sd).Amortized
      (fun _ => SplitOp.opWeight) (opBound wCell sd) (fun _ => 0) :=
  Refinement.Amortized.ofFn fun o _ _ => Nat.le_of_eq (methods_opWeight sd _ o)

/-- Zero-potential amortized certificate for raw `SplitOp` call counts (for
`Refinement.Amortized.glue`). -/
theorem refinement_calls_amortized (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : Seed wCell K) :
    (refinement wCell hw sd).Amortized
      (fun _ _ => 1) (fun s o => opBound wCell sd s o + 2) (fun _ => 0) :=
  Refinement.Amortized.ofFn fun o _ _ =>
    Nat.le_of_eq ((StateTransitionSpec.totalCost_one _ _ _).trans (methods_length sd _ o))

/-! ## Boundary witnesses -/

/-- Boundary witness covering `ValidLen`, empty `K = 0`, `decode` totality, and fast/wrap/slow
`isFastResize` and `resizeOps` outcomes on concrete `512`-bit word transitions. -/
private example :
    ValidLen 512 5 (2 * 512) ∧ ValidLen 512 5 (17 * 512 + 511) ∧ ¬ValidLen 512 5 (2 * 512 + 31) ∧
      (∀ M, ¬ValidLen 512 0 M) ∧
      (decode 512 (default : Seed 512 0) (SplitTape.State.empty 512 (by decide))).bitLen = 0 ∧
      isFastResize 512 (default : Seed 512 5) (2 * 512) (2 * 512 + 1) = true ∧
      resizeOps 512 (default : Seed 512 5) (2 * 512) (2 * 512 + 1) = 3 ∧
      isFastResize 512 (default : Seed 512 5) (17 * 512 + 511) (17 * 512 + 512) = true ∧
      isFastResize 512 (default : Seed 512 5) (8 * 512) (9 * 512) = false ∧
      isFastResize 512 (default : Seed 512 5) (16 * 512) (17 * 512) = false :=
  ⟨⟨by decide, by decide, fun _ => by decide⟩, ⟨by decide, by decide, fun h => absurd h
    (by decide)⟩, fun ⟨_, _, hst⟩ => absurd (hst (by decide)) (by decide), fun M ⟨hlo, hhi, _⟩ =>
    absurd (hlo.trans hhi) (by decide), rfl, by decide, by decide, by decide, by decide, by decide⟩

end Cslib.DataStructure.Succinct.RandomSwap

end
