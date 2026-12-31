/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import Batteries.Data.Nat.Basic
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.DataStructure.StateTransition.ClientPeak
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Tailed-space and split-tape storage specifications

This module defines two dictionary-independent, deterministic `StateTransitionSpec` interfaces for
variable-size bit-exact storage over `Cslib.WordRAM.AddressSpace`, following the storage models of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Sections 3.2 and 4.2, Definition 4.2];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 9 and 15–16 / printed pp. 8 and
14–15), using zero-based indexing, little-endian bit order, and atomic masked read-modify-write
(`rmw`) operations.

* `TailedSpace.spec wCell ok` models a single bounded width-`1` `AddressSpace` of `M` bits, viewed
  as `M / wCell` complete `wCell`-bit words at indices `0, …, M / wCell - 1` followed by a tail of
  `M % wCell` bits at index `M / wCell` (for `1 ≤ wCell`). Operations are masked read-modify-write
  (returning the prior slot value and clipping the mask to `slotWidth wCell M i`), a weight-zero
  length query `len`, and `1`-bit or `wCell`-bit allocations and releases at the end of the bit
  string (zero-initializing newly allocated bits and clearing released bits). The optional length
  predicate `ok` is checked only on resize admissibility and is intentionally omitted from
  `TailedSpace.State` so abstraction functions stay total.
* `SplitTape.spec wCell` models a two-port bounded `AddressSpaceStore SplitPort`: a word tape of
  cell width `wCell` and a bit tape of cell width `1` whose frontier satisfies `L_bit < 2 * wCell`.
  Operations access a single word or a single extra bit via masked read-modify-write, query either
  tape length at weight zero, or allocate/release one cell on either tape.
* `SmallTail wCell M` relaxes the word-dominant condition of [LiLiangYuZhou2024, Definition 4.2]
  to `M / wCell ≤ wCell / 32 → M % wCell ≤ 15 * (M / wCell)`; it is intended to remain valid
  across intermediate single-word and single-bit resizes between word-dominant lengths staying at
  `2 ≤ M / wCell` (not arbitrary `SmallTail` states, and not proved in this module).

## Boundary behavior at `wCell = 0`

In Lean, `M / 0 = 0` and `M % 0 = M`. Consequently, `SmallTail 0 M` reduces to `M = 0`; on
`TailedSpace.spec 0 ok`, `slotWidth 0 M i = 0`, so `rmw` admits only `i = 0` with `m = 0` and
`v = 0`, returns `0`, and leaves every bit unchanged, while `allocWord` and `releaseWord` leave `M`
unchanged. On `SplitTape`, the invariant `L_bit < 2 * wCell` requires `1 ≤ wCell`, so
`SplitTape.State 0` is empty (`SplitTape.State.instIsEmptyZero`).

## Scope note

These specifications capture abstract operation semantics, admissibility, operation-count weights,
and peak allocated bits only; pure Lean computation inside adaptive client continuations is not
charged as machine time. Remaining open parts—resize operations, the `O(log² N)` seed-bit bound,
Lemma 4.3(a)–(b) expected bounds, and Word-RAM instruction-count realization—are tracked in #5349.

## Main definitions

* `maskUpdate`, `SmallTail`, `slotWidth`: bitwise masked update, small-tail length predicate, and
  active bit width of a zero-based slot.
* `TailedOp`, `TailedOp.Result`, `TailedOp.read`, `TailedOp.write`, `TailedOp.accessWeight`,
  `TailedOp.resizeWeight`, `TailedOp.opWeight`: tailed-space operations, read/write abbreviations,
  and weight-zero-length operation charges.
* `TailedSpace.State`, `TailedSpace.State.bitLen`, `TailedSpace.State.bit`,
  `TailedSpace.State.empty`, `TailedSpace.State.ofBits`, `TailedSpace.State.readSlot`,
  `TailedSpace.State.rmwSlot`, `TailedSpace.State.resize`: bounded width-`1` state and pure
  slot/resize operations.
* `TailedSpace.step`, `TailedSpace.valid`, `TailedSpace.spec`, `TailedSpace.Prog`,
  `TailedSpace.call`: deterministic tailed-space specification and client type.
* `SplitPort`, `SplitOp`, `SplitOp.Result`, `SplitOp.readWord`, `SplitOp.writeWord`,
  `SplitOp.readBit`, `SplitOp.writeBit`, `SplitOp.accessWeight`, `SplitOp.resizeWeight`,
  `SplitOp.opWeight`: split-tape ports, operations, read/write abbreviations, and charges.
* `SplitTape.State`, `SplitTape.State.wordLen`, `SplitTape.State.bitLen`,
  `SplitTape.State.totalBits`, `SplitTape.State.word`, `SplitTape.State.extraBit`,
  `SplitTape.State.flatBit`, `SplitTape.State.ofTapes`, `SplitTape.State.empty`,
  `SplitTape.State.ofFlatBits`: bounded two-tape state and flattened bit view.
* `SplitTape.step`, `SplitTape.valid`, `SplitTape.spec`, `SplitTape.Prog`, `SplitTape.call`,
  `SplitTape.repeatProg`, `SplitTape.rmwBits`, `SplitTape.peakBits`: deterministic split-tape
  specification, client combinators, and peak-bit tracker.

## Main results

* `testBit_maskUpdate`, `maskUpdate_lt_two_pow`, `maskUpdate_zero`, `maskUpdate_two_pow_sub_one`:
  bit-level, width, and identity laws for `maskUpdate`.
* `slotWidth_of_lt`, `slotWidth_of_eq`, `slotWidth_of_gt`: exact slot widths for `1 ≤ wCell`.
* `TailedSpace.State.mem_lt_two`, `TailedSpace.State.bit_eq_false_of_ge`,
  `TailedSpace.State.toNat_bit`, `TailedSpace.State.bit_ofBits`, `TailedSpace.State.ext_bits`,
  `TailedSpace.State.readSlot_fits`, `TailedSpace.State.readSlot_eq_zero_of_gt`,
  `TailedSpace.State.testBit_readSlot`, `TailedSpace.State.bit_resize`,
  `TailedSpace.State.readSlot_resize`, `TailedSpace.State.bit_rmwSlot`,
  `TailedSpace.State.readSlot_rmwSlot_self`, `TailedSpace.State.readSlot_rmwSlot_ne`,
  `TailedSpace.State.rmwSlot_zero`, `TailedSpace.State.resize_resize_of_le`,
  `TailedSpace.valid_preserves_ok`: extensionality, bit/slot read-write, and resize admissibility
  laws for `TailedSpace`.
* `SplitTape.State.word_fits`, `SplitTape.State.bits_mem_lt_two`,
  `SplitTape.State.toNat_extraBit`, `SplitTape.State.flatBit_eq_false_of_ge`,
  `SplitTape.State.flatBit_word`, `SplitTape.State.flatBit_extra`, `SplitTape.State.ext_cells`,
  `SplitTape.State.ext_flatBits`, `SplitTape.State.flatBit_ofFlatBits`,
  `SplitTape.step_rmwWord_words`, `SplitTape.step_rmwBit_bits`, `SplitTape.step_allocWord_words`,
  `SplitTape.step_releaseWord_words`, `SplitTape.step_allocBit_tapes`,
  `SplitTape.step_releaseBit_bits`, `SplitTape.step_rmwWord_zero`,
  `SplitTape.step_rmwBit_zero`, `SplitTape.peakBits_bind`: extensionality, flattening round-trip,
  step preservation, and peak-bit composition for `SplitTape`.
* `SplitTape.rmwBits_valid`, `SplitTape.rmwBits_result`, `SplitTape.rmwBits_state`,
  `SplitTape.rmwBits_lens`, `SplitTape.rmwBits_cost`, `SplitTape.repeatProg_call_cost`,
  `SplitTape.repeatProg_allocWord`, `SplitTape.repeatProg_releaseWord`,
  `SplitTape.repeatProg_allocBit`, `SplitTape.repeatProg_releaseBit`: contracts for contiguous
  bit-tape read-modify-write and iterated single-cell resizes.

## Implementation notes

* `slotWidth_le`, `TailedSpace.State.readSlot_lt`, `TailedSpace.step_rmw_zero`,
  `SplitTape.peakBits_call`, `SplitTape.step_rmwBit_bitLen`: thin interface lemmas (`rfl` or
  direct projections from exposed definitions).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

open Cslib.WordRAM (AddressSpace AddressSpaceStore Fits)
open Cslib.DataStructure.WordRAM.AddressSpace (toBits_mem_of_width_one)

/-! ## Masked updates, slot widths, and the small-tail predicate -/

/-- Replace each bit of `old` where `mask` is `1` with the corresponding bit of `val`, leaving all
other bits of `old` unchanged. Uses only bitwise XOR and AND, with no width-dependent complement. -/
@[expose] def maskUpdate (old mask val : ℕ) : ℕ :=
  old ^^^ ((old ^^^ val) &&& mask)

/-- Bitwise characterization of `maskUpdate`. -/
theorem testBit_maskUpdate (old mask val j : ℕ) :
    (maskUpdate old mask val).testBit j =
      if mask.testBit j then val.testBit j else old.testBit j := by
  dsimp only [maskUpdate]
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases old.testBit j <;> cases mask.testBit j <;> cases val.testBit j <;> rfl

/-- `maskUpdate` stays below `2 ^ k` whenever `old` and `mask` do, regardless of `val`. -/
theorem maskUpdate_lt_two_pow {old mask k : ℕ} (val : ℕ)
    (hold : old < 2 ^ k) (hmask : mask < 2 ^ k) :
    maskUpdate old mask val < 2 ^ k :=
  Nat.xor_lt_two_pow hold (Nat.and_lt_two_pow (old ^^^ val) hmask)

/-- A zero mask leaves `old` unchanged. -/
@[simp] theorem maskUpdate_zero (old val : ℕ) : maskUpdate old 0 val = old := by
  dsimp only [maskUpdate]
  rw [Nat.and_zero, Nat.xor_zero]

/-- A full `k`-bit mask replaces a `k`-bit `old` with `val % 2 ^ k`. -/
theorem maskUpdate_two_pow_sub_one {old k : ℕ} (val : ℕ) (hold : old < 2 ^ k) :
    maskUpdate old (2 ^ k - 1) val = val % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [testBit_maskUpdate, ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simp only [decide_eq_true hj, ↓reduceIte, Bool.and_true]
  · have hge : k ≤ j := Nat.le_of_not_lt hj
    have h0 : old.testBit j = false :=
      Nat.testBit_lt_two_pow (hold.trans_le (Nat.pow_le_pow_right Nat.two_pos hge))
    simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]

/-- Small-tail length condition relaxing [LiLiangYuZhou2024, Definition 4.2]: whenever the number of
complete words `M / wCell` is at most `wCell / 32`, the tail length `M % wCell` is at most
`15 * (M / wCell)`. At `wCell = 0`, this reduces to `M = 0`. -/
@[expose] def SmallTail (wCell M : ℕ) : Prop :=
  M / wCell ≤ wCell / 32 → M % wCell ≤ 15 * (M / wCell)

/-- Active bit width of zero-based slot `i` in an `M`-bit tape partitioned into `wCell`-bit words.
Equals `wCell` for `i < M / wCell`, `M % wCell` for `i = M / wCell`, and `0` above `M / wCell`
whenever `1 ≤ wCell`; equals `0` identically when `wCell = 0`. -/
@[expose] def slotWidth (wCell M i : ℕ) : ℕ :=
  min wCell (M - i * wCell)

/-- Every slot has active width at most `wCell`, including at `wCell = 0`. -/
theorem slotWidth_le (wCell M i : ℕ) : slotWidth wCell M i ≤ wCell :=
  Nat.min_le_left _ _

/-- Every complete slot `i < M / wCell` has active width `wCell`. -/
theorem slotWidth_of_lt {wCell M i : ℕ} (hi : i < M / wCell) :
    slotWidth wCell M i = wCell := by
  have h1 : (i + 1) * wCell ≤ (M / wCell) * wCell := Nat.mul_le_mul_right wCell hi
  have h2 : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
  rw [Nat.add_one_mul, Nat.mul_comm (M / wCell) wCell] at h1
  dsimp only [slotWidth]
  omega

/-- For `1 ≤ wCell`, the tail slot `M / wCell` has active width `M % wCell`. -/
theorem slotWidth_of_eq {wCell M : ℕ} (hw : 1 ≤ wCell) :
    slotWidth wCell M (M / wCell) = M % wCell := by
  have h1 : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
  have h2 : M % wCell < wCell := Nat.mod_lt M hw
  dsimp only [slotWidth]
  rw [Nat.mul_comm (M / wCell) wCell]
  omega

/-- Every slot strictly past `M / wCell` has active width `0`, including at `wCell = 0`. -/
theorem slotWidth_of_gt {wCell M i : ℕ} (hi : M / wCell < i) :
    slotWidth wCell M i = 0 := by
  rcases Nat.eq_zero_or_pos wCell with rfl | hw
  · exact Nat.min_eq_left (Nat.zero_le _)
  · have h1 : (M / wCell + 1) * wCell ≤ i * wCell := Nat.mul_le_mul_right wCell hi
    have h2 : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
    have h3 : M % wCell < wCell := Nat.mod_lt M hw
    rw [Nat.add_one_mul, Nat.mul_comm (M / wCell) wCell] at h1
    dsimp only [slotWidth]
    omega

/-! ## Tailed-space operations and specification -/

/-- Operations on a tailed bit-exact storage space of `wCell`-bit words plus a tail
([LiLiangYuZhou2024, Section 3.2]). -/
inductive TailedOp where
  /-- Masked read-modify-write of slot `i`: return the prior slot value, then overwrite each active
  bit `j < slotWidth wCell M i` where `m.testBit j` is `true` with `v.testBit j`. -/
  | rmw (i m v : ℕ)
  /-- Return the current total bit length `M` at zero access and resize weight. -/
  | len
  /-- Append one zero-initialized bit at the end of the tape. -/
  | allocBit
  /-- Release and clear the last bit of the tape. -/
  | releaseBit
  /-- Append `wCell` zero-initialized bits at the end of the tape. -/
  | allocWord
  /-- Release and clear the last `wCell` bits of the tape. -/
  | releaseWord
  deriving DecidableEq, Repr

namespace TailedOp

/-- Observation type of each `TailedOp`: `ℕ` for `rmw` and `len`, `Unit` for resizes. -/
abbrev Result : TailedOp → Type
  | .rmw _ _ _ | .len => ℕ
  | .allocBit | .releaseBit | .allocWord | .releaseWord => Unit

/-- Read slot `i` without modifying the tape (`m = 0`). -/
abbrev read (i : ℕ) : TailedOp := .rmw i 0 0

/-- Overwrite slot `i` with `v`, using mask `2 ^ wCell - 1` (clipped to the tail width on the tail
slot). -/
abbrev write (wCell i v : ℕ) : TailedOp := .rmw i (2 ^ wCell - 1) v

/-- Access weight of a `TailedOp`: `1` for `rmw`, `0` for `len` and resizes. -/
@[expose] def accessWeight : TailedOp → ℕ
  | .rmw _ _ _ => 1
  | .len | .allocBit | .releaseBit | .allocWord | .releaseWord => 0

/-- Resize weight of a `TailedOp`: `1` for allocations and releases, `0` for `rmw` and `len`. -/
@[expose] def resizeWeight : TailedOp → ℕ
  | .allocBit | .releaseBit | .allocWord | .releaseWord => 1
  | .rmw _ _ _ | .len => 0

/-- Combined access-and-resize weight of a `TailedOp` (`0` on `len`, `1` on all other ops). -/
@[expose] def opWeight (o : TailedOp) : ℕ := o.accessWeight + o.resizeWeight

end TailedOp

namespace TailedSpace

/-- Mathematical state of a tailed space: a bounded width-`1` `AddressSpace`. The length predicate
`ok` is kept out of `State` so abstraction functions remain total even for empty `ok`. -/
@[ext]
structure State where
  /-- Underlying single-bit address space, zero-filled at and above its frontier. -/
  tape : AddressSpace
  /-- The underlying address space has cell width `1`. -/
  width_eq : tape.width = 1
  /-- Every live cell is in `{0, 1}` and every cell at or above the frontier is `0`. -/
  bounded : tape.Bounded

namespace State

/-- Total number of allocated bits `M`. -/
abbrev bitLen (s : State) : ℕ := s.tape.frontier

/-- Bit at index `p` as a `Bool` (`false` at and above `s.bitLen`). -/
@[expose] def bit (s : State) (p : ℕ) : Bool := decide (s.tape.mem p = 1)

/-- The empty `0`-bit tailed space. -/
@[expose] def empty : State where
  tape := AddressSpace.empty 1
  width_eq := rfl
  bounded := AddressSpace.bounded_empty 1

instance : Inhabited State := ⟨empty⟩

/-- Build an `M`-bit tailed space from a Boolean bit stream `f`, zero-filling at and above `M`. -/
@[expose] def ofBits (M : ℕ) (f : ℕ → Bool) : State where
  tape := AddressSpace.ofMem 1 M (fun p => (f p).toNat)
  width_eq := rfl
  bounded := AddressSpace.ofMem_bounded fun p _ => Bool.toNat_lt (f p)

/-- Every cell of `s.tape` is strictly below `2`. -/
theorem mem_lt_two (s : State) (p : ℕ) : s.tape.mem p < 2 := by
  have h := s.bounded.mem_fits p
  rw [s.width_eq] at h
  exact h

/-- `s.bit p` is `false` at and above `s.bitLen`. -/
theorem bit_eq_false_of_ge (s : State) {p : ℕ} (hp : s.bitLen ≤ p) : s.bit p = false := by
  simp only [bit, s.bounded.zero_above hp]
  rfl

/-- Converting `s.bit p` back to `ℕ` recovers `s.tape.mem p`. -/
theorem toNat_bit (s : State) (p : ℕ) : (s.bit p).toNat = s.tape.mem p := by
  have hlt := s.mem_lt_two p
  dsimp only [bit]
  by_cases h1 : s.tape.mem p = 1
  · simp only [h1, decide_true, Bool.toNat_true]
  · simp only [decide_eq_false h1, Bool.toNat_false]
    omega

/-- Reading `bit` on `ofBits M f` returns `f p` below `M` and `false` at or above `M`. -/
theorem bit_ofBits (M : ℕ) (f : ℕ → Bool) (p : ℕ) :
    (ofBits M f).bit p = if p < M then f p else false := by
  by_cases hp : p < M
  · simp only [bit, ofBits, AddressSpace.ofMem, hp, ↓reduceIte]
    cases f p <;> rfl
  · simp only [bit, ofBits, AddressSpace.ofMem, hp, ↓reduceIte]
    rfl

/-- Two tailed-space states are equal when they have the same bit length and agree on live bits. -/
theorem ext_bits {s₁ s₂ : State} (hlen : s₁.bitLen = s₂.bitLen)
    (hbit : ∀ p < s₁.bitLen, s₁.bit p = s₂.bit p) : s₁ = s₂ := by
  apply State.ext
  refine AddressSpace.ext_of_zero_above (fun _ ha => s₁.bounded.zero_above ha)
    (fun _ ha => s₂.bounded.zero_above ha) (s₁.width_eq.trans s₂.width_eq.symm) hlen ?_
  intro p hp
  rw [← s₁.toNat_bit p, ← s₂.toNat_bit p, hbit p hp]

/-- Read slot `i` as a little-endian natural number of width `slotWidth wCell s.bitLen i` via
`AddressSpace.readBits`. -/
@[expose] def readSlot (s : State) (wCell i : ℕ) : ℕ :=
  s.tape.readBits (i * wCell) (slotWidth wCell s.bitLen i)

/-- Apply a masked write `(m, v)` to the active bits of slot `i`, clipping to
`slotWidth wCell s.bitLen i`. -/
@[expose] def rmwSlot (s : State) (wCell i m v : ℕ) : State :=
  let k := slotWidth wCell s.bitLen i
  ofBits s.bitLen fun p =>
    if i * wCell ≤ p ∧ p < i * wCell + k ∧ m.testBit (p - i * wCell) = true then
      v.testBit (p - i * wCell)
    else
      s.bit p

/-- Resize `s` to `M'` bits, keeping bits below `min s.bitLen M'`, zero-initializing newly added
bits, and clearing released bits. -/
@[expose] def resize (s : State) (M' : ℕ) : State where
  tape := AddressSpace.ofMem 1 M' s.tape.mem
  width_eq := rfl
  bounded := AddressSpace.ofMem_bounded fun p _ => s.mem_lt_two p

/-- `readSlot` fits strictly below `2 ^ slotWidth wCell s.bitLen i`. -/
theorem readSlot_lt (s : State) (wCell i : ℕ) :
    s.readSlot wCell i < 2 ^ slotWidth wCell s.bitLen i :=
  Nat.ofBits_lt_two_pow _

/-- `readSlot` fits in `wCell` bits, including on the tail and at `wCell = 0`. -/
theorem readSlot_fits (s : State) (wCell i : ℕ) : Fits wCell (s.readSlot wCell i) :=
  (s.readSlot_lt wCell i).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (slotWidth_le wCell s.bitLen i))

/-- Bitwise characterization of `readSlot`. -/
theorem testBit_readSlot (s : State) (wCell i j : ℕ) :
    (s.readSlot wCell i).testBit j =
      if j < slotWidth wCell s.bitLen i then s.bit (i * wCell + j) else false := by
  dsimp only [readSlot, AddressSpace.readBits]
  by_cases hj : j < slotWidth wCell s.bitLen i
  · rw [ite_eq_left hj, Nat.testBit_ofBits_lt _ _ hj,
      toBits_mem_of_width_one s.width_eq s.bounded]
    rfl
  · rw [ite_eq_right hj, Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hj)]

/-- Reading a slot of `s.resize M'` masks `s.readSlot wCell i` to the new active slot width. -/
theorem readSlot_resize (s : State) (wCell M' i : ℕ) :
    (s.resize M').readSlot wCell i =
      s.readSlot wCell i &&& (2 ^ slotWidth wCell M' i - 1) := by
  have hlen : (s.resize M').bitLen = M' := rfl
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_readSlot, hlen, testBit_readSlot]
  by_cases hjM : j < slotWidth wCell M' i
  · have hM : i * wCell + j < M' := by
      have h1 : slotWidth wCell M' i ≤ M' - i * wCell := Nat.min_le_right _ _
      omega
    have hbit : (s.resize M').bit (i * wCell + j) = s.bit (i * wCell + j) := by
      simp only [bit, resize, AddressSpace.ofMem, ite_eq_left hM]
    rw [ite_eq_left hjM, hbit, decide_eq_true hjM, Bool.and_true]
    by_cases hjs : j < slotWidth wCell s.bitLen i
    · rw [ite_eq_left hjs]
    · have hs : s.bitLen ≤ i * wCell + j := by
        have h1 : slotWidth wCell s.bitLen i = min wCell (s.bitLen - i * wCell) := rfl
        have h2 : slotWidth wCell M' i ≤ wCell := slotWidth_le wCell M' i
        omega
      rw [ite_eq_right hjs, s.bit_eq_false_of_ge hs]
  · rw [ite_eq_right hjM, decide_eq_false hjM, Bool.and_false]

/-- Reading a slot strictly past `s.bitLen / wCell` yields `0`. -/
theorem readSlot_eq_zero_of_gt (s : State) {wCell i : ℕ}
    (hi : s.bitLen / wCell < i) : s.readSlot wCell i = 0 := by
  have h := s.readSlot_lt wCell i
  rw [slotWidth_of_gt hi, Nat.pow_zero] at h
  omega

/-- Bitwise characterization of `resize`. -/
theorem bit_resize (s : State) (M' p : ℕ) :
    (s.resize M').bit p = if p < M' then s.bit p else false := by
  by_cases hp : p < M'
  · simp only [bit, resize, AddressSpace.ofMem, hp, ↓reduceIte]
  · simp only [bit, resize, AddressSpace.ofMem, hp, ↓reduceIte]
    rfl

/-- Growing to `M' ≥ s.bitLen` and resizing back to `s.bitLen` recovers `s`. -/
theorem resize_resize_of_le (s : State) {M' : ℕ} (h : s.bitLen ≤ M') :
    (s.resize M').resize s.bitLen = s := by
  refine ext_bits rfl fun p hp => ?_
  have hp' : p < s.bitLen := hp
  rw [bit_resize, bit_resize, ite_eq_left hp', ite_eq_left (Nat.lt_of_lt_of_le hp' h)]

/-- Bitwise characterization of `rmwSlot` on every index `p`. -/
theorem bit_rmwSlot (s : State) (wCell i m v p : ℕ) :
    (s.rmwSlot wCell i m v).bit p =
      if i * wCell ≤ p ∧ p < i * wCell + slotWidth wCell s.bitLen i ∧
          m.testBit (p - i * wCell) = true then
        v.testBit (p - i * wCell)
      else
        s.bit p := by
  dsimp only [rmwSlot]
  rw [bit_ofBits]
  by_cases hp : p < s.bitLen
  · rw [ite_eq_left hp]
  · have hnot : ¬ (i * wCell ≤ p ∧ p < i * wCell + slotWidth wCell s.bitLen i ∧
        m.testBit (p - i * wCell) = true) := by
      have hle : slotWidth wCell s.bitLen i ≤ s.bitLen - i * wCell := Nat.min_le_right _ _
      omega
    rw [ite_eq_right hp, ite_eq_right hnot, s.bit_eq_false_of_ge (Nat.le_of_not_lt hp)]

/-- `rmwSlot` with mask `0` leaves `s` unchanged. -/
theorem rmwSlot_zero (s : State) (wCell i v : ℕ) : s.rmwSlot wCell i 0 v = s := by
  refine ext_bits rfl fun p _ => ?_
  simp only [bit_rmwSlot, Nat.zero_testBit, Bool.false_eq_true, and_false, ↓reduceIte]

/-- Reading back slot `i` after `rmwSlot` equals `maskUpdate` with the mask clipped to
`slotWidth wCell s.bitLen i`. -/
theorem readSlot_rmwSlot_self (s : State) (wCell i m v : ℕ) :
    (s.rmwSlot wCell i m v).readSlot wCell i =
      maskUpdate (s.readSlot wCell i) (m &&& (2 ^ slotWidth wCell s.bitLen i - 1)) v := by
  have hlen : (s.rmwSlot wCell i m v).bitLen = s.bitLen := rfl
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readSlot, hlen, testBit_maskUpdate, testBit_readSlot, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < slotWidth wCell s.bitLen i
  · rw [ite_eq_left hj, ite_eq_left hj, bit_rmwSlot, decide_eq_true hj, Bool.and_true]
    simp only [Nat.le_add_right, Nat.add_lt_add_left hj, Nat.add_sub_cancel_left, true_and]
  · rw [ite_eq_right hj, ite_eq_right hj, decide_eq_false hj, Bool.and_false]
    rfl

/-- `rmwSlot` on slot `i` leaves every distinct slot `j ≠ i` unchanged. -/
theorem readSlot_rmwSlot_ne (s : State) (wCell : ℕ) {i j : ℕ} (m v : ℕ) (hne : j ≠ i) :
    (s.rmwSlot wCell i m v).readSlot wCell j = s.readSlot wCell j := by
  have hlen : (s.rmwSlot wCell i m v).bitLen = s.bitLen := rfl
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [testBit_readSlot, hlen, testBit_readSlot]
  by_cases hr : r < slotWidth wCell s.bitLen j
  · have hrw : r < wCell := Nat.lt_of_lt_of_le hr (slotWidth_le wCell s.bitLen j)
    have hsw : slotWidth wCell s.bitLen i ≤ wCell := slotWidth_le wCell s.bitLen i
    have hnot : ¬ (i * wCell ≤ j * wCell + r ∧
        j * wCell + r < i * wCell + slotWidth wCell s.bitLen i ∧
        m.testBit (j * wCell + r - i * wCell) = true) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (j + 1) * wCell ≤ i * wCell := Nat.mul_le_mul_right wCell hlt
        rw [Nat.add_one_mul] at hmul
        omega
      · have hmul : (i + 1) * wCell ≤ j * wCell := Nat.mul_le_mul_right wCell hgt
        rw [Nat.add_one_mul] at hmul
        omega
    rw [ite_eq_left hr, ite_eq_left hr, bit_rmwSlot, ite_eq_right hnot]
  · rw [ite_eq_right hr, ite_eq_right hr]

end State

/-- Total transition function of a tailed space of cell width `wCell`. -/
@[expose] def step (wCell : ℕ) (s : State) : (o : TailedOp) → State × o.Result
  | .rmw i m v => (s.rmwSlot wCell i m v, s.readSlot wCell i)
  | .len => (s, s.bitLen)
  | .allocBit => (s.resize (s.bitLen + 1), ())
  | .releaseBit => (s.resize (s.bitLen - 1), ())
  | .allocWord => (s.resize (s.bitLen + wCell), ())
  | .releaseWord => (s.resize (s.bitLen - wCell), ())

/-- Admissibility of a `TailedOp` at cell width `wCell` under resize-length predicate `ok`. At an
aligned length (`s.bitLen % wCell = 0`) or at `wCell = 0`, `rmw` at `i = s.bitLen / wCell` admits
the empty tail slot (`slotWidth = 0`) as a zero-valued no-op with unit access weight. -/
@[expose] def valid (wCell : ℕ) (ok : ℕ → Prop) (s : State) : TailedOp → Prop
  | .rmw i m v => i ≤ s.bitLen / wCell ∧ Fits wCell m ∧ Fits wCell v
  | .len => True
  | .allocBit => ok (s.bitLen + 1)
  | .releaseBit => 1 ≤ s.bitLen ∧ ok (s.bitLen - 1)
  | .allocWord => ok (s.bitLen + wCell)
  | .releaseWord => wCell ≤ s.bitLen ∧ ok (s.bitLen - wCell)

/-- Deterministic `StateTransitionSpec` for a tailed space of cell width `wCell`, checking `ok` on
the post-resize bit length of every allocation or release. -/
abbrev spec (wCell : ℕ) (ok : ℕ → Prop := fun _ => True) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := State) (Op := TailedOp) (Result := TailedOp.Result)
    (step wCell) (valid wCell ok)

/-- Adaptive client programs over `TailedOp`. -/
abbrev Prog (α : Type) : Type := PFunctor.FreeM ⟨TailedOp, TailedOp.Result⟩ α

/-- Invoke a single `TailedOp` in a `TailedSpace.Prog`. -/
abbrev call (o : TailedOp) : Prog o.Result :=
  PFunctor.FreeM.lift (P := ⟨TailedOp, TailedOp.Result⟩) o

/-- A zero-mask `rmw` leaves the tailed-space state unchanged. -/
theorem step_rmw_zero (wCell : ℕ) (s : State) (i v : ℕ) :
    (step wCell s (.rmw i 0 v)).1 = s :=
  s.rmwSlot_zero wCell i v

/-- Every admissible `TailedOp` preserves `ok s.bitLen`. -/
theorem valid_preserves_ok {wCell : ℕ} {ok : ℕ → Prop} {s : State} {o : TailedOp}
    (hok : ok s.bitLen) (hv : valid wCell ok s o) :
    ok (step wCell s o).1.bitLen := by
  cases o with
  | rmw _ _ _ | len => exact hok
  | allocBit | allocWord => exact hv
  | releaseBit | releaseWord => exact hv.2

end TailedSpace

/-! ## Split-tape ports, operations, and specification -/

/-- Port indices of a split tape: the `wCell`-bit word tape and the `1`-bit extra-bit tape. -/
inductive SplitPort where
  /-- Word tape of cell width `wCell`. -/
  | words
  /-- Extra-bit tape of cell width `1` and frontier strictly below `2 * wCell`. -/
  | bits
  deriving DecidableEq, Repr

/-- Operations on a split tape ([LiLiangYuZhou2024, Section 4.2]). -/
inductive SplitOp where
  /-- Masked read-modify-write of word-tape cell `i`, returning the prior word. -/
  | rmwWord (i m v : ℕ)
  /-- Masked read-modify-write of bit-tape cell `p`, returning the prior bit. -/
  | rmwBit (p m v : ℕ)
  /-- Return the current word-tape length at zero access and resize weight. -/
  | lenWord
  /-- Return the current bit-tape length at zero access and resize weight. -/
  | lenBit
  /-- Append one zero-initialized `wCell`-bit word to the word tape. -/
  | allocWord
  /-- Release and clear the last word of the word tape. -/
  | releaseWord
  /-- Append one zero-initialized bit to the bit tape (admissible when `L_bit + 1 < 2 * wCell`). -/
  | allocBit
  /-- Release and clear the last bit of the bit tape. -/
  | releaseBit
  deriving DecidableEq, Repr

namespace SplitOp

/-- Observation type of each `SplitOp`: `ℕ` for accesses and length queries, `Unit` for resizes. -/
abbrev Result : SplitOp → Type
  | .rmwWord _ _ _ | .rmwBit _ _ _ | .lenWord | .lenBit => ℕ
  | .allocWord | .releaseWord | .allocBit | .releaseBit => Unit

/-- Read word-tape cell `i` without modifying it (`m = 0`). -/
abbrev readWord (i : ℕ) : SplitOp := .rmwWord i 0 0

/-- Overwrite word-tape cell `i` with `v` (`m = 2 ^ wCell - 1`). -/
abbrev writeWord (wCell i v : ℕ) : SplitOp := .rmwWord i (2 ^ wCell - 1) v

/-- Read bit-tape cell `p` without modifying it (`m = 0`). -/
abbrev readBit (p : ℕ) : SplitOp := .rmwBit p 0 0

/-- Overwrite bit-tape cell `p` with `v` (`m = 1`). -/
abbrev writeBit (p v : ℕ) : SplitOp := .rmwBit p 1 v

/-- Access weight of a `SplitOp`: `1` for `rmwWord` and `rmwBit`, `0` otherwise. -/
@[expose] def accessWeight : SplitOp → ℕ
  | .rmwWord _ _ _ | .rmwBit _ _ _ => 1
  | .lenWord | .lenBit | .allocWord | .releaseWord | .allocBit | .releaseBit => 0

/-- Resize weight of a `SplitOp`: `1` for allocations and releases, `0` otherwise. -/
@[expose] def resizeWeight : SplitOp → ℕ
  | .allocWord | .releaseWord | .allocBit | .releaseBit => 1
  | .rmwWord _ _ _ | .rmwBit _ _ _ | .lenWord | .lenBit => 0

/-- Combined access-and-resize weight of a `SplitOp` (`0` on `lenWord` and `lenBit`, `1` on all
other operations). -/
@[expose] def opWeight (o : SplitOp) : ℕ := o.accessWeight + o.resizeWeight

end SplitOp

namespace SplitTape

/-- Mathematical state of a split tape at cell width `wCell`: a bounded two-port
`AddressSpaceStore SplitPort` with widths `wCell` and `1` and strictly fewer than `2 * wCell`
extra bits. Empty when `wCell = 0`. -/
@[ext]
structure State (wCell : ℕ) where
  /-- Two-port backing store indexed by `SplitPort`. -/
  store : AddressSpaceStore SplitPort
  /-- The word tape has cell width `wCell`. -/
  words_width : (store .words).width = wCell
  /-- The bit tape has cell width `1`. -/
  bits_width : (store .bits).width = 1
  /-- Both tapes are bounded and zero-filled at and above their frontiers. -/
  bounded : store.Bounded
  /-- The bit tape holds strictly fewer than `2 * wCell` bits. -/
  bitLen_lt : (store .bits).frontier < 2 * wCell

namespace State

/-- Number of allocated `wCell`-bit words on the word tape. -/
abbrev wordLen {wCell : ℕ} (s : State wCell) : ℕ := (s.store .words).frontier

/-- Number of allocated extra bits on the bit tape. -/
abbrev bitLen {wCell : ℕ} (s : State wCell) : ℕ := (s.store .bits).frontier

/-- Total allocated bits `wCell * s.wordLen + s.bitLen`. -/
abbrev totalBits {wCell : ℕ} (s : State wCell) : ℕ := wCell * s.wordLen + s.bitLen

/-- Contents of word-tape cell `i` (`0` at and above `s.wordLen`). -/
abbrev word {wCell : ℕ} (s : State wCell) (i : ℕ) : ℕ := (s.store .words).mem i

/-- Contents of bit-tape cell `p` as a `Bool` (`false` at and above `s.bitLen`). -/
@[expose] def extraBit {wCell : ℕ} (s : State wCell) (p : ℕ) : Bool :=
  decide ((s.store .bits).mem p = 1)

/-- Flattened little-endian bit view concatenating the word tape followed by the bit tape. -/
@[expose] def flatBit {wCell : ℕ} (s : State wCell) (q : ℕ) : Bool :=
  if q < wCell * s.wordLen then
    (s.word (q / wCell)).testBit (q % wCell)
  else
    s.extraBit (q - wCell * s.wordLen)

/-- Assemble a `SplitTape.State` from its word and bit `AddressSpace` banks. -/
@[expose] def ofTapes {wCell : ℕ} (words bits : AddressSpace)
    (hww : words.width = wCell) (hbw : bits.width = 1)
    (hwb : words.Bounded) (hbb : bits.Bounded) (hlt : bits.frontier < 2 * wCell) :
    State wCell where
  store
    | .words => words
    | .bits => bits
  words_width := hww
  bits_width := hbw
  bounded
    | .words => hwb
    | .bits => hbb
  bitLen_lt := hlt

/-- The empty split tape for `1 ≤ wCell`. -/
@[expose] def empty (wCell : ℕ) (hw : 1 ≤ wCell) : State wCell :=
  ofTapes (AddressSpace.empty wCell) (AddressSpace.empty 1) rfl rfl
    (AddressSpace.bounded_empty wCell) (AddressSpace.bounded_empty 1)
    (show 0 < 2 * wCell by omega)

/-- At `wCell = 0`, no split-tape state satisfies `L_bit < 2 * 0`. -/
instance instIsEmptyZero : IsEmpty (State 0) :=
  ⟨fun s => Nat.not_lt_zero _ s.bitLen_lt⟩

/-- Pack a Boolean bit stream `f` into `lw` little-endian `wCell`-bit words followed by `lb` extra
bits. -/
@[expose] def ofFlatBits (wCell lw lb : ℕ) (hlb : lb < 2 * wCell) (f : ℕ → Bool) :
    State wCell :=
  ofTapes
    (AddressSpace.ofMem wCell lw fun i => Nat.ofBits fun b : Fin wCell => f (i * wCell + b.val))
    (AddressSpace.ofMem 1 lb fun p => (f (wCell * lw + p)).toNat)
    rfl rfl
    (AddressSpace.ofMem_bounded fun _ _ => by exact Nat.ofBits_lt_two_pow _)
    (AddressSpace.ofMem_bounded fun p _ => Bool.toNat_lt (f (wCell * lw + p)))
    hlb

/-- Every word-tape cell fits in `wCell` bits. -/
theorem word_fits {wCell : ℕ} (s : State wCell) (i : ℕ) : Fits wCell (s.word i) := by
  have h := (s.bounded .words).mem_fits i
  rw [s.words_width] at h
  exact h

/-- Every bit-tape cell is strictly below `2`. -/
theorem bits_mem_lt_two {wCell : ℕ} (s : State wCell) (p : ℕ) :
    (s.store .bits).mem p < 2 := by
  have h := (s.bounded .bits).mem_fits p
  rw [s.bits_width] at h
  exact h

/-- Converting `s.extraBit p` back to `ℕ` recovers `(s.store .bits).mem p`. -/
theorem toNat_extraBit {wCell : ℕ} (s : State wCell) (p : ℕ) :
    (s.extraBit p).toNat = (s.store .bits).mem p := by
  have hlt := s.bits_mem_lt_two p
  dsimp only [extraBit]
  by_cases h1 : (s.store .bits).mem p = 1
  · simp only [h1, decide_true, Bool.toNat_true]
  · simp only [decide_eq_false h1, Bool.toNat_false]
    omega

/-- Two split-tape states are equal when their tape lengths, live words, and live extra bits agree.
-/
theorem ext_cells {wCell : ℕ} {s₁ s₂ : State wCell}
    (hlw : s₁.wordLen = s₂.wordLen) (hlb : s₁.bitLen = s₂.bitLen)
    (hw : ∀ i < s₁.wordLen, s₁.word i = s₂.word i)
    (hb : ∀ p < s₁.bitLen, s₁.extraBit p = s₂.extraBit p) : s₁ = s₂ := by
  apply State.ext
  funext port
  cases port with
  | words =>
    exact AddressSpace.ext_of_zero_above (fun _ ha => (s₁.bounded .words).zero_above ha)
      (fun _ ha => (s₂.bounded .words).zero_above ha)
      (s₁.words_width.trans s₂.words_width.symm) hlw hw
  | bits =>
    refine AddressSpace.ext_of_zero_above (fun _ ha => (s₁.bounded .bits).zero_above ha)
      (fun _ ha => (s₂.bounded .bits).zero_above ha)
      (s₁.bits_width.trans s₂.bits_width.symm) hlb fun p hp => ?_
    rw [← s₁.toNat_extraBit p, ← s₂.toNat_extraBit p, hb p hp]

/-- Reading a word-tape bit through `flatBit`. -/
theorem flatBit_word {wCell : ℕ} (s : State wCell) {i r : ℕ}
    (hi : i < s.wordLen) (hr : r < wCell) :
    s.flatBit (i * wCell + r) = (s.word i).testBit r := by
  have hlt : i * wCell + r < wCell * s.wordLen := by
    have h1 : (i + 1) * wCell ≤ s.wordLen * wCell := Nat.mul_le_mul_right wCell hi
    rw [Nat.add_one_mul, Nat.mul_comm s.wordLen wCell] at h1
    omega
  dsimp only [flatBit]
  rw [ite_eq_left hlt, Nat.mul_comm i wCell, Nat.mul_add_div (Nat.zero_lt_of_lt hr),
    Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Reading an extra bit through `flatBit`. -/
theorem flatBit_extra {wCell : ℕ} (s : State wCell) (p : ℕ) :
    s.flatBit (wCell * s.wordLen + p) = s.extraBit p := by
  dsimp only [flatBit]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Two split-tape states with matching tape lengths are equal when all live flattened bits agree.
-/
theorem ext_flatBits {wCell : ℕ} {s₁ s₂ : State wCell}
    (hlw : s₁.wordLen = s₂.wordLen) (hlb : s₁.bitLen = s₂.bitLen)
    (hf : ∀ q < s₁.totalBits, s₁.flatBit q = s₂.flatBit q) : s₁ = s₂ := by
  refine ext_cells hlw hlb (fun i hi => Nat.eq_of_testBit_eq fun r => ?_) (fun p hp => ?_)
  · by_cases hr : r < wCell
    · have h1 : (i + 1) * wCell ≤ s₁.wordLen * wCell := Nat.mul_le_mul_right wCell hi
      rw [Nat.add_one_mul, Nat.mul_comm s₁.wordLen wCell] at h1
      have hlt : i * wCell + r < s₁.totalBits := by
        dsimp only [totalBits]
        omega
      rw [← s₁.flatBit_word hi hr, ← s₂.flatBit_word (hlw ▸ hi) hr, hf _ hlt]
    · have hge : wCell ≤ r := Nat.le_of_not_lt hr
      have hpow : 2 ^ wCell ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos hge
      rw [Nat.testBit_lt_two_pow ((s₁.word_fits i).trans_le hpow),
        Nat.testBit_lt_two_pow ((s₂.word_fits i).trans_le hpow)]
  · rw [← s₁.flatBit_extra p, ← s₂.flatBit_extra p, ← hlw]
    have hlt : wCell * s₁.wordLen + p < s₁.totalBits := by
      dsimp only [totalBits]
      omega
    exact hf (wCell * s₁.wordLen + p) hlt

/-- Reading `flatBit` on `ofFlatBits` recovers `f q` below `wCell * lw + lb` and `false` above. -/
theorem flatBit_ofFlatBits (wCell lw lb : ℕ) (hlb : lb < 2 * wCell) (f : ℕ → Bool) (q : ℕ) :
    (ofFlatBits wCell lw lb hlb f).flatBit q =
      if q < wCell * lw + lb then f q else false := by
  have hwl : (ofFlatBits wCell lw lb hlb f).wordLen = lw := rfl
  rw [flatBit, hwl]
  by_cases hqw : q < wCell * lw
  · have hw : 0 < wCell := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_mul] at hqw
      exact Nat.not_lt_zero q hqw
    have hqdiv : q / wCell < lw := (Nat.div_lt_iff_lt_mul hw).mpr (Nat.mul_comm wCell lw ▸ hqw)
    have hqr : q % wCell < wCell := Nat.mod_lt q hw
    have htot : q < wCell * lw + lb := by omega
    rw [ite_eq_left hqw, ite_eq_left htot]
    dsimp only [ofFlatBits, ofTapes, word, AddressSpace.ofMem]
    rw [ite_eq_left hqdiv, Nat.testBit_ofBits_lt _ _ hqr, Nat.mul_comm (q / wCell) wCell,
      Nat.div_add_mod]
  · rw [ite_eq_right hqw]
    dsimp only [ofFlatBits, ofTapes, extraBit, AddressSpace.ofMem]
    by_cases hqb : q < wCell * lw + lb
    · have hsub : q - wCell * lw < lb := by omega
      rw [ite_eq_left hqb]
      simp only [ite_eq_left hsub, Nat.add_sub_cancel' (Nat.le_of_not_lt hqw)]
      cases f q <;> rfl
    · have hsub : ¬ q - wCell * lw < lb := by omega
      rw [ite_eq_right hqb]
      simp only [ite_eq_right hsub]
      rfl

/-- `s.flatBit q` is `false` at and above `s.totalBits`. -/
theorem flatBit_eq_false_of_ge {wCell : ℕ} (s : State wCell) {q : ℕ}
    (hq : s.totalBits ≤ q) : s.flatBit q = false := by
  dsimp only [flatBit, extraBit, totalBits] at hq ⊢
  rw [ite_eq_right (Nat.not_lt_of_ge (le_trans (Nat.le_add_right _ _) hq))]
  have hge : (s.store SplitPort.bits).frontier ≤ q - wCell * s.wordLen :=
    Nat.le_sub_of_add_le' hq
  have hz := (s.bounded .bits).zero_above hge
  simp only [hz]
  rfl

end State

private theorem write_getD_width (t : AddressSpace) (a v : ℕ) :
    ((t.write? a v).getD t).width = t.width := by
  dsimp only [AddressSpace.write?]
  split_ifs <;> rfl

private theorem write_getD_frontier (t : AddressSpace) (a v : ℕ) :
    ((t.write? a v).getD t).frontier = t.frontier := by
  dsimp only [AddressSpace.write?]
  split_ifs <;> rfl

private theorem write_getD_bounded {t : AddressSpace} (ht : t.Bounded) (a v : ℕ) :
    ((t.write? a v).getD t).Bounded := by
  cases hw : t.write? a v with
  | none => exact ht
  | some t' => exact ht.write? hw

private theorem push_zero_getD_bounded {t : AddressSpace} (ht : t.Bounded) :
    ((t.push? 0).getD t).Bounded := by
  cases hp : t.push? 0 with
  | none => exact ht
  | some t' => exact ht.push? hp

private theorem pop_getD_width (t : AddressSpace) :
    (t.pop?.getD t).width = t.width := by
  dsimp only [AddressSpace.pop?]
  split_ifs <;> rfl

private theorem pop_getD_frontier_le (t : AddressSpace) :
    (t.pop?.getD t).frontier ≤ t.frontier := by
  dsimp only [AddressSpace.pop?]
  split_ifs
  · exact Nat.sub_le _ _
  · exact le_rfl

private theorem pop_getD_bounded {t : AddressSpace} (ht : t.Bounded) :
    (t.pop?.getD t).Bounded := by
  cases hp : t.pop? with
  | none => exact ht
  | some t' => exact ht.pop? hp

/-- Total transition function of a split tape of cell width `wCell`. Mutating operations delegate to
`AddressSpace.write?`, `AddressSpace.push?`, and `AddressSpace.pop?`, clipping masks to the port
width; `step` leaves the state unchanged on out-of-bounds indices, empty releases, and `allocBit`
when `s.bitLen + 1 ≥ 2 * wCell` (while in-bounds `rmw` with non-fitting `m` or `v` still updates the
low port-width bits after clipping the mask). -/
@[expose] def step (wCell : ℕ) (s : State wCell) : (o : SplitOp) → State wCell × o.Result
  | .rmwWord i m v =>
    let old := s.word i
    let nv := maskUpdate old (m &&& (2 ^ wCell - 1)) v
    (State.ofTapes (((s.store .words).write? i nv).getD (s.store .words)) (s.store .bits)
      (by exact (write_getD_width _ _ _).trans s.words_width) s.bits_width
      (by exact write_getD_bounded (s.bounded .words) _ _) (s.bounded .bits) s.bitLen_lt, old)
  | .rmwBit p m v =>
    let old := (s.store .bits).mem p
    let nv := maskUpdate old (m &&& 1) v
    (State.ofTapes (s.store .words) (((s.store .bits).write? p nv).getD (s.store .bits))
      s.words_width (by exact (write_getD_width _ _ _).trans s.bits_width) (s.bounded .words)
      (by exact write_getD_bounded (s.bounded .bits) _ _)
      (by exact lt_of_eq_of_lt (write_getD_frontier _ _ _) s.bitLen_lt), old)
  | .lenWord => (s, s.wordLen)
  | .lenBit => (s, s.bitLen)
  | .allocWord =>
    (State.ofTapes (((s.store .words).push? 0).getD (s.store .words)) (s.store .bits)
      (by exact (congrArg AddressSpace.width (AddressSpace.push_zero_getD _)).trans s.words_width)
      s.bits_width (by exact push_zero_getD_bounded (s.bounded .words))
      (s.bounded .bits) s.bitLen_lt, ())
  | .releaseWord =>
    (State.ofTapes ((s.store .words).pop?.getD (s.store .words)) (s.store .bits)
      (by exact (pop_getD_width _).trans s.words_width) s.bits_width
      (by exact pop_getD_bounded (s.bounded .words)) (s.bounded .bits) s.bitLen_lt, ())
  | .allocBit =>
    if h : s.bitLen + 1 < 2 * wCell then
      (State.ofTapes (s.store .words) (((s.store .bits).push? 0).getD (s.store .bits))
        s.words_width
        (by exact (congrArg AddressSpace.width (AddressSpace.push_zero_getD _)).trans s.bits_width)
        (s.bounded .words) (by exact push_zero_getD_bounded (s.bounded .bits))
        (by exact (lt_of_eq_of_lt
              (congrArg AddressSpace.frontier (AddressSpace.push_zero_getD _)) h)), ())
    else
      (s, ())
  | .releaseBit =>
    (State.ofTapes (s.store .words) ((s.store .bits).pop?.getD (s.store .bits))
      s.words_width (by exact (pop_getD_width _).trans s.bits_width) (s.bounded .words)
      (by exact pop_getD_bounded (s.bounded .bits))
      (by exact Nat.lt_of_le_of_lt (pop_getD_frontier_le _) s.bitLen_lt), ())

/-- Admissibility of a `SplitOp` at cell width `wCell`. -/
@[expose] def valid (wCell : ℕ) (s : State wCell) : SplitOp → Prop
  | .rmwWord i m v => i < s.wordLen ∧ Fits wCell m ∧ Fits wCell v
  | .rmwBit p m v => p < s.bitLen ∧ Fits 1 m ∧ Fits 1 v
  | .lenWord | .lenBit | .allocWord => True
  | .releaseWord => 1 ≤ s.wordLen
  | .allocBit => s.bitLen + 1 < 2 * wCell
  | .releaseBit => 1 ≤ s.bitLen

/-- Deterministic `StateTransitionSpec` for a split tape of cell width `wCell`. -/
abbrev spec (wCell : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := State wCell) (Op := SplitOp) (Result := SplitOp.Result)
    (step wCell) (valid wCell)

/-- Word-tape bank after an in-bounds `rmwWord` (the bit tape is unchanged). -/
theorem step_rmwWord_words {wCell : ℕ} (s : State wCell) {i : ℕ} (m v : ℕ)
    (hi : i < s.wordLen) :
    (step wCell s (.rmwWord i m v)).1.store .words =
      ⟨wCell, s.wordLen,
        Function.update (s.store .words).mem i
          (maskUpdate (s.word i) (m &&& (2 ^ wCell - 1)) v)⟩ := by
  have hfit : Fits (s.store .words).width
      (maskUpdate (s.word i) (m &&& (2 ^ wCell - 1)) v) := by
    rw [s.words_width]
    exact maskUpdate_lt_two_pow v (s.word_fits i) (Nat.and_two_pow_sub_one_lt m wCell)
  dsimp only [step, State.ofTapes]
  rw [AddressSpace.write?_eq_some.mpr ⟨hi, hfit, rfl⟩, Option.getD_some, s.words_width]

/-- Bit-tape bank after an in-bounds `rmwBit` (the word tape is unchanged). -/
theorem step_rmwBit_bits {wCell : ℕ} (s : State wCell) {p : ℕ} (m v : ℕ)
    (hp : p < s.bitLen) :
    (step wCell s (.rmwBit p m v)).1.store .bits =
      ⟨1, s.bitLen,
        Function.update (s.store .bits).mem p
          (maskUpdate ((s.store .bits).mem p) (m &&& 1) v)⟩ := by
  have hm : m &&& 1 < 2 ^ 1 := Nat.and_two_pow_sub_one_lt m 1
  have hfit : Fits (s.store .bits).width
      (maskUpdate ((s.store .bits).mem p) (m &&& 1) v) := by
    rw [s.bits_width]
    exact maskUpdate_lt_two_pow v (s.bits_mem_lt_two p) hm
  dsimp only [step, State.ofTapes]
  rw [AddressSpace.write?_eq_some.mpr ⟨hp, hfit, rfl⟩, Option.getD_some, s.bits_width]

/-- Word-tape bank after `allocWord` (the bit tape is unchanged). -/
theorem step_allocWord_words {wCell : ℕ} (s : State wCell) :
    (step wCell s .allocWord).1.store .words =
      ⟨wCell, s.wordLen + 1, (s.store .words).mem⟩ := by
  dsimp only [step, State.ofTapes]
  rw [AddressSpace.push_zero_getD, s.words_width,
    Function.update_eq_self_iff.mpr ((s.bounded .words).zero_above le_rfl).symm]

/-- Word-tape bank after an admissible `releaseWord` (the bit tape is unchanged). -/
theorem step_releaseWord_words {wCell : ℕ} (s : State wCell) (h : 1 ≤ s.wordLen) :
    (step wCell s .releaseWord).1.store .words =
      ⟨wCell, s.wordLen - 1, Function.update (s.store .words).mem (s.wordLen - 1) 0⟩ := by
  dsimp only [step, State.ofTapes]
  rw [AddressSpace.pop?_eq_some.mpr ⟨h, rfl⟩, Option.getD_some, s.words_width]

/-- Both banks after an admissible `allocBit`. -/
theorem step_allocBit_tapes {wCell : ℕ} (s : State wCell) (h : s.bitLen + 1 < 2 * wCell) :
    (step wCell s .allocBit).1.store .words = s.store .words ∧
      (step wCell s .allocBit).1.store .bits =
        ⟨1, s.bitLen + 1, (s.store .bits).mem⟩ := by
  dsimp only [step]
  rw [dite_eq_left h]
  refine ⟨rfl, ?_⟩
  dsimp only [State.ofTapes]
  rw [AddressSpace.push_zero_getD, s.bits_width,
    Function.update_eq_self_iff.mpr ((s.bounded .bits).zero_above le_rfl).symm]

/-- Bit-tape bank after an admissible `releaseBit` (the word tape is unchanged). -/
theorem step_releaseBit_bits {wCell : ℕ} (s : State wCell) (h : 1 ≤ s.bitLen) :
    (step wCell s .releaseBit).1.store .bits =
      ⟨1, s.bitLen - 1, Function.update (s.store .bits).mem (s.bitLen - 1) 0⟩ := by
  dsimp only [step, State.ofTapes]
  rw [AddressSpace.pop?_eq_some.mpr ⟨h, rfl⟩, Option.getD_some, s.bits_width]

/-- A zero-mask `rmwWord` leaves the split-tape state unchanged. -/
theorem step_rmwWord_zero {wCell : ℕ} (s : State wCell) (i v : ℕ) :
    (step wCell s (.rmwWord i 0 v)).1 = s := by
  apply State.ext
  funext port
  cases port with
  | bits => rfl
  | words =>
    dsimp only [step, State.ofTapes, AddressSpace.write?]
    simp only [Nat.zero_and, maskUpdate_zero]
    split_ifs
    · simp only [Option.getD_some, State.word, Function.update_eq_self]
    · rfl

/-- A zero-mask `rmwBit` leaves the split-tape state unchanged. -/
theorem step_rmwBit_zero {wCell : ℕ} (s : State wCell) (p v : ℕ) :
    (step wCell s (.rmwBit p 0 v)).1 = s := by
  apply State.ext
  funext port
  cases port with
  | words => rfl
  | bits =>
    dsimp only [step, State.ofTapes, AddressSpace.write?]
    simp only [Nat.zero_and, maskUpdate_zero]
    split_ifs
    · simp only [Option.getD_some, Function.update_eq_self]
    · rfl

/-! ## Split-tape clients, peak bits, and bulk combinators -/

/-- Adaptive client programs over `SplitOp`. -/
abbrev Prog (α : Type) : Type := PFunctor.FreeM ⟨SplitOp, SplitOp.Result⟩ α

/-- Invoke a single `SplitOp` in a `SplitTape.Prog`. -/
abbrev call (o : SplitOp) : Prog o.Result :=
  PFunctor.FreeM.lift (P := ⟨SplitOp, SplitOp.Result⟩) o

/-- Repeat a `Unit`-returning split-tape client `n` times. -/
@[expose] def repeatProg (p : Prog Unit) : ℕ → Prog Unit
  | 0 => pure ()
  | n + 1 => do
      p
      repeatProg p n

/-- Perform masked read-modify-write on `n` consecutive extra bits starting at `off`, returning the
prior `n`-bit little-endian value. -/
@[expose] def rmwBits (off : ℕ) : ℕ → ℕ → ℕ → Prog ℕ
  | 0, _, _ => pure 0
  | n + 1, m, v => do
      let b ← call (.rmwBit off (m &&& 1) (v &&& 1))
      let rest ← rmwBits (off + 1) n (m >>> 1) (v >>> 1)
      pure (b ||| (rest <<< 1))

/-- Peak total allocated bits `wCell * L_word + L_bit` visited while running `p` from `s`,
including the initial, intermediate, and final states. -/
@[expose] def peakBits (wCell : ℕ) {α : Type} (p : Prog α) (s : State wCell) : ℕ :=
  (spec wCell).clientPeak State.totalBits s p

/-- `peakBits` of a single call is the maximum of the pre- and post-step total bits. -/
@[simp] theorem peakBits_call (wCell : ℕ) (o : SplitOp) (s : State wCell) :
    peakBits wCell (call o) s = max s.totalBits (step wCell s o).1.totalBits :=
  rfl

/-- `peakBits` composes across sequential bind as the maximum of the two stages. -/
theorem peakBits_bind (wCell : ℕ) {α β : Type} (p : Prog α) (q : α → Prog β)
    (s : State wCell) :
    peakBits wCell (p >>= q) s =
      max (peakBits wCell p s)
        (peakBits wCell (q ((spec wCell).clientResult s p))
          ((spec wCell).clientState s p)) :=
  (spec wCell).clientPeak_bind State.totalBits s p q

/-- Stepping `rmwBit` preserves `bitLen`. -/
theorem step_rmwBit_bitLen {wCell : ℕ} (s : State wCell) (off m v : ℕ) :
    (step wCell s (.rmwBit off m v)).1.bitLen = s.bitLen :=
  write_getD_frontier _ _ _

private theorem step_rmwBit_extraBit_ne {wCell : ℕ} (s : State wCell) {off p : ℕ}
    (m v : ℕ) (hne : p ≠ off) :
    (step wCell s (.rmwBit off m v)).1.extraBit p = s.extraBit p := by
  by_cases hoff : off < s.bitLen
  · simp only [State.extraBit, step_rmwBit_bits s m v hoff, Function.update_of_ne hne]
  · have hw : (s.store .bits).write? off (maskUpdate ((s.store .bits).mem off) (m &&& 1) v) =
        none := by
      dsimp only [AddressSpace.write?]
      exact ite_eq_right (fun ha => hoff ha.1)
    simp only [step, State.ofTapes, State.extraBit, hw, Option.getD_none]

private theorem decide_eq_one_eq_testBit_zero {x : ℕ} (hx : x < 2) :
    decide (x = 1) = x.testBit 0 := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem step_rmwBit_extraBit_self {wCell : ℕ} (s : State wCell) {off : ℕ}
    (m v : ℕ) (hoff : off < s.bitLen) :
    (step wCell s (.rmwBit off m v)).1.extraBit off =
      if m.testBit 0 = true then v.testBit 0 else s.extraBit off := by
  simp only [State.extraBit, step_rmwBit_bits s m v hoff, Function.update_self]
  have hlt : maskUpdate ((s.store .bits).mem off) (m &&& 1) v < 2 ^ 1 :=
    maskUpdate_lt_two_pow v (s.bits_mem_lt_two off) (Nat.and_two_pow_sub_one_lt m 1)
  rw [decide_eq_one_eq_testBit_zero hlt, testBit_maskUpdate, Nat.testBit_and]
  have h1 : (1 : ℕ).testBit 0 = true := rfl
  rw [h1, Bool.and_true, ← decide_eq_one_eq_testBit_zero (s.bits_mem_lt_two off)]

/-- `rmwBits off n m v` is admissible whenever `off + n ≤ s.bitLen`. -/
theorem rmwBits_valid {wCell : ℕ} (s : State wCell) (off n m v : ℕ)
    (h : off + n ≤ s.bitLen) :
    (spec wCell).ValidHistory s ((spec wCell).clientHistory s (rmwBits off n m v)) := by
  induction n generalizing s off m v with
  | zero => exact trivial
  | succ n ih =>
    simp only [rmwBits, client_simps]
    have hbl : ((spec wCell).clientState s (call (.rmwBit off (m &&& 1) (v &&& 1)))).bitLen =
        s.bitLen :=
      step_rmwBit_bitLen s off _ _
    refine ⟨⟨⟨by omega, Nat.and_two_pow_sub_one_lt m 1, Nat.and_two_pow_sub_one_lt v 1⟩, trivial⟩,
      ?_, trivial⟩
    have hle : off + 1 + n ≤ ((spec wCell).clientState s
        (call (.rmwBit off (m &&& 1) (v &&& 1)))).bitLen := by
      rw [hbl]
      omega
    exact ih _ (off + 1) (m >>> 1) (v >>> 1) hle

/-- `rmwBits off n m v` returns the prior `n`-bit little-endian slice of the bit tape at `off`
(zero-filled past `s.bitLen`). -/
theorem rmwBits_result {wCell : ℕ} (s : State wCell) (off n m v : ℕ) :
    (spec wCell).clientResult s (rmwBits off n m v) =
      Nat.ofBits fun j : Fin n => s.extraBit (off + j.val) := by
  induction n generalizing s off m v with
  | zero => exact (Nat.ofBits_zero _).symm
  | succ n ih =>
    simp only [rmwBits, client_simps]
    change (s.store .bits).mem off |||
      (((spec wCell).clientResult (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).1
        (rmwBits (off + 1) n (m >>> 1) (v >>> 1))) <<< 1) =
      Nat.ofBits fun j : Fin (n + 1) => s.extraBit (off + j.val)
    rw [Nat.or_shiftLeft_eq_add_mul (s.bits_mem_lt_two off), ih, ← s.toNat_extraBit off]
    have hcongr :
        (fun j : Fin n => (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).1.extraBit
          (off + 1 + j.val)) =
        (fun j : Fin n => s.extraBit (off + (j.val + 1))) := by
      funext j
      rw [step_rmwBit_extraBit_ne s _ _ (by omega), Nat.add_assoc, Nat.add_comm 1 j.val]
    rw [hcongr, Nat.ofBits_succ, Nat.pow_one, Nat.add_comm]
    rfl

/-- `rmwBits off n m v` preserves the word tape and `bitLen`, and updates each extra bit in
`[off, off + n)` according to `m` and `v`. -/
theorem rmwBits_state {wCell : ℕ} (s : State wCell) (off n m v : ℕ)
    (h : off + n ≤ s.bitLen) :
    let s' := (spec wCell).clientState s (rmwBits off n m v)
    s'.store .words = s.store .words ∧
      s'.bitLen = s.bitLen ∧
      ∀ p, s'.extraBit p =
        if off ≤ p ∧ p < off + n ∧ m.testBit (p - off) = true then
          v.testBit (p - off)
        else
          s.extraBit p := by
  induction n generalizing s off m v with
  | zero =>
    refine ⟨rfl, rfl, fun p => ?_⟩
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    simp only [rmwBits, client_simps]
    set s₁ := (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).1
    have hcs : (spec wCell).clientState s (call (.rmwBit off (m &&& 1) (v &&& 1))) = s₁ := rfl
    rw [hcs]
    have hlen₁ : s₁.bitLen = s.bitLen := step_rmwBit_bitLen s off _ _
    obtain ⟨hw, hbl, hex⟩ := ih s₁ (off + 1) (m >>> 1) (v >>> 1) (by omega)
    refine ⟨hw, hbl.trans hlen₁, fun p => ?_⟩
    rw [hex p]
    by_cases hp : p = off
    · subst hp
      have hnot : ¬ (p + 1 ≤ p ∧ p < p + 1 + n ∧
          (m >>> 1).testBit (p - (p + 1)) = true) := by omega
      rw [ite_eq_right hnot, step_rmwBit_extraBit_self s _ _ (by omega), Nat.sub_self,
        Nat.testBit_and]
      have h1 : (1 : ℕ).testBit 0 = true := rfl
      rw [h1, Bool.and_true]
      by_cases hm : m.testBit 0 = true
      · rw [ite_eq_left hm, ite_eq_left ⟨le_rfl, by omega, hm⟩, Nat.testBit_and, h1, Bool.and_true]
      · rw [ite_eq_right hm, ite_eq_right (fun ⟨_, _, hm'⟩ => hm hm')]
    · rw [step_rmwBit_extraBit_ne s _ _ hp]
      by_cases hlt : off + 1 ≤ p ∧ p < off + 1 + n
      · have hsub : 1 + (p - (off + 1)) = p - off := by omega
        have hlt' : off ≤ p ∧ p < off + (n + 1) := by omega
        simp only [hlt.1, hlt.2, hlt'.1, hlt'.2, true_and, Nat.testBit_shiftRight, hsub]
      · have hlt' : ¬ (off ≤ p ∧ p < off + (n + 1)) := by omega
        rw [ite_eq_right (fun ⟨h1, h2, _⟩ => hlt ⟨h1, h2⟩),
          ite_eq_right (fun ⟨h1, h2, _⟩ => hlt' ⟨h1, h2⟩)]

/-- `rmwBits off n m v` preserves both `wordLen` and `bitLen`. -/
theorem rmwBits_lens {wCell : ℕ} (s : State wCell) (off n m v : ℕ) :
    ((spec wCell).clientState s (rmwBits off n m v)).wordLen = s.wordLen ∧
      ((spec wCell).clientState s (rmwBits off n m v)).bitLen = s.bitLen := by
  induction n generalizing s off m v with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [rmwBits, client_simps]
    obtain ⟨hw, hb⟩ := ih (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).1 (off + 1)
      (m >>> 1) (v >>> 1)
    exact ⟨hw, hb.trans (step_rmwBit_bitLen s off _ _)⟩

/-- `rmwBits off n m v` incurs `opWeight` `n`, `resizeWeight` `0`, and `n` total calls, and keeps
`peakBits` equal to `s.totalBits`. -/
theorem rmwBits_cost {wCell : ℕ} (s : State wCell) (off n m v : ℕ) :
    let hist := (spec wCell).clientHistory s (rmwBits off n m v)
    (spec wCell).totalCost (fun _ => SplitOp.opWeight) s hist = n ∧
      (spec wCell).totalCost (fun _ => SplitOp.resizeWeight) s hist = 0 ∧
      hist.length = n ∧
      peakBits wCell (rmwBits off n m v) s = s.totalBits := by
  induction n generalizing s off m v with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [rmwBits, client_simps]
    set s₁ := (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).1
    have hcs : (spec wCell).clientState s (call (.rmwBit off (m &&& 1) (v &&& 1))) = s₁ := rfl
    rw [hcs]
    have htot : s₁.totalBits = s.totalBits := by
      dsimp only [State.totalBits]
      rw [step_rmwBit_bitLen]
      rfl
    obtain ⟨ho, hr, hl, hp⟩ := ih s₁ (off + 1) (m >>> 1) (v >>> 1)
    obtain ⟨hlw, hlb⟩ := rmwBits_lens s₁ (off + 1) n (m >>> 1) (v >>> 1)
    have hp1 : peakBits wCell (call (.rmwBit off (m &&& 1) (v &&& 1))) s = s.totalBits := by
      rw [peakBits_call]
      change max s.totalBits s₁.totalBits = s.totalBits
      rw [htot, Nat.max_self]
    have hp2 :
        peakBits wCell
          (rmwBits (off + 1) n (m >>> 1) (v >>> 1) >>= fun rest =>
            pure ((step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).2 ||| (rest <<< 1))) s₁ =
        s.totalBits := by
      rw [peakBits_bind, hp]
      change max s₁.totalBits
        ((spec wCell).clientState s₁ (rmwBits (off + 1) n (m >>> 1) (v >>> 1))).totalBits =
        s.totalBits
      dsimp only [State.totalBits]
      rw [hlw, hlb]
      change max s₁.totalBits s₁.totalBits = s.totalBits
      rw [Nat.max_self, htot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 + (spec wCell).totalCost (fun _ => SplitOp.opWeight) s₁ _ = n + 1
      rw [ho, Nat.add_comm]
    · change 0 + (spec wCell).totalCost (fun _ => SplitOp.resizeWeight) s₁ _ = 0
      rw [hr]
    · rw [List.length_append, List.length_append, hl]
      change 1 + (n + 0) = n + 1
      omega
    · have hcr : (spec wCell).clientResult s (call (.rmwBit off (m &&& 1) (v &&& 1))) =
          (step wCell s (.rmwBit off (m &&& 1) (v &&& 1))).2 := rfl
      rw [peakBits_bind, hp1, hcs, hcr, hp2, Nat.max_self]

/-- Repeating any one-call `Unit`-returning split-tape client `n` times scales its state-independent
charge by `n` and produces a history of length `n`. -/
theorem repeatProg_call_cost {wCell : ℕ} (s : State wCell) (p : Prog Unit) (n c : ℕ)
    (wt : SplitOp → ℕ)
    (hstep : ∀ t : State wCell,
      (spec wCell).totalCost (fun _ => wt) t ((spec wCell).clientHistory t p) = c ∧
        ((spec wCell).clientHistory t p).length = 1) :
    let hist := (spec wCell).clientHistory s (repeatProg p n)
    (spec wCell).totalCost (fun _ => wt) s hist = n * c ∧ hist.length = n := by
  induction n generalizing s with
  | zero => exact ⟨(Nat.zero_mul c).symm, rfl⟩
  | succ n ih =>
    simp only [repeatProg, client_simps, List.length_append]
    obtain ⟨hc, hl⟩ := hstep s
    obtain ⟨ihc, ihl⟩ := ih ((spec wCell).clientState s p)
    rw [hc, hl, ihc, ihl, Nat.succ_mul]
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

/-- Contract for repeating `allocWord` `n` times (with `s.word i = 0` for `i ≥ s.wordLen` via
`AddressSpace.Bounded`, so newly allocated words are zero-initialized). -/
theorem repeatProg_allocWord {wCell : ℕ} (s : State wCell) (n : ℕ) :
    let p := repeatProg (call .allocWord) n
    let s' := (spec wCell).clientState s p
    (spec wCell).ValidHistory s ((spec wCell).clientHistory s p) ∧
      s'.wordLen = s.wordLen + n ∧
      (∀ i, s'.word i = s.word i) ∧
      s'.store .bits = s.store .bits ∧
      peakBits wCell p s = wCell * (s.wordLen + n) + s.bitLen := by
  induction n generalizing s with
  | zero => exact ⟨trivial, rfl, fun _ => rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [repeatProg, client_simps]
    set s₁ := (step wCell s .allocWord).1
    have hcs : (spec wCell).clientState s (call .allocWord) = s₁ := rfl
    rw [hcs]
    have hs₁w : s₁.store .words = ⟨wCell, s.wordLen + 1, (s.store .words).mem⟩ :=
      step_allocWord_words s
    have hwl : s₁.wordLen = s.wordLen + 1 := congrArg AddressSpace.frontier hs₁w
    have hbits : s₁.store .bits = s.store .bits := rfl
    have hbl : s₁.bitLen = s.bitLen := congrArg AddressSpace.frontier hbits
    have hword : ∀ i, s₁.word i = s.word i := fun i =>
      congrFun (congrArg AddressSpace.mem hs₁w) i
    obtain ⟨hv, hwn, hwi, hbi, hpk⟩ := ih s₁
    have hle1 : wCell * s.wordLen ≤ wCell * (s.wordLen + 1) :=
      Nat.mul_le_mul_left wCell (Nat.le_succ _)
    have hle2 : wCell * (s.wordLen + 1) ≤ wCell * (s.wordLen + (n + 1)) :=
      Nat.mul_le_mul_left wCell (by omega)
    have hpk1 : peakBits wCell (call .allocWord) s = s₁.totalBits := by
      rw [peakBits_call]
      dsimp only [State.totalBits]
      rw [hwl, hbl]
      exact Nat.max_eq_right (by omega)
    refine ⟨⟨⟨trivial, trivial⟩, hv⟩, ?_, fun i => (hwi i).trans (hword i),
      hbi.trans hbits, ?_⟩
    · rw [hwn, hwl, Nat.add_assoc, Nat.add_comm 1 n]
    · rw [peakBits_bind, hpk1, hcs, hpk]
      dsimp only [State.totalBits]
      rw [hwl, hbl, Nat.add_assoc, Nat.add_comm 1 n]
      exact Nat.max_eq_right (by omega)

/-- Contract for repeating `releaseWord` `n` times when `n ≤ s.wordLen`. -/
theorem repeatProg_releaseWord {wCell : ℕ} (s : State wCell) {n : ℕ} (h : n ≤ s.wordLen) :
    let p := repeatProg (call .releaseWord) n
    let s' := (spec wCell).clientState s p
    (spec wCell).ValidHistory s ((spec wCell).clientHistory s p) ∧
      s'.wordLen = s.wordLen - n ∧
      (∀ i < s.wordLen - n, s'.word i = s.word i) ∧
      s'.store .bits = s.store .bits ∧
      peakBits wCell p s = s.totalBits := by
  induction n generalizing s with
  | zero => exact ⟨trivial, rfl, fun _ _ => rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [repeatProg, client_simps]
    set s₁ := (step wCell s .releaseWord).1
    have hcs : (spec wCell).clientState s (call .releaseWord) = s₁ := rfl
    rw [hcs]
    have h1 : 1 ≤ s.wordLen := by omega
    have hs₁w : s₁.store .words =
        ⟨wCell, s.wordLen - 1, Function.update (s.store .words).mem (s.wordLen - 1) 0⟩ :=
      step_releaseWord_words s h1
    have hwl : s₁.wordLen = s.wordLen - 1 := congrArg AddressSpace.frontier hs₁w
    have hbits : s₁.store .bits = s.store .bits := rfl
    have hbl : s₁.bitLen = s.bitLen := congrArg AddressSpace.frontier hbits
    have hword : ∀ i < s.wordLen - 1, s₁.word i = s.word i := fun i hi => by
      dsimp only [State.word]
      rw [hs₁w]
      exact Function.update_of_ne (Nat.ne_of_lt hi) _ _
    obtain ⟨hv, hwn, hwi, hbi, hpk⟩ := ih s₁ (by omega)
    have hle : s₁.totalBits ≤ s.totalBits := by
      dsimp only [State.totalBits]
      rw [hwl, hbl]
      have hm := Nat.mul_le_mul_left wCell (Nat.sub_le s.wordLen 1)
      omega
    have hpk1 : peakBits wCell (call .releaseWord) s = s.totalBits := by
      rw [peakBits_call]
      exact Nat.max_eq_left hle
    refine ⟨⟨⟨h1, trivial⟩, hv⟩, ?_, fun i hi => ?_, hbi.trans hbits, ?_⟩
    · rw [hwn, hwl]
      omega
    · have hi' : i < s.wordLen - 1 - n := by omega
      rw [hwi i (hwl ▸ hi'), hword i (by omega)]
    · rw [peakBits_bind, hpk1, hcs, hpk]
      exact Nat.max_eq_left hle

/-- Contract for repeating `allocBit` `n` times when `s.bitLen + n < 2 * wCell` (new bits are
`false` via `AddressSpace.Bounded`). -/
theorem repeatProg_allocBit {wCell : ℕ} (s : State wCell) {n : ℕ}
    (h : s.bitLen + n < 2 * wCell) :
    let p := repeatProg (call .allocBit) n
    let s' := (spec wCell).clientState s p
    (spec wCell).ValidHistory s ((spec wCell).clientHistory s p) ∧
      s'.store .words = s.store .words ∧
      s'.bitLen = s.bitLen + n ∧
      (∀ p, s'.extraBit p = s.extraBit p) ∧
      peakBits wCell p s = wCell * s.wordLen + (s.bitLen + n) := by
  induction n generalizing s with
  | zero => exact ⟨trivial, rfl, rfl, fun _ => rfl, rfl⟩
  | succ n ih =>
    simp only [repeatProg, client_simps]
    set s₁ := (step wCell s .allocBit).1
    have hcs : (spec wCell).clientState s (call .allocBit) = s₁ := rfl
    rw [hcs]
    have h1 : s.bitLen + 1 < 2 * wCell := by omega
    obtain ⟨hw, hb⟩ := step_allocBit_tapes s h1
    have hbl : s₁.bitLen = s.bitLen + 1 := congrArg AddressSpace.frontier hb
    have hwl : s₁.wordLen = s.wordLen := congrArg AddressSpace.frontier hw
    have hexb : ∀ p, s₁.extraBit p = s.extraBit p := fun p => by
      dsimp only [State.extraBit]
      rw [hb]
    obtain ⟨hv, hwi, hbi, hexi, hpk⟩ := ih s₁ (by omega)
    have hpk1 : peakBits wCell (call .allocBit) s = s₁.totalBits := by
      rw [peakBits_call]
      dsimp only [State.totalBits]
      rw [hwl, hbl]
      exact Nat.max_eq_right (by omega)
    refine ⟨⟨⟨h1, trivial⟩, hv⟩, hwi.trans hw, ?_, fun p => (hexi p).trans (hexb p), ?_⟩
    · rw [hbi, hbl, Nat.add_assoc, Nat.add_comm 1 n]
    · rw [peakBits_bind, hpk1, hcs, hpk]
      dsimp only [State.totalBits]
      rw [hwl, hbl, Nat.add_assoc, Nat.add_comm 1 n]
      exact Nat.max_eq_right (by omega)

/-- Contract for repeating `releaseBit` `n` times when `n ≤ s.bitLen` (with `AddressSpace.Bounded`
clearing bits at and above `bitLen`). -/
theorem repeatProg_releaseBit {wCell : ℕ} (s : State wCell) {n : ℕ} (h : n ≤ s.bitLen) :
    let p := repeatProg (call .releaseBit) n
    let s' := (spec wCell).clientState s p
    (spec wCell).ValidHistory s ((spec wCell).clientHistory s p) ∧
      s'.store .words = s.store .words ∧
      s'.bitLen = s.bitLen - n ∧
      (∀ p, s'.extraBit p = if p < s.bitLen - n then s.extraBit p else false) ∧
      peakBits wCell p s = s.totalBits := by
  induction n generalizing s with
  | zero =>
    refine ⟨trivial, rfl, rfl, fun p => ?_, rfl⟩
    by_cases hp : p < s.bitLen
    · exact (ite_eq_left (Nat.sub_zero s.bitLen ▸ hp)).symm
    · rw [ite_eq_right (Nat.sub_zero s.bitLen ▸ hp)]
      dsimp only [repeatProg, client_simps, State.extraBit]
      rw [(s.bounded .bits).zero_above (Nat.le_of_not_lt hp)]
      rfl
  | succ n ih =>
    simp only [repeatProg, client_simps]
    set s₁ := (step wCell s .releaseBit).1
    have hcs : (spec wCell).clientState s (call .releaseBit) = s₁ := rfl
    rw [hcs]
    have h1 : 1 ≤ s.bitLen := by omega
    have hb := step_releaseBit_bits s h1
    have hbl : s₁.bitLen = s.bitLen - 1 := congrArg AddressSpace.frontier hb
    have hw : s₁.store .words = s.store .words := rfl
    have hwl : s₁.wordLen = s.wordLen := congrArg AddressSpace.frontier hw
    obtain ⟨hv, hwi, hbi, hexi, hpk⟩ := ih s₁ (by omega)
    have hle : s₁.totalBits ≤ s.totalBits := by
      dsimp only [State.totalBits]
      rw [hwl, hbl]
      omega
    have hpk1 : peakBits wCell (call .releaseBit) s = s.totalBits := by
      rw [peakBits_call]
      exact Nat.max_eq_left hle
    refine ⟨⟨⟨h1, trivial⟩, hv⟩, hwi.trans hw, ?_, fun p => ?_, ?_⟩
    · rw [hbi, hbl]
      omega
    · rw [hexi p]
      by_cases hp : p < s.bitLen - (n + 1)
      · rw [ite_eq_left (by omega : p < s₁.bitLen - n), ite_eq_left hp]
        dsimp only [State.extraBit]
        rw [hb]
        have hp1 : p ≠ s.bitLen - 1 :=
          Nat.ne_of_lt (lt_of_lt_of_le hp (Nat.sub_le_sub_left (Nat.le_add_left 1 n) s.bitLen))
        simp only [Function.update_of_ne hp1]
      · rw [ite_eq_right (by omega : ¬ p < s₁.bitLen - n), ite_eq_right hp]
    · rw [peakBits_bind, hpk1, hcs, hpk]
      exact Nat.max_eq_left hle

end SplitTape

/-! ## Boundary witnesses -/

/-- Boundary witness: `SmallTail` at `wCell = 0` and `wCell = 512`, `slotWidth` at `wCell = 0`,
and nonemptiness of `SplitTape.State 1` alongside `IsEmpty (SplitTape.State 0)`. -/
private example :
    SmallTail 0 0 ∧ ¬SmallTail 0 1 ∧
      SmallTail 512 (2 * 512 + 30) ∧ ¬SmallTail 512 (2 * 512 + 31) ∧
      SmallTail 512 (17 * 512 + 511) ∧
      slotWidth 0 5 0 = 0 ∧
      (SplitTape.State.empty 1 le_rfl).totalBits = 0 ∧
      IsEmpty (SplitTape.State 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, inferInstance⟩
  · intro _
    decide
  · intro h
    exact absurd (h (by decide)) (by decide)
  · intro _
    decide
  · intro h
    exact absurd (h (by decide)) (by decide)
  · intro h
    exact absurd h (by decide)

end Cslib.DataStructure.Succinct

end
