/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Fixed-width packing and length-framed padding of bit lists

Constant-length bit representations for fixed-width unsigned integer lists and bounded
variable-length bit words, independent of machine complexity certificates (which live in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.FixedWidth`).

## Main definitions

* `Cslib.BitString.packFixedWidth`: pack a list of naturals into `bitWidth`-bit LSB-first blocks.
* `Cslib.BitString.unpackFixedWidth`: unpack `count` fixed-width `bitWidth`-bit naturals.
* `Cslib.BitString.frameFixedWidth`: length-framed constant-width container of `lenBits + maxLen`
  bits for variable-length words.
* `Cslib.BitString.unframeFixedWidth`: recover the variable-length payload from a framed word.

## Main results

* `Cslib.BitString.length_packFixedWidth`, `Cslib.BitString.length_unpackFixedWidth`: exact
  constant output lengths.
* `Cslib.BitString.unpackFixedWidth_packFixedWidth`, `Cslib.BitString.packFixedWidth_injOn`:
  exact round-trip and injectivity on lists with entries below `2 ^ bitWidth`.
* `Cslib.BitString.length_frameFixedWidth`, `Cslib.BitString.unframeFixedWidth_frameFixedWidth`:
  exact constant container length and round-trip when `word.length ≤ maxLen` and
  `word.length < 2 ^ lenBits`.
-/

public section

namespace Cslib.BitString

/-- Fixed-width canonical packing of naturals into `bitWidth`-bit LSB-first blocks (entries are
reduced modulo `2 ^ bitWidth` outside the `unpackFixedWidth_packFixedWidth` precondition). -/
@[expose] def packFixedWidth (bitWidth : ℕ) (xs : List ℕ) : List Bool :=
  (xs.map (lowBits bitWidth)).flatten

/-- Inverse unpacking of `count` fixed-width `bitWidth`-bit unsigned integers. -/
@[expose] def unpackFixedWidth (count bitWidth : ℕ) (word : List Bool) : List ℕ :=
  (listRows count bitWidth word).map Turing.MultiTapeTM.ofBits

/-- `packFixedWidth` always has exact length `xs.length * bitWidth` (constant across branches). -/
@[simp, scoped grind =] theorem length_packFixedWidth (bitWidth : ℕ) (xs : List ℕ) :
    (packFixedWidth bitWidth xs).length = xs.length * bitWidth := by
  induction xs with
  | nil => simp [packFixedWidth]
  | cons x xs ih =>
    simp only [packFixedWidth, List.map_cons, List.flatten_cons, List.length_append,
      length_lowBits, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- `unpackFixedWidth` always produces `count` entries. -/
@[simp, scoped grind =] theorem length_unpackFixedWidth (count bitWidth : ℕ) (word : List Bool) :
    (unpackFixedWidth count bitWidth word).length = count := by
  simp [unpackFixedWidth]

/-- Exact round-trip for `packFixedWidth` and `unpackFixedWidth` when every entry fits in
`bitWidth` bits (`x < 2 ^ bitWidth`). -/
theorem unpackFixedWidth_packFixedWidth {bitWidth : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < 2 ^ bitWidth) :
    unpackFixedWidth xs.length bitWidth (packFixedWidth bitWidth xs) = xs := by
  have hlen : ∀ w ∈ xs.map (lowBits bitWidth), w.length = bitWidth := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact length_lowBits bitWidth x
  rw [unpackFixedWidth, packFixedWidth,
    show xs.length = (xs.map (lowBits bitWidth)).length from (List.length_map _).symm,
    listRows_flatten _ hlen, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < xs.length := by simpa using hi
  simpa only [List.getElem_map, Function.comp_apply] using
    Turing.MultiTapeTM.ofBits_lowBits (hxs xs[i] (List.getElem_mem hi'))

/-- Fixed-width packing is injective on equal-length lists with entries below `2 ^ bitWidth`. -/
theorem packFixedWidth_injOn {bitWidth : ℕ} {xs ys : List ℕ}
    (hlen : xs.length = ys.length) (hxs : ∀ x ∈ xs, x < 2 ^ bitWidth)
    (hys : ∀ y ∈ ys, y < 2 ^ bitWidth)
    (heq : packFixedWidth bitWidth xs = packFixedWidth bitWidth ys) : xs = ys := by
  rw [← unpackFixedWidth_packFixedWidth hxs, ← unpackFixedWidth_packFixedWidth hys, hlen, heq]

/-- Length-framed fixed-width container for variable-length words `word` of length at most `maxLen`:
stores `word.length` in `lenBits` LSB-first bits (modulo `2 ^ lenBits`) followed by `word`
truncated or zero-padded to `maxLen` bits, yielding constant total length `lenBits + maxLen`. -/
@[expose] def frameFixedWidth (lenBits maxLen : ℕ) (word : List Bool) : List Bool :=
  lowBits lenBits word.length ++ listRow maxLen 0 word

/-- Unframe a fixed-width length-prefixed bit word back to its original variable-length payload. -/
@[expose] def unframeFixedWidth (lenBits : ℕ) (word : List Bool) : List Bool :=
  (word.drop lenBits).take (Turing.MultiTapeTM.ofBits (word.take lenBits))

/-- `frameFixedWidth` always has exact length `lenBits + maxLen` (constant across branches). -/
@[simp, scoped grind =] theorem length_frameFixedWidth (lenBits maxLen : ℕ) (word : List Bool) :
    (frameFixedWidth lenBits maxLen word).length = lenBits + maxLen := by
  simp [frameFixedWidth]

/-- Exact round-trip for `frameFixedWidth` and `unframeFixedWidth` whenever `word.length ≤ maxLen`
and `word.length < 2 ^ lenBits`. -/
theorem unframeFixedWidth_frameFixedWidth {lenBits maxLen : ℕ} {word : List Bool}
    (hmax : word.length ≤ maxLen) (hlen : word.length < 2 ^ lenBits) :
    unframeFixedWidth lenBits (frameFixedWidth lenBits maxLen word) = word := by
  have h1 : (lowBits lenBits word.length).length = lenBits := length_lowBits _ _
  rw [unframeFixedWidth, frameFixedWidth, List.drop_left' h1, List.take_left' h1,
    Turing.MultiTapeTM.ofBits_lowBits hlen]
  simp only [listRow, Nat.zero_mul, List.drop_zero, List.take_take, Nat.min_eq_left hmax,
    List.take_left]

/-- Concrete fixed-width packing and framing round-trip witnesses. -/
private example :
    (packFixedWidth 3 [5, 2]).length = 6 ∧
    unpackFixedWidth 2 3 (packFixedWidth 3 [5, 2]) = [5, 2] ∧
    (frameFixedWidth 3 5 [true, false, true]).length = 8 ∧
    unframeFixedWidth 3 (frameFixedWidth 3 5 [true, false, true]) = [true, false, true] := by
  decide

end Cslib.BitString
