/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
public import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore

/-!
# Read-Only Multi-Port Bit-Slice Reads and Bitstream Fill Helpers

This module provides capability-minimal read-only bit-slice, bitstream, and packed-table lookups
over `Store.Prog` (requiring no `canWrite` proof and no `StoreFree` certificate), a bit-interval
preservation predicate (`PreservesBitsOutside`), and a flat `Memory.Prog` routine (`fillBitsProg`)
that writes a constant value into a contiguous run of fixed-width bit fields during table
initialization.

Because `readBitSliceRO` performs two `Store.read` calls and assembles the result with
`Store.lowMaskProg` / `Store.Realizes.lowMask`, it works on `.readOnly` ports, preserves the store
verbatim, and handles `k = 0` and `k = w` without underflow or overflow on `Basis.exact`.
`readTableRO` computes `wordOffset` and `bitOffset` without forming `idx * entryBits` and agrees
with `StorageBackend.bitPacked.read`. All definitions and results are original library
infrastructure.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.BitSliceArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.encBitSliceArgs`: five-word descriptor and faithful
  encoding for an unaligned two-word bit-slice read.
* `Cslib.DataStructure.Succinct.WordRAM.readBitSliceRO`,
  `Cslib.DataStructure.Succinct.WordRAM.ReadBitSliceROPre`: read-only `Store.Prog` reading
  `readBitSlice` from any port and its exact-basis precondition.
* `Cslib.DataStructure.Succinct.WordRAM.readBitsRO`,
  `Cslib.DataStructure.Succinct.WordRAM.ReadBitsROPre`: read-only `Store.Prog` reading
  `readBitsAt` from a `BitAccess` descriptor and its precondition.
* `Cslib.DataStructure.Succinct.WordRAM.readTableRO`,
  `Cslib.DataStructure.Succinct.WordRAM.ReadTableROPre`: read-only `Store.Prog` reading an entry
  of a `StorageBackend.bitPacked` `TableLayout` and its precondition.
* `Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside`: invariance of `readBitsAt` on every
  bit interval disjoint from `[lo, hi)`.
* `Cslib.DataStructure.Succinct.WordRAM.fillBitsProg`,
  `Cslib.DataStructure.Succinct.WordRAM.FillBitsPre`: flat `Memory.Prog` filling `count`
  consecutive fixed-width bit fields with a constant value and its precondition.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.clientResult_readBitSliceRO`,
  `Cslib.DataStructure.Succinct.WordRAM.peak_readBitSliceRO`,
  `Cslib.DataStructure.Succinct.WordRAM.readBitSliceRO_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.realizes_readBitSliceRO`: result, peak, triple, and
  zero-work realization of `readBitSliceRO`.
* `Cslib.DataStructure.Succinct.WordRAM.readBitsROPre_of_packed`,
  `Cslib.DataStructure.Succinct.WordRAM.clientResult_readBitsRO`,
  `Cslib.DataStructure.Succinct.WordRAM.peak_readBitsRO`,
  `Cslib.DataStructure.Succinct.WordRAM.readBitsRO_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.realizes_readBitsRO`: bounds, result, peak, triple, and
  zero-work realization of `readBitsRO`.
* `Cslib.DataStructure.Succinct.WordRAM.readTableROPre_of_ok`,
  `Cslib.DataStructure.Succinct.WordRAM.clientResult_readTableRO`,
  `Cslib.DataStructure.Succinct.WordRAM.peak_readTableRO`,
  `Cslib.DataStructure.Succinct.WordRAM.readTableRO_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.realizes_readTableRO`: bounds, result, peak, triple, and
  zero-work realization of `readTableRO`.
* `Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside.trans`,
  `Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside.mono`,
  `Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside.writeBitsAt`: closure and single-write
  rules for `PreservesBitsOutside`.
* `Cslib.DataStructure.Succinct.WordRAM.fillBitsProg_framedTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.realizesBounded_fillBits`: framed triple and zero-work
  frontier-bounded realization of `fillBitsProg`.

## Implementation notes

Thin definitional interface lemmas exported for the unexposed read routines and for
`PreservesBitsOutside`: `Cslib.DataStructure.Succinct.WordRAM.clientState_readBitSliceRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readBitSliceRO`,
`Cslib.DataStructure.Succinct.WordRAM.clientState_readBitsRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readBitsRO`,
`Cslib.DataStructure.Succinct.WordRAM.clientState_readTableRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readTableRO`, and
`Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside.refl`.
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits fits_zero)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.FourRussians (StorageBackend TableLayout tableLayoutWords)
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)

universe u

/-! ## Read-only unaligned bit-slice read -/

/-- Five-word descriptor for reading an unaligned bit slice spanning at most two consecutive words
of a port. -/
structure BitSliceArgs where
  /-- Base word address of the bit-packed region on the port. -/
  base : ℕ
  /-- Word offset of the first backing word relative to `base`. -/
  wOff : ℕ
  /-- Bit offset within the first backing word (`bOff ≤ wordBits`). -/
  bOff : ℕ
  /-- Number of bits to extract (`width ≤ w`). -/
  width : ℕ
  /-- Logical bit width of each backing word. -/
  wordBits : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `BitSliceArgs`. -/
word_enc_structure encBitSliceArgs : BitSliceArgs where
  base : wordWords, wOff : wordWords, bOff : wordWords, width : wordWords, wordBits : wordWords

instance : WordEncoding BitSliceArgs := ⟨5, encBitSliceArgs⟩

/-- Read `readBitSlice a.base a.wOff a.bOff a.width a.wordBits` from port `t` using two
`Store.read` calls, requiring no write capability on `t`. -/
def readBitSliceRO {ι : Type u} {σ : AddressSpaceSig ι} (t : ι) (a : BitSliceArgs) :
    Store.Prog σ ℕ := do
  let addr0 ← pure (a.base + a.wOff)
  let addr1 ← pure (addr0 + 1)
  let w0 ← Store.read t addr0
  let w1 ← Store.read t addr1
  let rem ← pure (a.wordBits - a.bOff)
  let k0 ← pure (if a.width < rem then a.width else rem)
  let k1 ← pure (a.width - k0)
  let m0 ← Store.lowMaskProg k0
  let m1 ← Store.lowMaskProg k1
  let lo ← pure ((w0 >>> a.bOff) &&& m0)
  let hi ← pure (w1 &&& m1)
  pure (lo ^^^ (hi <<< k0))

/-- Exact-basis arithmetic precondition for `readBitSliceRO` at CPU word width `w`. -/
@[expose] def ReadBitSliceROPre (w : ℕ) (a : BitSliceArgs) : Prop :=
  a.bOff ≤ a.wordBits ∧ a.width ≤ w ∧ Fits w (a.base + a.wOff + 1)

/-- `readBitSliceRO` returns `readBitSlice` on port `t`'s memory at every width `w`. -/
theorem clientResult_readBitSliceRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (a : BitSliceArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientResult s (readBitSliceRO t a) =
      readBitSlice a.base a.wOff a.bOff a.width a.wordBits (s t).mem := by
  have hmin : (if a.width < a.wordBits - a.bOff then a.width else a.wordBits - a.bOff) =
      min a.width (a.wordBits - a.bOff) := by
    split <;> omega
  change (((s t).mem (a.base + a.wOff) >>> a.bOff) &&&
      (2 ^ (if a.width < a.wordBits - a.bOff then a.width else a.wordBits - a.bOff) - 1)) ^^^
    (((s t).mem (a.base + a.wOff + 1) &&&
      (2 ^ (a.width -
        (if a.width < a.wordBits - a.bOff then a.width else a.wordBits - a.bOff)) - 1)) <<<
      (if a.width < a.wordBits - a.bOff then a.width else a.wordBits - a.bOff)) =
    readBitSlice a.base a.wOff a.bOff a.width a.wordBits (s t).mem
  rw [hmin]
  dsimp only [readBitSlice]
  rw [Nat.shiftRight_zero]

/-- `readBitSliceRO` leaves the entire store unchanged. -/
theorem clientState_readBitSliceRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (a : BitSliceArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readBitSliceRO t a) = s := by
  rfl

/-- `readBitSliceRO` performs exactly two store operations. -/
theorem cost_readBitSliceRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (a : BitSliceArgs) (s : AddressSpaceStore ι) :
    Store.cost (readBitSliceRO (σ := σ) t a) s = 2 := by
  rfl

/-- `readBitSliceRO` never raises any port's peak frontier. -/
theorem peak_readBitSliceRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (a : BitSliceArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readBitSliceRO (σ := σ) t a) s q = (s q).frontier := by
  change max (s q).frontier (max (s q).frontier (s q).frontier) = (s q).frontier
  omega

/-- Empty-footprint `StoreTriple` for `readBitSliceRO` at cost `2`. -/
theorem readBitSliceRO_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w : ℕ} {s : AddressSpaceStore ι} (t : ι) {a : BitSliceArgs}
    (hfr : a.base + a.wOff + 1 < (s t).frontier)
    (hmem : ∀ addr < (s t).frontier, Fits w ((s t).mem addr)) :
    StoreTriple (σ := σ) w s (readBitSliceRO t a) 2 (StoreFootprint.only ∅) fun r s' =>
      r = readBitSlice a.base a.wOff a.bOff a.width a.wordBits (s t).mem ∧ s' = s := by
  refine StoreTriple.read_bind (a := a.base + a.wOff) (by omega) (hmem _ (by omega)) ?_
  refine StoreTriple.read_bind hfr (hmem _ hfr) ?_
  exact StoreTriple.pure ⟨clientResult_readBitSliceRO (σ := σ) w t a s, rfl⟩

/-- Zero-work exact-basis realization of `readBitSliceRO` on any port `t`. -/
theorem realizes_readBitSliceRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (t : ι) :
    Store.Realizes σ .exact (readBitSliceRO t) WordEncoding.encode WordEncoding.encode
      (fun w a _ => ReadBitSliceROPre w a) (fun _ _ => 0) := by
  have hmask := Store.Realizes.lowMask (σ := σ)
  realize with hv
  all_goals obtain ⟨hb, hkw, hfit⟩ := h
  all_goals
    try
      simp only [Store.clientResult_lowMaskProg, Store.clientState_lowMaskProg]
  all_goals
    try
      (have hk0 : (if d.width < d.wordBits - d.bOff then d.width else d.wordBits - d.bOff) ≤
          d.width := by
         split_ifs
         · exact le_rfl
         · omega
       first
       | exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit
       | omega
       | (simp only [Store.spec, StateTransitionSpec.clientHistory, readBitSliceRO,
            Store.read] at hv
          omega))
  all_goals
    (have hk0 : (if d.width < d.wordBits - d.bOff then d.width else d.wordBits - d.bOff) ≤
        d.width := by
       split_ifs
       · exact le_rfl
       · omega
     have hm0 :
         2 ^ (if d.width < d.wordBits - d.bOff then d.width else d.wordBits - d.bOff) - 1 <
         2 ^ w :=
       lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
         (Nat.pow_le_pow_right (by decide) (hk0.trans hkw))
     have hlo : ((s t).mem (d.base + d.wOff) >>> d.bOff) &&&
         (2 ^ (if d.width < d.wordBits - d.bOff then d.width else d.wordBits - d.bOff) - 1) <
         2 ^ w :=
       lt_of_le_of_lt Nat.and_le_right hm0
     have hhi : (s t).mem (d.base + d.wOff + 1) &&&
         (2 ^ (d.width - (if d.width < d.wordBits - d.bOff then d.width
           else d.wordBits - d.bOff)) - 1) <
         2 ^ (d.width - (if d.width < d.wordBits - d.bOff then d.width
           else d.wordBits - d.bOff)) :=
       Nat.and_two_pow_sub_one_lt _ _
     have hsh : ((s t).mem (d.base + d.wOff + 1) &&&
         (2 ^ (d.width - (if d.width < d.wordBits - d.bOff then d.width
           else d.wordBits - d.bOff)) - 1)) <<<
         (if d.width < d.wordBits - d.bOff then d.width else d.wordBits - d.bOff) < 2 ^ w := by
       rw [Nat.shiftLeft_eq]
       have hlt := Nat.mul_lt_mul_of_pos_right hhi
         (Nat.two_pow_pos (if d.width < d.wordBits - d.bOff
           then d.width else d.wordBits - d.bOff))
       rw [← Nat.pow_add] at hlt
       exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
     first
       | exact hsh
       | exact Nat.xor_lt_two_pow hlo hsh)

/-! ## Read-only bitstream read -/

/-- Read `readBitsAt a.base a.bitPos a.width a.wordBits` from port `t` via `readBitSliceRO`,
requiring no write capability on `t`. -/
def readBitsRO {ι : Type u} {σ : AddressSpaceSig ι} (t : ι) (a : BitAccess) :
    Store.Prog σ ℕ := do
  let wOff ← pure (a.bitPos / a.wordBits)
  let bOff ← pure (a.bitPos % a.wordBits)
  readBitSliceRO t ⟨a.base, wOff, bOff, a.width, a.wordBits⟩

/-- Exact-basis arithmetic precondition for `readBitsRO` at CPU word width `w`. -/
@[expose] def ReadBitsROPre (w : ℕ) (a : BitAccess) : Prop :=
  0 < a.wordBits ∧ a.width ≤ w ∧ Fits w (a.base + a.bitPos / a.wordBits + 1)

/-- `readBitsRO` returns `readBitsAt` on port `t`'s memory at every width `w`. -/
theorem clientResult_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (a : BitAccess) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientResult s (readBitsRO t a) =
      readBitsAt a.base a.bitPos a.width a.wordBits (s t).mem :=
  clientResult_readBitSliceRO w t ⟨a.base, a.bitPos / a.wordBits, a.bitPos % a.wordBits,
    a.width, a.wordBits⟩ s

/-- `readBitsRO` leaves the entire store unchanged. -/
theorem clientState_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (a : BitAccess) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readBitsRO t a) = s := by
  rfl

/-- `readBitsRO` performs exactly two store operations. -/
theorem cost_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (a : BitAccess) (s : AddressSpaceStore ι) :
    Store.cost (readBitsRO (σ := σ) t a) s = 2 := by
  rfl

/-- `readBitsRO` never raises any port's peak frontier. -/
theorem peak_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (a : BitAccess) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readBitsRO (σ := σ) t a) s q = (s q).frontier :=
  peak_readBitSliceRO t ⟨a.base, a.bitPos / a.wordBits, a.bitPos % a.wordBits,
    a.width, a.wordBits⟩ s q

/-- Discharge `ReadBitsROPre` from a packed-word region bound ending at or below `2 ^ w`. -/
theorem readBitsROPre_of_packed {w totalBits : ℕ} {a : BitAccess}
    (hwb : 0 < a.wordBits) (hkw : a.width ≤ w) (hpos : a.bitPos ≤ totalBits)
    (hpow : a.base + packedWords totalBits 1 a.wordBits ≤ 2 ^ w) :
    ReadBitsROPre w a := by
  refine ⟨hwb, hkw, ?_⟩
  have hlt := div_add_one_lt_packedWords_of_le hwb hpos
  change a.base + a.bitPos / a.wordBits + 1 < 2 ^ w
  omega

/-- Empty-footprint `StoreTriple` for `readBitsRO` at cost `2`, allowing `a.bitPos = totalBits`
for zero-width endpoint reads. -/
theorem readBitsRO_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits : ℕ} {s : AddressSpaceStore ι} (t : ι) {a : BitAccess}
    (hwb : 0 < a.wordBits) (hpos : a.bitPos ≤ totalBits)
    (hfr : a.base + packedWords totalBits 1 a.wordBits ≤ (s t).frontier)
    (hmem : ∀ addr < (s t).frontier, Fits w ((s t).mem addr)) :
    StoreTriple (σ := σ) w s (readBitsRO t a) 2 (StoreFootprint.only ∅) fun r s' =>
      r = readBitsAt a.base a.bitPos a.width a.wordBits (s t).mem ∧ s' = s := by
  have hlt := div_add_one_lt_packedWords_of_le hwb hpos
  have hbd : a.base + a.bitPos / a.wordBits + 1 < (s t).frontier := by omega
  exact readBitSliceRO_storeTriple t
    (a := ⟨a.base, a.bitPos / a.wordBits, a.bitPos % a.wordBits, a.width, a.wordBits⟩)
    hbd hmem

/-- Zero-work exact-basis realization of `readBitsRO` on any port `t`. -/
theorem realizes_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (t : ι) :
    Store.Realizes σ .exact (readBitsRO t) WordEncoding.encode WordEncoding.encode
      (fun w a _ => ReadBitsROPre w a) (fun _ _ => 0) := by
  have hslice := realizes_readBitSliceRO (σ := σ) t
  realize
  all_goals obtain ⟨hwb, hkw, hfit⟩ := h
  all_goals first | exact hwb.ne' | exact ⟨(Nat.mod_lt _ hwb).le, hkw, hfit⟩

/-! ## Read-only `StorageBackend.bitPacked` table lookup -/

/-- Read entry `idx` of a `StorageBackend.bitPacked` `TableLayout` from port `t` without forming
`idx * L.entryBits` and without requiring write capability on `t`. -/
def readTableRO {ι : Type u} {σ : AddressSpaceSig ι} (t : ι) :
    TableLayout × ℕ → Store.Prog σ ℕ
  | (L, idx) => do
    let q ← pure (idx / L.wordWidth)
    let r ← pure (idx % L.wordWidth)
    let rk ← pure (r * L.entryBits)
    let wOff ← pure (q * L.entryBits + rk / L.wordWidth)
    let bOff ← pure (rk % L.wordWidth)
    readBitSliceRO t ⟨L.base, wOff, bOff, L.entryBits, L.wordWidth⟩

/-- Exact-basis arithmetic precondition for `readTableRO` at CPU word width `w`. -/
@[expose] def ReadTableROPre (w : ℕ) : TableLayout × ℕ → Prop
  | (L, idx) =>
    0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧ L.wordWidth ≤ w ∧
      Fits w (L.base + wordOffset L.entryBits L.wordWidth idx + 1)

/-- `readTableRO` returns `StorageBackend.bitPacked.read` on port `t`'s memory at every width
`w`. -/
theorem clientResult_readTableRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (L : TableLayout) (idx : ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientResult s (readTableRO t (L, idx)) =
      StorageBackend.bitPacked.read L (s t).mem idx := by
  rw [StorageBackend.bitPacked_read]
  exact clientResult_readBitSliceRO w t
    ⟨L.base, wordOffset L.entryBits L.wordWidth idx, bitOffset L.entryBits L.wordWidth idx,
      L.entryBits, L.wordWidth⟩ s

/-- `readTableRO` leaves the entire store unchanged. -/
theorem clientState_readTableRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (t : ι) (L : TableLayout) (idx : ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readTableRO t (L, idx)) = s := by
  rfl

/-- `readTableRO` performs exactly two store operations. -/
theorem cost_readTableRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (L : TableLayout) (idx : ℕ) (s : AddressSpaceStore ι) :
    Store.cost (readTableRO (σ := σ) t (L, idx)) s = 2 := by
  rfl

/-- `readTableRO` never raises any port's peak frontier. -/
theorem peak_readTableRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (t : ι) (L : TableLayout) (idx : ℕ) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readTableRO (σ := σ) t (L, idx)) s q = (s q).frontier :=
  peak_readBitSliceRO t
    ⟨L.base, wordOffset L.entryBits L.wordWidth idx, bitOffset L.entryBits L.wordWidth idx,
      L.entryBits, L.wordWidth⟩ s q

/-- Discharge `ReadTableROPre` from `TableLayout.Ok` and a region bound ending at or below
`2 ^ w`. -/
theorem readTableROPre_of_ok {w fr idx : ℕ} {L : TableLayout}
    (hww : L.wordWidth ≤ w) (hok : L.Ok StorageBackend.bitPacked.toStorageOps fr)
    (hidx : idx < L.numEntries) (hfr : fr ≤ 2 ^ w) :
    ReadTableROPre w (L, idx) := by
  obtain ⟨hpos, hkw, hle⟩ := (StorageBackend.bitPacked_ok L fr).mp hok
  refine ⟨hpos, hkw, hww, ?_⟩
  have hlt := wordOffset_add_one_lt_packedWords (k := L.entryBits) hpos hidx
  change L.base + wordOffset L.entryBits L.wordWidth idx + 1 < 2 ^ w
  omega

/-- Empty-footprint `StoreTriple` for `readTableRO` at cost `2`. -/
theorem readTableRO_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w : ℕ} {s : AddressSpaceStore ι} (t : ι) {L : TableLayout} {idx : ℕ}
    (hok : L.Ok StorageBackend.bitPacked.toStorageOps (s t).frontier)
    (hidx : idx < L.numEntries)
    (hmem : ∀ addr < (s t).frontier, Fits w ((s t).mem addr)) :
    StoreTriple (σ := σ) w s (readTableRO t (L, idx)) 2 (StoreFootprint.only ∅) fun r s' =>
      r = StorageBackend.bitPacked.read L (s t).mem idx ∧ s' = s := by
  obtain ⟨hpos, _, hle⟩ := (StorageBackend.bitPacked_ok L (s t).frontier).mp hok
  have hlt := wordOffset_add_one_lt_packedWords (k := L.entryBits) hpos hidx
  rw [StorageBackend.bitPacked_read]
  have hbd : L.base + wordOffset L.entryBits L.wordWidth idx + 1 < (s t).frontier := by omega
  exact readBitSliceRO_storeTriple t
    (a := ⟨L.base, wordOffset L.entryBits L.wordWidth idx, bitOffset L.entryBits L.wordWidth idx,
      L.entryBits, L.wordWidth⟩) hbd hmem

/-- Zero-work exact-basis realization of `readTableRO` on any port `t`, matching the input encoding
of `StorageBackend.realizes_lookup`. -/
theorem realizes_readTableRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (t : ι) :
    Store.Realizes σ .exact (readTableRO t)
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w x _ => ReadTableROPre w x) (fun _ _ => 0) := by
  have hslice := realizes_readBitSliceRO (σ := σ) t
  realize
  all_goals
    obtain ⟨hpos, hkw, hww, hfit⟩ := h
    dsimp only [wordOffset] at hfit
    have hrk : d.2 % d.1.wordWidth * d.1.entryBits < 2 ^ w :=
      (mod_mul_lt_two_pow hpos hkw d.2).trans_le (Nat.pow_le_pow_right Nat.two_pos hww)
  all_goals try exact hpos.ne'
  all_goals try
    exact ⟨(Nat.mod_lt _ hpos).le, hkw.trans hww, by
      simpa only [wordOffset, Nat.add_assoc] using hfit⟩
  all_goals fits

/-! ## Bit-interval preservation and flat constant-fill helper -/

/-- Every `readBitsAt` slice disjoint from `[lo, hi)` agrees between `mem` and `mem'`. -/
@[expose] def PreservesBitsOutside (base w lo hi : ℕ) (mem mem' : ℕ → ℕ) : Prop :=
  ∀ bitPos len, (bitPos + len ≤ lo ∨ hi ≤ bitPos) →
    readBitsAt base bitPos len w mem' = readBitsAt base bitPos len w mem

namespace PreservesBitsOutside

/-- Reflexivity of `PreservesBitsOutside`. -/
theorem refl (base w lo hi : ℕ) (mem : ℕ → ℕ) :
    PreservesBitsOutside base w lo hi mem mem :=
  fun _ _ _ => rfl

/-- Transitivity of `PreservesBitsOutside` over the same modified interval. -/
theorem trans {base w lo hi : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : PreservesBitsOutside base w lo hi m₁ m₂)
    (h₂ : PreservesBitsOutside base w lo hi m₂ m₃) :
    PreservesBitsOutside base w lo hi m₁ m₃ :=
  fun bp len hd => (h₂ bp len hd).trans (h₁ bp len hd)

/-- Widen the allowed modified interval from `[lo₁, hi₁)` to `[lo₂, hi₂)`. -/
theorem mono {base w lo₁ hi₁ lo₂ hi₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    (h : PreservesBitsOutside base w lo₁ hi₁ m₁ m₂) :
    PreservesBitsOutside base w lo₂ hi₂ m₁ m₂ :=
  fun bp len hd =>
    h bp len (hd.elim (fun hl => .inl (hl.trans hlo)) (fun hr => .inr (hhi.trans hr)))

/-- A single `writeBitsAt` contained in `[lo, hi)` preserves every disjoint bit slice. -/
theorem writeBitsAt {base w lo hi pos k : ℕ}
    (hw : 0 < w) (hlo : lo ≤ pos) (hhi : pos + k ≤ hi) (mem : ℕ → ℕ) (val : ℕ) :
    PreservesBitsOutside base w lo hi mem
      (Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream.writeBitsAt
        base pos k w mem val) :=
  fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw
    (hd.elim (fun hl => .inr (hl.trans hlo)) (fun hr => .inl (hhi.trans hr))) mem val

end PreservesBitsOutside

private def fillBitsBodyProg : (BitAccess × ℕ) × ℕ → Memory.Prog Unit
  | ((a, val), i) => do
    let pos ← pure (a.bitPos + i * a.width)
    writeBitsAtGenProg (⟨a.base, pos, a.width, a.wordBits⟩, val)

private def FillBitsBodyPre (w : ℕ) : (BitAccess × ℕ) × ℕ → Memory.State → Prop
  | ((a, _), i), s =>
    ∃ totalBits,
      a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ a.bitPos + i * a.width < totalBits ∧
        Fits w totalBits ∧ a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem realizesBounded_fillBitsBody :
    RealizesBounded .exact fillBitsBodyProg WordEncoding.encode WordEncoding.encode
      FillBitsBodyPre (fun _ _ => 0) := by
  have hwr := realizesBounded_writeBitsAtGen
  realize
  all_goals obtain ⟨totalBits, hw_eq, hw, hkw, hbd, hfit, hfr⟩ := h
  all_goals first
    | exact ⟨totalBits, hw_eq, hw, hkw, hbd, hfr⟩
    | fits

/-- Write `val` into `count` consecutive `a.width`-bit fields starting at bit offset `a.bitPos` in
the flat bitstream at `a.base`. -/
def fillBitsProg : (BitAccess × ℕ) × ℕ → Memory.Prog Unit
  | ((a, val), count) => forRangeProg fillBitsBodyProg (a, val) count

/-- Exact-basis precondition for `fillBitsProg` at CPU word width `w`. When `count = 0`,
`a.width = 0` is permitted. -/
@[expose] def FillBitsPre (w : ℕ) : (BitAccess × ℕ) × ℕ → Memory.State → Prop
  | ((a, _), count), s =>
    ∃ totalBits,
      a.wordBits = w ∧ a.width ≤ w ∧ (0 < count → 0 < a.width) ∧
        a.bitPos + count * a.width ≤ totalBits ∧ Fits w totalBits ∧
        a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem fillBitsProg_framed {w totalBits val count : ℕ} {a : BitAccess}
    {s : Memory.State} {bodySafe : ℕ → (BitAccess × ℕ) × ℕ → Memory.State → Prop}
    (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hwpos : 0 < count → 0 < a.width) (hbd : a.bitPos + count * a.width ≤ totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier)
    (hsafe : ∀ k t, 0 < w → a.bitPos + k * a.width < totalBits →
      a.base + packedWords totalBits 1 w ≤ t.frontier → bodySafe w ((a, val), k) t) :
    forRangeSafe fillBitsBodyProg bodySafe w (a, val) count s ∧
      Memory.FramedTriple w s (fillBitsProg ((a, val), count)) (4 * count)
        (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          (val < 2 ^ a.width → ∀ i < count,
            readBitsAt a.base (a.bitPos + i * a.width) a.width w s'.mem = val) ∧
          PreservesBitsOutside a.base w a.bitPos (a.bitPos + count * a.width) s.mem s'.mem := by
  have hw_pos : 0 < w := pos_of_packedWords_le hwf hfr
  let inv : ℕ → Memory.State → Prop := fun k t =>
    Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      (val < 2 ^ a.width → ∀ i < k,
        readBitsAt a.base (a.bitPos + i * a.width) a.width w t.mem = val) ∧
      PreservesBitsOutside a.base w a.bitPos (a.bitPos + k * a.width) s.mem t.mem
  refine forRangeProg_framed inv ⟨hwf, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    PreservesBitsOutside.refl _ _ _ _ _⟩ ?_ fun _ hi _ => hi
  intro k hk t ⟨hwf_t, hfr_t, hset, hpres⟩ _
  have hmul_le : (k + 1) * a.width ≤ count * a.width := Nat.mul_le_mul_right a.width hk
  have hpos_k : a.bitPos + k * a.width < totalBits := by
    have ha_pos : 0 < a.width := hwpos (Nat.zero_lt_of_lt hk)
    rw [Nat.add_mul, Nat.one_mul] at hmul_le
    omega
  have hfr' : a.base + packedWords totalBits 1 w ≤ t.frontier := hfr_t.symm ▸ hfr
  refine ⟨hsafe k t hw_pos hpos_k hfr', ?_⟩
  dsimp only [fillBitsBodyProg]
  refine (Memory.FramedTriple.bind_same (c₁ := 0) (c₂ := 4) (Memory.FramedTriple.pure ?_)).mono
    (by omega) fun _ _ h => h
  refine (writeBitsAtGenProg_framedTriple
    (a := ⟨a.base, a.bitPos + k * a.width, a.width, a.wordBits⟩)
    hw_eq hkw hpos_k hwf_t hfr').mono le_rfl fun _ t' ht' => ?_
  subst ht'
  refine ⟨hwf_t.writeBitsAt hkw val, hfr_t, fun hval i hi => ?_, ?_⟩
  · by_cases hik : i < k
    · have hdisj : a.bitPos + i * a.width + a.width ≤ a.bitPos + k * a.width := by
        have hmul : (i + 1) * a.width ≤ k * a.width := Nat.mul_le_mul_right _ hik
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr hdisj)]
      exact hset hval i hik
    · have hieq : i = k := by omega
      subst hieq
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval
  · have hpres1 := hpres.mono (hi₂ := a.bitPos + (k + 1) * a.width) le_rfl (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    have hpres2 := PreservesBitsOutside.writeBitsAt (base := a.base) (lo := a.bitPos)
      (hi := a.bitPos + (k + 1) * a.width) hw_pos (Nat.le_add_right _ _)
      (by rw [Nat.add_assoc, ← Nat.succ_mul]) t.mem val
    exact hpres1.trans hpres2

/-- Framed triple for `fillBitsProg` at cost `4 * count`, preserving `Memory.WellFormed`, the
frontier, and every bit slice outside `[a.bitPos, a.bitPos + count * a.width)`. When `count = 0`,
`a.width = 0` is permitted; positive `count` requires `0 < a.width`. -/
theorem fillBitsProg_framedTriple {w totalBits val count : ℕ} {a : BitAccess}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hwpos : 0 < count → 0 < a.width) (hbd : a.bitPos + count * a.width ≤ totalBits)
    (hval : val < 2 ^ a.width) (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (fillBitsProg ((a, val), count)) (4 * count)
      (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        (∀ i < count, readBitsAt a.base (a.bitPos + i * a.width) a.width w s'.mem = val) ∧
        PreservesBitsOutside a.base w a.bitPos (a.bitPos + count * a.width) s.mem s'.mem :=
  (fillBitsProg_framed (bodySafe := fun _ _ _ => True) hw_eq hkw hwpos hbd hwf hfr
    fun _ _ _ _ _ => trivial).2.mono le_rfl
    fun _ _ ⟨hwf', hfr', hset, hpres⟩ => ⟨hwf', hfr', hset hval, hpres⟩

/-- Zero-work frontier-bounded exact-basis realization of `fillBitsProg`. -/
theorem realizesBounded_fillBits :
    RealizesBounded .exact fillBitsProg WordEncoding.encode WordEncoding.encode
      FillBitsPre (fun _ _ => 0) := by
  have hquery : ∀ x t, 1 ≤ memoryCost (fillBitsBodyProg x) t := by
    intro ⟨⟨a, val⟩, i⟩ t
    rw [fillBitsBodyProg, memoryCost_bind', memoryCost_pure, Nat.zero_add,
      memoryCost_writeBitsAtGenProg]
    omega
  refine ((realizesBounded_forRangeProg realizesBounded_fillBitsBody hquery).congr
    (p' := fillBitsProg) fun ⟨⟨_, _⟩, _⟩ => rfl).consequence_valid ?_
  intro w ⟨⟨a, val⟩, count⟩ s _ hwf _ ⟨totalBits, hw_eq, hkw, hwpos, hbd, hfit, hfr⟩
  exact (fillBitsProg_framed hw_eq hkw hwpos hbd hwf hfr
    fun _ _ hw hpos hfr' => ⟨totalBits, hw_eq, hw, hkw, hpos, hfit, hfr'⟩).1

/-- Boundary witness at `w = 1`, `totalBits = 0`, `bitPos = 0`, `width = 0`: `readBitsRO` reads a
zero-width slice at the endpoint `bitPos = totalBits` from a `.readOnly` port of frontier `2`
(`packedWords 0 1 1 = 2 ≤ 2 ^ 1`). -/
private example :
    let sig : AddressSpaceSig Unit := fun _ => .readOnly
    let s : AddressSpaceStore Unit := fun _ => ⟨1, 2, fun _ => 0⟩
    let a : BitAccess := ⟨0, 0, 0, 1⟩
    ReadBitsROPre 1 a ∧
      StoreTriple (σ := sig) 1 s (readBitsRO () a) 2 (StoreFootprint.only ∅)
        (fun r s' => r = readBitsAt 0 0 0 1 (s ()).mem ∧ s' = s) := by
  intro sig s a
  exact ⟨readBitsROPre_of_packed (totalBits := 0) (by decide) (by decide) (by decide) (by decide),
    readBitsRO_storeTriple (totalBits := 0) () (by decide) (by decide) (by decide)
      (fun _ _ => fits_zero 1)⟩

end Cslib.DataStructure.Succinct.WordRAM

end
