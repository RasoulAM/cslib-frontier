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
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.Wire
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
* `Cslib.DataStructure.Succinct.WordRAM.PowTableRep`,
  `Cslib.DataStructure.Succinct.WordRAM.buildPowTableProg`,
  `Cslib.DataStructure.Succinct.WordRAM.BuildPowTablePre`: generic bit-packed power-table
  representation `radix ^ i` for `0 ≤ i < count`, flat builder, and `Basis.exact` precondition.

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
  `Cslib.DataStructure.Succinct.WordRAM.memoryCost_fillBitsProg`,
  `Cslib.DataStructure.Succinct.WordRAM.realizesBounded_fillBits`: framed triple, exact memory
  cost `4 * count`, and zero-work frontier-bounded realization of `fillBitsProg`.
* `Cslib.DataStructure.Succinct.WordRAM.buildPowTableProg_framedTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.realizesBounded_buildPowTable`: framed triple
  (cost `4 * count`) and zero-work frontier-bounded realization of `buildPowTableProg`.

## Implementation notes

Thin definitional and slice-indexing interface lemmas exported for downstream table builders:
`Cslib.DataStructure.Succinct.WordRAM.clientState_readBitSliceRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readBitSliceRO`,
`Cslib.DataStructure.Succinct.WordRAM.clientState_readBitsRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readBitsRO`,
`Cslib.DataStructure.Succinct.WordRAM.clientState_readTableRO`,
`Cslib.DataStructure.Succinct.WordRAM.cost_readTableRO`,
`Cslib.DataStructure.Succinct.WordRAM.PreservesBitsOutside.refl`,
`Cslib.DataStructure.Succinct.WordRAM.slicePos_lt`,
`Cslib.DataStructure.Succinct.WordRAM.readBitsAt_writeBitsAt_same_slice`, and
`Cslib.DataStructure.Succinct.WordRAM.writeBitsAtSlice_bind`.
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

private def fillBitsBodyProg : ((BitAccess × ℕ) × ℕ) × Unit → Memory.Prog Unit
  | (((a, val), i), ()) => do
    let pos ← pure (a.bitPos + i * a.width)
    writeBitsAtGenProg (⟨a.base, pos, a.width, a.wordBits⟩, val)

private def FillBitsBodyPre (w : ℕ) : ((BitAccess × ℕ) × ℕ) × Unit → Memory.State → Prop
  | (((a, _), i), ()), s =>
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

/-- Strict upper bound for element `idx < count` in a `width`-bit-wide slice ending within
`totalBits`. -/
theorem slicePos_lt {sliceBase count width idx totalBits : ℕ}
    (hidx : idx < count) (hw_pos : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits) :
    sliceBase + idx * width < totalBits := by
  have hmul : (idx + 1) * width ≤ count * width := Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Writing `val` to entry `k` of a `width`-bit slice preserves prior entries `i < k` and sets
entry `k` to `val`. -/
theorem readBitsAt_writeBitsAt_same_slice
    {base w sliceBase width k : ℕ} {mem : ℕ → ℕ} {val : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (hval : val < 2 ^ width)
    (hprev : ∀ i < k, readBitsAt base (sliceBase + i * width) width w mem = f i) :
    ∀ i < k + 1,
      readBitsAt base (sliceBase + i * width) width w
        (writeBitsAt base (sliceBase + k * width) width w mem val) =
        if i = k then val else f i := by
  intro i hi
  by_cases hik : i < k
  · have hmul : (i + 1) * width ≤ k * width := Nat.mul_le_mul_right _ hik
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [readBitsAt_writeBitsAt_of_disjoint hw (.inr (by omega)), hprev i hik,
      ite_eq_right (Nat.ne_of_lt hik)]
  · have hieq : i = k := by omega
    subst hieq
    rw [ite_eq_left rfl]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval

/-- Framed bind rule for writing `val` into entry `idx` of a contiguous `width`-bit slice. -/
theorem writeBitsAtSlice_bind {w base sliceBase count width idx totalBits val c c₂ : ℕ}
    {s : Memory.State} {S : Set ℕ} {α : Type} {k : Unit → Memory.Prog α}
    {Q : α → Memory.State → Prop} (hkw : width ≤ w) (hidx : idx < count) (hw_lt : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits)
    (hwf : Memory.WellFormed w s) (hfr : base + packedWords totalBits 1 w ≤ s.frontier)
    (hS : Set.Ico base (base + packedWords totalBits 1 w) ⊆ S) (hc : 4 + c₂ ≤ c)
    (hk : Memory.FramedTriple w
      { mem := writeBitsAt base (sliceBase + idx * width) width w s.mem val,
        frontier := s.frontier } (k ()) c₂ S Q) :
    Memory.FramedTriple w s
      (writeBitsAtGenProg (⟨base, sliceBase + idx * width, width, w⟩, val) >>= k) c S Q :=
  (Memory.FramedTriple.bind_same (((writeBitsAtGenProg_framedTriple_unit hkw
    (slicePos_lt hidx hw_lt hend) hwf hfr).frame_mono hS).mono le_rfl
    fun _ _ ⟨hr, ht⟩ => by
      subst hr ht
      exact hk)).mono hc fun _ _ h => h

/-- Write `val` into `count` consecutive `a.width`-bit fields starting at bit offset `a.bitPos` in
the flat bitstream at `a.base`. -/
def fillBitsProg : (BitAccess × ℕ) × ℕ → Memory.Prog Unit
  | ((a, val), count) => forRangeFoldProg fillBitsBodyProg (a, val) count ()

/-- Exact-basis precondition for `fillBitsProg` at CPU word width `w`. When `count = 0`,
`a.width = 0` is permitted. -/
@[expose] def FillBitsPre (w : ℕ) : (BitAccess × ℕ) × ℕ → Memory.State → Prop
  | ((a, _), count), s =>
    ∃ totalBits,
      a.wordBits = w ∧ a.width ≤ w ∧ (0 < count → 0 < a.width) ∧
        a.bitPos + count * a.width ≤ totalBits ∧ Fits w totalBits ∧
        a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem fillBitsProg_framed {w totalBits val count : ℕ} {a : BitAccess}
    {s : Memory.State} {bodySafe : ℕ → ((BitAccess × ℕ) × ℕ) × Unit → Memory.State → Prop}
    (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hwpos : 0 < count → 0 < a.width) (hbd : a.bitPos + count * a.width ≤ totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier)
    (hsafe : ∀ k t, 0 < w → a.bitPos + k * a.width < totalBits →
      a.base + packedWords totalBits 1 w ≤ t.frontier → bodySafe w (((a, val), k), ()) t) :
    forRangeFoldSafe fillBitsBodyProg bodySafe w (a, val) count () s ∧
      Memory.FramedTriple w s (fillBitsProg ((a, val), count)) (4 * count)
        (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          (val < 2 ^ a.width → ∀ i < count,
            readBitsAt a.base (a.bitPos + i * a.width) a.width w s'.mem = val) ∧
          PreservesBitsOutside a.base w a.bitPos (a.bitPos + count * a.width) s.mem s'.mem := by
  have hw_pos : 0 < w := pos_of_packedWords_le hwf hfr
  let inv : ℕ → Unit → Memory.State → Prop := fun k _ t =>
    Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      (val < 2 ^ a.width → ∀ i < k,
        readBitsAt a.base (a.bitPos + i * a.width) a.width w t.mem = val) ∧
      PreservesBitsOutside a.base w a.bitPos (a.bitPos + k * a.width) s.mem t.mem
  refine forRangeFoldProg_framed inv ⟨hwf, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    PreservesBitsOutside.refl _ _ _ _ _⟩ ?_ fun _ t h _ => h
  intro k hk () t ⟨hwf_t, hfr_t, hset, hpres⟩ _
  have hpos_k : a.bitPos + k * a.width < totalBits :=
    slicePos_lt hk (hwpos (Nat.zero_lt_of_lt hk)) hbd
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
    intro ⟨⟨⟨a, val⟩, i⟩, ()⟩ t
    rw [fillBitsBodyProg, memoryCost_bind', memoryCost_pure, Nat.zero_add,
      memoryCost_writeBitsAtGenProg]
    omega
  have hfold := realizesBounded_forRangeFoldProg realizesBounded_fillBitsBody hquery
  unfold fillBitsProg
  realize [hfold]
  obtain ⟨totalBits, hw_eq, hkw, hwpos, hbd, hfit, hfr⟩ := h
  exact (fillBitsProg_framed hw_eq hkw hwpos hbd hmem hfr
    fun _ _ hw hpos hfr' => ⟨totalBits, hw_eq, hw, hkw, hpos, hfit, hfr'⟩).1

/-- `fillBitsProg` issues `4 * count` memory operations unconditionally. -/
@[simp] theorem memoryCost_fillBitsProg (a : BitAccess) (val count : ℕ) (s : Memory.State) :
    memoryCost (fillBitsProg ((a, val), count)) s = 4 * count :=
  memoryCost_forRangeFoldProg_eq (body := fillBitsBodyProg) (env := (a, val)) (c := 4)
    (fun k () t => by
      dsimp only [fillBitsBodyProg]
      rw [pure_bind, memoryCost_writeBitsAtGenProg])
    count () s

/-! ## Generic bit-packed power-table builder -/

/-- Representation predicate asserting that `count` consecutive `a.width`-bit fields starting at
`a.bitPos` hold `radix ^ i` for `0 ≤ i < count`. -/
@[expose] def PowTableRep (a : BitAccess) (radix count : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < count, readBitsAt a.base (a.bitPos + i * a.width) a.width a.wordBits mem = radix ^ i

private def buildPowBody : (((BitAccess × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((a, radix), count), i), acc) => do
    let _ ← writeBitsAtGenProg (⟨a.base, a.bitPos + i * a.width, a.width, a.wordBits⟩, acc)
    if i + 1 < count then
      pure (acc * radix)
    else
      pure acc

private def BuildPowBodyPre (w : ℕ) : (((BitAccess × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((((a, radix), count), i), acc), s =>
    ∃ totalBits,
      a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ i < count ∧
        a.bitPos + i * a.width < totalBits ∧ Fits w totalBits ∧
        a.base + packedWords totalBits 1 w ≤ s.frontier ∧
        (i + 1 < count → Fits w (acc * radix))

private def buildPowNext : ((((BitAccess × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((((_, radix), count), _), acc), ip1) =>
    if ip1 < count then pure (acc * radix) else pure acc

private theorem realizesBounded_buildPowNext :
    RealizesBounded .exact buildPowNext WordEncoding.encode WordEncoding.encode
      (fun w x _ => match x with
        | (((((_, radix), count), _), acc), ip1) => ip1 < count → Fits w (acc * radix))
      (fun _ _ => 0) := by
  realize
  exact h hc

private def buildPowBodyAux : (((BitAccess × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((a, radix), count), i), acc) => do
    let ip1 ← pure (i + 1)
    let nxt ← buildPowNext (((((a, radix), count), i), acc), ip1)
    let pos ← pure (a.bitPos + i * a.width)
    let _ ← writeBitsAtGenProg (⟨a.base, pos, a.width, a.wordBits⟩, acc)
    pure nxt

private theorem realizesBounded_buildPowBody :
    RealizesBounded .exact buildPowBody WordEncoding.encode WordEncoding.encode
      BuildPowBodyPre (fun _ _ => 0) := by
  have hwr := realizesBounded_writeBitsAtGen
  have hnxt := realizesBounded_buildPowNext
  have haux : RealizesBounded .exact buildPowBodyAux WordEncoding.encode WordEncoding.encode
      BuildPowBodyPre (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hw, hkw, hi, hpos, hfit, hfr, hmul⟩ := h
    all_goals
      have hcnt :=
        (Wire.comp Wire.snd (Wire.comp Wire.fst Wire.fst)).encode_eq d 0 ▸
          hwords ((Wire.comp Wire.snd (Wire.comp Wire.fst Wire.fst)).ix 0)
      rcases d with ⟨⟨⟨⟨a, radix⟩, count⟩, i⟩, acc⟩
      dsimp only at *
      have htb : totalBits < 2 ^ w := hfit
      have hcnt' : count < 2 ^ w := hcnt
      have hfr_next : ((Memory.spec 0).clientState s (buildPowNext
          (((((a, radix), count), i), acc), i + 1))).frontier = s.frontier := by
        dsimp only [buildPowNext]
        split_ifs
        · rfl
        · rfl
      first
      | exact hmul
      | exact (by
          change _ < 2 ^ w
          omega)
      | exact ⟨totalBits, hw_eq, hw, hkw, hpos, hfr_next.symm ▸ hfr⟩
  exact haux.congr fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => by
    dsimp only [buildPowBodyAux, buildPowBody, buildPowNext]
    rw [pure_bind]
    split_ifs
    · simp only [pure_bind]
    · simp only [pure_bind]

/-- Write `radix ^ i` for `0 ≤ i < count` into `count` consecutive `a.width`-bit fields starting at
`a.bitPos`, skipping the final multiplication when `i + 1 = count`. -/
def buildPowTableProg : (BitAccess × ℕ) × ℕ → Memory.Prog Unit
  | ((a, radix), count) => do
    let _ ← forRangeFoldProg buildPowBody ((a, radix), count) count 1
    pure ()

/-- Exact-basis precondition for `buildPowTableProg`. When `0 < count`, the `i = 0` bound
`1 = radix ^ 0 < 2 ^ a.width` ensures `0 < a.width`. -/
@[expose] def BuildPowTablePre (w : ℕ) : (BitAccess × ℕ) × ℕ → Memory.State → Prop
  | ((a, radix), count), s =>
    ∃ totalBits,
      a.wordBits = w ∧ a.width ≤ w ∧
        a.bitPos + count * a.width ≤ totalBits ∧ Fits w totalBits ∧
        a.base + packedWords totalBits 1 w ≤ s.frontier ∧
        ∀ i < count, radix ^ i < 2 ^ a.width

private theorem buildPowTableProg_framed {w totalBits radix count : ℕ} {a : BitAccess}
    {s : Memory.State} {bodySafe : ℕ → (((BitAccess × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop}
    (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hbd : a.bitPos + count * a.width ≤ totalBits)
    (hpow : ∀ i < count, radix ^ i < 2 ^ a.width)
    (hwf : Memory.WellFormed w s) (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier)
    (hsafe : ∀ k acc t, 0 < w → 0 < a.width → k < count →
      a.bitPos + k * a.width < totalBits →
      a.base + packedWords totalBits 1 w ≤ t.frontier → acc = radix ^ k →
      bodySafe w ((((a, radix), count), k), acc) t) :
    forRangeFoldSafe buildPowBody bodySafe w ((a, radix), count) count 1 s ∧
      Memory.FramedTriple w s (buildPowTableProg ((a, radix), count)) (4 * count)
        (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          PowTableRep a radix count s'.mem ∧
          PreservesBitsOutside a.base w a.bitPos (a.bitPos + count * a.width) s.mem s'.mem := by
  subst hw_eq
  have hw_pos : 0 < a.wordBits := pos_of_packedWords_le hwf hfr
  let S := Set.Ico a.base (a.base + packedWords totalBits 1 a.wordBits)
  let inv : ℕ → ℕ → Memory.State → Prop := fun k acc t =>
    Memory.WellFormed a.wordBits t ∧ t.frontier = s.frontier ∧
      (k < count → acc = radix ^ k) ∧ PowTableRep a radix k t.mem ∧
      PreservesBitsOutside a.base a.wordBits a.bitPos (a.bitPos + k * a.width) s.mem t.mem
  have hfold :
      forRangeFoldSafe buildPowBody bodySafe a.wordBits ((a, radix), count) count 1 s ∧
        Memory.FramedTriple a.wordBits s
          (forRangeFoldProg buildPowBody ((a, radix), count) count 1) (4 * count) S
          fun _ s' => Memory.WellFormed a.wordBits s' ∧ s'.frontier = s.frontier ∧
            PowTableRep a radix count s'.mem ∧
            PreservesBitsOutside a.base a.wordBits a.bitPos (a.bitPos + count * a.width)
              s.mem s'.mem := by
    refine forRangeFoldProg_framed (bodySafe := bodySafe) inv
      ⟨hwf, rfl, fun _ => (Nat.pow_zero radix).symm, fun _ hi => absurd hi (Nat.not_lt_zero _),
        PreservesBitsOutside.refl _ _ _ _ _⟩ ?_
      fun _ t ⟨hwf_t, hfr_t, _, hrep_t, hpres_t⟩ _ => ⟨hwf_t, hfr_t, hrep_t, hpres_t⟩
    intro k hk acc t ⟨hwf_t, hfr_t, hacc, hrep_t, hpres_t⟩ _
    have ha_pos : 0 < a.width := by
      have h0 := hpow 0 (Nat.zero_lt_of_lt hk)
      exact Nat.pos_of_ne_zero fun hw0 => by
        rw [hw0, Nat.pow_zero, Nat.pow_zero] at h0
        omega
    have hpos_k := slicePos_lt hk ha_pos hbd
    have hfr' : a.base + packedWords totalBits 1 a.wordBits ≤ t.frontier := hfr_t.symm ▸ hfr
    have hacc_eq : acc = radix ^ k := hacc hk
    refine ⟨hsafe k acc t hw_pos ha_pos hk hpos_k hfr' hacc_eq, ?_⟩
    dsimp only [buildPowBody]
    refine writeBitsAtSlice_bind hkw hk ha_pos hbd hwf_t hfr' Set.Subset.rfl
      (c₂ := 0) le_rfl ?_
    have hp_w : PreservesBitsOutside a.base a.wordBits a.bitPos (a.bitPos + (k + 1) * a.width)
        t.mem (writeBitsAt a.base (a.bitPos + k * a.width) a.width a.wordBits t.mem acc) :=
      PreservesBitsOutside.writeBitsAt hw_pos (Nat.le_add_right _ _)
        (by rw [Nat.add_assoc, ← Nat.succ_mul]) _ _
    have hpres_mono := hpres_t.mono (hi₂ := a.bitPos + (k + 1) * a.width) le_rfl (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    have hrep_next : PowTableRep a radix (k + 1)
        (writeBitsAt a.base (a.bitPos + k * a.width) a.width a.wordBits t.mem acc) := by
      intro i hi
      rw [readBitsAt_writeBitsAt_same_slice hw_pos (hacc_eq ▸ hpow k hk) hrep_t i hi]
      split_ifs with hik
      · exact hik ▸ hacc_eq
      · rfl
    have hite : (if k + 1 < count then (pure (acc * radix) : Memory.Prog ℕ) else pure acc) =
        pure (if k + 1 < count then acc * radix else acc) := by
      split_ifs
      · rfl
      · rfl
    rw [hite]
    exact Memory.FramedTriple.pure ⟨hwf_t.writeBitsAt hkw acc, hfr_t,
      fun hk1 => by rw [ite_eq_left hk1, hacc_eq, Nat.pow_succ], hrep_next,
      hpres_mono.trans hp_w⟩
  refine ⟨hfold.1, ?_⟩
  dsimp only [buildPowTableProg]
  refine (Memory.FramedTriple.bind_same (hfold.2.mono le_rfl fun _ t ht =>
    Memory.FramedTriple.pure ht)).mono (Nat.add_zero _).le fun _ _ h => h

/-- Framed triple for `buildPowTableProg` at cost `4 * count`, establishing `PowTableRep` and
preserving `Memory.WellFormed`, the frontier, and every bit slice outside
`[a.bitPos, a.bitPos + count * a.width)`. -/
theorem buildPowTableProg_framedTriple {w totalBits radix count : ℕ} {a : BitAccess}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hbd : a.bitPos + count * a.width ≤ totalBits)
    (hpow : ∀ i < count, radix ^ i < 2 ^ a.width)
    (hwf : Memory.WellFormed w s) (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (buildPowTableProg ((a, radix), count)) (4 * count)
      (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        PowTableRep a radix count s'.mem ∧
        PreservesBitsOutside a.base w a.bitPos (a.bitPos + count * a.width) s.mem s'.mem :=
  (buildPowTableProg_framed (bodySafe := fun _ _ _ => True) hw_eq hkw hbd hpow hwf hfr
    fun _ _ _ _ _ _ _ _ _ => trivial).2

/-- Zero-work frontier-bounded exact-basis realization of `buildPowTableProg`. -/
theorem realizesBounded_buildPowTable :
    RealizesBounded .exact buildPowTableProg WordEncoding.encode WordEncoding.encode
      BuildPowTablePre (fun _ _ => 0) := by
  have hquery : ∀ x t, 1 ≤ memoryCost (buildPowBody x) t := by
    intro ⟨⟨⟨⟨a, radix⟩, count⟩, i⟩, acc⟩ t
    rw [buildPowBody, memoryCost_bind', memoryCost_writeBitsAtGenProg]
    omega
  have hfold := realizesBounded_forRangeFoldProg realizesBounded_buildPowBody hquery
  unfold buildPowTableProg
  realize [hfold]
  · obtain ⟨_, _, _, _, _, hfr, _⟩ := h
    exact Nat.one_lt_two_pow (pos_of_packedWords_le hmem hfr).ne'
  · obtain ⟨totalBits, hw_eq, hkw, hbd, hfit, hfr, hpow⟩ := h
    exact (buildPowTableProg_framed (bodySafe := BuildPowBodyPre) hw_eq hkw hbd hpow hmem hfr
      fun k acc t hw_pos ha_pos hk hpos_k hfr' hacc_eq =>
        ⟨totalBits, hw_eq, hw_pos, hw_eq ▸ hkw, hk, hpos_k, hw_eq ▸ hfit, hw_eq ▸ hfr',
          fun hk1 => by
            rw [hacc_eq, ← Nat.pow_succ]
            exact lt_of_lt_of_le (hpow (k + 1) hk1)
              (Nat.pow_le_pow_right (by decide) (hw_eq ▸ hkw))⟩).1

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
