/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
public import CslibFrontier.DataStructure.Succinct.PrefixSpillover
public import CslibFrontier.DataStructure.Succinct.WordRAM.BitTable
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.RealizeStore

/-!
# Word-RAM Prefix-Sum Spillover Layout and Read-Only Queries

This module defines `w`-independent, bit-packed table layouts and `O(1)`-time, parameter-free,
read-only `Store.Prog` routines for prefix-sum spillover encoding/decoding and mixed-radix
spillover digit extraction/replacement on `Basis.exact`, realizing
`CslibFrontier.DataStructure.Succinct.PrefixSpillover`
([LiLiangYuZhou2024, Section 4.3, Lemma 4.4 and Claim 4.5], `arXiv:2310.20536v1`, PDF pp. 19–21 /
printed pp. 18–20). Deterministic flat-memory builders for these tables live in
`CslibFrontier.DataStructure.Succinct.WordRAM.PrefixSpillover.Init`, and the generic bitstream
power table lives in `CslibFrontier.DataStructure.Succinct.WordRAM.BitTable`.

`PrefixEnv` carries independent bit offsets and strictly positive widths for the `off`, `mRem`, and
`decTab` slices (with generic `codeBits` covering arbitrary label counts `m`, such as
`(nCap + 1) ^ B`), and `KPrefEnv` carries an independent bit offset and width for one `B`-entry
`kPref` row. Callers can therefore either lay out one contiguous slice via `mkCanonical` or index
directly into flattened multi-dimensional bit-slices. Summary scalars (`mMax`, `mFix`, `totalSize`,
`kStar`, `mStar`) are collected in `PrefixSummary` and passed in registers (`mStar` is the only
summary scalar needed by `encodeProg` and `decodeProg`). All lookups use `readBitsRO` with no write
capability on the table port, and all low-bit masks use `Store.lowMaskProg` /
`Store.Realizes.lowMask` (supporting `0 ≤ k ≤ w` without overflow or underflow).

## Relation to the source and scope

The bit-packed `PrefixEnv` and `KPrefEnv` table layouts and the read-only `Store.Prog` query
routines (together with the builders in `.Init` and `buildPowTableProg` in `BitTable`) are
original Word-RAM infrastructure realizing the abstract specification in `PrefixSpillover`:

* Independent exact-packing formulation with no auxiliary probability distribution `p` (the paper
  states Lemma 4.4 and Claim 4.5 without proof).
* Direct-lookup decode table `decTab` of `zCap ≥ Z` entries with `O(m + Z)` build cost in `.Init`,
  rather than `O(|X| * r * max K(x))` words.
* Single-word bounds `Z ≤ zCap < 2 ^ offBits ≤ 2 ^ w` and `totalBits < 2 ^ w`, so the paper's
  literal `slack = w` is unsatisfiable when `w ≤ mMax mC` and an active label attains `mMax mC`
  (since `two_pow_le_totalSize` then forces `2 ^ w ≤ Z`).

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.codeBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.prefixBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.kPrefBitsOf`: `w`-independent canonical bit
  widths and slice sizes.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encPrefixEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.offPos`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mRemPos`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.decPos`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.offEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mRemEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.decEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.SlicesDisjoint`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.DisjointFrom`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.PreservesOutside`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mkCanonical`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixRep`: ten-word prefix-table
  descriptor, encoding, offsets, disjointness/framing predicates, canonical constructor, validity,
  and representation predicate.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixSummary`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encPrefixSummary`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixSummary.ofParams`: five-word summary
  record `(mMax, mFix, totalSize, kStar, mStar)`.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.EncodeArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encEncodeArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encodeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.EncodePre`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.DecodeArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encDecodeArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.DecodedEntry`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encDecodedEntry`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.decodeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.DecodePre`: read-only `encode` and `decode`
  programs, argument/result bundles, and `Basis.exact` preconditions.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encKPrefEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv.entryPos`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv.endBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv.mkCanonical`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefRep`: five-word `kPref` row
  descriptor, encoding, offsets, canonical constructor, validity, and representation predicate.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.SpillDigitArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encSpillDigitArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.spillDigitProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.SpillDigitPre`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.ReplaceSpillArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encReplaceSpillArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.replaceSpillProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.ReplaceSpillPre`: read-only `spillDigit`
  and `replaceSpill` programs, argument bundles, and `Basis.exact` preconditions.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.prefixBitsOf_le`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.kPrefBitsOf_le`: explicit bit-space bounds
  for canonical prefix-spillover tables and `kPref` rows.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encodeProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizes_encode`: cost-`4` specification
  and zero-work `Store.Realizes` for `PrefixSpillover.encode`.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.decodeProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizes_decode`: cost-`6` specification
  and zero-work `Store.Realizes` for `PrefixSpillover.decode?` on in-range pairs.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.spillDigitProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizes_spillDigit`: cost-`2`
  specification and zero-work `Store.Realizes` for `PrefixSpillover.spillDigit`.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.replaceSpillProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizes_replaceSpill`: cost-`2`
  specification and zero-work `Store.Realizes` for `PrefixSpillover.replaceSpill`.

## Implementation notes

Supporting validity, disjointness, framing, state-preservation, exact-cost, and peak-frontier
lemmas:
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mkCanonical_valid`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mkCanonical_slicesDisjoint`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixEnv.mkCanonical_preservesBitsOutside`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixRep.congr_of_preserves`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefEnv.mkCanonical_valid`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefRep.congr_of_preserves`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.clientState_encodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.cost_encodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.peak_encodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.clientState_decodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.cost_decodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.peak_decodeProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.clientState_spillDigitProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.cost_spillDigitProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.peak_spillDigitProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.clientState_replaceSpillProg`,
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.cost_replaceSpillProg`, and
`Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.peak_replaceSpillProg`.

`codeBitsOf (zCap + 1)` uses `zCap + 1` (not `zCap`) because trailing inactive labels with
`kC x = 0` have `off x = totalSize ≤ zCap`. Disjointness predicates use
`BitPackedArray.DisjointIntervals`. All `Store.Realizes` certificates guarantee `¬ReadsWidth` and
`work = 0` on `Basis.exact`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
  (`arXiv:2310.20536v1`)
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)
open Cslib.DataStructure.Succinct.PrefixSpillover
  (Entry mMax mRem totalSize off decTab encode decode? kPref spillDigit replaceSpill)

universe u

/-! ## Canonical `w`-independent bit widths and space bounds -/

/-- Bit width of a value in `[0, m)` (or `[0, n]` via `codeBitsOf (n + 1)`), always at least `1`. -/
@[expose] def codeBitsOf (m : ℕ) : ℕ :=
  Nat.clog 2 (max m 2)

/-- Total bit length of one canonical `(off, mRem, decTab)` prefix-spillover table. -/
@[expose] def prefixBitsOf (m zCap s : ℕ) : ℕ :=
  m * codeBitsOf (zCap + 1) + m * codeBitsOf (s + 1) + zCap * codeBitsOf m

/-- Total bit length of one canonical `B`-entry `kPref` row. -/
@[expose] def kPrefBitsOf (B maxProd : ℕ) : ℕ :=
  B * codeBitsOf (maxProd + 1)

private theorem clog_max_two_le (n : ℕ) : Nat.clog 2 (max n 2) ≤ Nat.log 2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  apply max_le
  · exact (Nat.lt_pow_succ_log_self (by decide) n).le
  · exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- Explicit upper bound on `prefixBitsOf m zCap s`. -/
theorem prefixBitsOf_le (m zCap s : ℕ) :
    prefixBitsOf m zCap s ≤
      m * (Nat.log 2 (zCap + 1) + 1) + m * (Nat.log 2 (s + 1) + 1) +
        zCap * (Nat.log 2 m + 1) := by
  have h1 := Nat.mul_le_mul_left m (clog_max_two_le (zCap + 1))
  have h2 := Nat.mul_le_mul_left m (clog_max_two_le (s + 1))
  have h3 := Nat.mul_le_mul_left zCap (clog_max_two_le m)
  dsimp only [prefixBitsOf, codeBitsOf]
  omega

/-- Explicit upper bound on `kPrefBitsOf B maxProd`. -/
theorem kPrefBitsOf_le (B maxProd : ℕ) :
    kPrefBitsOf B maxProd ≤ B * (Nat.log 2 (maxProd + 1) + 1) :=
  Nat.mul_le_mul_left B (clog_max_two_le (maxProd + 1))

/-! ## Prefix-spillover table layout and summary record -/

/-- Ten-word descriptor locating the `off`, `mRem`, and `decTab` slices of one prefix-spillover
table at configurable bit offsets and widths inside a shared bitstream. -/
structure PrefixEnv where
  /-- Bitstream backing word width (equals CPU word width `w`). -/
  w : ℕ
  /-- Base word address of the shared bitstream. -/
  streamBase : ℕ
  /-- Number of labels `m`. -/
  numLabels : ℕ
  /-- Capacity bound `zCap ≥ totalSize` on the `decTab` slice. -/
  zCap : ℕ
  /-- Bit width of each `off` entry. -/
  offBits : ℕ
  /-- Bit width of each `mRem` entry. -/
  remBits : ℕ
  /-- Bit width of each `decTab` label entry. -/
  codeBits : ℕ
  /-- Starting bit offset of the `off` slice. -/
  offBase : ℕ
  /-- Starting bit offset of the `mRem` slice. -/
  mRemBase : ℕ
  /-- Starting bit offset of the `decTab` slice. -/
  decBase : ℕ
  deriving DecidableEq

/-- Faithful ten-word encoding of `PrefixEnv`. -/
word_enc_structure encPrefixEnv : PrefixEnv where
  w : wordWords, streamBase : wordWords, numLabels : wordWords, zCap : wordWords,
  offBits : wordWords, remBits : wordWords, codeBits : wordWords,
  offBase : wordWords, mRemBase : wordWords, decBase : wordWords

instance : WordEncoding PrefixEnv := ⟨10, encPrefixEnv⟩

namespace PrefixEnv

/-- Bit offset of `off[x]`. -/
@[expose] def offPos (e : PrefixEnv) (x : ℕ) : ℕ := e.offBase + x * e.offBits

/-- Bit offset of `mRem[x]`. -/
@[expose] def mRemPos (e : PrefixEnv) (x : ℕ) : ℕ := e.mRemBase + x * e.remBits

/-- Bit offset of `decTab[z]`. -/
@[expose] def decPos (e : PrefixEnv) (z : ℕ) : ℕ := e.decBase + z * e.codeBits

/-- Exclusive ending bit offset of the `off` slice. -/
@[expose] def offEndBit (e : PrefixEnv) : ℕ := e.offBase + e.numLabels * e.offBits

/-- Exclusive ending bit offset of the `mRem` slice. -/
@[expose] def mRemEndBit (e : PrefixEnv) : ℕ := e.mRemBase + e.numLabels * e.remBits

/-- Exclusive ending bit offset of the `decTab` slice. -/
@[expose] def decEndBit (e : PrefixEnv) : ℕ := e.decBase + e.zCap * e.codeBits

/-- Pairwise disjointness of the three output slices `off`, `mRem`, and `decTab`. -/
@[expose] def SlicesDisjoint (e : PrefixEnv) : Prop :=
  DisjointIntervals e.offBase e.offEndBit e.mRemBase e.mRemEndBit ∧
    DisjointIntervals e.offBase e.offEndBit e.decBase e.decEndBit ∧
    DisjointIntervals e.mRemBase e.mRemEndBit e.decBase e.decEndBit

/-- Disjointness of `[lo, hi)` from all three slices `off`, `mRem`, and `decTab`. -/
@[expose] def DisjointFrom (e : PrefixEnv) (lo hi : ℕ) : Prop :=
  DisjointIntervals lo hi e.offBase e.offEndBit ∧
    DisjointIntervals lo hi e.mRemBase e.mRemEndBit ∧
    DisjointIntervals lo hi e.decBase e.decEndBit

/-- Every `readBitsAt` slice disjoint from `off`, `mRem`, and `decTab` agrees between `mem` and
`mem'`. -/
@[expose] def PreservesOutside (e : PrefixEnv) (mem mem' : ℕ → ℕ) : Prop :=
  ∀ bp len, e.DisjointFrom bp (bp + len) →
    readBitsAt e.streamBase bp len e.w mem' = readBitsAt e.streamBase bp len e.w mem

/-- Canonical contiguous `PrefixEnv` placing `off`, `mRem`, and `decTab` back to back starting at
`baseOff`. -/
@[expose] def mkCanonical (w streamBase m zCap s baseOff : ℕ) : PrefixEnv :=
  let ob := codeBitsOf (zCap + 1)
  let rb := codeBitsOf (s + 1)
  let cb := codeBitsOf m
  ⟨w, streamBase, m, zCap, ob, rb, cb, baseOff, baseOff + m * ob, baseOff + m * ob + m * rb⟩

/-- Parameter, bit-width, and address-fit validity predicate for `PrefixEnv` inside a
`totalBits`-bit bitstream on a port or memory of frontier `frontier`. -/
structure Valid (totalBits : ℕ) (e : PrefixEnv) (frontier : ℕ) : Prop where
  /-- CPU word width is positive. -/
  w_pos : 0 < e.w
  /-- `off` entry width is positive. -/
  offBits_pos : 0 < e.offBits
  /-- `mRem` entry width is positive. -/
  remBits_pos : 0 < e.remBits
  /-- `decTab` entry width is positive. -/
  codeBits_pos : 0 < e.codeBits
  /-- Each `off` entry fits in one CPU word. -/
  offBits_le_w : e.offBits ≤ e.w
  /-- Each `mRem` entry fits in one CPU word. -/
  remBits_le_w : e.remBits ≤ e.w
  /-- Each `decTab` entry fits in one CPU word. -/
  codeBits_le_w : e.codeBits ≤ e.w
  /-- Every offset in `[0, zCap]` fits in `offBits` bits. -/
  zCap_lt_offBits : e.zCap < 2 ^ e.offBits
  /-- Every label in `[0, numLabels)` fits in `codeBits` bits. -/
  numLabels_le_codeBits : e.numLabels ≤ 2 ^ e.codeBits
  /-- The `off` slice ends within `totalBits`. -/
  offEnd_le : e.offEndBit ≤ totalBits
  /-- The `mRem` slice ends within `totalBits`. -/
  mRemEnd_le : e.mRemEndBit ≤ totalBits
  /-- The `decTab` slice ends within `totalBits`. -/
  decEnd_le : e.decEndBit ≤ totalBits
  /-- `totalBits` fits in one `w`-bit word. -/
  totalBits_fits : Fits e.w totalBits
  /-- The packed bitstream lies within `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier
  /-- The packed bitstream ends at or below `2 ^ w`. -/
  packed_le_pow : e.streamBase + packedWords totalBits 1 e.w ≤ 2 ^ e.w

/-- `PrefixEnv.mkCanonical` satisfies `Valid` whenever `0 < w`, `Fits w s`, and the
`prefixBitsOf m zCap s` slice fits in `totalBits`, `frontier`, and `2 ^ w`. -/
theorem mkCanonical_valid {w streamBase m zCap s baseOff totalBits frontier : ℕ}
    (hw : 0 < w) (hs : Fits w s)
    (hend : baseOff + prefixBitsOf m zCap s ≤ totalBits)
    (hfit : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ frontier)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    (mkCanonical w streamBase m zCap s baseOff).Valid totalBits frontier := by
  have hob : 0 < codeBitsOf (zCap + 1) :=
    Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _))
  have hrb : 0 < codeBitsOf (s + 1) :=
    Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _))
  have hcb : 0 < codeBitsOf m :=
    Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _))
  have h2w : 2 ≤ 2 ^ w :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have htb : totalBits < 2 ^ w := hfit
  have hslt : s < 2 ^ w := hs
  have hm_le : m ≤ m * codeBitsOf (zCap + 1) := Nat.le_mul_of_pos_right _ hob
  have hz_le : zCap ≤ zCap * codeBitsOf m := Nat.le_mul_of_pos_right _ hcb
  dsimp only [prefixBitsOf] at hend
  have hz_pow : zCap + 1 ≤ 2 ^ w := by omega
  have hs_pow : s + 1 ≤ 2 ^ w := by omega
  have hm_pow : m ≤ 2 ^ w := by omega
  refine ⟨hw, hob, hrb, hcb,
    Nat.clog_le_of_le_pow (max_le hz_pow h2w),
    Nat.clog_le_of_le_pow (max_le hs_pow h2w),
    Nat.clog_le_of_le_pow (max_le hm_pow h2w),
    Nat.lt_of_succ_le ((le_max_left _ 2).trans (Nat.le_pow_clog (by decide) _)),
    (le_max_left _ 2).trans (Nat.le_pow_clog (by decide) _),
    ?_, ?_, ?_, hfit, hfr, hpow⟩
  · dsimp only [mkCanonical, offEndBit]
    omega
  · dsimp only [mkCanonical, mRemEndBit]
    omega
  · dsimp only [mkCanonical, decEndBit]
    omega

/-- The three slices of `PrefixEnv.mkCanonical` are pairwise disjoint. -/
theorem mkCanonical_slicesDisjoint (w streamBase m zCap s baseOff : ℕ) :
    (mkCanonical w streamBase m zCap s baseOff).SlicesDisjoint := by
  dsimp only [mkCanonical, SlicesDisjoint, DisjointIntervals, offEndBit, mRemEndBit, decEndBit]
  omega

/-- For `PrefixEnv.mkCanonical`, `PreservesOutside` reduces to a single-interval
`PreservesBitsOutside` over `[baseOff, baseOff + prefixBitsOf m zCap s)`. -/
theorem mkCanonical_preservesBitsOutside {w streamBase m zCap s baseOff : ℕ}
    {mem mem' : ℕ → ℕ}
    (h : (mkCanonical w streamBase m zCap s baseOff).PreservesOutside mem mem') :
    PreservesBitsOutside streamBase w baseOff (baseOff + prefixBitsOf m zCap s) mem mem' := by
  intro bp len hd
  apply h bp len
  dsimp only [mkCanonical, DisjointFrom, DisjointIntervals, offEndBit, mRemEndBit, decEndBit,
    prefixBitsOf] at hd ⊢
  omega

end PrefixEnv

/-- Representation predicate asserting that `mem` holds the `off`, `mRem`, and `decTab` tables for
`(slack, mC, kC)` inside `e`. -/
structure PrefixRep (e : PrefixEnv) (slack : ℕ) (mC kC : Fin e.numLabels → ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Total packed universe size fits within `e.zCap`. -/
  totalSize_le : totalSize slack mC kC ≤ e.zCap
  /-- Every `off` entry matches `PrefixSpillover.off`. -/
  off_eq : ∀ x : Fin e.numLabels,
    readBitsAt e.streamBase (e.offPos x.val) e.offBits e.w mem = off slack mC kC x
  /-- Every `mRem` entry matches `PrefixSpillover.mRem`. -/
  mRem_eq : ∀ x : Fin e.numLabels,
    readBitsAt e.streamBase (e.mRemPos x.val) e.remBits e.w mem = mRem slack mC x
  /-- Every in-range `decTab` entry matches `PrefixSpillover.decTab`. -/
  dec_eq : ∀ z : Fin (totalSize slack mC kC),
    readBitsAt e.streamBase (e.decPos z.val) e.codeBits e.w mem = (decTab slack mC kC z).val

private theorem readBitsAt_congr_slice {base w lo hi sliceBase count width : ℕ}
    {mem mem' : ℕ → ℕ} (hpres : PreservesBitsOutside base w lo hi mem mem')
    (hdisj : DisjointIntervals lo hi sliceBase (sliceBase + count * width))
    {i : ℕ} (hi_lt : i < count) :
    readBitsAt base (sliceBase + i * width) width w mem' =
      readBitsAt base (sliceBase + i * width) width w mem := by
  have hmul : (i + 1) * width ≤ count * width := Nat.mul_le_mul_right _ hi_lt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact hpres (sliceBase + i * width) width (by
    dsimp only [DisjointIntervals] at hdisj ⊢
    omega)

/-- `PrefixRep` is preserved by any write confined to an interval disjoint from all three slices of
`e`. -/
theorem PrefixRep.congr_of_preserves {e : PrefixEnv} {slack lo hi : ℕ}
    {mC kC : Fin e.numLabels → ℕ} {mem mem' : ℕ → ℕ}
    (hrep : PrefixRep e slack mC kC mem)
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : e.DisjointFrom lo hi) :
    PrefixRep e slack mC kC mem' := by
  obtain ⟨hdo, hdm, hdd⟩ := hdisj
  refine ⟨hrep.totalSize_le, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · exact (readBitsAt_congr_slice hpres hdo x.isLt).trans (hrep.off_eq x)
  · exact (readBitsAt_congr_slice hpres hdm x.isLt).trans (hrep.mRem_eq x)
  · exact (readBitsAt_congr_slice hpres hdd (lt_of_lt_of_le z.isLt hrep.totalSize_le)).trans
      (hrep.dec_eq z)

/-- Five-word summary record `(mMax, mFix, totalSize, kStar, mStar)` of a prefix-spillover table. -/
structure PrefixSummary where
  /-- Maximum label memory length `mMax mC`. -/
  mMax : ℕ
  /-- Shared prefix cut `mMax mC - slack`. -/
  mFix : ℕ
  /-- Total packed universe size `Z = totalSize slack mC kC`. -/
  totalSize : ℕ
  /-- Output spillover universe `Spillover.spillUniv Z r`. -/
  kStar : ℕ
  /-- Output memory bit width `Spillover.memBits Z r`. -/
  mStar : ℕ
  deriving DecidableEq, Repr

/-- Faithful five-word encoding of `PrefixSummary`. -/
word_enc_structure encPrefixSummary : PrefixSummary where
  mMax : wordWords, mFix : wordWords, totalSize : wordWords, kStar : wordWords, mStar : wordWords

instance : WordEncoding PrefixSummary := ⟨5, encPrefixSummary⟩

/-- Pure `PrefixSummary` determined by `(r, slack, mC, kC)`. -/
@[expose] def PrefixSummary.ofParams {m : ℕ} (r slack : ℕ) (mC kC : Fin m → ℕ) :
    PrefixSummary :=
  let Z := Cslib.DataStructure.Succinct.PrefixSpillover.totalSize slack mC kC
  ⟨Cslib.DataStructure.Succinct.PrefixSpillover.mMax mC,
    Cslib.DataStructure.Succinct.PrefixSpillover.mMax mC - slack, Z,
    Spillover.spillUniv Z r, Spillover.memBits Z r⟩

/-! ## Read-only `encode` and `decode` -/

/-- Fourteen-word argument bundle for `encodeProg`. -/
structure EncodeArgs where
  /-- Prefix-spillover table descriptor. -/
  env : PrefixEnv
  /-- Output spillover memory bit width `Spillover.memBits Z r`. -/
  mStar : ℕ
  /-- Label index `x < env.numLabels`. -/
  label : ℕ
  /-- Input spillover `kCat < kC x`. -/
  spill : ℕ
  /-- Remainder bits `rem < 2 ^ mRem x`. -/
  rem : ℕ
  deriving DecidableEq

/-- Faithful fourteen-word encoding of `EncodeArgs`. -/
word_enc_structure encEncodeArgs : EncodeArgs where
  env : encPrefixEnv, mStar : wordWords, label : wordWords, spill : wordWords, rem : wordWords

instance : WordEncoding EncodeArgs := ⟨14, encEncodeArgs⟩

/-- Encode `(label, spill, rem)` into `(kOut, mOut)` using `off[label]` and `mRem[label]` on port
`tab` (cost `4`). -/
def encodeProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : EncodeArgs) :
    Store.Prog σ (ℕ × ℕ) := do
  let o ← readBitsRO tab
    ⟨a.env.streamBase, a.env.offBase + a.label * a.env.offBits, a.env.offBits, a.env.w⟩
  let mr ← readBitsRO tab
    ⟨a.env.streamBase, a.env.mRemBase + a.label * a.env.remBits, a.env.remBits, a.env.w⟩
  let z ← pure (o + (a.spill <<< mr) + a.rem)
  let mask ← Store.lowMaskProg a.mStar
  pure (z >>> a.mStar, z &&& mask)

/-- Exact-basis precondition for `encodeProg`. -/
@[expose] def EncodePre {ι : Type u} (tab : ι) (w : ℕ) (a : EncodeArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ totalBits,
    a.env.w = w ∧ a.env.Valid totalBits (s tab).frontier ∧
      a.label < a.env.numLabels ∧ a.mStar ≤ w ∧
      Fits w
        (readBitsAt a.env.streamBase (a.env.offPos a.label) a.env.offBits w (s tab).mem +
          (a.spill <<<
            readBitsAt a.env.streamBase (a.env.mRemPos a.label) a.env.remBits w (s tab).mem) +
          a.rem)

private theorem clientState_bind_readBitsRO {ι : Type u} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {α : Type} (w : ℕ) (t : ι) (a : BitAccess)
    (k : ℕ → Store.Prog σ α) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s ((readBitsRO (σ := σ) t a) >>= k) =
      (Store.spec σ w).clientState s
        (k (readBitsAt a.base a.bitPos a.width a.wordBits (s t).mem)) := by
  rw [StateTransitionSpec.clientState_bind, clientResult_readBitsRO, clientState_readBitsRO]

private theorem cost_bind_readBitsRO {ι : Type u} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {α : Type} (t : ι) (a : BitAccess)
    (k : ℕ → Store.Prog σ α) (s : AddressSpaceStore ι) :
    Store.cost ((readBitsRO (σ := σ) t a) >>= k) s =
      2 + Store.cost (k (readBitsAt a.base a.bitPos a.width a.wordBits (s t).mem)) s := by
  rw [← PFunctor.FreeM.bind_eq_bind, Store.cost_bind, cost_readBitsRO,
    clientResult_readBitsRO, clientState_readBitsRO]

private theorem peak_bind_readBitsRO {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} (t : ι) (a : BitAccess) (k : ℕ → Store.Prog σ α)
    (s : AddressSpaceStore ι) (q : ι)
    (hk : Store.peak (k (readBitsAt a.base a.bitPos a.width a.wordBits (s t).mem)) s q =
      (s q).frontier) :
    Store.peak ((readBitsRO (σ := σ) t a) >>= k) s q = (s q).frontier := by
  rw [← PFunctor.FreeM.bind_eq_bind, Store.peak_bind, peak_readBitsRO, clientResult_readBitsRO,
    clientState_readBitsRO, hk, Nat.max_self]

private theorem readBitsROPre_slice {w totalBits streamBase sliceBase count width idx : ℕ}
    (hwb : 0 < w) (hkw : width ≤ w) (hidx : idx < count)
    (hend : sliceBase + count * width ≤ totalBits)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    ReadBitsROPre w ⟨streamBase, sliceBase + idx * width, width, w⟩ := by
  have hmul : idx * width ≤ count * width := Nat.mul_le_mul_right _ (Nat.le_of_lt hidx)
  refine readBitsROPre_of_packed hwb hkw ?_ hpow
  dsimp only
  omega

private theorem readBitsRO_storeTriple_slice {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits streamBase sliceBase count width idx : ℕ} {s : AddressSpaceStore ι} (t : ι)
    (hwb : 0 < w) (hidx : idx < count) (hend : sliceBase + count * width ≤ totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ (s t).frontier)
    (hmem : ∀ addr < (s t).frontier, Fits w ((s t).mem addr)) :
    StoreTriple (σ := σ) w s
      (readBitsRO t ⟨streamBase, sliceBase + idx * width, width, w⟩)
      2 (StoreFootprint.only ∅) fun r s' =>
        r = readBitsAt streamBase (sliceBase + idx * width) width w (s t).mem ∧ s' = s := by
  have hmul : idx * width ≤ count * width := Nat.mul_le_mul_right _ (Nat.le_of_lt hidx)
  refine readBitsRO_storeTriple t hwb ?_ hfr hmem
  dsimp only
  omega

private theorem fits_slice_mul {w totalBits sliceBase count width idx : ℕ}
    (hidx : idx < count) (hend : sliceBase + count * width ≤ totalBits)
    (hfit : Fits w totalBits) :
    Fits w (idx * width) ∧ Fits w (sliceBase + idx * width) := by
  have hmul : idx * width ≤ count * width := Nat.mul_le_mul_right _ (Nat.le_of_lt hidx)
  have htb : totalBits < 2 ^ w := hfit
  refine ⟨?_, ?_⟩
  · change idx * width < 2 ^ w
    omega
  · change sliceBase + idx * width < 2 ^ w
    omega

private theorem memBits_le_of_lt_two_pow {Z r w : ℕ} (hZ : Z < 2 ^ w) :
    Spillover.memBits Z r ≤ w := by
  dsimp only [Spillover.memBits]
  rcases Nat.eq_zero_or_pos (Z / r) with h0 | hpos
  · rw [h0, Nat.log_zero_right]
    exact Nat.zero_le _
  · have hle : 2 ^ Nat.log 2 (Z / r) ≤ Z / r := Nat.pow_log_le_self 2 hpos.ne'
    have hdiv : Z / r ≤ Z := Nat.div_le_self Z r
    have hlt : 2 ^ Nat.log 2 (Z / r) < 2 ^ w := lt_of_le_of_lt (hle.trans hdiv) hZ
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

private theorem prefix_slice_realize_bounds {w totalBits : ℕ} {e : PrefixEnv}
    {sliceBase count width idx : ℕ} (hw_eq : e.w = w)
    (hkw : width ≤ e.w) (hidx : idx < count) (hend : sliceBase + count * width ≤ totalBits)
    (hfit : Fits e.w totalBits) (hwpos : 0 < e.w)
    (hpow : e.streamBase + packedWords totalBits 1 e.w ≤ 2 ^ e.w) :
    Fits w (idx * width) ∧ Fits w (sliceBase + idx * width) ∧
      ReadBitsROPre w ⟨e.streamBase, sliceBase + idx * width, width, e.w⟩ := by
  subst hw_eq
  have hf := fits_slice_mul hidx hend hfit
  exact ⟨hf.1, hf.2, readBitsROPre_slice hwpos hkw hidx hend hpow⟩

/-- `encodeProg` leaves the store unchanged. -/
theorem clientState_encodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : EncodeArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (encodeProg tab a) = s :=
  (clientState_bind_readBitsRO w tab _ _ s).trans (clientState_bind_readBitsRO w tab _ _ s)

/-- `encodeProg` issues exactly `4` store reads. -/
theorem cost_encodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : EncodeArgs) (s : AddressSpaceStore ι) :
    Store.cost (encodeProg (σ := σ) tab a) s = 4 :=
  (cost_bind_readBitsRO tab _ _ s).trans (congrArg (2 + ·) (cost_bind_readBitsRO tab _ _ s))

/-- `encodeProg` never raises any port's peak frontier. -/
theorem peak_encodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : EncodeArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (encodeProg (σ := σ) tab a) s q = (s q).frontier :=
  peak_bind_readBitsRO tab _ _ s q (peak_bind_readBitsRO tab _ _ s q rfl)

/-- Paired `EncodePre` and `StoreTriple` for `encodeProg` at cost `4`, matching
`PrefixSpillover.encode`. -/
theorem encodeProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits r slack : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : EncodeArgs}
    {mC kC : Fin a.env.numLabels → ℕ} {ent : Entry slack mC kC}
    (hw_eq : a.env.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : PrefixRep a.env slack mC kC (s tab).mem)
    (hmStar : a.mStar = Spillover.memBits (totalSize slack mC kC) r)
    (hlbl : a.label = ent.label.val) (hsp : a.spill = ent.spill) (hrem : a.rem = ent.rem) :
    EncodePre tab w a s ∧
      StoreTriple (σ := σ) w s (encodeProg tab a) 4 (StoreFootprint.only ∅) fun res s' =>
        let km := encode r slack mC kC ent
        res = (km.1.val, km.2.val) ∧ s' = s := by
  subst hw_eq
  let zFin := Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv slack mC kC ent
  have hZ_lt : totalSize slack mC kC < 2 ^ a.env.w :=
    lt_of_le_of_lt hrep.totalSize_le
      (lt_of_lt_of_le hv.zCap_lt_offBits
        (Nat.pow_le_pow_right (by decide) hv.offBits_le_w))
  have ho_eq : readBitsAt a.env.streamBase (a.env.offPos a.label) a.env.offBits a.env.w
      (s tab).mem = off slack mC kC ent.label := hlbl ▸ hrep.off_eq ent.label
  have hmr_eq : readBitsAt a.env.streamBase (a.env.mRemPos a.label) a.env.remBits a.env.w
      (s tab).mem = mRem slack mC ent.label := hlbl ▸ hrep.mRem_eq ent.label
  have hz_eq : readBitsAt a.env.streamBase (a.env.offPos a.label) a.env.offBits a.env.w
      (s tab).mem +
      (a.spill <<<
        readBitsAt a.env.streamBase (a.env.mRemPos a.label) a.env.remBits a.env.w (s tab).mem) +
      a.rem = zFin.val := by
    rw [ho_eq, hmr_eq, hsp, hrem, Nat.shiftLeft_eq]
    exact (Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv_apply_val slack mC kC ent).symm
  have hlbl_lt : a.label < a.env.numLabels := hlbl ▸ ent.label.isLt
  refine ⟨⟨totalBits, rfl, hv, hlbl_lt, hmStar ▸ memBits_le_of_lt_two_pow hZ_lt, ?_⟩, ?_⟩
  · change _ < 2 ^ a.env.w
    rw [hz_eq]
    exact zFin.isLt.trans hZ_lt
  · have h1 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos hlbl_lt hv.offEnd_le
      hv.frontier_le htab_mem
    have h2 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos hlbl_lt hv.mRemEnd_le
      hv.frontier_le htab_mem
    refine StoreTriple.bind_eq_only Set.Subset.rfl h1
      (StoreTriple.bind_eq_only Set.Subset.rfl h2 (StoreTriple.pure ⟨?_, rfl⟩) le_rfl) le_rfl
    dsimp only [encode, Spillover.encode, PrefixEnv.offPos, PrefixEnv.mRemPos] at hz_eq ⊢
    rw [hz_eq, ← hmStar, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private def encodeProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : EncodeArgs) :
    Store.Prog σ (ℕ × ℕ) := do
  let pOff ← pure (a.env.offBase + a.label * a.env.offBits)
  let o ← readBitsRO tab ⟨a.env.streamBase, pOff, a.env.offBits, a.env.w⟩
  let pRem ← pure (a.env.mRemBase + a.label * a.env.remBits)
  let mr ← readBitsRO tab ⟨a.env.streamBase, pRem, a.env.remBits, a.env.w⟩
  let z ← pure (o + (a.spill <<< mr) + a.rem)
  let mask ← Store.lowMaskProg a.mStar
  pure (z >>> a.mStar, z &&& mask)

/-- Zero-work exact-basis realization of `encodeProg`. -/
theorem realizes_encode {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (encodeProg tab) WordEncoding.encode WordEncoding.encode
      (EncodePre tab) (fun _ _ => 0) := by
  have hro := realizes_readBitsRO (σ := σ) tab
  have hmask := Store.Realizes.lowMask (σ := σ)
  have haux : Store.Realizes σ .exact (encodeProgAux tab) WordEncoding.encode WordEncoding.encode
      (EncodePre tab) (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hv, hlbl, hmStar, hfit⟩ := h
    all_goals try simp only [clientResult_readBitsRO, clientState_readBitsRO] at *
    all_goals
      have hb1 := prefix_slice_realize_bounds hw_eq hv.offBits_le_w hlbl hv.offEnd_le
        hv.totalBits_fits hv.w_pos hv.packed_le_pow
      have hb2 := prefix_slice_realize_bounds hw_eq hv.remBits_le_w hlbl hv.mRemEnd_le
        hv.totalBits_fits hv.w_pos hv.packed_le_pow
      have hz_lt : readBitsAt d.env.streamBase (d.env.offBase + d.label * d.env.offBits)
          d.env.offBits d.env.w (s tab).mem +
          (d.spill <<< readBitsAt d.env.streamBase (d.env.mRemBase + d.label * d.env.remBits)
            d.env.remBits d.env.w (s tab).mem) +
          d.rem < 2 ^ w := hw_eq ▸ hfit
      first
      | exact hb1.2.1 | exact hb1.2.2
      | exact hb2.2.1 | exact hb2.2.2
      | exact hmStar
      | (change _ < 2 ^ w
         exact hz_lt)
  exact haux.congr fun _ => rfl

/-- Thirteen-word argument bundle for `decodeProg`. -/
structure DecodeArgs where
  /-- Prefix-spillover table descriptor. -/
  env : PrefixEnv
  /-- Spillover memory bit width `Spillover.memBits Z r`. -/
  mStar : ℕ
  /-- Encoded spillover digit `kVal`. -/
  kVal : ℕ
  /-- Encoded memory word `mVal`. -/
  mVal : ℕ
  deriving DecidableEq

/-- Faithful thirteen-word encoding of `DecodeArgs`. -/
word_enc_structure encDecodeArgs : DecodeArgs where
  env : encPrefixEnv, mStar : wordWords, kVal : wordWords, mVal : wordWords

instance : WordEncoding DecodeArgs := ⟨13, encDecodeArgs⟩

/-- Three-word decoded `(label, spill, rem)` payload returned by `decodeProg`. -/
structure DecodedEntry where
  /-- Decoded label index `x`. -/
  label : ℕ
  /-- Decoded spillover `kCat`. -/
  spill : ℕ
  /-- Decoded remainder bits `rem`. -/
  rem : ℕ
  deriving DecidableEq, Repr

/-- Faithful three-word encoding of `DecodedEntry`. -/
word_enc_structure encDecodedEntry : DecodedEntry where
  label : wordWords, spill : wordWords, rem : wordWords

instance : WordEncoding DecodedEntry := ⟨3, encDecodedEntry⟩

/-- Decode an in-range `(kVal, mVal)` pair into `DecodedEntry` using `decTab[z]`, `off[x]`, and
`mRem[x]` on port `tab` (cost `6`). -/
def decodeProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : DecodeArgs) :
    Store.Prog σ DecodedEntry := do
  let z ← pure ((a.kVal <<< a.mStar) + a.mVal)
  let x ← readBitsRO tab
    ⟨a.env.streamBase, a.env.decBase + z * a.env.codeBits, a.env.codeBits, a.env.w⟩
  let o ← readBitsRO tab
    ⟨a.env.streamBase, a.env.offBase + x * a.env.offBits, a.env.offBits, a.env.w⟩
  let mr ← readBitsRO tab
    ⟨a.env.streamBase, a.env.mRemBase + x * a.env.remBits, a.env.remBits, a.env.w⟩
  let rel ← pure (z - o)
  let mask ← Store.lowMaskProg mr
  pure ⟨x, rel >>> mr, rel &&& mask⟩

/-- Exact-basis precondition for `decodeProg`. -/
@[expose] def DecodePre {ι : Type u} (tab : ι) (w : ℕ) (a : DecodeArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ totalBits,
    let z := (a.kVal <<< a.mStar) + a.mVal
    let x := readBitsAt a.env.streamBase (a.env.decPos z) a.env.codeBits w (s tab).mem
    let o := readBitsAt a.env.streamBase (a.env.offPos x) a.env.offBits w (s tab).mem
    let mr := readBitsAt a.env.streamBase (a.env.mRemPos x) a.env.remBits w (s tab).mem
    a.env.w = w ∧ a.env.Valid totalBits (s tab).frontier ∧
      z < a.env.zCap ∧ x < a.env.numLabels ∧ o ≤ z ∧ mr ≤ w

/-- `decodeProg` leaves the store unchanged. -/
theorem clientState_decodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : DecodeArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (decodeProg tab a) = s := by
  rw [decodeProg, pure_bind, clientState_bind_readBitsRO, clientState_bind_readBitsRO,
    clientState_bind_readBitsRO]
  rfl

/-- `decodeProg` issues exactly `6` store reads. -/
theorem cost_decodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : DecodeArgs) (s : AddressSpaceStore ι) :
    Store.cost (decodeProg (σ := σ) tab a) s = 6 := by
  rw [decodeProg, pure_bind, cost_bind_readBitsRO, cost_bind_readBitsRO, cost_bind_readBitsRO]
  rfl

/-- `decodeProg` never raises any port's peak frontier. -/
theorem peak_decodeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : DecodeArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (decodeProg (σ := σ) tab a) s q = (s q).frontier :=
  peak_bind_readBitsRO tab _ _ s q
    (peak_bind_readBitsRO tab _ _ s q (peak_bind_readBitsRO tab _ _ s q rfl))

private theorem decode_mRem_le_w {w zCap offBits slack m : ℕ} {mC kC : Fin m → ℕ}
    (ent : Entry slack mC kC) (hZ : totalSize slack mC kC ≤ zCap) (hz : zCap < 2 ^ offBits)
    (hoff : offBits ≤ w) : mRem slack mC ent.label ≤ w := by
  have hk_pos : 1 ≤ kC ent.label := Nat.succ_le_of_lt (Nat.zero_lt_of_lt ent.spill_lt)
  have hblk := Cslib.DataStructure.Succinct.PrefixSpillover.off_add_blockSize_le slack mC kC
    ent.label
  have h1 : 2 ^ mRem slack mC ent.label ≤ kC ent.label * 2 ^ mRem slack mC ent.label :=
    Nat.le_mul_of_pos_left _ hk_pos
  have h2 : totalSize slack mC kC < 2 ^ w :=
    lt_of_le_of_lt hZ (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hoff))
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (h1.trans ((Nat.le_add_left _ _).trans hblk)) h2))

/-- Paired `DecodePre` and `StoreTriple` for `decodeProg` at cost `6`, matching
`PrefixSpillover.decode?` whenever `decode? r slack mC kC km = some ent`. -/
theorem decodeProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits r slack : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : DecodeArgs}
    {mC kC : Fin a.env.numLabels → ℕ}
    {km : Fin (Spillover.spillUniv (totalSize slack mC kC) r) ×
      Fin (2 ^ Spillover.memBits (totalSize slack mC kC) r)}
    {ent : Entry slack mC kC}
    (hw_eq : a.env.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : PrefixRep a.env slack mC kC (s tab).mem)
    (hdec : decode? r slack mC kC km = some ent)
    (hmStar : a.mStar = Spillover.memBits (totalSize slack mC kC) r)
    (hk : a.kVal = km.1.val) (hm : a.mVal = km.2.val) :
    DecodePre tab w a s ∧
      StoreTriple (σ := σ) w s (decodeProg tab a) 6 (StoreFootprint.only ∅) fun res s' =>
        res = ⟨ent.label.val, ent.spill, ent.rem⟩ ∧ s' = s := by
  subst hw_eq
  let zFin := Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv slack mC kC ent
  have henc : encode r slack mC kC ent = km :=
    (Cslib.DataStructure.Succinct.PrefixSpillover.decode?_eq_some_iff r slack mC kC km ent).mp hdec
  have hz_eq : (a.kVal <<< a.mStar) + a.mVal = zFin.val := by
    rw [hk, hm, hmStar, ← henc, encode, Spillover.encode, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.div_add_mod]
  have hz_lt : zFin.val < a.env.zCap := lt_of_lt_of_le zFin.isLt hrep.totalSize_le
  have hx_eq : readBitsAt a.env.streamBase (a.env.decPos ((a.kVal <<< a.mStar) + a.mVal))
      a.env.codeBits a.env.w (s tab).mem = ent.label.val := by
    rw [hz_eq, hrep.dec_eq zFin, Cslib.DataStructure.Succinct.PrefixSpillover.decTab,
      Equiv.symm_apply_apply]
  have ho_eq : readBitsAt a.env.streamBase (a.env.offPos ent.label.val) a.env.offBits a.env.w
      (s tab).mem = off slack mC kC ent.label := hrep.off_eq ent.label
  have hmr_eq : readBitsAt a.env.streamBase (a.env.mRemPos ent.label.val) a.env.remBits a.env.w
      (s tab).mem = mRem slack mC ent.label := hrep.mRem_eq ent.label
  have hz_val : zFin.val =
      off slack mC kC ent.label + ent.spill * 2 ^ mRem slack mC ent.label + ent.rem :=
    Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv_apply_val slack mC kC ent
  refine ⟨⟨totalBits, rfl, hv, hz_eq ▸ hz_lt, hx_eq ▸ ent.label.isLt, ?_, ?_⟩, ?_⟩
  · rw [hx_eq, ho_eq, hz_eq, hz_val]
    omega
  · rw [hx_eq, hmr_eq]
    exact decode_mRem_le_w ent hrep.totalSize_le hv.zCap_lt_offBits hv.offBits_le_w
  · have h1 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos (hz_eq ▸ hz_lt) hv.decEnd_le
      hv.frontier_le htab_mem
    have h2 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos ent.label.isLt hv.offEnd_le
      hv.frontier_le htab_mem
    have h3 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos ent.label.isLt hv.mRemEnd_le
      hv.frontier_le htab_mem
    change StoreTriple a.env.w s (readBitsRO tab _ >>= _) 6 _ _
    refine StoreTriple.bind_eq_only (c₂ := 4) Set.Subset.rfl h1 ?_ le_rfl
    dsimp only [PrefixEnv.decPos] at hx_eq
    rw [hx_eq]
    refine StoreTriple.bind_eq_only Set.Subset.rfl h2
      (StoreTriple.bind_eq_only Set.Subset.rfl h3 (StoreTriple.pure ⟨?_, rfl⟩) le_rfl) le_rfl
    have hsym := Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv_symm_fields slack mC kC
      zFin
    dsimp only [PrefixEnv.offPos, PrefixEnv.mRemPos] at ho_eq hmr_eq
    rw [ho_eq, hmr_eq, hz_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hrel : (zFin.val - off slack mC kC ent.label) / 2 ^ mRem slack mC ent.label =
        ent.spill ∧
        (zFin.val - off slack mC kC ent.label) % 2 ^ mRem slack mC ent.label = ent.rem := by
      have hsub : ((Cslib.DataStructure.Succinct.PrefixSpillover.packEquiv slack mC kC).symm
          zFin) = ent := Equiv.symm_apply_apply _ ent
      have hsym' := hsym
      simp only [Cslib.DataStructure.Succinct.PrefixSpillover.decTab, hsub] at hsym'
      exact ⟨hsym'.1.symm, hsym'.2.symm⟩
    rw [hrel.1, hrel.2]

private def decodeProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : DecodeArgs) :
    Store.Prog σ DecodedEntry := do
  let z ← pure ((a.kVal <<< a.mStar) + a.mVal)
  let pDec ← pure (a.env.decBase + z * a.env.codeBits)
  let x ← readBitsRO tab ⟨a.env.streamBase, pDec, a.env.codeBits, a.env.w⟩
  let pOff ← pure (a.env.offBase + x * a.env.offBits)
  let o ← readBitsRO tab ⟨a.env.streamBase, pOff, a.env.offBits, a.env.w⟩
  let pRem ← pure (a.env.mRemBase + x * a.env.remBits)
  let mr ← readBitsRO tab ⟨a.env.streamBase, pRem, a.env.remBits, a.env.w⟩
  let rel ← pure (z - o)
  let mask ← Store.lowMaskProg mr
  pure ⟨x, rel >>> mr, rel &&& mask⟩

/-- Zero-work exact-basis realization of `decodeProg`. -/
theorem realizes_decode {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (decodeProg tab) WordEncoding.encode WordEncoding.encode
      (DecodePre tab) (fun _ _ => 0) := by
  have hro := realizes_readBitsRO (σ := σ) tab
  have hmask := Store.Realizes.lowMask (σ := σ)
  have haux : Store.Realizes σ .exact (decodeProgAux tab) WordEncoding.encode WordEncoding.encode
      (DecodePre tab) (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hv, hz, hx, ho, hmr⟩ := h
    all_goals try simp only [clientResult_readBitsRO, clientState_readBitsRO] at *
    all_goals
      have hz_lt : (d.kVal <<< d.mStar) + d.mVal < 2 ^ w :=
        hz.trans (lt_of_lt_of_le hv.zCap_lt_offBits
          (Nat.pow_le_pow_right (by decide) (hw_eq ▸ hv.offBits_le_w)))
      have hx' : readBitsAt d.env.streamBase
          (d.env.decBase + ((d.kVal <<< d.mStar) + d.mVal) * d.env.codeBits) d.env.codeBits
          d.env.w (s tab).mem < d.env.numLabels := hw_eq ▸ hx
      have hfd := prefix_slice_realize_bounds hw_eq hv.codeBits_le_w hz hv.decEnd_le
        hv.totalBits_fits hv.w_pos hv.packed_le_pow
      have hfo := prefix_slice_realize_bounds hw_eq hv.offBits_le_w hx' hv.offEnd_le
        hv.totalBits_fits hv.w_pos hv.packed_le_pow
      have hfm := prefix_slice_realize_bounds hw_eq hv.remBits_le_w hx' hv.mRemEnd_le
        hv.totalBits_fits hv.w_pos hv.packed_le_pow
      first
      | exact hfd.2.1 | exact hfd.2.2
      | exact hfo.2.1 | exact hfo.2.2
      | exact hfm.2.1 | exact hfm.2.2
      | exact hw_eq ▸ ho
      | exact hw_eq ▸ hmr
      | (change _ < 2 ^ w
         omega)
  exact haux.congr fun _ => rfl

/-! ## Mixed-radix `kPref` row layout, `spillDigit`, and `replaceSpill` -/

/-- Five-word descriptor locating one `branches`-entry `kPref` row at bit offset `prefBase`. -/
structure KPrefEnv where
  /-- Bitstream backing word width (equals CPU word width `w`). -/
  w : ℕ
  /-- Base word address of the shared bitstream. -/
  streamBase : ℕ
  /-- Number of mixed-radix coordinates `B`. -/
  branches : ℕ
  /-- Bit width of each prefix-product entry. -/
  prefBits : ℕ
  /-- Starting bit offset of the `kPref` row. -/
  prefBase : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `KPrefEnv`. -/
word_enc_structure encKPrefEnv : KPrefEnv where
  w : wordWords, streamBase : wordWords, branches : wordWords,
  prefBits : wordWords, prefBase : wordWords

instance : WordEncoding KPrefEnv := ⟨5, encKPrefEnv⟩

namespace KPrefEnv

/-- Bit offset of `kPref[i]`. -/
@[expose] def entryPos (e : KPrefEnv) (i : ℕ) : ℕ := e.prefBase + i * e.prefBits

/-- Exclusive ending bit offset of the `kPref` row. -/
@[expose] def endBit (e : KPrefEnv) : ℕ := e.prefBase + e.branches * e.prefBits

/-- Canonical `KPrefEnv` placing a `B`-entry row of size `kPrefBitsOf B maxProd` at `prefBase`. -/
@[expose] def mkCanonical (w streamBase B maxProd prefBase : ℕ) : KPrefEnv :=
  ⟨w, streamBase, B, codeBitsOf (maxProd + 1), prefBase⟩

/-- Parameter, bit-width, and address-fit validity predicate for `KPrefEnv`. -/
structure Valid (totalBits : ℕ) (e : KPrefEnv) (frontier : ℕ) : Prop where
  /-- CPU word width is positive. -/
  w_pos : 0 < e.w
  /-- Entry width is positive. -/
  prefBits_pos : 0 < e.prefBits
  /-- Each entry fits in one CPU word. -/
  prefBits_le_w : e.prefBits ≤ e.w
  /-- The row ends within `totalBits`. -/
  endBit_le : e.endBit ≤ totalBits
  /-- `totalBits` fits in one `w`-bit word. -/
  totalBits_fits : Fits e.w totalBits
  /-- The packed bitstream lies within `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier
  /-- The packed bitstream ends at or below `2 ^ w`. -/
  packed_le_pow : e.streamBase + packedWords totalBits 1 e.w ≤ 2 ^ e.w

/-- `KPrefEnv.mkCanonical` satisfies `Valid` whenever `0 < w`, `Fits w maxProd`, and the
`kPrefBitsOf B maxProd` slice fits in `totalBits`, `frontier`, and `2 ^ w`. -/
theorem mkCanonical_valid {w streamBase B maxProd prefBase totalBits frontier : ℕ}
    (hw : 0 < w) (hmp : Fits w maxProd)
    (hend : prefBase + kPrefBitsOf B maxProd ≤ totalBits)
    (hfit : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ frontier)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    (mkCanonical w streamBase B maxProd prefBase).Valid totalBits frontier := by
  have hpos : 0 < codeBitsOf (maxProd + 1) :=
    Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _))
  have h2w : 2 ≤ 2 ^ w :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hmplt : maxProd < 2 ^ w := hmp
  have hmp_le : maxProd + 1 ≤ 2 ^ w := by omega
  exact ⟨hw, hpos, Nat.clog_le_of_le_pow (max_le hmp_le h2w), hend, hfit, hfr, hpow⟩

end KPrefEnv

/-- Representation predicate asserting that `mem` holds `kPref rad i` for every `i`. -/
@[expose] def KPrefRep (e : KPrefEnv) (rad : Fin e.branches → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin e.branches,
    readBitsAt e.streamBase (e.entryPos i.val) e.prefBits e.w mem = kPref rad i

/-- `KPrefRep` is preserved by any write confined to an interval disjoint from
`[e.prefBase, e.endBit)`. -/
theorem KPrefRep.congr_of_preserves {e : KPrefEnv} {rad : Fin e.branches → ℕ}
    {lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hrep : KPrefRep e rad mem)
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : DisjointIntervals lo hi e.prefBase e.endBit) :
    KPrefRep e rad mem' :=
  fun i => (readBitsAt_congr_slice hpres hdisj i.isLt).trans (hrep i)

/-- Eight-word argument bundle for `spillDigitProg`. -/
structure SpillDigitArgs where
  /-- `kPref` row descriptor. -/
  env : KPrefEnv
  /-- Packed mixed-radix spillover code. -/
  code : ℕ
  /-- Coordinate index `i < env.branches`. -/
  idx : ℕ
  /-- Radix `rad i` at coordinate `i`. -/
  rad : ℕ
  deriving DecidableEq

/-- Faithful eight-word encoding of `SpillDigitArgs`. -/
word_enc_structure encSpillDigitArgs : SpillDigitArgs where
  env : encKPrefEnv, code : wordWords, idx : wordWords, rad : wordWords

instance : WordEncoding SpillDigitArgs := ⟨8, encSpillDigitArgs⟩

/-- Extract mixed-radix digit `spillDigit rad code idx` using `kPref[idx]` on port `tab`
(cost `2`). -/
def spillDigitProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : SpillDigitArgs) :
    Store.Prog σ ℕ := do
  let p ← readBitsRO tab
    ⟨a.env.streamBase, a.env.prefBase + a.idx * a.env.prefBits, a.env.prefBits, a.env.w⟩
  pure ((a.code / p) % a.rad)

/-- Exact-basis precondition for `spillDigitProg`. -/
@[expose] def SpillDigitPre {ι : Type u} (tab : ι) (w : ℕ) (a : SpillDigitArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ totalBits,
    a.env.w = w ∧ a.env.Valid totalBits (s tab).frontier ∧
      a.idx < a.env.branches ∧
      0 < readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits w (s tab).mem ∧
      0 < a.rad

private theorem kPref_realize_bounds {w totalBits frontier idx : ℕ} {e : KPrefEnv}
    (hw_eq : e.w = w) (hv : e.Valid totalBits frontier) (hidx : idx < e.branches) :
    Fits w (idx * e.prefBits) ∧ Fits w (e.prefBase + idx * e.prefBits) ∧
      ReadBitsROPre w ⟨e.streamBase, e.prefBase + idx * e.prefBits, e.prefBits, e.w⟩ := by
  subst hw_eq
  have hf := fits_slice_mul hidx hv.endBit_le hv.totalBits_fits
  exact ⟨hf.1, hf.2, readBitsROPre_slice hv.w_pos hv.prefBits_le_w hidx hv.endBit_le
    hv.packed_le_pow⟩

/-- `spillDigitProg` leaves the store unchanged. -/
theorem clientState_spillDigitProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : SpillDigitArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (spillDigitProg tab a) = s :=
  clientState_bind_readBitsRO w tab _ _ s

/-- `spillDigitProg` issues exactly `2` store reads. -/
theorem cost_spillDigitProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : SpillDigitArgs) (s : AddressSpaceStore ι) :
    Store.cost (spillDigitProg (σ := σ) tab a) s = 2 :=
  cost_bind_readBitsRO tab _ _ s

/-- `spillDigitProg` never raises any port's peak frontier. -/
theorem peak_spillDigitProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : SpillDigitArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (spillDigitProg (σ := σ) tab a) s q = (s q).frontier :=
  peak_bind_readBitsRO tab _ _ s q rfl

/-- Paired `SpillDigitPre` and `StoreTriple` for `spillDigitProg` at cost `2`, matching
`PrefixSpillover.spillDigit`. -/
theorem spillDigitProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : SpillDigitArgs}
    {rad : Fin a.env.branches → ℕ} {i : Fin a.env.branches}
    (hw_eq : a.env.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : KPrefRep a.env rad (s tab).mem)
    (hidx : a.idx = i.val) (hrad : a.rad = rad i)
    (hp : 0 < kPref rad i) (hr : 0 < rad i) :
    SpillDigitPre tab w a s ∧
      StoreTriple (σ := σ) w s (spillDigitProg tab a) 2 (StoreFootprint.only ∅) fun res s' =>
        res = spillDigit rad a.code i ∧ s' = s := by
  subst hw_eq
  have hp_eq : readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w
      (s tab).mem = kPref rad i := hidx ▸ hrep i
  have hidx_lt : a.idx < a.env.branches := hidx ▸ i.isLt
  refine ⟨⟨totalBits, rfl, hv, hidx_lt, hp_eq ▸ hp, hrad ▸ hr⟩, ?_⟩
  have h1 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos hidx_lt hv.endBit_le
    hv.frontier_le htab_mem
  refine StoreTriple.bind_eq_only Set.Subset.rfl h1 (StoreTriple.pure ⟨?_, rfl⟩) le_rfl
  change _ / readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem %
    a.rad = _
  rw [hp_eq, hrad]
  rfl

private def spillDigitProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : SpillDigitArgs) :
    Store.Prog σ ℕ := do
  let pPos ← pure (a.env.prefBase + a.idx * a.env.prefBits)
  let p ← readBitsRO tab ⟨a.env.streamBase, pPos, a.env.prefBits, a.env.w⟩
  pure ((a.code / p) % a.rad)

/-- Zero-work exact-basis realization of `spillDigitProg`. -/
theorem realizes_spillDigit {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (spillDigitProg tab) WordEncoding.encode WordEncoding.encode
      (SpillDigitPre tab) (fun _ _ => 0) := by
  have hro := realizes_readBitsRO (σ := σ) tab
  have haux : Store.Realizes σ .exact (spillDigitProgAux tab) WordEncoding.encode
      WordEncoding.encode (SpillDigitPre tab) (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hv, hidx, hp, hrad⟩ := h
    all_goals try simp only [clientResult_readBitsRO] at *
    all_goals
      have hb := kPref_realize_bounds hw_eq hv hidx
      first
      | exact hb.2.1 | exact hb.2.2
      | exact Nat.ne_of_gt (hw_eq ▸ hp)
      | exact Nat.ne_of_gt hrad
  exact haux.congr fun _ => rfl

/-- Ten-word argument bundle for `replaceSpillProg`. -/
structure ReplaceSpillArgs where
  /-- `kPref` row descriptor for the old radix vector. -/
  env : KPrefEnv
  /-- Packed mixed-radix spillover code. -/
  code : ℕ
  /-- Coordinate index `i < env.branches`. -/
  idx : ℕ
  /-- Old radix `rad i` at coordinate `i`. -/
  oldRad : ℕ
  /-- New radix at coordinate `i`. -/
  newRad : ℕ
  /-- New digit at coordinate `i`. -/
  newVal : ℕ
  deriving DecidableEq

/-- Faithful ten-word encoding of `ReplaceSpillArgs`. -/
word_enc_structure encReplaceSpillArgs : ReplaceSpillArgs where
  env : encKPrefEnv, code : wordWords, idx : wordWords,
  oldRad : wordWords, newRad : wordWords, newVal : wordWords

instance : WordEncoding ReplaceSpillArgs := ⟨10, encReplaceSpillArgs⟩

/-- Replace coordinate `idx`'s radix and digit via `kPref[idx]` on port `tab` (cost `2`). -/
def replaceSpillProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : ReplaceSpillArgs) :
    Store.Prog σ ℕ := do
  let p ← readBitsRO tab
    ⟨a.env.streamBase, a.env.prefBase + a.idx * a.env.prefBits, a.env.prefBits, a.env.w⟩
  let lo ← pure (a.code % p)
  let hi ← pure ((a.code / p) / a.oldRad)
  pure (lo + p * (a.newVal + a.newRad * hi))

/-- Exact-basis precondition for `replaceSpillProg`. Because `0 < p`, fitting the final result
implies every intermediate product and sum fits in `w`. -/
@[expose] def ReplaceSpillPre {ι : Type u} (tab : ι) (w : ℕ) (a : ReplaceSpillArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ totalBits,
    let p := readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits w (s tab).mem
    a.env.w = w ∧ a.env.Valid totalBits (s tab).frontier ∧
      a.idx < a.env.branches ∧ 0 < p ∧ 0 < a.oldRad ∧
      Fits w (a.code % p + p * (a.newVal + a.newRad * ((a.code / p) / a.oldRad)))

/-- `replaceSpillProg` leaves the store unchanged. -/
theorem clientState_replaceSpillProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : ReplaceSpillArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (replaceSpillProg tab a) = s :=
  clientState_bind_readBitsRO w tab _ _ s

/-- `replaceSpillProg` issues exactly `2` store reads. -/
theorem cost_replaceSpillProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : ReplaceSpillArgs) (s : AddressSpaceStore ι) :
    Store.cost (replaceSpillProg (σ := σ) tab a) s = 2 :=
  cost_bind_readBitsRO tab _ _ s

/-- `replaceSpillProg` never raises any port's peak frontier. -/
theorem peak_replaceSpillProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : ReplaceSpillArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (replaceSpillProg (σ := σ) tab a) s q = (s q).frontier :=
  peak_bind_readBitsRO tab _ _ s q rfl

/-- Paired `ReplaceSpillPre` and `StoreTriple` for `replaceSpillProg` at cost `2`, matching
`PrefixSpillover.replaceSpill`. -/
theorem replaceSpillProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : ReplaceSpillArgs}
    {rad : Fin a.env.branches → ℕ} {i : Fin a.env.branches}
    (hw_eq : a.env.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : KPrefRep a.env rad (s tab).mem)
    (hidx : a.idx = i.val) (hrad : a.oldRad = rad i)
    (hp : 0 < kPref rad i) (hr : 0 < rad i)
    (hfit : Fits w (replaceSpill rad a.code i a.newRad a.newVal)) :
    ReplaceSpillPre tab w a s ∧
      StoreTriple (σ := σ) w s (replaceSpillProg tab a) 2 (StoreFootprint.only ∅) fun res s' =>
        res = replaceSpill rad a.code i a.newRad a.newVal ∧ s' = s := by
  subst hw_eq
  have hp_eq : readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w
      (s tab).mem = kPref rad i := hidx ▸ hrep i
  have hidx_lt : a.idx < a.env.branches := hidx ▸ i.isLt
  have hfit' : Fits a.env.w (a.code %
      readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem +
      readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem *
        (a.newVal + a.newRad * ((a.code /
          readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem) /
          a.oldRad))) := by
    rw [hp_eq, hrad]
    exact hfit
  refine ⟨⟨totalBits, rfl, hv, hidx_lt, hp_eq ▸ hp, hrad ▸ hr, hfit'⟩, ?_⟩
  have h1 := readBitsRO_storeTriple_slice (σ := σ) tab hv.w_pos hidx_lt hv.endBit_le
    hv.frontier_le htab_mem
  refine StoreTriple.bind_eq_only Set.Subset.rfl h1 (StoreTriple.pure ⟨?_, rfl⟩) le_rfl
  change a.code % readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w
      (s tab).mem +
    readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem *
      (a.newVal + a.newRad * ((a.code /
        readBitsAt a.env.streamBase (a.env.entryPos a.idx) a.env.prefBits a.env.w (s tab).mem) /
        a.oldRad)) = _
  rw [hp_eq, hrad]
  rfl

private def replaceSpillProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (a : ReplaceSpillArgs) : Store.Prog σ ℕ := do
  let pPos ← pure (a.env.prefBase + a.idx * a.env.prefBits)
  let p ← readBitsRO tab ⟨a.env.streamBase, pPos, a.env.prefBits, a.env.w⟩
  let lo ← pure (a.code % p)
  let hi ← pure ((a.code / p) / a.oldRad)
  pure (lo + p * (a.newVal + a.newRad * hi))

/-- Zero-work exact-basis realization of `replaceSpillProg`. -/
theorem realizes_replaceSpill {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (replaceSpillProg tab) WordEncoding.encode WordEncoding.encode
      (ReplaceSpillPre tab) (fun _ _ => 0) := by
  have hro := realizes_readBitsRO (σ := σ) tab
  have haux : Store.Realizes σ .exact (replaceSpillProgAux tab) WordEncoding.encode
      WordEncoding.encode (ReplaceSpillPre tab) (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hv, hidx, hp, hold, hfit⟩ := h
    all_goals try simp only [clientResult_readBitsRO] at *
    all_goals
      have hb := kPref_realize_bounds hw_eq hv hidx
      have hres : d.code % readBitsAt d.env.streamBase
          (d.env.prefBase + d.idx * d.env.prefBits) d.env.prefBits d.env.w (s tab).mem +
          readBitsAt d.env.streamBase (d.env.prefBase + d.idx * d.env.prefBits) d.env.prefBits
            d.env.w (s tab).mem *
            (d.newVal + d.newRad * ((d.code /
              readBitsAt d.env.streamBase (d.env.prefBase + d.idx * d.env.prefBits)
                d.env.prefBits d.env.w (s tab).mem) / d.oldRad)) < 2 ^ w := hw_eq ▸ hfit
      have hp_pos : 0 < readBitsAt d.env.streamBase (d.env.prefBase + d.idx * d.env.prefBits)
          d.env.prefBits d.env.w (s tab).mem := hw_eq ▸ hp
      have hsum_le := Nat.le_mul_of_pos_left (d.newVal + d.newRad * ((d.code /
        readBitsAt d.env.streamBase (d.env.prefBase + d.idx * d.env.prefBits) d.env.prefBits
          d.env.w (s tab).mem) / d.oldRad)) hp_pos
      first
      | exact hb.2.1 | exact hb.2.2
      | exact Nat.ne_of_gt hp_pos
      | exact Nat.ne_of_gt hold
      | (change _ < 2 ^ w
         omega)
  exact haux.congr fun _ => rfl

/-- Non-vacuity witness at `w = 4`, `m = 2`, `zCap = 3`, `s = 1`: `prefixBitsOf 2 3 1 ≤ 9 < 2 ^ 4`
and `packedWords 9 1 4 = 5 ≤ 2 ^ 4`. -/
private example : (PrefixEnv.mkCanonical 4 0 2 3 1 0).Valid 9 5 := by
  have hob : codeBitsOf (3 + 1) ≤ 2 := Nat.clog_le_of_le_pow (by decide)
  have hrb : codeBitsOf (1 + 1) ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  have hcb : codeBitsOf 2 ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  refine PrefixEnv.mkCanonical_valid (by decide) (show 1 < 2 ^ 4 by decide) ?_
    (show 9 < 2 ^ 4 by decide) (by decide) (by decide)
  dsimp only [prefixBitsOf]
  omega

/-- Non-vacuity witness for `KPrefEnv.Valid` at `w = 3`, `B = 2`, `maxProd = 3`:
`kPrefBitsOf 2 3 = 4 < 2 ^ 3` and `packedWords 4 1 3 = 4 ≤ 2 ^ 3`. -/
private example : (KPrefEnv.mkCanonical 3 0 2 3 0).Valid 4 4 := by
  have hpb : codeBitsOf (3 + 1) ≤ 2 := Nat.clog_le_of_le_pow (by decide)
  refine KPrefEnv.mkCanonical_valid (by decide) (show 3 < 2 ^ 3 by decide) ?_
    (show 4 < 2 ^ 3 by decide) (by decide) (by decide)
  dsimp only [kPrefBitsOf]
  omega

end Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover

end
