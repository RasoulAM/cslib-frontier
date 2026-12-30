/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.RandomSwap
public import CslibFrontier.DataStructure.Succinct.WordRAM.BitTable
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore

/-!
# Word-RAM Random-Swap Layout and Read-Only Queries

This module defines the `w`-independent, bit-packed seed and floor-logarithm table layouts and the
`O(1)`-time, parameter-free, read-only `Store.Prog` queries for the random-swap transformation of
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39) on `Basis.exact`. The bit-packed layout, shared `logL` table, and Word-RAM
routines are original formalization infrastructure toward #5349 rather than the final Lemma 4.3
endpoint; deterministic `logL` building, randomized seed sampling, and split-tape execution of
`execRmwPlan` and `resizeClient` are separate (#5349).

Each `Seed wCell K` occupies `seedBitsOf wCell K = 2 * hdrBitsOf wCell + 2 * (K + 1) ^ 2` bits
starting at a configurable bit offset `seedOff` inside a shared bitstream, storing `lr` and `a` in
`hdrBitsOf wCell = Nat.clog 2 (max wCell 2)` bits each followed by `K + 1` threshold entries and
`K + 1` slot entries of `K + 1` bits each. The floor-logarithm table stores `Nat.log 2 L` for
`0 ≤ L ≤ Lm` in `logTableBitsOf Lm = (Lm + 1) * logBitsOf Lm` bits (plus `packedWords` rounding
and `2` slack words, requiring `L ≤ Lm`) at
an independent bit offset `logOff`. This shared table avoids a most-significant-bit instruction in
the Section 4 adapter tree, departing from standalone Lemma 4.3(c)'s `O(log^2 N)`-bit seed bound
when `Lm` scales with `N`. As in `CslibFrontier/DataStructure/Succinct/RandomSwap/Encoding.lean`,
the layout uses `0`-based indexing and `L_r ∈ [wCell / 64, wCell / 32]`. All lookups use
`readBitsRO` with no write capability on the table port, division by `64` uses chained
shifts by `2`, `3`, and `1`, and low-bit masks use `Store.lowMaskProg` / `Store.Realizes.lowMask`,
so every intermediate fits in `w` for all `2 ≤ wCell ≤ w` and `K + 1 ≤ w`.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.hdrBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.seedBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.logBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.logTableBitsOf`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.totalBitsOf`: `w`-independent canonical bit
  widths and slice sizes for a packed seed and `logL` table.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encSeedEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.lrOff`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.aOff`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.scaleBits`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.threshOff`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.slotOff`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.endBit`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.mkCanonical`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.Valid`: six-word seed-slice descriptor,
  encoding, field offsets, canonical constructor, and validity predicate.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedRep`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.extractSeed`: seed representation predicate and
  total computable decoder from a bitstream.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encLogEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.entryOff`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.endBit`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.mkCanonical`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogRep`: five-word `logL` table descriptor,
  encoding, offsets, canonical constructor, validity, and representation predicate.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encSwapEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapEnv.logEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapEnv.mkCanonical`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapRep`: nine-word combined descriptor pairing
  a `SeedEnv` with a (possibly shared) `logL` slice, its validity, and representation predicate.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LayoutInfo`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encLayoutInfo`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LayoutInfo.ofSeed`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapInfo`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encSwapInfo`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapInfo.ofSeed`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.PlanWords`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encPlanWords`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.PlanWords.ofRmwPlan`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.PlanWords.toRmwPlan`: register-packed output
  records with `0`/`1` natural-number flags for `isShort` and `RmwPlan.hasWord`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwPlanArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encRmwPlanArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.FastFlagArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encFastFlagArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ResizeArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encResizeArgs`: argument bundles and encodings.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readLayoutProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReadLayoutPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readScaleIdxProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReadScaleIdxPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readSwapInfoProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReadSwapInfoPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readRmwPlanProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReadRmwPlanPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastFlagProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readIsFastResizeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReadIsFastResizePre`: read-only `Store.Prog`
  queries and their `Basis.exact` preconditions.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.seedBitsOf_le`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.totalBitsOf_le`: explicit
  `O(K ^ 2 + log wCell)` and `O(K ^ 2 + log wCell + (Lm + 1) log log Lm)` bit-space bounds.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readLayoutProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_readLayout`: cost-`4` specification and
  zero-work `Store.Realizes` for `(isShort, wordLen, bitLen)`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readScaleIdxProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_readScaleIdx`: cost-`4` specification
  and zero-work `Store.Realizes` for `Seed.scaleIdx`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readSwapInfoProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_readSwapInfo`: cost-`12` specification
  and zero-work `Store.Realizes` for `(scaleIdx, slot1, slot2, isShort, wordLen, bitLen)`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readRmwPlanProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_readRmwPlan`: cost-`12` specification
  and zero-work `Store.Realizes` for all eight cases of `RandomSwap.rmwPlan`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.readIsFastResizeProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_readIsFastResize`: cost-`16`
  specification and zero-work `Store.Realizes` for `RandomSwap.isFastResize`.

## Implementation notes

Supporting validity, framing, round-trip, state-preservation, exact-cost, peak-frontier, and
pure-flag lemmas:
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.mkCanonical_valid`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.Valid.hdrBits_pos`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.threshOff_add_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.slotOff_add_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedEnv.two_hdr_lt_endBit`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SeedRep.congr_of_preserves`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.extractSeed_of_seedRep`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.extractSeed_congr_of_preserves`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.mkCanonical_valid`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.Valid.w_pos`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogEnv.entryOff_add_le`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.LogRep.congr_of_preserves`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapEnv.mkCanonical_valid`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.PlanWords.toRmwPlan_ofRmwPlan`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.clientState_readLayoutProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.cost_readLayoutProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_readLayoutProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.clientState_readScaleIdxProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.cost_readScaleIdxProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_readScaleIdxProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.clientState_readSwapInfoProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.cost_readSwapInfoProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_readSwapInfoProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.clientState_readRmwPlanProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.cost_readRmwPlanProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_readRmwPlanProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastFlagProg_eq`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_fastFlag`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.clientState_readIsFastResizeProg`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.cost_readIsFastResizeProg`, and
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_readIsFastResizeProg`.

Boolean outputs (`isShort`, `hasWord`, `isFastResize`) are encoded as single `ℕ` words in `{0, 1}`
so callers can compare directly against `0` or `1` without two-word `boolWords` padding. All
`Store.Realizes` certificates guarantee `¬ReadsWidth` and `work = 0` on `Basis.exact`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)
open Cslib.DataStructure.Succinct (RmwPlan)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed isShort wordLen bitLen rmwPlan isFastResize)

universe u

/-! ## Canonical `w`-independent bit widths and space bounds -/

/-- Bit width of each seed header field (`lr` and `a`), always at least `1`. -/
@[expose] def hdrBitsOf (wCell : ℕ) : ℕ :=
  Nat.clog 2 (max wCell 2)

/-- Total bit length of one canonically packed `Seed wCell K` (independent of CPU width `w`). -/
@[expose] def seedBitsOf (wCell K : ℕ) : ℕ :=
  2 * hdrBitsOf wCell + 2 * (K + 1) ^ 2

/-- Bit width of each `Nat.log 2 L` entry for `0 ≤ L ≤ Lm`, always at least `1`. -/
@[expose] def logBitsOf (Lm : ℕ) : ℕ :=
  Nat.clog 2 (max (Nat.log 2 Lm + 1) 2)

/-- Total bit length of a canonical `(Lm + 1)`-entry `logL` table (independent of CPU width `w`). -/
@[expose] def logTableBitsOf (Lm : ℕ) : ℕ :=
  (Lm + 1) * logBitsOf Lm

/-- Combined bit length of one canonical seed slice and one canonical `logL` table. -/
@[expose] def totalBitsOf (wCell K Lm : ℕ) : ℕ :=
  seedBitsOf wCell K + logTableBitsOf Lm

/-- Explicit `O(K ^ 2 + log wCell)` upper bound on `seedBitsOf wCell K`. -/
theorem seedBitsOf_le (wCell K : ℕ) :
    seedBitsOf wCell K ≤ 6 * K ^ 2 + 2 * Nat.log 2 wCell + 4 := by
  have hh := Cslib.ForMathlib.Nat.clog_two_max_two_le wCell
  have hK2 : (K + 1) ^ 2 = K * K + 2 * K + 1 := by ring
  have hK : K ≤ K * K := Nat.le_mul_self K
  dsimp only [seedBitsOf, hdrBitsOf]
  rw [hK2, Nat.pow_two]
  omega

/-- Explicit upper bound on `totalBitsOf wCell K Lm`. -/
theorem totalBitsOf_le (wCell K Lm : ℕ) :
    totalBitsOf wCell K Lm ≤
      6 * K ^ 2 + 2 * Nat.log 2 wCell + 4 +
        (Lm + 1) * (Nat.log 2 (Nat.log 2 Lm + 1) + 1) := by
  have hs := seedBitsOf_le wCell K
  have hl := Nat.mul_le_mul_left (Lm + 1)
    (Cslib.ForMathlib.Nat.clog_two_max_two_le (Nat.log 2 Lm + 1))
  dsimp only [totalBitsOf, logTableBitsOf, logBitsOf]
  omega

/-! ## Packed seed, `logL`, and combined layout descriptors -/

/-- Six-word descriptor locating one packed `Seed wCell maxScale` at bit offset `seedOff` inside a
bitstream rooted at word address `streamBase`. -/
structure SeedEnv where
  /-- Bitstream backing word width (equals CPU word width `w`). -/
  w : ℕ
  /-- Base word address of the shared bitstream. -/
  streamBase : ℕ
  /-- Random-swap cell bit width `wCell`. -/
  wCell : ℕ
  /-- Maximum scale index `K`. -/
  maxScale : ℕ
  /-- Bit width of each of the two header fields `lr` and `a`. -/
  hdrBits : ℕ
  /-- Starting bit offset of the packed seed slice. -/
  seedOff : ℕ
  deriving DecidableEq

/-- Faithful six-word encoding of `SeedEnv`. -/
word_enc_structure encSeedEnv : SeedEnv where
  w : wordWords, streamBase : wordWords, wCell : wordWords,
  maxScale : wordWords, hdrBits : wordWords, seedOff : wordWords

instance : WordEncoding SeedEnv := ⟨6, encSeedEnv⟩

namespace SeedEnv

/-- Bit offset of the `lr` header field. -/
@[expose] def lrOff (e : SeedEnv) : ℕ := e.seedOff

/-- Bit offset of the `a` header field. -/
@[expose] def aOff (e : SeedEnv) : ℕ := e.seedOff + e.hdrBits

/-- Bit width `K + 1` of each `thresh i` and `slot i` entry. -/
@[expose] def scaleBits (e : SeedEnv) : ℕ := e.maxScale + 1

/-- Bit offset of `thresh i` for `i ≤ e.maxScale`. -/
@[expose] def threshOff (e : SeedEnv) (i : ℕ) : ℕ :=
  e.seedOff + 2 * e.hdrBits + i * (e.maxScale + 1)

/-- Bit offset of `slot i` for `i ≤ e.maxScale`. -/
@[expose] def slotOff (e : SeedEnv) (i : ℕ) : ℕ :=
  e.seedOff + 2 * e.hdrBits + (e.maxScale + 1 + i) * (e.maxScale + 1)

/-- Exclusive ending bit offset of the packed seed slice. -/
@[expose] def endBit (e : SeedEnv) : ℕ :=
  e.seedOff + 2 * e.hdrBits + 2 * (e.maxScale + 1) * (e.maxScale + 1)

/-- Canonical `SeedEnv` placing a seed of size `seedBitsOf wCell K` at `seedOff`. -/
@[expose] def mkCanonical (w streamBase wCell K seedOff : ℕ) : SeedEnv :=
  ⟨w, streamBase, wCell, K, hdrBitsOf wCell, seedOff⟩

/-- Parameter, bit-width, and address-fit validity predicate for `SeedEnv` inside a `totalBits`-bit
bitstream on a port or memory of frontier `frontier`. -/
structure Valid (totalBits : ℕ) (e : SeedEnv) (frontier : ℕ) : Prop where
  /-- Cell width is at least `2` (so `wCell - 2` does not underflow and `2 ≤ w`). -/
  two_le_wCell : 2 ≤ e.wCell
  /-- Cell width fits in one CPU word. -/
  wCell_le_w : e.wCell ≤ e.w
  /-- Every scale bound `L_i < 2 ^ (K + 1)` and `(K + 1)`-bit field fits in one CPU word. -/
  scale_le_w : e.maxScale + 1 ≤ e.w
  /-- Both `lr < wCell` and `a < wCell - 1` fit in `hdrBits` bits. -/
  wCell_le_hdrBits : e.wCell ≤ 2 ^ e.hdrBits
  /-- Each header field fits in one CPU word. -/
  hdrBits_le_w : e.hdrBits ≤ e.w
  /-- The packed seed slice ends within `totalBits`. -/
  endBit_le : e.endBit ≤ totalBits
  /-- `totalBits` fits in one `w`-bit word. -/
  totalBits_fits : Fits e.w totalBits
  /-- The packed bitstream lies within `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier
  /-- The packed bitstream ends at or below `2 ^ w`. -/
  packed_le_pow : e.streamBase + packedWords totalBits 1 e.w ≤ 2 ^ e.w

/-- Every valid `SeedEnv` has strictly positive `hdrBits`. -/
theorem Valid.hdrBits_pos {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) : 0 < e.hdrBits := by
  by_contra h
  have h0 : e.hdrBits = 0 := by omega
  have hle := hv.wCell_le_hdrBits
  have h2 := hv.two_le_wCell
  rw [h0, Nat.pow_zero] at hle
  omega

/-- `SeedEnv.mkCanonical` satisfies `Valid` whenever `2 ≤ wCell ≤ w`, `K + 1 ≤ w`, and the
`seedBitsOf wCell K` slice fits in `totalBits`, `frontier`, and `2 ^ w`. -/
theorem mkCanonical_valid {w streamBase wCell K seedOff totalBits frontier : ℕ}
    (hw2 : 2 ≤ wCell) (hwc : wCell ≤ w) (hK : K + 1 ≤ w)
    (hend : seedOff + seedBitsOf wCell K ≤ totalBits)
    (hfit : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ frontier)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    (mkCanonical w streamBase wCell K seedOff).Valid totalBits frontier := by
  refine ⟨hw2, hwc, hK, ?_, ?_, ?_, hfit, hfr, hpow⟩
  · exact (le_max_left wCell 2).trans (Nat.le_pow_clog (by decide) _)
  · apply Nat.clog_le_of_le_pow
    exact max_le (hwc.trans Nat.lt_two_pow_self.le)
      ((hw2.trans hwc).trans Nat.lt_two_pow_self.le)
  · dsimp only [mkCanonical, endBit, seedBitsOf] at hend ⊢
    rw [Nat.pow_two, ← Nat.mul_assoc] at hend
    omega

end SeedEnv

/-- Representation predicate asserting that `mem` holds `sd` at the fields of `e`. -/
structure SeedRep (e : SeedEnv) (sd : Seed e.wCell e.maxScale) (mem : ℕ → ℕ) : Prop where
  /-- Stored `lr` offset matches `sd.lr.val`. -/
  lr_eq : readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem = sd.lr.val
  /-- Stored `a` cutoff matches `sd.a.val`. -/
  a_eq : readBitsAt e.streamBase e.aOff e.hdrBits e.w mem = sd.a.val
  /-- Stored `thresh i` matches `(sd.thresh i).val` for every scale `i`. -/
  thresh_eq : ∀ i : Fin (e.maxScale + 1),
    readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem = (sd.thresh i).val
  /-- Stored `slot i` matches `(sd.slot i).val` for every scale `i`. -/
  slot_eq : ∀ i : Fin (e.maxScale + 1),
    readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem = (sd.slot i).val

/-- Total computable decoder extracting a `Seed e.wCell e.maxScale` from `mem` by reducing each
field modulo its range. -/
@[expose] def extractSeed (e : SeedEnv) (mem : ℕ → ℕ) : Seed e.wCell e.maxScale :=
  let lrRaw := readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem
  let aRaw := readBitsAt e.streamBase e.aOff e.hdrBits e.w mem
  let th : (i : Fin (e.maxScale + 1)) → Fin (2 ^ i.val) := fun i =>
    ⟨readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem % 2 ^ i.val,
      Nat.mod_lt _ (Nat.two_pow_pos i.val)⟩
  { lr := ⟨lrRaw % (e.wCell / 32 - e.wCell / 64 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    a := ⟨aRaw % max (e.wCell - 1) 1,
      Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩
    thresh := th
    slot := fun i =>
      ⟨readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem %
          (2 ^ i.val + (th i).val),
        Nat.mod_lt _ (Nat.add_pos_left (Nat.two_pow_pos i.val) _)⟩ }

/-- Every threshold field `(e.threshOff i, e.scaleBits)` ends within `e.endBit`. -/
theorem SeedEnv.threshOff_add_le (e : SeedEnv) {i : ℕ} (hi : i ≤ e.maxScale) :
    e.threshOff i + e.scaleBits ≤ e.endBit := by
  dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits, SeedEnv.endBit]
  have h1 : (i + 1) * (e.maxScale + 1) ≤ (e.maxScale + 1) * (e.maxScale + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)
  have h2 : (e.maxScale + 1) * (e.maxScale + 1) ≤ 2 * (e.maxScale + 1) * (e.maxScale + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Every slot field `(e.slotOff i, e.scaleBits)` ends within `e.endBit`. -/
theorem SeedEnv.slotOff_add_le (e : SeedEnv) {i : ℕ} (hi : i ≤ e.maxScale) :
    e.slotOff i + e.scaleBits ≤ e.endBit := by
  dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits, SeedEnv.endBit]
  have hi' : e.maxScale + 1 + i + 1 ≤ 2 * (e.maxScale + 1) := by omega
  have h1 : (e.maxScale + 1 + i + 1) * (e.maxScale + 1) ≤
      2 * (e.maxScale + 1) * (e.maxScale + 1) :=
    Nat.mul_le_mul_right _ hi'
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem preserves_seed_fields {e : SeedEnv} {lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : e.endBit ≤ lo ∨ hi ≤ e.seedOff) :
    readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem' =
      readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem ∧
    readBitsAt e.streamBase e.aOff e.hdrBits e.w mem' =
      readBitsAt e.streamBase e.aOff e.hdrBits e.w mem ∧
    (∀ i : Fin (e.maxScale + 1),
      readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem' =
        readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem) ∧
    (∀ i : Fin (e.maxScale + 1),
      readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem' =
        readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem) := by
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · refine hpres e.lrOff e.hdrBits ?_
    dsimp only [SeedEnv.lrOff, SeedEnv.endBit] at hdisj ⊢
    omega
  · refine hpres e.aOff e.hdrBits ?_
    dsimp only [SeedEnv.aOff, SeedEnv.endBit] at hdisj ⊢
    omega
  · have hle := e.threshOff_add_le (Nat.le_of_lt_succ i.isLt)
    refine hpres (e.threshOff i.val) e.scaleBits ?_
    dsimp only [SeedEnv.threshOff] at hle ⊢
    omega
  · have hle := e.slotOff_add_le (Nat.le_of_lt_succ i.isLt)
    refine hpres (e.slotOff i.val) e.scaleBits ?_
    dsimp only [SeedEnv.slotOff] at hle ⊢
    omega

/-- `SeedRep` is preserved by any write confined to a bit interval disjoint from
`[e.seedOff, e.endBit)`. -/
theorem SeedRep.congr_of_preserves {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hrep : SeedRep e sd mem)
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : e.endBit ≤ lo ∨ hi ≤ e.seedOff) :
    SeedRep e sd mem' := by
  obtain ⟨hlr, ha, hth, hsl⟩ := preserves_seed_fields hpres hdisj
  exact ⟨hlr.trans hrep.lr_eq, ha.trans hrep.a_eq,
    fun i => (hth i).trans (hrep.thresh_eq i), fun i => (hsl i).trans (hrep.slot_eq i)⟩

/-- `extractSeed` recovers `sd` whenever `SeedRep e sd mem` holds. -/
theorem extractSeed_of_seedRep {e : SeedEnv} {sd : Seed e.wCell e.maxScale} {mem : ℕ → ℕ}
    (hrep : SeedRep e sd mem) : extractSeed e mem = sd := by
  rcases sd with ⟨lr, a, thresh, slot⟩
  have hth : (fun i : Fin (e.maxScale + 1) =>
      (⟨readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem % 2 ^ i.val,
        Nat.mod_lt _ (Nat.two_pow_pos i.val)⟩ : Fin (2 ^ i.val))) = thresh := by
    funext i
    exact Fin.ext (by
      rw [hrep.thresh_eq i]
      exact Nat.mod_eq_of_lt (thresh i).isLt)
  have hslot : ∀ (t : (i : Fin (e.maxScale + 1)) → Fin (2 ^ i.val)), t = thresh →
      (⟨⟨readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem %
            (e.wCell / 32 - e.wCell / 64 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
        ⟨readBitsAt e.streamBase e.aOff e.hdrBits e.w mem % max (e.wCell - 1) 1,
            Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩,
        t,
        fun i => ⟨readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem %
            (2 ^ i.val + (t i).val),
          Nat.mod_lt _ (Nat.add_pos_left (Nat.two_pow_pos i.val) _)⟩⟩ :
        Seed e.wCell e.maxScale) = ⟨lr, a, thresh, slot⟩ := by
    intro t ht
    subst ht
    congr 1
    · exact Fin.ext (by
        rw [hrep.lr_eq]
        exact Nat.mod_eq_of_lt lr.isLt)
    · exact Fin.ext (by
        rw [hrep.a_eq]
        exact Nat.mod_eq_of_lt a.isLt)
    · funext i
      exact Fin.ext (by
        rw [hrep.slot_eq i]
        exact Nat.mod_eq_of_lt (slot i).isLt)
  exact hslot _ hth

/-- `extractSeed` is invariant under writes confined to a bit interval disjoint from
`[e.seedOff, e.endBit)`. -/
theorem extractSeed_congr_of_preserves {e : SeedEnv} {lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : e.endBit ≤ lo ∨ hi ≤ e.seedOff) :
    extractSeed e mem' = extractSeed e mem := by
  obtain ⟨hlr, ha, hth, hsl⟩ := preserves_seed_fields hpres hdisj
  have hth_eq : (fun i : Fin (e.maxScale + 1) =>
      (⟨readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem' % 2 ^ i.val,
        Nat.mod_lt _ (Nat.two_pow_pos i.val)⟩ : Fin (2 ^ i.val))) =
      fun i : Fin (e.maxScale + 1) =>
        ⟨readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem % 2 ^ i.val,
          Nat.mod_lt _ (Nat.two_pow_pos i.val)⟩ := by
    funext i
    exact Fin.ext (by
      dsimp only
      rw [hth i])
  have hgen : ∀ (t : (i : Fin (e.maxScale + 1)) → Fin (2 ^ i.val)),
      t = (fun i => ⟨readBitsAt e.streamBase (e.threshOff i.val) e.scaleBits e.w mem % 2 ^ i.val,
        Nat.mod_lt _ (Nat.two_pow_pos i.val)⟩) →
      ({ lr := ⟨readBitsAt e.streamBase e.lrOff e.hdrBits e.w mem' %
            (e.wCell / 32 - e.wCell / 64 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
         a := ⟨readBitsAt e.streamBase e.aOff e.hdrBits e.w mem' % max (e.wCell - 1) 1,
            Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩
         thresh := t
         slot := fun i => ⟨readBitsAt e.streamBase (e.slotOff i.val) e.scaleBits e.w mem' %
            (2 ^ i.val + (t i).val),
          Nat.mod_lt _ (Nat.add_pos_left (Nat.two_pow_pos i.val) _)⟩ } :
        Seed e.wCell e.maxScale) = extractSeed e mem := by
    intro t ht
    subst ht
    dsimp only [extractSeed]
    congr 1
    · exact Fin.ext (by
        dsimp only
        rw [hlr])
    · exact Fin.ext (by
        dsimp only
        rw [ha])
    · funext i
      exact Fin.ext (by
        dsimp only
        rw [hsl i])
  exact hgen _ hth_eq

/-- Five-word descriptor locating a `(maxLen + 1)`-entry `Nat.log 2` lookup table at bit offset
`logOff`. -/
structure LogEnv where
  /-- Bitstream backing word width (equals CPU word width `w`). -/
  w : ℕ
  /-- Base word address of the shared bitstream. -/
  streamBase : ℕ
  /-- Maximum supported complete-word count `Lm`. -/
  maxLen : ℕ
  /-- Bit width of each `Nat.log 2 L` entry. -/
  logBits : ℕ
  /-- Starting bit offset of the `logL` table. -/
  logOff : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `LogEnv`. -/
word_enc_structure encLogEnv : LogEnv where
  w : wordWords, streamBase : wordWords, maxLen : wordWords,
  logBits : wordWords, logOff : wordWords

instance : WordEncoding LogEnv := ⟨5, encLogEnv⟩

namespace LogEnv

/-- Bit offset of entry `L` in the `logL` table. -/
@[expose] def entryOff (e : LogEnv) (L : ℕ) : ℕ := e.logOff + L * e.logBits

/-- Exclusive ending bit offset of the `logL` table. -/
@[expose] def endBit (e : LogEnv) : ℕ := e.logOff + (e.maxLen + 1) * e.logBits

/-- Canonical `LogEnv` placing a `(Lm + 1)`-entry table of size `logTableBitsOf Lm` at `logOff`. -/
@[expose] def mkCanonical (w streamBase Lm logOff : ℕ) : LogEnv :=
  ⟨w, streamBase, Lm, logBitsOf Lm, logOff⟩

/-- Parameter, bit-width, and address-fit validity predicate for `LogEnv`. -/
structure Valid (totalBits : ℕ) (e : LogEnv) (frontier : ℕ) : Prop where
  /-- Entry width is positive, so every entry starts strictly below `endBit`. -/
  logBits_pos : 0 < e.logBits
  /-- Every value `Nat.log 2 L` for `L ≤ maxLen` fits in `logBits` bits. -/
  log_lt_logBits : Nat.log 2 e.maxLen < 2 ^ e.logBits
  /-- Each entry fits in one CPU word. -/
  logBits_le_w : e.logBits ≤ e.w
  /-- The table ends within `totalBits`. -/
  endBit_le : e.endBit ≤ totalBits
  /-- `totalBits` fits in one `w`-bit word. -/
  totalBits_fits : Fits e.w totalBits
  /-- The packed bitstream lies within `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier
  /-- The packed bitstream ends at or below `2 ^ w`. -/
  packed_le_pow : e.streamBase + packedWords totalBits 1 e.w ≤ 2 ^ e.w

/-- Every valid `LogEnv` has strictly positive CPU word width `e.w`. -/
theorem Valid.w_pos {totalBits frontier : ℕ} {e : LogEnv} (hv : e.Valid totalBits frontier) :
    0 < e.w :=
  lt_of_lt_of_le hv.logBits_pos hv.logBits_le_w

/-- `LogEnv.mkCanonical` satisfies `Valid` whenever the `logTableBitsOf Lm` slice fits in
`totalBits`, `frontier`, and `2 ^ w`. -/
theorem mkCanonical_valid {w streamBase Lm logOff totalBits frontier : ℕ}
    (hend : logOff + logTableBitsOf Lm ≤ totalBits)
    (hfit : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ frontier)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    (mkCanonical w streamBase Lm logOff).Valid totalBits frontier := by
  have hpos : 0 < logBitsOf Lm :=
    Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _))
  have hlt : totalBits < 2 ^ w := hfit
  have htb : 0 < totalBits := by
    have hmul : 0 < (Lm + 1) * logBitsOf Lm := Nat.mul_pos (Nat.succ_pos _) hpos
    dsimp only [logTableBitsOf] at hend
    omega
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, Nat.pow_zero] at hlt
    omega
  refine ⟨hpos, ?_, ?_, hend, hfit, hfr, hpow⟩
  · exact Nat.lt_of_succ_le ((le_max_left _ 2).trans (Nat.le_pow_clog (by decide) _))
  · apply Nat.clog_le_of_le_pow
    apply max_le
    · have h1 : Nat.log 2 Lm ≤ Lm := Nat.log_le_self 2 Lm
      have h2 : Lm + 1 ≤ (Lm + 1) * logBitsOf Lm := Nat.le_mul_of_pos_right _ hpos
      dsimp only [logTableBitsOf] at hend
      change Nat.log 2 Lm + 1 ≤ 2 ^ w
      omega
    · exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)

end LogEnv

/-- Representation predicate asserting that `mem` holds `Nat.log 2 L` at every `L ≤ e.maxLen`. -/
@[expose] def LogRep (e : LogEnv) (mem : ℕ → ℕ) : Prop :=
  ∀ L ≤ e.maxLen, readBitsAt e.streamBase (e.entryOff L) e.logBits e.w mem = Nat.log 2 L

/-- `LogRep` is preserved by any write confined to a bit interval disjoint from
`[e.logOff, e.endBit)`. -/
theorem LogRep.congr_of_preserves {e : LogEnv} {lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hrep : LogRep e mem)
    (hpres : PreservesBitsOutside e.streamBase e.w lo hi mem mem')
    (hdisj : e.endBit ≤ lo ∨ hi ≤ e.logOff) :
    LogRep e mem' := by
  intro L hL
  have hmul : (L + 1) * e.logBits ≤ (e.maxLen + 1) * e.logBits :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hL 1)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [hpres (e.entryOff L) e.logBits (by
    dsimp only [LogEnv.entryOff, LogEnv.endBit] at hdisj ⊢
    omega)]
  exact hrep L hL

/-- Nine-word descriptor pairing a `SeedEnv` with a (possibly shared) `logL` slice in the same
bitstream. -/
structure SwapEnv where
  /-- Packed seed descriptor. -/
  seed : SeedEnv
  /-- Maximum complete-word count `Lm` covered by the `logL` slice. -/
  maxLen : ℕ
  /-- Bit width of each `logL` entry. -/
  logBits : ℕ
  /-- Starting bit offset of the `logL` slice. -/
  logOff : ℕ
  deriving DecidableEq

/-- Faithful nine-word encoding of `SwapEnv`. -/
word_enc_structure encSwapEnv : SwapEnv where
  seed : encSeedEnv, maxLen : wordWords, logBits : wordWords, logOff : wordWords

instance : WordEncoding SwapEnv := ⟨9, encSwapEnv⟩

namespace SwapEnv

/-- Project the embedded `LogEnv` sharing `seed.w` and `seed.streamBase`. -/
@[expose] def logEnv (e : SwapEnv) : LogEnv :=
  ⟨e.seed.w, e.seed.streamBase, e.maxLen, e.logBits, e.logOff⟩

/-- Canonical contiguous `SwapEnv` placing the seed at `baseOff` and `logL` immediately after it. -/
@[expose] def mkCanonical (w streamBase wCell K Lm baseOff : ℕ) : SwapEnv :=
  ⟨SeedEnv.mkCanonical w streamBase wCell K baseOff, Lm, logBitsOf Lm,
    baseOff + seedBitsOf wCell K⟩

/-- Combined validity of the seed slice and `logL` slice inside a shared `totalBits`-bit
bitstream. -/
@[expose] def Valid (totalBits : ℕ) (e : SwapEnv) (frontier : ℕ) : Prop :=
  e.seed.Valid totalBits frontier ∧ e.logEnv.Valid totalBits frontier

/-- `SwapEnv.mkCanonical` satisfies `Valid` whenever `2 ≤ wCell ≤ w`, `K + 1 ≤ w`, and the
`totalBitsOf wCell K Lm` slice fits in `totalBits`, `frontier`, and `2 ^ w`. -/
theorem mkCanonical_valid {w streamBase wCell K Lm baseOff totalBits frontier : ℕ}
    (hw2 : 2 ≤ wCell) (hwc : wCell ≤ w) (hK : K + 1 ≤ w)
    (hend : baseOff + totalBitsOf wCell K Lm ≤ totalBits)
    (hfit : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ frontier)
    (hpow : streamBase + packedWords totalBits 1 w ≤ 2 ^ w) :
    (mkCanonical w streamBase wCell K Lm baseOff).Valid totalBits frontier := by
  dsimp only [totalBitsOf] at hend
  have h1 : baseOff + seedBitsOf wCell K ≤ totalBits := by omega
  have h2 : baseOff + seedBitsOf wCell K + logTableBitsOf Lm ≤ totalBits := by omega
  exact ⟨SeedEnv.mkCanonical_valid hw2 hwc hK h1 hfit hfr hpow,
    LogEnv.mkCanonical_valid h2 hfit hfr hpow⟩

end SwapEnv

/-- Combined representation predicate for a `SwapEnv` storing seed `sd` and the `logL` table. -/
@[expose] def SwapRep (e : SwapEnv) (sd : Seed e.seed.wCell e.seed.maxScale)
    (mem : ℕ → ℕ) : Prop :=
  SeedRep e.seed sd mem ∧ LogRep e.logEnv mem

/-! ## Register-packed output records and argument bundles -/

/-- Three-word tape-layout summary `(shortFlag, wordLen, bitLen)` with `shortFlag ∈ {0, 1}`. -/
structure LayoutInfo where
  /-- `1` in the short-tail regime, `0` otherwise. -/
  shortFlag : ℕ
  /-- Word-tape length `L_word`. -/
  wordLen : ℕ
  /-- Extra-bit tape length `L_bit`. -/
  bitLen : ℕ
  deriving DecidableEq, Repr

/-- Faithful three-word encoding of `LayoutInfo`. -/
word_enc_structure encLayoutInfo : LayoutInfo where
  shortFlag : wordWords, wordLen : wordWords, bitLen : wordWords

instance : WordEncoding LayoutInfo := ⟨3, encLayoutInfo⟩

/-- Pure `LayoutInfo` determined by `wCell`, `sd`, and bit length `M`. -/
@[expose] def LayoutInfo.ofSeed (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) : LayoutInfo :=
  ⟨(isShort wCell sd M).toNat, Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M,
    Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M⟩

/-- Six-word bundle holding all random-swap parameters at bit length `M`. -/
structure SwapInfo where
  /-- Active scale index `(sd.scaleIdx (M / wCell)).val`. -/
  scale : ℕ
  /-- Primary swap slot `sd.slot1 (M / wCell)`. -/
  slot1 : ℕ
  /-- Secondary swap slot `sd.slot2 (M / wCell)`. -/
  slot2 : ℕ
  /-- `1` in the short-tail regime, `0` otherwise. -/
  shortFlag : ℕ
  /-- Word-tape length `L_word`. -/
  wordLen : ℕ
  /-- Extra-bit tape length `L_bit`. -/
  bitLen : ℕ
  deriving DecidableEq, Repr

/-- Faithful six-word encoding of `SwapInfo`. -/
word_enc_structure encSwapInfo : SwapInfo where
  scale : wordWords, slot1 : wordWords, slot2 : wordWords,
  shortFlag : wordWords, wordLen : wordWords, bitLen : wordWords

instance : WordEncoding SwapInfo := ⟨6, encSwapInfo⟩

/-- Pure `SwapInfo` determined by `wCell`, `sd`, and bit length `M`. -/
@[expose] def SwapInfo.ofSeed (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) : SwapInfo :=
  ⟨(sd.scaleIdx (M / wCell)).val, sd.slot1 (M / wCell), sd.slot2 (M / wCell),
    (isShort wCell sd M).toNat, Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M,
    Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M⟩

/-- Five-word register representation of `RmwPlan` with `hasWord` stored as a `0`/`1` word. -/
structure PlanWords where
  /-- `1` when the plan accesses the word tape, `0` otherwise. -/
  hasWord : ℕ
  /-- Word-tape index accessed when `hasWord = 1`. -/
  wIdx : ℕ
  /-- Bitmask selecting the logical-slot bits stored in word `wIdx`. -/
  wMask : ℕ
  /-- Starting bit-tape index for the low `bLen` bits. -/
  bOff : ℕ
  /-- Number of consecutive low bits stored on the bit tape. -/
  bLen : ℕ
  deriving DecidableEq, Repr

/-- Faithful five-word encoding of `PlanWords`. -/
word_enc_structure encPlanWords : PlanWords where
  hasWord : wordWords, wIdx : wordWords, wMask : wordWords, bOff : wordWords, bLen : wordWords

instance : WordEncoding PlanWords := ⟨5, encPlanWords⟩

namespace PlanWords

/-- Convert an `RmwPlan` into its five-word register form. -/
@[expose] def ofRmwPlan (pl : RmwPlan) : PlanWords :=
  ⟨pl.hasWord.toNat, pl.wIdx, pl.wMask, pl.bOff, pl.bLen⟩

/-- Convert a `PlanWords` record back into an `RmwPlan`. -/
@[expose] def toRmwPlan (pw : PlanWords) : RmwPlan :=
  ⟨decide (pw.hasWord ≠ 0), pw.wIdx, pw.wMask, pw.bOff, pw.bLen⟩

/-- `toRmwPlan` is a left inverse of `ofRmwPlan`. -/
theorem toRmwPlan_ofRmwPlan (pl : RmwPlan) : (ofRmwPlan pl).toRmwPlan = pl := by
  rcases pl with ⟨_ | _, wi, wm, bo, bl⟩ <;> rfl

end PlanWords

/-- Eleven-word argument bundle for `readRmwPlanProg`. -/
structure RmwPlanArgs where
  /-- Combined seed and `logL` table descriptor. -/
  env : SwapEnv
  /-- Current logical bit length `M`. -/
  bitLen : ℕ
  /-- Logical slot index `idx`. -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful eleven-word encoding of `RmwPlanArgs`. -/
word_enc_structure encRmwPlanArgs : RmwPlanArgs where
  env : encSwapEnv, bitLen : wordWords, idx : wordWords

instance : WordEncoding RmwPlanArgs := ⟨11, encRmwPlanArgs⟩

/-- Seven-word argument bundle for the pure `fastFlagProg` test. -/
structure FastFlagArgs where
  /-- Cell bit width `wCell`. -/
  wCell : ℕ
  /-- Pre-resize bit length `M`. -/
  oldLen : ℕ
  /-- Post-resize bit length `M'`. -/
  newLen : ℕ
  /-- Pre-resize scale index. -/
  oldScale : ℕ
  /-- Post-resize scale index. -/
  newScale : ℕ
  /-- Pre-resize short-tail flag (`0` or `1`). -/
  oldShort : ℕ
  /-- Post-resize short-tail flag (`0` or `1`). -/
  newShort : ℕ
  deriving DecidableEq

/-- Faithful seven-word encoding of `FastFlagArgs`. -/
word_enc_structure encFastFlagArgs : FastFlagArgs where
  wCell : wordWords, oldLen : wordWords, newLen : wordWords,
  oldScale : wordWords, newScale : wordWords, oldShort : wordWords, newShort : wordWords

instance : WordEncoding FastFlagArgs := ⟨7, encFastFlagArgs⟩

/-- Eleven-word argument bundle for `readIsFastResizeProg` and standalone resize. -/
structure ResizeArgs where
  /-- Combined seed and `logL` table descriptor. -/
  env : SwapEnv
  /-- Pre-resize logical bit length `M`. -/
  oldLen : ℕ
  /-- Post-resize logical bit length `M'`. -/
  newLen : ℕ
  deriving DecidableEq

/-- Faithful eleven-word encoding of `ResizeArgs`. -/
word_enc_structure encResizeArgs : ResizeArgs where
  env : encSwapEnv, oldLen : wordWords, newLen : wordWords

instance : WordEncoding ResizeArgs := ⟨11, encResizeArgs⟩

/-! ## Read-only `Store.Prog` queries -/

/-- Read `lr` and `a` from port `tab` and return `LayoutInfo.ofSeed e.wCell sd M` (cost `4`, no
`logL` access). -/
def readLayoutProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SeedEnv × ℕ → Store.Prog σ LayoutInfo
  | (e, M) => do
    let L ← pure (M / e.wCell)
    let T ← pure (M % e.wCell)
    let lr ← readBitsRO tab ⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩
    let a ← readBitsRO tab ⟨e.streamBase, e.seedOff + e.hdrBits, e.hdrBits, e.w⟩
    let lrBase ← pure (((e.wCell >>> 2) >>> 3) >>> 1)
    let lrVal ← pure (lrBase + lr)
    if lrVal < L then
      if a < T then
        pure ⟨0, L, T⟩
      else
        pure ⟨1, L - 1, e.wCell + T⟩
    else
      pure ⟨0, L, T⟩

/-- Exact-basis precondition for `readLayoutProg`. -/
@[expose] def ReadLayoutPre {ι : Type u} (tab : ι) (w : ℕ) (x : SeedEnv × ℕ)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ (totalBits : ℕ) (sd : Seed x.1.wCell x.1.maxScale),
    x.1.w = w ∧ x.1.Valid totalBits (s tab).frontier ∧ SeedRep x.1 sd (s tab).mem

private theorem shiftRight_2_3_1_eq_div64 (x : ℕ) :
    ((x >>> 2) >>> 3) >>> 1 = x / 64 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

private theorem cost_bind' {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α β : Type} (p : Store.Prog σ α) (q : α → Store.Prog σ β) (s : AddressSpaceStore ι) :
    Store.cost (p >>= q) s =
      Store.cost p s + Store.cost (q ((Store.spec σ 0).clientResult s p))
        ((Store.spec σ 0).clientState s p) :=
  Store.cost_bind p q s

private theorem peak_bind' {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α β : Type} (p : Store.Prog σ α) (q : α → Store.Prog σ β)
    (s : AddressSpaceStore ι) (r : ι) :
    Store.peak (p >>= q) s r =
      max (Store.peak p s r) (Store.peak (q ((Store.spec σ 0).clientResult s p))
        ((Store.spec σ 0).clientState s p) r) :=
  Store.peak_bind p q s r

private theorem cost_pure' {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} (a : α) (s : AddressSpaceStore ι) :
    Store.cost (pure a : Store.Prog σ α) s = 0 := rfl

private theorem peak_pure' {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} (a : α) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (pure a : Store.Prog σ α) s q = (s q).frontier := rfl

private theorem pure_ite {ι : Type u} {σ : AddressSpaceSig ι} {α : Type}
    (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : Store.Prog σ α) else pure b) = pure (if c then a else b) := by
  split_ifs <;> rfl

private theorem SeedEnv.Valid.w_pos {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) : 0 < e.w :=
  lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w

private theorem SeedEnv.Valid.two_le_w {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) : 2 ≤ e.w :=
  hv.two_le_wCell.trans hv.wCell_le_w

private theorem SeedEnv.Valid.three_le_w {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) : 3 ≤ e.w := by
  refine hv.totalBits_fits.lt_of_pow_le ?_
  have hh := hv.hdrBits_pos
  have hsq : 1 ≤ (e.maxScale + 1) * (e.maxScale + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hend := hv.endBit_le
  dsimp only [SeedEnv.endBit] at hend
  rw [Nat.mul_assoc] at hend
  omega

/-- Both seed header fields (`2 * e.hdrBits`) end strictly before `e.endBit`. -/
theorem SeedEnv.two_hdr_lt_endBit (e : SeedEnv) : e.seedOff + 2 * e.hdrBits < e.endBit := by
  dsimp only [SeedEnv.endBit]
  have hpos : 0 < 2 * (e.maxScale + 1) * (e.maxScale + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  omega

private theorem SeedEnv.Valid.fits_aOff {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) : Fits e.w e.aOff := by
  have h1 := e.two_hdr_lt_endBit
  have h2 := hv.endBit_le
  dsimp only [SeedEnv.aOff]
  exact lt_of_le_of_lt (by omega) hv.totalBits_fits

private theorem layoutInfo_of_seed_eq {wCell K : ℕ} (sd : Seed wCell K) (M : ℕ) :
    (let L := M / wCell
     let T := M % wCell
     let lrVal := ((wCell >>> 2) >>> 3) >>> 1 + sd.lr.val
     if lrVal < L then
       if sd.a.val < T then (⟨0, L, T⟩ : LayoutInfo) else ⟨1, L - 1, wCell + T⟩
     else ⟨0, L, T⟩) = LayoutInfo.ofSeed wCell sd M := by
  dsimp only [LayoutInfo.ofSeed, Cslib.DataStructure.Succinct.RandomSwap.wordLen,
    Cslib.DataStructure.Succinct.RandomSwap.bitLen]
  rw [shiftRight_2_3_1_eq_div64]
  by_cases h1 : wCell / 64 + sd.lr.val < M / wCell
  · by_cases h2 : sd.a.val < M % wCell
    · have hsh : isShort wCell sd M = false := by
        dsimp only [isShort, Seed.lrVal]
        exact decide_eq_false (by omega)
      simp only [h1, ↓reduceIte, h2, hsh, Bool.toNat_false, Bool.false_eq_true]
    · have hsh : isShort wCell sd M = true := by
        dsimp only [isShort, Seed.lrVal]
        exact decide_eq_true ⟨h1, by omega⟩
      simp only [h1, ↓reduceIte, h2, hsh, Bool.toNat_true]
  · have hsh : isShort wCell sd M = false := by
      dsimp only [isShort, Seed.lrVal]
      exact decide_eq_false (by omega)
    simp only [h1, ↓reduceIte, hsh, Bool.toNat_false, Bool.false_eq_true]

/-- `readLayoutProg` leaves the store unchanged. -/
theorem clientState_readLayoutProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (x : SeedEnv × ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readLayoutProg tab x) = s := by
  rcases x with ⟨e, M⟩
  simp only [readLayoutProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readBitsRO, pure_ite, StateTransitionSpec.clientState_pure]

/-- `readLayoutProg` issues exactly `4` store reads. -/
theorem cost_readLayoutProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SeedEnv × ℕ) (s : AddressSpaceStore ι) :
    Store.cost (readLayoutProg (σ := σ) tab x) s = 4 := by
  rcases x with ⟨e, M⟩
  simp only [readLayoutProg, pure_bind, cost_bind', cost_readBitsRO, clientState_readBitsRO,
    pure_ite, cost_pure']

/-- `readLayoutProg` never raises any port's peak frontier. -/
theorem peak_readLayoutProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SeedEnv × ℕ) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readLayoutProg (σ := σ) tab x) s q = (s q).frontier := by
  rcases x with ⟨e, M⟩
  simp only [readLayoutProg, pure_bind, peak_bind', peak_readBitsRO, clientState_readBitsRO,
    pure_ite, peak_pure', Nat.max_self]

/-- Paired `ReadLayoutPre` and `StoreTriple` for `readLayoutProg` at cost `4`. -/
theorem readLayoutProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits M : ℕ} {s : AddressSpaceStore ι} (tab : ι) {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale}
    (hw_eq : e.w = w) (hv : e.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : SeedRep e sd (s tab).mem) :
    ReadLayoutPre tab w (e, M) s ∧
      StoreTriple (σ := σ) w s (readLayoutProg tab (e, M)) 4 (StoreFootprint.only ∅) fun r s' =>
        r = LayoutInfo.ofSeed e.wCell sd M ∧ s' = s := by
  refine ⟨⟨totalBits, sd, hw_eq, hv, hrep⟩, ?_⟩
  subst hw_eq
  have h1 := e.two_hdr_lt_endBit
  have h2 := hv.endBit_le
  have ht1 := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩)
    hv.w_pos (show e.seedOff ≤ totalBits by omega) hv.frontier_le htab_mem
  have ht2 := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.streamBase, e.seedOff + e.hdrBits, e.hdrBits, e.w⟩)
    hv.w_pos (show e.seedOff + e.hdrBits ≤ totalBits by omega) hv.frontier_le htab_mem
  dsimp only [readLayoutProg]
  simp only [pure_bind, pure_ite]
  refine StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 2) Set.Subset.rfl
    (ht1.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
      fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans hrep.lr_eq, hs'⟩)
    (StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 0) Set.Subset.rfl
      (ht2.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
        fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans hrep.a_eq, hs'⟩)
      (StoreTriple.pure ⟨by
        have hlo := layoutInfo_of_seed_eq sd M
        dsimp only at hlo
        exact hlo, rfl⟩)
      le_rfl)
    le_rfl

private def readLayoutProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SeedEnv × ℕ → Store.Prog σ LayoutInfo
  | (e, M) => do
    let L ← pure (M / e.wCell)
    let T ← pure (M % e.wCell)
    let lr ← readBitsRO tab ⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩
    let aPos ← pure (e.seedOff + e.hdrBits)
    let a ← readBitsRO tab ⟨e.streamBase, aPos, e.hdrBits, e.w⟩
    let lrBase ← pure (((e.wCell >>> 2) >>> 3) >>> 1)
    let lrVal ← pure (lrBase + lr)
    if lrVal < L then
      if a < T then pure ⟨0, L, T⟩ else pure ⟨1, L - 1, e.wCell + T⟩
    else
      pure ⟨0, L, T⟩

private theorem readLayoutProgAux_eq {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (x : SeedEnv × ℕ) : readLayoutProgAux (σ := σ) tab x = readLayoutProg tab x := by
  rcases x with ⟨e, M⟩
  dsimp only [readLayoutProgAux, readLayoutProg]
  simp only [pure_bind]

/-- Zero-work exact-basis realization of `readLayoutProg`. -/
theorem realizes_readLayout {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (readLayoutProg tab) WordEncoding.encode WordEncoding.encode
      (ReadLayoutPre tab) (fun _ _ => 0) := by
  have hread := realizes_readBitsRO (σ := σ) tab
  have haux : Store.Realizes σ .exact (readLayoutProgAux tab) WordEncoding.encode
      WordEncoding.encode (ReadLayoutPre tab) (fun _ _ => 0) := by
    realize
    all_goals
      obtain ⟨totalBits, sd, hw_eq, hv, hrep⟩ := h
      subst hw_eq
      have hw2 := hv.two_le_w
      have hwc := hv.wCell_le_w
      have h1 := d.1.two_hdr_lt_endBit
      have h2 := hv.endBit_le
      have hpos1 : d.1.seedOff ≤ totalBits := by omega
      have hpos2 : d.1.seedOff + d.1.hdrBits ≤ totalBits := by omega
    all_goals first
      | exact (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.two_le_wCell).ne'
      | exact hv.fits_aOff
      | exact readBitsROPre_of_packed hv.w_pos hv.hdrBits_le_w hpos1 hv.packed_le_pow
      | exact readBitsROPre_of_packed hv.w_pos hv.hdrBits_le_w hpos2 hv.packed_le_pow
      | exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | (have hT : d.2 % d.1.wCell < d.1.wCell :=
           Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.two_le_wCell)
         exact lt_of_le_of_lt (show d.1.wCell + d.2 % d.1.wCell ≤ 2 * d.1.w by omega)
           (Nat.two_mul_lt_two_pow hv.three_le_w))
      | (have hdiv : ((d.1.wCell >>> 2) >>> 3) >>> 1 = d.1.wCell / 64 :=
           shiftRight_2_3_1_eq_div64 _
         have hlr_eq : (Store.spec σ 0).clientResult s
             (readBitsRO tab ⟨d.1.streamBase, d.1.seedOff, d.1.hdrBits, d.1.w⟩) = sd.lr.val :=
           (clientResult_readBitsRO _ _ _ _).trans hrep.lr_eq
         have hbd : d.1.wCell / 64 + sd.lr.val ≤ d.1.w := by
           have := sd.lrVal_bounds.2
           dsimp only [Seed.lrVal] at this
           omega
         try rw [hlr_eq]
         try rw [hdiv]
         first | omega | exact lt_of_le_of_lt hbd Nat.lt_two_pow_self)
  exact haux.congr (readLayoutProgAux_eq tab)

/-- Read `logL[L]` and `thresh[min (logL[L]) K]` from port `tab` and return `(sd.scaleIdx L).val`
(cost `4`). -/
def readScaleIdxProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SwapEnv × ℕ → Store.Prog σ ℕ
  | (e, L) => do
    let lg ← readBitsRO tab ⟨e.seed.streamBase, e.logOff + L * e.logBits, e.logBits, e.seed.w⟩
    let i ← if lg < e.seed.maxScale then pure lg else pure e.seed.maxScale
    let sb ← pure (e.seed.maxScale + 1)
    let thPos ← pure (e.seed.seedOff + 2 * e.seed.hdrBits + i * sb)
    let th ← readBitsRO tab ⟨e.seed.streamBase, thPos, sb, e.seed.w⟩
    let bound ← pure ((1 <<< i) + th)
    if bound < L then
      pure i
    else if i = 0 then
      pure 0
    else
      pure (i - 1)

/-- Exact-basis precondition for `readScaleIdxProg`. -/
@[expose] def ReadScaleIdxPre {ι : Type u} (tab : ι) (w : ℕ) (x : SwapEnv × ℕ)
    (s : AddressSpaceStore ι) : Prop :=
  ∃ (totalBits : ℕ) (sd : Seed x.1.seed.wCell x.1.seed.maxScale),
    x.1.seed.w = w ∧ x.1.Valid totalBits (s tab).frontier ∧
      SwapRep x.1 sd (s tab).mem ∧ x.2 ≤ x.1.maxLen

/-- Every `logL` entry `(e.entryOff L, e.logBits)` ends within `e.endBit`. -/
theorem LogEnv.entryOff_add_le (e : LogEnv) {L : ℕ} (hL : L ≤ e.maxLen) :
    e.entryOff L + e.logBits ≤ e.endBit := by
  dsimp only [LogEnv.entryOff, LogEnv.endBit]
  have h1 : (L + 1) * e.logBits ≤ (e.maxLen + 1) * e.logBits :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hL 1)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem scaleIdx_val_eq {wCell K L : ℕ} (sd : Seed wCell K) :
    let i := min (Nat.log 2 L) K
    let iFin : Fin (K + 1) := ⟨i, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    let bound := (1 <<< i) + (sd.thresh iFin).val
    (if bound < L then i else if i = 0 then 0 else i - 1) = (sd.scaleIdx L).val := by
  dsimp only [Seed.scaleIdx]
  have hbd : (1 <<< min (Nat.log 2 L) K) +
      (sd.thresh ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).val =
      sd.levelBound ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
    dsimp only [Seed.levelBound]
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hbd]
  by_cases h1 : sd.levelBound
      ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < L
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    dsimp only
    split_ifs <;> omega

/-- `readScaleIdxProg` leaves the store unchanged. -/
theorem clientState_readScaleIdxProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readScaleIdxProg tab x) = s := by
  rcases x with ⟨e, L⟩
  dsimp only [readScaleIdxProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsRO]
  split_ifs <;> simp only [pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readBitsRO] <;> split_ifs <;> rfl

/-- `readScaleIdxProg` issues exactly `4` store reads. -/
theorem cost_readScaleIdxProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) :
    Store.cost (readScaleIdxProg (σ := σ) tab x) s = 4 := by
  rcases x with ⟨e, L⟩
  dsimp only [readScaleIdxProg]
  rw [cost_bind', cost_readBitsRO, clientState_readBitsRO]
  split_ifs <;> simp only [pure_bind, cost_bind', cost_readBitsRO,
    clientState_readBitsRO] <;> split_ifs <;> rfl

/-- `readScaleIdxProg` never raises any port's peak frontier. -/
theorem peak_readScaleIdxProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readScaleIdxProg (σ := σ) tab x) s q = (s q).frontier := by
  rcases x with ⟨e, L⟩
  dsimp only [readScaleIdxProg]
  rw [peak_bind', peak_readBitsRO, clientState_readBitsRO]
  split_ifs <;> simp only [pure_bind, peak_bind', peak_readBitsRO,
    clientState_readBitsRO] <;> split_ifs <;> simp only [peak_pure', Nat.max_self]

private theorem clientResult_readScaleIdxProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) {e : SwapEnv} {sd : Seed e.seed.wCell e.seed.maxScale} {L : ℕ}
    {s : AddressSpaceStore ι} (hrep : SwapRep e sd (s tab).mem) (hL : L ≤ e.maxLen) :
    (Store.spec σ w).clientResult s (readScaleIdxProg tab (e, L)) = (sd.scaleIdx L).val := by
  have hlg := hrep.2 L hL
  dsimp only [SwapEnv.logEnv, LogEnv.entryOff] at hlg
  dsimp only [readScaleIdxProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsRO, clientState_readBitsRO, hlg]
  by_cases hlt : Nat.log 2 L < e.seed.maxScale
  · have hth := hrep.1.thresh_eq ⟨Nat.log 2 L, Nat.lt_succ_of_le hlt.le⟩
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hth
    simp only [hlt, ↓reduceIte, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readBitsRO, hth, pure_ite, StateTransitionSpec.clientResult_pure]
    have hsc := scaleIdx_val_eq (L := L) sd
    dsimp only at hsc
    have htv : (sd.thresh ⟨min (Nat.log 2 L) e.seed.maxScale,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).val =
        (sd.thresh ⟨Nat.log 2 L, Nat.lt_succ_of_le hlt.le⟩).val :=
      congrArg (fun x => (sd.thresh x).val) (Fin.ext (Nat.min_eq_left hlt.le))
    rw [htv, Nat.min_eq_left hlt.le] at hsc
    exact hsc
  · have hth := hrep.1.thresh_eq ⟨e.seed.maxScale, Nat.lt_succ_self _⟩
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hth
    simp only [hlt, ↓reduceIte, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readBitsRO, hth, pure_ite, StateTransitionSpec.clientResult_pure]
    have hsc := scaleIdx_val_eq (L := L) sd
    dsimp only at hsc
    have htv : (sd.thresh ⟨min (Nat.log 2 L) e.seed.maxScale,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).val =
        (sd.thresh ⟨e.seed.maxScale, Nat.lt_succ_self _⟩).val :=
      congrArg (fun x => (sd.thresh x).val) (Fin.ext (Nat.min_eq_right (Nat.le_of_not_lt hlt)))
    rw [htv, Nat.min_eq_right (Nat.le_of_not_lt hlt)] at hsc
    exact hsc

private theorem readScaleIdx_tail_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {totalBits L j : ℕ} {s : AddressSpaceStore ι} (tab : ι) {e : SwapEnv}
    {sd : Seed e.seed.wCell e.seed.maxScale} (hv : e.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits e.seed.w ((s tab).mem addr))
    (hrep : SwapRep e sd (s tab).mem) (hj : j = min (Nat.log 2 L) e.seed.maxScale) :
    StoreTriple (σ := σ) e.seed.w s
      (do
        let sb ← pure (e.seed.maxScale + 1)
        let thPos ← pure (e.seed.seedOff + 2 * e.seed.hdrBits + j * sb)
        let th ← readBitsRO tab ⟨e.seed.streamBase, thPos, sb, e.seed.w⟩
        let bound ← pure ((1 <<< j) + th)
        if bound < L then pure j else if j = 0 then pure 0 else pure (j - 1))
      2 (StoreFootprint.only ∅) fun r s' => r = (sd.scaleIdx L).val ∧ s' = s := by
  subst hj
  let iFin : Fin (e.seed.maxScale + 1) :=
    ⟨min (Nat.log 2 L) e.seed.maxScale, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hle_th := e.seed.threshOff_add_le (Nat.le_of_lt_succ iFin.isLt)
  have hth_end := hv.1.endBit_le
  dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits, SeedEnv.endBit] at hle_th hth_end
  have hpos : e.seed.seedOff + 2 * e.seed.hdrBits +
      min (Nat.log 2 L) e.seed.maxScale * (e.seed.maxScale + 1) ≤ totalBits := by
    dsimp only [iFin] at hle_th
    omega
  have ht := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.seed.streamBase, e.seed.seedOff + 2 * e.seed.hdrBits +
      min (Nat.log 2 L) e.seed.maxScale * (e.seed.maxScale + 1),
      e.seed.maxScale + 1, e.seed.w⟩)
    hv.1.w_pos hpos hv.1.frontier_le htab_mem
  have hsc := scaleIdx_val_eq (L := L) sd
  dsimp only at hsc
  simp only [pure_bind, pure_ite]
  exact StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 0) Set.Subset.rfl
    (ht.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
      fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans (hrep.1.thresh_eq iFin), hs'⟩)
    (StoreTriple.pure ⟨hsc, rfl⟩) le_rfl

/-- Paired `ReadScaleIdxPre` and `StoreTriple` for `readScaleIdxProg` at cost `4`. -/
theorem readScaleIdxProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits L : ℕ} {s : AddressSpaceStore ι} (tab : ι) {e : SwapEnv}
    {sd : Seed e.seed.wCell e.seed.maxScale}
    (hw_eq : e.seed.w = w) (hv : e.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : SwapRep e sd (s tab).mem) (hL : L ≤ e.maxLen) :
    ReadScaleIdxPre tab w (e, L) s ∧
      StoreTriple (σ := σ) w s (readScaleIdxProg tab (e, L)) 4 (StoreFootprint.only ∅) fun r s' =>
        r = (sd.scaleIdx L).val ∧ s' = s := by
  refine ⟨⟨totalBits, sd, hw_eq, hv, hrep, hL⟩, ?_⟩
  subst hw_eq
  have hle_log := e.logEnv.entryOff_add_le hL
  have hlog_end := hv.2.endBit_le
  dsimp only [SwapEnv.logEnv, LogEnv.entryOff, LogEnv.endBit] at hle_log hlog_end
  have hpos1 : e.logOff + L * e.logBits ≤ totalBits := by omega
  have ht1 := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.seed.streamBase, e.logOff + L * e.logBits, e.logBits, e.seed.w⟩)
    hv.1.w_pos hpos1 hv.2.frontier_le htab_mem
  have hlg : readBitsAt e.seed.streamBase (e.logOff + L * e.logBits) e.logBits e.seed.w
      (s tab).mem = Nat.log 2 L := hrep.2 L hL
  dsimp only [readScaleIdxProg]
  refine StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 2) Set.Subset.rfl
    (ht1.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
      fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans hlg, hs'⟩) ?_ le_rfl
  by_cases hlt : Nat.log 2 L < e.seed.maxScale
  · simp only [hlt, ↓reduceIte, pure_bind]
    exact readScaleIdx_tail_storeTriple tab hv htab_mem hrep (by omega)
  · simp only [hlt, ↓reduceIte, pure_bind]
    exact readScaleIdx_tail_storeTriple tab hv htab_mem hrep (by omega)

private theorem scaleIdx_levelBound_lt {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) {sd : Seed e.wCell e.maxScale}
    (i : Fin (e.maxScale + 1)) :
    (1 <<< i.val) + (sd.thresh i).val < 2 ^ e.w := by
  have hi : i.val + 1 ≤ e.maxScale + 1 := Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) 1
  have hpow : 2 ^ (i.val + 1) ≤ 2 ^ e.w :=
    Nat.pow_le_pow_right (by decide) (hi.trans hv.scale_le_w)
  rw [Nat.pow_succ] at hpow
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have := (sd.thresh i).isLt
  omega

private theorem SeedEnv.Valid.thresh_fits {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) (i : Fin (e.maxScale + 1)) :
    Fits e.w (e.threshOff i.val) ∧
      ReadBitsROPre e.w ⟨e.streamBase, e.threshOff i.val, e.scaleBits, e.w⟩ := by
  have hbd := e.threshOff_add_le (Nat.le_of_lt_succ i.isLt)
  have hend := hv.endBit_le
  have hfit := hv.totalBits_fits
  dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits, SeedEnv.endBit] at hbd hend ⊢
  have hpos : e.seedOff + 2 * e.hdrBits + i.val * (e.maxScale + 1) ≤ totalBits := by omega
  refine ⟨lt_of_le_of_lt (by omega) hfit, ?_⟩
  exact readBitsROPre_of_packed hv.w_pos hv.scale_le_w hpos hv.packed_le_pow

private theorem SeedEnv.Valid.slot_fits {totalBits frontier : ℕ} {e : SeedEnv}
    (hv : e.Valid totalBits frontier) (i : Fin (e.maxScale + 1)) :
    Fits e.w (e.slotOff i.val) ∧
      ReadBitsROPre e.w ⟨e.streamBase, e.slotOff i.val, e.scaleBits, e.w⟩ := by
  have hbd := e.slotOff_add_le (Nat.le_of_lt_succ i.isLt)
  have hend := hv.endBit_le
  have hfit := hv.totalBits_fits
  dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits, SeedEnv.endBit] at hbd hend ⊢
  have hpos : e.seedOff + 2 * e.hdrBits + (e.maxScale + 1 + i.val) * (e.maxScale + 1) ≤
      totalBits := by omega
  refine ⟨lt_of_le_of_lt (by omega) hfit, ?_⟩
  exact readBitsROPre_of_packed hv.w_pos hv.scale_le_w hpos hv.packed_le_pow

private def readScaleIdxProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SwapEnv × ℕ → Store.Prog σ ℕ
  | (e, L) => do
    let logPos ← pure (e.logOff + L * e.logBits)
    let lg ← readBitsRO tab ⟨e.seed.streamBase, logPos, e.logBits, e.seed.w⟩
    let i ← if lg < e.seed.maxScale then pure lg else pure e.seed.maxScale
    let sb ← pure (e.seed.maxScale + 1)
    let thPos ← pure (e.seed.seedOff + 2 * e.seed.hdrBits + i * sb)
    let th ← readBitsRO tab ⟨e.seed.streamBase, thPos, sb, e.seed.w⟩
    let bound ← pure ((1 <<< i) + th)
    if bound < L then pure i else if i = 0 then pure 0 else pure (i - 1)

private theorem readScaleIdxProgAux_eq {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (x : SwapEnv × ℕ) : readScaleIdxProgAux (σ := σ) tab x = readScaleIdxProg tab x := by
  rcases x with ⟨e, L⟩
  dsimp only [readScaleIdxProgAux, readScaleIdxProg]
  simp only [pure_bind]

private theorem readScaleIdx_ite_facts {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {totalBits frontier : ℕ} (tab : ι) {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {s : AddressSpaceStore ι} (hv : e.Valid totalBits frontier) (hrep : SeedRep e sd (s tab).mem)
    (j : ℕ) (hj : j ≤ e.maxScale) :
    Fits e.w (e.seedOff + 2 * e.hdrBits + j * (e.maxScale + 1)) ∧
      ReadBitsROPre e.w
        ⟨e.streamBase, e.seedOff + 2 * e.hdrBits + j * (e.maxScale + 1), e.maxScale + 1, e.w⟩ ∧
      Fits e.w ((1 <<< j) + (Store.spec σ 0).clientResult s
        (readBitsRO tab
          ⟨e.streamBase, e.seedOff + 2 * e.hdrBits + j * (e.maxScale + 1),
            e.maxScale + 1, e.w⟩)) := by
  let jFin : Fin (e.maxScale + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  obtain ⟨hth_fit, hth_pre⟩ := hv.thresh_fits jFin
  have hbd := scaleIdx_levelBound_lt (sd := sd) hv jFin
  have hth_eq := (clientResult_readBitsRO (σ := σ) 0 tab
    ⟨e.streamBase, e.threshOff jFin.val, e.scaleBits, e.w⟩ s).trans (hrep.thresh_eq jFin)
  dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hth_fit hth_pre hth_eq
  rw [hth_eq]
  exact ⟨hth_fit, hth_pre, hbd⟩

/-- Zero-work exact-basis realization of `readScaleIdxProg`. -/
theorem realizes_readScaleIdx {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (readScaleIdxProg tab) WordEncoding.encode WordEncoding.encode
      (ReadScaleIdxPre tab) (fun _ _ => 0) := by
  have hread := realizes_readBitsRO (σ := σ) tab
  have haux : Store.Realizes σ .exact (readScaleIdxProgAux tab) WordEncoding.encode
      WordEncoding.encode (ReadScaleIdxPre tab) (fun _ _ => 0) := by
    realize
    all_goals
      obtain ⟨totalBits, sd, hw_eq, hv, hrep, hL⟩ := h
      subst hw_eq
      have hv1 := hv.1
      have hv2 := hv.2
      have hlog_bd := d.1.logEnv.entryOff_add_le hL
      have hlog_end := hv2.endBit_le
      dsimp only [SwapEnv.logEnv, LogEnv.entryOff, LogEnv.endBit] at hlog_bd hlog_end
      have hlpos := hv2.logBits_pos
      have hlog_fit : Fits d.1.seed.w (d.1.logOff + d.2 * d.1.logBits) :=
        lt_of_le_of_lt (by omega) hv2.totalBits_fits
      have hlog_pos : d.1.logOff + d.2 * d.1.logBits ≤ totalBits := by omega
      have hlg_eq := (clientResult_readBitsRO (σ := σ) 0 tab
        ⟨d.1.seed.streamBase, d.1.logOff + d.2 * d.1.logBits, d.1.logBits,
          d.1.seed.w⟩ s).trans (hrep.2 d.2 hL)
    all_goals first
      | exact hlog_fit
      | exact readBitsROPre_of_packed hv2.w_pos hv2.logBits_le_w hlog_pos hv2.packed_le_pow
      | exact lt_of_le_of_lt hv1.scale_le_w Nat.lt_two_pow_self
      | (try rw [hlg_eq]
         try rw [clientState_readBitsRO]
         first
         | (have hcond : Nat.log 2 d.2 < d.1.seed.maxScale := by
              rwa [← hlg_eq]
            obtain ⟨hth_fit, hth_pre, hbd⟩ := readScaleIdx_ite_facts (σ := σ) tab
              hv1 hrep.1 (Nat.log 2 d.2) hcond.le
            first | exact hth_fit | exact hth_pre | exact hbd | omega)
         | (obtain ⟨hth_fit, hth_pre, hbd⟩ := readScaleIdx_ite_facts (σ := σ) tab
              hv1 hrep.1 d.1.seed.maxScale le_rfl
            first | exact hth_fit | exact hth_pre | exact hbd | omega))
  exact haux.congr (readScaleIdxProgAux_eq tab)

/-- Compute the full six-word `SwapInfo.ofSeed e.seed.wCell sd M` from port `tab` (cost `12`). -/
def readSwapInfoProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SwapEnv × ℕ → Store.Prog σ SwapInfo
  | (e, M) => do
    let L ← pure (M / e.seed.wCell)
    let lay ← readLayoutProg tab (e.seed, M)
    let k ← readScaleIdxProg tab (e, L)
    let sb ← pure (e.seed.maxScale + 1)
    let base ← pure (e.seed.seedOff + 2 * e.seed.hdrBits)
    let th ← readBitsRO tab ⟨e.seed.streamBase, base + k * sb, sb, e.seed.w⟩
    let s1 ← readBitsRO tab ⟨e.seed.streamBase, base + (sb + k) * sb, sb, e.seed.w⟩
    let lk ← pure ((1 <<< k) + th)
    let s2 ← pure ((s1 + 1) % lk)
    pure ⟨k, s1, s2, lay.shortFlag, lay.wordLen, lay.bitLen⟩

/-- Exact-basis precondition for `readSwapInfoProg`. -/
@[expose] def ReadSwapInfoPre {ι : Type u} (tab : ι) (w : ℕ) (x : SwapEnv × ℕ)
    (s : AddressSpaceStore ι) : Prop :=
  ReadScaleIdxPre tab w (x.1, x.2 / x.1.seed.wCell) s

/-- `readSwapInfoProg` leaves the store unchanged. -/
theorem clientState_readSwapInfoProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readSwapInfoProg tab x) = s := by
  rcases x with ⟨e, M⟩
  simp only [readSwapInfoProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readLayoutProg, clientState_readScaleIdxProg, clientState_readBitsRO]
  rfl

/-- `readSwapInfoProg` issues exactly `12` store reads. -/
theorem cost_readSwapInfoProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) :
    Store.cost (readSwapInfoProg (σ := σ) tab x) s = 12 := by
  rcases x with ⟨e, M⟩
  simp only [readSwapInfoProg, pure_bind, cost_bind', cost_readLayoutProg,
    clientState_readLayoutProg, cost_readScaleIdxProg, clientState_readScaleIdxProg,
    cost_readBitsRO, clientState_readBitsRO, cost_pure']

/-- `readSwapInfoProg` never raises any port's peak frontier. -/
theorem peak_readSwapInfoProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (x : SwapEnv × ℕ) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readSwapInfoProg (σ := σ) tab x) s q = (s q).frontier := by
  rcases x with ⟨e, M⟩
  simp only [readSwapInfoProg, pure_bind, peak_bind', peak_readLayoutProg,
    clientState_readLayoutProg, peak_readScaleIdxProg, clientState_readScaleIdxProg,
    peak_readBitsRO, clientState_readBitsRO, peak_pure', Nat.max_self]

/-- Paired `ReadSwapInfoPre` and `StoreTriple` for `readSwapInfoProg` at cost `12`. -/
theorem readSwapInfoProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits M : ℕ} {s : AddressSpaceStore ι} (tab : ι) {e : SwapEnv}
    {sd : Seed e.seed.wCell e.seed.maxScale}
    (hw_eq : e.seed.w = w) (hv : e.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : SwapRep e sd (s tab).mem) (hM : M / e.seed.wCell ≤ e.maxLen) :
    ReadSwapInfoPre tab w (e, M) s ∧
      StoreTriple (σ := σ) w s (readSwapInfoProg tab (e, M)) 12 (StoreFootprint.only ∅) fun r s' =>
        r = SwapInfo.ofSeed e.seed.wCell sd M ∧ s' = s := by
  refine ⟨⟨totalBits, sd, hw_eq, hv, hrep, hM⟩, ?_⟩
  subst hw_eq
  obtain ⟨_, ht1⟩ := readLayoutProg_storeTriple (σ := σ) tab (M := M) rfl hv.1 htab_mem hrep.1
  obtain ⟨_, ht2⟩ := readScaleIdxProg_storeTriple (σ := σ) tab (L := M / e.seed.wCell)
    rfl hv htab_mem hrep hM
  let kFin := sd.scaleIdx (M / e.seed.wCell)
  have hth_bd := e.seed.threshOff_add_le (Nat.le_of_lt_succ kFin.isLt)
  have hsl_bd := e.seed.slotOff_add_le (Nat.le_of_lt_succ kFin.isLt)
  have hend := hv.1.endBit_le
  dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits,
    SeedEnv.endBit] at hth_bd hsl_bd hend
  have ht3 := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.seed.streamBase, e.seed.threshOff kFin.val, e.seed.scaleBits, e.seed.w⟩)
    hv.1.w_pos (by
      change e.seed.threshOff kFin.val ≤ totalBits
      dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits]
      omega)
    hv.1.frontier_le htab_mem
  have ht4 := readBitsRO_storeTriple (σ := σ) tab (totalBits := totalBits)
    (a := ⟨e.seed.streamBase, e.seed.slotOff kFin.val, e.seed.scaleBits, e.seed.w⟩)
    hv.1.w_pos (by
      change e.seed.slotOff kFin.val ≤ totalBits
      dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits]
      omega)
    hv.1.frontier_le htab_mem
  dsimp only [readSwapInfoProg]
  simp only [pure_bind]
  refine StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 8) Set.Subset.rfl ht1
    (StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 4) Set.Subset.rfl ht2
      (StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 2) Set.Subset.rfl
        (ht3.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
          fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans (hrep.1.thresh_eq kFin), hs'⟩)
        (StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 0) Set.Subset.rfl
          (ht4.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
            fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans (hrep.1.slot_eq kFin), hs'⟩)
          (StoreTriple.pure ⟨by
            dsimp only [SwapInfo.ofSeed, LayoutInfo.ofSeed, Seed.slot1, Seed.slot2, Seed.levelBound]
            rw [Nat.shiftLeft_eq, Nat.one_mul], rfl⟩)
          le_rfl) le_rfl) le_rfl) le_rfl

private def readSwapInfoProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) :
    SwapEnv × ℕ → Store.Prog σ SwapInfo
  | (e, M) => do
    let L ← pure (M / e.seed.wCell)
    let lay ← readLayoutProg tab (e.seed, M)
    let k ← readScaleIdxProg tab (e, L)
    let sb ← pure (e.seed.maxScale + 1)
    let base ← pure (e.seed.seedOff + 2 * e.seed.hdrBits)
    let thPos ← pure (base + k * sb)
    let th ← readBitsRO tab ⟨e.seed.streamBase, thPos, sb, e.seed.w⟩
    let slPos ← pure (base + (sb + k) * sb)
    let s1 ← readBitsRO tab ⟨e.seed.streamBase, slPos, sb, e.seed.w⟩
    let lk ← pure ((1 <<< k) + th)
    let s2 ← pure ((s1 + 1) % lk)
    pure ⟨k, s1, s2, lay.shortFlag, lay.wordLen, lay.bitLen⟩

private theorem readSwapInfoProgAux_eq {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (x : SwapEnv × ℕ) : readSwapInfoProgAux (σ := σ) tab x = readSwapInfoProg tab x := by
  rcases x with ⟨e, M⟩
  dsimp only [readSwapInfoProgAux, readSwapInfoProg]
  simp only [pure_bind]

/-- Zero-work exact-basis realization of `readSwapInfoProg`. -/
theorem realizes_readSwapInfo {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (readSwapInfoProg tab) WordEncoding.encode WordEncoding.encode
      (ReadSwapInfoPre tab) (fun _ _ => 0) := by
  have hlay := realizes_readLayout (σ := σ) tab
  have hsc := realizes_readScaleIdx (σ := σ) tab
  have hread := realizes_readBitsRO (σ := σ) tab
  have haux : Store.Realizes σ .exact (readSwapInfoProgAux tab) WordEncoding.encode
      WordEncoding.encode (ReadSwapInfoPre tab) (fun _ _ => 0) := by
    realize
    all_goals
      obtain ⟨totalBits, sd, hw_eq, hv, hrep, hM⟩ := h
      dsimp only at hw_eq hv hrep hM ⊢
      subst hw_eq
      have hv1 := hv.1
      have hwpos := hv1.w_pos
      let kFin := sd.scaleIdx (d.2 / d.1.seed.wCell)
      have hk_eq := clientResult_readScaleIdxProg (σ := σ) 0 tab (s := s) hrep hM
      obtain ⟨hth_fit, hth_pre⟩ := hv1.thresh_fits kFin
      obtain ⟨hsl_fit, hsl_pre⟩ := hv1.slot_fits kFin
      try rw [clientState_readLayoutProg]
      try rw [clientState_readScaleIdxProg]
      try rw [clientState_readBitsRO]
    all_goals first
      | exact (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv1.two_le_wCell).ne'
      | exact ⟨totalBits, sd, rfl, hv1, hrep.1⟩ | exact ⟨totalBits, sd, rfl, hv, hrep, hM⟩
      | exact lt_of_le_of_lt hv1.scale_le_w Nat.lt_two_pow_self
      | exact lt_of_le_of_lt (Nat.le_add_right _ _) hsl_fit
      | (rw [hk_eq]
         first
         | exact hth_fit | exact hsl_fit
         | exact hth_pre | exact hsl_pre
         | (have hth_val := (clientResult_readBitsRO (σ := σ) 0 tab
              ⟨d.1.seed.streamBase, d.1.seed.threshOff kFin.val, d.1.seed.scaleBits,
                d.1.seed.w⟩ s).trans (hrep.1.thresh_eq kFin)
            have hs1_val := (clientResult_readBitsRO (σ := σ) 0 tab
              ⟨d.1.seed.streamBase, d.1.seed.slotOff kFin.val, d.1.seed.scaleBits,
                d.1.seed.w⟩ s).trans (hrep.1.slot_eq kFin)
            have hlk_lt := scaleIdx_levelBound_lt (sd := sd) hv1 kFin
            have hlk_pos : 0 < (1 <<< kFin.val) + (sd.thresh kFin).val := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]
              exact Nat.add_pos_left (Nat.two_pow_pos _) _
            have hs1_lt := (sd.slot kFin).isLt
            dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits] at hth_val hs1_val
            try rw [hth_val]
            try rw [hs1_val]
            rw [Nat.shiftLeft_eq, Nat.one_mul] at *
            first
            | exact hlk_lt | exact hlk_pos.ne'
            | exact lt_of_le_of_lt (show d.1.seed.maxScale + 1 + kFin.val ≤ 2 * d.1.seed.w by
                have := hv1.scale_le_w
                have := kFin.isLt
                omega) (Nat.two_mul_lt_two_pow hv1.three_le_w)
            | fits))
  exact haux.congr (readSwapInfoProgAux_eq tab)

/-- Compute `PlanWords.ofRmwPlan (rmwPlan a.env.seed.wCell sd a.bitLen a.idx)` across all eight
cases of `RandomSwap.rmwPlan` from port `tab` (cost `12`). -/
def readRmwPlanProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : RmwPlanArgs) :
    Store.Prog σ PlanWords := do
  let info ← readSwapInfoProg tab (a.env, a.bitLen)
  let L ← pure (a.bitLen / a.env.seed.wCell)
  let T ← pure (a.bitLen % a.env.seed.wCell)
  let full ← Store.lowMaskProg a.env.seed.wCell
  let lo ← Store.lowMaskProg T
  let hi ← pure (full ^^^ lo)
  if info.shortFlag = 1 then
    if a.idx = info.slot1 then
      pure ⟨0, 0, 0, 0, a.env.seed.wCell⟩
    else if a.idx = info.wordLen then
      pure ⟨1, info.slot1, full, 0, 0⟩
    else if a.idx = info.slot2 then
      pure ⟨1, info.slot2, hi, a.env.seed.wCell, T⟩
    else if a.idx = L then
      pure ⟨1, info.slot2, lo, 0, 0⟩
    else
      pure ⟨1, a.idx, full, 0, 0⟩
  else
    if a.idx = info.slot1 then
      pure ⟨1, info.slot1, hi, 0, T⟩
    else if a.idx = L then
      pure ⟨1, info.slot1, lo, 0, 0⟩
    else
      pure ⟨1, a.idx, full, 0, 0⟩

/-- Exact-basis precondition for `readRmwPlanProg`. -/
@[expose] def ReadRmwPlanPre {ι : Type u} (tab : ι) (w : ℕ) (a : RmwPlanArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ReadSwapInfoPre tab w (a.env, a.bitLen) s

/-- `readRmwPlanProg` leaves the store unchanged. -/
theorem clientState_readRmwPlanProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : RmwPlanArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readRmwPlanProg tab a) = s := by
  simp only [readRmwPlanProg, Store.lowMaskProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readSwapInfoProg]
  split_ifs <;> rfl

/-- `readRmwPlanProg` issues exactly `12` store reads. -/
theorem cost_readRmwPlanProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : RmwPlanArgs) (s : AddressSpaceStore ι) :
    Store.cost (readRmwPlanProg (σ := σ) tab a) s = 12 := by
  simp only [readRmwPlanProg, Store.lowMaskProg, pure_bind, cost_bind', cost_readSwapInfoProg,
    clientState_readSwapInfoProg, pure_ite, cost_pure']

/-- `readRmwPlanProg` never raises any port's peak frontier. -/
theorem peak_readRmwPlanProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : RmwPlanArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readRmwPlanProg (σ := σ) tab a) s q = (s q).frontier := by
  simp only [readRmwPlanProg, Store.lowMaskProg, pure_bind, peak_bind', peak_readSwapInfoProg,
    clientState_readSwapInfoProg, pure_ite, peak_pure', Nat.max_self]

/-- Paired `ReadRmwPlanPre` and `StoreTriple` for `readRmwPlanProg` at cost `12`. -/
theorem readRmwPlanProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : RmwPlanArgs}
    {sd : Seed a.env.seed.wCell a.env.seed.maxScale}
    (hw_eq : a.env.seed.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : SwapRep a.env sd (s tab).mem) (hM : a.bitLen / a.env.seed.wCell ≤ a.env.maxLen) :
    ReadRmwPlanPre tab w a s ∧
      StoreTriple (σ := σ) w s (readRmwPlanProg tab a) 12 (StoreFootprint.only ∅) fun r s' =>
        r = PlanWords.ofRmwPlan (rmwPlan a.env.seed.wCell sd a.bitLen a.idx) ∧ s' = s := by
  obtain ⟨hpre, htr⟩ := readSwapInfoProg_storeTriple (σ := σ) tab (M := a.bitLen)
    hw_eq hv htab_mem hrep hM
  refine ⟨hpre, ?_⟩
  dsimp only [readRmwPlanProg, Store.lowMaskProg]
  simp only [pure_bind, pure_ite]
  refine StoreTriple.bind_eq_only (c₁ := 12) (c₂ := 0) Set.Subset.rfl htr
    (StoreTriple.pure ⟨?_, rfl⟩) le_rfl
  have hsf : (SwapInfo.ofSeed a.env.seed.wCell sd a.bitLen).shortFlag =
      (isShort a.env.seed.wCell sd a.bitLen).toNat := rfl
  have hs1 : (SwapInfo.ofSeed a.env.seed.wCell sd a.bitLen).slot1 =
      sd.slot1 (a.bitLen / a.env.seed.wCell) := rfl
  have hs2 : (SwapInfo.ofSeed a.env.seed.wCell sd a.bitLen).slot2 =
      sd.slot2 (a.bitLen / a.env.seed.wCell) := rfl
  have hwl : (SwapInfo.ofSeed a.env.seed.wCell sd a.bitLen).wordLen =
      wordLen a.env.seed.wCell sd a.bitLen := rfl
  simp only [hsf, hs1, hs2, hwl, PlanWords.ofRmwPlan, rmwPlan,
    Cslib.DataStructure.Succinct.RandomSwap.wordLen]
  by_cases hsh : isShort a.env.seed.wCell sd a.bitLen = true
  · simp only [hsh, Bool.toNat_true, ↓reduceIte]
    split_ifs <;> rfl
  · have hsh' : isShort a.env.seed.wCell sd a.bitLen = false := Bool.eq_false_iff.mpr hsh
    simp only [hsh', Bool.toNat_false, zero_ne_one, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> rfl

/-- Zero-work exact-basis realization of `readRmwPlanProg`. -/
theorem realizes_readRmwPlan {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (readRmwPlanProg tab) WordEncoding.encode WordEncoding.encode
      (ReadRmwPlanPre tab) (fun _ _ => 0) := by
  have hinfo := realizes_readSwapInfo (σ := σ) tab
  have hmask := Store.Realizes.lowMask (σ := σ)
  realize
  all_goals
    obtain ⟨totalBits, sd, hw_eq, hv, hrep, hM⟩ := h
    subst hw_eq
    have hv1 := hv.1
    have hwc := hv1.wCell_le_w
    have hwcell_pos : 0 < d.env.seed.wCell :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) hv1.two_le_wCell
    have hT : d.bitLen % d.env.seed.wCell < d.env.seed.wCell :=
      Nat.mod_lt _ hwcell_pos
    try dsimp only [SwapInfo.ofSeed, Cslib.DataStructure.Succinct.RandomSwap.wordLen]
  all_goals first
    | exact ⟨totalBits, sd, rfl, hv, hrep, hM⟩
    | exact hwcell_pos.ne'
    | exact hwc
    | exact hT.le.trans hwc
    | exact Nat.one_lt_two_pow hv1.w_pos.ne'
    | exact Nat.xor_lt_two_pow
        ((Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
          (Nat.pow_le_pow_right (by decide) hwc))
        ((Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
          (Nat.pow_le_pow_right (by decide) (hT.le.trans hwc)))

/-- Pure-register, overflow-free fast-resize predicate from precomputed scale indices and
short-tail flags, testing `M' = M + 1` and `M = M' + 1` via guarded subtraction. -/
def fastFlagProg {ι : Type u} {σ : AddressSpaceSig ι} (a : FastFlagArgs) : Store.Prog σ ℕ :=
  if a.oldScale = a.newScale then
    if a.oldShort = a.newShort then
      pure 1
    else do
      let t0 ← pure (a.oldLen % a.wCell)
      if a.oldLen < a.newLen then
        if a.newLen - a.oldLen = 1 then
          if t0 = a.wCell - 1 then pure 1 else pure 0
        else
          pure 0
      else if a.newLen < a.oldLen then
        if a.oldLen - a.newLen = 1 then
          if t0 = 0 then pure 1 else pure 0
        else
          pure 0
      else
        pure 0
  else
    pure 0

/-- `fastFlagProg` equals `pure (isFastResize wCell sd M M').toNat` on seed-derived inputs. -/
theorem fastFlagProg_eq {ι : Type u} {σ : AddressSpaceSig ι} {wCell K : ℕ}
    (sd : Seed wCell K) (M M' : ℕ) :
    fastFlagProg (σ := σ)
      ⟨wCell, M, M', (sd.scaleIdx (M / wCell)).val, (sd.scaleIdx (M' / wCell)).val,
        (isShort wCell sd M).toNat, (isShort wCell sd M').toNat⟩ =
      pure (isFastResize wCell sd M M').toNat := by
  simp only [fastFlagProg, isFastResize, pure_bind]
  by_cases hsc : (sd.scaleIdx (M / wCell)).val = (sd.scaleIdx (M' / wCell)).val
  · have hsc' : sd.scaleIdx (M / wCell) = sd.scaleIdx (M' / wCell) := Fin.ext hsc
    rw [ite_eq_left hsc]
    cases h0 : isShort wCell sd M <;> cases h1 : isShort wCell sd M'
    · simp only [Bool.toNat_false, ↓reduceIte, hsc', true_or, and_self, decide_true,
        Bool.toNat_true]
    · simp only [Bool.toNat_false, Bool.toNat_true, zero_ne_one, ↓reduceIte, hsc',
        Bool.false_eq_true, false_or, true_and]
      split_ifs <;>
        first
        | (rw [decide_eq_true (by omega)]
           rfl)
        | (rw [decide_eq_false (by omega)]
           rfl)
    · simp only [Bool.toNat_true, Bool.toNat_false, one_ne_zero, ↓reduceIte, hsc',
        Bool.true_eq_false, false_or, true_and]
      split_ifs <;>
        first
        | (rw [decide_eq_true (by omega)]
           rfl)
        | (rw [decide_eq_false (by omega)]
           rfl)
    · simp only [Bool.toNat_true, ↓reduceIte, hsc', true_or, and_self, decide_true]
  · have hsc' : sd.scaleIdx (M / wCell) ≠ sd.scaleIdx (M' / wCell) :=
      fun he => hsc (congrArg Fin.val he)
    rw [ite_eq_right hsc, decide_eq_false (fun h => hsc' h.1)]
    rfl

private theorem clientState_fastFlagProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (a : FastFlagArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (fastFlagProg a) = s := by
  simp only [fastFlagProg, pure_bind]
  split_ifs <;> rfl

private theorem cost_fastFlagProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (a : FastFlagArgs) (s : AddressSpaceStore ι) :
    Store.cost (fastFlagProg (σ := σ) a) s = 0 := by
  simp only [fastFlagProg, pure_bind]
  split_ifs <;> rfl

private theorem peak_fastFlagProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (a : FastFlagArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (fastFlagProg (σ := σ) a) s q = (s q).frontier := by
  simp only [fastFlagProg, pure_bind]
  split_ifs <;> rfl

/-- Zero-work exact-basis realization of `fastFlagProg`. -/
theorem realizes_fastFlag {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact fastFlagProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => 1 ≤ w ∧ 1 ≤ a.wCell) (fun _ _ => 0) := by
  realize
  all_goals obtain ⟨hw1, hwc⟩ := h
  all_goals first
    | exact Nat.one_lt_two_pow (by omega)
    | omega

/-- Compute `(isFastResize a.env.seed.wCell sd a.oldLen a.newLen).toNat` from port `tab`
(cost `16`). -/
def readIsFastResizeProg {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι) (a : ResizeArgs) :
    Store.Prog σ ℕ := do
  let lay0 ← readLayoutProg tab (a.env.seed, a.oldLen)
  let lay1 ← readLayoutProg tab (a.env.seed, a.newLen)
  let k0 ← readScaleIdxProg tab (a.env, a.oldLen / a.env.seed.wCell)
  let k1 ← readScaleIdxProg tab (a.env, a.newLen / a.env.seed.wCell)
  fastFlagProg ⟨a.env.seed.wCell, a.oldLen, a.newLen, k0, k1, lay0.shortFlag, lay1.shortFlag⟩

/-- Exact-basis precondition for `readIsFastResizeProg`. -/
@[expose] def ReadIsFastResizePre {ι : Type u} (tab : ι) (w : ℕ) (a : ResizeArgs)
    (s : AddressSpaceStore ι) : Prop :=
  ReadSwapInfoPre tab w (a.env, a.oldLen) s ∧ a.newLen / a.env.seed.wCell ≤ a.env.maxLen

/-- `readIsFastResizeProg` leaves the store unchanged. -/
theorem clientState_readIsFastResizeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (tab : ι) (a : ResizeArgs) (s : AddressSpaceStore ι) :
    (Store.spec σ w).clientState s (readIsFastResizeProg tab a) = s := by
  simp only [readIsFastResizeProg, StateTransitionSpec.clientState_bind,
    clientState_readLayoutProg, clientState_readScaleIdxProg, clientState_fastFlagProg]

/-- `readIsFastResizeProg` issues exactly `16` store reads. -/
theorem cost_readIsFastResizeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : ResizeArgs) (s : AddressSpaceStore ι) :
    Store.cost (readIsFastResizeProg (σ := σ) tab a) s = 16 := by
  simp only [readIsFastResizeProg, cost_bind', cost_readLayoutProg, clientState_readLayoutProg,
    cost_readScaleIdxProg, clientState_readScaleIdxProg, cost_fastFlagProg]

/-- `readIsFastResizeProg` never raises any port's peak frontier. -/
theorem peak_readIsFastResizeProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (tab : ι) (a : ResizeArgs) (s : AddressSpaceStore ι) (q : ι) :
    Store.peak (readIsFastResizeProg (σ := σ) tab a) s q = (s q).frontier := by
  simp only [readIsFastResizeProg, peak_bind', peak_readLayoutProg, clientState_readLayoutProg,
    peak_readScaleIdxProg, clientState_readScaleIdxProg, peak_fastFlagProg, Nat.max_self]

/-- Paired `ReadIsFastResizePre` and `StoreTriple` for `readIsFastResizeProg` at cost `16`. -/
theorem readIsFastResizeProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {w totalBits : ℕ} {s : AddressSpaceStore ι} (tab : ι) {a : ResizeArgs}
    {sd : Seed a.env.seed.wCell a.env.seed.maxScale}
    (hw_eq : a.env.seed.w = w) (hv : a.env.Valid totalBits (s tab).frontier)
    (htab_mem : ∀ addr < (s tab).frontier, Fits w ((s tab).mem addr))
    (hrep : SwapRep a.env sd (s tab).mem)
    (hM₀ : a.oldLen / a.env.seed.wCell ≤ a.env.maxLen)
    (hM₁ : a.newLen / a.env.seed.wCell ≤ a.env.maxLen) :
    ReadIsFastResizePre tab w a s ∧
      StoreTriple (σ := σ) w s (readIsFastResizeProg tab a) 16 (StoreFootprint.only ∅) fun r s' =>
        r = (isFastResize a.env.seed.wCell sd a.oldLen a.newLen).toNat ∧ s' = s := by
  refine ⟨⟨⟨totalBits, sd, hw_eq, hv, hrep, hM₀⟩, hM₁⟩, ?_⟩
  subst hw_eq
  dsimp only [readIsFastResizeProg]
  refine StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 12) Set.Subset.rfl
    (readLayoutProg_storeTriple (σ := σ) tab (M := a.oldLen) rfl hv.1 htab_mem hrep.1).2
    (StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 8) Set.Subset.rfl
      (readLayoutProg_storeTriple (σ := σ) tab (M := a.newLen) rfl hv.1 htab_mem hrep.1).2
      (StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 4) Set.Subset.rfl
        (readScaleIdxProg_storeTriple (σ := σ) tab (L := a.oldLen / a.env.seed.wCell)
          rfl hv htab_mem hrep hM₀).2
        (StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 0) Set.Subset.rfl
          (readScaleIdxProg_storeTriple (σ := σ) tab (L := a.newLen / a.env.seed.wCell)
            rfl hv htab_mem hrep hM₁).2
          (by
            dsimp only [LayoutInfo.ofSeed]
            rw [fastFlagProg_eq]
            exact StoreTriple.pure ⟨rfl, rfl⟩)
          le_rfl) le_rfl) le_rfl) le_rfl

private def readIsFastResizeProgAux {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (a : ResizeArgs) : Store.Prog σ ℕ := do
  let lay0 ← readLayoutProg tab (a.env.seed, a.oldLen)
  let lay1 ← readLayoutProg tab (a.env.seed, a.newLen)
  let L0 ← pure (a.oldLen / a.env.seed.wCell)
  let k0 ← readScaleIdxProg tab (a.env, L0)
  let L1 ← pure (a.newLen / a.env.seed.wCell)
  let k1 ← readScaleIdxProg tab (a.env, L1)
  fastFlagProg ⟨a.env.seed.wCell, a.oldLen, a.newLen, k0, k1, lay0.shortFlag, lay1.shortFlag⟩

private theorem readIsFastResizeProgAux_eq {ι : Type u} {σ : AddressSpaceSig ι} (tab : ι)
    (a : ResizeArgs) : readIsFastResizeProgAux (σ := σ) tab a = readIsFastResizeProg tab a := by
  dsimp only [readIsFastResizeProgAux, readIsFastResizeProg]
  simp only [pure_bind]

/-- Zero-work exact-basis realization of `readIsFastResizeProg`. -/
theorem realizes_readIsFastResize {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} (tab : ι) :
    Store.Realizes σ .exact (readIsFastResizeProg tab) WordEncoding.encode WordEncoding.encode
      (ReadIsFastResizePre tab) (fun _ _ => 0) := by
  have hlay := realizes_readLayout (σ := σ) tab
  have hsc := realizes_readScaleIdx (σ := σ) tab
  have hff := realizes_fastFlag (σ := σ)
  have haux : Store.Realizes σ .exact (readIsFastResizeProgAux tab) WordEncoding.encode
      WordEncoding.encode (ReadIsFastResizePre tab) (fun _ _ => 0) := by
    realize
    all_goals
      obtain ⟨⟨totalBits, sd, hw_eq, hv, hrep, hM₀⟩, hM₁⟩ := h
      subst hw_eq
      try (repeat rw [clientState_readLayoutProg])
      try (repeat rw [clientState_readScaleIdxProg])
    all_goals first
      | exact ⟨totalBits, sd, rfl, hv.1, hrep.1⟩
      | exact ⟨totalBits, sd, rfl, hv, hrep, hM₀⟩
      | exact ⟨totalBits, sd, rfl, hv, hrep, hM₁⟩
      | exact (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.1.two_le_wCell).ne'
      | exact hv.1.w_pos
      | exact Nat.le_trans (by decide : 1 ≤ 2) hv.1.two_le_wCell
  exact haux.congr (readIsFastResizeProgAux_eq tab)

/-- Boundary non-vacuity witness at `w = 3`, `wCell = 2`, `K = 0`, `Lm = 0`:
`totalBitsOf 2 0 0 ≤ 5 < 2 ^ 3` and `packedWords 5 1 3 = 4 ≤ 2 ^ 3`. -/
private example : (SwapEnv.mkCanonical 3 0 2 0 0 0).Valid 5 4 := by
  have hh : hdrBitsOf 2 ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  have hl : logBitsOf 0 ≤ 1 := Nat.clog_le_of_le_pow (by
    rw [Nat.log_zero_right]
    decide)
  refine SwapEnv.mkCanonical_valid (by decide) (by decide) (by decide) ?_
    (show 5 < 2 ^ 3 by decide) (by decide) (by decide)
  dsimp only [totalBitsOf, seedBitsOf, logTableBitsOf]
  omega

/-- Non-degenerate witness at `w = wCell = 192, K = 4, Lm = 20`: `totalBitsOf 192 4 20 ≤ 129`,
`packedWords 129 1 192 = 3 ≤ 2 ^ 192`, and `PlanWords.toRmwPlan_ofRmwPlan` holds. -/
private example (sd : Seed 192 4) :
    (SwapEnv.mkCanonical 192 0 192 4 20 0).Valid 129 3 ∧
      (PlanWords.ofRmwPlan (rmwPlan 192 sd 500 1)).toRmwPlan = rmwPlan 192 sd 500 1 := by
  have hh : hdrBitsOf 192 ≤ 8 := Nat.clog_le_of_le_pow (by decide)
  have hl : logBitsOf 20 ≤ 3 := Nat.clog_le_of_le_pow (by
    rw [show Nat.log 2 20 = 4 by decide]
    decide)
  have hpow : (3 : ℕ) ≤ 2 ^ 192 :=
    Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨SwapEnv.mkCanonical_valid (by decide) le_rfl (by decide) ?_
    (Nat.lt_of_lt_of_le (by decide : 129 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
    ?_ ?_, PlanWords.toRmwPlan_ofRmwPlan _⟩
  · dsimp only [totalBitsOf, seedBitsOf, logTableBitsOf]
    omega
  · rw [show packedWords 129 1 192 = 3 by decide]
  · rw [show packedWords 129 1 192 = 3 by decide]
    exact hpow

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
