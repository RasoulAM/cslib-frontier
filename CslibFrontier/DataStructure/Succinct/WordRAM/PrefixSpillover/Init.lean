/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.PrefixSpillover
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.NatLog

/-!
# Word-RAM Prefix-Sum Spillover and `kPref` Table Builders

This module provides deterministic, flat-memory, frontier-bounded (`RealizesBounded .exact`,
`work = 0`, `¬ReadsWidth`) initialization routines for the bit-packed tables in
`CslibFrontier.DataStructure.Succinct.WordRAM.PrefixSpillover`
([LiLiangYuZhou2024, Section 4.3, Lemma 4.4 and Claim 4.5], `arXiv:2310.20536v1`, PDF pp. 19–21 /
printed pp. 18–20):

* `buildPrefixTableProg` reads `mC` and `kC` from configurable bit-slices in the shared bitstream,
  computes `mMax` in one scan (`2 * m` ops), fills `mRem`, `off`, and `decTab` (via `fillBitsProg`)
  in a second pass (`12 * m + 4 * Z` ops), computes `mStar = Spillover.memBits Z r` via
  `natLog2Prog` (`0` memory ops, with local `Nat.log 2 q + 2` work absorbed into `fillPrefixProg`)
  and `kStar = Spillover.spillUniv Z r` without overflow (using `((Z - 1) >>> mStar) + 1` for
  `Z > 0`), and returns `PrefixSummary.ofParams r slack mC kC` in at most
  `buildPrefixCost m Z = 14 * m + 4 * Z` memory operations with exact `PrefixEnv.PreservesOutside`
  framing.
* `buildKPrefProg` reads a `B`-entry radix slice, fills `kPref[0..B)`, and returns the full product
  `∏ j, rad j` in at most `6 * B` memory operations with exact `PreservesBitsOutside` framing.

Both builders keep `work = 0` so callers can invoke them inside `forRangeProg` or
`forRangeFoldProg` loop bodies that also perform at least one unconditional memory op (since the
builders execute `0` memory ops when `numLabels = 0` or `branches = 0`) and lift them onto a
writable table port via `Store.Realizes.of_realizesBounded`. (The generic `PowTableRep` /
`buildPowTableProg` builder lives in `CslibFrontier.DataStructure.Succinct.WordRAM.BitTable`.)

## Relation to the source and scope

The bit-packed `PrefixEnv`/`KPrefEnv` layouts and these deterministic flat-memory builders
(`buildPrefixTableProg`, `buildKPrefProg`) are original Word-RAM infrastructure realizing
`CslibFrontier.DataStructure.Succinct.PrefixSpillover`
([LiLiangYuZhou2024, Section 4.3, Lemma 4.4 and Claim 4.5], `arXiv:2310.20536v1`, PDF pp. 19–21 /
printed pp. 18–20):

* Independent exact-packing formulation with no auxiliary probability distribution `p` (the paper
  states Lemma 4.4 and Claim 4.5 without proof).
* Direct-lookup decode table `decTab` of `zCap ≥ Z` entries with `O(m + Z)` build cost (`14 * m +
  4 * Z` memory ops), rather than `O(|X| * r * max K(x))` words.
* Single-word bounds `Z ≤ zCap < 2 ^ offBits ≤ 2 ^ w` and `totalBits < 2 ^ w`, so the paper's
  literal `slack = w` is unsatisfiable when `w ≤ mMax mC` and an active label attains `mMax mC`
  (since `two_pow_le_totalSize` then forces `2 ^ w ≤ Z`).

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixBuildEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encPrefixBuildEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixBuildEnv.mCEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixBuildEnv.kCEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.PrefixBuildEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.InputRep`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.buildPrefixCost`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.buildPrefixTableProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.BuildPrefixPre`: sixteen-word
  prefix-table build descriptor, input representation, `O(m + Z)` cost bound, builder, and
  `Basis.exact` precondition.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefBuildEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.encKPrefBuildEnv`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefBuildEnv.radEndBit`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.KPrefBuildEnv.Valid`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.RadRep`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.buildKPrefProg`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.BuildKPrefPre`: seven-word `kPref` build
  descriptor, input radix representation, `O(B)` builder, and `Basis.exact` precondition.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.buildPrefixTableProg_framedTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizesBounded_buildPrefixTable`: framed
  triple (cost `14 * m + 4 * Z`) and zero-work frontier-bounded realization of
  `buildPrefixTableProg`.
* `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.buildKPrefProg_framedTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover.realizesBounded_buildKPref`: framed triple
  (cost `6 * B`) and zero-work frontier-bounded realization of `buildKPrefProg`.

## Implementation notes

The second pass of `buildPrefixTableProg` uses `iterate` with `iterate_potential_spec` (potential
`4 * (Z - curOff)`) so variable-length `fillBitsProg` runs telescope to `12 * m + 4 * Z`. In
`realizesBounded_buildPrefixTable`, the `Nat.log 2 q + 2` register work of `natLog2Prog q` is
absorbed by `RealizesBounded.mono_mul` against
`4 * Z ≤ memoryCost (fillPrefixProg (b, mFix))` (since `q ≤ Z`, and `+ 1` in the `RealizesBounded`
budget absorbs the `+ 2` additive term).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
  (`arXiv:2310.20536v1`)
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover

open Cslib.WordRAM (Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Succinct.PrefixSpillover
  (mMax mRem mRem_le blockSize totalSize off off_zero off_succ off_add_blockSize_le decTab
    decTab_eq_iff kPref kPref_zero kPref_succ)
open scoped BigOperators

/-! ## Prefix-spillover table builder -/

/-- Sixteen-word descriptor for `buildPrefixTableProg`, pairing an output `PrefixEnv` with input
`mC` and `kC` bit-slices in the same bitstream plus spillover parameter `r` and slack `s`. -/
structure PrefixBuildEnv where
  /-- Output `(off, mRem, decTab)` table descriptor. -/
  tab : PrefixEnv
  /-- Starting bit offset of the `numLabels`-entry `mC` input slice. -/
  mCBase : ℕ
  /-- Bit width of each `mC` entry. -/
  mCBits : ℕ
  /-- Starting bit offset of the `numLabels`-entry `kC` input slice. -/
  kCBase : ℕ
  /-- Bit width of each `kC` entry. -/
  kCBits : ℕ
  /-- Spillover parameter `r` (may be `0`, matching `Spillover.memBits`). -/
  spillParam : ℕ
  /-- Prefix-cut slack `s` in `mFix = mMax - s`. -/
  slack : ℕ
  deriving DecidableEq

/-- Faithful sixteen-word encoding of `PrefixBuildEnv`. -/
word_enc_structure encPrefixBuildEnv : PrefixBuildEnv where
  tab : encPrefixEnv, mCBase : wordWords, mCBits : wordWords,
  kCBase : wordWords, kCBits : wordWords, spillParam : wordWords, slack : wordWords

instance : WordEncoding PrefixBuildEnv := ⟨16, encPrefixBuildEnv⟩

namespace PrefixBuildEnv

/-- Exclusive ending bit offset of the `mC` input slice. -/
@[expose] def mCEndBit (b : PrefixBuildEnv) : ℕ := b.mCBase + b.tab.numLabels * b.mCBits

/-- Exclusive ending bit offset of the `kC` input slice. -/
@[expose] def kCEndBit (b : PrefixBuildEnv) : ℕ := b.kCBase + b.tab.numLabels * b.kCBits

/-- Validity and slice-disjointness predicate for `PrefixBuildEnv`. The two read-only input slices
`mC` and `kC` must be disjoint from the three output slices, which must be pairwise disjoint. -/
structure Valid (totalBits : ℕ) (b : PrefixBuildEnv) (frontier : ℕ) : Prop where
  /-- Output `PrefixEnv` is valid inside `totalBits` and `frontier`. -/
  tab_valid : b.tab.Valid totalBits frontier
  /-- `mC` entry width is positive. -/
  mCBits_pos : 0 < b.mCBits
  /-- Each `mC` entry fits in one CPU word. -/
  mCBits_le_w : b.mCBits ≤ b.tab.w
  /-- `kC` entry width is positive. -/
  kCBits_pos : 0 < b.kCBits
  /-- Each `kC` entry fits in one CPU word. -/
  kCBits_le_w : b.kCBits ≤ b.tab.w
  /-- The `mC` slice ends within `totalBits`. -/
  mCEnd_le : b.mCEndBit ≤ totalBits
  /-- The `kC` slice ends within `totalBits`. -/
  kCEnd_le : b.kCEndBit ≤ totalBits
  /-- Every remainder width `mRem ≤ slack` fits in `tab.remBits` bits. -/
  slack_lt_remBits : b.slack < 2 ^ b.tab.remBits
  /-- The three output slices `off`, `mRem`, and `decTab` are pairwise disjoint. -/
  out_disj : b.tab.SlicesDisjoint
  /-- The `mC` input slice is disjoint from all three output slices. -/
  mC_disj : b.tab.DisjointFrom b.mCBase b.mCEndBit
  /-- The `kC` input slice is disjoint from all three output slices. -/
  kC_disj : b.tab.DisjointFrom b.kCBase b.kCEndBit

end PrefixBuildEnv

/-- Representation predicate asserting that `mem` holds the input arrays `mC` and `kC` at the
input slices of `b`. -/
@[expose] def InputRep (b : PrefixBuildEnv) (mC kC : Fin b.tab.numLabels → ℕ)
    (mem : ℕ → ℕ) : Prop :=
  (∀ x : Fin b.tab.numLabels,
    readBitsAt b.tab.streamBase (b.mCBase + x.val * b.mCBits) b.mCBits b.tab.w mem = mC x) ∧
  (∀ x : Fin b.tab.numLabels,
    readBitsAt b.tab.streamBase (b.kCBase + x.val * b.kCBits) b.kCBits b.tab.w mem = kC x)

/-- Memory-operation cost bound `14 * m + 4 * Z` for `buildPrefixTableProg`. -/
@[expose] def buildPrefixCost (m Z : ℕ) : ℕ :=
  14 * m + 4 * Z

private def scanMaxBody : (PrefixBuildEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((b, x), acc) => do
    let pos ← pure (b.mCBase + x * b.mCBits)
    let mc ← readBitsAtGenProg ⟨b.tab.streamBase, pos, b.mCBits, b.tab.w⟩
    if acc < mc then pure mc else pure acc

private def scanMaxProg (b : PrefixBuildEnv) : Memory.Prog ℕ :=
  forRangeFoldProg scanMaxBody b b.tab.numLabels 0

private def ScanMaxBodyPre (w : ℕ) : (PrefixBuildEnv × ℕ) × ℕ → Memory.State → Prop
  | ((b, x), _), s =>
    ∃ totalBits, b.tab.w = w ∧ b.Valid totalBits s.frontier ∧ x < b.tab.numLabels

private theorem bitSlice_bounds {w totalBits sliceBase count width idx : ℕ}
    (hidx : idx < count) (hw_pos : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits) (hfit : Fits w totalBits) :
    sliceBase + idx * width < totalBits ∧ Fits w (sliceBase + idx * width) := by
  have hlt := slicePos_lt hidx hw_pos hend
  have htb : totalBits < 2 ^ w := hfit
  exact ⟨hlt, by
    change sliceBase + idx * width < 2 ^ w
    omega⟩

private theorem slice_fits_and_pre {w totalBits w' base sliceBase count width idx : ℕ}
    {s : Memory.State} (hw_eq : w' = w) (hw_pos : 0 < w') (hkw : width ≤ w')
    (hidx : idx < count) (hw_lt : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits) (hfit : Fits w' totalBits)
    (hfr : base + packedWords totalBits 1 w' ≤ s.frontier) :
    Fits w (sliceBase + idx * width) ∧
      BitAccessPre w ⟨base, sliceBase + idx * width, width, w'⟩ s :=
  ⟨hw_eq ▸ (bitSlice_bounds hidx hw_lt hend hfit).2,
    totalBits, hw_eq, hw_eq ▸ hw_pos, hw_eq ▸ hkw,
    (bitSlice_bounds hidx hw_lt hend hfit).1, hw_eq ▸ hfr⟩

private theorem prefixSlice_pre {w totalBits sliceBase count width idx : ℕ}
    {e : PrefixEnv} {s : Memory.State} (hw_eq : e.w = w) (hv : e.Valid totalBits s.frontier)
    (hkw : width ≤ e.w) (hidx : idx < count) (hw_lt : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits) :
    Fits w (sliceBase + idx * width) ∧
      BitAccessPre w ⟨e.streamBase, sliceBase + idx * width, width, e.w⟩ s :=
  slice_fits_and_pre hw_eq hv.w_pos hkw hidx hw_lt hend hv.totalBits_fits hv.frontier_le

private theorem mMax_lt_two_pow {w totalBits sFrontier : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {mem : ℕ → ℕ}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits sFrontier) (hin : InputRep b mC kC mem) :
    mMax mC < 2 ^ w := by
  rw [mMax, Finset.sup_lt_iff (Nat.two_pow_pos w)]
  exact fun x _ => lt_of_lt_of_le (hin.1 x ▸ readBitsAt_lt _ _ _ _ _)
    (Nat.pow_le_pow_right (by decide) (hw_eq ▸ hv.mCBits_le_w))

private theorem realizesBounded_scanMaxBody :
    RealizesBounded .exact scanMaxBody WordEncoding.encode WordEncoding.encode
      ScanMaxBodyPre (fun _ _ => 0) := by
  unfold scanMaxBody
  realize [realizesBounded_readBitsAtGen]
  all_goals obtain ⟨totalBits, hw_eq, hv, hx⟩ := h
  all_goals
    have hs := prefixSlice_pre hw_eq hv.tab_valid hv.mCBits_le_w hx hv.mCBits_pos hv.mCEnd_le
    first | exact hs.1 | exact hs.2

private theorem bitDisjoint_slice {lo₁ hi₁ sliceBase count width i : ℕ} (hi : i < count)
    (hd : DisjointIntervals lo₁ hi₁ sliceBase (sliceBase + count * width)) :
    DisjointIntervals lo₁ hi₁ (sliceBase + i * width) (sliceBase + i * width + width) := by
  have hmul : (i + 1) * width ≤ count * width := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [DisjointIntervals] at hd ⊢
  omega

private theorem bitDisjoint_slice_left {base₁ count₁ width₁ lo₂ hi₂ k : ℕ} (hk : k < count₁)
    (hd : DisjointIntervals base₁ (base₁ + count₁ * width₁) lo₂ hi₂) :
    DisjointIntervals (base₁ + k * width₁) (base₁ + k * width₁ + width₁) lo₂ hi₂ :=
  (bitDisjoint_slice hk hd.symm).symm

private theorem readBitsAt_writeBitsAt_slice_disjoint
    {base w pos k sliceBase count width i : ℕ} {mem : ℕ → ℕ} {val : ℕ}
    (hw : 0 < w) (hi : i < count)
    (hd : DisjointIntervals pos (pos + k) sliceBase (sliceBase + count * width)) :
    readBitsAt base (sliceBase + i * width) width w (writeBitsAt base pos k w mem val) =
      readBitsAt base (sliceBase + i * width) width w mem :=
  readBitsAt_writeBitsAt_of_disjoint hw (bitDisjoint_slice hi hd) mem val

private theorem readBitsAt_writeBitsAt_same_fin
    {base w sliceBase width m k : ℕ} (hk : k < m) {mem : ℕ → ℕ} {f : Fin m → ℕ}
    (hw : 0 < w) (hval : f ⟨k, hk⟩ < 2 ^ width)
    (hprev : ∀ i : Fin m, i.val < k →
      readBitsAt base (sliceBase + i.val * width) width w mem = f i) :
    ∀ i : Fin m, i.val < k + 1 →
      readBitsAt base (sliceBase + i.val * width) width w
        (writeBitsAt base (sliceBase + k * width) width w mem (f ⟨k, hk⟩)) = f i := by
  intro i hi
  let g : ℕ → ℕ := fun j => if hj : j < m then f ⟨j, hj⟩ else 0
  have hprev' : ∀ j < k, readBitsAt base (sliceBase + j * width) width w mem = g j := fun j hj => by
    dsimp only [g]
    rw [dite_eq_left (hj.trans hk)]
    exact hprev ⟨j, hj.trans hk⟩ hj
  rw [readBitsAt_writeBitsAt_same_slice hw hval hprev' i.val hi]
  by_cases hik : i.val = k
  · rw [ite_eq_left hik]
    exact congrArg f (Fin.ext hik.symm)
  · rw [ite_eq_right hik]
    dsimp only [g]
    rw [dite_eq_left i.isLt]

private theorem readBitsAtSlice_bind {w base sliceBase count width idx totalBits c c₂ : ℕ}
    {s : Memory.State} {S : Set ℕ} {α : Type} {k : ℕ → Memory.Prog α}
    {Q : α → Memory.State → Prop} (hw : 0 < w) (hidx : idx < count) (hw_lt : 0 < width)
    (hend : sliceBase + count * width ≤ totalBits) (hfit : Fits w totalBits)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) (hc : 2 + c₂ ≤ c)
    (hk : Memory.FramedTriple w s (k (readBitsAt base (sliceBase + idx * width) width w s.mem))
      c₂ S Q) :
    Memory.FramedTriple w s
      (readBitsAtGenProg ⟨base, sliceBase + idx * width, width, w⟩ >>= k) c S Q :=
  (readBitsAtGenProg_framedTriple_bind hw base (sliceBase + idx * width) width
    (bitSlice_bounds hidx hw_lt hend hfit).1 hfr hk).mono hc fun _ _ h => h

private theorem scanMaxProg_framed {w totalBits : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {s : Memory.State}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s.frontier)
    (hin : InputRep b mC kC s.mem) :
    forRangeFoldSafe scanMaxBody ScanMaxBodyPre w b b.tab.numLabels 0 s ∧
      Memory.FramedTriple w s (scanMaxProg b) (2 * b.tab.numLabels) ∅ fun res s' =>
        res = mMax mC ∧ s' = s := by
  subst hw_eq
  let inv : ℕ → ℕ → Memory.State → Prop := fun k acc t =>
    t = s ∧ acc = (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < k).sup mC
  refine forRangeFoldProg_framed (bodySafe := ScanMaxBodyPre) inv ?_ ?_ ?_
  · refine ⟨rfl, ?_⟩
    have hempty : (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero, Finset.notMem_empty]
    rw [hempty, Finset.sup_empty]
    rfl
  · intro k hk acc t ⟨ht, hacc⟩ _
    subst ht
    refine ⟨⟨totalBits, rfl, hv, hk⟩, ?_⟩
    dsimp only [scanMaxBody]
    rw [pure_bind]
    refine readBitsAtSlice_bind hv.tab_valid.w_pos hk hv.mCBits_pos hv.mCEnd_le
      hv.tab_valid.totalBits_fits hv.tab_valid.frontier_le (c₂ := 0) le_rfl ?_
    rw [hin.1 ⟨k, hk⟩]
    have hsup : (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < k + 1).sup mC =
        if acc < mC ⟨k, hk⟩ then mC ⟨k, hk⟩ else acc := by
      have hins : (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < k) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [hins, Finset.sup_insert, ← hacc, Nat.max_def]
      split_ifs <;> omega
    by_cases hlt : acc < mC ⟨k, hk⟩
    · simp only [hlt, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, (hsup.trans (ite_eq_left hlt)).symm⟩
    · simp only [hlt, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, (hsup.trans (ite_eq_right hlt)).symm⟩
  · intro acc t ⟨ht, hacc⟩ _
    have hall : (Finset.univ.filter fun i : Fin b.tab.numLabels => i.val < b.tab.numLabels) =
        Finset.univ := Finset.filter_true_of_mem fun i _ => i.isLt
    exact ⟨hacc.trans (congrArg (fun S => Finset.sup S mC) hall), ht⟩

private theorem realizesBounded_scanMax :
    RealizesBounded .exact scanMaxProg WordEncoding.encode WordEncoding.encode
      (fun w b s => ∃ totalBits, b.tab.w = w ∧ b.Valid totalBits s.frontier)
      (fun _ _ => 0) := by
  have hfold := realizesBounded_forRangeFoldProg realizesBounded_scanMaxBody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [scanMaxBody, pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  unfold scanMaxProg
  realize [hfold]
  obtain ⟨totalBits, hw_eq, hv⟩ := h
  refine forRangeFoldSafe_of_inv (fun _ _ t => t = s) rfl fun k hk _ t ht =>
    ⟨⟨totalBits, hw_eq, ht ▸ hv, hk⟩, by
      subst ht
      rw [scanMaxBody, pure_bind, StateTransitionSpec.clientState_bind]
      rw [clientState_readBitsAtGenProg]
      split_ifs <;> rfl⟩

private def fillPrefixStep : (PrefixBuildEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((b, mFix), (x, curOff)) => do
    let pMC ← pure (b.mCBase + x * b.mCBits)
    let mc ← readBitsAtGenProg ⟨b.tab.streamBase, pMC, b.mCBits, b.tab.w⟩
    let pKC ← pure (b.kCBase + x * b.kCBits)
    let kc ← readBitsAtGenProg ⟨b.tab.streamBase, pKC, b.kCBits, b.tab.w⟩
    let mr ← if mc < mFix then pure 0 else pure (mc - mFix)
    let blk ← pure (kc <<< mr)
    let pRem ← pure (b.tab.mRemBase + x * b.tab.remBits)
    let _ ← writeBitsAtGenProg (⟨b.tab.streamBase, pRem, b.tab.remBits, b.tab.w⟩, mr)
    let pOff ← pure (b.tab.offBase + x * b.tab.offBits)
    let _ ← writeBitsAtGenProg (⟨b.tab.streamBase, pOff, b.tab.offBits, b.tab.w⟩, curOff)
    let pDec ← pure (b.tab.decBase + curOff * b.tab.codeBits)
    let _ ← fillBitsProg ((⟨b.tab.streamBase, pDec, b.tab.codeBits, b.tab.w⟩, x), blk)
    pure (x + 1, curOff + blk)

private def fillPrefixProg : PrefixBuildEnv × ℕ → Memory.Prog (ℕ × ℕ)
  | (b, mFix) => iterate fillPrefixStep (b, mFix) b.tab.numLabels (0, 0)

private def FillPrefixStepPre (w : ℕ) : (PrefixBuildEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((b, mFix), (x, curOff)), s =>
    ∃ totalBits,
      let mc := readBitsAt b.tab.streamBase (b.mCBase + x * b.mCBits) b.mCBits w s.mem
      let kc := readBitsAt b.tab.streamBase (b.kCBase + x * b.kCBits) b.kCBits w s.mem
      b.tab.w = w ∧ b.Valid totalBits s.frontier ∧ x < b.tab.numLabels ∧
        curOff + (kc <<< (mc - mFix)) ≤ b.tab.zCap

private theorem decEnd_le_of_cap {totalBits frontier curOff blk : ℕ} {e : PrefixEnv}
    (hv : e.Valid totalBits frontier) (hcap : curOff + blk ≤ e.zCap) :
    e.decBase + curOff * e.codeBits + blk * e.codeBits ≤ totalBits := by
  rw [Nat.add_assoc, ← Nat.add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _).trans hv.decEnd_le

private theorem fillPrefixStep_realize_aux {w totalBits : ℕ} {b : PrefixBuildEnv}
    {mFix x curOff : ℕ} {s : Memory.State} (hw_eq : b.tab.w = w)
    (hv : b.Valid totalBits s.frontier) (hx : x < b.tab.numLabels)
    (hcap : curOff + (readBitsAt b.tab.streamBase (b.kCBase + x * b.kCBits) b.kCBits w s.mem <<<
      (readBitsAt b.tab.streamBase (b.mCBase + x * b.mCBits) b.mCBits w s.mem - mFix)) ≤
      b.tab.zCap) :
    let mc := readBitsAt b.tab.streamBase (b.mCBase + x * b.mCBits) b.mCBits b.tab.w s.mem
    let kc := readBitsAt b.tab.streamBase (b.kCBase + x * b.kCBits) b.kCBits b.tab.w s.mem
    let blk := kc <<< (mc - mFix)
    Fits w blk ∧ Fits w (x + 1) ∧ Fits w (b.tab.decBase + curOff * b.tab.codeBits) ∧
      Fits w (curOff + blk) ∧
      b.tab.decBase + curOff * b.tab.codeBits + blk * b.tab.codeBits ≤ totalBits := by
  subst hw_eq
  intro mc kc blk
  have hz_lt := lt_of_lt_of_le hv.tab_valid.zCap_lt_offBits
    (Nat.pow_le_pow_right (by decide) hv.tab_valid.offBits_le_w)
  have hx1_lt : x + 1 < 2 ^ b.tab.w := lt_of_le_of_lt hx (lt_of_le_of_lt
    ((Nat.le_mul_of_pos_right _ hv.tab_valid.remBits_pos).trans
      ((Nat.le_add_left _ _).trans hv.tab_valid.mRemEnd_le)) hv.tab_valid.totalBits_fits)
  have htf : totalBits < 2 ^ b.tab.w := hv.tab_valid.totalBits_fits
  have hdec := decEnd_le_of_cap hv.tab_valid hcap
  have hblk : curOff + blk ≤ b.tab.zCap := hcap
  refine ⟨lt_of_le_of_lt (by omega) hz_lt, hx1_lt, lt_of_le_of_lt (by omega) htf,
    lt_of_le_of_lt (by omega) hz_lt, hdec⟩

private theorem realizesBounded_fillPrefixStep :
    RealizesBounded .exact fillPrefixStep WordEncoding.encode WordEncoding.encode
      FillPrefixStepPre (fun _ _ => 0) := by
  unfold fillPrefixStep
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen, realizesBounded_fillBits]
  all_goals obtain ⟨totalBits, hw_eq, hv, hx, hcap⟩ := h
  all_goals rcases d with ⟨⟨b, mFix⟩, ⟨x, curOff⟩⟩
  all_goals simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
    clientState_writeBitsAtGenProg] at *
  all_goals
    have tv := hv.tab_valid
    have h1 := prefixSlice_pre hw_eq tv hv.mCBits_le_w hx hv.mCBits_pos hv.mCEnd_le
    have h2 := prefixSlice_pre hw_eq tv hv.kCBits_le_w hx hv.kCBits_pos hv.kCEnd_le
    have h3 := prefixSlice_pre hw_eq tv tv.remBits_le_w hx tv.remBits_pos tv.mRemEnd_le
    have h4 := prefixSlice_pre hw_eq tv tv.offBits_le_w hx tv.offBits_pos tv.offEnd_le
    obtain ⟨ho_blk, ho_x1, ho_dec, ho_off1, ho_end⟩ := fillPrefixStep_realize_aux hw_eq hv hx hcap
    try rw [Nat.sub_eq_zero_of_le
      (Nat.le_of_lt (by assumption : _ < mFix))] at ho_blk ho_off1 ho_end
    first | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2 | exact h4.1
          | exact h4.2 | exact ho_blk | exact ho_x1 | exact ho_dec | exact ho_off1
          | exact Nat.le_of_not_lt (by assumption)
          | exact ⟨totalBits, hw_eq, hw_eq ▸ tv.codeBits_le_w, fun _ => hw_eq ▸ tv.codeBits_pos,
              ho_end, hw_eq ▸ tv.totalBits_fits, hw_eq ▸ tv.frontier_le⟩

private theorem decSlice_disjoint {e : PrefixEnv} {curOff blk x y : ℕ}
    (hmul : curOff * e.codeBits + blk * e.codeBits ≤ e.zCap * e.codeBits)
    (hd : DisjointIntervals x (x + y) e.decBase e.decEndBit) :
    DisjointIntervals x (x + y) (e.decPos curOff) (e.decPos curOff + blk * e.codeBits) := by
  dsimp only [PrefixEnv.decPos, PrefixEnv.decEndBit, DisjointIntervals] at hd ⊢
  omega

private def FillPrefixInv (b : PrefixBuildEnv)
    (mC kC : Fin b.tab.numLabels → ℕ) (s₀ : Memory.State) (k curOff : ℕ)
    (t : Memory.State) : Prop :=
  Memory.WellFormed b.tab.w t ∧ t.frontier = s₀.frontier ∧ InputRep b mC kC t.mem ∧
    (∀ i : Fin b.tab.numLabels, i.val < k →
      readBitsAt b.tab.streamBase (b.tab.mRemPos i.val) b.tab.remBits b.tab.w t.mem =
        mRem b.slack mC i) ∧
    (∀ i : Fin b.tab.numLabels, i.val < k →
      readBitsAt b.tab.streamBase (b.tab.offPos i.val) b.tab.offBits b.tab.w t.mem =
        off b.slack mC kC i) ∧
    (∀ z : Fin (totalSize b.slack mC kC), z.val < curOff →
      readBitsAt b.tab.streamBase (b.tab.decPos z.val) b.tab.codeBits b.tab.w t.mem =
        (decTab b.slack mC kC z).val) ∧
    b.tab.PreservesOutside s₀.mem t.mem

private theorem disjointFrom_slice {e : PrefixEnv} {base count width i : ℕ} (hi : i < count)
    (hd : e.DisjointFrom base (base + count * width)) :
    e.DisjointFrom (base + i * width) (base + i * width + width) := by
  obtain ⟨h1, h2, h3⟩ := hd
  exact ⟨bitDisjoint_slice_left hi h1, bitDisjoint_slice_left hi h2, bitDisjoint_slice_left hi h3⟩

private theorem fillPrefixStep_post {totalBits : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {s₀ t t₃ : Memory.State} {k : ℕ}
    (hk : k < b.tab.numLabels) (hv : b.Valid totalBits s₀.frontier)
    (hZ : totalSize b.slack mC kC ≤ b.tab.zCap)
    (hcap : off b.slack mC kC ⟨k, hk⟩ + blockSize b.slack mC kC ⟨k, hk⟩ ≤ b.tab.zCap)
    (hinv : FillPrefixInv b mC kC s₀ k (off b.slack mC kC ⟨k, hk⟩) t)
    (hwf₃ : Memory.WellFormed b.tab.w t₃) (hfr₃ : t₃.frontier = t.frontier)
    (hset₃ : ∀ i < blockSize b.slack mC kC ⟨k, hk⟩,
      readBitsAt b.tab.streamBase
        (b.tab.decPos (off b.slack mC kC ⟨k, hk⟩) + i * b.tab.codeBits) b.tab.codeBits
        b.tab.w t₃.mem = k)
    (hpres₃ : PreservesBitsOutside b.tab.streamBase b.tab.w
      (b.tab.decPos (off b.slack mC kC ⟨k, hk⟩))
      (b.tab.decPos (off b.slack mC kC ⟨k, hk⟩) + blockSize b.slack mC kC ⟨k, hk⟩ * b.tab.codeBits)
      (writeBitsAt b.tab.streamBase (b.tab.offPos k) b.tab.offBits b.tab.w
        (writeBitsAt b.tab.streamBase (b.tab.mRemPos k) b.tab.remBits b.tab.w t.mem
          (mRem b.slack mC ⟨k, hk⟩)) (off b.slack mC kC ⟨k, hk⟩)) t₃.mem) :
    FillPrefixInv b mC kC s₀ (k + 1)
      (off b.slack mC kC ⟨k, hk⟩ + blockSize b.slack mC kC ⟨k, hk⟩) t₃ := by
  dsimp only [FillPrefixInv, PrefixEnv.mRemPos, PrefixEnv.offPos, PrefixEnv.decPos] at *
  obtain ⟨_, hfr, hin, hrem_prev, hoff_prev, hdec_prev, hpres0⟩ := hinv
  have hmul_c := Nat.add_mul _ _ _ ▸ Nat.mul_le_mul_right b.tab.codeBits hcap
  obtain ⟨hd_om, hd_od, hd_md⟩ := hv.out_disj
  have hw := hv.tab_valid.w_pos
  have hpres : b.tab.PreservesOutside t.mem t₃.mem := fun x y ⟨hd1, hd2, hd3⟩ => by
    rw [hpres₃ x y (decSlice_disjoint hmul_c hd3),
      readBitsAt_writeBitsAt_of_disjoint hw (bitDisjoint_slice hk hd1).symm,
      readBitsAt_writeBitsAt_of_disjoint hw (bitDisjoint_slice hk hd2).symm]
  refine ⟨hwf₃, hfr₃.trans hfr,
    ⟨fun x => (hpres _ _ (disjointFrom_slice x.isLt hv.mC_disj)).trans (hin.1 x),
      fun x => (hpres _ _ (disjointFrom_slice x.isLt hv.kC_disj)).trans (hin.2 x)⟩,
    fun i hi => ?_, fun i hi => ?_, fun z hz => ?_,
    fun x y hd => (hpres x y hd).trans (hpres0 x y hd)⟩
  · rw [hpres₃ _ _ (decSlice_disjoint hmul_c (bitDisjoint_slice_left i.isLt hd_md)),
      readBitsAt_writeBitsAt_slice_disjoint hw i.isLt (bitDisjoint_slice_left hk hd_om)]
    exact readBitsAt_writeBitsAt_same_fin hk hw
      (lt_of_le_of_lt (mRem_le b.slack mC ⟨k, hk⟩) hv.slack_lt_remBits) hrem_prev i hi
  · rw [hpres₃ _ _ (decSlice_disjoint hmul_c (bitDisjoint_slice_left i.isLt hd_od))]
    exact readBitsAt_writeBitsAt_same_fin hk hw (lt_of_le_of_lt ((Nat.le_add_right _ _).trans
      hcap) hv.tab_valid.zCap_lt_offBits) (fun j hj => (readBitsAt_writeBitsAt_slice_disjoint
      hw j.isLt (bitDisjoint_slice hk hd_om).symm).trans (hoff_prev j hj)) i hi
  · by_cases hzl : z.val < off b.slack mC kC ⟨k, hk⟩
    · have hlt := lt_of_lt_of_le z.isLt hZ
      rw [hpres₃ _ _ (.inl ((Nat.add_assoc _ _ _).symm ▸ Nat.add_le_add_left
            (Nat.add_one_mul _ _ ▸ Nat.mul_le_mul_right b.tab.codeBits hzl) b.tab.decBase)),
          readBitsAt_writeBitsAt_slice_disjoint hw hlt (bitDisjoint_slice_left hk hd_od),
          readBitsAt_writeBitsAt_slice_disjoint hw hlt (bitDisjoint_slice_left hk hd_md)]
      exact hdec_prev z hzl
    · have hge := Nat.le_of_not_lt hzl
      have hdec := hset₃ (z.val - off b.slack mC kC ⟨k, hk⟩) (by omega)
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hge] at hdec
      exact hdec.trans (congrArg Fin.val ((decTab_eq_iff _ _ _ z ⟨k, hk⟩).mpr ⟨hge, hz⟩)).symm

private theorem ite_bind_pure {α β : Type} (c : Prop) [Decidable c] (a b : α)
    (k : α → Memory.Prog β) :
    (if c then pure a >>= k else pure b >>= k) = k (if c then a else b) := by
  split_ifs <;> rw [pure_bind]

private theorem fillPrefixStep_framed {w totalBits : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {s₀ t : Memory.State} {k : ℕ} (hk : k < b.tab.numLabels)
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s₀.frontier)
    (hZ : totalSize b.slack mC kC ≤ b.tab.zCap)
    (hinv : FillPrefixInv b mC kC s₀ k (off b.slack mC kC ⟨k, hk⟩) t) :
    let mFix := mMax mC - b.slack
    let curOff := off b.slack mC kC ⟨k, hk⟩
    let blk := blockSize b.slack mC kC ⟨k, hk⟩
    FillPrefixStepPre w ((b, mFix), (k, curOff)) t ∧
      Memory.FramedTriple w t (fillPrefixStep ((b, mFix), (k, curOff))) (12 + 4 * blk)
        (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 w))
        fun res t' =>
          res = (k + 1, curOff + blk) ∧
            FillPrefixInv b mC kC s₀ (k + 1) (curOff + blk) t' := by
  subst hw_eq
  intro mFix curOff blk
  have ⟨hwf, hfr, hin, _⟩ := hinv
  have tv := hv.tab_valid
  have hfr_t := hfr.symm ▸ tv.frontier_le
  have hcap : curOff + blk ≤ b.tab.zCap := (off_add_blockSize_le b.slack mC kC ⟨k, hk⟩).trans hZ
  refine ⟨⟨totalBits, rfl, hfr.symm ▸ hv, hk, (hin.1 ⟨k, hk⟩).symm ▸ (hin.2 ⟨k, hk⟩).symm ▸
    (Nat.shiftLeft_eq _ _).symm ▸ (hcap : curOff + kC ⟨k, hk⟩ * 2 ^ (mC ⟨k, hk⟩ - mFix) ≤ _)⟩, ?_⟩
  rw [fillPrefixStep, pure_bind]
  refine readBitsAtSlice_bind tv.w_pos hk hv.mCBits_pos hv.mCEnd_le tv.totalBits_fits hfr_t
    (c₂ := 10 + 4 * blk) (by omega) ?_
  rw [pure_bind]
  refine readBitsAtSlice_bind tv.w_pos hk hv.kCBits_pos hv.kCEnd_le tv.totalBits_fits hfr_t
    (c₂ := 8 + 4 * blk) (by omega) ?_
  rw [hin.1 ⟨k, hk⟩, hin.2 ⟨k, hk⟩, ite_bind_pure]
  have hmr : (if mC ⟨k, hk⟩ < mFix then 0 else mC ⟨k, hk⟩ - mFix) = mC ⟨k, hk⟩ - mFix := by
    split_ifs <;> omega
  simp only [pure_bind, hmr, Nat.shiftLeft_eq]
  have hwf₁ := hwf.writeBitsAt (base := b.tab.streamBase) (bitPos := b.tab.mRemPos k)
    tv.remBits_le_w (mRem b.slack mC ⟨k, hk⟩)
  refine writeBitsAtSlice_bind tv.remBits_le_w hk tv.remBits_pos tv.mRemEnd_le
    hwf hfr_t Set.Subset.rfl (c₂ := 4 + 4 * blk) (by omega) ?_
  refine writeBitsAtSlice_bind tv.offBits_le_w hk tv.offBits_pos tv.offEnd_le
    hwf₁ hfr_t Set.Subset.rfl (c₂ := 4 * blk) le_rfl ?_
  have hfill := fillBitsProg_framedTriple (a := ⟨b.tab.streamBase, b.tab.decPos curOff,
      b.tab.codeBits, b.tab.w⟩) (val := k) (count := blk) rfl tv.codeBits_le_w
    (fun _ => tv.codeBits_pos) (decEnd_le_of_cap tv hcap)
    (lt_of_lt_of_le hk tv.numLabels_le_codeBits) (hwf₁.writeBitsAt (base := b.tab.streamBase)
      (bitPos := b.tab.offPos k) tv.offBits_le_w curOff) hfr_t
  exact (FramedTriple.bind_same (hfill.mono le_rfl fun _ t₃ ⟨hwf₃, hfr₃, hset₃, hpres₃⟩ =>
    FramedTriple.pure ⟨rfl, fillPrefixStep_post hk hv hZ hcap hinv hwf₃ hfr₃ hset₃ hpres₃⟩)).mono
    (Nat.add_zero _).le fun _ _ h => h

private theorem offAt_succ_eq {m : ℕ} (slack : ℕ) (mC kC : Fin m → ℕ)
    {k : ℕ} (hk : k < m) :
    off slack mC kC ⟨k, hk⟩ + blockSize slack mC kC ⟨k, hk⟩ =
      if hk1 : k + 1 < m then off slack mC kC ⟨k + 1, hk1⟩ else totalSize slack mC kC := by
  by_cases hk1 : k + 1 < m
  · rw [dite_eq_left hk1, off_succ hk1]
  · rw [dite_eq_right hk1, totalSize, off, Cslib.Packing.offset_id_eq_sum,
      ← Fin.sum_congr' (blockSize slack mC kC) (by omega : k + 1 = m), Fin.sum_univ_castSucc]
    rfl

private theorem fillPrefixProg_framed {w totalBits : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {s : Memory.State}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s)
    (hin : InputRep b mC kC s.mem) (hZ : totalSize b.slack mC kC ≤ b.tab.zCap) :
    let mFix := mMax mC - b.slack
    let Z := totalSize b.slack mC kC
    iterationSafe fillPrefixStep FillPrefixStepPre w (b, mFix) b.tab.numLabels (0, 0) s ∧
      Memory.FramedTriple w s (fillPrefixProg (b, mFix)) (12 * b.tab.numLabels + 4 * Z)
        (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 w)) fun res s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          res = (b.tab.numLabels, Z) ∧
          PrefixRep b.tab b.slack mC kC s'.mem ∧
          b.tab.PreservesOutside s.mem s'.mem := by
  subst hw_eq
  intro mFix Z
  let offAt : ℕ → ℕ := fun k => if hk : k < b.tab.numLabels then off b.slack mC kC ⟨k, hk⟩ else Z
  obtain ⟨hsafe, hvh, hcost, hmod, hres_end, hoff_end, hwf_end, hfr_end, _, hrem_end, hoff_tbl,
    hdec_end, hpres_end⟩ := iterate_potential_spec fillPrefixStep FillPrefixStepPre b.tab.w
    (b, mFix) 12 b.tab.numLabels
    (fun k p t => p.1 = k ∧ p.2 = offAt k ∧ FillPrefixInv b mC kC s k p.2 t)
    (fun _ (_, curOff) _ => 4 * (Z - curOff))
    (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 b.tab.w))
    (fun k hk (x, curOff) t ⟨hx_eq, hco_eq, hinv⟩ => by
      obtain rfl : k = x := hx_eq.symm
      have hco : curOff = off b.slack mC kC ⟨k, hk⟩ := hco_eq.trans (dite_eq_left hk)
      obtain ⟨hsafe, hft⟩ := fillPrefixStep_framed hk rfl hv hZ (hco ▸ hinv)
      obtain ⟨hvh, _, hmod, hres, hinv'⟩ := framedTriple_iff_realization.mp hft
      have hblk_le := off_add_blockSize_le b.slack mC kC ⟨k, hk⟩
      dsimp only [mFix]
      rw [hco, hres]
      exact ⟨hsafe, hvh, by omega, hmod, rfl, offAt_succ_eq b.slack mC kC hk, hinv'⟩)
    (0, 0) s ⟨rfl, symm <| dite_eq_iff.mpr (Or.imp (fun h0 => ⟨h0, off_zero h0 b.slack mC kC⟩)
      (fun h0 => ⟨h0, Finset.sum_eq_zero fun (i : Fin _) _ => absurd i.isLt (by omega)⟩) (em _)),
      hwf, rfl, hin, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
      fun _ _ _ => rfl⟩
  have hcur_end : offAt b.tab.numLabels = Z := dite_eq_right (lt_irrefl _)
  exact ⟨hsafe, framedTriple_iff_realization.mpr ⟨hvh, by
      dsimp only [fillPrefixProg] at hcost ⊢
      omega,
    hmod, hwf_end, hfr_end, Prod.ext hres_end (hoff_end.trans hcur_end),
    ⟨hZ, fun x => hoff_tbl x x.isLt, fun x => hrem_end x x.isLt,
      fun z => hdec_end z (hoff_end.trans hcur_end ▸ z.isLt)⟩, hpres_end⟩⟩

private theorem realizesBounded_fillPrefix :
    RealizesBounded .exact fillPrefixProg WordEncoding.encode WordEncoding.encode
      (fun w (b, mFix) s =>
        iterationSafe fillPrefixStep FillPrefixStepPre w (b, mFix) b.tab.numLabels (0, 0) s)
      (fun _ _ => 0) := by
  unfold fillPrefixProg
  realize [RealizesBounded.iterate₀ WordEncoding.encode WordEncoding.encode
    realizesBounded_fillPrefixStep fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => by
      rw [fillPrefixStep, pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega]
  exact h

private theorem four_mul_fillPrefix_le (b : PrefixBuildEnv) (mFix n i curOff : ℕ)
    (s : Memory.State) :
    4 * ((Memory.spec 0).clientResult s (iterate fillPrefixStep (b, mFix) n (i, curOff))).2 ≤
      4 * curOff + memoryCost (iterate fillPrefixStep (b, mFix) n (i, curOff)) s := by
  induction n generalizing i curOff s with
  | zero =>
    rw [iterate, StateTransitionSpec.clientResult_pure, memoryCost_pure, Nat.add_zero]
  | succ n ih =>
    change 4 * ((Memory.spec 0).clientResult s
        (fillPrefixStep ((b, mFix), (i, curOff)) >>= iterate fillPrefixStep (b, mFix) n)).2 ≤
      4 * curOff + memoryCost
        (fillPrefixStep ((b, mFix), (i, curOff)) >>= iterate fillPrefixStep (b, mFix) n) s
    rw [StateTransitionSpec.clientResult_bind, memoryCost_bind']
    let r₁ := (Memory.spec 0).clientResult s (fillPrefixStep ((b, mFix), (i, curOff)))
    let s₁ := (Memory.spec 0).clientState s (fillPrefixStep ((b, mFix), (i, curOff)))
    have hr2 : r₁.2 = curOff +
        (readBitsAt b.tab.streamBase (b.kCBase + i * b.kCBits) b.kCBits b.tab.w s.mem <<<
          (if readBitsAt b.tab.streamBase (b.mCBase + i * b.mCBits) b.mCBits b.tab.w s.mem < mFix
            then 0
            else readBitsAt b.tab.streamBase (b.mCBase + i * b.mCBits) b.mCBits b.tab.w s.mem -
              mFix)) := by
      dsimp only [r₁, fillPrefixStep]
      simp only [pure_bind, StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
        clientState_readBitsAtGenProg]
      by_cases hlt :
          readBitsAt b.tab.streamBase (b.mCBase + i * b.mCBits) b.mCBits b.tab.w s.mem < mFix
      · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
      · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
    have hcost : 12 + 4 * (r₁.2 - curOff) ≤
        memoryCost (fillPrefixStep ((b, mFix), (i, curOff))) s := by
      rw [hr2, Nat.add_sub_cancel_left]
      dsimp only [fillPrefixStep]
      simp only [pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg,
        clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg]
      by_cases hlt :
          readBitsAt b.tab.streamBase (b.mCBase + i * b.mCBits) b.mCBits b.tab.w s.mem < mFix
      · simp only [hlt, ↓reduceIte, memoryCost_bind', memoryCost_writeBitsAtGenProg,
          memoryCost_fillBitsProg, memoryCost_pure]
        omega
      · simp only [hlt, ↓reduceIte, memoryCost_bind', memoryCost_writeBitsAtGenProg,
          memoryCost_fillBitsProg, memoryCost_pure]
        omega
    have hih := ih r₁.1 r₁.2 s₁
    change 4 * ((Memory.spec 0).clientResult s₁
        (iterate fillPrefixStep (b, mFix) n (r₁.1, r₁.2))).2 ≤
      4 * r₁.2 + memoryCost (iterate fillPrefixStep (b, mFix) n (r₁.1, r₁.2)) s₁ at hih
    have hre : ((Memory.spec 0).clientResult s₁ (iterate fillPrefixStep (b, mFix) n r₁)) =
        (Memory.spec 0).clientResult s₁ (iterate fillPrefixStep (b, mFix) n (r₁.1, r₁.2)) := rfl
    have hme : memoryCost (iterate fillPrefixStep (b, mFix) n r₁) s₁ =
        memoryCost (iterate fillPrefixStep (b, mFix) n (r₁.1, r₁.2)) s₁ := rfl
    rw [hre, hme]
    omega

/-- Build `mRem`, `off`, and `decTab` from input slices `mC` and `kC`, returning
`PrefixSummary.ofParams b.spillParam b.slack mC kC`. -/
def buildPrefixTableProg (b : PrefixBuildEnv) : Memory.Prog PrefixSummary := do
  let mm ← scanMaxProg b
  let mFix ← if mm < b.slack then pure 0 else pure (mm - b.slack)
  let res ← fillPrefixProg (b, mFix)
  let Z ← pure res.2
  let q ← if b.spillParam = 0 then pure 0 else pure (Z / b.spillParam)
  let mStar ← natLog2Prog q
  let kStar ← if Z = 0 then pure 0 else pure (((Z - 1) >>> mStar) + 1)
  pure ⟨mm, mFix, Z, kStar, mStar⟩

/-- Exact-basis precondition for `buildPrefixTableProg`. -/
@[expose] def BuildPrefixPre (w : ℕ) (b : PrefixBuildEnv) (s : Memory.State) : Prop :=
  ∃ (totalBits : ℕ) (mC kC : Fin b.tab.numLabels → ℕ),
    b.tab.w = w ∧ b.Valid totalBits s.frontier ∧
      InputRep b mC kC s.mem ∧ totalSize b.slack mC kC ≤ b.tab.zCap

/-- Framed triple for `buildPrefixTableProg` at cost `buildPrefixCost m Z = 14 * m + 4 * Z`,
establishing `PrefixRep`, returning `PrefixSummary.ofParams`, and preserving `Memory.WellFormed`,
the frontier, and every bit slice disjoint from `off`, `mRem`, and `decTab`. -/
theorem buildPrefixTableProg_framedTriple {w totalBits : ℕ} {b : PrefixBuildEnv}
    {mC kC : Fin b.tab.numLabels → ℕ} {s : Memory.State}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s)
    (hin : InputRep b mC kC s.mem) (hZ : totalSize b.slack mC kC ≤ b.tab.zCap) :
    Memory.FramedTriple w s (buildPrefixTableProg b)
      (buildPrefixCost b.tab.numLabels (totalSize b.slack mC kC))
      (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 w)) fun res s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        res = PrefixSummary.ofParams b.spillParam b.slack mC kC ∧
        PrefixRep b.tab b.slack mC kC s'.mem ∧
        b.tab.PreservesOutside s.mem s'.mem := by
  subst hw_eq
  let mFix := mMax mC - b.slack
  let Z := totalSize b.slack mC kC
  let q := Z / b.spillParam
  have hm_eq : (if mMax mC < b.slack then 0 else mMax mC - b.slack) = mFix := by
    split_ifs
    · omega
    · omega
  have hq_eq : (if b.spillParam = 0 then 0 else Z / b.spillParam) = q := by
    split_ifs with h0
    · simp only [q, h0, Nat.div_zero]
    · rfl
  have hk_eq : (if Z = 0 then 0 else ((Z - 1) >>> Spillover.memBits Z b.spillParam) + 1) =
      Spillover.spillUniv Z b.spillParam := by
    by_cases hZ0 : Z = 0
    · simp only [hZ0, ↓reduceIte, Spillover.spillUniv, Spillover.memBits, Nat.zero_div,
        Nat.log_zero_right, pow_zero, Nat.add_sub_cancel, Nat.zero_div]
    · rw [ite_eq_right hZ0, Nat.shiftRight_eq_div_pow]
      dsimp only [Spillover.spillUniv]
      have h2m : 0 < 2 ^ Spillover.memBits Z b.spillParam := Nat.two_pow_pos _
      rw [show Z + 2 ^ Spillover.memBits Z b.spillParam - 1 =
        (Z - 1) + 2 ^ Spillover.memBits Z b.spillParam by omega, Nat.add_div_right _ h2m]
  have hcost_le : 2 * b.tab.numLabels + ((12 * b.tab.numLabels + 4 * Z) + 0) ≤
      buildPrefixCost b.tab.numLabels Z := by
    dsimp only [buildPrefixCost]
    omega
  let S := Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 b.tab.w)
  have hbuild : Memory.FramedTriple b.tab.w s (buildPrefixTableProg b)
      (2 * b.tab.numLabels + ((12 * b.tab.numLabels + 4 * Z) + 0)) S fun res s' =>
      Memory.WellFormed b.tab.w s' ∧ s'.frontier = s.frontier ∧
        res = PrefixSummary.ofParams b.spillParam b.slack mC kC ∧
        PrefixRep b.tab b.slack mC kC s'.mem ∧
        b.tab.PreservesOutside s.mem s'.mem := by
    dsimp only [buildPrefixTableProg]
    have hscan := (scanMaxProg_framed rfl hv hin).2.frame_mono (Set.empty_subset S)
    refine Memory.FramedTriple.bind_same (hscan.mono le_rfl fun mm s₁ ⟨hmm, hs₁⟩ => ?_)
    subst hmm hs₁
    rw [ite_bind_pure, hm_eq]
    have hfill := (fillPrefixProg_framed rfl hv hwf hin hZ).2
    refine Memory.FramedTriple.bind_same (hfill.mono le_rfl fun res s₂ h2 => ?_)
    rcases h2 with ⟨hwf₂, hfr₂, hres₂, hrep₂, hpres₂⟩
    rw [hres₂, pure_bind, ite_bind_pure, hq_eq]
    have hnat := ((natLog2Prog_spec b.tab.w q s₂).frame_mono (Set.empty_subset S))
    refine (Memory.FramedTriple.bind_same (c₁ := 0) (c₂ := 0)
        (hnat.mono le_rfl fun mStar s₃ ⟨hs₃, hmStar⟩ => ?_)).mono le_rfl fun _ _ h => h
    subst hs₃ hmStar
    rw [ite_bind_pure]
    change Memory.FramedTriple _ _ (pure (⟨mMax mC, mFix, Z,
      if Z = 0 then 0 else ((Z - 1) >>> Spillover.memBits Z b.spillParam) + 1,
      Spillover.memBits Z b.spillParam⟩ : PrefixSummary)) _ _ _
    rw [hk_eq]
    exact Memory.FramedTriple.pure ⟨hwf₂, hfr₂, rfl, hrep₂, hpres₂⟩
  exact hbuild.mono hcost_le fun _ _ h => h

private theorem buildPrefix_realize_Z {w totalBits : ℕ} {d : PrefixBuildEnv}
    {mC kC : Fin d.tab.numLabels → ℕ} {s : Memory.State}
    (hw_eq : d.tab.w = w) (hv : d.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s)
    (hin : InputRep d mC kC s.mem) (hZ : totalSize d.slack mC kC ≤ d.tab.zCap) :
    (Memory.spec 0).clientResult s (scanMaxProg d) = mMax mC ∧
      (Memory.spec 0).clientState s (scanMaxProg d) = s ∧
      ((Memory.spec 0).clientResult s (fillPrefixProg (d, mMax mC - d.slack))).2 =
        totalSize d.slack mC kC ∧
      mMax mC < 2 ^ w ∧ totalSize d.slack mC kC < 2 ^ w := by
  obtain ⟨_, _, _, h1, h2⟩ := framedTriple_iff_realization.mp (scanMaxProg_framed hw_eq hv hin).2
  obtain ⟨_, _, _, _, _, h3, _⟩ :=
    framedTriple_iff_realization.mp (fillPrefixProg_framed hw_eq hv hwf hin hZ).2
  exact ⟨h1, h2, congrArg Prod.snd h3, mMax_lt_two_pow hw_eq hv hin, lt_of_le_of_lt hZ
    (lt_of_lt_of_le hv.tab_valid.zCap_lt_offBits
      (Nat.pow_le_pow_right (by decide) (hw_eq ▸ hv.tab_valid.offBits_le_w)))⟩

private theorem log_q_add_two_le_buildPrefixCost (b : PrefixBuildEnv) (s : Memory.State) :
    let s₁ := (Memory.spec 0).clientState s (scanMaxProg b)
    let mm := (Memory.spec 0).clientResult s (scanMaxProg b)
    let mFix := if mm < b.slack then 0 else mm - b.slack
    let Z := ((Memory.spec 0).clientResult s₁ (fillPrefixProg (b, mFix))).2
    Nat.log 2 (Z / b.spillParam) + 2 ≤ 2 * (memoryCost (buildPrefixTableProg b) s + 1) := by
  dsimp only
  let s₁ := (Memory.spec 0).clientState s (scanMaxProg b)
  let mm := (Memory.spec 0).clientResult s (scanMaxProg b)
  let mFix := if mm < b.slack then 0 else mm - b.slack
  let Z := ((Memory.spec 0).clientResult s₁ (fillPrefixProg (b, mFix))).2
  have hZ : 4 * Z ≤ memoryCost (fillPrefixProg (b, mFix)) s₁ := by
    have hfp := four_mul_fillPrefix_le b mFix b.tab.numLabels 0 0 s₁
    rw [Nat.mul_zero, Nat.zero_add] at hfp
    exact hfp
  have hmc : memoryCost (fillPrefixProg (b, mFix)) s₁ ≤ memoryCost (buildPrefixTableProg b) s := by
    dsimp only [buildPrefixTableProg]
    rw [memoryCost_bind', ite_bind_pure, memoryCost_bind']
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hlog : Nat.log 2 (Z / b.spillParam) ≤ Z :=
    (Nat.log_le_self 2 _).trans (Nat.div_le_self Z b.spillParam)
  dsimp only [Z, mFix, mm, s₁] at hZ hmc hlog
  omega

/-- Zero-work frontier-bounded exact-basis realization of `buildPrefixTableProg`. -/
theorem realizesBounded_buildPrefixTable :
    RealizesBounded .exact buildPrefixTableProg WordEncoding.encode WordEncoding.encode
      BuildPrefixPre (fun _ _ => 0) := by
  have hraw : RealizesBounded .exact buildPrefixTableProg WordEncoding.encode WordEncoding.encode
      BuildPrefixPre (fun b s => 2 * (memoryCost (buildPrefixTableProg b) s + 1)) := by
    realize [realizesBounded_scanMax, realizesBounded_fillPrefix, realizesBounded_natLog2Prog]
    case hwork =>
      have hle := log_q_add_two_le_buildPrefixCost d s
      dsimp only at hle
      split_ifs with hlt
      · rw [Nat.log_zero_right]
        omega
      · simp only [hlt, ↓reduceIte] at hle
        exact hle
      · rw [Nat.log_zero_right]
        omega
      · simp only [hlt, ↓reduceIte] at hle
        exact hle
    all_goals
      obtain ⟨totalBits, mC, kC, hw_eq, hv, hin, hZ⟩ := h
      obtain ⟨hbz_mm, hbz_s1, hbz_Z, hmm_lt, hZ_lt⟩ :=
        buildPrefix_realize_Z hw_eq hv hmem hin hZ
      simp only [hbz_mm, hbz_s1] at *
      try rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (by assumption : mMax mC < d.slack))] at hbz_Z
      simp only [hbz_Z] at *
      first
        | exact ⟨totalBits, hw_eq, hv⟩
        | exact (fillPrefixProg_framed hw_eq hv hmem hin hZ).1
        | exact Nat.one_lt_two_pow (hw_eq ▸ hv.tab_valid.w_pos).ne'
        | exact (by omega)
        | exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (by assumption : mMax mC < d.slack)) ▸
            (fillPrefixProg_framed hw_eq hv hmem hin hZ).1
        | (rw [Nat.shiftRight_eq_div_pow]
           exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) 1) (by omega))
  exact hraw.mono_mul 2 fun _ _ => le_rfl

/-! ## Mixed-radix `kPref` row builder -/

/-- Seven-word descriptor for `buildKPrefProg`, pairing an output `KPrefEnv` with a disjoint input
radix slice in the same bitstream. -/
structure KPrefBuildEnv where
  /-- Output `kPref` row descriptor. -/
  tab : KPrefEnv
  /-- Starting bit offset of the `tab.branches`-entry input radix slice. -/
  radBase : ℕ
  /-- Bit width of each input radix entry. -/
  radBits : ℕ
  deriving DecidableEq

/-- Faithful seven-word encoding of `KPrefBuildEnv`. -/
word_enc_structure encKPrefBuildEnv : KPrefBuildEnv where
  tab : encKPrefEnv, radBase : wordWords, radBits : wordWords

instance : WordEncoding KPrefBuildEnv := ⟨7, encKPrefBuildEnv⟩

namespace KPrefBuildEnv

/-- Exclusive ending bit offset of the input radix slice. -/
@[expose] def radEndBit (b : KPrefBuildEnv) : ℕ := b.radBase + b.tab.branches * b.radBits

/-- Validity and disjointness predicate for `KPrefBuildEnv`. -/
structure Valid (totalBits : ℕ) (b : KPrefBuildEnv) (frontier : ℕ) : Prop where
  /-- Output `KPrefEnv` is valid inside `totalBits` and `frontier`. -/
  tab_valid : b.tab.Valid totalBits frontier
  /-- Input radix entry width is positive. -/
  radBits_pos : 0 < b.radBits
  /-- Each input radix entry fits in one CPU word. -/
  radBits_le_w : b.radBits ≤ b.tab.w
  /-- The input radix slice ends within `totalBits`. -/
  radEnd_le : b.radEndBit ≤ totalBits
  /-- The input radix slice is disjoint from the output `kPref` slice. -/
  rad_disj : DisjointIntervals b.radBase b.radEndBit b.tab.prefBase b.tab.endBit

end KPrefBuildEnv

/-- Representation predicate asserting that `mem` holds `rad` at the input slice of `b`. -/
@[expose] def RadRep (b : KPrefBuildEnv) (rad : Fin b.tab.branches → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin b.tab.branches,
    readBitsAt b.tab.streamBase (b.radBase + i.val * b.radBits) b.radBits b.tab.w mem = rad i

private def buildKPrefBody : (KPrefBuildEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((b, i), cur) => do
    let rv ← readBitsAtGenProg
      ⟨b.tab.streamBase, b.radBase + i * b.radBits, b.radBits, b.tab.w⟩
    let _ ← writeBitsAtGenProg
      (⟨b.tab.streamBase, b.tab.prefBase + i * b.tab.prefBits, b.tab.prefBits, b.tab.w⟩, cur)
    pure (cur * rv)

private def BuildKPrefBodyPre (w : ℕ) : (KPrefBuildEnv × ℕ) × ℕ → Memory.State → Prop
  | ((b, i), cur), s =>
    ∃ totalBits,
      b.tab.w = w ∧ b.Valid totalBits s.frontier ∧ i < b.tab.branches ∧
        Fits w (cur * readBitsAt b.tab.streamBase (b.radBase + i * b.radBits) b.radBits w s.mem)

private def buildKPrefBodyAux : (KPrefBuildEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((b, i), cur) => do
    let pRad ← pure (b.radBase + i * b.radBits)
    let rv ← readBitsAtGenProg ⟨b.tab.streamBase, pRad, b.radBits, b.tab.w⟩
    let pPref ← pure (b.tab.prefBase + i * b.tab.prefBits)
    let _ ← writeBitsAtGenProg (⟨b.tab.streamBase, pPref, b.tab.prefBits, b.tab.w⟩, cur)
    pure (cur * rv)

private theorem realizesBounded_buildKPrefBody :
    RealizesBounded .exact buildKPrefBody WordEncoding.encode WordEncoding.encode
      BuildKPrefBodyPre (fun _ _ => 0) := by
  have hrd := realizesBounded_readBitsAtGen
  have hwr := realizesBounded_writeBitsAtGen
  have haux : RealizesBounded .exact buildKPrefBodyAux WordEncoding.encode WordEncoding.encode
      BuildKPrefBodyPre (fun _ _ => 0) := by
    realize
    all_goals obtain ⟨totalBits, hw_eq, hv, hi, hprod⟩ := h
    all_goals simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg] at *
    all_goals
      have h1 := slice_fits_and_pre hw_eq hv.tab_valid.w_pos hv.radBits_le_w hi hv.radBits_pos
        hv.radEnd_le hv.tab_valid.totalBits_fits hv.tab_valid.frontier_le
      have h2 := slice_fits_and_pre hw_eq hv.tab_valid.w_pos hv.tab_valid.prefBits_le_w hi
        hv.tab_valid.prefBits_pos hv.tab_valid.endBit_le hv.tab_valid.totalBits_fits
        hv.tab_valid.frontier_le
      first
      | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2
      | exact hw_eq ▸ hprod
  exact haux.congr fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Fill `kPref[0..b.tab.branches)` from the input radix slice and return `∏ j, rad j`. -/
def buildKPrefProg (b : KPrefBuildEnv) : Memory.Prog ℕ :=
  forRangeFoldProg buildKPrefBody b b.tab.branches 1

/-- Exact-basis precondition for `buildKPrefProg`. -/
@[expose] def BuildKPrefPre (w : ℕ) (b : KPrefBuildEnv) (s : Memory.State) : Prop :=
  ∃ (totalBits : ℕ) (rad : Fin b.tab.branches → ℕ),
    b.tab.w = w ∧ b.Valid totalBits s.frontier ∧ RadRep b rad s.mem ∧
      ∀ i : Fin b.tab.branches, Fits w (kPref rad i * rad i)

private theorem buildKPrefProg_framed {w totalBits : ℕ} {b : KPrefBuildEnv}
    {rad : Fin b.tab.branches → ℕ} {s : Memory.State}
    {bodySafe : ℕ → (KPrefBuildEnv × ℕ) × ℕ → Memory.State → Prop}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s)
    (hrad : RadRep b rad s.mem)
    (hsafe : ∀ (k : ℕ) (hk : k < b.tab.branches) (t : Memory.State),
      b.Valid totalBits t.frontier → RadRep b rad t.mem →
      bodySafe w ((b, k), kPref rad ⟨k, hk⟩) t) :
    forRangeFoldSafe buildKPrefBody bodySafe w b b.tab.branches 1 s ∧
      Memory.FramedTriple w s (buildKPrefProg b) (6 * b.tab.branches)
        (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 w)) fun res s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          res = ∏ j : Fin b.tab.branches, rad j ∧
          ((∀ i : Fin b.tab.branches, kPref rad i < 2 ^ b.tab.prefBits) →
            KPrefRep b.tab rad s'.mem) ∧
          PreservesBitsOutside b.tab.streamBase w b.tab.prefBase b.tab.endBit s.mem s'.mem := by
  subst hw_eq
  let inv : ℕ → ℕ → Memory.State → Prop := fun k cur t =>
    Memory.WellFormed b.tab.w t ∧ t.frontier = s.frontier ∧ RadRep b rad t.mem ∧
      (∀ hk : k < b.tab.branches, cur = kPref rad ⟨k, hk⟩) ∧
      (k = b.tab.branches → cur = ∏ j : Fin b.tab.branches, rad j) ∧
      ((∀ i : Fin b.tab.branches, kPref rad i < 2 ^ b.tab.prefBits) →
        ∀ i : Fin b.tab.branches, i.val < k →
          readBitsAt b.tab.streamBase (b.tab.entryPos i.val) b.tab.prefBits b.tab.w t.mem =
            kPref rad i) ∧
      PreservesBitsOutside b.tab.streamBase b.tab.w b.tab.prefBase b.tab.endBit s.mem t.mem
  refine forRangeFoldProg_framed (bodySafe := bodySafe) inv
    ⟨hwf, rfl, hrad,
      fun hk => (Cslib.DataStructure.Succinct.PrefixSpillover.kPref_zero hk rad).symm,
      fun _ => (Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)).symm,
      fun _ _ h0 => absurd h0 (Nat.not_lt_zero _),
      PreservesBitsOutside.refl _ _ _ _ _⟩ ?_ ?_
  · intro k hk cur t ⟨hwf_t, hfr_t, hrad_t, hcur, _, hset, hpres_t⟩ _
    have hcur_eq : cur = kPref rad ⟨k, hk⟩ := hcur hk
    have hfr' : b.tab.streamBase + packedWords totalBits 1 b.tab.w ≤ t.frontier :=
      hfr_t.symm ▸ hv.tab_valid.frontier_le
    have hv_t : b.Valid totalBits t.frontier := hfr_t.symm ▸ hv
    refine ⟨hcur_eq ▸ hsafe k hk t hv_t hrad_t, ?_⟩
    dsimp only [buildKPrefBody]
    refine readBitsAtSlice_bind hv.tab_valid.w_pos hk hv.radBits_pos hv.radEnd_le
      hv.tab_valid.totalBits_fits hfr' (c₂ := 4) (by omega) ?_
    rw [hrad_t ⟨k, hk⟩, hcur_eq]
    refine writeBitsAtSlice_bind hv.tab_valid.prefBits_le_w hk hv.tab_valid.prefBits_pos
      hv.tab_valid.endBit_le hwf_t hfr' Set.Subset.rfl (c₂ := 0) le_rfl ?_
    have hp_w : PreservesBitsOutside b.tab.streamBase b.tab.w b.tab.prefBase b.tab.endBit t.mem
        (writeBitsAt b.tab.streamBase (b.tab.entryPos k) b.tab.prefBits b.tab.w t.mem
          (kPref rad ⟨k, hk⟩)) := by
      have hmul : (k + 1) * b.tab.prefBits ≤ b.tab.branches * b.tab.prefBits :=
        Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact PreservesBitsOutside.writeBitsAt hv.tab_valid.w_pos (Nat.le_add_right _ _)
        (by
          dsimp only [KPrefEnv.entryPos, KPrefEnv.endBit]
          omega) _ _
    refine Memory.FramedTriple.pure ⟨hwf_t.writeBitsAt hv.tab_valid.prefBits_le_w _, hfr_t,
      fun i => (hp_w _ _ (bitDisjoint_slice_left i.isLt hv.rad_disj)).trans (hrad_t i),
      fun hk1 => (Cslib.DataStructure.Succinct.PrefixSpillover.kPref_succ hk1 rad).symm,
      fun heq => by
        dsimp only [kPref]
        rw [← Fin.prod_congr' rad heq, Fin.prod_univ_castSucc]
        rfl,
      fun hpk i hi => by
        dsimp only [KPrefEnv.entryPos] at hset ⊢
        exact readBitsAt_writeBitsAt_same_fin hk hv.tab_valid.w_pos (hpk ⟨k, hk⟩) (hset hpk) i hi,
      hpres_t.trans hp_w⟩
  · intro res t ⟨hwf_t, hfr_t, _, _, hres, hrep, hpres⟩ _
    exact ⟨hwf_t, hfr_t, hres rfl, fun hpk i => hrep hpk i i.isLt, hpres⟩

/-- Framed triple for `buildKPrefProg` at cost `6 * b.tab.branches`, returning `∏ j, rad j`,
establishing `KPrefRep`, and preserving `Memory.WellFormed`, the frontier, and every bit slice
outside `[b.tab.prefBase, b.tab.endBit)`. -/
theorem buildKPrefProg_framedTriple {w totalBits : ℕ} {b : KPrefBuildEnv}
    {rad : Fin b.tab.branches → ℕ} {s : Memory.State}
    (hw_eq : b.tab.w = w) (hv : b.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s)
    (hrad : RadRep b rad s.mem)
    (hpref : ∀ i : Fin b.tab.branches, kPref rad i < 2 ^ b.tab.prefBits) :
    Memory.FramedTriple w s (buildKPrefProg b) (6 * b.tab.branches)
      (Set.Ico b.tab.streamBase (b.tab.streamBase + packedWords totalBits 1 w)) fun res s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        res = ∏ j : Fin b.tab.branches, rad j ∧
        KPrefRep b.tab rad s'.mem ∧
        PreservesBitsOutside b.tab.streamBase w b.tab.prefBase b.tab.endBit s.mem s'.mem :=
  (buildKPrefProg_framed (bodySafe := fun _ _ _ => True) hw_eq hv hwf hrad
    fun _ _ _ _ _ => trivial).2.mono le_rfl
    fun _ _ ⟨hwf', hfr', hres, hrep, hpres⟩ => ⟨hwf', hfr', hres, hrep hpref, hpres⟩

/-- Zero-work frontier-bounded exact-basis realization of `buildKPrefProg`. -/
theorem realizesBounded_buildKPref :
    RealizesBounded .exact buildKPrefProg WordEncoding.encode WordEncoding.encode
      BuildKPrefPre (fun _ _ => 0) := by
  have hquery : ∀ x t, 1 ≤ memoryCost (buildKPrefBody x) t := by
    intro ⟨⟨b, i⟩, cur⟩ t
    rw [buildKPrefBody, memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  have hfold := realizesBounded_forRangeFoldProg realizesBounded_buildKPrefBody hquery
  unfold buildKPrefProg
  realize [hfold]
  · obtain ⟨_, _, hw_eq, hv, _, _⟩ := h
    exact Nat.one_lt_two_pow (hw_eq ▸ hv.tab_valid.w_pos).ne'
  · obtain ⟨totalBits, rad, hw_eq, hv, hrad, hprod⟩ := h
    exact (buildKPrefProg_framed (bodySafe := BuildKPrefBodyPre) hw_eq hv hmem hrad
      fun k hk t hv_t hrad_t => ⟨totalBits, hw_eq, hv_t, hk, by
        have hr := hrad_t ⟨k, hk⟩
        rw [hw_eq] at hr
        rw [hr]
        exact hprod ⟨k, hk⟩⟩).1

private def w5mC : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 2
private def w5kC : Fin 2 → ℕ := fun _ => 1
private def w5Mem : ℕ → ℕ :=
  let m0 : ℕ → ℕ := fun a => if a < 6 then 0x1F else 0
  let m1 := writeBitsAt 0 12 2 5 m0 1
  let m2 := writeBitsAt 0 14 2 5 m1 2
  let m3 := writeBitsAt 0 16 2 5 m2 1
  writeBitsAt 0 18 2 5 m3 1

/-- Closed non-vacuity witness for `PrefixBuildEnv.Valid`, `BuildPrefixPre`, and
`buildPrefixTableProg_framedTriple` at `w = 5`, `m = 2`, `zCap = 4`, `s = 1`, `r = 2`. -/
private example :
    let b : PrefixBuildEnv := ⟨PrefixEnv.mkCanonical 5 0 2 4 1 0, 12, 2, 16, 2, 2, 1⟩
    let s : Memory.State := ⟨w5Mem, 6⟩
    Memory.WellFormed 5 s ∧
      (∀ i : Fin 16, Fits 5 (WordEncoding.encode b i)) ∧
      BuildPrefixPre 5 b s ∧
      Memory.FramedTriple 5 s (buildPrefixTableProg b) (buildPrefixCost 2 3)
        (Set.Ico 0 (packedWords 20 1 5)) fun res s' =>
          Memory.WellFormed 5 s' ∧ s'.frontier = 6 ∧
            res = PrefixSummary.ofParams 2 1 w5mC w5kC ∧
            PrefixRep b.tab 1 w5mC w5kC s'.mem ∧
            b.tab.PreservesOutside s.mem s'.mem := by
  intro b s
  have hwf0 : ∀ a, (if a < 6 then 0x1F else 0) < 2 ^ 5 := fun a => by split_ifs <;> decide
  have h25 : 2 ≤ 5 := by decide
  have hwf : Memory.WellFormed 5 s :=
    ⟨by decide, fun a =>
      writeBitsAt_lt_two_pow (base := 0) (bitPos := 18) h25
        (writeBitsAt_lt_two_pow (base := 0) (bitPos := 16) h25
          (writeBitsAt_lt_two_pow (base := 0) (bitPos := 14) h25
            (writeBitsAt_lt_two_pow (base := 0) (bitPos := 12) h25 hwf0 1) 2) 1) 1 a⟩
  have hZeq : totalSize 1 w5mC w5kC = 3 := by decide
  have hZle : totalSize b.slack w5mC w5kC ≤ b.tab.zCap := by decide
  have hin : InputRep b w5mC w5kC s.mem := by
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> decide
  have hv : PrefixBuildEnv.Valid 20 b 6 := by
    refine ⟨PrefixEnv.mkCanonical_valid (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      PrefixEnv.mkCanonical_slicesDisjoint 5 0 2 4 1 0, ?_, ?_⟩
    · exact ⟨Or.inr (by decide), Or.inr (by decide), Or.inr (by decide)⟩
    · exact ⟨Or.inr (by decide), Or.inr (by decide), Or.inr (by decide)⟩
  have hwords : ∀ i : Fin 16, Fits 5 (WordEncoding.encode b i) := by
    intro i
    fin_cases i <;> decide
  refine ⟨hwf, hwords, ⟨20, w5mC, w5kC, rfl, hv, hin, hZle⟩, ?_⟩
  have hft : Memory.FramedTriple 5 s (buildPrefixTableProg b)
      (buildPrefixCost 2 (totalSize 1 w5mC w5kC))
      (Set.Ico 0 (0 + packedWords 20 1 5)) fun res s' =>
        Memory.WellFormed 5 s' ∧ s'.frontier = 6 ∧
          res = PrefixSummary.ofParams 2 1 w5mC w5kC ∧
          PrefixRep b.tab 1 w5mC w5kC s'.mem ∧
          b.tab.PreservesOutside s.mem s'.mem :=
    buildPrefixTableProg_framedTriple (s := s) rfl hv hwf hin hZle
  rwa [hZeq, Nat.zero_add] at hft

/-- Closed non-vacuity witness for `KPrefBuildEnv.Valid` and `BuildPowTablePre` at `w = 4`. -/
private example :
    let kb : KPrefBuildEnv := ⟨KPrefEnv.mkCanonical 4 0 2 3 0, 4, 2⟩
    let s : Memory.State := ⟨fun _ => 0, 5⟩
    KPrefBuildEnv.Valid 8 kb 5 ∧ BuildPowTablePre 4 ((⟨0, 0, 4, 4⟩, 2), 3) s := by
  intro kb s
  have hkpb : codeBitsOf (3 + 1) ≤ 2 := Nat.clog_le_of_le_pow (by decide)
  have htab : kb.tab.Valid 8 5 := by
    refine KPrefEnv.mkCanonical_valid (by decide) (show 3 < 2 ^ 4 by decide) ?_
      (show 8 < 2 ^ 4 by decide) (by decide) (by decide)
    dsimp only [kPrefBitsOf]
    omega
  have hpow : ∀ i < 3, 2 ^ i < 2 ^ 4 := fun i hi =>
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨⟨htab, by decide, by decide, by decide, Or.inr (by decide)⟩,
    ⟨12, rfl, by decide, by decide, show 12 < 2 ^ 4 by decide, by decide, hpow⟩⟩

end Cslib.DataStructure.Succinct.WordRAM.PrefixSpillover

end
