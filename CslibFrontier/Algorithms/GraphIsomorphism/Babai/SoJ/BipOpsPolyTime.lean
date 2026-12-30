/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.WL2PolyTime
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.DaryWLPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.Uniprimitive

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Split-or-Johnson Data Contracts and Bipartite Primitives

Native `Turing.MultiTapeTM` `ComputableInPolyTime` data contracts, semantic decodings, polytime
arithmetic (`clogD`, `arityD`, `sOfD`, `isBaseD`, `chooseEqD`), and bipartite Split-or-Johnson
primitives (`twinPartData`, `johnsonData`, `pickSideData`, `selThirdData`, `restrictBipFrame`)
for Babai's Uniprimitive and Bipartite Split-or-Johnson choice trees ([Babai2017GraphIsomorphism],
Section 7; tracking issue `https://github.com/cslib-community/cslib-frontier/issues/23324`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.setOf`, `famOf`, `cellsOf`: concrete list-to-finset
  decodings into `Finset (Fin m)`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.SoJPartData`, `encSoJPartData`, `SoJJohnsonData`,
  `encSoJJohnsonData`, `SoJLeaf`, `encSoJLeaf`, `SoJWrapState`, `encSoJWrapState`,
  `BipSoJFrame`, `encBipSoJFrame`, `SoJStackFrame`, `encSoJStackFrame`, `SoJStepOut`,
  `encSoJStepOut`, `sojRootFrame`: framed `enc_structure` data contracts and semantic decodings.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.clogD`, `arityD`, `sOfD`, `isBaseD`, `chooseEqD`,
  `degD`, `bipTwinClassOn`, `tfDegD`, `bigDegsD`, `minNatList`, `twinPartData`, `johnsonData`,
  `pickSideData`, `selThirdData`, `restrictBipFrame`: polytime arithmetic and bipartite primitives.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.clogD_eq`, `arityD_eq`, `sOfD_eq`,
  `isBaseD_eq_true_iff`, `chooseEqD_eq_true_iff`: exact arithmetic specs.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.card_famOf_of_nodup`, `cellsOf_subset_famOf`,
  `cellsOf_compl_eq_sdiff`, `idxOf_getD_of_nodup`, `pts_idxOf_injOn`, `getD_range_map_idxOf`,
  `minNatList_of_toFinset_eq`, `eq_nil_of_toFinset_eq`: shared list-to-finset and `idxOf` bridges.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.SoJPartData.toColoredPartitionAt_ofColoring`,
  `toColoredPartitionAt_addPiece`, `toColoredPartitionAt_extend`, `toCellJohnsonAt_trimData`,
  `toSplitJohnsonOutAt_applyWraps`, `minNatList_eq_min'`, `mem_bigDegsD_iff`, `twinPartData_col`,
  `twinPartData_blk`, `isColoredPartition_twinPartData`, `toCellJohnsonAt_johnsonData`,
  `cellsOf_pickSideData`, `selThirdData_nodup_subset`,
  `selThirdData_card_spec`, `restrictBipFrame_spec`: exact semantic agreement with `ChoiceTree`,
  `Bipartite`, and `Uniprimitive`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_applyWraps`,
  `computableInPolyTime_clogD`, `computableInPolyTime_chooseEqD`,
  `computableInPolyTime_twinPartData`, `computableInPolyTime_johnsonData`,
  `computableInPolyTime_pickSideData`, `computableInPolyTime_selThirdData`,
  `computableInPolyTime_restrictBipFrame`: native `ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Data.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJProg/Data.lean)
  and
  [Frame.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJTree/Frame.lean).
  Modified per Apache-2.0 Section 4(b): replaced `Array`/PHOAS cost-language programs with native
  `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over framed `enc_structure` records,
  and certified exact binomial testing via `ComputableInPolyTime.binary_choose`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. List-to-finset decodings and framed Split-or-Johnson data contracts -/

/-- Decode a list of natural indices into `Finset (Fin m)`, ignoring entries `≥ m`. -/
@[expose] def setOf (m : ℕ) (xs : List ℕ) : Finset (Fin m) :=
  (xs.filterMap fun u => if h : u < m then some ⟨u, h⟩ else none).toFinset

/-- Membership characterization for `setOf`. -/
@[simp, scoped grind =] theorem mem_setOf {m : ℕ} {xs : List ℕ} {x : Fin m} :
    x ∈ setOf m xs ↔ x.val ∈ xs := by
  simp only [setOf, List.mem_toFinset, List.mem_filterMap]
  exact ⟨fun ⟨a, ha, h⟩ => by split_ifs at h; cases h; exact ha,
    fun h => ⟨x.val, h, by simp [x.isLt]⟩⟩

/-- Cardinality of `setOf m xs` for a duplicate-free in-range list. -/
theorem card_setOf_of_nodup {m : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ u ∈ xs, u < m) :
    (setOf m xs).card = xs.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => List.mem_toFinset.mpr (mem_setOf.mp hx))
    (fun _ _ _ _ h => Fin.ext h) fun u hu =>
      ⟨⟨u, hlt u (List.mem_toFinset.mp hu)⟩, mem_setOf.mpr (List.mem_toFinset.mp hu), rfl⟩

/-- `setOf` commutes with `List.filter`. -/
theorem setOf_filter (m : ℕ) (xs : List ℕ) (p : ℕ → Bool) :
    setOf m (xs.filter p) = (setOf m xs).filter fun x => p x.val = true := by
  ext x
  simp [mem_setOf]

/-- Decode a list of index lists into a family of subsets `Finset (Finset (Fin m))`. -/
@[expose] def famOf (m : ℕ) (cs : List (List ℕ)) : Finset (Finset (Fin m)) :=
  (cs.map (setOf m)).toFinset

/-- Membership characterization for `famOf`. -/
@[simp, scoped grind =] theorem mem_famOf {m : ℕ} {cs : List (List ℕ)} {s : Finset (Fin m)} :
    s ∈ famOf m cs ↔ ∃ c ∈ cs, setOf m c = s := by
  simp only [famOf, List.mem_toFinset, List.mem_map]

/-- Cardinality of `famOf m cs` when decoded cells are duplicate-free. -/
theorem card_famOf_of_nodup {m : ℕ} {cs : List (List ℕ)} (hcnd : (cs.map (setOf m)).Nodup) :
    (famOf m cs).card = cs.length := by
  rw [famOf, List.toFinset_card_of_nodup hcnd, List.length_map]

/-- Decode a list of cell indices `js` relative to a cell table `cs`. -/
@[expose] def cellsOf (m : ℕ) (cs : List (List ℕ)) (js : List ℕ) : Finset (Finset (Fin m)) :=
  (js.map fun j => setOf m (cs.getD j [])).toFinset

/-- Membership characterization for `cellsOf`. -/
@[simp, scoped grind =] theorem mem_cellsOf {m : ℕ} {cs : List (List ℕ)} {js : List ℕ}
    {s : Finset (Fin m)} : s ∈ cellsOf m cs js ↔ ∃ j ∈ js, setOf m (cs.getD j []) = s := by
  simp only [cellsOf, List.mem_toFinset, List.mem_map]

/-- `cellsOf m cs js` is contained in `famOf m cs` whenever every index lies in `[0, cs.length)`. -/
theorem cellsOf_subset_famOf {m : ℕ} {cs : List (List ℕ)} {js : List ℕ}
    (hjs : ∀ j ∈ js, j < cs.length) : cellsOf m cs js ⊆ famOf m cs := fun _ hs => by
  obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
  exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ (hjs j hj) ▸ List.getElem_mem (hjs j hj), rfl⟩

/-- Complementing an in-range cell-index list corresponds to set difference inside `famOf`. -/
theorem cellsOf_compl_eq_sdiff {m : ℕ} {cs : List (List ℕ)} (hcnd : (cs.map (setOf m)).Nodup)
    {js : List ℕ} (hjs : ∀ j ∈ js, j < cs.length) :
    cellsOf m cs ((List.range cs.length).filter fun j => !(decide (j ∈ js))) =
      famOf m cs \ cellsOf m cs js := by
  ext s
  simp only [mem_cellsOf, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_sdiff, mem_famOf]
  constructor
  · rintro ⟨j, ⟨hj, hnj⟩, rfl⟩
    refine ⟨⟨_, List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj, rfl⟩, fun ⟨k, hk, hkeq⟩ => ?_⟩
    have hklt := hjs k hk
    have hmap : (cs.map (setOf m))[k]'(by simpa using hklt) =
        (cs.map (setOf m))[j]'(by simpa using hj) := by
      rw [List.getD_eq_getElem _ _ hklt, List.getD_eq_getElem _ _ hj] at hkeq
      simpa only [List.getElem_map] using hkeq
    exact hnj ((List.Nodup.getElem_inj_iff hcnd).mp hmap ▸ hk)
  · rintro ⟨⟨c, hc, rfl⟩, hns⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, ⟨hj, fun hm => hns ⟨j, hm, by rw [List.getD_eq_getElem _ _ hj]⟩⟩,
      by rw [List.getD_eq_getElem _ _ hj]⟩

/-- For a duplicate-free list `pts`, `pts.idxOf (pts.getD i 0) = i` on in-range indices `i`. -/
theorem idxOf_getD_of_nodup {pts : List ℕ} (hpts : pts.Nodup) {i : ℕ} (hi : i < pts.length) :
    pts.idxOf (pts.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact (List.Nodup.getElem_inj_iff hpts).mp
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)))

/-- `x ↦ pts.idxOf x.val` is injective on `setOf m pts`. -/
theorem pts_idxOf_injOn (m : ℕ) (pts : List ℕ) :
    Set.InjOn (fun x : Fin m => pts.idxOf x.val) (setOf m pts) := fun x hx y hy heq => by
  have h1 := List.idxOf_lt_length_iff.mpr (mem_setOf.mp (mem_coe.mp hx))
  have h2 := List.idxOf_lt_length_iff.mpr (mem_setOf.mp (mem_coe.mp hy))
  apply Fin.ext
  rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
  simp only [heq]

/-- Evaluating a `List.range m` table gated by `u ∈ pts` recovers `f (pts.idxOf x.val)` on
`x.val ∈ pts`. -/
theorem getD_range_map_idxOf {α : Type*} {m : ℕ} {pts : List ℕ} (f : ℕ → α) (d : α) {x : Fin m}
    (hx : x.val ∈ pts) :
    (((List.range m).map fun u => if decide (u ∈ pts) then f (pts.idxOf u) else d).getD x.val d) =
      f (pts.idxOf x.val) := by
  rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range,
    ite_eq_left (decide_eq_true hx)]

/-- Concrete colored partition data on `Fin deg`. -/
@[ext] structure SoJPartData where
  /-- Domain size `m`. -/
  deg : ℕ
  /-- Color table `u ↦ colors.getD u 0`. -/
  colors : List ℕ
  /-- Block table `u ↦ blocks.getD u []`. -/
  blocks : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJPartData`. -/
enc_structure encSoJPartData : SoJPartData where
  deg : encUnary,
  colors : (encList encUnary),
  blocks : encTupleTable

attribute [fun_prop] encSoJPartData_deg_polyTime encSoJPartData_colors_polyTime
  encSoJPartData_blocks_polyTime encSoJPartData_mk_polyTime

namespace SoJPartData

/-- Decode `SoJPartData` to a `ColoredPartition (Fin m) ℕ`. -/
@[expose] def toColoredPartitionAt (m : ℕ) (p : SoJPartData) : ColoredPartition (Fin m) ℕ where
  col x := p.colors.getD x.val 0
  blk x := setOf m (p.blocks.getD x.val [])

/-- Color projection of `toColoredPartitionAt`. -/
@[simp, scoped grind =] theorem toColoredPartitionAt_col (m : ℕ) (p : SoJPartData) (x : Fin m) :
    (p.toColoredPartitionAt m).col x = p.colors.getD x.val 0 := rfl

/-- Block projection of `toColoredPartitionAt`. -/
@[simp, scoped grind =] theorem toColoredPartitionAt_blk (m : ℕ) (p : SoJPartData) (x : Fin m) :
    (p.toColoredPartitionAt m).blk x = setOf m (p.blocks.getD x.val []) := rfl

/-- Build `SoJPartData` from a vertex coloring `col` on domain list `dom`. -/
@[expose] def ofColoring (m : ℕ) (dom : List ℕ) (col : List ℕ) : SoJPartData :=
  ⟨m, (List.range m).map fun u => col.getD u 0,
    (List.range m).map fun u => dom.filter fun w => decide (col.getD w 0 = col.getD u 0)⟩

/-- `SoJPartData.ofColoring` decodes to `ColoredPartition.ofColoring`. -/
theorem toColoredPartitionAt_ofColoring (m : ℕ) (dom col : List ℕ) :
    (ofColoring m dom col).toColoredPartitionAt m =
      ColoredPartition.ofColoring (setOf m dom) (fun x : Fin m => col.getD x.val 0) := by
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [toColoredPartitionAt_col, ofColoring, ColoredPartition.ofColoring_col]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
  · ext w
    simp only [toColoredPartitionAt_blk, ofColoring, ColoredPartition.ofColoring_blk, mem_setOf,
      mem_filter]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
    simp [List.mem_filter]

/-- Prepend a dropped piece `D` as color `0`, shifting other colors by `+ 1`. -/
@[expose] def addPiece (m : ℕ) (piece : List ℕ) (p : SoJPartData) : SoJPartData :=
  ⟨m, (List.range m).map fun u => if decide (u ∈ piece) then 0 else p.colors.getD u 0 + 1,
    (List.range m).map fun u => if decide (u ∈ piece) then piece else p.blocks.getD u []⟩

/-- `SoJPartData.addPiece` decodes to `Cslib.Combinatorics.SplitOrJohnson.addPiece`. -/
theorem toColoredPartitionAt_addPiece (m : ℕ) (piece : List ℕ) (p : SoJPartData) :
    (addPiece m piece p).toColoredPartitionAt m =
      Cslib.Combinatorics.SplitOrJohnson.addPiece (setOf m piece) (p.toColoredPartitionAt m) := by
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [toColoredPartitionAt_col, addPiece,
      Cslib.Combinatorics.SplitOrJohnson.addPiece_col]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
    by_cases hx : x.val ∈ piece <;> simp [hx, mem_setOf]
  · simp only [toColoredPartitionAt_blk, addPiece,
      Cslib.Combinatorics.SplitOrJohnson.addPiece_blk]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
    by_cases hx : x.val ∈ piece <;> simp [hx, mem_setOf]

/-- Extend a partition on `keep` to `Fin m` using fallback vertex coloring `fallback`. -/
@[expose] def extend (m : ℕ) (keep fallback : List ℕ) (p : SoJPartData) : SoJPartData :=
  ⟨m, (List.range m).map fun u =>
      if decide (u ∈ keep) then 2 * p.colors.getD u 0 else 2 * fallback.getD u 0 + 1,
    (List.range m).map fun u =>
      if decide (u ∈ keep) then p.blocks.getD u []
      else (List.range m).filter fun w =>
        !(decide (w ∈ keep)) && decide (fallback.getD w 0 = fallback.getD u 0)⟩

/-- `SoJPartData.extend` decodes to `Uniprimitive.extendOut` on partition leaves. -/
theorem toColoredPartitionAt_extend (m : ℕ) (keep fallback : List ℕ) (p : SoJPartData) :
    some (Sum.inl ((extend m keep fallback p).toColoredPartitionAt m)) =
      extendOut (setOf m keep) (fun x : Fin m => fallback.getD x.val 0)
        (some (Sum.inl (p.toColoredPartitionAt m))) := by
  rw [extendOut_inl, Option.some.injEq, Sum.inl.injEq]
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [toColoredPartitionAt_col, extend]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
    by_cases hx : x.val ∈ keep <;> simp [hx, mem_setOf]
  · simp only [toColoredPartitionAt_blk, extend]
    rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range]
    by_cases hx : x.val ∈ keep
    · simp [hx, mem_setOf]
    · ext w
      simp [hx, mem_setOf]

/-- `SoJPartData.ofColoring` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ofColoring {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {dom col : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hdom : ComputableInPolyTime dom encIn (encList encUnary))
    (hcol : ComputableInPolyTime col encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => ofColoring (m a) (dom a) (col a)) encIn encSoJPartData := by
  polytime [ofColoring]

/-- `SoJPartData.addPiece` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_addPiece {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {piece : γ → List ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hpiece : ComputableInPolyTime piece encIn (encList encUnary))
    (hp : ComputableInPolyTime p encIn encSoJPartData) :
    ComputableInPolyTime (fun a => addPiece (m a) (piece a) (p a)) encIn encSoJPartData := by
  polytime [addPiece]

/-- `SoJPartData.extend` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extend {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {keep fallback : γ → List ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hkeep : ComputableInPolyTime keep encIn (encList encUnary))
    (hfb : ComputableInPolyTime fallback encIn (encList encUnary))
    (hp : ComputableInPolyTime p encIn encSoJPartData) :
    ComputableInPolyTime (fun a => extend (m a) (keep a) (fallback a) (p a))
      encIn encSoJPartData := by
  polytime [extend]

end SoJPartData

/-- Concrete trimmed Johnson-scheme embedding data on `Fin deg`. -/
@[ext] structure SoJJohnsonData where
  /-- Domain size `m`. -/
  deg : ℕ
  /-- Carrier points `V₀ ⊆ [0, m)`. -/
  carrier : List ℕ
  /-- Ground cells `Λ` as lists of points in `[0, m)`. -/
  cells : List (List ℕ)
  /-- Subset size `s` of the embedded Johnson scheme. -/
  subsetSize : ℕ
  /-- Per-point list of incident cell indices in `[0, cells.length)`. -/
  cellIdx : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJJohnsonData`. -/
enc_structure encSoJJohnsonData : SoJJohnsonData where
  deg : encUnary,
  carrier : (encList encUnary),
  cells : encTupleTable,
  subsetSize : encUnary,
  cellIdx : encTupleTable

attribute [fun_prop] encSoJJohnsonData_deg_polyTime encSoJJohnsonData_carrier_polyTime
  encSoJJohnsonData_cells_polyTime encSoJJohnsonData_subsetSize_polyTime
  encSoJJohnsonData_cellIdx_polyTime encSoJJohnsonData_mk_polyTime

namespace SoJJohnsonData

/-- Decode `SoJJohnsonData` to a `CellJohnson (Fin m)`. -/
@[expose] def toCellJohnsonAt (m : ℕ) (J : SoJJohnsonData) : CellJohnson (Fin m) where
  carrier := setOf m J.carrier
  cells := famOf m J.cells
  subsetSize := J.subsetSize
  embed v := cellsOf m J.cells (J.cellIdx.getD v.val [])

/-- Carrier projection of `toCellJohnsonAt`. -/
@[simp, scoped grind =] theorem toCellJohnsonAt_carrier (m : ℕ) (J : SoJJohnsonData) :
    (J.toCellJohnsonAt m).carrier = setOf m J.carrier := rfl

/-- Cells projection of `toCellJohnsonAt`. -/
@[simp, scoped grind =] theorem toCellJohnsonAt_cells (m : ℕ) (J : SoJJohnsonData) :
    (J.toCellJohnsonAt m).cells = famOf m J.cells := rfl

/-- Subset-size projection of `toCellJohnsonAt`. -/
@[simp, scoped grind =] theorem toCellJohnsonAt_subsetSize (m : ℕ) (J : SoJJohnsonData) :
    (J.toCellJohnsonAt m).subsetSize = J.subsetSize := rfl

/-- Embedding projection of `toCellJohnsonAt`. -/
@[simp, scoped grind =] theorem toCellJohnsonAt_embed (m : ℕ) (J : SoJJohnsonData) (v : Fin m) :
    (J.toCellJohnsonAt m).embed v = cellsOf m J.cells (J.cellIdx.getD v.val []) := rfl

/-- Clear `cellIdx` entries outside `carrier`, matching `CellJohnson.trim`. -/
@[expose] def trimData (m : ℕ) (J : SoJJohnsonData) : SoJJohnsonData :=
  ⟨m, J.carrier, J.cells, J.subsetSize,
    (List.range m).map fun u => if decide (u ∈ J.carrier) then J.cellIdx.getD u [] else []⟩

/-- `trimData` decodes to `CellJohnson.trim`. -/
theorem toCellJohnsonAt_trimData (m : ℕ) (J : SoJJohnsonData) :
    (J.trimData m).toCellJohnsonAt m = (J.toCellJohnsonAt m).trim := by
  refine CellJohnson.ext (by simp [trimData]) (by simp [trimData]) (by simp [trimData])
    (funext fun v => ?_)
  simp only [toCellJohnsonAt_embed, trimData, CellJohnson.trim_embed, toCellJohnsonAt_carrier,
    mem_setOf]
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  by_cases hv : v.val ∈ J.carrier <;> simp [hv, cellsOf]

/-- `SoJJohnsonData.trimData` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_trimData {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {J : γ → SoJJohnsonData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hJ : ComputableInPolyTime J encIn encSoJJohnsonData) :
    ComputableInPolyTime (fun a => (J a).trimData (m a)) encIn encSoJJohnsonData := by
  polytime [trimData]

end SoJJohnsonData

/-- Concrete Split-or-Johnson leaf payload: either a colored partition or a Johnson scheme. -/
@[ext] structure SoJLeaf where
  /-- `true` for a Johnson-scheme leaf, `false` for a colored-partition leaf. -/
  isJohnson : Bool
  /-- Partition payload (used when `isJohnson = false`). -/
  part : SoJPartData
  /-- Johnson-scheme payload (used when `isJohnson = true`). -/
  johnson : SoJJohnsonData
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJLeaf`. -/
enc_structure encSoJLeaf : SoJLeaf where
  isJohnson : encBool,
  part : encSoJPartData,
  johnson : encSoJJohnsonData

attribute [fun_prop] encSoJLeaf_isJohnson_polyTime encSoJLeaf_part_polyTime
  encSoJLeaf_johnson_polyTime encSoJLeaf_mk_polyTime

/-- Construct a partition `SoJLeaf`. -/
abbrev SoJLeaf.ofPart (p : SoJPartData) : SoJLeaf := ⟨false, p, default⟩

/-- Construct a Johnson-scheme `SoJLeaf`. -/
abbrev SoJLeaf.ofJohnson (J : SoJJohnsonData) : SoJLeaf := ⟨true, default, J⟩

/-- Decode `SoJLeaf` to `SplitJohnsonOut (Fin m)`. -/
@[expose] def SoJLeaf.toSplitJohnsonOutAt (m : ℕ) (leaf : SoJLeaf) : SplitJohnsonOut (Fin m) :=
  if leaf.isJohnson then Sum.inr (leaf.johnson.toCellJohnsonAt m)
  else Sum.inl (leaf.part.toColoredPartitionAt m)

/-- Decoding a partition leaf. -/
@[simp, scoped grind =] theorem SoJLeaf.toSplitJohnsonOutAt_ofPart (m : ℕ) (p : SoJPartData) :
    (SoJLeaf.ofPart p).toSplitJohnsonOutAt m = Sum.inl (p.toColoredPartitionAt m) := rfl

/-- Decoding a Johnson leaf. -/
@[simp, scoped grind =] theorem SoJLeaf.toSplitJohnsonOutAt_ofJohnson (m : ℕ) (J : SoJJohnsonData) :
    (SoJLeaf.ofJohnson J).toSplitJohnsonOutAt m = Sum.inr (J.toCellJohnsonAt m) := rfl

/-- Wrapper stack carried by a DFS frame: innermost dropped pieces first, plus optional root
`extendOut` from `sojAt`. -/
@[ext] structure SoJWrapState where
  /-- Dropped pieces applied innermost-first via `addPiece`. -/
  pieces : List (List ℕ)
  /-- Whether to apply the outermost `sojAt` `extendOut` wrapper. -/
  hasRootExtend : Bool
  /-- Dominant class `B` for the outermost `extendOut`. -/
  rootKeep : List ℕ
  /-- Fallback vertex coloring `x ↦ c x₀ x` for the outermost `extendOut`. -/
  rootFallback : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJWrapState`. -/
enc_structure encSoJWrapState : SoJWrapState where
  pieces : encTupleTable,
  hasRootExtend : encBool,
  rootKeep : (encList encUnary),
  rootFallback : (encList encUnary)

attribute [fun_prop] encSoJWrapState_pieces_polyTime encSoJWrapState_hasRootExtend_polyTime
  encSoJWrapState_rootKeep_polyTime encSoJWrapState_rootFallback_polyTime
  encSoJWrapState_mk_polyTime

/-- Apply a list of dropped pieces innermost-first to a `SoJPartData`. -/
@[expose] def applyPiecesPart (m : ℕ) (pieces : List (List ℕ)) (p : SoJPartData) : SoJPartData :=
  pieces.foldl (fun acc D => SoJPartData.addPiece m D acc) p

/-- Apply `SoJWrapState` to a concrete `SoJLeaf` (leaving Johnson leaves unchanged). -/
@[expose] def applyWraps (m : ℕ) (w : SoJWrapState) (leaf : SoJLeaf) : SoJLeaf :=
  if leaf.isJohnson then leaf
  else
    let p₁ := applyPiecesPart m w.pieces leaf.part
    let p₂ := if w.hasRootExtend then SoJPartData.extend m w.rootKeep w.rootFallback p₁ else p₁
    SoJLeaf.ofPart p₂

/-- Semantic meaning of applying `pieces` innermost-first via `SplitOrJohnson.addPiece`. -/
theorem toColoredPartitionAt_applyPiecesPart (m : ℕ) (pieces : List (List ℕ)) (p : SoJPartData) :
    (applyPiecesPart m pieces p).toColoredPartitionAt m =
      pieces.foldl (fun acc D => Cslib.Combinatorics.SplitOrJohnson.addPiece (setOf m D) acc)
        (p.toColoredPartitionAt m) := by
  induction pieces generalizing p with
  | nil => rfl
  | cons D Ds ih =>
    simp only [applyPiecesPart, List.foldl_cons] at ih ⊢
    rw [ih, SoJPartData.toColoredPartitionAt_addPiece]

/-- Semantic meaning of `applyWraps` on a concrete leaf. -/
theorem toSplitJohnsonOutAt_applyWraps (m : ℕ) (w : SoJWrapState) (leaf : SoJLeaf) :
    some ((applyWraps m w leaf).toSplitJohnsonOutAt m) =
      let base : Option (SplitJohnsonOut (Fin m)) :=
        w.pieces.foldl (fun acc D => addPieceOut (setOf m D) acc)
          (some (leaf.toSplitJohnsonOutAt m))
      if w.hasRootExtend then
        extendOut (setOf m w.rootKeep) (fun x : Fin m => w.rootFallback.getD x.val 0) base
      else base := by
  have hfold_inr (J : CellJohnson (Fin m)) (ps : List (List ℕ)) :
      ps.foldl (fun acc D => addPieceOut (setOf m D) acc) (some (Sum.inr J)) =
        some (Sum.inr J) := by
    induction ps with
    | nil => rfl
    | cons _ _ ih => simpa only [List.foldl_cons, addPieceOut_inr] using ih
  have hfold_inl (p : ColoredPartition (Fin m) ℕ) (ps : List (List ℕ)) :
      ps.foldl (fun acc D => addPieceOut (setOf m D) acc) (some (Sum.inl p)) =
        some (Sum.inl (ps.foldl (fun acc D =>
          Cslib.Combinatorics.SplitOrJohnson.addPiece (setOf m D) acc) p)) := by
    induction ps generalizing p with
    | nil => rfl
    | cons _ _ ih => simpa only [List.foldl_cons, addPieceOut_inl] using ih _
  by_cases hj : leaf.isJohnson
  · simp only [applyWraps, hj, ↓reduceIte, SoJLeaf.toSplitJohnsonOutAt, hfold_inr]
    split_ifs <;> simp [extendOut_inr]
  · simp only [applyWraps, hj, Bool.false_eq_true, ↓reduceIte, SoJLeaf.toSplitJohnsonOutAt,
      hfold_inl, ← toColoredPartitionAt_applyPiecesPart]
    split_ifs with he
    · exact SoJPartData.toColoredPartitionAt_extend m w.rootKeep w.rootFallback _
    · rfl

private theorem foldl_addPiece_bounds (m : ℕ) (p : SoJPartData) (ps : List (List ℕ)) :
    let acc := ps.foldl (fun a D => SoJPartData.addPiece m D a) p
    acc.deg ≤ max m p.deg ∧
      acc.colors.length ≤ max m p.colors.length ∧
      (∀ c ∈ acc.colors, c ≤ (encSoJPartData p).length + ps.length) ∧
      acc.blocks.length ≤ max m p.blocks.length ∧
      ∀ b ∈ acc.blocks, (encList encUnary b).length ≤
        (encTupleTable ps).length + (encSoJPartData p).length := by
  induction ps using List.reverseRecOn with
  | nil =>
    refine ⟨le_max_right _ _, le_max_right _ _, fun c hc => ?_, le_max_right _ _, fun b hb => ?_⟩
    · have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        p.colors c hc
      have h2 := encSoJPartData_colors_length_le p
      enc_len at h1
    · have h1 := SizedListEncoding.length_elem_le (encA := encList encUnary)
        (encL := encTupleTable) p.blocks b hb
      have h2 := encSoJPartData_blocks_length_le p
      omega
  | append_singleton qs D ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize qs.foldl (fun a D => SoJPartData.addPiece m D a) p = prev at ih ⊢
    obtain ⟨_, _, hcol, _, hblk⟩ := ih
    refine ⟨le_max_left _ _, by simp [SoJPartData.addPiece], fun c hc => ?_,
      by simp [SoJPartData.addPiece], fun b hb => ?_⟩
    · simp only [SoJPartData.addPiece, List.mem_map, List.mem_range] at hc
      obtain ⟨u, _, rfl⟩ := hc
      split_ifs
      · exact Nat.zero_le _
      · by_cases hu : u < prev.colors.length
        · rw [List.getD_eq_getElem _ _ hu]
          have := hcol _ (List.getElem_mem hu)
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]
          simp only [List.length_append, List.length_singleton]
          omega
    · simp only [SoJPartData.addPiece, List.mem_map, List.mem_range] at hb
      obtain ⟨u, _, rfl⟩ := hb
      split_ifs
      · have h1 := SizedListEncoding.length_elem_le (encA := encList encUnary)
          (encL := encTupleTable) (qs ++ [D]) D (List.mem_append_right _ (by simp))
        omega
      · by_cases hu : u < prev.blocks.length
        · rw [List.getD_eq_getElem _ _ hu]
          have h1 := hblk _ (List.getElem_mem hu)
          have h2 : (encTupleTable qs).length ≤ (encTupleTable (qs ++ [D])).length :=
            length_encList_sublist (encList encUnary) (List.sublist_append_left qs [D])
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]
          simp only [encList]
          exact Nat.zero_le _

@[ext] private structure PiecesQuery where
  deg : ℕ
  pieces : List (List ℕ)
  part : SoJPartData
  deriving DecidableEq

private enc_structure encPiecesQuery : PiecesQuery where
  deg : encUnary,
  pieces : encTupleTable,
  part : encSoJPartData

/-- `applyPiecesPart` is computable in polynomial time via `foldlWith`. -/
@[fun_prop] theorem computableInPolyTime_applyPiecesPart {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {pieces : γ → List (List ℕ)} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hps : ComputableInPolyTime pieces encIn encTupleTable)
    (hp : ComputableInPolyTime p encIn encSoJPartData) :
    ComputableInPolyTime (fun a => applyPiecesPart (m a) (pieces a) (p a))
      encIn encSoJPartData := by
  have hfn : ComputableInPolyTime (fun q : PiecesQuery => applyPiecesPart q.deg q.pieces q.part)
      encPiecesQuery encSoJPartData := by
    refine foldlWith (par := PiecesQuery.deg) (list := PiecesQuery.pieces)
      (init := PiecesQuery.part)
      (step := fun m acc D => SoJPartData.addPiece m D acc) (by fun_prop) (by fun_prop)
      (by fun_prop) (by polytime)
      (B := fun q =>
        let L := (encPiecesQuery q).length
        2 * L + 2 + 3 * (L * (4 * L + 1)))
      (by growth_poly) fun q i _ => ?_
    set L := (encPiecesQuery q).length
    have hmL : q.deg ≤ L := by have h := encPiecesQuery_deg_length_le q; enc_len at h
    have hpL : (encSoJPartData q.part).length ≤ L := encPiecesQuery_part_length_le q
    have hpsL : (encTupleTable q.pieces).length ≤ L := encPiecesQuery_pieces_length_le q
    have hsub : (encTupleTable (q.pieces.take i)).length ≤ (encTupleTable q.pieces).length :=
      length_encList_sublist (encList encUnary) (List.take_sublist i q.pieces)
    have htlen : (q.pieces.take i).length ≤ L :=
      (SizedListEncoding.length_le (encA := encList encUnary) (encL := encTupleTable)
        (q.pieces.take i)).trans (hsub.trans hpsL)
    obtain ⟨hdeg, hclen, hcmem, hblen, hbmem⟩ :=
      foldl_addPiece_bounds q.deg q.part (q.pieces.take i)
    have hpd : q.part.deg ≤ L := by
      have h := encSoJPartData_deg_length_le q.part
      enc_len at h
    have hpcl : q.part.colors.length ≤ L :=
      (SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) _).trans
        ((encSoJPartData_colors_length_le q.part).trans hpL)
    have hpbl : q.part.blocks.length ≤ L :=
      (SizedListEncoding.length_le (encA := encList encUnary) (encL := encTupleTable) _).trans
        ((encSoJPartData_blocks_length_le q.part).trans hpL)
    have hcenc : (encList encUnary ((q.pieces.take i).foldl
        (fun a D => SoJPartData.addPiece q.deg D a) q.part).colors).length ≤ L * (4 * L + 1) := by
      refine (length_encList_unary_le (hclen.trans (max_le hmL hpcl)) fun c hc =>
        (hcmem c hc).trans (by omega : (encSoJPartData q.part).length + (q.pieces.take i).length ≤
          2 * L)).trans ?_
      nlinarith
    have hbenc : (encTupleTable ((q.pieces.take i).foldl
        (fun a D => SoJPartData.addPiece q.deg D a) q.part).blocks).length ≤ L * (4 * L + 1) := by
      refine (length_encList_le_mul (encList encUnary) (hblen.trans (max_le hmL hpbl)) fun b hb =>
        (hbmem b hb).trans (by omega : (encTupleTable (q.pieces.take i)).length +
          (encSoJPartData q.part).length ≤ 2 * L)).trans ?_
      nlinarith
    have hdeg' : ((q.pieces.take i).foldl
        (fun a D => SoJPartData.addPiece q.deg D a) q.part).deg ≤ L := hdeg.trans (max_le hmL hpd)
    enc_len [encSoJPartData_apply, encSoJPartDataFields]
  exact hfn.comp (encPiecesQuery_mk_polyTime hm hps hp)

/-- `applyWraps` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_applyWraps {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {w : γ → SoJWrapState} {leaf : γ → SoJLeaf}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encSoJWrapState)
    (hl : ComputableInPolyTime leaf encIn encSoJLeaf) :
    ComputableInPolyTime (fun a => applyWraps (m a) (w a) (leaf a)) encIn encSoJLeaf := by
  polytime [applyWraps]

/-- Concrete bipartite Split-or-Johnson frame (`bsoj t V₁ V₂ A`). -/
@[ext] structure BipSoJFrame where
  /-- Ambient domain size `m`. -/
  deg : ℕ
  /-- Dominant-class size threshold `t`. -/
  threshold : ℕ
  /-- Polynomial cap on `d`-ary tuple enumeration (`≥ 64 * t ^ 12` under `BInv`). -/
  tupleCap : ℕ
  /-- Active left vertices `V₁ ⊆ [0, deg)`. -/
  points : List ℕ
  /-- Active right cells `V₂` as lists of points in `[0, deg)`. -/
  cells : List (List ℕ)
  /-- Row-major Boolean adjacency table of length `deg * cells.length`. -/
  adjBits : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BipSoJFrame`. -/
enc_structure encBipSoJFrame : BipSoJFrame where
  deg : encUnary,
  threshold : encUnary,
  tupleCap : encUnary,
  points : (encList encUnary),
  cells : encTupleTable,
  adjBits : (encList encBool)

attribute [fun_prop] encBipSoJFrame_deg_polyTime encBipSoJFrame_threshold_polyTime
  encBipSoJFrame_tupleCap_polyTime encBipSoJFrame_points_polyTime
  encBipSoJFrame_cells_polyTime encBipSoJFrame_adjBits_polyTime encBipSoJFrame_mk_polyTime

/-- Look up edge `(x, j)` in a flat row-major Boolean table of width `nCells`. -/
@[expose] def adjGet (adjBits : List Bool) (nCells x j : ℕ) : Bool :=
  adjBits.getD (x * nCells + j) false

/-- Look up edge `(x, j)` on a `BipSoJFrame`. -/
abbrev BipSoJFrame.edge (fr : BipSoJFrame) (x j : ℕ) : Bool :=
  adjGet fr.adjBits fr.cells.length x j

/-- Decode a `BipSoJFrame`'s adjacency table into `Fin fr.deg → Finset (Fin fr.deg) → Bool`. -/
@[expose] def BipSoJFrame.toRel (fr : BipSoJFrame) (x : Fin fr.deg) (s : Finset (Fin fr.deg)) :
    Bool :=
  (List.range fr.cells.length).any fun j =>
    decide (setOf fr.deg (fr.cells.getD j []) = s) && fr.edge x.val j

/-- When cells decode without duplicates, `fr.toRel` agrees with `fr.edge` on cell `j`. -/
theorem BipSoJFrame.toRel_cell {fr : BipSoJFrame}
    (hnd : (fr.cells.map (setOf fr.deg)).Nodup) (x : Fin fr.deg) {j : ℕ}
    (hj : j < fr.cells.length) :
    fr.toRel x (setOf fr.deg (fr.cells.getD j [])) = fr.edge x.val j := by
  rw [toRel, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hk h
    have hkeq : k = j := by
      have h1 : (fr.cells.map (setOf fr.deg))[k]'(by simpa using hk) =
          (fr.cells.map (setOf fr.deg))[j]'(by simpa using hj) := by
        have h1' := h.1
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj] at h1'
        simpa only [List.getElem_map] using h1'
      exact (List.Nodup.getElem_inj_iff hnd).mp h1
    exact hkeq ▸ h.2
  · intro he
    exact ⟨j, List.mem_range.mpr hj, by simp [he]⟩

/-- Unified DFS stack frame for single-node Split-or-Johnson choice-tree expansion:
* `kind = 0`: uniprimitive root (`soj c t` on `rootColoring`, threshold `bip.threshold`).
* `kind = 1`: bipartite Split-or-Johnson node (`bsoj` on `bip`, wrapped by `wraps`).
* `kind = 2`: incremental base-case enumeration step (`enumPrefix` chosen, `enumRest` remaining). -/
@[ext] structure SoJStackFrame where
  /-- Frame kind (`0` = root, `1` = bipartite node, `2` = incremental base enumeration). -/
  kind : ℕ
  /-- Input `2`-coherent coloring (used when `kind = 0`). -/
  rootColoring : PairColoring
  /-- Bipartite state (carries `threshold` and `tupleCap` for all kinds). -/
  bip : BipSoJFrame
  /-- Accumulated dropped-piece and root-extension wrapper state. -/
  wraps : SoJWrapState
  /-- Chosen cell-index prefix for `kind = 2` base enumeration. -/
  enumPrefix : List ℕ
  /-- Remaining cell indices for `kind = 2` base enumeration. -/
  enumRest : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJStackFrame`. -/
enc_structure encSoJStackFrame : SoJStackFrame where
  kind : encUnary,
  rootColoring : encPairColoring,
  bip : encBipSoJFrame,
  wraps : encSoJWrapState,
  enumPrefix : (encList encUnary),
  enumRest : (encList encUnary)

attribute [fun_prop] encSoJStackFrame_kind_polyTime encSoJStackFrame_rootColoring_polyTime
  encSoJStackFrame_bip_polyTime encSoJStackFrame_wraps_polyTime
  encSoJStackFrame_enumPrefix_polyTime encSoJStackFrame_enumRest_polyTime
  encSoJStackFrame_mk_polyTime

/-- Result of expanding one `SoJStackFrame`: emitted leaves, spawned child frames, and failure
flag (`true` iff the step had an empty branch set or some branch hit `none`, violating
`ChoiceTree.Live` or `ChoiceTree.AllLeaves (· ≠ none)`). -/
@[ext] structure SoJStepOut where
  /-- Concrete leaves emitted at this expansion step (already wrapped by `wraps`). -/
  leaves : List SoJLeaf
  /-- Child DFS stack frames to push onto the worklist. -/
  children : List SoJStackFrame
  /-- `true` iff the step produced an empty branch set or hit a `none` branch. -/
  failed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SoJStepOut`. -/
enc_structure encSoJStepOut : SoJStepOut where
  leaves : (encList encSoJLeaf),
  children : (encList encSoJStackFrame),
  failed : encBool

attribute [fun_prop] encSoJStepOut_leaves_polyTime encSoJStepOut_children_polyTime
  encSoJStepOut_failed_polyTime encSoJStepOut_mk_polyTime

/-- Construct the initial root `SoJStackFrame` for `soj c t` with tuple cap `cap`. -/
@[expose] def sojRootFrame (C : PairColoring) (t cap : ℕ) : SoJStackFrame :=
  ⟨0, C, ⟨C.numVerts, t, cap, [], [], []⟩, ⟨[], false, [], []⟩, [], []⟩

/-- `sojRootFrame` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sojRootFrame {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → PairColoring} {t cap : γ → ℕ}
    (hC : ComputableInPolyTime C encIn encPairColoring)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) :
    ComputableInPolyTime (fun a => sojRootFrame (C a) (t a) (cap a)) encIn encSoJStackFrame := by
  polytime [sojRootFrame]

/-! ### 2. Polytime arithmetic and bipartite Split-or-Johnson primitives -/

private def clogStep (v n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (st.1 < n) then (v * st.1, st.2 + 1) else st

/-- Computable ceiling logarithm `⌈log_v n⌉` (`0` if `v < 2`). -/
def clogD (v n : ℕ) : ℕ :=
  if decide (v < 2) then 0 else ((clogStep v n)^[n] (1, 0)).2

private theorem iterate_clogStep {v n : ℕ} (hv : 1 < v) (i : ℕ) :
    (clogStep v n)^[i] (1, 0) = (v ^ min i (Nat.clog v n), min i (Nat.clog v n)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, clogStep]
    rcases Nat.lt_or_ge i (Nat.clog v n) with h | h
    · rw [Nat.min_eq_left h.le, Nat.min_eq_left h]
      simp [Nat.pow_lt_of_lt_clog h, pow_succ, mul_comm]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]
      simp [Nat.not_lt.mpr (Nat.le_pow_clog hv n)]

/-- `clogD v n` equals `Nat.clog v n`. -/
@[simp, scoped grind =] theorem clogD_eq (v n : ℕ) : clogD v n = Nat.clog v n := by
  rw [clogD]
  split_ifs with hv
  · exact (Nat.clog_of_left_le_one (by simpa using hv) n).symm
  · rw [iterate_clogStep (by simp at hv; omega)]
    exact Nat.min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by simp at hv; omega)).le)

/-- `clogD` is computable in polynomial time on unary `(v, n)`. -/
@[fun_prop] theorem computableInPolyTime_clogD {γ : Type} {encIn : γ ↪ List Bool}
    {v n : γ → ℕ} (hv : ComputableInPolyTime v encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => clogD (v a) (n a)) encIn encUnary := by
  have hloop : ComputableInPolyTime (fun p : ℕ × ℕ => ((clogStep p.1 p.2)^[p.2] (1, 0)).2)
      (encProd encUnary encUnary) encUnary := by
    refine (iterateWith_spec (par := id) (count := Prod.snd) (init := fun _ => (1, 0))
      (step := fun p st => clogStep p.1 p.2 st) (by fun_prop) (by fun_prop) (const (1, 0))
      (by polytime [clogStep])
      (fun p i st => st.1 ≤ max 1 (p.1 * p.2) ∧ st.2 ≤ i)
      (fun _ => ⟨le_max_left _ _, le_rfl⟩)
      (fun p i st _ ⟨h1, h2⟩ => by
        dsimp only [clogStep]
        split_ifs with hlt
        · exact ⟨(Nat.mul_le_mul_left p.1 (of_decide_eq_true hlt).le).trans (le_max_right _ _),
            by omega⟩
        · exact ⟨h1, by omega⟩)
      (size := fun p => 2 * (1 + p.1 * p.2) + 2 + p.2)
      (by
        have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (1 + p.1 * p.2) + 2 + p.2)
            (encProd encUnary encUnary) encUnary := by polytime
        exact h1.polyBounded)
      fun p i st hi ⟨h1, h2⟩ => by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega).1.snd'
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => clogD p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < 2))
      (encProd encUnary encUnary) encBool).ite' (const 0) hloop
  exact hbase.comp (hv.prod hn)

/-- Concrete arity `min s (6 * clogD v n₁)`. -/
@[expose] def arityD (v s n₁ : ℕ) : ℕ := min s (6 * clogD v n₁)

/-- `arityD` equals `SplitOrJohnson.arity`. -/
@[simp, scoped grind =] theorem arityD_eq (v s n₁ : ℕ) : arityD v s n₁ = arity v s n₁ := by
  rw [arityD, arity_eq, clogD_eq]

/-- `arityD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_arityD {γ : Type} {encIn : γ ↪ List Bool}
    {v s n₁ : γ → ℕ} (hv : ComputableInPolyTime v encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hn : ComputableInPolyTime n₁ encIn encUnary) :
    ComputableInPolyTime (fun a => arityD (v a) (s a) (n₁ a)) encIn encUnary := by
  polytime [arityD]

/-- Concrete complemented degree `sOfD v d₁`. -/
@[expose] def sOfD (v d₁ : ℕ) : ℕ := if decide (v < 2 * d₁) then v - d₁ else d₁

/-- `sOfD` equals `SplitOrJohnson.sOf`. -/
@[simp, scoped grind =] theorem sOfD_eq (v d₁ : ℕ) : sOfD v d₁ = sOf v d₁ := by
  rw [sOfD, sOf_eq]
  split_ifs <;> simp_all

/-- `sOfD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sOfD {γ : Type} {encIn : γ ↪ List Bool}
    {v d₁ : γ → ℕ} (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d₁ encIn encUnary) :
    ComputableInPolyTime (fun a => sOfD (v a) (d₁ a)) encIn encUnary := by
  polytime [sOfD]

/-- Concrete base-case test deciding `IsBase t v`. -/
@[expose] def isBaseD (t v : ℕ) : Bool :=
  let c := clogD 2 (2 * t)
  decide (v * v ≤ 27 * (c * (c * c)))

/-- `isBaseD t v` decides `IsBase t v`. -/
@[simp, scoped grind =] theorem isBaseD_eq_true_iff (t v : ℕ) :
    isBaseD t v = true ↔ IsBase t v := by
  rw [isBaseD, isBase_iff, clogD_eq, decide_eq_true_eq]
  have h1 : v * v = v ^ 2 := by ring
  have h2 : Nat.clog 2 (2 * t) * (Nat.clog 2 (2 * t) * Nat.clog 2 (2 * t)) =
      Nat.clog 2 (2 * t) ^ 3 := by ring
  rw [h1, h2]

/-- `isBaseD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isBaseD {γ : Type} {encIn : γ ↪ List Bool}
    {t v : γ → ℕ} (ht : ComputableInPolyTime t encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a => isBaseD (t a) (v a)) encIn encBool := by
  polytime [isBaseD]

/-- Exact binomial equality test `target = v.choose s`, certified in polynomial time via
`ComputableInPolyTime.binary_choose`. -/
@[expose] def chooseEqD (v s target : ℕ) : Bool := decide (target = v.choose s)

/-- `chooseEqD v s target` decides `target = v.choose s`. -/
@[simp, scoped grind =] theorem chooseEqD_eq_true_iff (v s target : ℕ) :
    chooseEqD v s target = true ↔ target = v.choose s := by
  simp [chooseEqD]

/-- `chooseEqD` is computable in polynomial time on unary `(v, s, target)` by comparing binary
encodings via `binary_choose` and `unary_to_binary`. -/
@[fun_prop] theorem computableInPolyTime_chooseEqD {γ : Type} {encIn : γ ↪ List Bool}
    {v s target : γ → ℕ} (hv : ComputableInPolyTime v encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime target encIn encUnary) :
    ComputableInPolyTime (fun a => chooseEqD (v a) (s a) (target a)) encIn encBool := by
  have h1 : ComputableInPolyTime target encIn encNat := unary_to_binary.comp ht
  have h2 : ComputableInPolyTime (fun a => (v a).choose (s a)) encIn encNat := binary_choose' hv hs
  polytime [chooseEqD]

/-- Degree of `x` into cell list `0 .. nCells - 1`. -/
@[expose] def degD (fr : BipSoJFrame) (x : ℕ) : ℕ :=
  ((List.range fr.cells.length).filter fun j => fr.edge x j).length

/-- Bipartite twin class of `x` in `fr.points` over a subset `js` of cell indices. -/
@[expose] def bipTwinClassOn (fr : BipSoJFrame) (js : List ℕ) (x : ℕ) : List ℕ :=
  fr.points.filter fun y => js.all fun j => fr.edge x j == fr.edge y j

/-- Bipartite twin class of `x` in `fr.points` over all cells of `fr`. -/
abbrev bipTwinClassD (fr : BipSoJFrame) (x : ℕ) : List ℕ :=
  bipTwinClassOn fr (List.range fr.cells.length) x

/-- Twin-free points of `fr.points` having degree `d`. -/
@[expose] def tfDegD (fr : BipSoJFrame) (d : ℕ) : List ℕ :=
  fr.points.filter fun x => decide ((bipTwinClassD fr x).length = 1 ∧ degD fr x = d)

/-- Degrees `d` whose twin-free class has size `> fr.threshold`. -/
@[expose] def bigDegsD (fr : BipSoJFrame) : List ℕ :=
  (fr.points.map (degD fr)).filter fun d => decide (fr.threshold < (tfDegD fr d).length)

/-- Minimum natural element of a list (`0` on `[]`). -/
@[expose] def minNatList : List ℕ → ℕ
  | [] => 0
  | a :: l => l.foldl min a

/-- On a nonempty list, `minNatList l` equals `l.toFinset.min'`. -/
theorem minNatList_eq_min' {l : List ℕ} (hl : l.toFinset.Nonempty) :
    minNatList l = l.toFinset.min' hl := by
  have hfold (a : ℕ) (t : List ℕ) :
      t.foldl min a = (insert a t.toFinset : Finset ℕ).min' (insert_nonempty a _) := by
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      rw [List.foldl_cons, ih (min a b), List.toFinset_cons]
      rcases t.toFinset.eq_empty_or_nonempty with he | hne
      · simp [he]
      · rw [Finset.min'_insert _ _ hne, Finset.min'_insert _ _ (insert_nonempty b _),
          Finset.min'_insert _ _ hne, min_assoc]
  cases l with
  | nil => simp at hl
  | cons a t => simpa only [minNatList, List.toFinset_cons] using hfold a t

/-- When `l.toFinset = S` and `S` is nonempty, `l ≠ []` and `minNatList l = S.min' hS`. -/
theorem minNatList_of_toFinset_eq {l : List ℕ} {S : Finset ℕ}
    (heq : l.toFinset = S) (hS : S.Nonempty) : l ≠ [] ∧ minNatList l = S.min' hS :=
  ⟨fun h => hS.ne_empty (heq.symm.trans (by simp [h])),
    by simpa only [heq] using minNatList_eq_min' (l := l) (heq.symm ▸ hS)⟩

/-- When `l.toFinset = S` and `S` is empty, `l = []`. -/
theorem eq_nil_of_toFinset_eq {l : List ℕ} {S : Finset ℕ}
    (heq : l.toFinset = S) (hS : ¬ S.Nonempty) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => hS ⟨x, heq ▸ List.mem_toFinset.mpr hx⟩

/-- `minNatList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_minNatList {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => minNatList (l a)) encIn encUnary := by
  have hfn : ComputableInPolyTime minNatList (encList encUnary) encUnary := by
    have hne : ComputableInPolyTime (fun xs : List ℕ => xs.foldl min (xs.headD 0))
        (encList encUnary) encUnary := by
      refine foldl' (list := id) (init := fun xs : List ℕ => xs.headD 0) (step := min)
        (by fun_prop) (by polytime) (by polytime)
        (B := fun xs => (encList encUnary xs).length) (by growth_poly) fun xs i _ => ?_
      have hfold : ∀ (ys : List ℕ) (acc : ℕ), ys.foldl min acc ≤ acc := fun ys => by
        induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys ih => intro acc; exact (ih (min acc y)).trans (min_le_left _ _)
      have hhd : xs.headD 0 ≤ (encList encUnary xs).length := by
        cases xs with
        | nil => simp
        | cons x l =>
          have h := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            (x :: l) x List.mem_cons_self
          simpa [encUnary_apply] using h
      simpa [encUnary_apply] using (hfold _ _).trans hhd
    refine hne.of_enc_eq fun xs => congrArg encUnary ?_
    cases xs with
    | nil => rfl
    | cons x l => simp [minNatList]
  exact hfn.comp hl

/-- Concrete `twinPart` partition on a `BipSoJFrame`. -/
@[expose] def twinPartData (fr : BipSoJFrame) : SoJPartData :=
  ⟨fr.deg,
    (List.range fr.deg).map fun x => Nat.pair (bipTwinClassD fr x).length (degD fr x),
    (List.range fr.deg).map fun x =>
      if decide ((bipTwinClassD fr x).length = 1) then tfDegD fr (degD fr x)
      else bipTwinClassD fr x⟩

/-- Concrete trimmed Johnson-scheme data for `(V₁', V₂, sOf v d₁, fOf V₂ A d₁)`. -/
@[expose] def johnsonData (fr : BipSoJFrame) (pts : List ℕ) (d₁ : ℕ) : SoJJohnsonData :=
  let v := fr.cells.length
  let comp := decide (v < 2 * d₁)
  SoJJohnsonData.trimData fr.deg ⟨fr.deg, pts, fr.cells, sOfD v d₁,
    (List.range fr.deg).map fun x =>
      (List.range v).filter fun j => if comp then !(fr.edge x j) else fr.edge x j⟩

/-- Concrete `pickSide` returning the subset of cell indices (either `js` or `[0, v) \ js`). -/
@[expose] def pickSideData (fr : BipSoJFrame) (pts : List ℕ) (js : List ℕ) : List ℕ :=
  let sub : BipSoJFrame := { fr with points := pts }
  if pts.all fun x => decide (2 * (bipTwinClassOn sub js x).length < pts.length + 2) then js
  else (List.range fr.cells.length).filter fun j => !(decide (j ∈ js))

/-- Concrete `selThird` on a vertex/cell index list `dom` colored by `col`. -/
@[expose] def selThirdData (dom : List ℕ) (col : List ℕ) : List ℕ :=
  let cols : List ℕ := rankList (dom.map fun x => col.getD x 0)
  (cols.find? fun k =>
      decide (dom.length < 3 * (dom.filter fun x => decide (col.getD x 0 = k)).length)).elim
    (let k := ((List.range (cols.length + 1)).find? fun i =>
        decide (dom.length < 3 * (dom.filter fun x =>
          decide (col.getD x 0 ∈ cols.take i)).length)).getD cols.length;
      dom.filter fun x => decide (col.getD x 0 ∈ cols.take k))
    (fun k => dom.filter fun x => decide (col.getD x 0 = k))

/-- Restrict a `BipSoJFrame` to a new point list `pts` and selected cell-index list `js`. -/
@[expose] def restrictBipFrame (fr : BipSoJFrame) (pts : List ℕ) (js : List ℕ) : BipSoJFrame :=
  let newCells := js.map fun j => fr.cells.getD j []
  let newAdj := (List.range fr.deg).flatMap fun x => js.map fun j => fr.edge x j
  ⟨fr.deg, fr.threshold, fr.tupleCap, pts, newCells, newAdj⟩

/-- Degree agreement between `degD` and `SplitOrJohnson.deg` when cells decode
without duplicates. -/
theorem degD_eq_deg {fr : BipSoJFrame} (hnd : (fr.cells.map (setOf fr.deg)).Nodup)
    (x : Fin fr.deg) : degD fr x.val = deg (famOf fr.deg fr.cells) fr.toRel x := by
  rw [degD, deg_eq, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij
    (fun j _ => setOf fr.deg (fr.cells.getD j []))
    (fun j hj => by
      have hj' := List.mem_filter.mp (List.mem_toFinset.mp hj)
      have hlt := List.mem_range.mp hj'.1
      refine mem_filter.mpr ⟨mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hlt ▸ List.getElem_mem hlt,
        rfl⟩, by rw [fr.toRel_cell hnd x hlt]; exact hj'.2⟩)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₁)).1
      have h2 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₂)).1
      have hmap : (fr.cells.map (setOf fr.deg))[j₁]'(by simpa using h1) =
          (fr.cells.map (setOf fr.deg))[j₂]'(by simpa using h2) := by
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
        simpa only [List.getElem_map] using heq
      exact (List.Nodup.getElem_inj_iff hnd).mp hmap)
    (fun s hs => by
      obtain ⟨hsf, hrel⟩ := mem_filter.mp hs
      obtain ⟨c, hc, rfl⟩ := mem_famOf.mp hsf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      refine ⟨j, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩),
        by rw [List.getD_eq_getElem _ _ hj]⟩
      rwa [← List.getD_eq_getElem _ _ hj, fr.toRel_cell hnd x hj] at hrel)

/-- Exact decoding of `bipTwinClassOn` to `CoherentConfig.bipTwinClass`. -/
theorem setOf_bipTwinClassOn {fr : BipSoJFrame}
    (hnd : (fr.cells.map (setOf fr.deg)).Nodup) {js : List ℕ} (hjs : ∀ j ∈ js, j < fr.cells.length)
    (x : Fin fr.deg) :
    setOf fr.deg (bipTwinClassOn fr js x.val) =
      bipTwinClass (setOf fr.deg fr.points) (cellsOf fr.deg fr.cells js) fr.toRel x := by
  ext y
  simp only [bipTwinClassOn, setOf_filter, mem_filter, mem_setOf, mem_bipTwinClass,
    List.all_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ⟨fun h s hs => ?_, fun h j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
    rw [fr.toRel_cell hnd y (hjs j hj), fr.toRel_cell hnd x (hjs j hj)]
    exact h j hj
  · have := h (setOf fr.deg (fr.cells.getD j [])) (mem_cellsOf.mpr ⟨j, hj, rfl⟩)
    rw [fr.toRel_cell hnd y (hjs j hj), fr.toRel_cell hnd x (hjs j hj)] at this
    exact this

/-- Exact decoding of `bipTwinClassD` to `CoherentConfig.bipTwinClass`. -/
theorem setOf_bipTwinClassD {fr : BipSoJFrame}
    (hnd : (fr.cells.map (setOf fr.deg)).Nodup) (x : Fin fr.deg) :
    setOf fr.deg (bipTwinClassD fr x.val) =
      bipTwinClass (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x := by
  have hcells : cellsOf fr.deg fr.cells (List.range fr.cells.length) = famOf fr.deg fr.cells := by
    ext s
    simp only [mem_cellsOf, mem_famOf, List.mem_range]
    exact ⟨fun ⟨j, hj, hs⟩ => ⟨_, List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj, hs⟩,
      fun ⟨c, hc, hs⟩ => let ⟨j, hj, hcj⟩ := List.getElem_of_mem hc
        ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj, hcj]⟩⟩
  rw [← hcells]
  exact setOf_bipTwinClassOn hnd (fun _ hj => List.mem_range.mp hj) x

/-- Exact cardinality agreement of `bipTwinClassD` with `SplitOrJohnson.tw`. -/
theorem length_bipTwinClassD_eq_tw {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (x : Fin fr.deg) :
    (bipTwinClassD fr x.val).length =
      tw (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x := by
  rw [tw_eq, ← setOf_bipTwinClassD hcnd x]
  unfold bipTwinClassD bipTwinClassOn
  exact (card_setOf_of_nodup (hpnd.filter _)
    fun u hu => hplt u (List.mem_filter.mp hu).1).symm

/-- Exact decoding of `tfDegD` to `SplitOrJohnson.tfDeg`. -/
theorem setOf_tfDegD_eq {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (d : ℕ) :
    setOf fr.deg (tfDegD fr d) =
      tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d := by
  ext x
  simp only [tfDegD, setOf_filter, mem_filter, mem_setOf, decide_eq_true_eq, mem_tfDeg,
    length_bipTwinClassD_eq_tw hpnd hplt hcnd x, degD_eq_deg hcnd x]

/-- Exact membership characterization of `bigDegsD` against `SplitOrJohnson.bigDegs`. -/
theorem mem_bigDegsD_iff {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (d : ℕ) :
    d ∈ bigDegsD fr ↔
      d ∈ bigDegs fr.threshold (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel := by
  have htf (k : ℕ) : (tfDegD fr k).length =
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel k).card := by
    rw [← setOf_tfDegD_eq hpnd hplt hcnd k, tfDegD]
    exact (card_setOf_of_nodup (hpnd.filter _) fun u hu => hplt u (List.mem_filter.mp hu).1).symm
  simp only [bigDegsD, List.mem_filter, List.mem_map, decide_eq_true_eq, mem_bigDegs, htf]
  exact and_congr_left fun _ =>
    ⟨fun ⟨u, hu, hd⟩ => ⟨⟨u, hplt u hu⟩, mem_setOf.mpr hu, degD_eq_deg hcnd ⟨u, hplt u hu⟩ ▸ hd⟩,
      fun ⟨x, hx, hd⟩ => ⟨x.val, mem_setOf.mp hx, (degD_eq_deg hcnd x).trans hd⟩⟩

/-- Semantic agreement and invariant preservation for `restrictBipFrame`: preserves parameters,
decodes `cells` to `cellsOf fr.deg fr.cells js` without duplicates, and preserves `toRel`. -/
theorem restrictBipFrame_spec {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts js : List ℕ}
    (hjs_nd : js.Nodup) (hjs_lt : ∀ j ∈ js, j < fr.cells.length) :
    let fr' := restrictBipFrame fr pts js
    fr'.deg = fr.deg ∧ fr'.threshold = fr.threshold ∧ fr'.tupleCap = fr.tupleCap ∧
      setOf fr.deg fr'.points = setOf fr.deg pts ∧
      famOf fr.deg fr'.cells = cellsOf fr.deg fr.cells js ∧
      (fr'.cells.map (setOf fr.deg)).Nodup ∧
      ∀ (x : Fin fr.deg) {s : Finset (Fin fr.deg)},
        s ∈ cellsOf fr.deg fr.cells js → fr'.toRel x s = fr.toRel x s := by
  dsimp only
  have hnd' : ((restrictBipFrame fr pts js).cells.map (setOf fr.deg)).Nodup := by
    rw [restrictBipFrame, List.map_map]
    refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => ?_) hjs_nd
    have h1 := hjs_lt j₁ hj₁
    have h2 := hjs_lt j₂ hj₂
    have hmap : (fr.cells.map (setOf fr.deg))[j₁]'(by simpa using h1) =
        (fr.cells.map (setOf fr.deg))[j₂]'(by simpa using h2) := by
      simp only [Function.comp_apply, List.getD_eq_getElem _ _ h1,
        List.getD_eq_getElem _ _ h2] at heq
      simpa only [List.getElem_map] using heq
    exact (List.Nodup.getElem_inj_iff hcnd).mp hmap
  refine ⟨rfl, rfl, rfl, rfl, ?_, hnd', fun x s hs => ?_⟩
  · ext s
    simp [restrictBipFrame, mem_famOf, mem_cellsOf]
  · obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have hcell : (restrictBipFrame fr pts js).cells.getD k [] = fr.cells.getD js[k] [] := by
      rw [restrictBipFrame, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    have hedge : (restrictBipFrame fr pts js).edge x.val k = fr.edge x.val js[k] := by
      change ((List.range fr.deg).flatMap fun u => js.map fun j => fr.edge u j).getD
        (x.val * (js.map fun j => fr.cells.getD j []).length + k) false = fr.edge x.val js[k]
      rw [List.length_map, List.getD_eq_getElem?_getD,
        List.getElem?_flatMap_mul_add (List.range fr.deg) _ js.length (fun _ _ => List.length_map _)
          (by simp) hk,
        List.getElem_range, List.getElem?_map, List.getElem?_eq_getElem hk]
      rfl
    have hrel' := BipSoJFrame.toRel_cell (fr := restrictBipFrame fr pts js) hnd' x
      (by simpa [restrictBipFrame] using hk)
    have hrel := fr.toRel_cell hcnd x (hjs_lt _ (List.getElem_mem hk))
    rw [hcell] at hrel'
    exact hrel'.trans (hedge.trans hrel.symm)

/-- Color equation for `twinPartData` matching `SplitOrJohnson.twinPart`. -/
theorem twinPartData_col {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (x : Fin fr.deg) :
    (SoJPartData.toColoredPartitionAt fr.deg (twinPartData fr)).col x =
      Nat.pair (tw (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x)
        (deg (famOf fr.deg fr.cells) fr.toRel x) := by
  simp only [SoJPartData.toColoredPartitionAt_col, twinPartData]
  rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range,
    length_bipTwinClassD_eq_tw hpnd hplt hcnd x, degD_eq_deg hcnd x]

/-- Block equation for `twinPartData` matching `SplitOrJohnson.twinPart`. -/
theorem twinPartData_blk {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (x : Fin fr.deg) :
    (SoJPartData.toColoredPartitionAt fr.deg (twinPartData fr)).blk x =
      if tw (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x = 1 then
        tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel
          (deg (famOf fr.deg fr.cells) fr.toRel x)
      else bipTwinClass (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x := by
  simp only [SoJPartData.toColoredPartitionAt_blk, twinPartData]
  rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_map, List.getElem_range,
    length_bipTwinClassD_eq_tw hpnd hplt hcnd x]
  simp only [decide_eq_true_eq]
  split_ifs
  · rw [setOf_tfDegD_eq hpnd hplt hcnd, degD_eq_deg hcnd x]
  · exact setOf_bipTwinClassD hcnd x

/-- When every twin class has size `≤ fr.threshold` and `bigDegsD fr = []`, `twinPartData fr`
decodes to an admissible `IsColoredPartition` of `setOf fr.deg fr.points`. -/
theorem isColoredPartition_twinPartData {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup)
    (htw : ∀ x ∈ setOf fr.deg fr.points,
      (bipTwinClass (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x).card ≤
        fr.threshold)
    (hbd : bigDegsD fr = []) :
    IsColoredPartition (setOf fr.deg fr.points) fr.threshold
      (SoJPartData.toColoredPartitionAt fr.deg (twinPartData fr)) := by
  have heq : SoJPartData.toColoredPartitionAt fr.deg (twinPartData fr) =
      twinPart (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel :=
    ColoredPartition.ext
      (funext fun x => (twinPartData_col hpnd hplt hcnd x).trans (twinPart_col ..).symm)
      (funext fun x => (twinPartData_blk hpnd hplt hcnd x).trans (twinPart_blk ..).symm)
  rw [heq]
  exact isColoredPartition_twinPart htw <| eq_empty_iff_forall_notMem.mpr fun d hd =>
    List.not_mem_nil (hbd ▸ (mem_bigDegsD_iff hpnd hplt hcnd d).mpr hd)

/-- Exact semantic agreement of `johnsonData` with trimmed `CellJohnson` (`fOf`). -/
theorem toCellJohnsonAt_johnsonData {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (pts : List ℕ) (d₁ : ℕ) :
    SoJJohnsonData.toCellJohnsonAt fr.deg (johnsonData fr pts d₁) =
      (CellJohnson.mk (setOf fr.deg pts) (famOf fr.deg fr.cells)
        (sOf (famOf fr.deg fr.cells).card d₁) (fOf (famOf fr.deg fr.cells) fr.toRel d₁)).trim := by
  have hcard : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hcnd, List.length_map]
  dsimp only [johnsonData]
  rw [SoJJohnsonData.toCellJohnsonAt_trimData]
  refine congrArg CellJohnson.trim (CellJohnson.ext rfl rfl (by simp [hcard]) (funext fun v => ?_))
  simp only [SoJJohnsonData.toCellJohnsonAt_embed, fOf_eq, hcard]
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  ext s
  simp only [mem_cellsOf, List.mem_filter, List.mem_range]
  by_cases hc : fr.cells.length < 2 * d₁
  · simp only [hc, decide_true, ↓reduceIte, Bool.not_eq_true', mem_sdiff, mem_nbr, not_and,
      Bool.not_eq_true]
    refine ⟨fun ⟨j, ⟨hj, he⟩, hs⟩ => hs ▸
        ⟨mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj, rfl⟩,
          fun _ => by rw [fr.toRel_cell hcnd v hj]; exact he⟩,
      fun ⟨hsf, hnot⟩ => ?_⟩
    obtain ⟨c, hc', rfl⟩ := mem_famOf.mp hsf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    exact ⟨j, ⟨hj, by rw [← fr.toRel_cell hcnd v hj, List.getD_eq_getElem _ _ hj]; exact hnot hsf⟩,
      by rw [List.getD_eq_getElem _ _ hj]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, mem_nbr]
    refine ⟨fun ⟨j, ⟨hj, he⟩, hs⟩ => hs ▸
        ⟨mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj, rfl⟩,
          by rw [fr.toRel_cell hcnd v hj]; exact he⟩,
      fun ⟨hsf, he⟩ => ?_⟩
    obtain ⟨c, hc', rfl⟩ := mem_famOf.mp hsf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    exact ⟨j, ⟨hj, by rw [← fr.toRel_cell hcnd v hj, List.getD_eq_getElem _ _ hj]; exact he⟩,
      by rw [List.getD_eq_getElem _ _ hj]⟩

/-- Exact semantic agreement of `pickSideData` with `SplitOrJohnson.pickSide`. -/
theorem cellsOf_pickSideData {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts js : List ℕ}
    (hpnd : pts.Nodup) (hplt : ∀ u ∈ pts, u < fr.deg)
    (hjs : ∀ j ∈ js, j < fr.cells.length) :
    cellsOf fr.deg fr.cells (pickSideData fr pts js) =
      pickSide (setOf fr.deg pts) (famOf fr.deg fr.cells)
        (cellsOf fr.deg fr.cells js) fr.toRel := by
  let sub : BipSoJFrame := { fr with points := pts }
  have hrel : sub.toRel = fr.toRel := rfl
  have hcard : (setOf fr.deg pts).card = pts.length := card_setOf_of_nodup hpnd hplt
  have htw (x : Fin fr.deg) : (bipTwinClassOn sub js x.val).length =
      (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card := by
    rw [← hrel, ← setOf_bipTwinClassOn (fr := sub) hcnd hjs x]
    unfold bipTwinClassOn
    exact (card_setOf_of_nodup (hpnd.filter _)
      fun u hu => hplt u (List.mem_filter.mp hu).1).symm
  have hiff : (pts.all fun x => decide (2 * (bipTwinClassOn sub js x).length < pts.length + 2)) =
      true ↔ ∀ x ∈ setOf fr.deg pts,
        2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
          (setOf fr.deg pts).card + 2 := by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_setOf, hcard]
    exact ⟨fun h x hx => htw x ▸ h x.val hx, fun h u hu => htw ⟨u, hplt u hu⟩ ▸ h ⟨u, hplt u hu⟩ hu⟩
  rw [pickSide_eq]
  dsimp only [pickSideData]
  dsimp only [sub] at hiff
  by_cases hgood : ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2
  · simp only [hiff.mpr hgood, ↓reduceIte]
    split_ifs
    rfl
  · have hfl : (pts.all fun x => decide (2 * (bipTwinClassOn { fr with points := pts } js x).length
        < pts.length + 2)) = false := Bool.eq_false_iff.mpr fun ht => hgood (hiff.mp ht)
    simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    exact cellsOf_compl_eq_sdiff hcnd hjs

/-- `selThirdData dom col` preserves duplicate-freeness and selects elements from `dom`. -/
theorem selThirdData_nodup_subset {dom col : List ℕ} (hnd : dom.Nodup) :
    (selThirdData dom col).Nodup ∧ ∀ u ∈ selThirdData dom col, u ∈ dom := by
  dsimp only [selThirdData]
  cases (rankList (dom.map fun x => col.getD x 0)).find? fun k =>
      decide (dom.length < 3 * (dom.filter fun x => decide (col.getD x 0 = k)).length) with
  | none => exact ⟨hnd.filter _, fun _ hu => (List.mem_filter.mp hu).1⟩
  | some _ => exact ⟨hnd.filter _, fun _ hu => (List.mem_filter.mp hu).1⟩

private theorem find?_range_lt_false {n j : ℕ} {p : ℕ → Bool}
    (hj : (List.range n).find? p = some j) {i : ℕ} (hi : i < j) : p i = false := by
  obtain ⟨_, k, hk, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hj
  rw [List.getElem_range] at hget
  subst hget
  simpa only [List.getElem_range, Bool.not_eq_true'] using hprev i hi

private theorem filter_take_step_le (dom col cols : List ℕ) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ cols.length) :
    (dom.filter fun x => decide (col.getD x 0 ∈ cols.take j)).length ≤
      (dom.filter fun x => decide (col.getD x 0 ∈ cols.take (j - 1))).length +
        (dom.filter fun x => decide (col.getD x 0 = cols[j - 1]'(by omega))).length := by
  have htk : cols.take j = cols.take (j - 1) ++ [cols[j - 1]'(by omega)] := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  induction dom with
  | nil => simp
  | cons a t ih =>
    have ha : decide (col.getD a 0 ∈ cols.take j) =
        (decide (col.getD a 0 ∈ cols.take (j - 1)) ||
          decide (col.getD a 0 = cols[j - 1]'(by omega))) := by
      rw [htk, Bool.eq_iff_iff]
      simp only [List.mem_append, List.mem_singleton, Bool.or_eq_true, decide_eq_true_eq]
    rw [List.filter_cons, List.filter_cons, List.filter_cons, ha]
    cases decide (col.getD a 0 ∈ cols.take (j - 1)) <;>
      cases decide (col.getD a 0 = cols[j - 1]'(by omega)) <;>
      simp only [Bool.true_or, Bool.false_or, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;>
      omega

/-- Exact `(1/3, 2/3]` size guarantee for `selThirdData`: whenever `1 ≤ dom.length` and every color
class has size `≤ 2 * dom.length / 3`, `selThirdData dom col` satisfies
`dom.length < 3 * |S|` and `3 * |S| ≤ 2 * dom.length`. -/
theorem selThirdData_card_spec {dom col : List ℕ} (hpos : 1 ≤ dom.length)
    (hsmall : ∀ k, (dom.filter fun x => decide (col.getD x 0 = k)).length ≤ 2 * dom.length / 3) :
    dom.length < 3 * (selThirdData dom col).length ∧
      3 * (selThirdData dom col).length ≤ 2 * dom.length := by
  set cols : List ℕ := rankList (dom.map fun x => col.getD x 0)
  dsimp only [selThirdData]
  cases hf1 : cols.find? (fun k =>
      decide (dom.length < 3 * (dom.filter fun x => decide (col.getD x 0 = k)).length)) with
  | some k =>
    simp only [Option.elim_some]
    have hk := List.find?_some hf1
    exact ⟨of_decide_eq_true hk,
      Nat.le_trans (Nat.mul_le_mul_left 3 (hsmall k)) (Nat.mul_div_le _ 3)⟩
  | none =>
    simp only [Option.elim_none]
    have hle1 : ∀ k ∈ cols, 3 * (dom.filter fun x => decide (col.getD x 0 = k)).length ≤
        dom.length := fun k hk => Nat.le_of_not_lt fun hlt =>
      List.find?_eq_none.mp hf1 k hk (decide_eq_true hlt)
    let f (i : ℕ) : ℕ := (dom.filter fun x => decide (col.getD x 0 ∈ cols.take i)).length
    have hall : f cols.length = dom.length := by
      dsimp only [f]
      rw [show dom.filter (fun x => decide (col.getD x 0 ∈ cols.take cols.length)) = dom from
        List.filter_eq_self.mpr fun x hx => decide_eq_true (by
          rw [List.take_length, mem_rankList]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)]
    have hex : ∃ i ∈ List.range (cols.length + 1), decide (dom.length < 3 * f i) = true :=
      ⟨cols.length, List.mem_range.mpr (Nat.lt_succ_self _), decide_eq_true (by omega)⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    rw [hj, Option.getD_some]
    have hj_lt : j < cols.length + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    have hjs := List.find?_some hj
    have hj_gt : dom.length < 3 * f j := of_decide_eq_true hjs
    have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [f, h0] at hj_gt
    have hj_prev : 3 * f (j - 1) ≤ dom.length :=
      Nat.le_of_not_lt (decide_eq_false_iff_not.mp (find?_range_lt_false hj (by omega)))
    have hstep : f j ≤ f (j - 1) +
        (dom.filter fun x => decide (col.getD x 0 = cols[j - 1]'(by omega))).length :=
      filter_take_step_le dom col cols hj_pos (by omega)
    have hcm := hle1 (cols[j - 1]'(by omega)) (List.getElem_mem (by omega))
    change dom.length < 3 * f j ∧ 3 * f j ≤ 2 * dom.length
    exact ⟨hj_gt, by omega⟩

/-- `degD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_degD {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {x : γ → ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => degD (fr a) (x a)) encIn encUnary := by
  polytime [degD, BipSoJFrame.edge, adjGet]

/-- `bipTwinClassOn` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bipTwinClassOn {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {js : γ → List ℕ} {x : γ → ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hjs : ComputableInPolyTime js encIn (encList encUnary))
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => bipTwinClassOn (fr a) (js a) (x a))
      encIn (encList encUnary) := by
  polytime [bipTwinClassOn, BipSoJFrame.edge, adjGet]

/-- `tfDegD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_tfDegD {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {d : γ → ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => tfDegD (fr a) (d a)) encIn (encList encUnary) := by
  polytime [tfDegD, bipTwinClassD]

/-- `bigDegsD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bigDegsD {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} (hfr : ComputableInPolyTime fr encIn encBipSoJFrame) :
    ComputableInPolyTime (fun a => bigDegsD (fr a)) encIn (encList encUnary) := by
  polytime [bigDegsD]

/-- `twinPartData` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_twinPartData {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} (hfr : ComputableInPolyTime fr encIn encBipSoJFrame) :
    ComputableInPolyTime (fun a => twinPartData (fr a)) encIn encSoJPartData := by
  polytime [twinPartData, bipTwinClassD]

/-- `johnsonData` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_johnsonData {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {pts : γ → List ℕ} {d₁ : γ → ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hd : ComputableInPolyTime d₁ encIn encUnary) :
    ComputableInPolyTime (fun a => johnsonData (fr a) (pts a) (d₁ a)) encIn encSoJJohnsonData := by
  polytime [johnsonData, BipSoJFrame.edge, adjGet]

/-- `pickSideData` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pickSideData {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {pts js : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hjs : ComputableInPolyTime js encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => pickSideData (fr a) (pts a) (js a))
      encIn (encList encUnary) := by
  polytime [pickSideData]

@[local fun_prop] private theorem computableInPolyTime_rankListNat {γ : Type}
    {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => rankList (l x)) encIn (encList encUnary) := by
  have hsort := mergeSort_le hl unary_le
  polytime [rankList]

/-- `selThirdData` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_selThirdData {γ : Type} {encIn : γ ↪ List Bool}
    {dom col : γ → List ℕ}
    (hdom : ComputableInPolyTime dom encIn (encList encUnary))
    (hcol : ComputableInPolyTime col encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => selThirdData (dom a) (col a)) encIn (encList encUnary) := by
  have hfn : ComputableInPolyTime (fun p : List ℕ × List ℕ => selThirdData p.1 p.2)
      (encProd (encList encUnary) (encList encUnary)) (encList encUnary) := by
    polytime [selThirdData]
  exact hfn.comp (hdom.prod hcol)

/-- `restrictBipFrame` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictBipFrame {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {pts js : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hjs : ComputableInPolyTime js encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => restrictBipFrame (fr a) (pts a) (js a))
      encIn encBipSoJFrame := by
  polytime [restrictBipFrame, BipSoJFrame.edge, adjGet]


end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
