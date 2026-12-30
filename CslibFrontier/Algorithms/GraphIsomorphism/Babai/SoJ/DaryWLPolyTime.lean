/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.WL2PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.DesignLemma

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Fin

/-!
# Polynomial-Time Capped `d`-ary Weisfeiler-Leman Stabilization and Design Lemma Extraction

Native `Turing.MultiTapeTM` `ComputableInPolyTime` implementation of capped `d`-ary tuple
enumeration, `d`-ary hypergraph coloring (`daryColList`), `d`-ary twin detection (`bigTwinsList`),
`d`-ary Weisfeiler-Leman stabilization (`wlKStabilizeCapped`), and Design Lemma candidate
extraction (`goodListCapped`) for Babai's Bipartite Split-or-Johnson algorithm
([Babai2017GraphIsomorphism], Section 7; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`).

Each `d`-ary WL refinement round records only the `O(d ^ 2)` coordinate swaps and single-coordinate
projections together with the sorted multiset of color vectors (avoiding the `d ^ d` position-map
enumeration), yet achieves exact kernel equivalence with `CoherentConfig.stableTupleWL` whenever
the tuple count `v ^ d` fits within the polynomial cap `cap`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.encTupleTable`: framed encoding for tables of
  unary-encoded natural-number tuples (`List (List ℕ)`).
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.tuplesOfLenCapped`, `tuplesLtCapped`,
  `swapVals`: capped tuple enumeration and vertex-value swap.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.daryColList`, `bigTwinsList`, `wlKInitCapped`,
  `wlKStepCapped`, `wlKStabilizeCapped`, `decodeTupleCol`: capped `d`-ary hypergraph coloring,
  twin detection, and `d`-ary WL stabilization.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.pad1List`, `pad2List`, `skel1List`,
  `skel2PairColoring`, `isDesignGoodCapped`, `goodListCapped`: individualized skeletons and
  Design Lemma candidate extraction.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.mem_tuplesOfLenCapped_iff`,
  `nodup_tuplesOfLenCapped`, `length_tuplesOfLenCapped`, `mem_tuplesLtCapped_iff`,
  `decodeTupleCol_daryColList`, `mem_bigTwinsList_iff`: untruncated exactness of capped tuple
  enumeration, `d`-ary hypergraph coloring, and `d`-ary twin detection when `v ^ d ≤ cap`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.wlKStabilizeCapped_refines`,
  `wlKStepCapped_wlKStabilizeCapped_eq_iff`, `isCoherent_wlKStabilizeCapped`,
  `wlKStabilizeCapped_ker_eq_stableTupleWL`, `skel1List_getD_eq`, `skel2PairColoring_toFun`,
  `mem_goodListCapped_iff`: refinement, stabilization fixpoint, `IsCoherent`, exact kernel
  equivalence with `CoherentConfig.stableTupleWL`, skeleton agreement, and
  `CoherentConfig.DesignGood` characterization.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_tuplesOfLenCapped`,
  `computableInPolyTime_daryColList`, `computableInPolyTime_bigTwinsList`,
  `computableInPolyTime_wlKStabilizeCapped`, `computableInPolyTime_goodListCapped`: native
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [WL.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/WL.lean),
  [Dary.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJProg/Dary.lean),
  [WLSets.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJProg/WLSets.lean),
  and
  [DLTest.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJProg/DLTest.lean).
  Modified per Apache-2.0 Section 4(b): replaced `Array`/PHOAS cost-language programs with native
  `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over capped `List`-based tuple tables,
  indexed tuples directly via `List.idxOf` (avoiding radix overflow on malformed inputs), replaced
  `d ^ d` position maps with `O(d ^ 2)` coordinate swaps and projections generating all
  `Fin d → Fin d`, and proved exact kernel equivalence with `CoherentConfig.stableTupleWL`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Sections 6 and 7.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq)
open Cslib.SetPartition (blocks blocks_lt_of_lt blocks_le_card blocks_pos)

/-! ### 1. Tuple-table encoding and capped `d`-ary WL / Design Lemma definitions -/

/-- Framed encoding for tables of unary-encoded natural-number tuples (`List (List ℕ)`). -/
abbrev encTupleTable : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

private def tupleStepCapped (v cap : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  if decide (acc.length * v ≤ cap) then
    acc.flatMap fun xs => (List.range v).map fun i => xs ++ [i]
  else []

/-- Enumerate all `d`-tuples over `[0, v)`, returning `[]` if `v ^ d` would exceed `cap`. -/
def tuplesOfLenCapped (v d cap : ℕ) : List (List ℕ) :=
  (tupleStepCapped v cap)^[d] [[]]

/-- Enumerate all lists of length `< d` over `[0, v)`, capping each length layer at `cap`. -/
def tuplesLtCapped (v d cap : ℕ) : List (List ℕ) :=
  (List.range d).flatMap fun l => tuplesOfLenCapped v l cap

private def listSwapCoord (ds : List ℕ) (i j : ℕ) : List ℕ :=
  (List.range ds.length).map fun k =>
    if decide (k = i) then ds.getD j 0 else if decide (k = j) then ds.getD i 0 else ds.getD k 0

private def listSetCoord (ds : List ℕ) (j z : ℕ) : List ℕ :=
  (List.range ds.length).map fun k => if decide (k = j) then z else ds.getD k 0

/-- Swap two vertex values `u, w` everywhere inside a tuple `ds`. -/
@[expose] def swapVals (u w : ℕ) (ds : List ℕ) : List ℕ :=
  ds.map fun a => if decide (a = u) then w else if decide (a = w) then u else a

/-- Concrete `daryCol` evaluated on `tuplesOfLenCapped v d cap` for hyperedges `hs`. -/
@[expose] def daryColList (v d cap : ℕ) (hs : List (List ℕ)) : List ℕ :=
  (tuplesOfLenCapped v d cap).map fun ds =>
    if decide ds.Nodup then 1 + (hs.filter fun h => ds.all fun j => decide (j ∈ h)).length
    else 0

/-- Concrete `bigTwins` test on `tuplesOfLenCapped v d cap` with coloring `cols`. -/
@[expose] def bigTwinsList (v d cap : ℕ) (cols : List ℕ) : List ℕ :=
  let tups := tuplesOfLenCapped v d cap
  (List.range v).filter fun u =>
    decide (v < 2 * ((List.range v).filter fun w =>
      tups.all fun ds =>
        decide (cols.getD (tups.idxOf ds) 0 = cols.getD (tups.idxOf (swapVals u w ds)) 0)).length)

private def wlKInitSig (initCols : List ℕ) (tups : List (List ℕ)) (d : ℕ) (ds : List ℕ) : List ℕ :=
  initCols.getD (tups.idxOf ds) 0 ::
    (List.range d).flatMap fun i =>
      (List.range d).map fun j => if decide (ds.getD i 0 = ds.getD j 0) then 1 else 0

private def wlKStepSig (v d : ℕ) (tups : List (List ℕ)) (cols : List ℕ) (ds : List ℕ) :
    List (List ℕ) :=
  let cur := [cols.getD (tups.idxOf ds) 0]
  let swaps := (List.range d).flatMap fun i =>
    (List.range d).map fun j => cols.getD (tups.idxOf (listSwapCoord ds i j)) 0
  let projs := (List.range d).flatMap fun i =>
    (List.range d).map fun j => cols.getD (tups.idxOf (listSetCoord ds j (ds.getD i 0))) 0
  let vecs := ((List.range v).map fun z =>
    (List.range d).map fun j => cols.getD (tups.idxOf (listSetCoord ds j z)) 0).mergeSort
      fun a b => decide (a ≤ b)
  cur :: swaps :: projs :: vecs

/-- Round `0` of capped `d`-ary WL on `tuplesOfLenCapped v d cap`. -/
def wlKInitCapped (v d cap : ℕ) (initCols : List ℕ) : List ℕ :=
  let tups := tuplesOfLenCapped v d cap
  compressRanks (tups.map (wlKInitSig initCols tups d))

/-- One refinement round of capped `d`-ary WL using `O(d ^ 2)` coordinate swaps/projections and
sorted color-vector multisets. -/
def wlKStepCapped (v d cap : ℕ) (cols : List ℕ) : List ℕ :=
  let tups := tuplesOfLenCapped v d cap
  compressRanks (tups.map (wlKStepSig v d tups cols))

/-- Capped `d`-ary WL stabilization running `min (tuplesOfLenCapped v d cap).length cap` rounds. -/
def wlKStabilizeCapped (v d cap : ℕ) (initCols : List ℕ) : List ℕ :=
  let tups := tuplesOfLenCapped v d cap
  (wlKStepCapped v d cap)^[min tups.length cap] (wlKInitCapped v d cap initCols)

/-- Decode a flat tuple-coloring list on `tuplesOfLenCapped v d cap` into `(Fin d → Fin v) → ℕ`. -/
@[expose] def decodeTupleCol (v d cap : ℕ) (cols : List ℕ) (x : Fin d → Fin v) : ℕ :=
  cols.getD ((tuplesOfLenCapped v d cap).idxOf (List.ofFn fun i => (x i).val)) 0

/-- Concrete `pad1` on lists. -/
@[expose] def pad1List (d : ℕ) (xs : List ℕ) (u : ℕ) : List ℕ :=
  (List.range d).map fun i => if decide (i < xs.length) then xs.getD i 0 else u

/-- Concrete `pad2` on lists. -/
@[expose] def pad2List (d : ℕ) (xs : List ℕ) (u w : ℕ) : List ℕ :=
  (List.range d).map fun i =>
    if decide (i < xs.length) then xs.getD i 0 else if decide (i = xs.length) then u else w

/-- Concrete individualized `1`-skeleton on `[0, v)` from a `d`-ary coloring `W`. -/
@[expose] def skel1List (v d cap : ℕ) (W : List ℕ) (xs : List ℕ) : List ℕ :=
  let tups := tuplesOfLenCapped v d cap
  (List.range v).map fun u => W.getD (tups.idxOf (pad1List d xs u)) 0

/-- Concrete individualized `2`-skeleton `PairColoring` on `Fin v` from a `d`-ary coloring `W`. -/
@[expose] def skel2PairColoring (v d cap : ℕ) (W : List ℕ) (xs : List ℕ) : PairColoring :=
  let tups := tuplesOfLenCapped v d cap
  ⟨v, (List.range v).flatMap fun u =>
    (List.range v).map fun w => W.getD (tups.idxOf (pad2List d xs u w)) 0⟩

private def hasDiffPairColor (pc : PairColoring) (C : List ℕ) (c : ℕ) : Bool :=
  C.any fun a' => C.any fun b' =>
    decide (a' ≠ b') && decide (pc.colors.getD (a' * pc.numVerts + b') 0 ≠ c)

private def isNonCliqueOn (pc : PairColoring) (C : List ℕ) : Bool :=
  C.any fun a => C.any fun b =>
    decide (a ≠ b) && hasDiffPairColor pc C (pc.colors.getD (a * pc.numVerts + b) 0)

/-- Concrete `DesignGood` test on an individualized list `xs` of length `< d`. -/
def isDesignGoodCapped (v d cap t₂ : ℕ) (W : List ℕ) (xs : List ℕ) : Bool :=
  let s1 := skel1List v d cap W xs
  let cls (u : ℕ) := (List.range v).filter fun w => decide (s1.getD w 0 = s1.getD u 0)
  if (List.range v).all fun u => decide ((cls u).length ≤ t₂) then true
  else
    let s2 := skel2PairColoring v d cap W xs
    decide (xs.length + 2 ≤ d) &&
      ((List.range v).any fun u =>
        let C := cls u
        decide (t₂ < C.length) && isNonCliqueOn s2 C)

/-- Concrete Design Lemma candidate list: all lists of length `< d` over `[0, v)` passing
`isDesignGoodCapped`. -/
@[expose] def goodListCapped (v d cap t₂ : ℕ) (W : List ℕ) : List (List ℕ) :=
  (tuplesLtCapped v d cap).filter (isDesignGoodCapped v d cap t₂ W)

/-! ### 3. Untruncated semantics: `IsCoherent`, `stableTupleWL` equivalence, and `DesignGood` -/

private theorem tuplesOfLenCapped_exact {v cap : ℕ} :
    ∀ d, v ^ d ≤ cap →
      (tuplesOfLenCapped v d cap).length = v ^ d ∧
      (tuplesOfLenCapped v d cap).Nodup ∧
      ∀ ds : List ℕ, ds ∈ tuplesOfLenCapped v d cap ↔ ds.length = d ∧ ∀ a ∈ ds, a < v
  | 0, _ => ⟨by simp [tuplesOfLenCapped], by simp [tuplesOfLenCapped], fun ds => by
      simp only [tuplesOfLenCapped, Function.iterate_zero_apply, List.mem_singleton]
      exact ⟨fun h => h ▸ ⟨rfl, fun _ ha => nomatch ha⟩,
        fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩⟩
  | d + 1, hcap => by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · have heq : tuplesOfLenCapped 0 (d + 1) cap = [] := by
        simp [tuplesOfLenCapped, Function.iterate_succ_apply', tupleStepCapped]
      rw [heq]
      exact ⟨by simp, List.nodup_nil, fun ds => ⟨(fun h => nomatch h), fun ⟨hl, ha⟩ =>
        let ⟨a, ha'⟩ := List.exists_mem_of_ne_nil ds fun h => by simp [h] at hl
        absurd (ha a ha') (Nat.not_lt_zero a)⟩⟩
    have hprev : v ^ d ≤ cap :=
      (Nat.le_mul_of_pos_right _ hv).trans (by simpa [pow_succ] using hcap)
    obtain ⟨hlen, hnd, hmem⟩ := tuplesOfLenCapped_exact d hprev
    have hguard : (tuplesOfLenCapped v d cap).length * v ≤ cap := by
      rw [hlen, ← pow_succ]; exact hcap
    have heq : tuplesOfLenCapped v (d + 1) cap =
        (tuplesOfLenCapped v d cap).flatMap fun xs => (List.range v).map fun i => xs ++ [i] := by
      rw [tuplesOfLenCapped, Function.iterate_succ_apply', ← tuplesOfLenCapped, tupleStepCapped,
        ite_eq_left (decide_eq_true hguard)]
    rw [heq]
    refine ⟨by rw [List.length_flatMap_of_forall_length_eq (k := v) (fun _ _ => by simp),
        hlen, pow_succ],
      List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_range.map fun _ _ h =>
          List.singleton_injective (List.append_cancel_left h),
        hnd.imp_of_mem fun {xs ys} hxs hys hne => List.disjoint_left.mpr fun _ hz1 hz2 => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
          obtain ⟨_, _, h2⟩ := List.mem_map.mp hz2
          exact hne (List.append_inj h2
            (((hmem ys).mp hys).1.trans ((hmem xs).mp hxs).1.symm)).1.symm⟩,
      fun ds => ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨fun ⟨xs, hxs, i, hi, hds⟩ => hds ▸ ⟨by simp [((hmem xs).mp hxs).1], fun a ha =>
        (List.mem_append.mp ha).elim (((hmem xs).mp hxs).2 a) fun h =>
          (List.mem_singleton.mp h) ▸ hi⟩,
      fun ⟨hds, ha⟩ => ?_⟩
    have hne : ds ≠ [] := fun h => by simp [h] at hds
    exact ⟨ds.dropLast, (hmem _).mpr ⟨by simp [hds], fun a h => ha a (List.dropLast_subset _ h)⟩,
      ds.getLast hne, ha _ (List.getLast_mem hne), List.dropLast_append_getLast hne⟩

/-- Membership characterization for `tuplesOfLenCapped` when untruncated (`v ^ d ≤ cap`). -/
theorem mem_tuplesOfLenCapped_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    {ds : List ℕ} : ds ∈ tuplesOfLenCapped v d cap ↔ ds.length = d ∧ ∀ a ∈ ds, a < v :=
  (tuplesOfLenCapped_exact d hcap).2.2 ds

/-- Duplicate-freeness of `tuplesOfLenCapped` when untruncated. -/
theorem nodup_tuplesOfLenCapped {v d cap : ℕ} (hcap : v ^ d ≤ cap) :
    (tuplesOfLenCapped v d cap).Nodup :=
  (tuplesOfLenCapped_exact d hcap).2.1

/-- Length of `tuplesOfLenCapped` when untruncated. -/
theorem length_tuplesOfLenCapped {v d cap : ℕ} (hcap : v ^ d ≤ cap) :
    (tuplesOfLenCapped v d cap).length = v ^ d :=
  (tuplesOfLenCapped_exact d hcap).1

/-- Membership characterization for `tuplesLtCapped` when `v ^ d ≤ cap`. -/
theorem mem_tuplesLtCapped_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap) {ds : List ℕ} :
    ds ∈ tuplesLtCapped v d cap ↔ ds.length < d ∧ ∀ a ∈ ds, a < v := by
  simp only [tuplesLtCapped, List.mem_flatMap, List.mem_range]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · constructor
    · rintro ⟨l, hl, hds⟩
      cases l with
      | zero =>
        obtain rfl := List.mem_singleton.mp (by simpa [tuplesOfLenCapped] using hds)
        exact ⟨hl, fun _ ha => nomatch ha⟩
      | succ l =>
        simp [tuplesOfLenCapped, Function.iterate_succ_apply', tupleStepCapped] at hds
    · rintro ⟨hl, ha⟩
      cases ds with
      | nil => exact ⟨0, hl, by simp [tuplesOfLenCapped]⟩
      | cons a _ => exact absurd (ha a List.mem_cons_self) (Nat.not_lt_zero a)
  · exact ⟨fun ⟨l, hl, hds⟩ => let ⟨rfl, ha⟩ :=
        (mem_tuplesOfLenCapped_iff ((Nat.pow_le_pow_right hv hl.le).trans hcap)).mp hds
        ⟨hl, ha⟩,
      fun ⟨hl, ha⟩ => ⟨ds.length, hl,
        (mem_tuplesOfLenCapped_iff ((Nat.pow_le_pow_right hv hl.le).trans hcap)).mpr ⟨rfl, ha⟩⟩⟩

private theorem ofFn_mem_tuples {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (x : Fin d → Fin v) :
    (List.ofFn fun i : Fin d => (x i).val) ∈ tuplesOfLenCapped v d cap :=
  (mem_tuplesOfLenCapped_iff hcap).mpr ⟨List.length_ofFn, fun _ ha =>
    let ⟨i, hi⟩ := List.mem_ofFn.mp ha; hi ▸ (x i).isLt⟩

private theorem decode_map_tuples {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (f : List ℕ → ℕ) (x : Fin d → Fin v) :
    decodeTupleCol v d cap ((tuplesOfLenCapped v d cap).map f) x =
      f (List.ofFn fun i => (x i).val) := by
  have hlt := List.idxOf_lt_length_iff.mpr (ofFn_mem_tuples hcap x)
  rw [decodeTupleCol, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    List.getElem_idxOf hlt]

/-- Untruncated `daryColList` matches the `d`-ary hypergraph incidence coloring (`1 + #{e ∈ H |
im x ⊆ e}` for injective `x`, `0` otherwise) whenever `hs` represents `H` without duplicate
hyperedge sets. -/
theorem decodeTupleCol_daryColList {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    {hs : List (List ℕ)} {H : Finset (Finset (Fin v))}
    (hnd : (hs.map fun h => (univ : Finset (Fin v)).filter fun j => j.val ∈ h).Nodup)
    (hH : (hs.map fun h => (univ : Finset (Fin v)).filter fun j => j.val ∈ h).toFinset = H)
    (x : Fin d → Fin v) :
    decodeTupleCol v d cap (daryColList v d cap hs) x =
      if (univ.image x).card = d then
        1 + (H.filter fun e => univ.image x ⊆ e).card
      else 0 := by
  rw [daryColList, decode_map_tuples hcap]
  have hnodup : (List.ofFn fun i : Fin d => (x i).val).Nodup ↔ (univ.image x).card = d := by
    rw [List.nodup_ofFn]
    have hinj : Function.Injective (fun i : Fin d => (x i).val) ↔ Function.Injective x :=
      ⟨fun h i j hij => h (congrArg Fin.val hij), fun h i j hij => h (Fin.ext hij)⟩
    rw [hinj]
    constructor
    · intro h; rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
    · intro h
      have hcard : (univ.image x).card = (univ : Finset (Fin d)).card := by
        simpa [Fintype.card_fin] using h
      exact fun i j hij =>
        Finset.injOn_of_card_image_eq hcard (mem_univ i) (mem_univ j) hij
  by_cases hcard : (univ.image x).card = d
  · rw [ite_eq_left (decide_eq_true (hnodup.mpr hcard)), ite_eq_left hcard]
    congr 1
    let toF (h : List ℕ) : Finset (Fin v) := (univ : Finset (Fin v)).filter fun j => j.val ∈ h
    have hsub (h : List ℕ) :
        ((List.ofFn fun i : Fin d => (x i).val).all fun j => decide (j ∈ h)) = true ↔
          univ.image x ⊆ toF h := by
      simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, Finset.subset_iff,
        Finset.mem_image, Finset.mem_univ, true_and, toF, Finset.mem_filter]
      exact ⟨fun hall _ ⟨i, hi⟩ => hi ▸ hall (x i).val ⟨i, rfl⟩,
        fun hsub _ ⟨i, hi⟩ => hi ▸ hsub ⟨i, rfl⟩⟩
    have hfm : ((hs.filter fun h =>
        (List.ofFn fun i : Fin d => (x i).val).all fun j => decide (j ∈ h)).map toF).Nodup :=
      hnd.sublist ((List.filter_sublist).map toF)
    rw [← List.length_map (f := toF), ← List.toFinset_card_of_nodup hfm, ← hH]
    exact congrArg Finset.card (Finset.ext fun e => by
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter]
      exact ⟨fun ⟨h, ⟨hh, hp⟩, he⟩ => ⟨⟨h, hh, he⟩, he ▸ (hsub h).mp hp⟩,
        fun ⟨⟨h, hh, he⟩, hpe⟩ =>
          ⟨h, ⟨hh, (hsub h).mpr (show univ.image x ⊆ toF h by dsimp only [toF]; rwa [he])⟩, he⟩⟩)
  · rw [ite_eq_right (by simp [hnodup, hcard]), ite_eq_right hcard]

private theorem swapVals_ofFn {v d : ℕ} (u w : Fin v) (x : Fin d → Fin v) :
    swapVals u.val w.val (List.ofFn fun i => (x i).val) =
      List.ofFn fun i => (Equiv.swap u w (x i)).val := by
  refine List.ext_getElem (by simp [swapVals]) fun k hk _ => ?_
  have hkd : k < d := by simpa [swapVals] using hk
  simp only [swapVals, List.getElem_map, List.getElem_ofFn, Equiv.swap_apply_def]
  by_cases h1 : x ⟨k, hkd⟩ = u
  · simp [h1]
  · by_cases h2 : x ⟨k, hkd⟩ = w
    · have hwu : w.val ≠ u.val := fun e => h1 (h2.trans (Fin.ext e))
      have hwu' : w ≠ u := fun e => h1 (h2.trans e)
      simp [h2, hwu, hwu']
    · have hu' : (x ⟨k, hkd⟩).val ≠ u.val := fun e => h1 (Fin.ext e)
      have hw' : (x ⟨k, hkd⟩).val ≠ w.val := fun e => h2 (Fin.ext e)
      simp [h1, h2, hu', hw']

/-- `bigTwinsList` is always duplicate-free. -/
theorem nodup_bigTwinsList (v d cap : ℕ) (cols : List ℕ) : (bigTwinsList v d cap cols).Nodup :=
  List.nodup_range.filter _

/-- Exact untruncated characterization of `bigTwinsList` in terms of `CoherentConfig.IsTwin`. -/
theorem mem_bigTwinsList_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (cols : List ℕ) (u : ℕ) :
    u ∈ bigTwinsList v d cap cols ↔
      ∃ hu : u < v,
        v < 2 * (univ.filter fun w : Fin v =>
          IsTwin (decodeTupleCol v d cap cols) ⟨u, hu⟩ w).card := by
  have hall_iff (u' w' : Fin v) :
      ((tuplesOfLenCapped v d cap).all fun ds =>
        decide (cols.getD ((tuplesOfLenCapped v d cap).idxOf ds) 0 =
          cols.getD ((tuplesOfLenCapped v d cap).idxOf (swapVals u'.val w'.val ds)) 0)) = true ↔
        IsTwin (decodeTupleCol v d cap cols) u' w' := by
    rw [List.all_eq_true, isTwin_iff]
    constructor
    · intro h x
      have hx := of_decide_eq_true (h _ (ofFn_mem_tuples hcap x))
      simpa only [Function.comp_apply, decodeTupleCol, swapVals_ofFn] using hx.symm
    · intro h ds hds
      obtain ⟨hds_len, hds_lt⟩ := (mem_tuplesOfLenCapped_iff hcap).mp hds
      let x : Fin d → Fin v :=
        fun i => ⟨ds[i.val]'(hds_len ▸ i.isLt), hds_lt _ (List.getElem_mem _)⟩
      have hx_eq : (List.ofFn fun i : Fin d => (x i).val) = ds :=
        List.ext_getElem (by simp [hds_len]) fun k hk _ => by simp [x]
      have htw := h x
      rw [decide_eq_true_eq, ← hx_eq]
      simpa only [Function.comp_apply, decodeTupleCol, swapVals_ofFn] using htw.symm
  simp only [bigTwinsList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨hu, hlt⟩ => ⟨hu, ?_⟩, fun ⟨hu, hlt⟩ => ⟨hu, ?_⟩⟩ <;>
  · have hcard : ((List.range v).filter fun w => (tuplesOfLenCapped v d cap).all fun ds =>
          decide (cols.getD ((tuplesOfLenCapped v d cap).idxOf ds) 0 =
            cols.getD ((tuplesOfLenCapped v d cap).idxOf (swapVals u w ds)) 0)).length =
        (univ.filter fun w : Fin v =>
          IsTwin (decodeTupleCol v d cap cols) ⟨u, hu⟩ w).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij
        (fun w hw => ⟨w, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
        (fun w hw => mem_filter.mpr ⟨mem_univ _,
          (hall_iff ⟨u, hu⟩ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).2⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun w hw => ⟨w.val, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr w.isLt, (hall_iff ⟨u, hu⟩ w).mpr (mem_filter.mp hw).2⟩), rfl⟩)
    omega

private theorem getD_flatMap_range_sq (d : ℕ) (f : ℕ → ℕ → ℕ) {i j : ℕ}
    (hi : i < d) (hj : j < d) :
    ((List.range d).flatMap fun a => (List.range d).map fun b => f a b).getD (i * d + j) 0 =
      f i j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_flatMap_mul_add (List.range d) _ d
    (fun _ _ => by simp) (by simpa using hi) hj, List.getElem_range, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
  rfl

private theorem listSetCoord_ofFn {v d : ℕ} (x : Fin d → Fin v) (j : Fin d) (z : Fin v) :
    listSetCoord (List.ofFn fun i => (x i).val) j.val z.val =
      List.ofFn fun i => (Function.update x j z i).val := by
  refine List.ext_getElem (by simp [listSetCoord]) fun k hk _ => ?_
  have hkd : k < d := by simpa [listSetCoord] using hk
  simp only [listSetCoord, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Function.update, eq_rec_constant, decide_eq_true_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1
  · rw [List.getD_eq_getElem _ _ (by simp [hkd]), List.getElem_ofFn]

private theorem listSwapCoord_ofFn {v d : ℕ} (x : Fin d → Fin v) (i j : Fin d) :
    listSwapCoord (List.ofFn fun k => (x k).val) i.val j.val =
      List.ofFn fun k => (x (Equiv.swap i j k)).val := by
  refine List.ext_getElem (by simp [listSwapCoord]) fun k hk _ => ?_
  have hkd : k < d := by simpa [listSwapCoord] using hk
  simp only [listSwapCoord, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Equiv.swap_apply_def, decide_eq_true_eq]
  by_cases h1 : (⟨k, hkd⟩ : Fin d) = i
  · have hki : k = i.val := congrArg Fin.val h1
    simp only [hki, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  · by_cases h2 : (⟨k, hkd⟩ : Fin d) = j
    · have hkj : k = j.val := congrArg Fin.val h2
      have hji : j ≠ i := fun h => h1 (h2.trans h)
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp only [hkj, hne, hji, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
    · have hne1 : k ≠ i.val := fun h => h1 (Fin.ext h)
      have hne2 : k ≠ j.val := fun h => h2 (Fin.ext h)
      simp only [h1, h2, hne1, hne2, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [hkd]), List.getElem_ofFn]

private theorem wlKStepSig_vecs_conv (v d cap : ℕ) (cols : List ℕ) (w : Fin d → Fin v) :
    ((List.range v).map fun z => (List.range d).map fun j =>
      cols.getD ((tuplesOfLenCapped v d cap).idxOf
        (listSetCoord (List.ofFn fun t => (w t).val) j z)) 0) =
    (List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
      decodeTupleCol v d cap cols (Function.update w j z) := by
  rw [show List.range v = (List.finRange v).map Fin.val from
    (List.map_coe_finRange_eq_range (n := v)).symm, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  dsimp only [Function.comp_apply]
  rw [show List.range d = (List.finRange d).map Fin.val from
    (List.map_coe_finRange_eq_range (n := d)).symm, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  exact List.map_congr_left fun j _ => by simp [decodeTupleCol, listSetCoord_ofFn]

private theorem wlKStepSig_eq_iff {v d cap : ℕ} (cols : List ℕ) (x y : Fin d → Fin v) :
    wlKStepSig v d (tuplesOfLenCapped v d cap) cols (List.ofFn fun i => (x i).val) =
      wlKStepSig v d (tuplesOfLenCapped v d cap) cols (List.ofFn fun i => (y i).val) ↔
    decodeTupleCol v d cap cols x = decodeTupleCol v d cap cols y ∧
      (∀ i j : Fin d, decodeTupleCol v d cap cols (x ∘ Equiv.swap i j) =
        decodeTupleCol v d cap cols (y ∘ Equiv.swap i j)) ∧
      (∀ i j : Fin d, decodeTupleCol v d cap cols (Function.update x j (x i)) =
        decodeTupleCol v d cap cols (Function.update y j (y i))) ∧
      ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
          decodeTupleCol v d cap cols (Function.update x j z)).Perm
        ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
          decodeTupleCol v d cap cols (Function.update y j z)) := by
  have hget (w : Fin d → Fin v) (i : Fin d) :
      (List.ofFn fun t => (w t).val).getD i.val 0 = (w i).val := by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp only [wlKStepSig, List.cons.injEq, wlKStepSig_vecs_conv]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.1, fun i j => ?_, fun i j => ?_,
      (List.mergeSort_perm _ _).symm.trans (h4.symm ▸ List.mergeSort_perm _ _)⟩
    · have hg := congrArg (fun l => l.getD (i.val * d + j.val) 0) h2
      rw [getD_flatMap_range_sq d _ i.isLt j.isLt, getD_flatMap_range_sq d _ i.isLt j.isLt,
        listSwapCoord_ofFn, listSwapCoord_ofFn] at hg
      exact hg
    · have hg := congrArg (fun l => l.getD (i.val * d + j.val) 0) h3
      rw [getD_flatMap_range_sq d _ i.isLt j.isLt, getD_flatMap_range_sq d _ i.isLt j.isLt,
        hget x i, hget y i, listSetCoord_ofFn, listSetCoord_ofFn] at hg
      exact hg
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, trivial⟩,
      congrArg List.flatten (List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_),
      congrArg List.flatten (List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_),
      mergeSort_le_eq_of_perm h4⟩
    · let fi : Fin d := ⟨i, List.mem_range.mp hi⟩
      let fj : Fin d := ⟨j, List.mem_range.mp hj⟩
      rw [listSwapCoord_ofFn (i := fi) (j := fj), listSwapCoord_ofFn (i := fi) (j := fj)]
      exact h2 fi fj
    · let fi : Fin d := ⟨i, List.mem_range.mp hi⟩
      let fj : Fin d := ⟨j, List.mem_range.mp hj⟩
      rw [hget x fi, hget y fi, listSetCoord_ofFn (j := fj) (z := x fi),
        listSetCoord_ofFn (j := fj) (z := y fi)]
      exact h3 fi fj

private theorem wlKStep_eq_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (cols : List ℕ) (x y : Fin d → Fin v) :
    decodeTupleCol v d cap (wlKStepCapped v d cap cols) x =
      decodeTupleCol v d cap (wlKStepCapped v d cap cols) y ↔
    wlKStepSig v d (tuplesOfLenCapped v d cap) cols (List.ofFn fun i => (x i).val) =
      wlKStepSig v d (tuplesOfLenCapped v d cap) cols (List.ofFn fun i => (y i).val) := by
  dsimp only [wlKStepCapped, compressRanks]
  rw [List.map_map, decode_map_tuples hcap, decode_map_tuples hcap]
  exact idxOf_rankList_eq_iff (List.mem_map_of_mem (ofFn_mem_tuples hcap x))
    (List.mem_map_of_mem (ofFn_mem_tuples hcap y))

private theorem comp_eq_of_swap_and_update {V : Type*} {d : ℕ} {c : (Fin d → V) → ℕ}
    (hswap : ∀ {x y}, c x = c y → ∀ i j : Fin d, c (x ∘ Equiv.swap i j) = c (y ∘ Equiv.swap i j))
    (hproj : ∀ {x y}, c x = c y → ∀ i j : Fin d,
      c (Function.update x j (x i)) = c (Function.update y j (y i)))
    {x y : Fin d → V} (hxy : c x = c y) (τ : Fin d → Fin d) : c (x ∘ τ) = c (y ∘ τ) := by
  induction hn : d - (univ.image τ).card using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    by_cases hinj : Function.Injective τ
    · suffices ∀ e : Equiv.Perm (Fin d), ∀ {u w : Fin d → V}, c u = c w →
          c (u ∘ ⇑e) = c (w ∘ ⇑e) from
        this (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)) hxy
      intro e
      induction e using Equiv.Perm.swap_induction_on with
      | one => exact fun h => h
      | swap_mul σ a b _ ihσ => exact fun h => ihσ (hswap h a b)
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      have hnsurj : ¬ Function.Surjective τ := fun hs =>
        hne ((Finite.surjective_iff_bijective.mp hs).1 hab)
      simp only [Function.Surjective, not_forall] at hnsurj
      obtain ⟨k, hk⟩ := hnsurj
      let τ' : Fin d → Fin d := Function.update τ b k
      have himg : univ.image τ' = insert k (univ.image τ) := by
        ext z
        simp only [mem_image, mem_univ, true_and, mem_insert, τ']
        refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun hz => ⟨b, by simp [hz]⟩) fun ⟨i, hi⟩ => ?_⟩
        · by_cases hib : i = b
          · rw [hib, Function.update_self] at hi
            exact Or.inl hi.symm
          · rw [Function.update_of_ne hib] at hi
            exact Or.inr ⟨i, hi⟩
        · by_cases hib : i = b
          · exact ⟨a, by rw [Function.update_of_ne hne, hab, ← hib, hi]⟩
          · exact ⟨i, by rw [Function.update_of_ne hib, hi]⟩
      have hcard_lt : d - (univ.image τ').card < n := by
        have hle : (univ.image τ').card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin d)
        rw [himg, card_insert_of_notMem (by simpa [mem_image] using hk)] at hle ⊢
        omega
      have hupd (w : Fin d → V) : w ∘ τ = Function.update (w ∘ τ') b ((w ∘ τ') a) :=
        funext fun i => by
          by_cases hib : i = b
          · subst hib
            simp [τ', Function.update_self, Function.update_of_ne hne, hab]
          · simp [τ', Function.update_of_ne hib]
      rw [hupd x, hupd y]
      exact hproj (ih _ hcard_lt τ' rfl) a b

private theorem wlKInit_eq_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) {x y : Fin d → Fin v}
    (h : decodeTupleCol v d cap (wlKInitCapped v d cap initCols) x =
      decodeTupleCol v d cap (wlKInitCapped v d cap initCols) y) :
    decodeTupleCol v d cap initCols x = decodeTupleCol v d cap initCols y ∧
      ∀ i j : Fin d, x i = x j ↔ y i = y j := by
  dsimp only [wlKInitCapped, compressRanks] at h
  rw [List.map_map, decode_map_tuples hcap, decode_map_tuples hcap] at h
  have hsig := (idxOf_rankList_eq_iff (List.mem_map_of_mem (ofFn_mem_tuples hcap x))
    (List.mem_map_of_mem (ofFn_mem_tuples hcap y))).mp h
  have hcons := List.cons.inj hsig
  refine ⟨hcons.1, fun i j => ?_⟩
  have hget := congrArg (fun l => l.getD (i.val * d + j.val) 0) hcons.2
  rw [getD_flatMap_range_sq d _ i.isLt j.isLt, getD_flatMap_range_sq d _ i.isLt j.isLt,
    List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [j.isLt]),
    List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getD_eq_getElem _ _ (by simp [j.isLt])] at hget
  simp only [List.getElem_ofFn, Fin.val_inj, decide_eq_true_eq] at hget
  split_ifs at hget <;> simp_all

private theorem wlKStep_iter_refines {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (cols : List ℕ) :
    ∀ r {x y : Fin d → Fin v},
      decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] cols) x =
        decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] cols) y →
      decodeTupleCol v d cap cols x = decodeTupleCol v d cap cols y
  | 0, _, _, h => h
  | r + 1, x, y, h => by
    rw [Function.iterate_succ_apply'] at h
    exact wlKStep_iter_refines hcap cols r
      ((wlKStepSig_eq_iff _ x y).mp ((wlKStep_eq_iff hcap _ x y).mp h)).1

private theorem perm_vecs_of_ker_eq {v d : ℕ} {f g : (Fin d → Fin v) → ℕ}
    (hker : ∀ a b, g a = g b ↔ f a = f b) {x y : Fin d → Fin v}
    (hperm : ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        f (Function.update x j z)).Perm
      ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        f (Function.update y j z))) :
    ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        g (Function.update x j z)).Perm
      ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        g (Function.update y j z)) := by
  have hcf (w : Fin d → Fin v) (r : List ℕ) :
      Nat.card {z : Fin v // (List.ofFn fun j : Fin d => f (Function.update w j z)) = r} =
      ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        f (Function.update w j z)).count r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, count_map_finRange]
  obtain ⟨e, he⟩ := (exists_apply_eq_iff_card_fiber_eq
    (f := fun z : Fin v => List.ofFn fun j : Fin d => f (Function.update x j z))
    (g := fun z : Fin v => List.ofFn fun j : Fin d => f (Function.update y j z))).mpr
    fun r => by rw [hcf x r, hcf y r, hperm.count_eq r]
  have hpe : ((List.finRange v).map e).Perm (List.finRange v) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).map e.injective)
      (List.nodup_finRange v)).mpr fun z =>
      ⟨fun _ => List.mem_finRange z,
        fun _ => List.mem_map.mpr ⟨e.symm z, List.mem_finRange _, by simp⟩⟩
  have hEq : ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
        g (Function.update x j z)) =
      ((List.finRange v).map e).map fun z : Fin v => List.ofFn fun j : Fin d =>
        g (Function.update y j z) := by
    rw [List.map_map]
    refine List.map_congr_left fun z _ => List.ext_getElem (by simp) fun j hj _ => ?_
    have hjd : j < d := by simpa using hj
    simp only [Function.comp_apply, List.getElem_ofFn]
    have hgj := congrArg (fun l => l[j]?) (he z)
    simp only [List.getElem?_ofFn, hjd, ↓reduceDIte, Option.some.injEq] at hgj
    exact (hker _ _).mpr hgj.symm
  exact hEq ▸ hpe.map _

/-- One further `wlKStepCapped` round after untruncated `wlKStabilizeCapped` induces the exact same
tuple partition (analogous to `WL2PolyTime.wl2Step_wl2Stabilize_eq_iff`). -/
theorem wlKStepCapped_wlKStabilizeCapped_eq_iff {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) (x y : Fin d → Fin v) :
    decodeTupleCol v d cap (wlKStepCapped v d cap (wlKStabilizeCapped v d cap initCols)) x =
      decodeTupleCol v d cap (wlKStepCapped v d cap (wlKStabilizeCapped v d cap initCols)) y ↔
    decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) x =
      decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) y := by
  refine ⟨fun h => ((wlKStepSig_eq_iff _ x y).mp ((wlKStep_eq_iff hcap _ x y).mp h)).1,
    fun hxy => ?_⟩
  have : Nonempty (Fin d → Fin v) := ⟨x⟩
  set N := v ^ d
  have hmin : min (tuplesOfLenCapped v d cap).length cap = N := by
    rw [length_tuplesOfLenCapped hcap]
    exact Nat.min_eq_left hcap
  let f (r : ℕ) : (Fin d → Fin v) → ℕ :=
    decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] (wlKInitCapped v d cap initCols))
  have href : ∀ r, Setoid.ker (f (r + 1)) ≤ Setoid.ker (f r) := fun r a b h =>
    ((wlKStepSig_eq_iff _ a b).mp ((wlKStep_eq_iff hcap _ a b).mp
      (by simpa [f, Function.iterate_succ_apply'] using h))).1
  have hex : ∃ m < N, Setoid.ker (f (m + 1)) = Setoid.ker (f m) := by
    by_contra! hne
    have hstrict : ∀ k ≤ N, k + 1 ≤ blocks (Setoid.ker (f k)) := fun k => by
      induction k with
      | zero => intro _; exact blocks_pos _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans_lt
          (blocks_lt_of_lt (lt_of_le_of_ne (href k) (hne k (by omega))))
    have h1 := hstrict N le_rfl
    have h2 : blocks (Setoid.ker (f N)) ≤ Fintype.card (Fin d → Fin v) := by
      simpa only [Nat.card_eq_fintype_card] using blocks_le_card (Setoid.ker (f N))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
    omega
  obtain ⟨m, hm, hmfix⟩ := hex
  have hstab : ∀ k ≥ m, Setoid.ker (f k) = Setoid.ker (f m) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      refine le_antisymm ((href k).trans ih.le) fun a b hab => ?_
      have heq : ∀ u w, f k u = f k w ↔ f m u = f m w := fun u w => Setoid.ext_iff.mp ih u w
      obtain ⟨h1, h2, h3, h4⟩ := (wlKStepSig_eq_iff _ a b).mp ((wlKStep_eq_iff hcap _ a b).mp
        (by simpa [f, Function.iterate_succ_apply'] using hmfix.symm.le hab))
      have hstep := (wlKStep_eq_iff hcap _ a b).mpr ((wlKStepSig_eq_iff _ a b).mpr
        ⟨(heq _ _).mpr h1, fun i j => (heq _ _).mpr (h2 i j),
          fun i j => (heq _ _).mpr (h3 i j), perm_vecs_of_ker_eq heq h4⟩)
      simpa [f, Function.iterate_succ_apply'] using hstep
  have hfix : Setoid.ker (f (N + 1)) = Setoid.ker (f N) :=
    (hstab (N + 1) (by omega)).trans (hstab N hm.le).symm
  simpa [f, wlKStabilizeCapped, hmin, Function.iterate_succ_apply'] using
    hfix.symm.le (by simpa [f, wlKStabilizeCapped, hmin] using hxy)

/-- Untruncated `wlKStabilizeCapped` refines the input tuple coloring. -/
theorem wlKStabilizeCapped_refines {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) {x y : Fin d → Fin v}
    (h : decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) x =
      decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) y) :
    decodeTupleCol v d cap initCols x = decodeTupleCol v d cap initCols y :=
  (wlKInit_eq_iff hcap initCols (wlKStep_iter_refines hcap _ _ h)).1

/-- Untruncated `wlKStabilizeCapped` produces a `d`-ary coherent configuration (`IsCoherent`). -/
theorem isCoherent_wlKStabilizeCapped {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) :
    IsCoherent (decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols)) := by
  set W := wlKStabilizeCapped v d cap initCols
  have hall {x y : Fin d → Fin v} (h : decodeTupleCol v d cap W x = decodeTupleCol v d cap W y) :=
    (wlKStepSig_eq_iff W x y).mp ((wlKStep_eq_iff hcap W x y).mp
      ((wlKStepCapped_wlKStabilizeCapped_eq_iff hcap initCols x y).mpr h))
  refine IsCoherent.of_card_filter
    ⟨fun h => (wlKInit_eq_iff hcap initCols (wlKStep_iter_refines hcap _ _ h)).2,
      fun h τ => comp_eq_of_swap_and_update (c := decodeTupleCol v d cap W)
        (fun h' => (hall h').2.1) (fun h' => (hall h').2.2.1) h τ⟩
    fun {x y} h r => ?_
  have hcnt := (hall h).2.2.2.count_eq (List.ofFn r)
  have hfilt (w : Fin d → Fin v) :
      (univ.filter fun z : Fin v =>
        ∀ j, decodeTupleCol v d cap W (Function.update w j z) = r j).card =
      ((List.finRange v).map fun z : Fin v =>
        List.ofFn fun j : Fin d => decodeTupleCol v d cap W (Function.update w j z)).count
          (List.ofFn r) := by
    rw [count_map_finRange]
    exact congrArg Finset.card (Finset.ext fun z => by simp [List.ofFn_inj, funext_iff])
  rw [hfilt x, hfilt y, hcnt]

private theorem tupleWLColoring_eq_of_isCoherent {v d : ℕ} {c W : (Fin d → Fin v) → ℕ}
    (hcoh : IsCoherent W) (href : ∀ {a b}, W a = W b → c a = c b) :
    ∀ n {a b : Fin d → Fin v}, W a = W b → tupleWLColoring c n a = tupleWLColoring c n b
  | 0, _, _, hab => by
    simp only [tupleWLColoring_zero]
    exact Prod.ext (href hab) (funext fun i => funext fun j => propext (hcoh.eq_iff hab i j))
  | n + 1, a, b, hab => by
    simp only [tupleWLColoring_succ, tupleWLRefine_apply]
    refine Prod.ext (tupleWLColoring_eq_of_isCoherent hcoh href n hab)
      (Prod.ext (funext fun τ => tupleWLColoring_eq_of_isCoherent hcoh href n (hcoh.comp hab τ)) ?_)
    obtain ⟨e, he⟩ := (exists_apply_eq_iff_card_fiber_eq
      (f := cvec W a) (g := cvec W b)).mpr (hcoh.card_cvec_eq hab)
    have hmap : ∀ z : Fin v, cvec (tupleWLColoring c n) a z =
        cvec (tupleWLColoring c n) b (e z) := fun z =>
      funext fun j => by
        rw [cvec_apply, cvec_apply]
        exact tupleWLColoring_eq_of_isCoherent hcoh href n
          (by simpa only [cvec_apply] using (congrFun (he z) j).symm)
    calc
      univ.val.map (cvec (tupleWLColoring c n) a)
          = univ.val.map (fun z => cvec (tupleWLColoring c n) b (e z)) :=
            Multiset.map_congr rfl fun z _ => hmap z
      _ = (univ.val.map e).map (cvec (tupleWLColoring c n) b) := (Multiset.map_map _ _ _).symm
      _ = univ.val.map (cvec (tupleWLColoring c n) b) := by
            have hmv : univ.val.map e = univ.val := by
              simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
                congrArg Finset.val (Finset.map_univ_equiv e)
            rw [hmv]

private theorem wlK_round_eq_of_stableTupleWL {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) :
    ∀ r {a b : Fin d → Fin v},
      stableTupleWL (decodeTupleCol v d cap initCols) a =
        stableTupleWL (decodeTupleCol v d cap initCols) b →
      decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] (wlKInitCapped v d cap initCols)) a =
        decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] (wlKInitCapped v d cap initCols)) b
  | 0, a, b, hab => by
    have hcoh := isCoherent_stableTupleWL (decodeTupleCol v d cap initCols)
    dsimp only [Function.iterate_zero_apply, wlKInitCapped, compressRanks]
    rw [List.map_map, decode_map_tuples hcap, decode_map_tuples hcap]
    refine (idxOf_rankList_eq_iff (List.mem_map_of_mem (ofFn_mem_tuples hcap a))
      (List.mem_map_of_mem (ofFn_mem_tuples hcap b))).mpr ?_
    dsimp only [wlKInitSig]
    refine congrArg₂ List.cons (stableTupleWL_refines _ hab)
      (congrArg List.flatten (List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_))
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hj']),
      List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hj'])]
    simp only [List.getElem_ofFn, Fin.val_inj]
    exact if_congr (by simp only [decide_eq_true_eq]; exact hcoh.eq_iff hab ⟨i, hi'⟩ ⟨j, hj'⟩)
      rfl rfl
  | r + 1, a, b, hab => by
    have hcoh := isCoherent_stableTupleWL (decodeTupleCol v d cap initCols)
    have ih {u w} := wlK_round_eq_of_stableTupleWL hcap initCols r (a := u) (b := w)
    rw [Function.iterate_succ_apply', wlKStep_eq_iff hcap, wlKStepSig_eq_iff]
    refine ⟨ih hab, fun i j => ih (hcoh.comp hab (Equiv.swap i j)), fun i j => ?_, ?_⟩
    · have hpr := hcoh.comp hab (Function.update id j i)
      have hc (w : Fin d → Fin v) : w ∘ Function.update id j i = Function.update w j (w i) :=
        funext fun t => by simp [Function.update]; split_ifs <;> rfl
      rw [hc, hc] at hpr
      exact ih hpr
    · obtain ⟨e, he⟩ := (exists_apply_eq_iff_card_fiber_eq
        (f := cvec (stableTupleWL (decodeTupleCol v d cap initCols)) a)
        (g := cvec (stableTupleWL (decodeTupleCol v d cap initCols)) b)).mpr (hcoh.card_cvec_eq hab)
      have hpe : ((List.finRange v).map e).Perm (List.finRange v) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).map e.injective)
          (List.nodup_finRange v)).mpr fun z =>
          ⟨fun _ => List.mem_finRange z,
            fun _ => List.mem_map.mpr ⟨e.symm z, List.mem_finRange _, by simp⟩⟩
      have hEq : ((List.finRange v).map fun z : Fin v => List.ofFn fun j : Fin d =>
            decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] (wlKInitCapped v d cap initCols))
              (Function.update a j z)) =
          ((List.finRange v).map e).map fun z : Fin v => List.ofFn fun j : Fin d =>
            decodeTupleCol v d cap ((wlKStepCapped v d cap)^[r] (wlKInitCapped v d cap initCols))
              (Function.update b j z) := by
        rw [List.map_map]
        refine List.map_congr_left fun z _ => List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [Function.comp_apply, List.getElem_ofFn]
        exact ih (by simpa only [cvec_apply] using (congrFun (he z) ⟨j, by simpa using hj⟩).symm)
      exact hEq ▸ hpe.map _

/-- **Exact kernel equivalence with `stableTupleWL`**: when `v ^ d ≤ cap`, two
tuples receive equal colors from `wlKStabilizeCapped` iff they receive equal colors from
`CoherentConfig.stableTupleWL`. -/
theorem wlKStabilizeCapped_ker_eq_stableTupleWL {v d cap : ℕ} (hcap : v ^ d ≤ cap)
    (initCols : List ℕ) (x y : Fin d → Fin v) :
    decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) x =
      decodeTupleCol v d cap (wlKStabilizeCapped v d cap initCols) y ↔
    stableTupleWL (decodeTupleCol v d cap initCols) x =
      stableTupleWL (decodeTupleCol v d cap initCols) y :=
  ⟨fun h => by
      rw [stableTupleWL_eq]
      exact tupleWLColoring_eq_of_isCoherent (isCoherent_wlKStabilizeCapped hcap initCols)
        (wlKStabilizeCapped_refines hcap initCols) _ h,
    wlK_round_eq_of_stableTupleWL hcap initCols _⟩

private theorem pad1List_map_val {v d : ℕ} (xs : List (Fin v)) (u : Fin v) :
    pad1List d (xs.map Fin.val) u.val = List.ofFn fun i : Fin d => (pad1 d xs u i).val := by
  refine List.ext_getElem (by simp [pad1List]) fun k hk _ => ?_
  have hkd : k < d := by simpa [pad1List] using hk
  simp only [pad1List, List.getElem_map, List.getElem_range, List.length_map, List.getElem_ofFn]
  by_cases h : k < xs.length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map,
      pad1_lt xs u ⟨k, hkd⟩ h]
  · rw [ite_eq_right (by simp [h]), pad1_ge xs u ⟨k, hkd⟩ (Nat.le_of_not_lt h)]

private theorem pad2List_map_val {v d : ℕ} (xs : List (Fin v)) (u w : Fin v) :
    pad2List d (xs.map Fin.val) u.val w.val = List.ofFn fun i : Fin d => (pad2 d xs u w i).val := by
  refine List.ext_getElem (by simp [pad2List]) fun k hk _ => ?_
  have hkd : k < d := by simpa [pad2List] using hk
  simp only [pad2List, List.getElem_map, List.getElem_range, List.length_map, List.getElem_ofFn]
  by_cases h1 : k < xs.length
  · rw [ite_eq_left (decide_eq_true h1), List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_map,
      pad2_lt xs u w ⟨k, hkd⟩ h1]
  · by_cases h2 : k = xs.length
    · rw [ite_eq_right (by simp [h1]), ite_eq_left (decide_eq_true h2), pad2_eq xs u w ⟨k, hkd⟩ h2]
    · rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]),
        pad2_gt xs u w ⟨k, hkd⟩ (show xs.length < k by omega)]

/-- Entry `u` of `skel1List` agrees with `CoherentConfig.skel1` of `decodeTupleCol`. -/
theorem skel1List_getD_eq {v d cap : ℕ} (W : List ℕ) (xs : List (Fin v)) (u : Fin v) :
    (skel1List v d cap W (xs.map Fin.val)).getD u.val 0 =
      skel1 (decodeTupleCol v d cap W) xs u := by
  rw [skel1List, List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
    List.getElem_range, pad1List_map_val, skel1_apply]
  rfl

/-- `skel2PairColoring` evaluates to `CoherentConfig.skel2` of `decodeTupleCol`. -/
theorem skel2PairColoring_toFun {v d cap : ℕ} (W : List ℕ) (xs : List (Fin v)) (a b : Fin v) :
    (skel2PairColoring v d cap W (xs.map Fin.val)).toFun a b =
      skel2 (decodeTupleCol v d cap W) xs a b := by
  change (skel2PairColoring v d cap W (xs.map Fin.val)).colors.getD (a.val * v + b.val) 0 = _
  rw [skel2PairColoring, getD_flatMap_range_sq v _ a.isLt b.isLt, pad2List_map_val, skel2_apply]
  rfl

/-- Fiber size of `skel1List` at `u` equals `(cls1 _ xs u).card`. -/
theorem skel1List_fiber_length_eq_card_cls1 {v d cap : ℕ} (W : List ℕ) (xs : List (Fin v))
    (u : Fin v) :
    ((List.range v).filter fun w => decide ((skel1List v d cap W (xs.map Fin.val)).getD w 0 =
        (skel1List v d cap W (xs.map Fin.val)).getD u.val 0)).length =
      (cls1 (decodeTupleCol v d cap W) xs u).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange v).filter _)]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_cls1, Function.comp_apply, skel1List_getD_eq]

private theorem isNonCliqueOn_skel2_iff {v d cap : ℕ} (W : List ℕ) (xs : List (Fin v)) (u : Fin v) :
    isNonCliqueOn (skel2PairColoring v d cap W (xs.map Fin.val))
      ((List.range v).filter fun w => decide ((skel1List v d cap W (xs.map Fin.val)).getD w 0 =
        (skel1List v d cap W (xs.map Fin.val)).getD u.val 0)) = true ↔
      ¬ IsClique (skel2 (decodeTupleCol v d cap W) xs)
          (cls1 (decodeTupleCol v d cap W) xs u) := by
  have hs2 (a b : Fin v) :
      (skel2PairColoring v d cap W (xs.map Fin.val)).colors.getD (a.val * v + b.val) 0 =
        skel2 (decodeTupleCol v d cap W) xs a b := by
    rw [skel2PairColoring, getD_flatMap_range_sq v _ a.isLt b.isLt, pad2List_map_val, skel2_apply]
    rfl
  have hmem (z : ℕ) (hz : z < v) :
      ((skel1List v d cap W (xs.map Fin.val)).getD z 0 =
        (skel1List v d cap W (xs.map Fin.val)).getD u.val 0) ↔
      (⟨z, hz⟩ : Fin v) ∈ cls1 (decodeTupleCol v d cap W) xs u := by
    rw [mem_cls1, ← skel1List_getD_eq W xs ⟨z, hz⟩, ← skel1List_getD_eq W xs u]
  simp only [isNonCliqueOn, hasDiffPairColor, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_filter, List.mem_range]
  rw [isClique_iff]; push Not
  constructor
  · rintro ⟨a, ⟨ha, hca⟩, b, ⟨hb, hcb⟩, hab, a', ⟨ha', hca'⟩, b', ⟨hb', hcb'⟩, hab', hne⟩
    refine ⟨⟨a, ha⟩, (hmem a ha).mp hca, ⟨b, hb⟩, (hmem b hb).mp hcb,
      ⟨a', ha'⟩, (hmem a' ha').mp hca', ⟨b', hb'⟩, (hmem b' hb').mp hcb',
      fun e => hab (congrArg Fin.val e), fun e => hab' (congrArg Fin.val e), ?_⟩
    rw [← hs2 ⟨a, ha⟩ ⟨b, hb⟩, ← hs2 ⟨a', ha'⟩ ⟨b', hb'⟩]
    exact Ne.symm hne
  · rintro ⟨a, ha, b, hb, a', ha', b', hb', hab, hab', hne⟩
    refine ⟨a.val, ⟨a.isLt, (hmem a.val a.isLt).mpr ha⟩,
      b.val, ⟨b.isLt, (hmem b.val b.isLt).mpr hb⟩, fun e => hab (Fin.ext e),
      a'.val, ⟨a'.isLt, (hmem a'.val a'.isLt).mpr ha'⟩,
      b'.val, ⟨b'.isLt, (hmem b'.val b'.isLt).mpr hb'⟩, fun e => hab' (Fin.ext e), ?_⟩
    change (skel2PairColoring v d cap W (xs.map Fin.val)).colors.getD (a'.val * v + b'.val) 0 ≠
      (skel2PairColoring v d cap W (xs.map Fin.val)).colors.getD (a.val * v + b.val) 0
    rw [hs2 a' b', hs2 a b]
    exact hne.symm

/-- Exact characterization of `goodListCapped` in terms of `CoherentConfig.DesignGood`. -/
theorem mem_goodListCapped_iff {v d cap t₂ : ℕ} (hcap : v ^ d ≤ cap)
    (W : List ℕ) (xs : List (Fin v)) :
    xs.map Fin.val ∈ goodListCapped v d cap t₂ W ↔
      xs.length < d ∧ DesignGood (decodeTupleCol v d cap W) t₂ xs := by
  rw [goodListCapped, List.mem_filter, mem_tuplesLtCapped_iff hcap, List.length_map]
  have hlt_all : ∀ a ∈ xs.map Fin.val, a < v := fun _ ha =>
    let ⟨u, _, hu⟩ := List.mem_map.mp ha; hu ▸ u.isLt
  rw [and_iff_left hlt_all, designGood_iff]
  refine and_congr_right fun _ => ?_
  dsimp only [isDesignGoodCapped]
  rw [List.length_map]
  have hall_iff : ((List.range v).all fun u => decide (((List.range v).filter fun w =>
        decide ((skel1List v d cap W (xs.map Fin.val)).getD w 0 =
          (skel1List v d cap W (xs.map Fin.val)).getD u 0)).length ≤ t₂)) = true ↔
      ∀ u : Fin v, (cls1 (decodeTupleCol v d cap W) xs u).card ≤ t₂ := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h u => skel1List_fiber_length_eq_card_cls1 W xs u ▸ h u.val u.isLt,
      fun h u hu => skel1List_fiber_length_eq_card_cls1 W xs ⟨u, hu⟩ ▸ h ⟨u, hu⟩⟩
  split_ifs with h1
  · simp [hall_iff.mp h1]
  · simp only [show ¬ ∀ u : Fin v, (cls1 (decodeTupleCol v d cap W) xs u).card ≤ t₂ from
        fun h => h1 (hall_iff.mpr h), false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, hu, hcard, hncl⟩
      exact ⟨⟨u, hu⟩, skel1List_fiber_length_eq_card_cls1 W xs ⟨u, hu⟩ ▸ hcard,
        (isNonCliqueOn_skel2_iff W xs ⟨u, hu⟩).mp hncl⟩
    · rintro ⟨u, hcard, hncl⟩
      exact ⟨u.val, u.isLt, skel1List_fiber_length_eq_card_cls1 W xs u ▸ hcard,
        (isNonCliqueOn_skel2_iff W xs u).mpr hncl⟩

/-! ### 4. `ComputableInPolyTime` certificates -/

@[ext] private structure TupleCapQuery where
  v : ℕ
  d : ℕ
  cap : ℕ
  deriving DecidableEq

private enc_structure encTupleCapQuery : TupleCapQuery where
  v : encUnary,
  d : encUnary,
  cap : encUnary

/-- `tuplesOfLenCapped` is computable in polynomial time on unary `(v, d, cap)`. -/
@[fun_prop] theorem computableInPolyTime_tuplesOfLenCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) :
    ComputableInPolyTime (fun a => tuplesOfLenCapped (v a) (d a) (cap a))
      encIn encTupleTable := by
  have hfn : ComputableInPolyTime (fun q : TupleCapQuery => tuplesOfLenCapped q.v q.d q.cap)
      encTupleCapQuery encTupleTable := by
    refine (iterateWith_spec (par := fun q : TupleCapQuery => (q.v, q.cap))
      (count := TupleCapQuery.d) (init := fun _ => [[]])
      (step := fun p acc => tupleStepCapped p.1 p.2 acc)
      (by fun_prop) (by fun_prop) (const [[]]) (by polytime [tupleStepCapped])
      (fun q i acc => acc.length ≤ max 1 q.cap ∧
        ∀ ds ∈ acc, ds.length ≤ i ∧ ∀ a ∈ ds, a ≤ q.v)
      (fun _ => ⟨le_max_left _ _, fun ds hds => by
        simp only [List.mem_singleton] at hds
        subst hds
        simp⟩)
      (fun q i acc _ ⟨_, hds⟩ => by
        dsimp only [tupleStepCapped]
        split_ifs with hlt
        · refine ⟨by rw [List.length_flatMap_of_forall_length_eq (k := q.v) (fun _ _ => by simp)]
                     exact (of_decide_eq_true hlt).trans (le_max_right _ _),
            fun ds hmem => by
              simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
              obtain ⟨xs, hxs, k, hk, rfl⟩ := hmem
              obtain ⟨hlx, hax⟩ := hds xs hxs
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun a ha =>
                (List.mem_append.mp ha).elim (hax a) fun h =>
                  List.mem_singleton.mp h ▸ hk.le⟩⟩
        · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩)
      (size := fun q =>
        let L := (encTupleCapQuery q).length
        (L + 1) * (2 * (L * (2 * L + 1)) + 1))
      (by growth_poly)
      fun q i acc hi ⟨hlen, hds⟩ => by
        set L := (encTupleCapQuery q).length
        have hvL : q.v ≤ L := by
          have h := encTupleCapQuery_v_length_le q
          enc_len at h
        have hdL : q.d ≤ L := by
          have h := encTupleCapQuery_d_length_le q
          enc_len at h
        have hcL : q.cap ≤ L := by
          have h := encTupleCapQuery_cap_length_le q
          enc_len at h
        refine length_encList_le_mul (encList encUnary) (hlen.trans (by omega)) fun ds hmem => ?_
        obtain ⟨h1, h2⟩ := hds ds hmem
        exact length_encList_unary_le (h1.trans (hi.trans hdL)) fun a ha => (h2 a ha).trans hvL).1
  exact hfn.comp (encTupleCapQuery_mk_polyTime hv hd hcap)

/-- `tuplesLtCapped` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_tuplesLtCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) :
    ComputableInPolyTime (fun a => tuplesLtCapped (v a) (d a) (cap a))
      encIn encTupleTable := by
  polytime [tuplesLtCapped]

/-- `daryColList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_daryColList {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {hs : γ → List (List ℕ)}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hhs : ComputableInPolyTime hs encIn encTupleTable) :
    ComputableInPolyTime (fun a => daryColList (v a) (d a) (cap a) (hs a))
      encIn (encList encUnary) := by
  have hnd : ComputableInPolyTime (fun p : γ × List ℕ => decide p.2.Nodup)
      (encProd encIn (encList encUnary)) encBool := decide_nodup (snd _ _)
  polytime [daryColList]

/-- `bigTwinsList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bigTwinsList {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {cols : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => bigTwinsList (v a) (d a) (cap a) (cols a))
      encIn (encList encUnary) := by
  polytime [bigTwinsList, swapVals]

@[ext] private structure WLKQuery where
  v : ℕ
  d : ℕ
  cap : ℕ
  cols : List ℕ
  deriving DecidableEq

private enc_structure encWLKQuery : WLKQuery where
  v : encUnary,
  d : encUnary,
  cap : encUnary,
  cols : (encList encUnary)

/-- `wlKInitCapped` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_wlKInitCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {initCols : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hinit : ComputableInPolyTime initCols encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => wlKInitCapped (v a) (d a) (cap a) (initCols a))
      encIn (encList encUnary) := by
  have hsigs : ComputableInPolyTime
      (fun a => (tuplesOfLenCapped (v a) (d a) (cap a)).map
        (wlKInitSig (initCols a) (tuplesOfLenCapped (v a) (d a) (cap a)) (d a)))
      encIn (encList (encList encUnary)) := by
    polytime [wlKInitSig]
  exact computableInPolyTime_compressRanks hsigs list_lex_le_unary

/-- `wlKStepCapped` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_wlKStepCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {cols : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => wlKStepCapped (v a) (d a) (cap a) (cols a))
      encIn (encList encUnary) := by
  have hfn : ComputableInPolyTime (fun q : WLKQuery => wlKStepCapped q.v q.d q.cap q.cols)
      encWLKQuery (encList encUnary) := by
    have htups : ComputableInPolyTime (fun q : WLKQuery => tuplesOfLenCapped q.v q.d q.cap)
        encWLKQuery (encList (encList encUnary)) := by fun_prop
    have hvecs : ComputableInPolyTime
        (fun p : WLKQuery × List ℕ =>
          ((List.range p.1.v).map fun z => (List.range p.1.d).map fun j =>
            p.1.cols.getD ((tuplesOfLenCapped p.1.v p.1.d p.1.cap).idxOf
              (listSetCoord p.2 j z)) 0).mergeSort fun a b => decide (a ≤ b))
        (encProd encWLKQuery (encList encUnary)) (encList (encList encUnary)) :=
      mergeSort_le (by polytime [listSetCoord]) list_lex_le_unary
    have hsigs : ComputableInPolyTime
        (fun q : WLKQuery => (tuplesOfLenCapped q.v q.d q.cap).map
          (wlKStepSig q.v q.d (tuplesOfLenCapped q.v q.d q.cap) q.cols))
        encWLKQuery (encList (encList (encList encUnary))) :=
      mapWithInput htups (by
        have hcur : ComputableInPolyTime (fun p : WLKQuery × List ℕ =>
            [p.1.cols.getD ((tuplesOfLenCapped p.1.v p.1.d p.1.cap).idxOf p.2) 0])
            (encProd encWLKQuery (encList encUnary)) (encList encUnary) := by polytime
        have hsw : ComputableInPolyTime (fun p : WLKQuery × List ℕ =>
            (List.range p.1.d).flatMap fun i => (List.range p.1.d).map fun j =>
              p.1.cols.getD ((tuplesOfLenCapped p.1.v p.1.d p.1.cap).idxOf
                (listSwapCoord p.2 i j)) 0)
            (encProd encWLKQuery (encList encUnary)) (encList encUnary) := by
          polytime [listSwapCoord]
        have hpr : ComputableInPolyTime (fun p : WLKQuery × List ℕ =>
            (List.range p.1.d).flatMap fun i => (List.range p.1.d).map fun j =>
              p.1.cols.getD ((tuplesOfLenCapped p.1.v p.1.d p.1.cap).idxOf
                (listSetCoord p.2 j (p.2.getD i 0))) 0)
            (encProd encWLKQuery (encList encUnary)) (encList encUnary) := by
          polytime [listSetCoord]
        exact cons' hcur (cons' hsw (cons' hpr hvecs)))
    exact computableInPolyTime_compressRanks hsigs list_lex_le_list_unary
  exact hfn.comp (encWLKQuery_mk_polyTime hv hd hcap hcols)

/-- `wlKStabilizeCapped` is computable in polynomial time on unary `(v, d, cap)` and `initCols`. -/
@[fun_prop] theorem computableInPolyTime_wlKStabilizeCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {initCols : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hinit : ComputableInPolyTime initCols encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => wlKStabilizeCapped (v a) (d a) (cap a) (initCols a))
      encIn (encList encUnary) := by
  have hfn : ComputableInPolyTime (fun q : WLKQuery => wlKStabilizeCapped q.v q.d q.cap q.cols)
      encWLKQuery (encList encUnary) := by
    have hstep : ComputableInPolyTime (fun p : WLKQuery × List ℕ =>
        wlKStepCapped p.1.v p.1.d p.1.cap p.2)
        (encProd encWLKQuery (encList encUnary)) (encList encUnary) :=
      computableInPolyTime_wlKStepCapped (by fun_prop) (by fun_prop) (by fun_prop) (snd _ _)
    dsimp only [wlKStabilizeCapped]
    refine (iterateWith_spec
      (par := fun q : WLKQuery => q)
      (count := fun q : WLKQuery => min (tuplesOfLenCapped q.v q.d q.cap).length q.cap)
      (init := fun q : WLKQuery => wlKInitCapped q.v q.d q.cap q.cols)
      (step := fun q st => wlKStepCapped q.v q.d q.cap st)
      (by fun_prop) (by polytime) (by fun_prop) hstep
      (fun q _ st => st.length = (tuplesOfLenCapped q.v q.d q.cap).length ∧
        ∀ r ∈ st, r ≤ (tuplesOfLenCapped q.v q.d q.cap).length)
      (fun q => ⟨by simp [wlKInitCapped, compressRanks], fun r hr => by
        have h := lt_length_of_mem_compressRanks hr; simp at h; omega⟩)
      (fun q _ _ _ _ => ⟨by simp [wlKStepCapped, compressRanks], fun r hr => by
        have h := lt_length_of_mem_compressRanks hr; simp at h; omega⟩)
      (size := fun q =>
        let L := (encWLKQuery q).length
        (L + 1) * (2 * (L + 1) + 1))
      (by growth_poly)
      fun q _ st _ ⟨hlen, hmem⟩ => by
        set L := (encWLKQuery q).length
        have hcapL : q.cap ≤ L := by have h := encWLKQuery_cap_length_le q; enc_len at h
        have htlen : (tuplesOfLenCapped q.v q.d q.cap).length ≤ max 1 q.cap := by
          clear hlen hmem
          induction q.d with
          | zero => simp [tuplesOfLenCapped]
          | succ _ _ =>
            rw [tuplesOfLenCapped, Function.iterate_succ_apply', tupleStepCapped]
            split_ifs with hlt
            · rw [List.length_flatMap_of_forall_length_eq (k := q.v) (fun _ _ => by simp)]
              exact (of_decide_eq_true hlt).trans (le_max_right _ _)
            · exact Nat.zero_le _
        have htl : (tuplesOfLenCapped q.v q.d q.cap).length ≤ L + 1 := htlen.trans (by omega)
        exact length_encList_unary_le (hlen.le.trans htl) fun r hr => (hmem r hr).trans htl).1
  exact (hfn.comp (encWLKQuery_mk_polyTime hv hd hcap hinit)).of_enc_eq fun _ => rfl

/-- `skel1List` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_skel1List {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {W xs : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => skel1List (v a) (d a) (cap a) (W a) (xs a))
      encIn (encList encUnary) := by
  polytime [skel1List, pad1List]

/-- `skel2PairColoring` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_skel2PairColoring {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap : γ → ℕ} {W xs : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => skel2PairColoring (v a) (d a) (cap a) (W a) (xs a))
      encIn encPairColoring := by
  polytime [skel2PairColoring, pad2List]

@[local fun_prop] private theorem computableInPolyTime_hasDiffPairColor {γ : Type}
    {encIn : γ ↪ List Bool} {pc : γ → PairColoring} {C : γ → List ℕ} {c : γ → ℕ}
    (hpc : ComputableInPolyTime pc encIn encPairColoring)
    (hC : ComputableInPolyTime C encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun a => hasDiffPairColor (pc a) (C a) (c a)) encIn encBool := by
  polytime [hasDiffPairColor]

@[local fun_prop] private theorem computableInPolyTime_isNonCliqueOn {γ : Type}
    {encIn : γ ↪ List Bool} {pc : γ → PairColoring} {C : γ → List ℕ}
    (hpc : ComputableInPolyTime pc encIn encPairColoring)
    (hC : ComputableInPolyTime C encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => isNonCliqueOn (pc a) (C a)) encIn encBool := by
  polytime [isNonCliqueOn]

/-- `isDesignGoodCapped` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isDesignGoodCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap t₂ : γ → ℕ} {W xs : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (ht : ComputableInPolyTime t₂ encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => isDesignGoodCapped (v a) (d a) (cap a) (t₂ a) (W a) (xs a))
      encIn encBool := by
  polytime [isDesignGoodCapped]

/-- `goodListCapped` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_goodListCapped {γ : Type} {encIn : γ ↪ List Bool}
    {v d cap t₂ : γ → ℕ} {W : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (ht : ComputableInPolyTime t₂ encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => goodListCapped (v a) (d a) (cap a) (t₂ a) (W a))
      encIn encTupleTable := by
  polytime [goodListCapped]

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
