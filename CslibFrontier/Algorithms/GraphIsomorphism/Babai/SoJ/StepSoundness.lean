/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.BipStepSoundness

import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Full Semantic Faithfulness and Soundness of the Split-or-Johnson Step Engine

Proves end-to-end semantic soundness, liveness, invariant preservation, Johnson cell-carrier
disjointness, and strict lexicographic termination rank decrease for every single-node transition
of the polynomial-time Split-or-Johnson step engine (`StepPolyTime.sojStepFrame`; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`):

* `kind = 0` (**Uniprimitive root**, `sojAtStep_spec`, `sojRootStep_spec`): faithful to
  `Uniprimitive.soj` / `Uniprimitive.sojAt`, matching the `Nat.pair`-ordered selection of
  `(k.1, k.2)`, producing valid partition leaves when no large fiber exists, and spawning `kind = 1`
  bipartite frames satisfying `BipFrameInv`.
* `kind = 1` (**Bipartite Split-or-Johnson**, re-exported from `BipStepSoundness`): covers all
  five branches of `bipartiteSojStep` with Johnson cell-carrier disjointness and strict cell-count
  decrease.
* `kind = 2` (**Incremental base-case enumeration**, `baseEnumStep_spec`): strictly decreases
  `enumRest.length` while preserving the cell-index permutation invariant, emitting a valid
  rank-compressed neighborhood-code partition leaf upon completion.
* **Unified soundness theorem** (`SoJFrameInv`, `sojFrameRank`, `sojRootFrame_inv`,
  `sojStepFrame_sound`): any valid frame expands with `failed = false`, nonempty outputs, every
  leaf valid on `univ` (and Johnson cells disjoint from carrier), and every spawned child valid
  with strictly smaller lexicographic termination rank `sojFrameRank`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.SoJFrameInv`: unified soundness invariant across
  `kind = 0`, `kind = 1`, and `kind = 2` `SoJStackFrame` values.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.sojFrameRank`: well-founded lexicographic
  termination rank `(ℕ × ℕ × ℕ)` that strictly decreases on every spawned child frame.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.baseEnumStep_spec`, `sojAtStep_child_eq`,
  `sojAtStep_child_bInv`, `sojAtStep_spec`, `sojRootStep_spec`: exact faithfulness and soundness
  for base-case enumeration and uniprimitive root expansion.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.sojRootFrame_inv`, `sojStepFrame_sound`: unified
  root initialization and single-step soundness/termination theorem for `sojStepFrame`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Main.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Main.lean)
  and
  [StepProg.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJTree/StepProg.lean).
  Modified per Apache-2.0 Section 4(b): proved direct semantic faithfulness and soundness of the
  concrete `ComputableInPolyTime` step engine (`StepPolyTime.sojStepFrame`) against the foundational
  `ChoiceTree`, `Bipartite`, `DesignLemma`, and `Uniprimitive` theories, including Johnson
  cell-carrier disjointness, strict lexicographic termination rank decrease, and concrete
  executable `decide` witnesses.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. Incremental base-case enumeration (`baseEnumStep`) -/

private theorem erase_eq_filter_ne_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {j : α} (hj : j ∈ l) :
    l.erase j = l.filter fun k => decide (k ≠ j) := by
  induction l with
  | nil => exact absurd hj List.not_mem_nil
  | cons b bs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hb, hbs⟩
    by_cases hbj : b = j
    · subst hbj
      rw [List.erase_cons_head, List.filter_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (List.filter_eq_self.mpr fun k hk =>
        decide_eq_true (show k ≠ b from fun e => hb (e ▸ hk))).symm
    · rw [List.erase_cons_tail (by simp [hbj]), List.filter_cons, ite_eq_left (decide_eq_true hbj)]
      exact congrArg (b :: ·) (ih hbs (by
        rcases List.mem_cons.mp hj with rfl | h'
        · exact absurd rfl hbj
        · exact h'))

/-- Exact semantic faithfulness and invariant preservation for `baseEnumStep` (`kind = 2`). -/
theorem baseEnumStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {ep er : List ℕ}
    (hperm : (ep ++ er).Perm (List.range fr.cells.length)) :
    let out := baseEnumStep fr wraps ep er
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 2 ∧ ch.bip = fr ∧ ch.wraps = wraps ∧
        ch.enumRest.Nodup ∧ (ch.enumPrefix ++ ch.enumRest).Perm (List.range fr.cells.length) ∧
        ch.enumRest.length < er.length) := by
  have her_nd : er.Nodup := (List.nodup_append.mp (hperm.nodup_iff.mpr List.nodup_range)).2.1
  dsimp only [baseEnumStep]
  cases er with
  | nil =>
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun leaf hleaf => ?_, (fun _ h => nomatch h)⟩
    obtain rfl := List.mem_singleton.mp hleaf
    have hval : IsColoredPartition (setOf fr.deg fr.points) t
        (SoJPartData.toColoredPartitionAt fr.deg (nbrCodeRankPart fr ep)) := by
      rw [nbrCodeRankPart, SoJPartData.toColoredPartitionAt_ofColoring]
      refine isColoredPartition_ofColoring fun x hx =>
        (card_le_card fun y hy => ?_).trans (hinv.bInv.twin_le x hx)
      obtain ⟨hyV, hcol⟩ := mem_filter.mp hy
      have hedge := (nbrCodeRankPart_col_eq_iff fr ep y x).mp (by
        simpa [nbrCodeRankPart, SoJPartData.toColoredPartitionAt_ofColoring] using hcol)
      refine mem_bipTwinClass.mpr ⟨hyV, fun s hs => ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_famOf.mp hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      rw [← List.getD_eq_getElem _ _ hj, fr.toRel_cell hinv.cells_nodup y hj,
        fr.toRel_cell hinv.cells_nodup x hj]
      exact (hedge j (by simpa using hperm.symm.subset (List.mem_range.mpr hj))).symm
    exact ⟨by simp [applyWraps], hinv.wrap_valid (SoJLeaf.ofPart (nbrCodeRankPart fr ep)) hval⟩
  | cons a tl =>
    refine ⟨rfl, Or.inr (by simp), (fun _ h => nomatch h), fun ch hch => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hch
    refine ⟨rfl, rfl, rfl, her_nd.filter (fun k => decide (k ≠ j)), ?_,
      List.length_filter_lt_length_iff_exists.mpr ⟨j, hj, by simp⟩⟩
    dsimp only
    rw [List.append_assoc, List.singleton_append, ← erase_eq_filter_ne_of_nodup her_nd hj]
    exact ((List.Perm.refl ep).append (List.perm_cons_erase hj).symm).trans hperm

/-! ### 2. Uniprimitive root expansion (`sojAtStep`, `sojRootStep`) -/

private theorem sojAtStep_big_eq (C : PairColoring) (t : ℕ) (x : Fin C.numVerts) :
    let big := (List.range C.numVerts).filter fun y =>
      decide (t < ((List.range C.numVerts).filter fun z =>
        decide (C.getColor x.val z = C.getColor x.val y)).length)
    big.Nodup ∧ (∀ u ∈ big, u < C.numVerts) ∧
      setOf C.numVerts big =
        univ.filter fun y : Fin C.numVerts =>
          t < (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card := by
  have hcard (y : Fin C.numVerts) :
      ((List.range C.numVerts).filter fun z =>
        decide (C.getColor x.val z = C.getColor x.val y.val)).length =
      (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange C.numVerts).filter _)]
    congr 1
    ext z
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      mem_filter, mem_univ, Function.comp_apply]
    rfl
  refine ⟨List.nodup_range.filter _, fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1, ?_⟩
  ext y
  simp only [mem_setOf, List.mem_filter, List.mem_range, y.isLt, true_and, decide_eq_true_eq,
    mem_filter, mem_univ, hcard y]

private theorem sojAtStep_pairs_toFinset (C : PairColoring) (x : Fin C.numVerts) {big : List ℕ}
    (hBlt : ∀ u ∈ big, u < C.numVerts) :
    let bigCols := big.map fun z => C.getColor x.val z
    let pairs := big.flatMap fun z =>
      ((List.range C.numVerts).filter fun y =>
        !(decide (C.getColor x.val y ∈ bigCols)) && !(decide (C.getColor z y ∈ bigCols))).map
          fun y => (C.getColor x.val y, C.getColor z y)
    (pairs.map fun p => Nat.pair p.1 p.2).toFinset =
      ((setOf C.numVerts big ×ˢ univ).filter fun p =>
        C.toFun x p.2 ∉ (setOf C.numVerts big).image (C.toFun x) ∧
        C.toFun p.1 p.2 ∉ (setOf C.numVerts big).image (C.toFun x)).image
        fun p => Nat.pair (C.toFun x p.2) (C.toFun p.1 p.2) := by
  intro bigCols pairs
  have hbigCols (a : ℕ) : a ∈ bigCols ↔ a ∈ (setOf C.numVerts big).image (C.toFun x) := by
    simp only [bigCols, List.mem_map, mem_image, mem_setOf]
    exact ⟨fun ⟨u, hu', h⟩ => ⟨⟨u, hBlt u hu'⟩, hu', h⟩, fun ⟨u, hu', h⟩ => ⟨u.val, hu', h⟩⟩
  ext m
  simp only [List.mem_toFinset, List.mem_map, pairs, List.mem_flatMap, List.mem_filter,
    List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    mem_image, mem_filter, mem_product, mem_univ, and_true, Prod.exists, mem_setOf, hbigCols]
  exact ⟨fun ⟨a, b, ⟨z, hz, y, ⟨hy, h1, h2⟩, heq⟩, hm⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨z, hBlt z hz⟩, ⟨y, hy⟩, ⟨hz, h1, h2⟩, hm⟩,
    fun ⟨z, y, ⟨hz, h1, h2⟩, hm⟩ =>
      ⟨C.toFun x y, C.toFun z y, ⟨z.val, hz, y.val, ⟨y.isLt, h1, h2⟩, rfl⟩, hm⟩⟩

/-- Exact frame-decoding faithfulness of `sojAtStep` in the nonempty-`big`, nonempty-`pairs` case:
selects the exact `Nat.unpair (P.min' hP)` color pair of `Uniprimitive.sojAt` and constructs the
exact matching bipartite frame `(B, V₂, A)` and `extendOut` wrapper. -/
theorem sojAtStep_child_eq (C : PairColoring) (t cap : ℕ) (x : Fin C.numVerts)
    {B : Finset (Fin C.numVerts)}
    (hBdef : B = univ.filter fun y : Fin C.numVerts =>
      t < (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card)
    {P : Finset ℕ}
    (hPdef : P = ((B ×ˢ univ).filter fun p =>
      C.toFun x p.2 ∉ B.image (C.toFun x) ∧ C.toFun p.1 p.2 ∉ B.image (C.toFun x)).image
      fun p => Nat.pair (C.toFun x p.2) (C.toFun p.1 p.2))
    (hP : P.Nonempty) :
    let k := Nat.unpair (P.min' hP)
    ∃ (pts : List ℕ) (cells : List (List ℕ)) (adj : List Bool),
      let fr : BipSoJFrame := ⟨C.numVerts, t, cap, pts, cells, adj⟩
      let wraps : SoJWrapState :=
        ⟨[], true, pts, (List.range C.numVerts).map fun y => C.getColor x.val y⟩
      sojAtStep C t cap x.val = ⟨[], [⟨1, default, fr, wraps, [], []⟩], false⟩ ∧
      pts.Nodup ∧ (∀ u ∈ pts, u < C.numVerts) ∧ setOf C.numVerts pts = B ∧
      (cells.map (setOf C.numVerts)).Nodup ∧
      famOf C.numVerts cells =
        (univ.filter fun y : Fin C.numVerts => C.toFun x y = k.1).image
          (singleton : Fin C.numVerts → Finset (Fin C.numVerts)) ∧
      (∀ (z : Fin C.numVerts) {s}, s ∈ famOf C.numVerts cells →
        (fr.toRel z s = true ↔ ∃ y ∈ s, C.toFun z y = k.2)) := by
  subst hBdef hPdef
  set k := Nat.unpair (Finset.min' _ hP)
  obtain ⟨hBnd, hBlt, hBeq⟩ := sojAtStep_big_eq C t x
  let big := (List.range C.numVerts).filter fun y =>
    decide (t < ((List.range C.numVerts).filter fun z =>
      decide (C.getColor x.val z = C.getColor x.val y)).length)
  let bigCols := big.map fun z => C.getColor x.val z
  let pairs := big.flatMap fun z =>
    ((List.range C.numVerts).filter fun y =>
      !(decide (C.getColor x.val y ∈ bigCols)) && !(decide (C.getColor z y ∈ bigCols))).map
        fun y => (C.getColor x.val y, C.getColor z y)
  have hpairs_eq' : (pairs.map fun p => Nat.pair p.1 p.2).toFinset = _ :=
    (sojAtStep_pairs_toFinset C x hBlt).trans (by rw [hBeq])
  have hpairs_ne : pairs ≠ [] := fun hemp => hP.ne_empty (hpairs_eq' ▸ by simp [hemp])
  have hbig_ne : big ≠ [] := fun hemp => hpairs_ne (by simp [pairs, hemp])
  have hmin : minNatPairList pairs = k :=
    (minNatPairList_eq_unpair_min' (ls := pairs) (hpairs_eq'.symm ▸ hP)).trans
      (congrArg Nat.unpair (le_antisymm
        (Finset.min'_le _ _ ((Finset.ext_iff.mp hpairs_eq' _).mpr (Finset.min'_mem _ hP)))
        (Finset.min'_le _ _
          ((Finset.ext_iff.mp hpairs_eq' _).mp (Finset.min'_mem _ (hpairs_eq'.symm ▸ hP))))))
  let cells := ((List.range C.numVerts).filter fun y =>
    decide (C.getColor x.val y = k.1)).map fun y => [y]
  let adj := (List.range C.numVerts).flatMap fun z =>
    cells.map fun s => s.any fun y => decide (C.getColor z y = k.2)
  let fr : BipSoJFrame := ⟨C.numVerts, t, cap, big, cells, adj⟩
  have hcnd : (cells.map (setOf C.numVerts)).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map_on (fun u hu _ _ heq => ?_) (List.nodup_range.filter _)
    dsimp only [Function.comp_apply] at heq
    exact List.mem_singleton.mp (mem_setOf.mp (heq ▸ mem_setOf.mpr
      (show (⟨u, List.mem_range.mp (List.mem_filter.mp hu).1⟩ : Fin C.numVerts).val ∈ [u] by simp)))
  refine ⟨big, cells, adj, ?_, hBnd, hBlt, hBeq, hcnd, ?_, fun z s hs => ?_⟩
  · dsimp only [sojAtStep, pairs, bigCols, big, cells, adj, fr] at hmin ⊢
    rw [List.isEmpty_eq_false_iff.mpr hbig_ne, List.isEmpty_eq_false_iff.mpr hpairs_ne]
    simp only [Bool.false_eq_true, ↓reduceIte, hmin]
  · ext s
    simp only [mem_famOf, cells, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, mem_image, mem_filter, mem_univ, true_and]
    have hsng (y : Fin C.numVerts) : setOf C.numVerts [y.val] = {y} :=
      Finset.ext fun _ => by simp [mem_setOf, Fin.ext_iff]
    exact ⟨fun ⟨_, ⟨y, ⟨hy, hcy⟩, rfl⟩, hs⟩ => ⟨⟨y, hy⟩, hcy, (hsng ⟨y, hy⟩).symm.trans hs⟩,
      fun ⟨y, hcy, hs⟩ => ⟨[y.val], ⟨y.val, ⟨y.isLt, hcy⟩, rfl⟩, (hsng y).trans hs⟩⟩
  · obtain ⟨_, hc', rfl⟩ := mem_famOf.mp hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    rw [← List.getD_eq_getElem _ _ hj, fr.toRel_cell hcnd z hj]
    change adj.getD (z.val * cells.length + j) false = true ↔ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_flatMap_mul_add (List.range C.numVerts) _
      cells.length (fun _ _ => List.length_map _) (by simp) hj, List.getElem_range,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    obtain ⟨y, hyf, hcy⟩ := List.mem_map.mp (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj, ← hcy]
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_singleton, exists_eq_left, mem_setOf]
    exact ⟨fun h => ⟨⟨y, List.mem_range.mp (List.mem_filter.mp hyf).1⟩, rfl, h⟩,
      fun ⟨_, hw, h⟩ => hw ▸ h⟩

private theorem row_getD_eq (C : PairColoring) (x w : Fin C.numVerts) :
    ((List.range C.numVerts).map fun u => C.getColor x.val u).getD w.val 0 = C.toFun x w := by
  rw [List.getD_eq_getElem _ _ (by simp [w.isLt]), List.getElem_map, List.getElem_range]
  rfl

/-- Soundness of the bipartite child frame spawned by `sojAtStep` when `big` is nonempty under
uniprimitivity and `C.numVerts ≤ 2 * t + 1`. -/
theorem sojAtStep_child_bInv {C : PairColoring} {t cap : ℕ}
    (hc : IsCoherent2 C.toFun) (hu : IsUniprimitive univ C.toFun)
    (ht : C.numVerts ≤ 2 * t + 1) (hcap : 64 * t ^ 12 ≤ cap) (x : Fin C.numVerts)
    {z₀ : Fin C.numVerts}
    (hz₀ : t < (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x z₀).card) :
    ∃ ch : SoJStackFrame,
      sojAtStep C t cap x.val = ⟨[], [ch], false⟩ ∧
      ch.kind = 1 ∧ ch.bip.deg = C.numVerts ∧ BipFrameInv t ch.bip ch.wraps := by
  let B : Finset (Fin C.numVerts) := univ.filter fun y =>
    t < (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card
  obtain ⟨hP, hBInv, hDisj, hcol⟩ := sojAt_root_bInv hc hu (by simpa using ht) x hz₀
  obtain ⟨pts, cells, adj, hsoj, hpnd, hplt, hBeq, hcnd, hfam, hrel⟩ :=
    sojAtStep_child_eq C t cap x (B := B) rfl rfl hP
  let fr : BipSoJFrame := ⟨C.numVerts, t, cap, pts, cells, adj⟩
  refine ⟨⟨1, default, fr,
      ⟨[], true, pts, (List.range C.numVerts).map fun y => C.getColor x.val y⟩, [], []⟩,
    hsoj, rfl, rfl, rfl, hcap, hpnd, hplt, hcnd,
    fun s hs => hBeq.symm ▸ hDisj s (hfam ▸ hs),
    ⟨fun s hs => hBInv.cells_ne s (hfam ▸ hs),
      fun s hs s' hs' hne => hBInv.cells_disj s (hfam ▸ hs) s' (hfam ▸ hs') hne,
      hfam.symm ▸ hBInv.v_le, hBeq.symm ▸ hBInv.v₁_le, fun z hz => ?_⟩,
    WrapValid.root_extend fun y hy => by
      rw [hBeq] at hy
      simpa only [row_getD_eq] using hcol y hy⟩
  dsimp only at z hz ⊢
  refine le_trans (le_of_eq (congrArg card (Finset.ext fun w => ?_)))
    (hBInv.twin_le z (by change z ∈ B; rwa [← hBeq]))
  rw [hBeq, hfam]
  simp only [mem_bipTwinClass]
  refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
  rw [Bool.eq_iff_iff, hrel z (hfam.symm ▸ hs), hrel w (hfam.symm ▸ hs), Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rfl

/-- Complete semantic faithfulness and soundness for `sojAtStep` under uniprimitivity and
`C.numVerts ≤ 2 * t + 1`. -/
theorem sojAtStep_spec {C : PairColoring} {t cap : ℕ}
    (hc : IsCoherent2 C.toFun) (hu : IsUniprimitive univ C.toFun)
    (ht : C.numVerts ≤ 2 * t + 1) (hcap : 64 * t ^ 12 ≤ cap) (x : Fin C.numVerts) :
    let out := sojAtStep C t cap x.val
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin C.numVerts)) t (some (leaf.toSplitJohnsonOutAt C.numVerts))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = C.numVerts ∧
        BipFrameInv t ch.bip ch.wraps) := by
  dsimp only
  by_cases hno : ∀ y : Fin C.numVerts,
      (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card ≤ t
  · rw [sojAtStep_no_big_eq C t cap x hno]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun leaf hleaf => ?_, (fun _ h => nomatch h)⟩
    obtain rfl := List.mem_singleton.mp hleaf
    refine ⟨rfl, ?_⟩
    change IsColoredPartition univ t (SoJPartData.toColoredPartitionAt C.numVerts _)
    rw [SoJPartData.toColoredPartitionAt_ofColoring]
    have hdom : setOf C.numVerts (List.range C.numVerts) = univ :=
      Finset.ext fun u => by simp [mem_setOf, u.isLt]
    rw [hdom]
    refine isColoredPartition_ofColoring fun y _ => ?_
    simpa only [row_getD_eq] using hno y
  · push Not at hno
    obtain ⟨z₀, hz₀⟩ := hno
    obtain ⟨ch, hsoj, hk, hdeg, hinv⟩ := sojAtStep_child_bInv hc hu ht hcap x hz₀
    rw [hsoj]
    refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch' hch => ?_⟩
    obtain rfl := List.mem_singleton.mp hch
    exact ⟨hk, hdeg, hinv⟩

/-- Complete semantic faithfulness and soundness for `sojRootStep` (`Uniprimitive.soj`). -/
theorem sojRootStep_spec {C : PairColoring} {t cap : ℕ}
    (hc : IsCoherent2 C.toFun) (hu : IsUniprimitive univ C.toFun)
    (ht : C.numVerts ≤ 2 * t + 1) (hcap : 64 * t ^ 12 ≤ cap) :
    let out := sojRootStep C t cap
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin C.numVerts)) t (some (leaf.toSplitJohnsonOutAt C.numVerts))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = C.numVerts ∧
        BipFrameInv t ch.bip ch.wraps) := by
  have h3 : 3 ≤ C.numVerts := by
    simpa only [card_univ, Fintype.card_fin] using hu.three_le_card hc.isCoh2On_univ
  have hne : (List.range C.numVerts).map (sojAtStep C t cap) ≠ [] := by
    simp
    omega
  have hspec (u : ℕ) (hu' : u ∈ List.range C.numVerts) :=
    sojAtStep_spec hc hu ht hcap ⟨u, List.mem_range.mp hu'⟩
  refine ⟨(mergeStepOuts_failed_eq_false_iff _).mpr ⟨hne, fun o ho => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ho
    exact (hspec u hu').1
  · have h0 : 0 ∈ List.range C.numVerts := List.mem_range.mpr (by omega)
    rcases (hspec 0 h0).2.1 with hl | hc'
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hl
      exact Or.inl (List.ne_nil_of_mem (mem_mergeStepOuts_leaves.mpr
        ⟨sojAtStep C t cap 0, List.mem_map_of_mem h0, hl⟩))
    · obtain ⟨c, hc'⟩ := List.exists_mem_of_ne_nil _ hc'
      exact Or.inr (List.ne_nil_of_mem (mem_mergeStepOuts_children.mpr
        ⟨sojAtStep C t cap 0, List.mem_map_of_mem h0, hc'⟩))
  · intro leaf hleaf
    obtain ⟨o, ho, hl⟩ := mem_mergeStepOuts_leaves.mp hleaf
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ho
    exact (hspec u hu').2.2.1 leaf hl
  · intro ch hch
    obtain ⟨o, ho, hc'⟩ := mem_mergeStepOuts_children.mp hch
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ho
    exact (hspec u hu').2.2.2 ch hc'

/-! ### 3. Unified frame invariant, termination rank, and step soundness -/

/-- Unified soundness invariant for any `SoJStackFrame` on `Fin m` with threshold `t`. -/
@[expose] def SoJFrameInv (m t : ℕ) (f : SoJStackFrame) : Prop :=
  if f.kind = 0 then
    f.rootColoring.numVerts = m ∧ f.bip.threshold = t ∧ 64 * t ^ 12 ≤ f.bip.tupleCap ∧
      IsCoherent2 f.rootColoring.toFun ∧ IsUniprimitive univ f.rootColoring.toFun ∧ m ≤ 2 * t + 1
  else if f.kind = 1 then
    f.bip.deg = m ∧ BipFrameInv t f.bip f.wraps
  else if f.kind = 2 then
    f.bip.deg = m ∧ BipFrameInv t f.bip f.wraps ∧
      f.enumRest.Nodup ∧ (f.enumPrefix ++ f.enumRest).Perm (List.range f.bip.cells.length)
  else False

/-- Lexicographic termination rank for `SoJStackFrame`: strictly decreases under
`Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))` on every child frame spawned by `sojStepFrame`. -/
@[expose] def sojFrameRank (f : SoJStackFrame) : ℕ × ℕ × ℕ :=
  if f.kind = 0 then (2, 0, 0)
  else if f.kind = 1 then (1, f.bip.cells.length, 0)
  else (0, 0, f.enumRest.length)

/-- Initializing `sojRootFrame C t cap` on a uniprimitive coherent configuration `C` with
`C.numVerts ≤ 2 * t + 1` and `64 * t ^ 12 ≤ cap` satisfies `SoJFrameInv`. -/
theorem sojRootFrame_inv {C : PairColoring} {t cap : ℕ}
    (hc : IsCoherent2 C.toFun) (hu : IsUniprimitive univ C.toFun)
    (ht : C.numVerts ≤ 2 * t + 1) (hcap : 64 * t ^ 12 ≤ cap) :
    SoJFrameInv C.numVerts t (sojRootFrame C t cap) := by
  simp only [SoJFrameInv, sojRootFrame, ↓reduceIte, true_and]
  exact ⟨hcap, hc, hu, ht⟩

/-- **Main step-soundness theorem**: every valid `SoJStackFrame` expands via `sojStepFrame` with
`failed = false`, nonempty outputs, every leaf valid on `univ : Finset (Fin m)` (with Johnson
cells disjoint from carrier), and every child frame satisfying `SoJFrameInv m t` with strictly
smaller well-founded lexicographic termination rank `sojFrameRank`. -/
theorem sojStepFrame_sound {m t : ℕ} {f : SoJStackFrame} (hf : SoJFrameInv m t f) :
    let out := sojStepFrame f
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin m)) t (some (leaf.toSplitJohnsonOutAt m)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt m).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt m).carrier)) ∧
      (∀ ch ∈ out.children,
        SoJFrameInv m t ch ∧
          Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (sojFrameRank ch) (sojFrameRank f)) := by
  dsimp only [sojStepFrame]
  by_cases h0 : f.kind = 0
  · simp only [SoJFrameInv, h0, ↓reduceIte] at hf
    obtain ⟨hnm, hth, hcap, hc, hu, hmt⟩ := hf
    subst hnm hth
    rw [ite_eq_left (decide_eq_true h0)]
    obtain ⟨hfl, hne, hlv, hch⟩ := sojRootStep_spec hc hu hmt hcap
    refine ⟨hfl, hne, fun leaf hleaf =>
        let h := hlv leaf hleaf; ⟨h.2, fun hj => by simp [hj] at h⟩,
      fun ch hch' => ?_⟩
    obtain ⟨hk, hdeg, hinv⟩ := hch ch hch'
    exact ⟨by simp [SoJFrameInv, hk, hdeg, hinv], by
      simp only [sojFrameRank, hk, h0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      exact Prod.Lex.left _ _ (by decide)⟩
  · by_cases h1 : f.kind = 1
    · simp only [SoJFrameInv, h1, ↓reduceIte] at hf
      obtain ⟨hdeg, hinv⟩ := hf
      subst hdeg
      rw [ite_eq_right (by simp [h0]), ite_eq_left (decide_eq_true h1)]
      obtain ⟨hfl, hne, hlv, hch⟩ := bipartiteSojStep_spec hinv
      refine ⟨hfl, hne, hlv, fun ch hch' => ?_⟩
      rcases hch ch hch' with ⟨hk, hd, hi, hlt⟩ | ⟨hk, hbip, hwr, hnd, hpm⟩
      · exact ⟨by simp [SoJFrameInv, hk, hd, hi], by
          simp only [sojFrameRank, hk, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
          exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)⟩
      · exact ⟨by simp [SoJFrameInv, hk, hbip, hwr, hinv, hnd, hpm], by
          simp only [sojFrameRank, hk, h1, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide]
          exact Prod.Lex.left _ _ (by decide)⟩
    · by_cases h2 : f.kind = 2
      · simp only [SoJFrameInv, h2, ↓reduceIte] at hf
        obtain ⟨hdeg, hinv, _, hpm⟩ := hf
        subst hdeg
        rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1])]
        obtain ⟨hfl, hne, hlv, hch⟩ := baseEnumStep_spec hinv hpm
        refine ⟨hfl, hne, fun leaf hleaf =>
            let h := hlv leaf hleaf; ⟨h.2, fun hj => by simp [hj] at h⟩,
          fun ch hch' => ?_⟩
        obtain ⟨hk, hbip, hwr, hnd', hpm', hlt⟩ := hch ch hch'
        exact ⟨by simp [SoJFrameInv, hk, hbip, hwr, hinv, hnd', hpm'], by
          simp only [sojFrameRank, hk, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide]
          exact Prod.Lex.right _ (Prod.Lex.right _ hlt)⟩
      · simp [SoJFrameInv, h0, h1, h2] at hf

/-! ### 4. Concrete small-instance witnesses -/

/-- Concrete `C_5` witness at the sharp threshold `t = 2`: `sojRootStep` finishes immediately in
one step with `5` partition leaves, `0` child frames, and `failed = false`. -/
private example :
    let c5 : PairColoring := PairColoring.ofFn fun (x y : Fin 5) =>
      min (y - x).val (x - y).val
    let out := sojStepFrame (sojRootFrame c5 2 32)
    out.failed = false ∧ out.leaves.length = 5 ∧ out.children = [] ∧
      out.leaves.all fun l => !l.isJohnson := by
  decide

/-- Concrete `J(5, 2)` uniprimitive root witness (10 vertices, `t = 5`): `sojRootStep` spawns 10
bipartite `kind = 1` child frames (`6` distance-1 points vs `3` distance-2 cells), and expanding
the first child via `sojStepFrame` emits the wrapped twin-partition leaf (`failed = false`). -/
private example :
    let j52Verts : List (List ℕ) :=
      [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]
    let cJ : PairColoring := ⟨10, (List.range 10).flatMap fun i => (List.range 10).map fun j =>
      let a := j52Verts.getD i []
      let b := j52Verts.getD j []
      (a.filter fun x => !(decide (x ∈ b))).length⟩
    let rootOut := sojStepFrame (sojRootFrame cJ 5 64)
    let child0 := rootOut.children.headD default
    let step1 := sojStepFrame child0
    let leaf0 := step1.leaves.headD default
    rootOut.failed = false ∧ rootOut.children.length = 10 ∧ child0.kind = 1 ∧
      child0.bip.points.length = 6 ∧ child0.bip.cells.length = 3 ∧
      step1.failed = false ∧ step1.leaves.length = 1 ∧ !leaf0.isJohnson := by
  decide

/-- Concrete `kind = 1` bipartite `J(5, 2)` Johnson-leaf witness (10 twin-free 2-subsets incident
to 5 singleton cells, `t = 5`): `sojStepFrame` detects `10 = Nat.choose 5 2` via `chooseEqD` and
immediately emits a trimmed Johnson-scheme leaf (`subsetSize = 2`, `5` cells, `10` points). -/
private example :
    let pairs : List (List ℕ) :=
      [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]
    let adj : List Bool := (List.range 15).flatMap fun x =>
      (List.range 5).map fun j => decide (j ∈ pairs.getD x [])
    let bip : BipSoJFrame := ⟨15, 5, 64, List.range 10, [[10], [11], [12], [13], [14]], adj⟩
    let out := sojStepFrame ⟨1, default, bip, ⟨[], false, [], []⟩, [], []⟩
    let leaf0 := out.leaves.headD default
    out.failed = false ∧ out.children = [] ∧ out.leaves.length = 1 ∧
      leaf0.isJohnson = true ∧ leaf0.johnson.subsetSize = 2 ∧
      leaf0.johnson.cells.length = 5 ∧ leaf0.johnson.carrier.length = 10 := by
  decide

/-- Concrete incremental `kind = 2` base-enumeration witness on 2 cells: step 1 spawns 2 child
frames, step 2 spawns 1 child frame each, and step 3 emits a canonical rank-compressed partition
leaf. -/
private example :
    let bip : BipSoJFrame := ⟨3, 2, 16, [0, 1, 2], [[0], [1]],
      [true, false, false, true, true, true]⟩
    let f0 : SoJStackFrame := ⟨2, default, bip, ⟨[], false, [], []⟩, [], [0, 1]⟩
    let o1 := sojStepFrame f0
    let o2 := sojStepFrame (o1.children.headD default)
    let o3 := sojStepFrame (o2.children.headD default)
    o1.children.length = 2 ∧ o1.leaves = [] ∧
      o2.children.length = 1 ∧ o2.leaves = [] ∧
      o3.children = [] ∧ o3.leaves.length = 1 ∧ o3.failed = false := by
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
