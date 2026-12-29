/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.BipOpsPolyTime

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.DesignPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Coherent Split-or-Johnson Step and Soundness

Native `Turing.MultiTapeTM` `ComputableInPolyTime` implementation and complete semantic soundness
proof for Babai's Coherent Split-or-Johnson expansion step (Helfgott-Bajpai-Dona, Proposition 5.8,
incorporating Babai's January 2017 UPCC fix; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`), bridged directly to
`Cslib.Combinatorics.SplitOrJohnson.coherent_split_or_johnson` and reusing
`DesignPolyTime.colorCompList`.

Also provides the shared step-output merge helper (`mergeStepOuts`), wrapper-stack invariant
(`WrapValid`), and bipartite frame invariant (`BipFrameInv`) used by `StepPolyTime.lean` and
`StepSoundness.lean`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.mergeStepOuts`: merges branch outputs, setting
  `failed = true` iff the branch list is empty or any branch failed.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.WrapValid`, `BipFrameInv`: wrapper-stack and
  bipartite frame soundness invariants.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.cohSojStep`: single-node Coherent Split-or-Johnson
  expansion.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.mergeStepOuts_failed_eq_false_iff`,
  `mem_mergeStepOuts_leaves`, `mem_mergeStepOuts_children`, `mergeStepOuts_map_ok`: exact behavior
  and invariant preservation of `mergeStepOuts`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.WrapValid.cons_piece`, `WrapValid.root_extend`,
  `BipFrameInv.wrapValid_restrict`: soundness preservation for dropped-piece and root-extension
  wrappers.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.cohSojStep_spec`: complete semantic faithfulness
  and soundness of `cohSojStep` under `CohHyp` (never fails, nonempty, valid wrapped partition
  leaves, and `kind = 1` bipartite children preserving `BipFrameInv` while shrinking `cells.length`
  to at most two thirds).
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_mergeStepOuts`,
  `computableInPolyTime_cohSojStep`: native `Turing.MultiTapeTM.ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Coherent.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJProg/Coherent.lean).
  Modified per Apache-2.0 Section 4(b): replaced the `Array`/PHOAS cost-language implementation
  with native `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over framed `enc_structure`
  records, canonicalized Case 2b component lists for duplicate-free decoding across the `module`
  boundary, reused `DesignPolyTime.colorCompList`, and added the full `cohSojStep_spec` semantic
  soundness proof via `Coherent.coherent_split_or_johnson_cases`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7 and the January 2017 UPCC fix.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Proposition 5.8).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. Step-output merging and frame invariants -/

/-- Merge a list of `SoJStepOut` values into one combined `SoJStepOut`. Sets `failed = true` iff
`outs` is empty (violating `ChoiceTree.Live`) or some branch failed (violating
`ChoiceTree.AllLeaves (· ≠ none)`). -/
@[expose] def mergeStepOuts (outs : List SoJStepOut) : SoJStepOut :=
  ⟨outs.flatMap SoJStepOut.leaves, outs.flatMap SoJStepOut.children,
    outs.isEmpty || outs.any SoJStepOut.failed⟩

/-- `mergeStepOuts` succeeds (`failed = false`) iff `outs` is nonempty and every branch succeeds. -/
@[simp, scoped grind =] theorem mergeStepOuts_failed_eq_false_iff (outs : List SoJStepOut) :
    (mergeStepOuts outs).failed = false ↔ outs ≠ [] ∧ ∀ o ∈ outs, o.failed = false := by
  simp only [mergeStepOuts, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff,
    List.any_eq_false, Bool.not_eq_true]

/-- Membership in `(mergeStepOuts outs).leaves`. -/
@[simp, scoped grind =] theorem mem_mergeStepOuts_leaves {outs : List SoJStepOut} {l : SoJLeaf} :
    l ∈ (mergeStepOuts outs).leaves ↔ ∃ o ∈ outs, l ∈ o.leaves := by
  simp [mergeStepOuts]

/-- Membership in `(mergeStepOuts outs).children`. -/
@[simp, scoped grind =] theorem mem_mergeStepOuts_children {outs : List SoJStepOut}
    {c : SoJStackFrame} :
    c ∈ (mergeStepOuts outs).children ↔ ∃ o ∈ outs, c ∈ o.children := by
  simp [mergeStepOuts]

/-- Merging a nonempty list of valid branch outputs preserves non-failure, non-emptiness, and
arbitrary leaf/child invariants. -/
theorem mergeStepOuts_map_ok {α : Type*} {PL : SoJLeaf → Prop} {PC : SoJStackFrame → Prop}
    {l : List α} (hl : l ≠ []) {f : α → SoJStepOut}
    (hf : ∀ a ∈ l, (f a).failed = false ∧ ((f a).leaves ≠ [] ∨ (f a).children ≠ []) ∧
      (∀ leaf ∈ (f a).leaves, PL leaf) ∧ (∀ ch ∈ (f a).children, PC ch)) :
    let out := mergeStepOuts (l.map f)
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, PL leaf) ∧ (∀ ch ∈ out.children, PC ch) := by
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil l hl
  refine ⟨(mergeStepOuts_failed_eq_false_iff _).mpr ⟨by simp [hl], fun o ho =>
      let ⟨a, ha, e⟩ := List.mem_map.mp ho
      e ▸ (hf a ha).1⟩, ?_,
    fun leaf hleaf => let ⟨o, ho, hl'⟩ := mem_mergeStepOuts_leaves.mp hleaf
      let ⟨a, ha, e⟩ := List.mem_map.mp ho
      (hf a ha).2.2.1 leaf (e ▸ hl'),
    fun ch hch => let ⟨o, ho, hc'⟩ := mem_mergeStepOuts_children.mp hch
      let ⟨a, ha, e⟩ := List.mem_map.mp ho
      (hf a ha).2.2.2 ch (e ▸ hc')⟩
  rcases (hf a₀ ha₀).2.1 with h1 | h2
  · obtain ⟨leaf, hleaf⟩ := List.exists_mem_of_ne_nil _ h1
    exact Or.inl (List.ne_nil_of_mem (mem_mergeStepOuts_leaves.mpr
      ⟨f a₀, List.mem_map_of_mem ha₀, hleaf⟩))
  · obtain ⟨ch, hch⟩ := List.exists_mem_of_ne_nil _ h2
    exact Or.inr (List.ne_nil_of_mem (mem_mergeStepOuts_children.mpr
      ⟨f a₀, List.mem_map_of_mem ha₀, hch⟩))

/-- Soundness invariant for a wrapper stack `w`: maps every valid leaf on `V₁` to a valid leaf on
`univ : Finset (Fin m)`. -/
@[expose] def WrapValid (m t : ℕ) (V₁ : Finset (Fin m)) (w : SoJWrapState) : Prop :=
  ∀ leaf : SoJLeaf,
    ValidOut V₁ t (some (leaf.toSplitJohnsonOutAt m)) →
    ValidOut (univ : Finset (Fin m)) t (some ((applyWraps m w leaf).toSplitJohnsonOutAt m))

/-- Prepending a dropped piece `D` with `setOf m D = V₁ \ V₁'` and `(V₁ \ V₁').card ≤ t` preserves
`WrapValid`. -/
theorem WrapValid.cons_piece {m t : ℕ} {V₁ V₁' : Finset (Fin m)} {w : SoJWrapState}
    (hw : WrapValid m t V₁ w) (hsub : V₁' ⊆ V₁) (hcard : (V₁ \ V₁').card ≤ t)
    {D : List ℕ} (hD : setOf m D = V₁ \ V₁') :
    WrapValid m t V₁' { w with pieces := D :: w.pieces } := by
  intro leaf hleaf
  have h1 : ValidOut V₁ t (addPieceOut (setOf m D) (some (leaf.toSplitJohnsonOutAt m))) := by
    rw [hD]
    simpa only [sdiff_union_of_subset hsub] using validOut_addPieceOut hleaf sdiff_disjoint hcard
  have hstep : some ((applyWraps m { w with pieces := D :: w.pieces } leaf).toSplitJohnsonOutAt m) =
      some ((applyWraps m w (if leaf.isJohnson then leaf
        else SoJLeaf.ofPart (SoJPartData.addPiece m D leaf.part))).toSplitJohnsonOutAt m) := by
    rw [toSplitJohnsonOutAt_applyWraps, toSplitJohnsonOutAt_applyWraps]
    cases hj : leaf.isJohnson <;>
      simp [List.foldl_cons, SoJLeaf.toSplitJohnsonOutAt, hj,
        SoJPartData.toColoredPartitionAt_addPiece]
  rw [hstep]
  refine hw _ ?_
  cases hj : leaf.isJohnson
  · simpa [SoJLeaf.toSplitJohnsonOutAt, hj, SoJPartData.toColoredPartitionAt_addPiece] using h1
  · simpa [SoJLeaf.toSplitJohnsonOutAt, hj] using h1

/-- Root extension wrapper from `sojAtStep` satisfies `WrapValid`. -/
theorem WrapValid.root_extend {m t : ℕ} {keep fallback : List ℕ}
    (hcol : ∀ y : Fin m, y ∉ setOf m keep →
      (univ.filter fun z : Fin m => fallback.getD z.val 0 = fallback.getD y.val 0).card ≤ t) :
    WrapValid m t (setOf m keep) ⟨[], true, keep, fallback⟩ := by
  intro leaf hleaf
  rw [toSplitJohnsonOutAt_applyWraps]
  have hcol' : ∀ y : Fin m, y ∉ setOf m keep →
      (univ.filter fun z : Fin m =>
        z ∉ setOf m keep ∧ fallback.getD z.val 0 = fallback.getD y.val 0).card ≤ t := fun y hy =>
    (card_le_card fun z hz =>
      mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.2⟩).trans (hcol y hy)
  simpa using extendOut_valid hcol' hleaf

/-- Representation and mathematical invariant for a `kind = 1` bipartite `SoJStackFrame`. -/
structure BipFrameInv (t : ℕ) (fr : BipSoJFrame) (w : SoJWrapState) : Prop where
  /-- Threshold matches `t`. -/
  threshold_eq : fr.threshold = t
  /-- Tuple cap suffices for untruncated `d`-ary WL under `BInv`. -/
  cap_ge : 64 * t ^ 12 ≤ fr.tupleCap
  /-- Left vertex list is duplicate-free. -/
  points_nodup : fr.points.Nodup
  /-- Left vertices lie in `[0, fr.deg)`. -/
  points_lt : ∀ u ∈ fr.points, u < fr.deg
  /-- Right cell list decodes without duplicates. -/
  cells_nodup : (fr.cells.map (setOf fr.deg)).Nodup
  /-- Every right cell is disjoint from the left vertex set (preserves Johnson disjointness). -/
  cells_disj_points : ∀ s ∈ famOf fr.deg fr.cells, Disjoint s (setOf fr.deg fr.points)
  /-- Abstract Bipartite Split-or-Johnson recursion invariant `BInv`. -/
  bInv : BInv t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel
  /-- Wrapper stack maps valid leaves on `setOf fr.deg fr.points` to valid leaves on `univ`. -/
  wrap_valid : WrapValid fr.deg t (setOf fr.deg fr.points) w

/-- Restricting `BipFrameInv` to a subset `pts` of size `> t` preserves `WrapValid` after
prepending the complement piece `fr.points \ pts`. -/
theorem BipFrameInv.wrapValid_restrict {t : ℕ} {fr : BipSoJFrame} {w : SoJWrapState}
    (hinv : BipFrameInv t fr w) {pts : List ℕ} (hnd : pts.Nodup) (hlt : ∀ u ∈ pts, u < fr.deg)
    (hsub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hcard : t < pts.length) :
    WrapValid fr.deg t (setOf fr.deg pts)
      { w with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: w.pieces } :=
  hinv.wrap_valid.cons_piece hsub
    (by rw [card_sdiff_of_subset hsub, card_setOf_of_nodup hnd hlt]
        have := hinv.bInv.v₁_le
        omega)
    (D := fr.points.filter fun u => !(decide (u ∈ pts))) (by ext x; simp [mem_setOf])

/-! ### 2. Coherent Split-or-Johnson expansion step -/

private def offColsList (C : PairColoring) (S : List ℕ) : List ℕ :=
  S.flatMap fun u => (S.filter fun v => decide (v ≠ u)).map fun v => C.getColor u v

private def disconnList (C : PairColoring) (S : List ℕ) : List ℕ :=
  (offColsList C S).filter fun r =>
    S.any fun x => S.any fun y => !(decide (y ∈ colorCompList C S r x))

private def crossColsList (C : PairColoring) (C₁ C₂ : List ℕ) : List ℕ :=
  C₁.flatMap fun x => C₂.map fun y => C.getColor x y

private def cohTwinOK (C : PairColoring) (C₁ B : List ℕ) (g : ℕ) : Bool :=
  C₁.all fun x =>
    decide (2 * (C₁.filter fun x' =>
      B.all fun y => decide (C.getColor x y = g) == decide (C.getColor x' y = g)).length ≤
        C₁.length)

private def cohBipOutcome (fr : BipSoJFrame) (wraps : SoJWrapState) (pts C₁ : List ℕ)
    (cQ : PairColoring) (W₁ : List ℕ) (W₂ : List (List ℕ)) (g : ℕ) : SoJStepOut :=
  let np := pts.length
  let w1Pts := W₁.map fun idx => pts.getD idx 0
  let drop₁ := fr.points.filter fun u => !(decide (u ∈ pts))
  let drop₂ := pts.filter fun u => !(decide (u ∈ C₁))
  let drop₃ := C₁.filter fun u => !(decide (u ∈ w1Pts))
  let w' : SoJWrapState := { wraps with pieces := drop₃ :: drop₂ :: drop₁ :: wraps.pieces }
  if decide (w1Pts.length ≤ fr.threshold) then
    let leaf := SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg w1Pts (List.replicate fr.deg 0))
    ⟨[applyWraps fr.deg w' leaf], [], false⟩
  else
    let newCells := W₂.map fun blk => blk.flatMap fun idx => fr.cells.getD (idx - np) []
    if decide (3 * newCells.length ≤ 2 * fr.cells.length) then
      let newAdj := (List.range fr.deg).flatMap fun x =>
        (W₂.map fun blk =>
          if decide (x ∈ pts) then blk.any fun y => decide (cQ.getColor (pts.idxOf x) y = g)
          else false)
      let child : SoJStackFrame :=
        ⟨1, default, ⟨fr.deg, fr.threshold, fr.tupleCap, w1Pts, newCells, newAdj⟩, w', [], []⟩
      ⟨[], [child], false⟩
    else ⟨[], [], true⟩

private def cohPartOutcome (fr : BipSoJFrame) (wPart : SoJWrapState) (pts : List ℕ)
    (col : List ℕ) (blkIdx : List (List ℕ)) : SoJStepOut :=
  let p : SoJPartData := ⟨fr.deg,
    (List.range fr.deg).map fun x => if decide (x ∈ pts) then col.getD (pts.idxOf x) 0 else 0,
    (List.range fr.deg).map fun x =>
      if decide (x ∈ pts) then (blkIdx.getD (pts.idxOf x) []).map fun k => pts.getD k 0 else []⟩
  ⟨[applyWraps fr.deg wPart (SoJLeaf.ofPart p)], [], false⟩

/-- Coherent Split-or-Johnson single-node expansion (`Coherent.cohSoj` + `Bipartite.cohCont`),
reusing `DesignPolyTime.colorCompList`. -/
def cohSojStep (fr : BipSoJFrame) (wraps : SoJWrapState) (pts : List ℕ)
    (cQ : PairColoring) (C₁Idx C₂Idx : List ℕ) : SoJStepOut :=
  let C₁ := C₁Idx.map fun idx => pts.getD idx 0
  let drop₁ := fr.points.filter fun u => !(decide (u ∈ pts))
  let drop₂ := pts.filter fun u => !(decide (u ∈ C₁))
  let wPart : SoJWrapState := { wraps with pieces := drop₂ :: drop₁ :: wraps.pieces }
  let disc1 := disconnList cQ C₁Idx
  if !disc1.isEmpty then
    let red := minNatList disc1
    cohPartOutcome fr wPart pts (List.replicate cQ.numVerts 0)
      ((List.range cQ.numVerts).map fun idx => colorCompList cQ C₁Idx red idx)
  else
    let disc2 := disconnList cQ C₂Idx
    if !disc2.isEmpty then
      let red := minNatList disc2
      let bigImp := (crossColsList cQ C₁Idx C₂Idx).filter fun k =>
        C₂Idx.any fun w =>
          decide (C₁Idx.length < 2 * (C₁Idx.filter fun x => decide (cQ.getColor x w = k)).length)
      if !bigImp.isEmpty then
        let violet := minNatList bigImp
        let goodOpts := C₂Idx.filter fun y =>
          cohTwinOK cQ C₁Idx (colorCompList cQ C₂Idx red y) violet
        if !goodOpts.isEmpty then
          mergeStepOuts (goodOpts.map fun y =>
            cohBipOutcome fr wraps pts C₁ cQ C₁Idx
              ((colorCompList cQ C₂Idx red y).map fun z => [z]) violet)
        else
          let others := (crossColsList cQ C₁Idx C₂Idx).filter fun k => decide (k ≠ violet)
          if !others.isEmpty then
            let g := minNatList others
            let comps := (C₂Idx.map fun y =>
              C₂Idx.filter fun z => decide (z ∈ colorCompList cQ C₂Idx red y)).eraseDupsBy
              fun a b => decide (a = b)
            cohBipOutcome fr wraps pts C₁ cQ C₁Idx comps g
          else ⟨[], [], true⟩
      else
        mergeStepOuts (C₂Idx.map fun w =>
          let col := (List.range cQ.numVerts).map fun x => cQ.getColor x w
          let blk := (List.range cQ.numVerts).map fun x =>
            C₁Idx.filter fun y => decide (cQ.getColor y w = cQ.getColor x w)
          cohPartOutcome fr wPart pts col blk)
    else
      mergeStepOuts (C₂Idx.map fun y =>
        let bigPrim := (crossColsList cQ C₁Idx C₂Idx).filter fun k =>
          decide (C₁Idx.length < 2 * (C₁Idx.filter fun x => decide (cQ.getColor x y = k)).length)
        if !bigPrim.isEmpty then
          let violet := minNatList bigPrim
          let blues := (offColsList cQ C₂Idx).filter fun b =>
            let d := (C₂Idx.filter fun z => decide (cQ.getColor y z = b)).length
            decide (0 < d ∧ 2 * d < C₂Idx.length)
          if !blues.isEmpty then
            let blue := minNatList blues
            let W₁ := C₁Idx.filter fun x => decide (cQ.getColor x y = violet)
            let W₂ := (C₂Idx.filter fun z => decide (cQ.getColor y z = blue)).map fun z => [z]
            cohBipOutcome fr wraps pts C₁ cQ W₁ W₂ violet
          else ⟨[], [], true⟩
        else
          let col := (List.range cQ.numVerts).map fun x => cQ.getColor x y
          let blk := (List.range cQ.numVerts).map fun x =>
            C₁Idx.filter fun z => decide (cQ.getColor z y = cQ.getColor x y)
          cohPartOutcome fr wPart pts col blk)

/-! ### 3. Semantic faithfulness and soundness of `cohSojStep` -/

private theorem length_filter_eq_card_filter {l : List ℕ} (hnd : l.Nodup) (p : ℕ → Prop)
    [DecidablePred p] :
    (l.filter fun x => decide (p x)).length = (l.toFinset.filter p).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp

private theorem toFinset_filter_of_eq {l : List ℕ} {S : Finset ℕ} {p : ℕ → Bool} {q : ℕ → Prop}
    [DecidablePred q] (hS : l.toFinset = S) (hpq : ∀ x ∈ S, p x = true ↔ q x) :
    (l.filter p).toFinset = S.filter q := Finset.ext fun x => by
  simp only [List.mem_toFinset, List.mem_filter, mem_filter]
  rw [← List.mem_toFinset, hS]
  exact and_congr_right (hpq x)

private theorem ite_not_isEmpty_pos {α : Type*} {l : List ℕ} {S : Finset ℕ}
    (heq : l.toFinset = S) (hS : S.Nonempty) (t e : α) :
    (if !l.isEmpty then t else e) = t :=
  ite_eq_left (by simp [(minNatList_of_toFinset_eq heq hS).1])

private theorem if_not_isEmpty_neg {α : Type*} {l : List ℕ} {S : Finset ℕ}
    (heq : l.toFinset = S) (hS : ¬ S.Nonempty) (t e : α) :
    (if !l.isEmpty then t else e) = e := by
  rw [eq_nil_of_toFinset_eq heq hS, List.isEmpty_nil, Bool.not_true, ite_eq_right (by decide)]

private theorem if_filter_pos_eq {α : Type*} {l : List ℕ} {S : Finset ℕ} {p : ℕ → Bool}
    {q : ℕ → Prop} [DecidablePred q] (hS : l.toFinset = S) (hpq : ∀ x ∈ S, p x = true ↔ q x)
    (hne : (S.filter q).Nonempty) (t e : α) :
    (if !(l.filter p).isEmpty then t else e) = t :=
  ite_not_isEmpty_pos (toFinset_filter_of_eq hS hpq) hne t e

private theorem minNatList_filter_eq {l : List ℕ} {S : Finset ℕ} {p : ℕ → Bool}
    {q : ℕ → Prop} [DecidablePred q] (hS : l.toFinset = S) (hpq : ∀ x ∈ S, p x = true ↔ q x)
    (hne : (S.filter q).Nonempty) :
    minNatList (l.filter p) = (S.filter q).min' hne :=
  (minNatList_of_toFinset_eq (toFinset_filter_of_eq hS hpq) hne).2

private theorem if_filter_neg {α : Type*} {l : List ℕ} {S : Finset ℕ} {p : ℕ → Bool}
    {q : ℕ → Prop} [DecidablePred q] (hS : l.toFinset = S) (hpq : ∀ x ∈ S, p x = true ↔ q x)
    (hne : ¬ (S.filter q).Nonempty) (t e : α) :
    (if !(l.filter p).isEmpty then t else e) = e :=
  if_not_isEmpty_neg (toFinset_filter_of_eq hS hpq) hne t e

private theorem toFinset_offColsList (C : PairColoring) (S : List ℕ) :
    (offColsList C S).toFinset = offCols S.toFinset C.getColor := by
  ext k
  simp only [offColsList, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, mem_offCols]
  exact ⟨fun ⟨u, hu, v, ⟨hv, hne⟩, hk⟩ => ⟨u, hu, v, hv, Ne.symm hne, hk⟩,
    fun ⟨u, hu, v, hv, hne, hk⟩ => ⟨u, hu, v, ⟨hv, Ne.symm hne⟩, hk⟩⟩

private theorem toFinset_disconnList (C : PairColoring) (S : List ℕ) :
    (disconnList C S).toFinset = disconn S.toFinset C.getColor := by
  ext r
  simp only [disconnList, List.mem_toFinset, List.mem_filter, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_disconn]
  rw [← List.mem_toFinset, toFinset_offColsList]
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
  exact ⟨fun ⟨y, hy, hnot⟩ heq =>
      hnot ((mem_colorCompList_iff C S r x y).mpr (by rw [heq]; exact List.mem_toFinset.mpr hy)),
    fun hne => by_contra fun hall => hne <|
      Subset.antisymm (colorComp_subset S.toFinset C.getColor r x) fun y hy =>
        (mem_colorCompList_iff C S r x y).mp
          (by_contra fun hnot => hall ⟨y, List.mem_toFinset.mp hy, hnot⟩)⟩

private theorem toFinset_crossColsList (C : PairColoring) (C₁ C₂ : List ℕ) :
    (crossColsList C C₁ C₂).toFinset =
      (C₁.toFinset ×ˢ C₂.toFinset).image fun p => C.getColor p.1 p.2 := by
  ext k
  simp only [crossColsList, List.mem_toFinset, List.mem_flatMap, List.mem_map, mem_image,
    mem_product, Prod.exists]
  exact ⟨fun ⟨x, hx, y, hy, hk⟩ => ⟨x, y, ⟨hx, hy⟩, hk⟩,
    fun ⟨x, y, ⟨hx, hy⟩, hk⟩ => ⟨x, hx, y, hy, hk⟩⟩

private theorem cohTwinOK_eq_true_iff (C : PairColoring) {C₁ : List ℕ} (hC₁ : C₁.Nodup)
    (B : List ℕ) (g : ℕ) :
    cohTwinOK C C₁ B g = true ↔
      ∀ x ∈ C₁.toFinset,
        2 * (bipTwinClass C₁.toFinset B.toFinset
          (fun a b => decide (C.getColor a b = g)) x).card ≤ C₁.toFinset.card := by
  have hcls (x : ℕ) :
      (C₁.filter fun x' => B.all fun y =>
          decide (C.getColor x y = g) == decide (C.getColor x' y = g)).length =
        (bipTwinClass C₁.toFinset B.toFinset (fun a b => decide (C.getColor a b = g)) x).card := by
    rw [← List.toFinset_card_of_nodup (hC₁.filter _)]
    congr 1
    ext x'
    simp only [List.mem_toFinset, List.mem_filter, List.all_eq_true, beq_iff_eq, mem_bipTwinClass]
  simp only [cohTwinOK, List.all_eq_true, decide_eq_true_eq, List.mem_toFinset, hcls,
    List.toFinset_card_of_nodup hC₁]

private theorem singletonCells_spec {l : List ℕ} {S : Finset ℕ}
    (hnd : l.Nodup) (heq : l.toFinset = S) :
    ((l.map fun z => [z]).map List.toFinset).Nodup ∧
      ((l.map fun z => [z]).map List.toFinset).toFinset = S.image singleton := by
  refine ⟨?_, Finset.ext fun B => by simp [← heq, eq_comm]⟩
  rw [List.map_map]
  exact hnd.map fun _ _ h => singleton_injective (by simpa using h)

private theorem colorCompsList_spec (cQ : PairColoring) (C₂Idx : List ℕ) (red : ℕ) :
    let comps := (C₂Idx.map fun y =>
      C₂Idx.filter fun z => decide (z ∈ colorCompList cQ C₂Idx red y)).eraseDupsBy
      fun a b => decide (a = b)
    (comps.map List.toFinset).Nodup ∧
      (comps.map List.toFinset).toFinset =
        C₂Idx.toFinset.image (colorComp C₂Idx.toFinset cQ.getColor red) := by
  have hcf (y : ℕ) : (C₂Idx.filter fun z => decide (z ∈ colorCompList cQ C₂Idx red y)).toFinset =
      colorComp C₂Idx.toFinset cQ.getColor red y := Finset.ext fun z => by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_colorCompList_iff]
    exact ⟨And.right, fun hz => ⟨List.mem_toFinset.mp (colorComp_subset _ _ _ _ hz), hz⟩⟩
  refine ⟨List.Nodup.map_on (fun a ha b hb heq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp ha)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hb)
      exact List.filter_congr fun z hz =>
        Bool.eq_iff_iff.mpr (by simpa [hz] using congrArg (z ∈ ·) heq))
      (List.nodup_eraseDupsBy_eq _), Finset.ext fun B => ?_⟩
  simp only [List.mem_toFinset, List.mem_map, List.mem_eraseDupsBy_eq, mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hB⟩ => ⟨y, hy, (hcf y).symm.trans hB⟩,
    fun ⟨y, hy, hB⟩ => ⟨_, ⟨y, hy, rfl⟩, (hcf y).trans hB⟩⟩

private theorem toFinset_colorCompList (cQ : PairColoring) (S : List ℕ) (r y : ℕ) :
    (colorCompList cQ S r y).toFinset = colorComp S.toFinset cQ.getColor r y :=
  Finset.ext fun _ => by simp [mem_colorCompList_iff]

/-- Mapping a duplicate-free index list `I` into `pts` via `pts.getD · 0` yields a duplicate-free
bounded subset of `setOf m pts` of cardinality `I.length`. -/
theorem cohMapSub_spec {m : ℕ} {pts I : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < m)
    (hI_nd : I.Nodup) (hI_lt : ∀ i ∈ I, i < pts.length) :
    let mapped := I.map fun idx => pts.getD idx 0
    mapped.Nodup ∧ (∀ u ∈ mapped, u < m) ∧ setOf m mapped ⊆ setOf m pts ∧
      (setOf m mapped).card = I.length := by
  have hnd : (I.map fun idx => pts.getD idx 0).Nodup :=
    List.Nodup.map_on (fun i₁ hi₁ i₂ hi₂ heq => by
      rw [List.getD_eq_getElem _ _ (hI_lt i₁ hi₁), List.getD_eq_getElem _ _ (hI_lt i₂ hi₂)] at heq
      exact (List.Nodup.getElem_inj_iff hpts_nd).mp heq) hI_nd
  have hlt : ∀ u ∈ I.map fun idx => pts.getD idx 0, u < m := fun u hu =>
    let ⟨i, hi, e⟩ := List.mem_map.mp hu
    e ▸ hpts_lt _ (List.getD_eq_getElem _ _ (hI_lt i hi) ▸ List.getElem_mem (hI_lt i hi))
  refine ⟨hnd, hlt, fun x hx => let ⟨i, hi, e⟩ := List.mem_map.mp (mem_setOf.mp hx)
      mem_setOf.mpr (e ▸ List.getD_eq_getElem _ _ (hI_lt i hi) ▸ List.getElem_mem (hI_lt i hi)),
    (card_setOf_of_nodup hnd hlt).trans (List.length_map _)⟩

private abbrev cohWrapPart (fr : BipSoJFrame) (wraps : SoJWrapState) (pts C₁Idx : List ℕ) :
    SoJWrapState :=
  { wraps with pieces :=
      (pts.filter fun u => !(decide (u ∈ C₁Idx.map fun idx => pts.getD idx 0))) ::
      (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }

private abbrev CohStepOK (t m nc : ℕ) (out : SoJStepOut) : Prop :=
  out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
    (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
      ValidOut (univ : Finset (Fin m)) t (some (leaf.toSplitJohnsonOutAt m))) ∧
    (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = m ∧ BipFrameInv t ch.bip ch.wraps ∧
      3 * ch.bip.cells.length ≤ 2 * nc ∧ ch.bip.cells.length < nc)

private structure CohCtx (t : ℕ) (fr : BipSoJFrame) (wraps : SoJWrapState)
    (pts : List ℕ) (cQ : PairColoring) (C₁Idx C₂Idx : List ℕ) : Prop where
  inv : BipFrameInv t fr wraps
  pts_nd : pts.Nodup
  pts_lt : ∀ u ∈ pts, u < fr.deg
  pts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points
  cQ_n : cQ.numVerts = pts.length + fr.cells.length
  C₁_nd : C₁Idx.Nodup
  C₁_lt : ∀ i ∈ C₁Idx, i < pts.length
  C₁_le : C₁Idx.length ≤ 2 * t
  C₂_nd : C₂Idx.Nodup
  C₂_ne : C₂Idx ≠ []
  C₂_lo : ∀ j ∈ C₂Idx, pts.length ≤ j
  C₂_hi : ∀ j ∈ C₂Idx, j < pts.length + fr.cells.length
  wPart : WrapValid fr.deg t (setOf fr.deg (C₁Idx.map fun idx => pts.getD idx 0))
    (cohWrapPart fr wraps pts C₁Idx)

private theorem CohCtx.cell_mem_famOf {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx) {i : ℕ} (hi : i ∈ C₂Idx) :
    setOf fr.deg (fr.cells.getD (i - pts.length) []) ∈ famOf fr.deg fr.cells := by
  have hlt : i - pts.length < fr.cells.length := by
    have := ctx.C₂_lo i hi
    have := ctx.C₂_hi i hi
    omega
  exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hlt ▸ List.getElem_mem hlt, rfl⟩

private theorem CohCtx.cell_inj {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx) {i₁ i₂ : ℕ} (h1 : i₁ ∈ C₂Idx) (h2 : i₂ ∈ C₂Idx)
    (heq : setOf fr.deg (fr.cells.getD (i₁ - pts.length) []) =
      setOf fr.deg (fr.cells.getD (i₂ - pts.length) [])) : i₁ = i₂ := by
  have hlo1 := ctx.C₂_lo i₁ h1
  have hhi1 := ctx.C₂_hi i₁ h1
  have hlo2 := ctx.C₂_lo i₂ h2
  have hhi2 := ctx.C₂_hi i₂ h2
  have hlt1 : i₁ - pts.length < fr.cells.length := by omega
  have hlt2 : i₂ - pts.length < fr.cells.length := by omega
  rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at heq
  have := (List.Nodup.getElem_inj_iff ctx.inv.cells_nodup).mp (show
    (fr.cells.map (setOf fr.deg))[i₁ - pts.length]'(by simpa using hlt1) =
    (fr.cells.map (setOf fr.deg))[i₂ - pts.length]'(by simpa using hlt2) by simpa using heq)
  omega

private theorem setOf_flatMap_cells (fr : BipSoJFrame) (pts blk : List ℕ) :
    setOf fr.deg (blk.flatMap fun idx => fr.cells.getD (idx - pts.length) []) =
      blk.toFinset.biUnion fun idx => setOf fr.deg (fr.cells.getD (idx - pts.length) []) :=
  Finset.ext fun _ => by simp [mem_setOf]

private theorem WrapValid.cons_filter {n t : ℕ} {P Q : List ℕ} {w : SoJWrapState}
    (hw : WrapValid n t (setOf n P) w) (hsub : setOf n Q ⊆ setOf n P)
    (hle : (setOf n P).card - (setOf n Q).card ≤ t) :
    WrapValid n t (setOf n Q)
      { w with pieces := (P.filter fun u => !(decide (u ∈ Q))) :: w.pieces } :=
  hw.cons_piece hsub (by rw [card_sdiff_of_subset hsub]; exact hle)
    (D := P.filter fun u => !(decide (u ∈ Q))) (by ext x; simp [mem_setOf])

private theorem cohPartOutcome_blk_mem {fr : BipSoJFrame} {pts C₁Idx : List ℕ}
    {blkIdx : List (List ℕ)} (hpts_nd : pts.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length)
    {p : ColoredPartition ℕ ℕ} (hp : IsColoredPartition C₁Idx.toFinset (C₁Idx.toFinset.card / 2) p)
    (hblk : ∀ i ∈ C₁Idx, (blkIdx.getD i []).toFinset = p.blk i)
    {x y : Fin fr.deg} (hx : x.val ∈ pts) (hxi : pts.idxOf x.val ∈ C₁Idx) :
    let C₁ := C₁Idx.map fun idx => pts.getD idx 0
    y ∈ setOf fr.deg (((List.range fr.deg).map fun z =>
      if decide (z ∈ pts) then (blkIdx.getD (pts.idxOf z) []).map fun k => pts.getD k 0
      else []).getD x.val []) ↔
      y ∈ setOf fr.deg C₁ ∧ pts.idxOf y.val ∈ p.blk (pts.idxOf x.val) := by
  rw [getD_range_map_idxOf (fun idx => (blkIdx.getD idx []).map fun k => pts.getD k 0) [] hx,
    mem_setOf, List.mem_map]
  refine ⟨fun ⟨k, hk, hky⟩ => ?_, fun ⟨hy, hyk⟩ => ?_⟩
  · have hkP : k ∈ p.blk (pts.idxOf x.val) := hblk _ hxi ▸ List.mem_toFinset.mpr hk
    have hkC := List.mem_toFinset.mp (hp.blk_sub _ (List.mem_toFinset.mpr hxi) hkP)
    exact ⟨mem_setOf.mpr (List.mem_map.mpr ⟨k, hkC, hky⟩),
      hky ▸ (idxOf_getD_of_nodup hpts_nd (hC₁_lt k hkC)).symm ▸ hkP⟩
  · obtain ⟨i, hi, hiy⟩ := List.mem_map.mp (mem_setOf.mp hy)
    have hidx : pts.idxOf y.val = i := hiy ▸ idxOf_getD_of_nodup hpts_nd (hC₁_lt i hi)
    exact ⟨pts.idxOf y.val, List.mem_toFinset.mp ((hblk _ hxi).symm ▸ hyk), hidx ▸ hiy⟩

private theorem cohPartOutcome_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx col : List ℕ} {blkIdx : List (List ℕ)}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx)
    {p : ColoredPartition ℕ ℕ} (hp : IsColoredPartition C₁Idx.toFinset (C₁Idx.toFinset.card / 2) p)
    (hcol : ∀ i ∈ C₁Idx, col.getD i 0 = p.col i)
    (hblk : ∀ i ∈ C₁Idx, (blkIdx.getD i []).toFinset = p.blk i) :
    CohStepOK t fr.deg fr.cells.length
      (cohPartOutcome fr (cohWrapPart fr wraps pts C₁Idx) pts col blkIdx) := by
  let C₁ := C₁Idx.map fun idx => pts.getD idx 0
  let pData : SoJPartData := ⟨fr.deg,
    (List.range fr.deg).map fun x => if decide (x ∈ pts) then col.getD (pts.idxOf x) 0 else 0,
    (List.range fr.deg).map fun x =>
      if decide (x ∈ pts) then (blkIdx.getD (pts.idxOf x) []).map fun k => pts.getD k 0 else []⟩
  have hmi {x : Fin fr.deg} (hx : x ∈ setOf fr.deg C₁) :
      x.val ∈ pts ∧ pts.idxOf x.val ∈ C₁Idx ∧ pts.getD (pts.idxOf x.val) 0 = x.val := by
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp (mem_setOf.mp hx)
    have hidx : pts.idxOf x.val = i := hix ▸ idxOf_getD_of_nodup ctx.pts_nd (ctx.C₁_lt i hi)
    exact ⟨hix ▸ List.getD_eq_getElem _ _ (ctx.C₁_lt i hi) ▸ List.getElem_mem (ctx.C₁_lt i hi),
      hidx ▸ hi, hidx ▸ hix⟩
  have hpcol {x : Fin fr.deg} (hx : x ∈ setOf fr.deg C₁) :
      (pData.toColoredPartitionAt fr.deg).col x = p.col (pts.idxOf x.val) := by
    rw [SoJPartData.toColoredPartitionAt_col]
    exact (getD_range_map_idxOf (fun idx => col.getD idx 0) 0 (hmi hx).1).trans
      (hcol _ (hmi hx).2.1)
  have hpblk {x y : Fin fr.deg} (hx : x ∈ setOf fr.deg C₁) :
      y ∈ (pData.toColoredPartitionAt fr.deg).blk x ↔
        y ∈ setOf fr.deg C₁ ∧ pts.idxOf y.val ∈ p.blk (pts.idxOf x.val) :=
    cohPartOutcome_blk_mem ctx.pts_nd ctx.C₁_lt hp hblk (hmi hx).1 (hmi hx).2.1
  have hpcard {x : Fin fr.deg} (hx : x ∈ setOf fr.deg C₁) :
      ((pData.toColoredPartitionAt fr.deg).blk x).card = (p.blk (pts.idxOf x.val)).card :=
    Finset.card_bij (fun y _ => pts.idxOf y.val) (fun _ hy => ((hpblk hx).mp hy).2)
      (fun _ hy₁ _ hy₂ heq => Fin.ext (by
        rw [← (hmi ((hpblk hx).mp hy₁).1).2.2, heq, (hmi ((hpblk hx).mp hy₂).1).2.2]))
      fun k hk =>
        have hkC := List.mem_toFinset.mp (hp.blk_sub _ (List.mem_toFinset.mpr (hmi hx).2.1) hk)
        ⟨⟨pts.getD k 0, ctx.pts_lt _ (List.getD_eq_getElem _ _ (ctx.C₁_lt k hkC) ▸
            List.getElem_mem (ctx.C₁_lt k hkC))⟩,
          (hpblk hx).mpr ⟨mem_setOf.mpr (List.mem_map.mpr ⟨k, hkC, rfl⟩),
            by simpa only [idxOf_getD_of_nodup ctx.pts_nd (ctx.C₁_lt k hkC)] using hk⟩,
          idxOf_getD_of_nodup ctx.pts_nd (ctx.C₁_lt k hkC)⟩
  refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun leaf hleaf => ?_, (fun _ h => nomatch h)⟩
  obtain rfl := List.mem_singleton.mp hleaf
  refine ⟨by simp [applyWraps], ctx.wPart (SoJLeaf.ofPart pData)
    ⟨fun x hx => (hpblk hx).mpr ⟨hx, hp.mem_blk _ (List.mem_toFinset.mpr (hmi hx).2.1)⟩,
      fun _ hx _ hy => ((hpblk hx).mp hy).1,
      fun _ hx _ hy => Finset.ext fun _ => by
        rw [hpblk ((hpblk hx).mp hy).1, hpblk hx,
          hp.blk_eq _ (List.mem_toFinset.mpr (hmi hx).2.1) _ ((hpblk hx).mp hy).2],
      fun _ hx _ hy => by
        rw [hpcol ((hpblk hx).mp hy).1, hpcol hx]
        exact hp.col_eq _ (List.mem_toFinset.mpr (hmi hx).2.1) _ ((hpblk hx).mp hy).2,
      fun _ hx _ hy hxy => by
        rw [hpcard hx, hpcard hy]
        exact hp.card_eq _ (List.mem_toFinset.mpr (hmi hx).2.1) _
          (List.mem_toFinset.mpr (hmi hy).2.1) (by rwa [← hpcol hx, ← hpcol hy]),
      fun _ hx h1 _ hy hyx => Fin.ext (by
        have heq := hp.admissible _ (List.mem_toFinset.mpr (hmi hx).2.1) (hpcard hx ▸ h1) _
          (List.mem_toFinset.mpr (hmi hy).2.1) (by rwa [← hpcol hy, ← hpcol hx])
        rw [← (hmi hy).2.2, heq, (hmi hx).2.2]),
      fun _ hx => by
        rw [hpcard hx]
        have := hp.card_le _ (List.mem_toFinset.mpr (hmi hx).2.1)
        rw [List.toFinset_card_of_nodup ctx.C₁_nd] at this
        have := ctx.C₁_le
        omega⟩⟩

private theorem cohPartOutcome_ofColoring_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx) {w : ℕ}
    (hp : IsColoredPartition C₁Idx.toFinset (C₁Idx.toFinset.card / 2)
      (ColoredPartition.ofColoring C₁Idx.toFinset fun x => cQ.getColor x w)) :
    CohStepOK t fr.deg fr.cells.length
      (cohPartOutcome fr (cohWrapPart fr wraps pts C₁Idx) pts
        ((List.range cQ.numVerts).map fun x => cQ.getColor x w)
        ((List.range cQ.numVerts).map fun x =>
          C₁Idx.filter fun y => decide (cQ.getColor y w = cQ.getColor x w))) :=
  cohPartOutcome_spec ctx hp
    (fun i hi => by
      have h : i < cQ.numVerts := by have := ctx.C₁_lt i hi; have := ctx.cQ_n; omega
      rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getElem_range,
        ColoredPartition.ofColoring_col])
    (fun i hi => by
      have h : i < cQ.numVerts := by have := ctx.C₁_lt i hi; have := ctx.cQ_n; omega
      rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getElem_range,
        ColoredPartition.ofColoring_blk]
      ext z
      simp)

private theorem cohBipOutcome_cells_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx W₁ : List ℕ} {W₂ : List (List ℕ)} {g : ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx) (hW₂_nd : (W₂.map List.toFinset).Nodup)
    (hB : ∀ B ∈ (W₂.map List.toFinset).toFinset, B.Nonempty ∧ B ⊆ C₂Idx.toFinset)
    (hBd : ∀ B ∈ (W₂.map List.toFinset).toFinset, ∀ B' ∈ (W₂.map List.toFinset).toFinset,
      B ≠ B' → Disjoint B B') :
    let newCells := W₂.map fun blk => blk.flatMap fun idx => fr.cells.getD (idx - pts.length) []
    let newAdj := (List.range fr.deg).flatMap fun x => W₂.map fun blk =>
      if decide (x ∈ pts) then blk.any fun y => decide (cQ.getColor (pts.idxOf x) y = g) else false
    let fr' : BipSoJFrame := ⟨fr.deg, fr.threshold, fr.tupleCap,
      W₁.map fun idx => pts.getD idx 0, newCells, newAdj⟩
    (newCells.map (setOf fr.deg)).Nodup ∧
      (∀ s ∈ famOf fr.deg newCells, s.Nonempty ∧ Disjoint s (setOf fr.deg fr.points)) ∧
      (∀ s ∈ famOf fr.deg newCells, ∀ s' ∈ famOf fr.deg newCells, s ≠ s' → Disjoint s s') ∧
      ∀ (x : Fin fr.deg) (_ : x.val ∈ pts) {k : ℕ} (_ : k < W₂.length),
        fr'.toRel x (setOf fr.deg (newCells.getD k [])) =
          bipEdge cQ.getColor g (pts.idxOf x.val) W₂[k].toFinset := by
  intro newCells newAdj fr'
  have hmem {b} (hb : b ∈ W₂) := List.mem_toFinset.mpr (List.mem_map_of_mem (f := List.toFinset) hb)
  have hmemC₂ {b} (hb : b ∈ W₂) {i} (hi : i ∈ b.toFinset) : i ∈ C₂Idx :=
    List.mem_toFinset.mp ((hB _ (hmem hb)).2 hi)
  have hne {b} (hb : b ∈ W₂) :
      (setOf fr.deg (b.flatMap fun idx => fr.cells.getD (idx - pts.length) [])).Nonempty :=
    let ⟨i, hi⟩ := (hB _ (hmem hb)).1
    let ⟨v, hv⟩ := ctx.inv.bInv.cells_ne _ (ctx.cell_mem_famOf (hmemC₂ hb hi))
    ⟨v, (setOf_flatMap_cells fr pts b).symm ▸ mem_biUnion.mpr ⟨i, hi, hv⟩⟩
  have hdisj {b₁ b₂} (hb₁ : b₁ ∈ W₂) (hb₂ : b₂ ∈ W₂) (h : b₁.toFinset ≠ b₂.toFinset) :
      Disjoint (setOf fr.deg (b₁.flatMap fun idx => fr.cells.getD (idx - pts.length) []))
        (setOf fr.deg (b₂.flatMap fun idx => fr.cells.getD (idx - pts.length) [])) := by
    simp only [setOf_flatMap_cells, disjoint_biUnion_left, disjoint_biUnion_right]
    exact fun _ h₂ _ h₁ => ctx.inv.bInv.cells_disj _ (ctx.cell_mem_famOf (hmemC₂ hb₁ h₁)) _
      (ctx.cell_mem_famOf (hmemC₂ hb₂ h₂)) fun e => disjoint_left.mp
      (hBd _ (hmem hb₁) _ (hmem hb₂) h) h₁ (ctx.cell_inj (hmemC₂ hb₁ h₁) (hmemC₂ hb₂ h₂) e ▸ h₂)
  have hcnd' : (newCells.map (setOf fr.deg)).Nodup := by
    rw [List.map_map]
    exact List.Nodup.map_on (fun b₁ hb₁ b₂ hb₂ (heq : setOf fr.deg _ = setOf fr.deg _) =>
      by_contra fun hne' => Finset.not_nonempty_empty ((disjoint_self.mp (heq ▸ hdisj hb₁ hb₂
        fun e => hne' (List.inj_on_of_nodup_map hW₂_nd hb₁ hb₂ e))) ▸ hne hb₂))
      (List.Nodup.of_map List.toFinset hW₂_nd)
  refine ⟨hcnd', fun _ hs => ?_, fun _ hs _ hs' h => ?_, fun x hx k hk => ?_⟩
  · obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := by simpa only [mem_famOf, newCells, List.mem_map] using hs
    exact ⟨hne hb, (setOf_flatMap_cells _ _ _).symm ▸ (disjoint_biUnion_left _ _ _).mpr fun _ hi =>
      ctx.inv.cells_disj_points _ (ctx.cell_mem_famOf (hmemC₂ hb hi))⟩
  · obtain ⟨_, ⟨b₁, hb₁, rfl⟩, rfl⟩ := by simpa only [mem_famOf, newCells, List.mem_map] using hs
    obtain ⟨_, ⟨b₂, hb₂, rfl⟩, rfl⟩ := by simpa only [mem_famOf, newCells, List.mem_map] using hs'
    exact hdisj hb₁ hb₂ fun e => h (by rw [setOf_flatMap_cells, setOf_flatMap_cells, e])
  · rw [fr'.toRel_cell hcnd' x (by simpa [fr', newCells] using hk)]
    change newAdj.getD (x.val * newCells.length + k) false = _
    rw [List.length_map, List.getD_eq_getElem?_getD,
      List.getElem?_flatMap_mul_add _ _ _ (fun _ _ => List.length_map _) (by simp) hk,
      Bool.eq_iff_iff]
    simp [hx, List.getElem?_eq_getElem hk, bipEdge_eq_true]

private theorem cohBipOutcome_twin_le {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx W₁ : List ℕ} {W₂ : List (List ℕ)} {g : ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx)
    (hW₁_lt : ∀ i ∈ W₁, i < pts.length) (hW₁_le : W₁.toFinset.card ≤ 2 * t)
    (hw1_pts : setOf fr.deg (W₁.map fun idx => pts.getD idx 0) ⊆ setOf fr.deg pts)
    (htw : ∀ x ∈ W₁.toFinset,
      2 * (bipTwinClass W₁.toFinset (W₂.map List.toFinset).toFinset
        (bipEdge cQ.getColor g) x).card ≤ W₁.toFinset.card)
    {newCells : List (List ℕ)} {rel' : Fin fr.deg → Finset (Fin fr.deg) → Bool}
    (hlen : newCells.length = W₂.length)
    (hrel' : ∀ (x : Fin fr.deg) (_ : x.val ∈ pts) {k : ℕ} (_ : k < W₂.length),
      rel' x (setOf fr.deg (newCells.getD k [])) =
        bipEdge cQ.getColor g (pts.idxOf x.val) W₂[k].toFinset)
    {x : Fin fr.deg} (hx : x ∈ setOf fr.deg (W₁.map fun idx => pts.getD idx 0)) :
    (bipTwinClass (setOf fr.deg (W₁.map fun idx => pts.getD idx 0))
      (famOf fr.deg newCells) rel' x).card ≤ t := by
  obtain ⟨ix, hix, hix_eq⟩ := List.mem_map.mp (mem_setOf.mp hx)
  have hidx_x : pts.idxOf x.val = ix := hix_eq ▸ idxOf_getD_of_nodup ctx.pts_nd (hW₁_lt ix hix)
  have := htw ix (List.mem_toFinset.mpr hix)
  suffices (bipTwinClass (setOf fr.deg (W₁.map fun idx => pts.getD idx 0))
      (famOf fr.deg newCells) rel' x).card ≤
      (bipTwinClass W₁.toFinset (W₂.map List.toFinset).toFinset (bipEdge cQ.getColor g) ix).card by
    omega
  refine Finset.card_le_card_of_injOn (fun y => pts.idxOf y.val) (fun y hy => ?_)
    ((pts_idxOf_injOn fr.deg pts).mono fun _ hy => hw1_pts (mem_bipTwinClass.mp hy).1)
  obtain ⟨hyw, hyrel⟩ := mem_bipTwinClass.mp hy
  obtain ⟨iy, hiy, hiy_eq⟩ := List.mem_map.mp (mem_setOf.mp hyw)
  refine mem_bipTwinClass.mpr
    ⟨List.mem_toFinset.mpr (show pts.idxOf y.val ∈ W₁ from
      (hiy_eq ▸ idxOf_getD_of_nodup ctx.pts_nd (hW₁_lt iy hiy)).symm ▸ hiy), fun _ hB' => ?_⟩
  obtain ⟨_, hblk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB')
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  simpa only [← hrel' y (mem_setOf.mp (hw1_pts hyw)) hk, ← hidx_x,
    ← hrel' x (mem_setOf.mp (hw1_pts hx)) hk] using hyrel _ (mem_famOf.mpr ⟨_,
    List.getD_eq_getElem _ _ (hlen.symm ▸ hk) ▸ List.getElem_mem (hlen.symm ▸ hk), rfl⟩)

private theorem cohCtx_C₂_length_le {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx) : C₂Idx.length ≤ fr.cells.length := by
  have hsub : C₂Idx.toFinset ⊆ (Finset.range fr.cells.length).image (pts.length + ·) :=
    fun j hj =>
      have h1 := ctx.C₂_lo j (List.mem_toFinset.mp hj)
      have h2 := ctx.C₂_hi j (List.mem_toFinset.mp hj)
      mem_image.mpr ⟨j - pts.length, mem_range.mpr (by omega), by omega⟩
  have := (card_le_card hsub).trans (card_image_le.trans (by rw [Finset.card_range]))
  rwa [List.toFinset_card_of_nodup ctx.C₂_nd] at this

private theorem cohBipOutcome_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx W₁ : List ℕ} {W₂ : List (List ℕ)} (g : ℕ)
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx)
    (hW₁_nd : W₁.Nodup) (hW₂_nd : (W₂.map List.toFinset).Nodup)
    (hcoh : CohValid C₁Idx.toFinset C₂Idx.toFinset
      (some (.bip W₁.toFinset (W₂.map List.toFinset).toFinset (bipEdge cQ.getColor g)))) :
    CohStepOK t fr.deg fr.cells.length
      (cohBipOutcome fr wraps pts (C₁Idx.map fun idx => pts.getD idx 0) cQ W₁ W₂ g) := by
  obtain ⟨hW₁_sub, hW₁_half, hB, hBd, hW₂_half, htw⟩ := hcoh
  obtain ⟨_, _, _, hC₁_card⟩ := cohMapSub_spec ctx.pts_nd ctx.pts_lt ctx.C₁_nd ctx.C₁_lt
  have hW₁_lt := fun i hi => ctx.C₁_lt i (List.mem_toFinset.mp (hW₁_sub (List.mem_toFinset.mpr hi)))
  obtain ⟨hw1_nd, hw1_lt, hw1_pts, hw1_card⟩ := cohMapSub_spec ctx.pts_nd ctx.pts_lt hW₁_nd hW₁_lt
  have hw1_sub : setOf fr.deg (W₁.map fun idx => pts.getD idx 0) ⊆
      setOf fr.deg (C₁Idx.map fun idx => pts.getD idx 0) := fun _ hx =>
    let ⟨i, hi, e⟩ := List.mem_map.mp (mem_setOf.mp hx)
    mem_setOf.mpr (List.mem_map.mpr
      ⟨i, List.mem_toFinset.mp (hW₁_sub (List.mem_toFinset.mpr hi)), e⟩)
  have hw' := ctx.wPart.cons_filter hw1_sub (by
    rw [hC₁_card, hw1_card]
    rw [List.toFinset_card_of_nodup ctx.C₁_nd, List.toFinset_card_of_nodup hW₁_nd] at hW₁_half
    have := ctx.C₁_le
    omega)
  dsimp only [cohBipOutcome]
  by_cases hsmall : W₁.length ≤ fr.threshold
  · rw [List.length_map, ite_eq_left (decide_eq_true hsmall)]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun _ h => ?_, (fun _ h => nomatch h)⟩
    obtain rfl := List.mem_singleton.mp h
    refine ⟨by simp [applyWraps], hw' _ ?_⟩
    rw [SoJLeaf.toSplitJohnsonOutAt_ofPart, ValidOut, SoJPartData.toColoredPartitionAt_ofColoring]
    exact isColoredPartition_ofColoring fun _ _ =>
      (card_filter_le _ _).trans (hw1_card.trans_le (ctx.inv.threshold_eq ▸ hsmall))
  · rw [List.length_map, ite_eq_right (by simp [hsmall])]
    have hC₂_le := cohCtx_C₂_length_le ctx
    have hC₂_pos : 0 < C₂Idx.length := List.length_pos_iff.mpr ctx.C₂_ne
    rw [List.toFinset_card_of_nodup hW₂_nd, List.length_map,
      List.toFinset_card_of_nodup ctx.C₂_nd] at hW₂_half
    have hshrink : 3 * W₂.length ≤ 2 * fr.cells.length := by omega
    rw [List.length_map, ite_eq_left (decide_eq_true hshrink)]
    obtain ⟨hcnd', hne_disj, hdisj', hrel'⟩ :=
      cohBipOutcome_cells_spec (W₁ := W₁) (g := g) ctx hW₂_nd hB hBd
    refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun _ h => ?_⟩
    obtain rfl := List.mem_singleton.mp h
    have hv₁_le := (card_le_card (hw1_pts.trans ctx.pts_sub)).trans ctx.inv.bInv.v₁_le
    have hW₁_le := (List.toFinset_card_of_nodup hW₁_nd).trans_le (hw1_card ▸ hv₁_le)
    have hv_le := (card_famOf_of_nodup hcnd').trans_le
      (by simpa using (by omega : W₂.length ≤ fr.cells.length))
    exact ⟨rfl, rfl, ⟨ctx.inv.threshold_eq, ctx.inv.cap_ge, hw1_nd, hw1_lt, hcnd',
      fun s hs => (hne_disj s hs).2.mono_right (hw1_pts.trans ctx.pts_sub),
      ⟨fun s hs => (hne_disj s hs).1, hdisj', hv_le.trans (card_famOf_of_nodup ctx.inv.cells_nodup ▸
        ctx.inv.bInv.v_le), hv₁_le,
        fun _ hx => cohBipOutcome_twin_le ctx hW₁_lt hW₁_le hw1_pts htw
          (List.length_map _) hrel' hx⟩, hw'⟩,
      by simpa using hshrink, (List.length_map _).trans_lt (by omega)⟩

private theorem cohSojStep_imprim_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx)
    (h₁ : ¬ (disconn C₁Idx.toFinset cQ.getColor).Nonempty)
    (h₂ : (disconn C₂Idx.toFinset cQ.getColor).Nonempty)
    (hHyp : CohHyp C₁Idx.toFinset C₂Idx.toFinset cQ.getColor) :
    CohStepOK t fr.deg fr.cells.length (cohSojStep fr wraps pts cQ C₁Idx C₂Idx) := by
  have h2 := (coherent_split_or_johnson_cases hHyp).2.1 _ (min'_mem _ h₂)
  dsimp only [cohSojStep]
  rw [if_not_isEmpty_neg (toFinset_disconnList cQ C₁Idx) h₁,
    ite_not_isEmpty_pos (toFinset_disconnList cQ C₂Idx) h₂,
    (minNatList_of_toFinset_eq (toFinset_disconnList cQ C₂Idx) h₂).2]
  set red := (disconn C₂Idx.toFinset cQ.getColor).min' h₂
  set bigF := ((C₁Idx.toFinset ×ˢ C₂Idx.toFinset).image fun p => cQ.getColor p.1 p.2).filter
    fun k => ∃ w ∈ C₂Idx.toFinset,
      C₁Idx.toFinset.card < 2 * (C₁Idx.toFinset.filter fun x => cQ.getColor x w = k).card
  by_cases hv : bigF.Nonempty
  · rw [if_filter_pos_eq (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv,
      minNatList_filter_eq (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv]
    set violet := bigF.min' hv
    have hv_case := h2.1 violet (min'_mem _ hv)
    set good := (C₂Idx.toFinset.image (colorComp C₂Idx.toFinset cQ.getColor red)).filter fun B =>
      ∀ x ∈ C₁Idx.toFinset,
        2 * (bipTwinClass C₁Idx.toFinset B (fun a b => decide (cQ.getColor a b = violet)) x).card ≤
          C₁Idx.toFinset.card
    have hgo_eq := toFinset_filter_of_eq (l := C₂Idx) rfl
      (p := fun y => cohTwinOK cQ C₁Idx (colorCompList cQ C₂Idx red y) violet)
      (q := fun y => colorComp C₂Idx.toFinset cQ.getColor red y ∈ good) fun y hy => by
      simp [cohTwinOK_eq_true_iff cQ ctx.C₁_nd, good, toFinset_colorCompList, mem_image_of_mem _ hy]
    by_cases hgd : good.Nonempty
    · obtain ⟨_, hB⟩ := hgd
      obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
      have hgo_ne := (minNatList_of_toFinset_eq hgo_eq ⟨y₀, mem_filter.mpr ⟨hy₀, hB⟩⟩).1
      rw [ite_eq_left (by simp [hgo_ne])]
      refine mergeStepOuts_map_ok hgo_ne fun y hy => ?_
      obtain ⟨hW₂_nd, hW₂_eq⟩ := singletonCells_spec (colorCompList_nodup ctx.C₂_nd red y)
        (toFinset_colorCompList cQ C₂Idx red y)
      have hy_g := mem_filter.mp (hgo_eq ▸ List.mem_toFinset.mpr hy)
      exact cohBipOutcome_spec violet ctx ctx.C₁_nd hW₂_nd (hW₂_eq.symm ▸ hv_case.1 y hy_g.1 hy_g.2)
    · rw [if_not_isEmpty_neg hgo_eq fun ⟨_, hy⟩ => hgd ⟨_, (mem_filter.mp hy).2⟩]
      obtain ⟨hg, hvalid⟩ := hv_case.2 hgd
      have hot : ((crossColsList cQ C₁Idx C₂Idx).filter fun k => decide (k ≠ violet)).toFinset =
          ((C₁Idx.toFinset ×ˢ C₂Idx.toFinset).image fun p => cQ.getColor p.1 p.2).erase violet :=
        (toFinset_filter_of_eq (toFinset_crossColsList cQ C₁Idx C₂Idx)
          fun _ _ => decide_eq_true_iff).trans (Finset.ext fun _ => by simp [and_comm])
      rw [ite_not_isEmpty_pos hot hg, (minNatList_of_toFinset_eq hot hg).2]
      obtain ⟨hcomps_nd, hcomps_eq⟩ := colorCompsList_spec cQ C₂Idx red
      exact cohBipOutcome_spec _ ctx ctx.C₁_nd hcomps_nd (hcomps_eq.symm ▸ hvalid _ (min'_mem _ hg))
  · rw [if_filter_neg (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
      simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv]
    exact mergeStepOuts_map_ok ctx.C₂_ne fun w hw =>
      cohPartOutcome_ofColoring_spec ctx (h2.2 hv w (List.mem_toFinset.mpr hw))

private theorem cohSojStep_prim_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    {pts : List ℕ} {cQ : PairColoring} {C₁Idx C₂Idx : List ℕ}
    (ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx)
    (h₁ : ¬ (disconn C₁Idx.toFinset cQ.getColor).Nonempty)
    (h₂ : ¬ (disconn C₂Idx.toFinset cQ.getColor).Nonempty)
    (hHyp : CohHyp C₁Idx.toFinset C₂Idx.toFinset cQ.getColor) :
    CohStepOK t fr.deg fr.cells.length (cohSojStep fr wraps pts cQ C₁Idx C₂Idx) := by
  have h3 := (coherent_split_or_johnson_cases hHyp).2.2 (not_nonempty_iff_eq_empty.mp h₂)
  dsimp only [cohSojStep]
  rw [if_not_isEmpty_neg (toFinset_disconnList cQ C₁Idx) h₁,
    if_not_isEmpty_neg (toFinset_disconnList cQ C₂Idx) h₂]
  refine mergeStepOuts_map_ok ctx.C₂_ne fun y hy => ?_
  have hy3 := h3 y (List.mem_toFinset.mpr hy)
  set bigPF := ((C₁Idx.toFinset ×ˢ C₂Idx.toFinset).image fun p => cQ.getColor p.1 p.2).filter
    fun k => C₁Idx.toFinset.card < 2 * (C₁Idx.toFinset.filter fun x => cQ.getColor x y = k).card
  by_cases hv : bigPF.Nonempty
  · rw [if_filter_pos_eq (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv,
      minNatList_filter_eq (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv]
    obtain ⟨hb, hvalid⟩ := hy3.1 _ (min'_mem _ hv)
    rw [if_filter_pos_eq (toFinset_offColsList cQ C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₂_nd, List.toFinset_card_of_nodup ctx.C₂_nd]) hb,
      minNatList_filter_eq (toFinset_offColsList cQ C₂Idx) (fun _ _ => by
        simp [length_filter_eq_card_filter ctx.C₂_nd, List.toFinset_card_of_nodup ctx.C₂_nd]) hb]
    obtain ⟨hW₂_nd, hW₂_eq⟩ := singletonCells_spec (ctx.C₂_nd.filter _)
      (toFinset_filter_of_eq (l := C₂Idx) rfl (q := fun z => cQ.getColor y z = _)
        fun _ _ => decide_eq_true_iff)
    exact cohBipOutcome_spec (bigPF.min' hv) ctx (ctx.C₁_nd.filter _) hW₂_nd
      ((toFinset_filter_of_eq (l := C₁Idx) rfl (q := fun x => cQ.getColor x y = bigPF.min' hv)
        fun _ _ => decide_eq_true_iff).symm ▸ hW₂_eq.symm ▸ hvalid _ (min'_mem _ hb))
  · rw [if_filter_neg (toFinset_crossColsList cQ C₁Idx C₂Idx) (fun _ _ => by
      simp [length_filter_eq_card_filter ctx.C₁_nd, List.toFinset_card_of_nodup ctx.C₁_nd]) hv]
    exact cohPartOutcome_ofColoring_spec ctx (hy3.2 hv)

/-- Exact semantic soundness and faithfulness of `cohSojStep` under `CohHyp` (instantiating
`Coherent.coherent_split_or_johnson_cases` on `C₁Idx.toFinset` and `C₂Idx.toFinset`): never fails,
is nonempty, emits valid wrapped partition leaves, and spawns `kind = 1` bipartite children
preserving `BipFrameInv` while shrinking `cells.length` to at most two thirds. -/
theorem cohSojStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points)
    {cQ : PairColoring} (hcQ_n : cQ.numVerts = pts.length + fr.cells.length)
    {C₁Idx C₂Idx : List ℕ}
    (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length) (hC₁_card : t < C₁Idx.length)
    (hC₂_nd : C₂Idx.Nodup)
    (hC₂_lo : ∀ j ∈ C₂Idx, pts.length ≤ j)
    (hC₂_hi : ∀ j ∈ C₂Idx, j < pts.length + fr.cells.length)
    (hHyp : CohHyp C₁Idx.toFinset C₂Idx.toFinset cQ.getColor) :
    let out := cohSojStep fr wraps pts cQ C₁Idx C₂Idx
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  obtain ⟨_, _, hC₁_sub, hC₁_card_eq⟩ := cohMapSub_spec hpts_nd hpts_lt hC₁_nd hC₁_lt
  have hpts_card_eq := card_setOf_of_nodup hpts_nd hpts_lt
  have hpts_le : pts.length ≤ 2 * t := hpts_card_eq ▸ (card_le_card hpts_sub).trans hinv.bInv.v₁_le
  have hle : C₁Idx.length ≤ pts.length := hC₁_card_eq ▸ hpts_card_eq ▸ card_le_card hC₁_sub
  have ctx : CohCtx t fr wraps pts cQ C₁Idx C₂Idx :=
    ⟨hinv, hpts_nd, hpts_lt, hpts_sub, hcQ_n, hC₁_nd, hC₁_lt, by omega, hC₂_nd,
      fun h0 => hHyp.noclique (isClique_iff.mpr fun _ ha => by simp [h0] at ha),
      hC₂_lo, hC₂_hi,
      (hinv.wrapValid_restrict hpts_nd hpts_lt hpts_sub (by omega)).cons_filter hC₁_sub (by omega)⟩
  by_cases h₁ : (disconn C₁Idx.toFinset cQ.getColor).Nonempty
  · dsimp only [cohSojStep]
    rw [ite_not_isEmpty_pos (toFinset_disconnList cQ C₁Idx) h₁,
      (minNatList_of_toFinset_eq (toFinset_disconnList cQ C₁Idx) h₁).2]
    exact cohPartOutcome_spec ctx ((coherent_split_or_johnson_cases hHyp).1 _ (min'_mem _ h₁))
      (fun i hi => by
        have hi' := Nat.lt_of_lt_of_le (hC₁_lt i hi) (hcQ_n ▸ Nat.le_add_right _ _)
        simp [hi', ColoredPartition.ofColorComp_col])
      (fun i hi => by
        have hi' := Nat.lt_of_lt_of_le (hC₁_lt i hi) (hcQ_n ▸ Nat.le_add_right _ _)
        simp [hi', ColoredPartition.ofColorComp_blk, toFinset_colorCompList, hi])
  · by_cases h₂ : (disconn C₂Idx.toFinset cQ.getColor).Nonempty
    · exact cohSojStep_imprim_spec ctx h₁ h₂ hHyp
    · exact cohSojStep_prim_spec ctx h₁ h₂ hHyp

/-! ### 4. `ComputableInPolyTime` certificates -/

@[ext] private structure CohBipQuery where
  fr : BipSoJFrame
  wraps : SoJWrapState
  pts : List ℕ
  c1 : List ℕ
  cQ : PairColoring
  w1 : List ℕ
  deriving DecidableEq

private enc_structure encCohBipQuery : CohBipQuery where
  fr : encBipSoJFrame,
  wraps : encSoJWrapState,
  pts : (encList encUnary),
  c1 : (encList encUnary),
  cQ : encPairColoring,
  w1 : (encList encUnary)

@[local fun_prop] private theorem computableInPolyTime_cohBipOutcome {γ : Type}
    {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState} {pts c1 : γ → List ℕ}
    {cQ : γ → PairColoring} {w1 : γ → List ℕ} {w2 : γ → List (List ℕ)} {g : γ → ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hc1 : ComputableInPolyTime c1 encIn (encList encUnary))
    (hcQ : ComputableInPolyTime cQ encIn encPairColoring)
    (hw1 : ComputableInPolyTime w1 encIn (encList encUnary))
    (hw2 : ComputableInPolyTime w2 encIn encTupleTable)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => cohBipOutcome (fr a) (wraps a) (pts a) (c1 a) (cQ a)
      (w1 a) (w2 a) (g a)) encIn encSoJStepOut := by
  have hfn : ComputableInPolyTime
      (fun p : CohBipQuery × (List (List ℕ) × ℕ) =>
        cohBipOutcome p.1.fr p.1.wraps p.1.pts p.1.c1 p.1.cQ p.1.w1 p.2.1 p.2.2)
      (encProd encCohBipQuery (encProd encTupleTable encUnary)) encSoJStepOut := by
    polytime [cohBipOutcome]
  exact hfn.comp ((encCohBipQuery_mk_polyTime hfr hw hpts hc1 hcQ hw1).prod (hw2.prod hg))

@[local fun_prop] private theorem computableInPolyTime_cohPartOutcome {γ : Type}
    {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wPart : γ → SoJWrapState} {pts col : γ → List ℕ}
    {blk : γ → List (List ℕ)}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wPart encIn encSoJWrapState)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hcol : ComputableInPolyTime col encIn (encList encUnary))
    (hblk : ComputableInPolyTime blk encIn encTupleTable) :
    ComputableInPolyTime (fun a => cohPartOutcome (fr a) (wPart a) (pts a) (col a) (blk a))
      encIn encSoJStepOut := by
  polytime [cohPartOutcome]

/-- `mergeStepOuts` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_mergeStepOuts {γ : Type} {encIn : γ ↪ List Bool}
    {outs : γ → List SoJStepOut}
    (ho : ComputableInPolyTime outs encIn (encList encSoJStepOut)) :
    ComputableInPolyTime (fun a => mergeStepOuts (outs a)) encIn encSoJStepOut := by
  polytime [mergeStepOuts]

@[ext] private structure CohSoJQuery where
  fr : BipSoJFrame
  wraps : SoJWrapState
  pts : List ℕ
  cQ : PairColoring
  c1Idx : List ℕ
  c2Idx : List ℕ
  deriving DecidableEq

private enc_structure encCohSoJQuery : CohSoJQuery where
  fr : encBipSoJFrame,
  wraps : encSoJWrapState,
  pts : (encList encUnary),
  cQ : encPairColoring,
  c1Idx : (encList encUnary),
  c2Idx : (encList encUnary)

/-- `cohSojStep` is computable in polynomial time (reusing `DesignPolyTime.colorCompList`). -/
@[fun_prop] theorem computableInPolyTime_cohSojStep {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState} {pts : γ → List ℕ}
    {cQ : γ → PairColoring} {c1Idx c2Idx : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hcQ : ComputableInPolyTime cQ encIn encPairColoring)
    (hc1 : ComputableInPolyTime c1Idx encIn (encList encUnary))
    (hc2 : ComputableInPolyTime c2Idx encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => cohSojStep (fr a) (wraps a) (pts a) (cQ a) (c1Idx a) (c2Idx a))
      encIn encSoJStepOut := by
  have hfn : ComputableInPolyTime
      (fun q : CohSoJQuery => cohSojStep q.fr q.wraps q.pts q.cQ q.c1Idx q.c2Idx)
      encCohSoJQuery encSoJStepOut := by
    polytime [cohSojStep, disconnList, offColsList, crossColsList, cohTwinOK]
  exact hfn.comp (encCohSoJQuery_mk_polyTime hfr hw hpts hcQ hc1 hc2)

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
