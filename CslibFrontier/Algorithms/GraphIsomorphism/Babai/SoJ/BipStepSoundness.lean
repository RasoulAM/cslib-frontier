/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.StepPolyTime

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD

/-!
# Semantic Soundness of the Bipartite Split-or-Johnson Step Engine

Proves semantic faithfulness, liveness, invariant preservation, Johnson cell-carrier disjointness,
and strict cell-count decrease for the bipartite (`kind = 1`) Split-or-Johnson step engine
(`StepPolyTime.contBStep`, `StepPolyTime.dlContStep`, and `StepPolyTime.bipartiteSojStep`; tracking
issue `https://github.com/cslib-community/cslib-frontier/issues/23324`).

Every branch of `Bipartite.bstep` is covered directly against the foundational `ChoiceTree`,
`Bipartite`, `DesignLemma`, and `CoherentConfig` theories:

* **No large twin-free degree**: emits the wrapped twin-partition leaf via `twinPartData`.
* **Exact binomial count**: emits the trimmed Johnson-scheme leaf via `johnsonData`, with
  `∀ a ∈ J.cells, Disjoint a J.carrier`.
* **Base case (`IsBase`)**: hands off to a `kind = 2` incremental enumeration frame.
* **Ray-Chaudhuri-Wilson `bigTwins` shrink**: `bigTwinsList` has length strictly less than
  `fr.cells.length`, so `pickSideData` strictly shrinks the cell count while preserving
  `BipFrameInv`.
* **Capped `d`-ary WL + Design Lemma + `2`-WL + coherent SoJ**: `goodListCapped` is nonempty by
  `design_lemma`, and every good tuple triggers `dlContStep_spec` -> `contBStep_spec` ->
  `cohSojStep_spec` or `pickSideThird_spec`.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.contBStep_spec`: soundness of `contBStep` on a
  `2`-WL-stabilized code coloring.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.dlContStep_spec`: soundness of `dlContStep` at any
  Design Lemma good list.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.bipartiteSojStep_spec`: complete five-branch
  semantic soundness and strict cell-count decrease for `bipartiteSojStep`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [BipartiteValid.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteValid.lean)
  and
  [StepProg.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJTree/StepProg.lean).
  Modified per Apache-2.0 Section 4(b): proved direct semantic faithfulness and soundness of the
  concrete `ComputableInPolyTime` bipartite step engine (`StepPolyTime.bipartiteSojStep`) against
  the foundational `ChoiceTree`, `Bipartite`, and `DesignLemma` theories, including Johnson
  cell-carrier disjointness and strict cell-count decrease.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. Coherent coloring helper -/

private theorem isCoh2On_range_of_isCoherent2 {C : PairColoring} {n : ℕ}
    (hn : C.numVerts = n) (hc : IsCoherent2 C.toFun) :
    IsCoh2On (Finset.range n) C.getColor := by
  let e : {u : ℕ // u ∈ Finset.range n} ≃ Fin C.numVerts :=
    { toFun := fun u => ⟨u.val, hn.symm ▸ mem_range.mp u.property⟩
      invFun := fun i => ⟨i.val, mem_range.mpr (hn ▸ i.isLt)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  rw [isCoh2On_iff]
  exact hc.comp_equiv e

/-! ### 2. Bipartite frame restriction and side selection -/

private theorem restrictBipFrame_bInv {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts js : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (hjs_nd : js.Nodup) (hjs_lt : ∀ j ∈ js, j < fr.cells.length)
    (htw : ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2) :
    BipFrameInv t (restrictBipFrame fr pts js)
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces } := by
  obtain ⟨_, hth, hcap, hpteq, hfameq, hcnd', hrel'⟩ :=
    restrictBipFrame_spec hinv.cells_nodup hjs_nd hjs_lt
  have hsub_fam := cellsOf_subset_famOf (m := fr.deg) hjs_lt
  refine ⟨hth.trans hinv.threshold_eq, hcap ▸ hinv.cap_ge, hpts_nd, hpts_lt, hcnd',
    fun s hs => (hinv.cells_disj_points s (hsub_fam (hfameq ▸ hs))).mono_right (hpteq ▸ hpts_sub),
    ⟨fun s hs => hinv.bInv.cells_ne s (hsub_fam (hfameq ▸ hs)),
      fun s hs s' hs' hne => hinv.bInv.cells_disj s (hsub_fam (hfameq ▸ hs))
        s' (hsub_fam (hfameq ▸ hs')) hne,
      (card_le_card (hfameq ▸ hsub_fam)).trans hinv.bInv.v_le,
      (card_le_card (hpteq ▸ hpts_sub)).trans hinv.bInv.v₁_le, fun (x : Fin fr.deg) hx => ?_⟩,
    hinv.wrapValid_restrict hpts_nd hpts_lt hpts_sub hpts_card⟩
  let A' : Fin fr.deg → Finset (Fin fr.deg) → Bool := (restrictBipFrame fr pts js).toRel
  have hbtc : bipTwinClass (setOf fr.deg pts)
      (famOf fr.deg (restrictBipFrame fr pts js).cells) A' x =
      bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x := by
    rw [hfameq]
    ext y
    simp only [mem_bipTwinClass]
    exact and_congr_right fun _ => forall₂_congr fun s hs => by
      change (restrictBipFrame fr pts js).toRel x s = (restrictBipFrame fr pts js).toRel y s ↔ _
      rw [hrel' x hs, hrel' y hs]
  have h1 := htw x (hpteq ▸ hx)
  have h2 := (card_le_card hpts_sub).trans hinv.bInv.v₁_le
  have hpt : (restrictBipFrame fr pts js).points = pts := rfl
  change (bipTwinClass (setOf fr.deg (restrictBipFrame fr pts js).points)
    (famOf fr.deg (restrictBipFrame fr pts js).cells) A' x).card ≤ t
  rw [hpt, hbtc]
  omega

private theorem length_range_filter_not_mem {n : ℕ} {s : List ℕ} (hnd : s.Nodup)
    (hlt : ∀ j ∈ s, j < n) :
    ((List.range n).filter fun j => !(decide (j ∈ s))).length = n - s.length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hsub : s.toFinset ⊆ Finset.range n := fun j hj =>
    mem_range.mpr (hlt j (List.mem_toFinset.mp hj))
  have heq : ((List.range n).filter fun j => !(decide (j ∈ s))).toFinset =
      Finset.range n \ s.toFinset := Finset.ext fun _ => by simp
  rw [heq, card_sdiff_of_subset hsub, Finset.card_range, List.toFinset_card_of_nodup hnd]

private theorem restrictBipFrame_stepOut_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts js : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (hjs_nd : js.Nodup) (hjs_lt : ∀ j ∈ js, j < fr.cells.length)
    (htw : ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2)
    {P : Prop} [Decidable P] (hP : P) :
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide P then ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, False) ∧
      ∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length = js.length := by
  dsimp only
  rw [ite_eq_left (decide_eq_true hP)]
  refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch hch => ?_⟩
  obtain rfl := List.mem_singleton.mp hch
  exact ⟨rfl, rfl, restrictBipFrame_bInv hinv hpts_nd hpts_lt hpts_sub hpts_card hjs_nd hjs_lt htw,
    List.length_map _⟩

private theorem pickSideData_nodup_lt (fr : BipSoJFrame) (pts : List ℕ) {js : List ℕ}
    (hnd : js.Nodup) (hlt : ∀ j ∈ js, j < fr.cells.length) :
    (pickSideData fr pts js).Nodup ∧
      (∀ j ∈ pickSideData fr pts js, j < fr.cells.length) ∧
      ((pickSideData fr pts js).length = js.length ∨
        (pickSideData fr pts js).length = fr.cells.length - js.length) := by
  dsimp only [pickSideData]
  split_ifs
  · exact ⟨hnd, hlt, Or.inl rfl⟩
  · exact ⟨List.nodup_range.filter _, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,
      Or.inr (length_range_filter_not_mem hnd hlt)⟩

private theorem pickSideData_twin_bound {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts js : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hjs_lt : ∀ j ∈ js, j < fr.cells.length) :
    ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells (pickSideData fr pts js))
        fr.toRel x).card < (setOf fr.deg pts).card + 2 := by
  rw [cellsOf_pickSideData hcnd hpts_nd hpts_lt hjs_lt, pickSide_eq]
  have hsub := cellsOf_subset_famOf (m := fr.deg) hjs_lt
  split_ifs with h
  · exact h
  · exact (bipTwinClass_split (by rwa [union_sdiff_of_subset hsub])).resolve_left h

private theorem pickSideThird_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts col : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv1 : 1 ≤ fr.cells.length)
    (hsmall : ∀ j < fr.cells.length,
      ((List.range fr.cells.length).filter fun k =>
        decide (col.getD k 0 = col.getD j 0)).length ≤ 2 * fr.cells.length / 3) :
    let js := pickSideData fr pts (selThirdData (List.range fr.cells.length) col)
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (3 * js.length ≤ 2 * fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  obtain ⟨hs_nd, hs_mem⟩ :=
    selThirdData_nodup_subset (col := col) (List.nodup_range (n := fr.cells.length))
  have hs_lt : ∀ j ∈ selThirdData (List.range fr.cells.length) col, j < fr.cells.length :=
    fun j hj => List.mem_range.mp (hs_mem j hj)
  have hall_k (k : ℕ) :
      ((List.range fr.cells.length).filter fun x => decide (col.getD x 0 = k)).length ≤
        2 * (List.range fr.cells.length).length / 3 := by
    by_cases he : ∃ j < fr.cells.length, col.getD j 0 = k
    · obtain ⟨j, hj, rfl⟩ := he
      simpa only [List.length_range] using hsmall j hj
    · rw [List.filter_eq_nil_iff.mpr fun x hx => by
        simp only [decide_eq_true_eq]
        exact fun h => he ⟨x, List.mem_range.mp hx, h⟩]
      simp
  obtain ⟨h1, h2⟩ := selThirdData_card_spec (by simp; omega) hall_k
  rw [List.length_range] at h1 h2
  obtain ⟨hjs_nd, hjs_lt, hjs_len⟩ := pickSideData_nodup_lt fr pts hs_nd hs_lt
  have h3 : 3 * (pickSideData fr pts (selThirdData (List.range fr.cells.length) col)).length ≤
      2 * fr.cells.length := by rcases hjs_len with e | e <;> omega
  obtain ⟨hf, hne, hl, hch⟩ := restrictBipFrame_stepOut_spec hinv hpts_nd hpts_lt hpts_sub hpts_card
    hjs_nd hjs_lt (pickSideData_twin_bound hinv.cells_nodup hpts_nd hpts_lt htf hs_lt) h3
  exact ⟨hf, hne, fun l h => (hl l h).elim, fun c hc =>
    let ⟨h1, h2, h3', h4⟩ := hch c hc
    ⟨h1, h2, h3', h4 ▸ h3, by omega⟩⟩

private theorem dominant_range_filter_eq {n k : ℕ} {f : ℕ → ℕ}
    (hk : n < 2 * k + 2) {j₀ : ℕ}
    (hbig : k < ((List.range n).filter fun z => decide (f z = f j₀)).length) :
    ((List.range n).filter fun y =>
      decide (k < ((List.range n).filter fun z => decide (f z = f y)).length)) =
      (List.range n).filter fun y => decide (f y = f j₀) := by
  have hcard (a : ℕ) : ((List.range n).filter fun z => decide (f z = a)).length =
      ((Finset.range n).filter fun z => f z = a).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    exact congrArg Finset.card (Finset.ext fun _ => by simp)
  have hdom := dominant_fiber_eq (S := Finset.range n) (f := f) (k := k)
    (by rwa [Finset.card_range]) (s₀ := j₀) (hcard (f j₀) ▸ hbig)
  refine List.filter_congr fun y hy => Bool.eq_iff_iff.mpr ?_
  have hmem := Finset.ext_iff.mp hdom y
  simp only [mem_filter, mem_range, List.mem_range.mp hy, true_and] at hmem
  simpa only [decide_eq_true_eq, hcard] using hmem

/-! ### 3. `2`-WL code coloring refinement and `contBStep` / `dlContStep` soundness -/

private theorem wl2Code_refines_quadrants {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts : List ℕ}
    (hplt : ∀ u ∈ pts, u < fr.deg) {Y : PairColoring} :
    let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
    let np := pts.length
    let nc := fr.cells.length
    (∀ i < np, ∀ j < nc, cQ.getColor i i ≠ cQ.getColor (np + j) (np + j)) ∧
    (∀ i < np, ∀ j < nc, ∀ i' < np, ∀ j' < nc,
      cQ.getColor i (np + j) = cQ.getColor i' (np + j') →
        fr.edge (pts.getD i 0) j = fr.edge (pts.getD i' 0) j') ∧
    (∀ j₁ < nc, ∀ j₂ < nc, ∀ k₁ < nc, ∀ k₂ < nc,
      cQ.getColor (np + j₁) (np + j₂) = cQ.getColor (np + k₁) (np + k₂) →
        Y.getColor j₁ j₂ = Y.getColor k₁ k₂) := by
  intro cQ np nc
  let Y_cell (s₁ s₂ : Finset (Fin fr.deg)) : ℕ :=
    Y.getColor ((fr.cells.map (setOf fr.deg)).idxOf s₁) ((fr.cells.map (setOf fr.deg)).idxOf s₂)
  have hidx {i : ℕ} (hi : i < nc) :
      (fr.cells.map (setOf fr.deg)).idxOf (setOf fr.deg (fr.cells.getD i [])) = i := by
    rw [List.getD_eq_getElem _ _ hi]
    have hm : setOf fr.deg fr.cells[i] = (fr.cells.map (setOf fr.deg))[i]'(by simpa using hi) := by
      simp
    rw [hm, List.Nodup.idxOf_getElem hcnd]
  have hbc (a b : Fin (np + nc)) := buildCodeColoring_toFun hcnd hplt Y (Y_cell := Y_cell)
    (fun i j hi hj => by simp only [Y_cell, hidx hi, hidx hj]) a b
  dsimp only at hbc
  have href {a b a' b' : ℕ} (ha : a < np + nc) (hb : b < np + nc)
      (ha' : a' < np + nc) (hb' : b' < np + nc)
      (he : cQ.getColor a b = cQ.getColor a' b') :
      (buildCodeColoring fr pts Y).getColor a b = (buildCodeColoring fr pts Y).getColor a' b' :=
    wl2Stabilize_refines (buildCodeColoring fr pts Y)
      (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) (u' := ⟨a', ha'⟩) (v' := ⟨b', hb'⟩) he
  refine ⟨fun i hi j hj he => ?_, fun i hi j hj i' hi' j' hj' he => ?_,
    fun j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ he => ?_⟩
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hbc ⟨i, by omega⟩ ⟨i, by omega⟩, hbc ⟨np + j, by omega⟩ ⟨np + j, by omega⟩] at h
    simp only [np, hi, show ¬ np + j < np by omega, ↓reduceDIte, code_eq, Sum.elim_inl,
      Sum.elim_inr] at h
    omega
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hbc ⟨i, by omega⟩ ⟨np + j, by omega⟩, hbc ⟨i', by omega⟩ ⟨np + j', by omega⟩] at h
    simp only [np, hi, hi', show ¬ np + j < np by omega, show ¬ np + j' < np by omega, ↓reduceDIte,
      code_eq, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel_left] at h
    rw [fr.toRel_cell hcnd _ hj, fr.toRel_cell hcnd _ hj'] at h
    dsimp only at h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
    cases h1 : fr.edge pts[i] j <;> cases h2 : fr.edge pts[i'] j' <;> simp_all
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hbc ⟨np + j₁, by omega⟩ ⟨np + j₂, by omega⟩,
      hbc ⟨np + k₁, by omega⟩ ⟨np + k₂, by omega⟩] at h
    simp only [np, show ¬ np + j₁ < np by omega, show ¬ np + j₂ < np by omega,
      show ¬ np + k₁ < np by omega, show ¬ np + k₂ < np by omega, ↓reduceDIte, code_eq,
      Sum.elim_inr, Nat.add_sub_cancel_left, Y_cell, hidx hj₁, hidx hj₂, hidx hk₁, hidx hk₂] at h
    omega

private theorem contBStep_not_isClique {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts : List ℕ}
    (hplt : ∀ u ∈ pts, u < fr.deg) {Y : PairColoring}
    (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {C₂ : List ℕ} (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    (hC₂_hom : ∀ j ∈ C₂, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j') (pts.length + j')) :
    ¬ IsClique (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
        (C₂.map (pts.length + ·)).toFinset := by
  have hYref := (wl2Code_refines_quadrants hcnd hplt (Y := Y)).2.2
  let C₂F : Finset (Fin fr.cells.length) := setOf fr.cells.length C₂
  obtain ⟨w₁, hw₁⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ C₂F) (subset_univ C)
    (by rw [card_univ, Fintype.card_fin, card_setOf_of_nodup hC₂_nd hC₂_lt]; omega)
  obtain ⟨hw₁₂, hw₁C⟩ := mem_inter.mp hw₁
  intro hcl
  have hle : C₂F.card ≤ (C.filter fun w => w ∈ C₂F).card := card_le_card fun w hw =>
    mem_filter.mpr ⟨(hCcls w₁ hw₁C w).mpr (hYref w.val w.isLt w.val w.isLt w₁.val w₁.isLt
      w₁.val w₁.isLt (hC₂_hom w.val (mem_setOf.mp hw) w₁.val (mem_setOf.mp hw₁₂))), hw⟩
  have hC_le : C.card ≤ fr.cells.length := (card_le_univ C).trans_eq (Fintype.card_fin _)
  have hC₂F_card : C₂F.card = C₂.length := card_setOf_of_nodup hC₂_nd hC₂_lt
  refine ((hY_coh.comp_equiv (Fin.castOrderIso hY_n.symm).toEquiv).isCoh2On_univ.subset
      (subset_univ C) fun w hw w' _ e => (hCcls w hw w').mpr e.symm).not_isClique_of_large
    (isHomog_iff.mpr fun w hw w' hw' => ((hCcls w hw w').mp hw').symm)
    hnc (filter_subset (fun w => w ∈ C₂F) C) (by omega) <|
    isClique_iff.mpr fun a ha b hb a' ha' b' hb' hab ha'b' => ?_
  have hmem {w : Fin fr.cells.length} (hw : w ∈ C.filter fun w => w ∈ C₂F) :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (f := (pts.length + ·))
      (mem_setOf.mp (mem_filter.mp hw).2))
  exact hYref a.val a.isLt b.val b.isLt a'.val a'.isLt b'.val b'.isLt
    (isClique_iff.mp hcl _ (hmem ha) _ (hmem hb) _ (hmem ha') _ (hmem hb')
      (fun h => hab (Fin.ext (by omega))) (fun h => ha'b' (Fin.ext (by omega))))

private theorem contBStep_cohHyp {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts : List ℕ}
    (hplt : ∀ u ∈ pts, u < fr.deg) {Y : PairColoring}
    {C₁Idx C₂ : List ℕ}
    (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    {i₀ : ℕ} (hmemC₁ : ∀ i < pts.length, i ∈ C₁Idx ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i i =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i₀ i₀)
    {j₀ : ℕ} (hmemC₂ : ∀ j < fr.cells.length, j ∈ C₂ ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j₀) (pts.length + j₀))
    (hnc : ∃ i ∈ C₁Idx, ∃ j ∈ C₂, ∃ i' ∈ C₁Idx, ∃ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) ≠
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j'))
    (hncl : ¬ IsClique (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
      (C₂.map (pts.length + ·)).toFinset) :
    CohHyp C₁Idx.toFinset (C₂.map (pts.length + ·)).toFinset
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor := by
  have hsep := (wl2Code_refines_quadrants hcnd hplt (Y := Y)).1
  have hcohU := isCoh2On_range_of_isCoherent2
    (wl2Stabilize_numVerts (buildCodeColoring fr pts Y)) (isCoherent2_wl2Stabilize _)
  have hsub : C₁Idx.toFinset ∪ (C₂.map (pts.length + ·)).toFinset ⊆
      Finset.range (pts.length + fr.cells.length) := fun u hu => by
    rcases mem_union.mp hu with h1 | h2
    · exact mem_range.mpr (by have := hC₁_lt u (List.mem_toFinset.mp h1); omega)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      exact mem_range.mpr (by have := hC₂_lt j hj; omega)
  obtain ⟨i₁, hi₁, j₁, hj₁, i₂, hi₂, j₂, hj₂, hne⟩ := hnc
  refine ⟨hcohU.subset hsub fun u hu v hv he => ?_,
    isHomog_iff.mpr fun a ha b hb =>
      ((hmemC₁ a (hC₁_lt a (List.mem_toFinset.mp ha))).mp (List.mem_toFinset.mp ha)).trans
        ((hmemC₁ b (hC₁_lt b (List.mem_toFinset.mp hb))).mp (List.mem_toFinset.mp hb)).symm,
    isHomog_iff.mpr fun a ha b hb => by
      obtain ⟨ja, hja, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨jb, hjb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact ((hmemC₂ ja (hC₂_lt ja hja)).mp hja).trans ((hmemC₂ jb (hC₂_lt jb hjb)).mp hjb).symm,
    fun a ha b hb => let ⟨j, hj, hb⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      hb ▸ hsep a (hC₁_lt a (List.mem_toFinset.mp ha)) j (hC₂_lt j hj),
    ⟨i₁, List.mem_toFinset.mpr hi₁, pts.length + j₁,
      List.mem_toFinset.mpr (List.mem_map_of_mem hj₁),
      i₂, List.mem_toFinset.mpr hi₂, pts.length + j₂,
      List.mem_toFinset.mpr (List.mem_map_of_mem hj₂), hne⟩, hncl⟩
  have hvlt := mem_range.mp hv
  dsimp only [buildCodeColoring] at hvlt
  rcases mem_union.mp hu with h1 | h2
  · have hu' := List.mem_toFinset.mp h1
    by_cases hvp : v < pts.length
    · exact mem_union_left _ (List.mem_toFinset.mpr ((hmemC₁ v hvp).mpr
        (he.symm.trans ((hmemC₁ u (hC₁_lt u hu')).mp hu'))))
    · exact absurd (by simpa [show pts.length + (v - pts.length) = v by omega] using he)
        (hsep u (hC₁_lt u hu') (v - pts.length) (by omega))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    by_cases hvp : v < pts.length
    · exact absurd he.symm (hsep v hvp j (hC₂_lt j hj))
    · refine mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨v - pts.length, (hmemC₂ (v - pts.length) (by omega)).mpr ?_, by omega⟩))
      rw [show pts.length + (v - pts.length) = v by omega]
      exact he.symm.trans ((hmemC₂ j (hC₂_lt j hj)).mp hj)

private theorem contBStep_const_twin_bound {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {Y : PairColoring} {C₁Idx C₂ : List ℕ}
    (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length) (hC₁_big : t < C₁Idx.length)
    (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
    ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2 := by
  intro js
  have hsubC₂ := cellsOf_subset_famOf (m := fr.deg) hC₂_lt
  rcases bipTwinClass_split (V₁ := setOf fr.deg pts) (C := cellsOf fr.deg fr.cells C₂)
      (C' := cellsOf fr.deg fr.cells js) (A := fr.toRel)
      (by rw [cellsOf_compl_eq_sdiff hinv.cells_nodup hC₂_lt, union_sdiff_of_subset hsubC₂]
          exact htf) with h1 | h2
  · exfalso
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil C₁Idx (by intro h; simp [h] at hC₁_big)
    have hmem_pt {i : ℕ} (hi : i < pts.length) : pts.getD i 0 ∈ pts :=
      List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi
    let x₀ : Fin fr.deg := ⟨pts.getD i₀ 0, hpts_lt _ (hmem_pt (hC₁_lt i₀ hi₀))⟩
    have hAref := (wl2Code_refines_quadrants hinv.cells_nodup hpts_lt (Y := Y)).2.1
    have hle : C₁Idx.length ≤
        (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells C₂) fr.toRel x₀).card := by
      have hsub : setOf fr.deg (C₁Idx.map fun i => pts.getD i 0) ⊆
          bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells C₂) fr.toRel x₀ := fun y hy => by
        obtain ⟨i, hi, hiy⟩ := List.mem_map.mp (mem_setOf.mp hy)
        refine mem_bipTwinClass.mpr ⟨mem_setOf.mpr (hiy ▸ hmem_pt (hC₁_lt i hi)), fun s hs => ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
        rw [fr.toRel_cell hinv.cells_nodup _ (hC₂_lt j hj),
          fr.toRel_cell hinv.cells_nodup _ (hC₂_lt j hj), ← hiy]
        exact (hAref i (hC₁_lt i hi) j (hC₂_lt j hj) i₀ (hC₁_lt i₀ hi₀) j (hC₂_lt j hj)
          (hconst i hi j hj i₀ hi₀ j hj)).symm
      exact (cohMapSub_spec hpts_nd hpts_lt hC₁_nd hC₁_lt).2.2.2 ▸ card_le_card hsub
    have hpts_le : (setOf fr.deg pts).card ≤ 2 * t := (card_le_card hpts_sub).trans hinv.bInv.v₁_le
    have := h1 x₀ (mem_setOf.mpr (hmem_pt (hC₁_lt i₀ hi₀)))
    omega
  · exact h2

private theorem contBStep_const_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv1 : 1 ≤ fr.cells.length) {Y : PairColoring}
    {C₁Idx C₂ : List ℕ} (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length)
    (hC₁_big : t < C₁Idx.length) (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    (hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (3 * js.length ≤ 2 * fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  have hjs_len := length_range_filter_not_mem hC₂_nd hC₂_lt
  have h3 : 3 * ((List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))).length ≤
      2 * fr.cells.length := by omega
  obtain ⟨hf, hne, hl, hch⟩ := restrictBipFrame_stepOut_spec hinv hpts_nd hpts_lt hpts_sub hpts_card
    (List.nodup_range.filter _) (fun _ hj => List.mem_range.mp (List.mem_filter.mp hj).1)
    (contBStep_const_twin_bound hinv hpts_nd hpts_lt hpts_sub htf hC₁_nd hC₁_lt hC₁_big
      hC₂_lt hconst) h3
  exact ⟨hf, hne, fun l h => (hl l h).elim, fun c hc =>
    let ⟨h1, h2, h3', h4⟩ := hch c hc
    ⟨h1, h2, h3', h4 ▸ h3, by omega⟩⟩

private theorem contBStep_empty_C1_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts col₁ : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (hsmall : ∀ i < pts.length,
      ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i 0)).length ≤ t) :
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let leaf : SoJLeaf := applyWraps fr.deg w' (SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg pts
      ((List.range fr.deg).map fun u => if decide (u ∈ pts) then col₁.getD (pts.idxOf u) 0 else 0)))
    !leaf.isJohnson = true ∧
      ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) := by
  refine ⟨by simp [applyWraps], hinv.wrapValid_restrict hpts_nd hpts_lt hpts_sub hpts_card _ ?_⟩
  rw [SoJLeaf.toSplitJohnsonOutAt_ofPart, ValidOut, SoJPartData.toColoredPartitionAt_ofColoring]
  refine isColoredPartition_ofColoring fun x hx => ?_
  have hle_i := hsmall (pts.idxOf x.val) (List.idxOf_lt_length_iff.mpr (mem_setOf.mp hx))
  refine (Finset.card_le_card_of_injOn (fun y => pts.idxOf y.val) (fun y hy => ?_)
    ((pts_idxOf_injOn fr.deg pts).mono (filter_subset _ _))).trans
    (by rwa [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hle_i)
  obtain ⟨hypts, hycol⟩ := mem_filter.mp hy
  rw [getD_range_map_idxOf (fun k => col₁.getD k 0) 0 (mem_setOf.mp hypts),
    getD_range_map_idxOf (fun k => col₁.getD k 0) 0 (mem_setOf.mp hx)] at hycol
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr (List.idxOf_lt_length_iff.mpr (mem_setOf.mp hypts)), decide_eq_true hycol⟩)

private theorem contBStep_nonconst_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points)
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {C₁Idx C₂ : List ℕ} (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length)
    (hC₁_big : t < C₁Idx.length) (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    {i₀ j₀ : ℕ}
    (hmemC₁ : ∀ i < pts.length, i ∈ C₁Idx ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i i =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i₀ i₀)
    (hmemC₂ : ∀ j < fr.cells.length, j ∈ C₂ ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j₀) (pts.length + j₀))
    (hconst : ∃ i ∈ C₁Idx, ∃ j ∈ C₂, ∃ i' ∈ C₁Idx, ∃ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) ≠
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let out := cohSojStep fr wraps pts (wl2Stabilize (buildCodeColoring fr pts Y))
      C₁Idx (C₂.map (pts.length + ·))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  have hncl := contBStep_not_isClique hinv.cells_nodup hpts_lt hY_n hY_coh hCt hCcls hnc
    hC₂_nd hC₂_lt hC₂_big fun j hj j' hj' =>
    ((hmemC₂ j (hC₂_lt j hj)).mp hj).trans ((hmemC₂ j' (hC₂_lt j' hj')).mp hj').symm
  exact cohSojStep_spec hinv hpts_nd hpts_lt hpts_sub (wl2Stabilize_numVerts _)
    hC₁_nd hC₁_lt hC₁_big (hC₂_nd.map fun _ _ e => by omega)
    (fun _ hu => by obtain ⟨_, _, e⟩ := List.mem_map.mp hu; omega)
    (fun _ hu => by obtain ⟨j, hj, e⟩ := List.mem_map.mp hu; have := hC₂_lt j hj; omega)
    (contBStep_cohHyp hinv.cells_nodup hpts_lt hC₁_lt hC₂_lt hmemC₁ hmemC₂ hconst hncl)

private theorem contBStep_large_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {j₀ : ℕ} (hj₀ : j₀ < fr.cells.length)
    (hbig₂ : 2 * fr.cells.length / 3 < ((List.range fr.cells.length).filter fun k =>
      decide (((List.range fr.cells.length).map fun j =>
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
          (pts.length + j) (pts.length + j)).getD k 0 =
        ((List.range fr.cells.length).map fun j =>
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
          (pts.length + j) (pts.length + j)).getD j₀ 0)).length) :
    let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
    let col₁ := (List.range pts.length).map fun i => cQ.getColor i i
    let col₂ := (List.range fr.cells.length).map fun j =>
      cQ.getColor (pts.length + j) (pts.length + j)
    let C₁Idx := (List.range pts.length).filter fun i =>
      decide (fr.threshold < ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i 0)).length)
    let C₂ := (List.range fr.cells.length).filter fun j =>
      decide (2 * fr.cells.length / 3 < ((List.range fr.cells.length).filter fun k =>
        decide (col₂.getD k 0 = col₂.getD j 0)).length)
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if C₁Idx.isEmpty then
        let colPts := (List.range fr.deg).map fun u =>
          if decide (u ∈ pts) then col₁.getD (pts.idxOf u) 0 else 0
        ⟨[applyWraps fr.deg w' (SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg pts colPts))],
          [], false⟩
      else if C₁Idx.all fun i => C₂.all fun j => C₁Idx.all fun i' => C₂.all fun j' =>
          decide (cQ.getColor i (pts.length + j) = cQ.getColor i' (pts.length + j')) then
        let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
        if decide (3 * js.length ≤ 2 * fr.cells.length) then
          ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
        else ⟨[], [], true⟩
      else cohSojStep fr wraps pts cQ C₁Idx (C₂.map (pts.length + ·))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  intro cQ col₁ col₂ C₁Idx C₂ w'
  have hcol {n : ℕ} (f : ℕ → ℕ) {k : ℕ} (hk : k < n) :
      ((List.range n).map f).getD k 0 = f k := by
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  have hC₂_eq : C₂ = (List.range fr.cells.length).filter fun j =>
      decide (col₂.getD j 0 = col₂.getD j₀ 0) :=
    dominant_range_filter_eq (n := fr.cells.length) (k := 2 * fr.cells.length / 3)
      (f := fun j => col₂.getD j 0) (by omega) hbig₂
  have hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length := fun _ hj =>
    List.mem_range.mp (List.mem_filter.mp hj).1
  by_cases hC₁e : C₁Idx = []
  · rw [ite_eq_left (by simp only [hC₁e, List.isEmpty_nil])]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun _ h => ?_, (fun _ h => nomatch h)⟩
    refine List.mem_singleton.mp h ▸ contBStep_empty_C1_spec hinv hpts_nd hpts_lt hpts_sub hpts_card
      fun i hi => ?_
    have hnot : i ∉ C₁Idx := by simp [hC₁e]
    simpa only [C₁Idx, List.mem_filter, List.mem_range, hi, true_and, decide_eq_true_eq,
      not_lt, hinv.threshold_eq] using hnot
  · rw [ite_eq_right (by simp only [List.isEmpty_iff, hC₁e, not_false_eq_true])]
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil C₁Idx hC₁e
    have hi₀_lt : i₀ < pts.length := List.mem_range.mp (List.mem_filter.mp hi₀).1
    have hbig₁ : t < ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i₀ 0)).length :=
      hinv.threshold_eq ▸ of_decide_eq_true (List.mem_filter.mp hi₀).2
    have hpts_le : pts.length ≤ 2 * t :=
      card_setOf_of_nodup hpts_nd hpts_lt ▸ (card_le_card hpts_sub).trans hinv.bInv.v₁_le
    have hC₁_eq : C₁Idx = (List.range pts.length).filter fun i =>
        decide (col₁.getD i 0 = col₁.getD i₀ 0) := by
      simpa only [C₁Idx, hinv.threshold_eq] using dominant_range_filter_eq (k := t) (by omega) hbig₁
    have hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length := fun _ hi =>
      List.mem_range.mp (List.mem_filter.mp hi).1
    have hC₁_big : t < C₁Idx.length := hC₁_eq.symm ▸ hbig₁
    have hC₂_big : 2 * fr.cells.length / 3 < C₂.length := hC₂_eq.symm ▸ hbig₂
    by_cases hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
        cQ.getColor i (pts.length + j) = cQ.getColor i' (pts.length + j')
    · rw [ite_eq_left (by simp only [List.all_eq_true, decide_eq_true_eq]; exact hconst)]
      exact contBStep_const_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf (by omega)
        (List.nodup_range.filter _) hC₁_lt hC₁_big (List.nodup_range.filter _) hC₂_lt
        hC₂_big hconst
    · rw [ite_eq_right (by simp only [List.all_eq_true, decide_eq_true_eq]; exact hconst)]
      push Not at hconst
      exact contBStep_nonconst_spec hinv hpts_nd hpts_lt hpts_sub hY_n hY_coh hCt hCcls hnc
        (List.nodup_range.filter _) hC₁_lt hC₁_big (List.nodup_range.filter _) hC₂_lt
        hC₂_big
        (fun i hi => by
          rw [hC₁_eq, List.mem_filter, List.mem_range, decide_eq_true_eq,
            hcol _ hi, hcol _ hi₀_lt]
          exact ⟨And.right, And.intro hi⟩)
        (fun j hj => by
          rw [hC₂_eq, List.mem_filter, List.mem_range, decide_eq_true_eq,
            hcol _ hj, hcol _ hj₀]
          exact ⟨And.right, And.intro hj⟩)
        hconst

/-- Complete semantic soundness for `contBStep` on a `2`-WL-stabilized code coloring
`wl2Stabilize (buildCodeColoring fr pts Y)`. -/
theorem contBStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C) :
    let out := contBStep fr wraps pts (wl2Stabilize (buildCodeColoring fr pts Y))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  have hv1 : 1 ≤ fr.cells.length := by
    have := (card_le_univ C).trans_eq (Fintype.card_fin _)
    omega
  let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
  let col₂ := (List.range fr.cells.length).map fun j =>
    cQ.getColor (pts.length + j) (pts.length + j)
  dsimp only [contBStep]
  by_cases hsmall : ((List.range fr.cells.length).all fun j =>
      decide (((List.range fr.cells.length).filter fun k =>
        decide (col₂.getD k 0 = col₂.getD j 0)).length ≤ 2 * fr.cells.length / 3)) = true
  · rw [ite_eq_left hsmall]
    exact pickSideThird_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv1 fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp hsmall j (List.mem_range.mpr hj))
  · rw [ite_eq_right hsmall]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsmall
    push Not at hsmall
    obtain ⟨j₀, hj₀, hbig₂⟩ := hsmall
    exact contBStep_large_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hY_n hY_coh
      hCt hCcls hnc hj₀ hbig₂

/-- Complete semantic soundness for `dlContStep` at any Design Lemma good list `xs`. -/
theorem dlContStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv1 : 1 ≤ fr.cells.length) {d : ℕ} {W : List ℕ}
    (hWcoh : IsCoherent (decodeTupleCol fr.cells.length d fr.tupleCap W))
    {xs : List (Fin fr.cells.length)}
    (hgood : DesignGood (decodeTupleCol fr.cells.length d fr.tupleCap W)
      (2 * fr.cells.length / 3) xs) :
    let out := dlContStep fr wraps pts d W (xs.map Fin.val)
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  let s1 := skel1List fr.cells.length d fr.tupleCap W (xs.map Fin.val)
  dsimp only [dlContStep]
  cases hsmall : (List.range fr.cells.length).all fun j =>
      decide (((List.range fr.cells.length).filter fun k =>
        decide (s1.getD k 0 = s1.getD j 0)).length ≤ 2 * fr.cells.length / 3) with
  | true =>
    simp only [ite_true]
    exact pickSideThird_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv1 fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp hsmall j (List.mem_range.mpr hj))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hnotall : ¬ ∀ u : Fin fr.cells.length,
        (cls1 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs u).card ≤
          2 * fr.cells.length / 3 := fun hall => Bool.false_ne_true (hsmall ▸
      List.all_eq_true.mpr fun j hj => decide_eq_true
        ((skel1List_fiber_length_eq_card_cls1 W xs ⟨j, List.mem_range.mp hj⟩).trans_le
          (hall ⟨j, List.mem_range.mp hj⟩)))
    obtain ⟨hlen, u₀, hu₀, hnc⟩ := (designGood_iff.mp hgood).resolve_left hnotall
    let Y := skel2PairColoring fr.cells.length d fr.tupleCap W (xs.map Fin.val)
    have hYfun : Y.toFun = skel2 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs :=
      funext fun a => funext fun b => skel2PairColoring_toFun W xs a b
    have hYcoh : IsCoherent2 Y.toFun := hYfun ▸ isCoherent2_skel2 hWcoh hlen
    have hfun' : (fun a b : Fin fr.cells.length => Y.toFun (a.cast rfl) (b.cast rfl)) =
        skel2 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs :=
      funext fun a => funext fun b => by
        simp only [Fin.cast_refl, hYfun]
        rfl
    exact contBStep_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf (Y := Y) rfl hYcoh hu₀
      (fun w hw w' => by
        change w' ∈ cls1 _ xs u₀ ↔ Y.toFun w' w' = Y.toFun w w
        simp only [hYfun, mem_cls1, skel2_self] at hw ⊢
        rw [hw])
      (hfun'.symm ▸ hnc)

/-! ### 4. Ray-Chaudhuri-Wilson `bigTwins` shrink and `bipartiteSojStep` soundness -/

private noncomputable def bipStep_cellEquiv {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) :
    Fin fr.cells.length ≃ famOf fr.deg fr.cells where
  toFun i := ⟨setOf fr.deg (fr.cells.getD i.val []),
    mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ i.isLt ▸ List.getElem_mem i.isLt, rfl⟩⟩
  invFun s :=
    let c := (mem_famOf.mp s.property).choose
    ⟨fr.cells.idxOf c, List.idxOf_lt_length_iff.mpr (mem_famOf.mp s.property).choose_spec.1⟩
  left_inv i := Fin.ext (by
    dsimp only
    have hmem : setOf fr.deg (fr.cells.getD i.val []) ∈ famOf fr.deg fr.cells :=
      mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ i.isLt ▸ List.getElem_mem i.isLt, rfl⟩
    have hspec := (mem_famOf.mp hmem).choose_spec
    set c := (mem_famOf.mp hmem).choose
    have hc : fr.cells.idxOf c < fr.cells.length := List.idxOf_lt_length_iff.mpr hspec.1
    have heq : (fr.cells.map (setOf fr.deg))[fr.cells.idxOf c]'(by simpa using hc) =
        (fr.cells.map (setOf fr.deg))[i.val]'(by simp) := by
      simp only [List.getElem_map, List.getElem_idxOf hc]
      rw [← List.getD_eq_getElem _ _ i.isLt]
      exact hspec.2
    exact (List.Nodup.getElem_inj_iff hcnd).mp heq)
  right_inv s := Subtype.ext (by
    dsimp only
    have hspec := (mem_famOf.mp s.property).choose_spec
    set c := (mem_famOf.mp s.property).choose
    have hc : fr.cells.idxOf c < fr.cells.length := List.idxOf_lt_length_iff.mpr hspec.1
    rw [List.getD_eq_getElem _ _ hc, List.getElem_idxOf hc]
    exact hspec.2)

private theorem bipStep_fOf_eq {fr : BipSoJFrame} (hcnd : (fr.cells.map (setOf fr.deg)).Nodup)
    (d₁ : ℕ) (x : Fin fr.deg) :
    let eV := bipStep_cellEquiv hcnd
    ((univ : Finset (Fin fr.cells.length)).filter fun j =>
      j.val ∈ (List.range fr.cells.length).filter fun j =>
        if decide (fr.cells.length < 2 * d₁) then !(fr.edge x.val j) else fr.edge x.val j).image
      (fun j => (eV j).val) = fOf (famOf fr.deg fr.cells) fr.toRel d₁ x := by
  intro eV
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hcnd, List.length_map]
  ext c
  simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_filter, List.mem_range,
    fOf_eq, hvc]
  have hrel_symm (hcm : c ∈ famOf fr.deg fr.cells) :
      fr.edge x.val (eV.symm ⟨c, hcm⟩).val = fr.toRel x c := by
    have h1 := fr.toRel_cell hcnd x (eV.symm ⟨c, hcm⟩).isLt
    have h2 : setOf fr.deg (fr.cells.getD (eV.symm ⟨c, hcm⟩).val []) = c :=
      congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)
    exact (h2 ▸ h1).symm
  by_cases hc : fr.cells.length < 2 * d₁
  · simp only [hc, decide_true, ↓reduceIte, Bool.not_eq_true', mem_sdiff, mem_nbr, not_and,
      Bool.not_eq_true]
    exact ⟨fun ⟨j, ⟨_, he⟩, hjc⟩ => ⟨hjc ▸ (eV j).property, fun _ => by
        rw [← hjc]
        exact (fr.toRel_cell hcnd x j.isLt).trans he⟩,
      fun ⟨hcm, hnf⟩ => ⟨eV.symm ⟨c, hcm⟩, ⟨(eV.symm ⟨c, hcm⟩).isLt,
        (hrel_symm hcm).trans (hnf hcm)⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)⟩⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, mem_nbr]
    exact ⟨fun ⟨j, ⟨_, he⟩, hjc⟩ => ⟨hjc ▸ (eV j).property, by
        rw [← hjc]
        exact (fr.toRel_cell hcnd x j.isLt).trans he⟩,
      fun ⟨hcm, he⟩ => ⟨eV.symm ⟨c, hcm⟩, ⟨(eV.symm ⟨c, hcm⟩).isLt,
        (hrel_symm hcm).trans he⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)⟩⟩

private theorem tfDegD_props {fr : BipSoJFrame} (hpnd : fr.points.Nodup)
    (hplt : ∀ u ∈ fr.points, u < fr.deg) (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) (d₁ : ℕ) :
    (tfDegD fr d₁).Nodup ∧
      (∀ u ∈ tfDegD fr d₁, u < fr.deg) ∧
      setOf fr.deg (tfDegD fr d₁) =
        tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁ ∧
      (tfDegD fr d₁).length =
        (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).card ∧
      setOf fr.deg (tfDegD fr d₁) ⊆ setOf fr.deg fr.points := by
  have hnd : (tfDegD fr d₁).Nodup := hpnd.filter _
  have hlt : ∀ u ∈ tfDegD fr d₁, u < fr.deg := fun u hu => hplt u (List.mem_filter.mp hu).1
  have heq := setOf_tfDegD_eq hpnd hplt hcnd d₁
  exact ⟨hnd, hlt, heq, (card_setOf_of_nodup hnd hlt).symm.trans (congrArg Finset.card heq),
    heq ▸ fun _ h => (mem_tfDeg.mp h).1⟩

private theorem bipStep_daryCol_eq {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {d₁ d : ℕ}
    (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap) :
    let eV := bipStep_cellEquiv hcnd
    let hyperedges := ((tfDegD fr d₁).map fun x => (List.range fr.cells.length).filter fun j =>
      if decide (fr.cells.length < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
        fun a b => decide (a = b)
    ∀ x : Fin d → Fin fr.cells.length,
      decodeTupleCol fr.cells.length d fr.tupleCap
        (daryColList fr.cells.length d fr.tupleCap hyperedges) x =
      daryCol (famOf fr.deg fr.cells)
        ((tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
          (fOf (famOf fr.deg fr.cells) fr.toRel d₁)) d (eV ∘ x) := by
  intro eV hyperedges x
  obtain ⟨_, hpts_lt, hpts_eq, _, _⟩ := tfDegD_props hpnd hplt hcnd d₁
  have hH_nd : (hyperedges.map fun h =>
      (univ : Finset (Fin fr.cells.length)).filter fun j => j.val ∈ h).Nodup :=
    List.Nodup.map_on (fun _ ha _ hb heq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp ha)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hb)
      exact List.filter_congr fun j hj => Bool.eq_iff_iff.mpr <| by
        simpa [List.mem_range.mp hj] using
          eq_iff_iff.mp (congrArg (⟨j, List.mem_range.mp hj⟩ ∈ ·) heq))
      (List.nodup_eraseDupsBy_eq _)
  have hH_img : ((hyperedges.map fun h =>
      (univ : Finset (Fin fr.cells.length)).filter fun j => j.val ∈ h).toFinset.image
      fun e => e.image fun j => (eV j).val) =
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
        (fOf (famOf fr.deg fr.cells) fr.toRel d₁) := Finset.ext fun _ => by
    simp only [mem_image, List.mem_toFinset, List.mem_map, hyperedges,
      List.mem_eraseDupsBy_eq, ← hpts_eq, mem_setOf]
    exact ⟨fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hE⟩ =>
        ⟨⟨u, hpts_lt u hu⟩, hu, (bipStep_fOf_eq hcnd d₁ ⟨u, hpts_lt u hu⟩).symm.trans hE⟩,
      fun ⟨u, hu, hE⟩ => ⟨_, ⟨_, ⟨u.val, hu, rfl⟩, rfl⟩, (bipStep_fOf_eq hcnd d₁ u).trans hE⟩⟩
  have hval_inj : Function.Injective (fun j : Fin fr.cells.length => (eV j).val) :=
    Subtype.val_injective.comp eV.injective
  rw [decodeTupleCol_daryColList hcap_le hH_nd rfl, daryCol_eq]
  refine if_congr (by simpa [Function.comp_def, image_image] using
      (congrArg (· = d) (card_image_of_injective (univ.image x) hval_inj).symm).to_iff) ?_ rfl
  rw [← hH_img, filter_image, card_image_of_injective _ fun _ _ h => Finset.ext fun a => by
    simpa [hval_inj.eq_iff] using congrArg ((eV a).val ∈ ·) h]
  refine congrArg (1 + Finset.card ·) (Finset.filter_congr fun _ _ => ?_)
  simp [subset_iff, hval_inj.eq_iff]

private theorem bipStep_bigTwins_card_eq {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {d : ℕ} {cd : List ℕ}
    {H : Finset (Finset (Finset (Fin fr.deg)))}
    (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap)
    (hcol_eq : ∀ x : Fin d → Fin fr.cells.length,
      decodeTupleCol fr.cells.length d fr.tupleCap cd x =
        daryCol (famOf fr.deg fr.cells) H d (bipStep_cellEquiv hcnd ∘ x)) :
    (bigTwinsList fr.cells.length d fr.tupleCap cd).length =
      (bigTwins (famOf fr.deg fr.cells) (daryCol (famOf fr.deg fr.cells) H d)).card := by
  let eV := bipStep_cellEquiv hcnd
  have htw_card (u : Fin fr.cells.length) :
      (univ.filter fun w => IsTwin (decodeTupleCol fr.cells.length d fr.tupleCap cd) u w).card =
      (univ.filter fun w => IsTwin (daryCol (famOf fr.deg fr.cells) H d) (eV u) w).card := by
    rw [show decodeTupleCol fr.cells.length d fr.tupleCap cd =
      fun x => daryCol (famOf fr.deg fr.cells) H d (eV ∘ x) from funext hcol_eq]
    exact card_equiv eV fun _ => by
      simp only [mem_filter, mem_univ, true_and, isTwin_comp_equiv_iff]
  rw [← card_setOf_of_nodup (nodup_bigTwinsList fr.cells.length d fr.tupleCap cd)
      (fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1), bigTwins_eq, card_map]
  exact card_equiv eV fun u => by
    simp only [mem_setOf, mem_bigTwinsList_iff hcap_le cd, u.isLt, true_and, mem_filter,
      mem_univ, card_famOf_of_nodup hcnd, htw_card u, Fin.eta, exists_const]

private theorem bipStep_bigTwins_card_lt {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {d₁ : ℕ}
    (hd₁ : d₁ ∈ bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel)
    (hJ : (tfDegD fr d₁).length ≠ fr.cells.length.choose (sOf fr.cells.length d₁))
    (hnb : ¬ IsBase t fr.cells.length) :
    let v := fr.cells.length
    let pts := tfDegD fr d₁
    let d := arity v (sOf v d₁) pts.length
    let hyperedges := (pts.map fun x => (List.range v).filter fun j =>
      if decide (v < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
        fun a b => decide (a = b)
    6 ≤ v ∧ 1 ≤ d ∧ v ^ d ≤ fr.tupleCap ∧
      (bigTwinsList v d fr.tupleCap (daryColList v d fr.tupleCap hyperedges)).length < v := by
  have hvc := card_famOf_of_nodup hinv.cells_nodup
  obtain ⟨_, _, hpts_eq, hpts_len, htf_sub⟩ :=
    tfDegD_props hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁
  have hv6 : 6 ≤ fr.cells.length := hvc ▸ six_le_of_not_isBase hinv.bInv (hvc.symm ▸ hnb)
  have hd2 := hvc ▸ hpts_len.symm ▸ two_le_arity hinv.bInv (hvc.symm ▸ hnb) hd₁
  have hcap_le := (pow_arity_le (s := sOf fr.cells.length d₁) (by omega) (hvc ▸ hinv.bInv.v_le)
    (hpts_len.symm ▸ hpts_eq ▸ (card_le_card htf_sub).trans hinv.bInv.v₁_le)).trans hinv.cap_ge
  refine ⟨hv6, by omega, hcap_le, ?_⟩
  rw [bipStep_bigTwins_card_eq hinv.cells_nodup hcap_le
    (bipStep_daryCol_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup hcap_le)]
  have hlt := bigTwins_card_lt hinv.bInv (hvc.symm ▸ hnb) hd₁
    (by simpa only [hvc, ← hpts_len] using hJ)
  rwa [hvc, ← hpts_len] at hlt

private theorem bipStep_johnson_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps)
    (hbd : (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).Nonempty)
    (hJ : (tfDegD fr ((bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells)
        fr.toRel).min' hbd)).length =
      fr.cells.length.choose (sOf fr.cells.length
        ((bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd))) :
    let d₁ := (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd
    let leaf := applyWraps fr.deg wraps (SoJLeaf.ofJohnson (johnsonData fr (tfDegD fr d₁) d₁))
    ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
      (leaf.isJohnson = true →
        ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
          Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier) := by
  intro d₁
  obtain ⟨_, _, hpts_eq, hpts_len, hpts_sub⟩ :=
    tfDegD_props hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁
  have hvc := card_famOf_of_nodup hinv.cells_nodup
  have hbv := (bsoj_valid hinv.bInv).2
  rw [bsoj_eq, bstep_eq, dite_eq_left hbd, ite_eq_left (by rw [← hpts_len, hvc]; exact hJ)] at hbv
  have htr : IsCellJohnson (setOf fr.deg fr.points) t
      (SoJJohnsonData.toCellJohnsonAt fr.deg (johnsonData fr (tfDegD fr d₁) d₁)) := by
    rw [toCellJohnsonAt_johnsonData hinv.cells_nodup (tfDegD fr d₁) d₁, hpts_eq]
    exact hbv.trim
  refine ⟨hinv.wrap_valid (SoJLeaf.ofJohnson (johnsonData fr (tfDegD fr d₁) d₁)) htr,
    fun _ a ha => (hinv.cells_disj_points a ha).mono_right hpts_sub⟩

private theorem bipStep_design_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length) {d : ℕ} (hd_ge : 1 ≤ d)
    (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap) {cd : List ℕ}
    (hbt : bigTwinsList fr.cells.length d fr.tupleCap cd = []) :
    let v := fr.cells.length
    let W := wlKStabilizeCapped v d fr.tupleCap cd
    let out := mergeStepOuts ((goodListCapped v d fr.tupleCap (2 * v / 3) W).map
      (dlContStep fr wraps pts d W))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro v W
  have hWcoh := isCoherent_wlKStabilizeCapped hcap_le cd
  obtain ⟨xs, _, hxs_g⟩ := design_lemma (V := Fin v) (t := 2 * v / 3) hWcoh
    ((Fintype.card_fin v).symm ▸ (by omega)) fun T hT => by_contra fun hlt => by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hle := card_le_card (show T ⊆ univ.filter fun w : Fin v =>
          IsTwin (decodeTupleCol v d fr.tupleCap cd) u w from fun w hw =>
        mem_filter.mpr ⟨mem_univ _, (isTwin_stableTupleWL_iff _ u w).mp (isTwin_iff.mpr fun y =>
          (wlKStabilizeCapped_ker_eq_stableTupleWL hcap_le cd _ _).mp
            (isTwin_iff.mp (hT u hu w hw) y))⟩)
      exact (mem_bigTwinsList_iff hcap_le cd u.val).not.mp
        (List.eq_nil_iff_forall_not_mem.mp hbt u.val)
        ⟨u.isLt, Nat.lt_of_lt_of_le (by omega : v < 2 * T.card)
          (by simpa only [Fin.eta] using Nat.mul_le_mul_left 2 hle)⟩
  refine mergeStepOuts_map_ok (List.ne_nil_of_mem
      ((mem_goodListCapped_iff hcap_le W xs).mpr ⟨by omega, hxs_g⟩)) fun xs' hxs' => ?_
  obtain ⟨_, hlt_all⟩ := (mem_tuplesLtCapped_iff hcap_le).mp (List.mem_filter.mp hxs').1
  have hmap : (xs'.pmap Fin.mk hlt_all).map Fin.val = xs' := by simp [List.map_pmap]
  have h := hmap ▸ dlContStep_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf (by omega) hWcoh
    ((mem_goodListCapped_iff hcap_le W (xs'.pmap Fin.mk hlt_all)).mp
      (hmap.symm ▸ hxs')).2
  exact ⟨h.1, h.2.1,
    fun l hl => ⟨(h.2.2.1 l hl).2, fun hj => absurd (hj ▸ (h.2.2.1 l hl).1) (by decide)⟩,
    fun c hc => ⟨(h.2.2.2 c hc).1, (h.2.2.2 c hc).2.1, (h.2.2.2 c hc).2.2.1,
      (h.2.2.2 c hc).2.2.2.2⟩⟩

private theorem bipStep_bigTwins_shrink_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {d : ℕ} {cd : List ℕ}
    (hbt : bigTwinsList fr.cells.length d fr.tupleCap cd ≠ [])
    (hbig_lt : (bigTwinsList fr.cells.length d fr.tupleCap cd).length < fr.cells.length) :
    let bigTw := bigTwinsList fr.cells.length d fr.tupleCap cd
    let js := pickSideData fr pts bigTw
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (js.length < fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro bigTw js w'
  have hbt_lt : ∀ j ∈ bigTw, j < fr.cells.length := fun _ hj =>
    List.mem_range.mp (List.mem_filter.mp hj).1
  obtain ⟨hjs_nd, hjs_lt, hjs_len⟩ :=
    pickSideData_nodup_lt fr pts (nodup_bigTwinsList _ _ _ cd) hbt_lt
  have hbt_pos : 0 < bigTw.length := List.length_pos_iff.mpr hbt
  have hlt_v : js.length < fr.cells.length := by
    dsimp only [js, bigTw] at hjs_len hbt_pos hbig_lt ⊢
    rcases hjs_len with e | e <;> omega
  obtain ⟨hf, hne, hl, hch⟩ := restrictBipFrame_stepOut_spec hinv hpts_nd hpts_lt hpts_sub hpts_card
    hjs_nd hjs_lt (pickSideData_twin_bound hinv.cells_nodup hpts_nd hpts_lt htf hbt_lt) hlt_v
  exact ⟨hf, hne, fun l h => (hl l h).elim, fun c hc =>
    let ⟨h1, h2, h3, h4⟩ := hch c hc
    ⟨h1, h2, h3, h4 ▸ hlt_v⟩⟩

private theorem bipStep_dary_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {d₁ : ℕ}
    (hd₁_mem : d₁ ∈ bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel)
    (hJ : (tfDegD fr d₁).length ≠ fr.cells.length.choose (sOf fr.cells.length d₁))
    (hb : ¬ IsBase t fr.cells.length) :
    let pts := tfDegD fr d₁
    let v := fr.cells.length
    let d := arityD v (sOfD v d₁) pts.length
    let hyperedges := (pts.map fun x => (List.range v).filter fun j =>
      if decide (v < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
      fun a b => decide (a = b)
    let cd := daryColList v d fr.tupleCap hyperedges
    let bigTw := bigTwinsList v d fr.tupleCap cd
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if !bigTw.isEmpty then
        let js := pickSideData fr pts bigTw
        if decide (js.length < v) then
          ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
        else ⟨[], [], true⟩
      else
        let W := wlKStabilizeCapped v d fr.tupleCap cd
        mergeStepOuts ((goodListCapped v d fr.tupleCap (2 * v / 3) W).map
          (dlContStep fr wraps pts d W))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro pts v d hyperedges cd bigTw w'
  obtain ⟨hpts_nd, hpts_lt, hpts_eq, hpts_len, hpts_sub⟩ :=
    tfDegD_props hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁
  have htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x} :=
    fun _ hx => hpts_eq.symm ▸ bipTwinClass_tfDeg (hpts_eq ▸ hx)
  obtain ⟨hv6, hd_ge, hcap_le, hbig_lt⟩ := bipStep_bigTwins_card_lt hinv hd₁_mem hJ hb
  have hd_eq : d = arity v (sOf v d₁) pts.length := by simp only [d, sOfD_eq, arityD_eq]
  by_cases hbt : bigTw = []
  · rw [ite_eq_right (by simp [hbt])]
    simp only [bigTw, cd, hd_eq] at hbt ⊢
    exact bipStep_design_spec hinv hpts_nd hpts_lt hpts_sub
      (hpts_len ▸ (mem_bigDegs.mp hd₁_mem).2) htf hv6 hd_ge hcap_le hbt
  · rw [ite_eq_left (by simp [hbt])]
    simp only [bigTw, cd, hd_eq] at hbt ⊢
    exact bipStep_bigTwins_shrink_spec hinv hpts_nd hpts_lt hpts_sub
      (hpts_len ▸ (mem_bigDegs.mp hd₁_mem).2) htf hbt hbig_lt

/-- Complete semantic soundness for `bipartiteSojStep` (`kind = 1`), covering all five branches
of `Bipartite.bstep` including trimmed Johnson-leaf cell-carrier disjointness and strict measure
decrease on every spawned child frame. -/
theorem bipartiteSojStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) :
    let out := bipartiteSojStep fr wraps
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children,
        (ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
          ch.bip.cells.length < fr.cells.length) ∨
        (ch.kind = 2 ∧ ch.bip = fr ∧ ch.wraps = wraps ∧ ch.enumRest.Nodup ∧
          (ch.enumPrefix ++ ch.enumRest).Perm (List.range fr.cells.length))) := by
  have hbd_eq : (bigDegsD fr).toFinset =
      bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel := Finset.ext fun _ => by
    simp only [List.mem_toFinset,
      mem_bigDegsD_iff hinv.points_nodup hinv.points_lt hinv.cells_nodup, hinv.threshold_eq]
  dsimp only [bipartiteSojStep]
  by_cases hbd : (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).Nonempty
  · obtain ⟨hbd_ne, hd₁_eq⟩ := minNatList_of_toFinset_eq hbd_eq hbd
    rw [ite_eq_right (by simp [hbd_ne]), hd₁_eq]
    set d₁ := (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd
    by_cases hJ : (tfDegD fr d₁).length = fr.cells.length.choose (sOf fr.cells.length d₁)
    · rw [ite_eq_left (by simp [sOfD_eq, chooseEqD_eq_true_iff, hJ])]
      refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun _ h =>
        List.mem_singleton.mp h ▸ bipStep_johnson_spec hinv hbd hJ, (fun _ h => nomatch h)⟩
    · rw [ite_eq_right (by simp [sOfD_eq, chooseEqD_eq_true_iff, hJ])]
      by_cases hb : IsBase t fr.cells.length
      · rw [ite_eq_left (by simp [hinv.threshold_eq, isBaseD_eq_true_iff, hb])]
        refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun _ h =>
          List.mem_singleton.mp h ▸ Or.inr ⟨rfl, rfl, rfl, List.nodup_range, by simp⟩⟩
      · rw [ite_eq_right (by simp [hinv.threshold_eq, isBaseD_eq_true_iff, hb])]
        have h := bipStep_dary_spec hinv (min'_mem _ hbd) hJ hb
        exact ⟨h.1, h.2.1, h.2.2.1, fun ch hch => Or.inl (h.2.2.2 ch hch)⟩
  · have hbd_e := eq_nil_of_toFinset_eq hbd_eq hbd
    rw [ite_eq_left (by simp [hbd_e])]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun _ h => List.mem_singleton.mp h ▸
      ⟨hinv.wrap_valid (SoJLeaf.ofPart (twinPartData fr)) (hinv.threshold_eq ▸
        isColoredPartition_twinPartData hinv.points_nodup hinv.points_lt hinv.cells_nodup
          (hinv.threshold_eq.symm ▸ hinv.bInv.twin_le) hbd_e),
        fun hj => by simp [applyWraps] at hj⟩, (fun _ h => nomatch h)⟩

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
