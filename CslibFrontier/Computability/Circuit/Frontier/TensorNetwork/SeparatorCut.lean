/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor

/-!
# Vertex-cut separator factorization for open bit tensor networks

Given an open bit tensor network `N : OpenBitNetwork R I V E` and a vertex cut `L : Set V`,
partition the exterior bits into `N.site ⁻¹' L` and `(N.site ⁻¹' L)ᶜ` and the internal edges into
crossing edges `N.edgeCut L`, internal edges strictly inside `L`, and internal edges strictly
outside `L`. Treating each vertex tensor as a local constraint over `I ⊕ E` with binary alphabet
`Bool` instantiates the general open-variable local-constraint separator factorization of
`CslibFrontier/Foundations/LinearAlgebra/Matrix/SeparatorFactor.lean`:

* `OpenBitNetwork.contraction_cut_factorization`: over any commutative semiring `R`, evaluating
  `N.contraction` on the glued exterior assignment `(p, q)` factors through crossing-edge
  assignments `s : N.edgeCut L → Bool` as `∑ s, N.leftCutFactor L p s * N.rightCutFactor L s q`.
* `OpenBitNetwork.rank_contraction_le`: over any commutative semiring with the strong rank
  condition (in particular any field), the contraction matrix across `L` has rank at most
  `2 ^ (N.edgeCut L).ncard` (equal to `1` when `N.edgeCut L = ∅`).
* `OpenBitNetwork.hasNonnegFactorization_contraction` and
  `OpenBitNetwork.nonnegRank_contraction_le`: when every local vertex tensor is entrywise
  nonnegative in an ordered commutative semiring, the contraction matrix admits a nonnegative
  factorization through `N.edgeCut L → Bool`, bounding its nonnegative rank by
  `2 ^ (N.edgeCut L).ncard`.

## Main definitions

* `Cslib.Circuits.Frontier.OpenBitNetwork.contractionMatrix`: contraction table across a vertex
  cut `L`.
* `Cslib.Circuits.Frontier.OpenBitNetwork.leftCutFactor`,
  `Cslib.Circuits.Frontier.OpenBitNetwork.rightCutFactor`: left and right partial contractions
  across a vertex cut `L` given a crossing-edge assignment.

## Main results

* `Cslib.Circuits.Frontier.OpenBitNetwork.contraction_cut_factorization`: open-variable vertex-cut
  factorization of `OpenBitNetwork.contraction`.
* `Cslib.Circuits.Frontier.OpenBitNetwork.rank_contraction_le`: matrix rank bound by
  `2 ^ (N.edgeCut L).ncard`.
* `Cslib.Circuits.Frontier.OpenBitNetwork.hasNonnegFactorization_contraction`,
  `Cslib.Circuits.Frontier.OpenBitNetwork.nonnegRank_contraction_le`: nonnegative factorization
  and nonnegative-rank bound for nonnegative local vertex tensors.

## References

* Built on `Cslib.Circuits.Frontier.OpenBitNetwork` by Samuel Schlesinger and Christian
  Reitwiessner (`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/Open.lean`) and the
  open-variable local-constraint separator factorization of Phillipp Schoppmann in
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/SeparatorFactor.lean` (which in turn uses
  Phillipp Schoppmann's `Cslib.ForMathlib.Matrix.rank_mul_le_card` in
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean`, originally authored by Samuel
  Schlesinger, Karn Seth, and Sam McGuire).
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Set Matrix

section CutDefs

variable {R I V E : Type*} [Finite I]

open Classical in
/-- Contraction matrix of `N` across the vertex cut `L`: entry `(p, q)` evaluates `N.contraction`
on the exterior assignment agreeing with `p` on `N.site ⁻¹' L` and with `q` on
`(N.site ⁻¹' L)ᶜ`. -/
noncomputable def contractionMatrix [CommSemiring R] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    Matrix (↥(N.site ⁻¹' L) → Bool) (↥(N.site ⁻¹' L)ᶜ → Bool) R :=
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.site ⁻¹' L) fun _ => Bool
  Matrix.of fun p q => N.contraction (e.symm (p, q))

open Classical in
/-- Entry `(p, q)` of `N.contractionMatrix L` is `N.contraction` on the glued input. -/
@[simp, scoped grind =]
theorem contractionMatrix_apply [CommSemiring R] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V)
    (p : ↥(N.site ⁻¹' L) → Bool) (q : ↥(N.site ⁻¹' L)ᶜ → Bool) :
    N.contractionMatrix L p q =
      N.contraction
        ((Equiv.piEquivPiSubtypeProd (· ∈ N.site ⁻¹' L) fun _ => Bool).symm (p, q)) := by
  simp only [contractionMatrix, Matrix.of_apply]

open Classical in
/-- Left partial contraction of `N` across vertex cut `L`: sums over internal edges strictly inside
`L` the product of vertex tensors in `L`, fixing left exterior bits `p` and crossing-edge values
`s`. -/
@[expose] noncomputable def leftCutFactor [CommSemiring R] [Fintype V] [Fintype E]
    (N : OpenBitNetwork R I V E) (L : Set V)
    (p : ↥(N.site ⁻¹' L) → Bool) (s : ↥(N.edgeCut L) → Bool) : R :=
  ∑ u : {e : E // N.src e ∈ L ∧ N.tgt e ∈ L} → Bool,
    ∏ v ∈ Finset.univ.filter (· ∈ L),
      N.tensor v
        (fun e =>
          if h : e ∈ N.edgeCut L then s ⟨e, h⟩
          else if h' : N.src e ∈ L ∧ N.tgt e ∈ L then u ⟨e, h'⟩
          else false)
        (fun i => if hi : N.site i ∈ L then p ⟨i, hi⟩ else false)

open Classical in
/-- Right partial contraction of `N` across vertex cut `L`: sums over internal edges strictly
outside `L` the product of vertex tensors outside `L`, fixing crossing-edge values `s` and right
exterior bits `q`. -/
@[expose] noncomputable def rightCutFactor [CommSemiring R] [Fintype V] [Fintype E]
    (N : OpenBitNetwork R I V E) (L : Set V)
    (s : ↥(N.edgeCut L) → Bool) (q : ↥(N.site ⁻¹' L)ᶜ → Bool) : R :=
  ∑ u : {e : E // N.src e ∈ Lᶜ ∧ N.tgt e ∈ Lᶜ} → Bool,
    ∏ v ∈ Finset.univ.filter (· ∈ Lᶜ),
      N.tensor v
        (fun e =>
          if h : e ∈ N.edgeCut L then s ⟨e, h⟩
          else if h' : N.src e ∈ Lᶜ ∧ N.tgt e ∈ Lᶜ then u ⟨e, h'⟩
          else false)
        (fun i => if hi : N.site i ∈ Lᶜ then q ⟨i, hi⟩ else false)

end CutDefs

section LocalBridge

private lemma edgeCut_compl {R I V E : Type*} [Finite I] [Finite V] [Finite E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    N.edgeCut Lᶜ = N.edgeCut L := by
  ext e
  simp only [Multigraph.mem_edgeCut, Set.mem_compl_iff, not_iff_not]

open Classical in
private lemma disjoint_verts {V : Type*} [Fintype V] (L : Set V) :
    Disjoint (Finset.univ.filter fun v : V => v ∈ L) (Finset.univ.filter fun v : V => v ∈ Lᶜ) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hv₁ hv₂
  exact hv₂ hv₁

variable {R I V E : Type*} [Fintype I] [Fintype V] [Fintype E]

open Classical in
private noncomputable def sideExtFinset (N : OpenBitNetwork R I V E) (W : Set V) :
    Finset (I ⊕ E) :=
  (Finset.univ.filter fun i : I => N.site i ∈ W).map (@Function.Embedding.inl I E)

open Classical in
private noncomputable def cutEdgeFinset (N : OpenBitNetwork R I V E) (L : Set V) :
    Finset (I ⊕ E) :=
  (Finset.univ.filter fun e : E => e ∈ N.edgeCut L).map (@Function.Embedding.inr I E)

open Classical in
private noncomputable def sideIntFinset (N : OpenBitNetwork R I V E) (W : Set V) :
    Finset (I ⊕ E) :=
  (Finset.univ.filter fun e : E => N.src e ∈ W ∧ N.tgt e ∈ W).map (@Function.Embedding.inr I E)

open Classical in
private noncomputable def vertexScope [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (v : V) : Finset (I ⊕ E) :=
  (Finset.univ.filter fun i : I => N.site i = v).map (@Function.Embedding.inl I E) ∪
    (Finset.univ.filter fun e : E => N.src e = v ∨ N.tgt e = v).map (@Function.Embedding.inr I E)

open Classical in
private noncomputable def vertexWeight [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (v : V) (τ : (j : vertexScope N v) → Bool) : R :=
  N.tensor v
    (fun e => if h : Sum.inr e ∈ vertexScope N v then τ ⟨Sum.inr e, h⟩ else false)
    (fun i => if h : Sum.inl i ∈ vertexScope N v then τ ⟨Sum.inl i, h⟩ else false)

private lemma card_cutEdgeFinset (N : OpenBitNetwork R I V E) (L : Set V) :
    (cutEdgeFinset N L).card = (N.edgeCut L).ncard := by
  classical
  simp only [cutEdgeFinset, Finset.card_map, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

private lemma disjoint_leftExt_rightExt (N : OpenBitNetwork R I V E) (L : Set V) :
    Disjoint (sideExtFinset N L) (sideExtFinset N Lᶜ) := by
  classical
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
  simp only [sideExtFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.inl_apply, Set.mem_compl_iff] at hj₁ hj₂
  rcases hj₁ with ⟨i₁, h₁, rfl⟩
  rcases hj₂ with ⟨i₂, h₂, hEq⟩
  exact h₂ (Sum.inl.inj hEq ▸ h₁)

private lemma disjoint_leftInt_rightInt (N : OpenBitNetwork R I V E) (L : Set V) :
    Disjoint (sideIntFinset N L) (sideIntFinset N Lᶜ) := by
  classical
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
  simp only [sideIntFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.inr_apply, Set.mem_compl_iff] at hj₁ hj₂
  rcases hj₁ with ⟨e₁, h₁, rfl⟩
  rcases hj₂ with ⟨e₂, h₂, hEq⟩
  exact h₂.1 (Sum.inr.inj hEq ▸ h₁.1)

private lemma disjoint_cut_int [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    Disjoint (cutEdgeFinset N L) (sideIntFinset N L ∪ sideIntFinset N Lᶜ) := by
  classical
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
  simp only [cutEdgeFinset, sideIntFinset, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.inr_apply, Multigraph.mem_edgeCut,
    Set.mem_compl_iff] at hj₁ hj₂
  rcases hj₁ with ⟨e, he, rfl⟩
  rcases hj₂ with ⟨e', h', hEq⟩ | ⟨e', h', hEq⟩
  · cases Sum.inr.inj hEq
    exact he (iff_of_true h'.1 h'.2)
  · cases Sum.inr.inj hEq
    exact he (iff_of_false h'.1 h'.2)

private lemma disjoint_ext_hidden [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    Disjoint (sideExtFinset N L ∪ sideExtFinset N Lᶜ)
      (cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ)) := by
  classical
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
  simp only [sideExtFinset, cutEdgeFinset, sideIntFinset, Finset.mem_union, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply] at hj₁ hj₂
  rcases hj₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases hj₂ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    exact Sum.inr_ne_inl h

private lemma vertexScope_subset_side [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L W : Set V) (hcut : N.edgeCut W = N.edgeCut L)
    {v : V} (hvW : v ∈ W) :
    vertexScope N v ⊆ sideExtFinset N W ∪ (cutEdgeFinset N L ∪ sideIntFinset N W) := by
  classical
  intro j hj
  simp only [vertexScope, sideExtFinset, cutEdgeFinset, sideIntFinset, Finset.mem_union,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply] at hj ⊢
  rcases hj with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
  · exact Or.inl ⟨i, hi ▸ hvW, rfl⟩
  · by_cases hboth : N.src e ∈ W ∧ N.tgt e ∈ W
    · exact Or.inr (Or.inr ⟨e, hboth, rfl⟩)
    · refine Or.inr (Or.inl ⟨e, hcut ▸ ?_, rfl⟩)
      rw [Multigraph.mem_edgeCut]
      intro hiff
      rcases he with h | h
      · have hs : N.src e ∈ W := h ▸ hvW
        exact hboth ⟨hs, hiff.mp hs⟩
      · have ht : N.tgt e ∈ W := h ▸ hvW
        exact hboth ⟨hiff.mpr ht, ht⟩

private lemma mem_hidden_inr [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) (e : E) :
    Sum.inr e ∈ cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ) := by
  classical
  simp only [cutEdgeFinset, sideIntFinset, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.inr_apply, Multigraph.mem_edgeCut,
    Set.mem_compl_iff]
  by_cases hs : N.src e ∈ L <;> by_cases ht : N.tgt e ∈ L
  · exact Or.inr (Or.inl ⟨e, ⟨hs, ht⟩, rfl⟩)
  · exact Or.inl ⟨e, by simp [hs, ht], rfl⟩
  · exact Or.inl ⟨e, by simp [hs, ht], rfl⟩
  · exact Or.inr (Or.inr ⟨e, ⟨hs, ht⟩, rfl⟩)

private lemma mem_ext_inl [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) (i : I) :
    Sum.inl i ∈ sideExtFinset N L ∪ sideExtFinset N Lᶜ := by
  classical
  simp only [sideExtFinset, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.inl_apply, Set.mem_compl_iff]
  by_cases hi : N.site i ∈ L
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

private lemma vertexScope_subset_total [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) (v : V) :
    vertexScope N v ⊆
      (sideExtFinset N L ∪ sideExtFinset N Lᶜ) ∪
        (cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ)) := by
  classical
  intro j hj
  simp only [vertexScope, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hj
  rcases hj with ⟨i, _, rfl⟩ | ⟨e, _, rfl⟩
  · exact Finset.mem_union_left _ (mem_ext_inl N L i)
  · exact Finset.mem_union_right _ (mem_hidden_inr N L e)

private noncomputable def subtypeEquivFilterMap {α β : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : α ↪ β) :
    {a : α // P a} ≃ ↥((Finset.univ.filter P).map f) where
  toFun a := ⟨f a.val, Finset.mem_map.mpr
    ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩, rfl⟩⟩
  invFun b :=
    let hb := Finset.mem_map.mp b.property
    ⟨hb.choose, (Finset.mem_filter.mp hb.choose_spec.1).2⟩
  left_inv a := Subtype.ext (f.injective (Finset.mem_map.mp
    (Finset.mem_map.mpr ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩, rfl⟩)
    ).choose_spec.2)
  right_inv b := Subtype.ext (Finset.mem_map.mp b.property).choose_spec.2

open Classical in
private noncomputable def sideExtEquiv (N : OpenBitNetwork R I V E) (W : Set V) :
    ↥(N.site ⁻¹' W) ≃ ↥(sideExtFinset N W) :=
  (Equiv.subtypeEquivRight fun _ => Iff.rfl).trans
    (subtypeEquivFilterMap (fun i : I => N.site i ∈ W) (@Function.Embedding.inl I E))

open Classical in
private noncomputable def cutEdgeEquiv (N : OpenBitNetwork R I V E) (L : Set V) :
    ↥(N.edgeCut L) ≃ ↥(cutEdgeFinset N L) :=
  (Equiv.subtypeEquivRight fun _ => Iff.rfl).trans
    (subtypeEquivFilterMap (fun e : E => e ∈ N.edgeCut L) (@Function.Embedding.inr I E))

private lemma exists_inr_of_mem_hidden [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) {j : I ⊕ E}
    (hj : j ∈ cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ)) :
    ∃ e : E, Sum.inr e = j := by
  classical
  simp only [cutEdgeFinset, sideIntFinset, Finset.mem_union, Finset.mem_map,
    Function.Embedding.inr_apply] at hj
  rcases hj with ⟨e, _, hEq⟩ | ⟨e, _, hEq⟩ | ⟨e, _, hEq⟩ <;> exact ⟨e, hEq⟩

private noncomputable def hiddenEdgeEquiv [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    E ≃ ↥(cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ)) where
  toFun e := ⟨Sum.inr e, mem_hidden_inr N L e⟩
  invFun j := (exists_inr_of_mem_hidden N L j.property).choose
  left_inv e := Sum.inr.inj (exists_inr_of_mem_hidden N L (mem_hidden_inr N L e)).choose_spec
  right_inv j := Subtype.ext (exists_inr_of_mem_hidden N L j.property).choose_spec

open Classical in
private noncomputable def openConstraintMatrix [CommSemiring R]
    [DecidableEq I] [DecidableEq V] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    Matrix ((j : sideExtFinset N L) → Bool) ((j : sideExtFinset N Lᶜ) → Bool) R :=
  let hXY := disjoint_leftExt_rightExt N L
  let hExtInt := disjoint_ext_hidden N L
  Matrix.of fun (x : (j : sideExtFinset N L) → Bool) (y : (j : sideExtFinset N Lᶜ) → Bool) =>
    ∑ h : (j : ↥(cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ))) → Bool,
      ∏ v ∈ (Finset.univ.filter fun v : V => v ∈ L) ∪ (Finset.univ.filter fun v : V => v ∈ Lᶜ),
        if hv : vertexScope N v ⊆
            (sideExtFinset N L ∪ sideExtFinset N Lᶜ) ∪
              (cutEdgeFinset N L ∪ (sideIntFinset N L ∪ sideIntFinset N Lᶜ)) then
          vertexWeight N v fun j =>
            Equiv.piFinsetUnion (fun _ => Bool) hExtInt
              (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y), h)
              ⟨j.val, hv j.property⟩
        else 0

open Classical in
private lemma contractionMatrix_eq_submatrix_openConstraintMatrix [CommSemiring R]
    [DecidableEq I] [DecidableEq V] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    N.contractionMatrix L =
      (openConstraintMatrix N L).submatrix
        (Equiv.arrowCongr (sideExtEquiv N L) (Equiv.refl Bool))
        (Equiv.arrowCongr (sideExtEquiv N Lᶜ) (Equiv.refl Bool)) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.site ⁻¹' L) fun _ => Bool
  let eHid := Equiv.arrowCongr (hiddenEdgeEquiv N L) (Equiv.refl Bool)
  ext p q
  simp only [contractionMatrix_apply, Matrix.submatrix_apply, openConstraintMatrix,
    Matrix.of_apply, TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply]
  refine Fintype.sum_equiv eHid _ _ fun α => ?_
  have huniv :
      (Finset.univ.filter fun v : V => v ∈ L) ∪ (Finset.univ.filter fun v : V => v ∈ Lᶜ) =
        Finset.univ := by
    ext v
    simp [Classical.em]
  rw [huniv]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [dite_eq_left (vertexScope_subset_total N L v)]
  dsimp only [vertexWeight]
  refine Eq.trans (congrFun (N.tensor_congr v α _ fun e' he' => ?_) _)
    (N.exterior_congr v _ _ _ fun i hi => ?_)
  · have hmem : Sum.inr e' ∈ vertexScope N v := by simp [vertexScope, he']
    rw [dite_eq_left hmem,
      Equiv.piFinsetUnion_right (fun _ => Bool) (disjoint_ext_hidden N L) (mem_hidden_inr N L e')]
    change α e' = α ((hiddenEdgeEquiv N L).symm (hiddenEdgeEquiv N L e'))
    rw [Equiv.symm_apply_apply]
  · have hmem : Sum.inl i ∈ vertexScope N v := by simp [vertexScope, hi]
    rw [dite_eq_left hmem,
      Equiv.piFinsetUnion_left (fun _ => Bool) (disjoint_ext_hidden N L) (mem_ext_inl N L i)]
    by_cases hiL : N.site i ∈ L
    · have hiLeft : Sum.inl i ∈ sideExtFinset N L := by simp [sideExtFinset, hiL]
      rw [Equiv.piFinsetUnion_left (fun _ => Bool) (disjoint_leftExt_rightExt N L) hiLeft]
      change e.symm (p, q) i = p ((sideExtEquiv N L).symm (sideExtEquiv N L ⟨i, hiL⟩))
      rw [Equiv.symm_apply_apply]
      exact congrFun (congrArg Prod.fst (e.apply_symm_apply (p, q))) ⟨i, hiL⟩
    · have hiRight : Sum.inl i ∈ sideExtFinset N Lᶜ := by simp [sideExtFinset, hiL]
      rw [Equiv.piFinsetUnion_right (fun _ => Bool) (disjoint_leftExt_rightExt N L) hiRight]
      change e.symm (p, q) i = q ((sideExtEquiv N Lᶜ).symm (sideExtEquiv N Lᶜ ⟨i, hiL⟩))
      rw [Equiv.symm_apply_apply]
      exact congrFun (congrArg Prod.snd (e.apply_symm_apply (p, q))) ⟨i, hiL⟩

open Classical in
private lemma sideFactor_eq [CommSemiring R] [DecidableEq I] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L W : Set V) (hcut : N.edgeCut W = N.edgeCut L)
    (hExt : Disjoint (sideExtFinset N W) (cutEdgeFinset N L ∪ sideIntFinset N W))
    (hBI : Disjoint (cutEdgeFinset N L) (sideIntFinset N W))
    (p : ↥(N.site ⁻¹' W) → Bool) (s : ↥(N.edgeCut L) → Bool) :
    (∑ u : (j : sideIntFinset N W) → Bool,
      ∏ v ∈ Finset.univ.filter (· ∈ W),
        if hv : vertexScope N v ⊆ sideExtFinset N W ∪ (cutEdgeFinset N L ∪ sideIntFinset N W) then
          vertexWeight N v fun j =>
            Equiv.piFinsetUnion (fun _ => Bool) hExt
              (Equiv.arrowCongr (sideExtEquiv N W) (Equiv.refl Bool) p,
                Equiv.piFinsetUnion (fun _ => Bool) hBI
                  (Equiv.arrowCongr (cutEdgeEquiv N L) (Equiv.refl Bool) s, u))
              ⟨j.val, hv j.property⟩
        else 0) =
      ∑ u : {e : E // N.src e ∈ W ∧ N.tgt e ∈ W} → Bool,
        ∏ v ∈ Finset.univ.filter (· ∈ W),
          N.tensor v
            (fun e =>
              if h : e ∈ N.edgeCut L then s ⟨e, h⟩
              else if h' : N.src e ∈ W ∧ N.tgt e ∈ W then u ⟨e, h'⟩
              else false)
            (fun i => if hi : N.site i ∈ W then p ⟨i, hi⟩ else false) := by
  let eInt : {e : E // N.src e ∈ W ∧ N.tgt e ∈ W} ≃ ↥(sideIntFinset N W) :=
    subtypeEquivFilterMap (fun e : E => N.src e ∈ W ∧ N.tgt e ∈ W) (@Function.Embedding.inr I E)
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr eInt (Equiv.refl Bool)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvW : v ∈ W := (Finset.mem_filter.mp hv).2
  rw [dite_eq_left (vertexScope_subset_side N L W hcut hvW)]
  dsimp only [vertexWeight]
  refine Eq.trans (congrFun (N.tensor_congr v _ _ fun e he => ?_) _)
    (N.exterior_congr v _ _ _ fun i hi => ?_)
  · have hmem : Sum.inr e ∈ vertexScope N v := by simp [vertexScope, he]
    rw [dite_eq_left hmem]
    by_cases heCut : e ∈ N.edgeCut L
    · have hB : Sum.inr e ∈ cutEdgeFinset N L := by simp [cutEdgeFinset, heCut]
      rw [dite_eq_left heCut,
        Equiv.piFinsetUnion_right (fun _ => Bool) hExt (Finset.mem_union_left _ hB),
        Equiv.piFinsetUnion_left (fun _ => Bool) hBI hB]
      change s ⟨e, heCut⟩ = s ((cutEdgeEquiv N L).symm (cutEdgeEquiv N L ⟨e, heCut⟩))
      rw [Equiv.symm_apply_apply]
    · have hboth : N.src e ∈ W ∧ N.tgt e ∈ W := by
        have hnotW : e ∉ N.edgeCut W := hcut ▸ heCut
        rw [Multigraph.mem_edgeCut, not_not] at hnotW
        rcases he with h | h
        · have hs : N.src e ∈ W := h ▸ hvW
          exact ⟨hs, hnotW.mp hs⟩
        · have ht : N.tgt e ∈ W := h ▸ hvW
          exact ⟨hnotW.mpr ht, ht⟩
      have hInt : Sum.inr e ∈ sideIntFinset N W := by simp [sideIntFinset, hboth]
      rw [dite_eq_right heCut, dite_eq_left hboth,
        Equiv.piFinsetUnion_right (fun _ => Bool) hExt (Finset.mem_union_right _ hInt),
        Equiv.piFinsetUnion_right (fun _ => Bool) hBI hInt]
      change u ⟨e, hboth⟩ = u (eInt.symm (eInt ⟨e, hboth⟩))
      rw [Equiv.symm_apply_apply]
  · have hmem : Sum.inl i ∈ vertexScope N v := by simp [vertexScope, hi]
    have hiW : N.site i ∈ W := hi ▸ hvW
    have hiExt : Sum.inl i ∈ sideExtFinset N W := by simp [sideExtFinset, hiW]
    rw [dite_eq_left hiW, dite_eq_left hmem, Equiv.piFinsetUnion_left (fun _ => Bool) hExt hiExt]
    change p ⟨i, hiW⟩ = p ((sideExtEquiv N W).symm (sideExtEquiv N W ⟨i, hiW⟩))
    rw [Equiv.symm_apply_apply]

end LocalBridge

section CutBounds

variable {R I V E : Type*} [Finite I]

open Classical in
/-- **Open-variable vertex-cut factorization for an `OpenBitNetwork`.** Across any vertex cut `L`,
the contraction evaluated on the glued exterior input `(p, q)` factors through crossing-edge
assignments `s : N.edgeCut L → Bool` via `SeparatorFactor.sum_prod_separator_factor`. -/
theorem contraction_cut_factorization [CommSemiring R] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) [Fintype ↥(N.edgeCut L)]
    (p : ↥(N.site ⁻¹' L) → Bool) (q : ↥(N.site ⁻¹' L)ᶜ → Bool) :
    N.contraction
        ((Equiv.piEquivPiSubtypeProd (· ∈ N.site ⁻¹' L) fun _ => Bool).symm (p, q)) =
      ∑ s : N.edgeCut L → Bool, N.leftCutFactor L p s * N.rightCutFactor L s q := by
  let := Fintype.ofFinite I
  let := Classical.decEq I
  let := Classical.decEq V
  have hmat := congrFun (congrFun (contractionMatrix_eq_submatrix_openConstraintMatrix N L) p) q
  rw [contractionMatrix_apply, Matrix.submatrix_apply] at hmat
  rw [hmat, openConstraintMatrix, Matrix.of_apply,
    Cslib.ForMathlib.Matrix.sum_prod_separator_factor (fun _ => Bool)
      (disjoint_leftExt_rightExt N L) (disjoint_leftInt_rightInt N L)
      (disjoint_cut_int N L) (disjoint_ext_hidden N L)
      (vertexScope N) (vertexWeight N) (disjoint_verts L)
      (fun _ hv => vertexScope_subset_side N L L rfl (Finset.mem_filter.mp hv).2)
      (fun _ hv => vertexScope_subset_side N L Lᶜ (edgeCut_compl N L)
        (Finset.mem_filter.mp hv).2)]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (cutEdgeEquiv N L) (Equiv.refl Bool)) _ _ fun s => ?_
  simp only [leftCutFactor, rightCutFactor]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      fun _ _ => rfl).trans (sideFactor_eq N L L rfl _ _ p s).symm
  · refine (Finset.sum_congr (s₂ := Finset.univ)
      (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).trans ?_
    convert (sideFactor_eq N L Lᶜ (edgeCut_compl N L) _ _ q s).symm

/-- **Matrix rank bound for an `OpenBitNetwork` across a vertex cut.** Over any commutative
semiring with the strong rank condition (in particular any field), the contraction matrix across
`L` has rank at most `2 ^ (N.edgeCut L).ncard` (equal to `1` when `N.edgeCut L = ∅`). -/
theorem rank_contraction_le [CommSemiring R] [StrongRankCondition R]
    [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) :
    (N.contractionMatrix L).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  classical
  let := Fintype.ofFinite I
  rw [contractionMatrix_eq_submatrix_openConstraintMatrix N L, Matrix.rank_submatrix]
  refine (Cslib.ForMathlib.Matrix.rank_openConstraintTable_le (fun _ => Bool)
    (disjoint_leftExt_rightExt N L) (disjoint_leftInt_rightInt N L)
    (disjoint_cut_int N L) (disjoint_ext_hidden N L)
    (vertexScope N) (vertexWeight N) (disjoint_verts L)
    (fun _ hv => vertexScope_subset_side N L L rfl (Finset.mem_filter.mp hv).2)
    (fun _ hv => vertexScope_subset_side N L Lᶜ (edgeCut_compl N L)
      (Finset.mem_filter.mp hv).2)).trans_eq ?_
  simp only [Fintype.card_bool, Finset.prod_const, card_cutEdgeFinset]

/-- **Nonnegative factorization for an `OpenBitNetwork` across a vertex cut.** When every local
vertex tensor is entrywise nonnegative in an ordered commutative semiring, `N.contractionMatrix L`
admits a `Matrix.HasNonnegFactorization` through `N.edgeCut L → Bool`. -/
theorem hasNonnegFactorization_contraction [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V) [Fintype ↥(N.edgeCut L)]
    (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x) :
    (N.contractionMatrix L).HasNonnegFactorization (N.edgeCut L → Bool) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨L₀, R₀, hL₀, hR₀, hLR₀⟩ :=
    Cslib.ForMathlib.Matrix.hasNonnegFactorization_openConstraintTable (fun _ => Bool)
      (disjoint_leftExt_rightExt N L) (disjoint_leftInt_rightInt N L)
      (disjoint_cut_int N L) (disjoint_ext_hidden N L)
      (vertexScope N) (vertexWeight N) (disjoint_verts L)
      (fun _ hv => vertexScope_subset_side N L L rfl (Finset.mem_filter.mp hv).2)
      (fun _ hv => vertexScope_subset_side N L Lᶜ (edgeCut_compl N L)
        (Finset.mem_filter.mp hv).2)
      (fun v _ _ => hnonneg v _ _)
  let eRow := Equiv.arrowCongr (sideExtEquiv N L) (Equiv.refl Bool)
  let eCol := Equiv.arrowCongr (sideExtEquiv N Lᶜ) (Equiv.refl Bool)
  let eSep := Equiv.arrowCongr (cutEdgeEquiv N L) (Equiv.refl Bool)
  refine ⟨L₀.submatrix eRow eSep, R₀.submatrix eSep eCol,
    fun p s => hL₀ _ _, fun s q => hR₀ _ _, ?_⟩
  rw [contractionMatrix_eq_submatrix_openConstraintMatrix N L]
  ext p q
  rw [Matrix.mul_apply, Matrix.submatrix_apply]
  have hent := congrFun (congrFun hLR₀ (eRow p)) (eCol q)
  rw [Matrix.mul_apply] at hent
  exact (Fintype.sum_equiv eSep _ _ fun _ => rfl).trans hent

/-- **Nonnegative-rank bound for an `OpenBitNetwork` across a vertex cut.** -/
theorem nonnegRank_contraction_le [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (L : Set V)
    (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x) :
    (N.contractionMatrix L).nonnegRank ≤ (2 ^ (N.edgeCut L).ncard : ℕ) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Set.fintypeCard_eq_ncard]
  rw [← hcard]
  exact (N.hasNonnegFactorization_contraction L hnonneg).nonnegRank_le

end CutBounds

end Cslib.Circuits.Frontier.OpenBitNetwork
