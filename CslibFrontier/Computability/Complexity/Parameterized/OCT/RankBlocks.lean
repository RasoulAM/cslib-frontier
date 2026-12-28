/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankShortlist
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankTensor

/-!
# Tensor coordinates for the OCT rank-loss test

The three relation groups in the integer matrix all index the relation
row first. Reorder the indices of the second and third groups to put that
row in the corresponding tensor factor. The remaining rows are coordinate
vectors of the selected vertex blocks, with zeros for omitted blocks.

## Main definitions

* `Cslib.Complexity.OCT.RankTensor.clone` and `Cslib.Complexity.OCT.RankTensor.orig`
  locate a vertex in the copy and original parts of a relation matrix.

## Main results

* `Cslib.Complexity.OCT.RankTensor.shortlist_eq` identifies the computed shortlist
  with the vertices retained by the tensor dimension test.

## References

Adapted from SiliconRaven's [tensor coordinates][rank] and [vertex labels][cubic].

[rank]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/PrivateRank.lean
[cubic]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/CubicMatrix.lean
-/

public section

namespace Cslib.Complexity.OCT.RankTensor

open Module Preprocess.RankLoss
open scoped TensorProduct

noncomputable section

variable {I J A B V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] {n t : ℕ}

private theorem span_selected (s : Finset (Fin n)) (f : Fin n → A → V) :
    Submodule.span ℚ (Set.range (fun p : Fin n × A => if p.1 ∈ s then f p.1 p.2 else 0)) =
      s.sup (fun v => Submodule.span ℚ (Set.range (f v))) := by
  apply eq_of_forall_ge_iff
  intro P
  simp only [Submodule.span_le, Set.range_subset_iff, Finset.sup_le_iff]
  constructor
  · intro h v hv a
    simpa [hv] using h (v, a)
  · rintro h ⟨v, a⟩
    by_cases hv : v ∈ s
    · simpa [hv] using h v hv a
    · simp [hv]

private def pair (f : A → V) (g : B → W) (p : A × B) := f p.1 ⊗ₜ[ℚ] g p.2

private theorem span_pair (f : A → V) (g : B → W) :
    Submodule.span ℚ (Set.range (pair f g)) =
      Submodule.map₂ (TensorProduct.mk ℚ V W) (Submodule.span ℚ (Set.range f))
        (Submodule.span ℚ (Set.range g)) := by
  rw [Submodule.map₂_span_span, Set.image2_range]
  rfl

private def coordinates [Finite J] :
    (J → ℚ) ⊗[ℚ] ((J → ℚ) ⊗[ℚ] (J → ℚ)) ≃ₗ[ℚ] (J × J × J → ℚ) :=
  let b := Pi.basisFun ℚ J
  (b.tensorProduct (b.tensorProduct b)).equivFun

private theorem coord_pure [Finite J] (f g h : J → ℚ) (x y z : J) :
    coordinates (f ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] h)) (x, y, z) = h z * g y * f x := by
  simp [coordinates, Basis.equivFun_apply]

variable [Finite J]

private def selected (c d : Fin n → Fin t → J) (v : Fin n) :=
  let b := Pi.basisFun ℚ J
  pair (b ∘ c v) (pair (b ∘ c v) (b ∘ d v))

private def vectors (F G : Matrix I J ℤ) (c d : Fin n → Fin t → J) (s : Finset (Fin n)) :=
  let unit := ⇑(Pi.basisFun ℚ J)
  let f := (F.map (Int.cast : ℤ → ℚ)).row
  let g := (G.map (Int.cast : ℤ → ℚ)).row
  let middle : I × J × J ≃ J × I × J :=
    (Equiv.prodAssoc I J J).symm.trans
      (((Equiv.prodComm I J).prodCongr (.refl J)).trans (Equiv.prodAssoc J I J))
  let last : I × J × J ≃ J × J × I :=
    (Equiv.prodComm I (J × J)).trans (Equiv.prodAssoc J J I)
  Sum.elim (pair f (pair unit unit)) <|
  Sum.elim (pair unit (pair g unit) ∘ middle) <|
  Sum.elim (pair unit (pair unit f) ∘ last) <|
  fun p : Fin n × Fin t × Fin t × Fin t => if p.1 ∈ s then selected c d p.1 p.2 else 0

private theorem vectors_span (F G : Matrix I J ℤ) (c d : Fin n → Fin t → J)
    (s : Finset (Fin n)) :
    Submodule.span ℚ (Set.range (vectors F G c d s)) =
      base (rows F) (rows G) ⊔ s.sup (vertex (units c) (units d)) := by
  simp only [vectors, Set.Sum.elim_range, EquivLike.range_comp, Submodule.span_union,
    span_pair, Basis.span_eq, base, sup_assoc]
  rw [span_selected s (selected c d)]
  simp only [selected, span_pair, Set.range_comp, TensorProduct.map₂_mk_top_top_eq_top]
  rfl

/-- Copy coordinates in the first two tensor factors. -/
@[expose] def clone (v : Fin n) (i : Fin (scale n)) :
    ((Fin n ⊕ Fin n) ⊕ Fin n) × Fin (scale n) :=
  (.inl (.inr v), i)

/-- Original coordinates in the last tensor factor. -/
@[expose] def orig (v : Fin n) (i : Fin (scale n)) :
    ((Fin n ⊕ Fin n) ⊕ Fin n) × Fin (scale n) :=
  (.inl (.inl v), i)

private theorem matrix_rank (E : Fin n → Fin n → Bool) (S T K : Finset (Fin n)) :
    ((matrix (scale n) E S T K).map (Int.cast : ℤ → ℚ)).rank =
      finrank ℚ ↥(base (rows (relations (scale n) E S)) (rows (relations (scale n) (flip E) T)) ⊔
        K.sup (vertex (units clone) (units orig))) := by
  rw [← vectors_span,
    ← (coordinates (J := ((Fin n ⊕ Fin n) ⊕ Fin n) × Fin (scale n))).finrank_map_eq,
    Submodule.map_span, ← Set.range_comp, ← Matrix.finrank_span_range_row]
  apply congrArg (fun M : Submodule ℚ _ => finrank ℚ M)
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext p q
  simp only [Matrix.row, Matrix.map_apply]
  rcases q with ⟨x, y, z⟩
  rcases p with ⟨i, u, v⟩ | ⟨i, u, v⟩ | ⟨i, u, v⟩ | ⟨v, a, b, k⟩
  case inr.inr.inr =>
    by_cases hv : v ∈ K <;>
      simp [vectors, hv, selected, pair, coord_pure, Pi.single_apply, matrix,
        Matrix.row, clone, orig, ite_and, mul_ite]
  all_goals
    simp [vectors, pair, coord_pure, Pi.single_apply, matrix, Matrix.row,
      ite_and, mul_ite, ite_mul]

/-- The exact matrix test on every input is the test on the three tensor factors. -/
theorem shortlist_eq (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)) :
    shortlist n E S T =
      keep (rows (relations (scale n) (fun i j => (E.get i).get j) S))
        (rows (relations (scale n) (flip (fun i j => (E.get i).get j)) T))
        (units clone) (units orig) (scale n) := by
  simp only [shortlist, keep, matrix_rank]

end
end Cslib.Complexity.OCT.RankTensor
