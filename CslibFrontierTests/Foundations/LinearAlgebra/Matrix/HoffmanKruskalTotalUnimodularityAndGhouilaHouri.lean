/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.HoffmanKruskalTotalUnimodularityAndGhouilaHouri
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Verification tests for `HoffmanKruskalTotalUnimodularityAndGhouilaHouri`

Concrete non-vacuous witnesses, `assert_not_exists Real` and `assert_not_exists Complex`
verification, and computable `Decidable` instance synthesis checks for
`CslibFrontier.Foundations.LinearAlgebra.Matrix.HoffmanKruskalTotalUnimodularityAndGhouilaHouri`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.HoffmanKruskalTU

open Cslib.Matrix.TotalUnimodularity

/-! ### 1. Computable `Decidable` synthesis, ordered minors, closure algebra, and `tuPivot` -/

private def hadamard2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, -1]

private def signedC3 : Matrix (Fin 3) (Fin 3) ℤ :=
  digraphIncMatrix ![(0, 2), (1, 0), (2, 1)]

private def intervalAsym : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 1, 1, 0; 0, 1, 1, 1; 1, 1, 0, 0]

private theorem signedC3_tu : IsTotallyUnimodular signedC3 :=
  digraphIncMatrix_tu ![(0, 2), (1, 0), (2, 1)]

-- A loop cancels, parallel columns add, and a reverse arc contributes the opposite sign.
example :
    let B : Matrix (Fin 2) (Fin 4) ℤ := digraphIncMatrix ![(0, 0), (0, 1), (0, 1), (1, 0)]
    (B.mulVec ![11, 3, 5, 2]) 0 = 6 ∧ (B.mulVec ![11, 3, 5, 2]) 1 = -6 := by
  decide

private theorem hadamard2_not_tu : ¬ IsTotallyUnimodular hadamard2 := by
  intro htu
  have hd := htu 2 id id Function.injective_id Function.injective_id
  have hdet : (hadamard2.submatrix id id).det = -2 := by decide
  rw [hdet] at hd
  revert hd
  decide

example :
    Decidable (IsTriSign 0) ×
    Decidable (IsOrderedTotallyUnimodular signedC3) ×
    Decidable (IsTotallyUnimodular signedC3) :=
  (inferInstance, inferInstance, inferInstance)

example :
    IsTriSign (-1) ∧ IsTriSign 0 ∧ IsTriSign 1 ∧ ¬ IsTriSign 2 ∧
    IsTotallyUnimodular (0 : Matrix (Fin 2) (Fin 3) ℤ) ∧
    IsOrderedTotallyUnimodular signedC3 ∧
    IsTotallyUnimodular signedC3 ∧
    ¬ IsTotallyUnimodular hadamard2 ∧
    ¬ IsTotallyUnimodular c3IncMatrix := by
  have hord := (isTotallyUnimodular_iff_ordered_and_mathlib signedC3).left.mp signedC3_tu
  have hz := (isTotallyUnimodular_iff_ordered_and_mathlib (0 : Matrix (Fin 2) (Fin 3) ℤ)).right
    |>.right.right.right.right
  have hc3 := canonical_tu_families_poincare_bipartite_interval_and_c3.right.right.right.right.left
  exact ⟨by decide, by decide, by decide, by decide, hz, hord, signedC3_tu, hadamard2_not_tu, hc3⟩

example :
    _root_.Matrix.IsTotallyUnimodular signedC3 ∧
    (∀ (k : ℕ), k ≤ min 3 3 → ∀ (r : Fin k ↪o Fin 3) (c : Fin k ↪o Fin 3),
      IsTriSign (signedC3.submatrix r c).det) ∧
    IsTotallyUnimodular (Matrix.of fun (_ : Fin 0) (_ : Fin 3) => (7 : ℤ)) ∧
    (∀ i j : Fin 3, IsTriSign (signedC3 i j)) := by
  have h := isTotallyUnimodular_iff_ordered_and_mathlib signedC3
  have h0 := isTotallyUnimodular_iff_ordered_and_mathlib
    (Matrix.of fun (_ : Fin 0) (_ : Fin 3) => (7 : ℤ))
  exact ⟨h.right.right.left.mp signedC3_tu,
    h.right.left.mp signedC3_tu,
    h0.right.right.right.right.left (Or.inl rfl),
    h.right.right.right.left signedC3_tu⟩

example :
    let nonTri : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 3; 2, 5]
    IsTotallyUnimodular signedC3.transpose ∧
    IsTotallyUnimodular (signedC3.submatrix ![0, 0] id) ∧
    IsTotallyUnimodular (appendColVec signedC3 ![0, -1, 0]) ∧
    IsTotallyUnimodular (appendRowVec signedC3 ![0, 0, 0]) ∧
    IsTotallyUnimodular (appendColVec signedC3 (fun i => signedC3 i 1)) ∧
    IsTotallyUnimodular (appendRowVec signedC3 (fun j => signedC3 0 j)) ∧
    IsTotallyUnimodular (tuPivot signedC3 0 0) ∧
    tuPivot (tuPivot nonTri 0 0) 0 0 = nonTri := by
  dsimp only
  have hc := isTotallyUnimodular_closure_and_pivot signedC3
  have hnt :=
    (isTotallyUnimodular_closure_and_pivot !![-1, 3; 2, 5]).right.right.right.right
      |>.right.right.right
  have hs00 : signedC3 0 0 = 1 ∨ signedC3 0 0 = -1 := by decide
  refine ⟨hc.left.mpr signedC3_tu, hc.right.left signedC3_tu ![0, 0] id, ?_, ?_,
    (hc.right.right.right.right.right.right.left signedC3_tu).left 1,
    (hc.right.right.right.right.right.right.left signedC3_tu).right 0,
    (hc.right.right.right.right.right.right.right 0 0 hs00).right.mpr signedC3_tu,
    (hnt 0 0 (Or.inr rfl)).left⟩
  · refine hc.right.right.right.right.left signedC3_tu ![0, -1, 0] (Or.inr ⟨1, Or.inr rfl, ?_⟩)
    intro i hi
    fin_cases i
    · rfl
    · exact absurd rfl hi
    · rfl
  · exact hc.right.right.right.right.right.left signedC3_tu ![0, 0, 0]
      (Or.inl fun j => by fin_cases j <;> rfl)

/-! ### 2. Ghouila-Houri equitable signings, Gomory–Camion, and Camion `4 ∣` criterion -/

example :
    (∃ s : Fin 3 → ℤ,
      (∀ i ∈ (Finset.univ : Finset (Fin 3)), s i = 1 ∨ s i = -1) ∧
      (∀ j : Fin 3, IsTriSign (∑ i : Fin 3, s i * signedC3 i j))) ∧
    ¬ (∀ R : Finset (Fin 3), ∃ s : Fin 3 → ℤ,
      (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
      ∀ j : Fin 3, IsTriSign (∑ i : Fin 3, s i * c3IncMatrix i j)) := by
  have hntu :=
    canonical_tu_families_poincare_bipartite_interval_and_c3.right.right.right.right.left
  obtain ⟨s, hs_on, _, hs_tri⟩ :=
    (ghouila_houri_equitable_signing_iff signedC3).left.mp signedC3_tu Finset.univ
  exact ⟨⟨s, hs_on, hs_tri⟩,
    fun h => hntu ((ghouila_houri_equitable_signing_iff c3IncMatrix).left.mpr h)⟩

example :
    (c3IncMatrix.det = 2 ∨ c3IncMatrix.det = -2) ∧
    (∀ i j : Fin 3, c3IncMatrix.adjugate i j = 1 ∨ c3IncMatrix.adjugate i j = -1) ∧
    (∀ i : Fin 3, Even (∑ j : Fin 3, c3IncMatrix i j)) ∧
    (∀ j : Fin 3, Even (∑ i : Fin 3, c3IncMatrix i j)) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, c3IncMatrix i j) % 4 = 2 ∧
    ¬ ((4 : ℤ) ∣ ∑ i : Fin 3, ∑ j : Fin 3, c3IncMatrix i j) := by
  have hent : ∀ i j : Fin 3, IsTriSign (c3IncMatrix i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : ¬ IsTriSign c3IncMatrix.det := by decide
  have hproper : ∀ (t : ℕ), t < 3 → ∀ (r c : Fin t → Fin 3),
      Function.Injective r → Function.Injective c → IsTriSign (c3IncMatrix.submatrix r c).det := by
    intro t ht r c _ _
    rcases t with _ | _ | _ | t'
    · rw [Matrix.det_fin_zero]; decide
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply]; exact hent (r 0) (c 0)
    · rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      generalize r 0 = r0, r 1 = r1, c 0 = c0, c 1 = c1
      fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;> decide
    · omega
  exact (gomory_camion_minimal_nonTU_structure c3IncMatrix hent hdet hproper).right

example :
    ((4 : ℤ) ∣ ∑ i ∈ (Finset.univ : Finset (Fin 3)),
      ∑ j ∈ (Finset.univ : Finset (Fin 3)), signedC3 i j) ∧
    ¬ (∀ (R C : Finset (Fin 3)), R.Nonempty → C.Nonempty →
      (∀ i ∈ R, Even (∑ j ∈ C, c3IncMatrix i j)) →
      (∀ j ∈ C, Even (∑ i ∈ R, c3IncMatrix i j)) →
      (4 : ℤ) ∣ ∑ i ∈ R, ∑ j ∈ C, c3IncMatrix i j) := by
  have hent_s : ∀ i j : Fin 3, IsTriSign (signedC3 i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hent_c3 : ∀ i j : Fin 3, IsTriSign (c3IncMatrix i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hntu :=
    canonical_tu_families_poincare_bipartite_interval_and_c3.right.right.right.right.left
  have hrow_s : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Even (∑ j ∈ (Finset.univ : Finset (Fin 3)), signedC3 i j) := by
    intro i _
    fin_cases i <;> decide
  have hcol_s : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Even (∑ i ∈ (Finset.univ : Finset (Fin 3)), signedC3 i j) := by
    intro j _
    fin_cases j <;> decide
  exact ⟨(camion_eulerian_submatrix_iff signedC3 hent_s).mp signedC3_tu
      Finset.univ Finset.univ ⟨0, Finset.mem_univ 0⟩ ⟨0, Finset.mem_univ 0⟩ hrow_s hcol_s,
    fun h => hntu ((camion_eulerian_submatrix_iff c3IncMatrix hent_c3).mpr h)⟩

/-! ### 3. Hoffman–Kruskal polyhedra, boxes, and canonical TU families (`C_3`, `K_{2,3}`, `C_5`) -/

private def tuBoxMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, 0]

private theorem tuBoxMat_tu : IsTotallyUnimodular tuBoxMat := by
  have h01 : ∀ i j : Fin 2, tuBoxMat i j = 0 ∨ tuBoxMat i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hcol : ∀ j i₁ i₂ i₃ : Fin 2, i₁ ≤ i₂ → i₂ ≤ i₃ →
      tuBoxMat i₁ j = 1 → tuBoxMat i₃ j = 1 → tuBoxMat i₂ j = 1 := by
    intro j i₁ i₂ i₃; fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide
  exact canonical_tu_families_poincare_bipartite_interval_and_c3.right.right.left
    tuBoxMat h01 (Or.inl hcol)

example :
    (∀ (b : Fin 2 → ℤ) (x : Fin 2 → ℚ), IsPolyhedronExtremePt tuBoxMat b x → IsIntegralVec x) ∧
    (∀ (l u c d : Fin 2 → ℤ) (x : Fin 2 → ℚ),
      IsBoxPolyhedronExtremePt tuBoxMat l u c d x → IsIntegralVec x) ∧
    (∃ z : Fin 2 → ℤ,
      inRatBoxPolyhedron tuBoxMat ![0, 0] ![1, 1] ![1, 0] ![2, 1] (fun j => (z j : ℚ))) := by
  have hk := hoffman_kruskal_integral_polyhedra_iff tuBoxMat
  refine ⟨hk.left.mp tuBoxMat_tu, hk.right.left.mp tuBoxMat_tu,
    hk.right.right tuBoxMat_tu ![0, 0] ![1, 1] ![1, 0] ![2, 1] ?_⟩
  refine ⟨![(1 / 2 : ℚ), (1 / 2 : ℚ)], fun j => ?_, fun i => ?_⟩
  · fin_cases j
    · change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1
      constructor <;> norm_num
    · change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1
      constructor <;> norm_num
  · fin_cases i
    · change (1 : ℚ) ≤ (tuBoxMat.map (Int.cast : ℤ → ℚ)).mulVec ![(1 / 2 : ℚ), (1 / 2 : ℚ)] 0 ∧
        (tuBoxMat.map (Int.cast : ℤ → ℚ)).mulVec ![(1 / 2 : ℚ), (1 / 2 : ℚ)] 0 ≤ 2
      simp only [tuBoxMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one]
      constructor <;> norm_num
    · change (0 : ℚ) ≤ (tuBoxMat.map (Int.cast : ℤ → ℚ)).mulVec ![(1 / 2 : ℚ), (1 / 2 : ℚ)] 1 ∧
        (tuBoxMat.map (Int.cast : ℤ → ℚ)).mulVec ![(1 / 2 : ℚ), (1 / 2 : ℚ)] 1 ≤ 1
      simp only [tuBoxMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero]
      constructor <;> norm_num

private def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance : DecidableRel k23Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)))

private def c5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

private instance : DecidableRel c5Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

private theorem k23_bipartite : k23Graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < 2 then 0 else 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · have hn : ¬ v.val < 2 := by omega
    simp only [hu, hn, ↓reduceIte]
    exact Fin.zero_ne_one
  · have hn : ¬ u.val < 2 := by omega
    simp only [hv, hn, ↓reduceIte]
    exact Ne.symm Fin.zero_ne_one

private theorem c5_not_bipartite : ¬ c5Graph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (Or.inl rfl)
  have h12 : c 1 ≠ c 2 := c.valid (Or.inl rfl)
  have h23 : c 2 ≠ c 3 := c.valid (Or.inl rfl)
  have h34 : c 3 ≠ c 4 := c.valid (Or.inl rfl)
  have h40 : c 4 ≠ c 0 := c.valid (Or.inl rfl)
  have hv01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have hv12 : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  have hv23 : (c 2).val ≠ (c 3).val := fun h => h23 (Fin.ext h)
  have hv34 : (c 3).val ≠ (c 4).val := fun h => h34 (Fin.ext h)
  have hv40 : (c 4).val ≠ (c 0).val := fun h => h40 (Fin.ext h)
  have hb0 := (c 0).isLt
  have hb1 := (c 1).isLt
  have hb2 := (c 2).isLt
  have hb3 := (c 3).isLt
  have hb4 := (c 4).isLt
  omega

private def k2Graph : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel k2Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

private theorem k2_inc_tu : IsTotallyUnimodular (undirIncMatrix k2Graph) := by
  have h01 : ∀ i : Fin 2, ∀ j : Fin (undirEdgeList k2Graph).length,
      undirIncMatrix k2Graph i j = 0 ∨ undirIncMatrix k2Graph i j = 1 := by
    intro i j
    dsimp only [undirIncMatrix]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcol : ∀ j : Fin (undirEdgeList k2Graph).length, ∀ i₁ i₂ i₃ : Fin 2,
      i₁ ≤ i₂ → i₂ ≤ i₃ →
      undirIncMatrix k2Graph i₁ j = 1 → undirIncMatrix k2Graph i₃ j = 1 →
      undirIncMatrix k2Graph i₂ j = 1 := by
    intro _ i₁ i₂ i₃ h12 h23 h1 h3
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
    all_goals
      first
      | exact h1
      | exact h3
      | exfalso; revert h12 h23; decide
  exact canonical_tu_families_poincare_bipartite_interval_and_c3.right.right.left
    (undirIncMatrix k2Graph) h01 (Or.inl hcol)

example :
    let arcs : Fin 4 → Fin 4 × Fin 4 := ![(0, 0), (0, 1), (1, 2), (2, 3)]
    IsTotallyUnimodular (digraphIncMatrix arcs) ∧
    k2Graph.IsBipartite ∧
    IsTotallyUnimodular (undirIncMatrix k23Graph) ∧
    ¬ IsTotallyUnimodular (undirIncMatrix c5Graph) ∧
    IsTotallyUnimodular intervalAsym ∧
    c3IncMatrix.det = 2 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, c3IncMatrix i j) = 6 ∧
    IsPolyhedronExtremePt c3IncMatrix (fun _ => 1) (fun _ => (1 / 2 : ℚ)) ∧
    ¬ IsIntegralVec (fun _ : Fin 3 => (1 / 2 : ℚ)) ∧
    (∀ z : Fin 3 → ℤ, inRatPolyhedron c3IncMatrix (fun _ => 1) (fun j => (z j : ℚ)) →
      ∑ j : Fin 3, z j ≤ 1) := by
  dsimp only
  have hcan := canonical_tu_families_poincare_bipartite_interval_and_c3
  have hint_01 : ∀ i : Fin 3, ∀ j : Fin 4, intervalAsym i j = 0 ∨ intervalAsym i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hint_row : ∀ i : Fin 3, ∀ j₁ j₂ j₃ : Fin 4, j₁ ≤ j₂ → j₂ ≤ j₃ →
      intervalAsym i j₁ = 1 → intervalAsym i j₃ = 1 → intervalAsym i j₂ = 1 := by
    intro i j₁ j₂ j₃; fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> decide
  exact ⟨hcan.left ![(0, 0), (0, 1), (1, 2), (2, 3)],
    (hcan.right.left k2Graph).mp k2_inc_tu,
    (hcan.right.left k23Graph).mpr k23_bipartite,
    fun htu => c5_not_bipartite ((hcan.right.left c5Graph).mp htu),
    hcan.right.right.left intervalAsym hint_01 (Or.inr hint_row),
    hcan.right.right.right.left,
    hcan.right.right.right.right.right.left,
    hcan.right.right.right.right.right.right.left,
    hcan.right.right.right.right.right.right.right.left,
    hcan.right.right.right.right.right.right.right.right⟩

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.HoffmanKruskalTU
