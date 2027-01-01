/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.Tactic.Linarith

/-!
# Families with pairwise nonpositive inner products

For the geometric lemma [GuruswamiRudraSudan2025, Lemma 4.4.3, part 1], choose a
subset whose sum has maximum norm. Removing or adding one vector shows that the
sum strictly separates the two parts. Each part is linearly independent.
-/

public section

namespace Cslib.ForMathlib.InnerProductGeometry

open Finset Module
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {s : Finset ι}

/-- At most twice the dimension many nonzero vectors can have all pairwise inner
products nonpositive [GuruswamiRudraSudan2025, Lemma 4.4.3]. -/
theorem card_le_two_mul_finrank_of_inner_nonpos [Module.Finite ℝ E]
    (hne : ∀ i ∈ s, v i ≠ 0) (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ 0) :
    s.card ≤ 2 * finrank ℝ E := by
  classical
  obtain ⟨a, ha, hmax⟩ := exists_max_image s.powerset (fun t => ‖∑ i ∈ t, v i‖ ^ 2)
    ⟨∅, by simp⟩
  have hsub := mem_powerset.mp ha
  let u := ∑ i ∈ a, v i
  have bound (t : Finset ι) (ht : t ⊆ s) (w : E) (hw : ∀ i ∈ t, 0 < ⟪w, v i⟫) :
      t.card ≤ finrank ℝ E := by
    have hl := LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero
      (innerₗ E) (fun _ hx => real_inner_self_pos.mpr hx) (innerₗ E w)
      (fun i : ↥t => v i) (fun i => hw i i.property)
      (fun i j hij => hv i (ht i.property) j (ht j.property) (mt Subtype.ext hij))
    rw [← Fintype.card_coe]
    exact hl.fintype_card_le_finrank
  have ha' : a.card ≤ finrank ℝ E := by
    refine bound a hsub u fun i hi => ?_
    have h := hmax (a.erase i) (mem_powerset.mpr ((erase_subset i a).trans hsub))
    rw [sum_erase_eq_sub hi, norm_sub_sq_real] at h
    unfold u
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (hne i (hsub hi)))]
  have hb : (s \ a).card ≤ finrank ℝ E := by
    refine bound _ sdiff_subset (-u) fun i hi => ?_
    obtain ⟨his, hia⟩ := mem_sdiff.mp hi
    have h := hmax (insert i a) (mem_powerset.mpr (insert_subset his hsub))
    rw [sum_insert hia, add_comm, norm_add_sq_real] at h
    rw [inner_neg_left]
    unfold u
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (hne i his))]
  have := card_sdiff_add_card_eq_card hsub
  omega

/-- The two signs of each basis vector give equality in the nonpositive inner product
bound [GuruswamiRudraSudan2025, Exercise 4.15]. -/
theorem exists_signed_unit_vectors (ι : Type*) [Fintype ι] :
    ∃ v : ι × Bool → EuclideanSpace ℝ ι, (∀ i, ⟪v i, v i⟫ = 1) ∧
      ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0 := by
  classical
  refine ⟨fun p => EuclideanSpace.single p.1 (if p.2 then 1 else -1), ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b <;> simp
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    by_cases hij : i = j
    · subst j
      cases b <;> cases c <;> simp_all [EuclideanSpace.inner_single_left]
    · simp [EuclideanSpace.inner_single_left, hij]

end Cslib.ForMathlib.InnerProductGeometry
