/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Duality
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic

/-!
# Matrix descriptions and uniform projections of linear codes

A basis of the smaller of a code and its dual determines the code. Restriction to fewer
coordinates than the dual distance has equal-sized fibers [GuruswamiRudraSudan2025,
Proposition 2.3.3 and Exercises 2.10, 2.11, 2.14].
-/

public section

namespace Cslib.Code

open BitString Matrix Module

variable {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]

/-- The two matrix descriptions have complementary row counts. -/
theorem exists_generator_and_parityCheck (C : Submodule F (ι → F)) :
    ∃ (G : Matrix (Fin (finrank F C)) ι F)
      (H : Matrix (Fin (Fintype.card ι - finrank F C)) ι F),
      LinearMap.range G.vecMulLinear = C ∧ parityCheckCode H = C := by
  obtain ⟨G, hG⟩ := exists_range_vecMulLinear_eq C
  have hd := finrank_orthogonal_add_finrank C
  rw [show Fintype.card ι - finrank F C = finrank F (orthogonal C) by omega]
  obtain ⟨H, hH⟩ := exists_range_vecMulLinear_eq (orthogonal C)
  refine ⟨G, H, hG, ?_⟩
  change LinearMap.ker H.mulVecLin = C
  rw [← orthogonal_range_transpose_mulVecLin, mulVecLin_transpose, hH, orthogonal_orthogonal]

/-- With length and dimension known, a single matrix of the smaller shape suffices.
The comparison of dimensions fixes the interpretation without an extra tag. -/
theorem exists_min_matrix_representation (C : Submodule F (ι → F)) :
    ∃ M : Matrix (Fin (min (finrank F C) (Fintype.card ι - finrank F C))) ι F,
      (if finrank F C ≤ Fintype.card ι - finrank F C then LinearMap.range M.vecMulLinear
       else parityCheckCode M) = C := by
  obtain ⟨G, H, hG, hH⟩ := exists_generator_and_parityCheck C
  by_cases h : finrank F C ≤ Fintype.card ι - finrank F C
  · rw [min_eq_left h]
    simp only [ite_eq_left h]
    exact ⟨G, hG⟩
  · rw [min_eq_right (le_of_not_ge h)]
    simp only [ite_eq_right h]
    exact ⟨H, hH⟩

omit [Fintype ι] in
/-- Number of words over a fixed pattern on any surjectively projected coordinates. -/
theorem natCard_projection_fiber [Finite ι] (C : Submodule F (ι → F)) (e : κ → ι)
    (h : punctureLinear C e = ⊤) (v : κ → F) :
    Nat.card {x : C // (x.val ∘ e) = v} = Nat.card F ^ (finrank F C - Fintype.card κ) := by
  let f := (LinearMap.funLeft F F e).domRestrict C
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, hxy⟩ := mem_punctureLinear.mp (show y ∈ punctureLinear C e by simp [h])
    exact ⟨⟨x, hx⟩, hxy⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi] at hr
  have he : {x : C // (x.val ∘ e) = v} ≃ LinearMap.ker f :=
    AddMonoidHom.fiberEquivKerOfSurjective (f := f.toAddMonoidHom) hs v
  rw [Nat.card_congr he, Module.natCard_eq_pow_finrank (K := F),
    show finrank F (LinearMap.ker f) = finrank F C - Fintype.card κ by omega]

/-- Dual distance greater than the number of sampled positions gives exact uniformity,
including the empty projection. -/
theorem natCard_projection_fiber_of_lt_dual_distance [DecidableEq F]
    (C : Submodule F (ι → F)) (e : κ ↪ ι)
    (hd : (Fintype.card κ : ℕ∞) < minDist (orthogonal C : Set (ι → F))) (v : κ → F) :
    Nat.card {x : C // (x.val ∘ e) = v} = Nat.card F ^ (finrank F C - Fintype.card κ) := by
  apply natCard_projection_fiber
  apply Submodule.eq_top_of_finrank_eq
  have h := finrank_orthogonal_add_finrank (punctureLinear C e)
  rwa [orthogonal_punctureLinear, shortenLinear_eq_bot_of_card_lt_minDist _ _ hd,
    finrank_bot, zero_add, ← finrank_pi (R := F)] at h

omit [Fintype ι] in
/-- A nonzero entry in a generator column suffices for uniformity in that coordinate. -/
theorem natCard_coordinate_fiber [Finite ι] (G : Matrix κ ι F) {i : ι} {j : κ}
    (h : G j i ≠ 0) (a : F) :
    Nat.card {x : LinearMap.range G.vecMulLinear // x.val i = a} =
      Nat.card F ^ (finrank F (LinearMap.range G.vecMulLinear) - 1) := by
  classical
  let C := LinearMap.range G.vecMulLinear
  have ht : punctureLinear C (fun _ : Unit => i) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    refine mem_punctureLinear.mpr ⟨_, LinearMap.mem_range_self _ (Pi.single j (y () / G j i)), ?_⟩
    funext u
    simp [single_vecMul, div_mul_cancel₀ _ h]
  have he : {x : C // x.val i = a} ≃ {x : C // x.val ∘ (fun _ : Unit => i) = fun _ => a} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hx => funext fun _ => hx, fun hx => congrFun hx ()⟩
  rw [Nat.card_congr he, natCard_projection_fiber _ _ ht, Fintype.card_unit]

/-- Orthogonal rows suffice precisely when the row and kernel dimensions agree.
Without the dimension hypothesis the product only certifies inclusion. -/
theorem range_vecMulLinear_eq_parityCheckCode_iff {ρ : Type*}
    (G : Matrix κ ι F) (H : Matrix ρ ι F)
    (hd : finrank F (LinearMap.range G.vecMulLinear) + H.rank = Fintype.card ι) :
    LinearMap.range G.vecMulLinear = parityCheckCode H ↔ G * Hᵀ = 0 := by
  classical
  constructor
  · intro he
    ext i j
    have hi : G i ∈ parityCheckCode H := by
      rw [← he]
      exact ⟨Pi.single i 1, single_one_vecMul i G⟩
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using
      congrFun (mem_parityCheckCode.mp hi) j
  · intro he
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Nat.add_right_cancel (hd.trans
        ((add_comm _ _).trans (finrank_parityCheckCode_add_rank H)).symm))
    rintro _ ⟨x, rfl⟩
    rw [mem_parityCheckCode, vecMulLinear_apply, ← vecMul_transpose, vecMul_vecMul, he,
      vecMul_zero]

end Cslib.Code
