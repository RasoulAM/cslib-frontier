/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Plotkin's two-block construction

Exercise 2.19(1–3) of [GuruswamiRudraSudan2025]. Subtraction removes the first
component. After decoding the second component, discrepancies between the two
estimates of the first component become erasures.
-/

public section

namespace Cslib.Code

open Matrix Module Finset

variable {F ι : Type*} [Field F]

/-- Combine two codewords as `(u, u + v)`. -/
def plotkinMap (C D : Submodule F (ι → F)) : (C × D) →ₗ[F] (ι ⊕ ι → F) where
  toFun p := Sum.elim p.1.val (p.1.val + p.2.val)
  map_add' a b := by ext (i | i) <;> simp [add_add_add_comm]
  map_smul' a b := by ext (i | i) <;> simp [mul_add]

theorem plotkinMap_injective (C D : Submodule F (ι → F)) :
    Function.Injective (plotkinMap C D) := by
  rintro ⟨u, v⟩ ⟨x, y⟩ h
  have hu : u = x := Subtype.ext (funext fun i => congrFun h (.inl i))
  subst x
  exact Prod.ext rfl (Subtype.ext (add_left_cancel
    (show u.val + v.val = u.val + y.val from funext fun i => congrFun h (.inr i))))

theorem finrank_range_plotkinMap [Finite ι] (C D : Submodule F (ι → F)) :
    finrank F (LinearMap.range (plotkinMap C D)) = finrank F C + finrank F D := by
  rw [LinearMap.finrank_range_of_inj (plotkinMap_injective C D), finrank_prod]

/-- The block generator uses two copies of the first matrix above a zero block
and the second matrix. -/
theorem range_vecMulLinear_plotkin {κ σ : Type*} [Fintype κ] [Fintype σ]
    (G : Matrix κ ι F) (H : Matrix σ ι F) :
    LinearMap.range (fromBlocks G G 0 H).vecMulLinear =
      LinearMap.range (plotkinMap (LinearMap.range G.vecMulLinear)
        (LinearMap.range H.vecMulLinear)) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(⟨_, LinearMap.mem_range_self _ (x ∘ Sum.inl)⟩,
      ⟨_, LinearMap.mem_range_self _ (x ∘ Sum.inr)⟩), ?_⟩
    conv_rhs => rw [vecMulLinear_apply, vecMul_fromBlocks, vecMul_zero, add_zero]
    rfl
  · rintro ⟨⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩, rfl⟩
    refine ⟨Sum.elim x y, ?_⟩
    rw [vecMulLinear_apply, vecMul_fromBlocks, vecMul_zero, add_zero]
    rfl

variable [Fintype ι] [DecidableEq F]

theorem minDist_range_plotkinMap (C D : Submodule F (ι → F)) :
    minDist (LinearMap.range (plotkinMap C D) : Set (ι ⊕ ι → F)) =
      min (2 * minDist (C : Set (ι → F))) (minDist (D : Set (ι → F))) := by
  have he : (LinearMap.range (plotkinMap C D) : Set (ι ⊕ ι → F)) =
      Set.image2 (fun u v => Sum.elim u (u + v)) (C : Set (ι → F)) (D : Set (ι → F)) := by
    ext w
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact ⟨_, u.property, _, v.property, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  rw [he, minDist_image2_sumElim_add ⟨0, C.zero_mem⟩ ⟨0, D.zero_mem⟩]

variable [DecidableEq ι]

/-- Recover the difference, erase disagreements and decode the first component. -/
def decodePlotkin (a : Finset ι → (ι → F) → (ι → F)) (b : (ι → F) → (ι → F))
    (y z : ι → F) : (ι → F) × (ι → F) :=
  let v := b (z - y)
  (a (univ.filter fun i => z i - y i ≠ v i) y, v)

/-- A mismatched difference costs an erasure. An undetected error in the first
half must have corrupted both halves. -/
private theorem plotkin_error_budget (u v y z : ι → F) :
    let E := univ.filter fun i => z i - y i ≠ v i
    2 * #(disagreementsOutside E y u) + #E ≤ hammingDist y u + hammingDist z (u + v) := by
  dsimp only
  simp only [disagreementsOutside, mem_filter, mem_univ, true_and, hammingDist, card_filter,
    Pi.add_apply, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases he : z i - y i = v i
  · have hi : z i = u i + v i ↔ y i = u i := by
      rw [sub_eq_iff_eq_add.mp he, add_comm, add_left_inj]
    by_cases h : y i = u i
    · simp [hi.mpr h, h]
    · simp [he, hi, h]
  · have hi : y i ≠ u i ∨ z i ≠ u i + v i := by
      by_contra! h
      exact he (by rw [h.1, h.2, add_sub_cancel_left])
    rcases hi with hi | hi <;> simp [he, hi]

theorem decodePlotkin_eq (C D : Submodule F (ι → F))
    (a : Finset ι → (ι → F) → (ι → F)) (b : (ι → F) → (ι → F))
    (ha : ∀ u ∈ C, ∀ E y, ((2 * #(disagreementsOutside E y u) + #E : ℕ) : ℕ∞) <
      minDist (C : Set (ι → F)) → a E y = u)
    (hb : ∀ v ∈ D, ∀ z, 2 * (hammingDist z v : ℕ∞) < minDist (D : Set (ι → F)) → b z = v)
    {u v : ι → F} (hu : u ∈ C) (hv : v ∈ D) (y z : ι → F)
    (h : 2 * ((hammingDist y u + hammingDist z (u + v) : ℕ) : ℕ∞) <
      minDist (LinearMap.range (plotkinMap C D) : Set (ι ⊕ ι → F))) :
    decodePlotkin a b y z = (u, v) := by
  rw [minDist_range_plotkinMap, lt_min_iff] at h
  have he := plotkin_error_budget u v y z
  have hd : hammingDist (z - y) v ≤ hammingDist y u + hammingDist z (u + v) :=
    le_trans (Nat.le_add_left _ _) he
  have hv' := hb v hv (z - y)
    (lt_of_le_of_lt (mul_le_mul_right (Nat.cast_le.mpr hd) _) h.2)
  have hu' := ha u hu _ y (lt_of_le_of_lt (Nat.cast_le.mpr he)
    (lt_of_not_ge fun hn => h.1.not_ge (mul_le_mul_right hn _)))
  simp [decodePlotkin, hv', hu']

end Cslib.Code
