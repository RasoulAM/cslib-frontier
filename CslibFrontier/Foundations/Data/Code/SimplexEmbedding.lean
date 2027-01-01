/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Geometry.Euclidean.Obtuse

/-!
# Real simplex embeddings of Hamming words

Center the standard basis and work in the orthogonal complement of the constant vector.
The resulting embedding saves one real dimension per coordinate in the geometric
Plotkin argument [GuruswamiRudraSudan2025, Lemma 4.4.4 and Exercise 4.13].
-/

public section

open Finset Module Submodule Real
open scoped RealInnerProductSpace

namespace Cslib.Code

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [Nontrivial α] [DecidableEq α]

/-- A regular simplex with one unit vector per letter in dimension one less than the
alphabet size. Its off-diagonal inner products attain the negative-correlation bound. -/
theorem exists_unit_simplex (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ v : α → EuclideanSpace ℝ (Fin (Fintype.card α - 1)), ∀ a b,
      ⟪v a, v b⟫ = if a = b then 1 else -1 / (Fintype.card α - 1 : ℝ) := by
  let q : ℝ := Fintype.card α
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have hq0 := zero_lt_one.trans hq
  let u : EuclideanSpace ℝ α := WithLp.toLp 2 (fun _ => 1)
  have hu : ⟪u, u⟫ = q := by rw [PiLp.inner_apply]; simp [u, q]
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, inner_zero_left] at hu
    exact hq0.ne hu
  let S := (ℝ ∙ u)ᗮ
  have : Fact (finrank ℝ (EuclideanSpace ℝ α) = Fintype.card α - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace, Nat.sub_add_cancel Fintype.card_pos]⟩
  have hs : finrank ℝ S = Fintype.card α - 1 :=
    finrank_orthogonal_span_singleton hu0
  let e := ((stdOrthonormalBasis ℝ S).reindex (finCongr hs)).repr
  let w (a : α) := EuclideanSpace.single a (1 : ℝ) - q⁻¹ • u
  have hw (a : α) : w a ∈ S := by
    rw [mem_orthogonal_singleton_iff_inner_right, show w a = _ from rfl,
      inner_sub_right, real_inner_smul_right, hu, inv_mul_cancel₀ hq0.ne']
    simp [EuclideanSpace.inner_single_right, u]
  refine ⟨fun a => √(q / (q - 1)) • e ⟨w a, hw a⟩, fun a b => ?_⟩
  have hw' := mem_orthogonal_singleton_iff_inner_right.mp (hw b)
  rw [real_inner_smul_left, real_inner_smul_right, e.inner_map_map, coe_inner]
  change _ * (_ * ⟪w a, w b⟫) = _
  rw [← mul_assoc, ← sq, sq_sqrt (div_nonneg hq0.le (sub_pos.mpr hq).le)]
  have he : ⟪w a, w b⟫ = (if a = b then (1 : ℝ) else 0) - q⁻¹ := by
    change ⟪EuclideanSpace.single a 1 - q⁻¹ • u, w b⟫ = _
    rw [inner_sub_left, real_inner_smul_left, hw', mul_zero, sub_zero,
      EuclideanSpace.inner_single_left]
    simp [w, u, PiLp.single_apply]
  rw [he]
  change _ = if a = b then 1 else -1 / (q - 1)
  have h1 := sub_pos.mpr hq
  split_ifs <;> field_simp; ring

/-- Mapping lemma in dimension `n(q - 1)` instead of `nq`. The scale is common to all
words, including when the two inputs coincide. -/
theorem exists_inner_eq_one_sub_hammingDist (ι α : Type*) [Fintype ι] [Nonempty ι]
    [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ f : (ι → α) → EuclideanSpace ℝ (ι × Fin (Fintype.card α - 1)), ∀ x y,
      ⟪f x, f y⟫ = 1 - Fintype.card α / (Fintype.card α - 1 : ℝ) *
        (hammingDist x y / (Fintype.card ι : ℝ)) := by
  obtain ⟨v, hv⟩ := exists_unit_simplex α
  let n : ℝ := Fintype.card ι
  let q : ℝ := Fintype.card α
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := ι))
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  let w (x : ι → α) : EuclideanSpace ℝ (ι × Fin (Fintype.card α - 1)) :=
    WithLp.toLp 2 fun ij => v (x ij.1) ij.2
  refine ⟨fun x => √(n⁻¹) • w x, fun x y => ?_⟩
  have hi : ⟪w x, w y⟫ = ∑ i, ⟪v (x i), v (y i)⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (PiLp.inner_apply (𝕜 := ℝ) (v (x i)) (v (y i))).symm
  have he (i : ι) : ⟪v (x i), v (y i)⟫ =
      1 - (if x i ≠ y i then q / (q - 1) else 0) := by
    have h1 := sub_pos.mpr hq
    rw [hv]
    change (if x i = y i then (1 : ℝ) else -1 / (q - 1)) = _
    by_cases h : x i = y i
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h]
      field_simp
      ring
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    sq_sqrt (by positivity), hi]
  simp only [he, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_univ, mul_one]
  change n⁻¹ * (n - (hammingDist x y : ℝ) * (q / (q - 1))) =
    1 - q / (q - 1) * (hammingDist x y / n)
  rw [mul_sub, inv_mul_cancel₀ hn.ne']
  ring

/-- The simplex embedding and the geometric lemma give the threshold Plotkin
estimate requested in Exercise 4.13. The combinatorial Plotkin bound is sharper for
alphabets of size greater than two. -/
theorem card_le_two_mul_of_hammingDist {C : Finset (ι → α)}
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      (Fintype.card α - 1) * Fintype.card ι ≤ Fintype.card α * hammingDist x y) :
    C.card ≤ 2 * ((Fintype.card α - 1) * Fintype.card ι) := by
  obtain ⟨f, hf⟩ := exists_inner_eq_one_sub_hammingDist ι α
  have hq : 1 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnz (x : ι → α) (_ : x ∈ C) : f x ≠ 0 := by
    intro he
    have hx := hf x x
    simp [he] at hx
  have hb := ForMathlib.InnerProductGeometry.card_le_two_mul_finrank_of_inner_nonpos hnz
    (fun x hx y hy hne => by
      rw [hf, sub_nonpos, div_mul_div_comm, le_div_iff₀ (mul_pos (sub_pos.mpr hq) hn), one_mul]
      have ht := h x hx y hy hne
      have hq' : 1 ≤ Fintype.card α := Fintype.card_pos
      exact_mod_cast ht)
  simpa only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    mul_comm (Fintype.card ι)] using hb

end Cslib.Code
