/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecificLimits.Basic
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Parameters and error propagation for Elias product codes

Exercise 6.13 of [GuruswamiRudraSudan2025]. The factors are the Hamming parameters for
indices 3 through `n + 2`. A single erroneous row is correctable in every column. The event
that at least two independent rows fail gives the quadratic recurrence.
-/

public section

namespace Cslib.Code

open Filter Finset Probability
open scoped Topology

/-- The product of the Hamming rates stays above one eighth, including the empty product. -/
theorem hamming_rate_product_lower (n : ℕ) :
    1 / 8 ≤ ∏ i ∈ range n, (1 - ((i : ℝ) + 3) / (2 ^ (i + 3) - 1)) := by
  have aux (m : ℕ) : 8 * (m : ℝ) + 44 ≤ 3 * 2 ^ (m + 4 : ℕ) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; cast_linarith
  have hb (m : ℕ) : (1 + 4 * ((m : ℝ) + 5) / 2 ^ (m + 3)) / 8 ≤
      ∏ i ∈ range (m + 1), (1 - ((i : ℝ) + 3) / (2 ^ (i + 3) - 1)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [prod_range_succ]
      push_cast
      have h := aux m
      have h0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have ht : 0 < (2 : ℝ) ^ (m + 4) - 1 := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
        (sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))))
      rw [show (2 : ℝ) ^ (m + 3) = 2 ^ (m + 4) / 2 by rw [pow_succ]; ring]
      field_simp
      rw [show m + 1 + 3 = m + 4 by omega]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) + 4 by positivity)
        (show 0 ≤ 3 * (2 : ℝ) ^ (m + 4) - 8 * m - 44 by linarith)]
  cases n with
  | zero => norm_num
  | succ n => exact le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) (hb n)

/-- The product of relative minimum distances tends to zero. -/
theorem tendsto_hamming_distance_product :
    Tendsto (fun n => ∏ i ∈ range n, (3 : ℝ) / (2 ^ (i + 3) - 1)) atTop (𝓝 0) := by
  have h (i : ℕ) : (8 : ℝ) ≤ 2 ^ (i + 3) := by
    rw [pow_add]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]
  refine squeeze_zero (fun n => prod_nonneg fun i _ =>
    div_nonneg (by norm_num) (by linarith [h i])) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simpa only [prod_const, card_range] using
    (Finset.prod_le_prod₀ (s := range n) (f := fun i => (3 : ℝ) / (2 ^ (i + 3) - 1))
      (g := fun _ => (1 : ℝ) / 2)
      (fun i _ => div_nonneg (by norm_num) (by linarith [h i]))
      (fun i _ => (div_le_iff₀ (by linarith [h i] : 0 < (2 : ℝ) ^ (i + 3) - 1)).mpr
        (by linarith [h i])))

/-- A block decoder correcting any single bad row fails only on a union of pair events. -/
theorem two_bad_rows_le {A : Type*} [Finite A] {N : ℕ} (μ : Fin N → PMF A)
    (B : Fin N → Set A) (fail : Set (Fin N → A))
    (hfail : ∀ x ∈ fail, ∃ i j, i ≠ j ∧ x i ∈ B i ∧ x j ∈ B j)
    {δ : ℝ} (hδ : ∀ i, ((μ i).toOuterMeasure (B i)).toReal ≤ δ) :
    ((PMF.pi μ).toOuterMeasure fail).toReal ≤ (N : ℝ) ^ 2 * δ ^ 2 := by
  classical
  let P := (PMF.pi μ).toOuterMeasure
  let E := fun i => (fun x : Fin N → A => x i) ⁻¹' B i
  let F := fun ij : Fin N × Fin N => if ij.1 = ij.2 then ∅ else E ij.1 ∩ E ij.2
  have hsub : fail ⊆ ⋃ ij, F ij := by
    intro x hx
    obtain ⟨i, j, hn, hi, hj⟩ := hfail x hx
    exact Set.mem_iUnion.mpr ⟨(i, j), by simpa only [F, hn, ↓reduceIte] using
      (show x ∈ E i ∩ E j from ⟨hi, hj⟩)⟩
  have hle : P fail ≤ ∑ ij, P (F ij) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
  ennreal_to_real at hle
  refine hle.trans ?_
  have he (i) : (P (E i)).toReal ≤ δ := by
    unfold P E
    rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
    exact hδ i
  have hb (ij) : (P (F ij)).toReal ≤ δ ^ 2 := by
    obtain ⟨i, j⟩ := ij
    by_cases hn : i = j
    · simp [F, hn, P, sq_nonneg]
    simp only [F, hn, ↓reduceIte]
    have hd (i) : DependsOn (· ∈ E i) {i} := fun _ _ h =>
      propext (by simp only [E, Set.mem_preimage, h i rfl])
    rw [show P (E i ∩ E j) = P (E i) * P (E j) from
      PMF.toOuterMeasure_pi_inter_eq_mul μ (Set.disjoint_singleton.mpr hn) (hd i) (hd j),
      ENNReal.toReal_mul, sq]
    exact mul_le_mul (he i) (he j) ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans (he i))
  simpa [sq, mul_assoc] using sum_le_sum (s := univ) (fun ij _ => hb ij)

/-- The recurrence in the hint with a concrete positive initial threshold.
Index zero denotes the uncoded bit before applying the length-seven code. -/
theorem tendsto_elias_error {δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ δ i) (h0 : δ 0 ≤ 1 / 256)
    (hs : ∀ i, δ (i + 1) ≤ 4 ^ (i + 3) * δ i ^ 2) :
    Tendsto δ atTop (𝓝 0) := by
  have h (i) : δ i ≤ 1 / 256 * (1 / 4) ^ i := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      refine (hs i).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i) ih 2)
        (by positivity)).trans ?_)
      rw [pow_add, pow_succ (1 / 4 : ℝ), one_div (4 : ℝ), inv_pow]
      field_simp
      norm_num
  exact squeeze_zero hn h (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (1 / 256 : ℝ))

end Cslib.Code
