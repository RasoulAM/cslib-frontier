/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.Probability.Gaussian.Isoperimetric
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallWeight
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration
import CslibFrontier.Foundations.Data.Finset.TopSelection

/-!
# Hamming balls with a partially filled boundary

When a prescribed size falls between two consecutive Hamming ball sizes, the outer
layer can be filled in any order. Every such choice is nested with the strict ball
at the Gaussian threshold. Bessel's inequality controls the change in degree-one
weight by the difference in densities.

## Main results

* `Cslib.BitString.tendsto_levelWeight_one_of_hamming_order` gives the Gaussian
  profile limit for any choice of points on the last layer.
* `Cslib.BitString.eventually_exists_levelWeight_one_gt_of_dyadic` strengthens
  the asymptotic attainment in [O'Donnell, Remark 5.28][ODonnell2014] by fixing
  any sufficiently small positive dyadic density exactly.
-/

public section

namespace Cslib.BitString

open Finset Filter Real ProbabilityTheory
open Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators Topology

variable {n : ℕ}

private theorem levelWeight_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f g : (ι → Bool) → ℝ) :
    (levelWeight k f - levelWeight k g) ^ 2 ≤
      (𝔼 x, (f x - g x) ^ 2) * (𝔼 x, (f x + g x) ^ 2) := by
  let T : Finset (Finset ι) := {S | #S = k}
  have h : levelWeight k f - levelWeight k g =
      ∑ S ∈ T, fourierCoeff (fun x => f x - g x) S * fourierCoeff (fun x => f x + g x) S := by
    rw [levelWeight, levelWeight, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_add, fourierCoeff_sub]
    ring
  rw [h]
  exact (sum_mul_sq_le_sq_mul_sq T _ _).trans
    (mul_le_mul (sum_fourierCoeff_sq_le_expect_sq T _) (sum_fourierCoeff_sq_le_expect_sq T _)
      (sum_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _))

private theorem nested_indicators {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hle : ∀ x, f x ≤ g x) :
    (𝔼 x, (f x - g x) ^ 2) ≤ |(𝔼 x, f x) - (𝔼 x, g x)| := by
  refine le_trans ?_ (neg_le_abs _)
  rw [neg_sub, ← expect_sub_distrib]
  refine expect_le_expect fun x _ => ?_
  have h : 0 ≤ g x - f x := sub_nonneg.mpr (hle x)
  have h' : g x - f x ≤ 1 := by grind
  nlinarith

private theorem boundary_error (A : Finset (Fin n → Bool)) (s : (Fin n → Bool) → ℝ)
    (hs : ∀ x ∈ A, ∀ y ∉ A, s y ≤ s x) (t : ℝ) :
    let f := Set.indicator (↑A : Set (Fin n → Bool)) (1 : (Fin n → Bool) → ℝ)
    let g := fun x => if t < s x then (1 : ℝ) else 0
    (levelWeight 1 f - levelWeight 1 g) ^ 2 ≤ |(A.dens : ℝ) - (𝔼 x, g x)| * 4 := by
  intro f g
  have hf (x) : f x = 0 ∨ f x = 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hg (x) : g x = 0 ∨ g x = 1 := by unfold g; split <;> simp
  refine (levelWeight_sub_sq_le 1 f g).trans (mul_le_mul ?_ ?_
    (expect_nonneg fun _ _ => sq_nonneg _) (abs_nonneg _))
  · have hm : (𝔼 x, f x) = (A.dens : ℝ) := expect_indicator_one A
    rw [← hm]
    by_cases h : ∀ x ∈ A, t < s x
    · apply nested_indicators f g hf hg
      intro x
      by_cases hx : x ∈ A
      · simp [f, g, hx, h x hx]
      · simp [f, g, hx]; split <;> simp
    push Not at h
    obtain ⟨x, hx, hx'⟩ := h
    rw [abs_sub_comm]
    simp_rw [show ∀ y, (f y - g y) ^ 2 = (g y - f y) ^ 2 from fun y => by ring]
    apply nested_indicators g f hg hf
    intro y
    by_cases hy : y ∈ A
    · simp [f, g, hy]; split <;> simp
    · simp [f, g, hy, not_lt.mpr ((hs x hx y hy).trans hx')]
  · refine expect_le univ_nonempty fun x _ => ?_
    rcases hf x with h | h <;> rcases hg x with h' | h' <;> norm_num [h, h']

/-- The degree-one weight of a Hamming ball with arbitrary choices on its
boundary tends to the same Gaussian limit as for a strict threshold. The
number of selected points may vary with the dimension. -/
theorem tendsto_levelWeight_one_of_hamming_order
    (A : ∀ n : ℕ, Finset (Fin n → Bool))
    (htop : ∀ n, ∀ x ∈ A n, ∀ y ∉ A n, ∑ i, signVal (y i) ≤ ∑ i, signVal (x i))
    {α : ℝ} (hm : Tendsto (fun n => ((A n).dens : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n => levelWeight 1 (Set.indicator (↑(A n) : Set (Fin n → Bool)) 1))
      atTop (𝓝 (gaussianIsoperimetric α ^ 2)) := by
  have h₀ : 0 ≤ α := ge_of_tendsto hm (Eventually.of_forall fun _ => by positivity)
  have h₁ : α ≤ 1 := le_of_tendsto hm (Eventually.of_forall fun n => by
    exact_mod_cast Finset.dens_le_one (s := A n))
  -- At the endpoints compare with the empty or full cube by using a constant score.
  have aux : ∃ s : ∀ n : ℕ, (Fin n → Bool) → ℝ, ∃ t : ℝ,
      (∀ n, ∀ x ∈ A n, ∀ y ∉ A n, s n y ≤ s n x) ∧
      Tendsto (fun n => 𝔼 x, if t < s n x then (1 : ℝ) else 0) atTop (𝓝 α) ∧
      Tendsto (fun n => levelWeight 1 (fun x => if t < s n x then (1 : ℝ) else 0))
        atTop (𝓝 (gaussianIsoperimetric α ^ 2)) := by
    rcases h₀.eq_or_lt with rfl | ha
    · refine ⟨fun _ _ => 0, 0, fun _ _ _ _ _ => le_rfl, ?_⟩
      simp [levelWeight_one, fourierCoeff_const, gaussianIsoperimetric_zero]
    rcases h₁.eq_or_lt with rfl | hb
    · refine ⟨fun _ _ => 0, -1, fun _ _ _ _ _ => le_rfl, ?_⟩
      simp [levelWeight_one, fourierCoeff_const, gaussianIsoperimetric_one]
    exact ⟨fun n x => (√n)⁻¹ * ∑ i, signVal (x i), -gaussianQuantile α,
      fun n x hx y hy => mul_le_mul_of_nonneg_left (htop n x hx y hy) (by positivity),
      tendsto_hammingBall_of_volume ⟨ha, hb⟩⟩
  obtain ⟨s, t, hs, he, hw⟩ := aux
  let H (n : ℕ) (x : Fin n → Bool) := if t < s n x then (1 : ℝ) else 0
  have ht := (((hm.sub he).abs).mul_const 4).sqrt
  rw [sub_self, abs_zero, zero_mul, sqrt_zero] at ht
  have hd : Tendsto (fun n => levelWeight 1 (Set.indicator (↑(A n) : Set (Fin n → Bool)) 1) -
      levelWeight 1 (H n)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
    rw [Real.dist_eq, sub_zero]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact boundary_error (A n) (s n) (hs n) t
  simpa only [zero_add, sub_add_cancel, H] using hd.add hw

private theorem exists_exact_density {α : ℝ} (hα : α < 1) {m d : ℕ}
    (hm : α = (m : ℝ) / 2 ^ d) :
    ∃ A : ∀ n : ℕ, Finset (Fin n → Bool),
      (∀ n, ∀ x ∈ A n, ∀ y ∉ A n, ∑ i, signVal (y i) ≤ ∑ i, signVal (x i)) ∧
      ∀ᶠ n in atTop, ((A n).dens : ℝ) = α := by
  have h : m ≤ 2 ^ d := by
    have hm' : (m : ℝ) ≤ 2 ^ d := by
      rw [hm, div_lt_iff₀ (by positivity), one_mul] at hα
      exact hα.le
    exact_mod_cast hm'
  let k (n : ℕ) := if d ≤ n then m * 2 ^ (n - d) else 0
  have hk (n) : k n ≤ Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, k]
    split
    next hn =>
      exact (Nat.mul_le_mul_right _ h).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hn])
    next => exact Nat.zero_le _
  let w (n : ℕ) (x : Fin n → Bool) := ∑ i, signVal (x i)
  let A (n : ℕ) := List.selectLargest (w n) (k n) univ.toList
  have hA (n : ℕ) : #(A n) = k n := by
    unfold A
    rw [List.card_selectLargest _ _ univ.nodup_toList, length_toList, card_univ,
      min_eq_left (hk n)]
  refine ⟨A, fun n x hx y hy => ?_, ?_⟩
  · exact List.weight_le_of_notMem_selectLargest (w n) (k n) univ.toList
      (mem_toList.mpr (mem_univ y)) hy hx
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [nnratCast_dens, hA, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hm]
  simp only [k, ite_eq_left hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

/-- **Sharpness at prescribed volume**. For every sufficiently small positive
dyadic density and all sufficiently large dimensions, a Hamming ball with
part of its boundary filled achieves more than a fraction `1 - ε` of the
sharp indicator bound at exactly that density. -/
theorem eventually_exists_levelWeight_one_gt_of_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ m d : ℕ, α = (m : ℝ) / 2 ^ d →
      ∀ᶠ n : ℕ in atTop, ∃ A : Finset (Fin n → Bool), (A.dens : ℝ) = α ∧
        (∀ x ∈ A, ∀ y ∉ A, ∑ i, signVal (y i) ≤ ∑ i, signVal (x i)) ∧
        (1 - ε) * (2 * α ^ 2 * log α⁻¹) <
          levelWeight 1 (Set.indicator (↑A : Set (Fin n → Bool)) 1) := by
  have h := tendsto_gaussianIsoperimetric_div.pow 2
  rw [one_pow] at h
  filter_upwards [Ioo_mem_nhdsGT one_pos, h.eventually (lt_mem_nhds (sub_lt_self 1 hε))]
    with α hα hratio m d hm
  obtain ⟨A, ht, hd⟩ := exists_exact_density hα.2 hm
  have hw := tendsto_levelWeight_one_of_hamming_order A ht
    (tendsto_const_nhds.congr' (EventuallyEq.symm hd))
  have hlog := log_pos ((one_lt_div hα.1).mpr hα.2)
  have hp := pow_pos (mul_pos hα.1 (sqrt_pos.mpr (mul_pos two_pos hlog))) 2
  filter_upwards [hd, (hw.div_const _).eventually (lt_mem_nhds
    (show 1 - ε < gaussianIsoperimetric α ^ 2 / (α * √(2 * log (1 / α))) ^ 2 by
      rw [← div_pow]
      exact hratio))] with n hn hgt
  refine ⟨A n, hn, ht n, ?_⟩
  have hlt := (lt_div_iff₀ hp).mp hgt
  rw [mul_pow, sq_sqrt (by positivity), one_div] at hlt
  linarith

end Cslib.BitString
