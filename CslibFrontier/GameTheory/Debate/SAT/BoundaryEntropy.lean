/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubWeights
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy certificates for large row sets

Four pairs of positive weights give a uniform bound on the exponent over the interval
in [HeckettCostaWaldchen2026, Appendix A.3, p. 33]. Multiplying by a common denominator lets
us check each logarithmic comparison by integer arithmetic.

Graph existence uses the stronger budget 1/100000 and counts equality at one percent.

## Main results

* `large_boundary_moment`

## References

* [HeckettCostaWaldchen2026, A.3, (4) and (5), p. 33]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

open Real

private def exponent (z y x : ℝ) :=
  -2 * binEntropy x + log (1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) - 3 * x * log z - log y / 100

private theorem convex_exponent (z y : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (exponent z y) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx w hw a b ha hb hab
  have h := strictConcave_binEntropy.concaveOn.2 hx hw ha hb hab
  simp only [exponent, smul_eq_mul] at h ⊢
  linarith [congrArg (fun s : ℝ =>
    s * (log (1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) - log y / 100)) hab]

private theorem end_bound (p d : ℕ) {x z y : ℝ}
    (hp : p < 100 * d) (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hy : 0 < y)
    (he : (100 * d : ℕ) * x = p)
    (cert : x ^ (2 * p) * (1 - x) ^ (2 * (100 * d - p)) *
      (1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) ^ (100 * d) ≤
      (991 / 1000 : ℝ) ^ (100 * d) * z ^ (3 * p) * y ^ d) :
    exponent z y x ≤ log (991 / 1000) := by
  have h1 : 0 < 1 - x := by linarith
  have hd : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h := log_le_log (by positivity) cert
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast [Nat.cast_sub hp.le] at h he
  apply le_of_mul_le_mul_left _ (show 0 < 100 * (d : ℝ) by positivity)
  simp only [exponent, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  rw [← he] at h
  linarith

private def Covered (x : ℝ) :=
  ∃ z y : ℝ, 0 < z ∧ 0 < y ∧ y ≤ 1 ∧ exponent z y x ≤ log (991 / 1000)

private theorem cover {z y a b x : ℝ} (hz : 0 < z) (hy : 0 < y) (hy' : y ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (lo : a ≤ x) (hi : x ≤ b) (hl : exponent z y a ≤ log (991 / 1000))
    (hu : exponent z y b ≤ log (991 / 1000)) : Covered x :=
  ⟨z, y, hz, hy, hy',
    ((convex_exponent z y).le_max_of_mem_Icc ha hb ⟨lo, hi⟩).trans (max_le hl hu)⟩

section

-- Clearing the four pairs of denominators gives integer powers up to 730.
set_option exponentiation.threshold 800

private theorem region1 {x : ℝ} (lo : 7 / 80 ≤ x) (hi : x ≤ 1 / 10) : Covered x := by
  refine cover (z := 11 / 50) (y := 17 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply end_bound 35 4 <;> norm_num
  · apply end_bound 10 1 <;> norm_num

private theorem region2 {x : ℝ} (lo : 1 / 10 ≤ x) (hi : x ≤ 1 / 8) : Covered x := by
  refine cover (z := 1 / 4) (y := 2 / 125) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply end_bound 10 1 <;> norm_num
  · apply end_bound 25 2 <;> norm_num

private theorem region3 {x : ℝ} (lo : 1 / 8 ≤ x) (hi : x ≤ 3 / 20) : Covered x := by
  refine cover (z := 29 / 100) (y := 7 / 500) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply end_bound 25 2 <;> norm_num
  · apply end_bound 15 1 <;> norm_num

private theorem region4 {x : ℝ} (lo : 3 / 20 ≤ x) (hi : x ≤ 7 / 40) : Covered x := by
  refine cover (z := 1 / 3) (y := 13 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply end_bound 15 1 <;> norm_num
  · apply end_bound 35 2 <;> norm_num

end

private theorem in_range {k : ℕ} (hN : 0 < N) (hlo : 7 * N / 80 < k)
    (hhi : k ≤ 2 * (7 * N / 80)) : Covered (k / (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : 7 / 80 ≤ k / (N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn]
    exact_mod_cast (by omega : 7 * N ≤ k * 80)
  have hu : k / (N : ℝ) ≤ 7 / 40 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    exact_mod_cast (by omega : k * 40 ≤ 7 * N)
  rcases le_total (k / (N : ℝ)) (1 / 10) with h | h
  · exact region1 hl h
  rcases le_total (k / (N : ℝ)) (1 / 8) with g | g
  · exact region2 h g
  rcases le_total (k / (N : ℝ)) (3 / 20) with e | e
  · exact region3 g e
  exact region4 e hu

private theorem combine {k : ℕ} (hN : 0 < N) {z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (hy' : y ≤ 1) (he : exponent z y (k / N) ≤ log (991 / 1000)) :
    exp (-2 * N * binEntropy (k / N)) *
      ((1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) ^ N / (z ^ (3 * k) * y ^ (N / 100))) ≤
      (991 / 1000 : ℝ) ^ N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : ((N / 100 : ℕ) : ℝ) ≤ N / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : N / 100 * 100 ≤ N)
  have hlog := mul_le_mul_of_nonpos_right hb (log_nonpos hy.le hy')
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  rw [exponent] at he
  have he' := mul_le_mul_of_nonneg_left he hn.le
  have hx : (N : ℝ) * (k / (N : ℝ)) = k := by field_simp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [congrArg (fun x => x * log z) hx]

/-- A uniform bound for a single size in the range of (E3) on p. 31. The count even
includes the equality case when the number of columns is divisible by 100. -/
theorem large_boundary_moment {k : ℕ} (hlo : 7 * N / 80 < k)
    (hhi : k ≤ 2 * (7 * N / 80)) :
    (∑ σ : Equiv.Perm (Fin N × Fin 3),
      (#{C ∈ powersetCard k univ | #(stubBoundary σ C) ≤ N / 100} : ℚ)) / (3 * N).factorial ≤
        4 * (991 / 1000 : ℚ) ^ N := by
  have hn : 0 < N := by omega
  have hk : k < N := by omega
  obtain ⟨z, y, hz, hy, hy', he⟩ := in_range hn hlo hhi
  have hk' : 3 * k ≤ 3 * N := by omega
  have hp : 0 < ((3 * N).choose (3 * k) : ℝ) := by exact_mod_cast Nat.choose_pos hk'
  have h := mul_le_mul ((div_le_iff₀ hp).mpr
      (choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple N k))
    (card_small_oddStubs_le N (3 * k) (N / 100) hz hy hy') (by positivity) (by positivity)
  rw [mul_assoc] at h
  have hr := h.trans (mul_le_mul_of_nonneg_left (combine (k := k) hn hz hy hy' he)
    (by norm_num : (0 : ℝ) ≤ 4))
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← Nat.cast_sum, stubBoundary_firstMoment N k (fun U => #U ≤ N / 100)]
  push_cast
  refine le_trans (le_of_eq ?_) hr
  rw [Nat.cast_choose ℝ hk', div_div_eq_mul_div]
  ring

end

end Cslib.GameTheory.Debate.SAT
