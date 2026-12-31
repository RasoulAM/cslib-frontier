/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy bounds away from the balanced interval

A step toward Lemma A.3 of [HeckettCostaWaldchen2026, p. 36].

The tail proof uses a common geometric rate of 249/250 outside the central interval.

## Main results

* `kernelTerm_large`

## References

* [HeckettCostaWaldchen2026, A.6, (9), pp. 36 to 37]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Real Finset

noncomputable section

variable {N t : ℕ}

private def psi (z x : ℝ) :=
  -2 * binEntropy x + log (1 + 3 * z) - 3 * x / 2 * log z

private theorem convex_psi (z : ℝ) : ConvexOn ℝ (Set.Icc 0 1) (psi z) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
  simp only [psi, smul_eq_mul] at h ⊢
  linarith [congrArg (fun s : ℝ => s * log (1 + 3 * z)) hab]

private theorem endpoint (p q : ℕ) {x z : ℝ}
    (hp : p < q) (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (he : q * x = p)
    (cert : x ^ (4 * p) * (1 - x) ^ (4 * (q - p)) * (1 + 3 * z) ^ (2 * q) ≤
      (249 / 250 : ℝ) ^ (2 * q) * z ^ (3 * p)) :
    psi z x ≤ log (249 / 250) := by
  have h1 : 0 < 1 - x := by linarith
  have hq : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h := log_le_log (by positivity) cert
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast [Nat.cast_sub hp.le] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (q : ℝ) by positivity)
  simp only [psi, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  rw [← he] at h
  linarith

private def Below (x : ℝ) := ∃ z : ℝ, 0 < z ∧ psi z x ≤ log (249 / 250)

private theorem interval {z a b x : ℝ} (hz : 0 < z) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (lo : a ≤ x) (hi : x ≤ b)
    (hl : psi z a ≤ log (249 / 250)) (hu : psi z b ≤ log (249 / 250)) : Below x :=
  ⟨z, hz, ((convex_psi z).le_max_of_mem_Icc ha hb ⟨lo, hi⟩).trans (max_le hl hu)⟩

private theorem band1 {x : ℝ} (lo : 1 / 20 ≤ x) (hi : x ≤ 1 / 8) : Below x := by
  refine interval (z := 1 / 24) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 1 20 <;> norm_num
  · apply endpoint 1 8 <;> norm_num

private theorem band2 {x : ℝ} (lo : 1 / 8 ≤ x) (hi : x ≤ 1 / 4) : Below x := by
  refine interval (z := 1 / 8) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 1 8 <;> norm_num
  · apply endpoint 1 4 <;> norm_num

private theorem band3 {x : ℝ} (lo : 1 / 4 ≤ x) (hi : x ≤ 1 / 3) : Below x := by
  refine interval (z := 1 / 4) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 1 4 <;> norm_num
  · apply endpoint 1 3 <;> norm_num

private theorem band4 {x : ℝ} (lo : 1 / 3 ≤ x) (hi : x ≤ 2 / 5) : Below x := by
  refine interval (z := 2 / 5) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 1 3 <;> norm_num
  · apply endpoint 2 5 <;> norm_num

private theorem band5 {x : ℝ} (lo : 2 / 5 ≤ x) (hi : x ≤ 17 / 40) : Below x := by
  refine interval (z := 1 / 2) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 2 5 <;> norm_num
  · apply endpoint 17 40 <;> norm_num

private theorem band6 {x : ℝ} (lo : 17 / 40 ≤ x) (hi : x ≤ 9 / 20) : Below x := by
  refine interval (z := 9 / 13) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 17 40 <;> norm_num
  · apply endpoint 9 20 <;> norm_num

private theorem band7 {x : ℝ} (lo : 11 / 20 ≤ x) (hi : x ≤ 3 / 5) : Below x := by
  refine interval (z := 11 / 7) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 11 20 <;> norm_num
  · apply endpoint 3 5 <;> norm_num

private theorem band8 {x : ℝ} (lo : 3 / 5 ≤ x) (hi : x ≤ 2 / 3) : Below x := by
  refine interval (z := 3) (by norm_num) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) lo hi ?_ ?_
  · apply endpoint 3 5 <;> norm_num
  · apply endpoint 2 3 <;> norm_num

private theorem below {x : ℝ} (lo : 1 / 20 ≤ x) (hi : x ≤ 2 / 3)
    (bad : x ≤ 9 / 20 ∨ 11 / 20 ≤ x) : Below x := by
  rcases bad with h | h
  · rcases le_total x (1 / 8) with a | a
    · exact band1 lo a
    rcases le_total x (1 / 4) with b | b
    · exact band2 a b
    rcases le_total x (1 / 3) with c | c
    · exact band3 b c
    rcases le_total x (2 / 5) with d | d
    · exact band4 c d
    rcases le_total x (17 / 40) with e | e
    · exact band5 d e
    exact band6 e h
  · rcases le_total x (3 / 5) with a | a
    · exact band7 h a
    exact band8 a hi

private theorem binomial_term (ht : 3 * t ≤ N) {z : ℝ} (hz : 0 < z) :
    (N.choose (3 * t) : ℝ) * 27 ^ t ≤ (1 + 3 * z) ^ N / z ^ (3 * t) := by
  apply (le_div_iff₀ (by positivity)).2
  rw [add_comm, add_pow]
  apply le_trans _ (single_le_sum (f := fun i => (3 * z) ^ i * (1 : ℝ) ^ (N - i) * N.choose i)
    (fun _ _ => by positivity) (mem_range.mpr (show 3 * t < N + 1 by omega)))
  rw [one_pow, mul_one, mul_pow, pow_mul (3 : ℝ) 3 t, show (3 : ℝ) ^ 3 = 27 by norm_num]
  exact le_of_eq (by ring)

private theorem exp_psi {z : ℝ} (hn : 0 < N) (hz : 0 < z) :
    exp (N * psi z ((2 * t : ℕ) / (N : ℝ))) =
      exp (-2 * N * binEntropy ((2 * t : ℕ) / (N : ℝ))) *
        ((1 + 3 * z) ^ N / z ^ (3 * t)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have he : (N : ℝ) * (3 * (((2 * t : ℕ) : ℝ) / N) / 2) = (↑(3 * t : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [psi, mul_sub, mul_add, ← mul_assoc _ _ (log z), he, exp_sub, exp_add,
    exp_natCast_mul N (log (1 + 3 * z)), exp_natCast_mul (3 * t) (log z),
    exp_log hz, exp_log (by positivity)]
  rw [← mul_div_assoc, mul_left_comm (N : ℝ) (-2), ← mul_assoc (-2)]

private theorem majorant (ht : 1 ≤ t) (hs : 3 * t ≤ N) {z : ℝ} (hz : 0 < z) :
    (kernelTerm N t : ℝ) ≤ 4 * exp (N * psi z ((2 * t : ℕ) / (N : ℝ))) := by
  rw [exp_psi (by omega) hz, ← mul_assoc]
  have hpos : 0 < ((3 * N).choose (3 * (2 * t)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 * (2 * t) ≤ 3 * N)
  have hc := mul_le_mul ((div_le_iff₀ hpos).mpr
      (choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple N (2 * t)))
    (binomial_term hs hz) (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) hc
  unfold kernelTerm
  rw [show 3 * (2 * t) = 6 * t by omega]
  push_cast
  ring

/-- Above the small range, each term outside the balance interval decays
geometrically in `N`. For `3 * t > N` the column count vanishes. -/
theorem kernelTerm_large (ht : N < 40 * t)
    (bad : 40 * t < 9 * N ∨ 11 * N < 40 * t) :
    kernelTerm N t ≤ 4 * (249 / 250 : ℚ) ^ N := by
  by_cases hs : 3 * t ≤ N
  case neg =>
    simp only [kernelTerm, Nat.choose_eq_zero_of_lt (lt_of_not_ge hs), Nat.cast_zero,
      mul_zero, zero_mul, zero_div]
    positivity
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let x := ((2 * t : ℕ) : ℝ) / N
  have h1 : 1 / 20 ≤ x := (div_le_div_iff₀ (by norm_num) hn).mpr
    (by exact_mod_cast (by omega : 1 * N ≤ 2 * t * 20))
  have h2 : x ≤ 2 / 3 := (div_le_div_iff₀ hn (by norm_num)).mpr
    (by exact_mod_cast (by omega : 2 * t * 3 ≤ 2 * N))
  have h3 : x ≤ 9 / 20 ∨ 11 / 20 ≤ x := by
    unfold x
    rw [div_le_div_iff₀ hn (by norm_num), div_le_div_iff₀ (by norm_num) hn]
    exact_mod_cast (by omega : 2 * t * 20 ≤ 9 * N ∨ 11 * N ≤ 2 * t * 20)
  obtain ⟨z, hz, hh⟩ := below h1 h2 h3
  have h := (majorant (by omega : 1 ≤ t) hs hz).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hn.le))
      (by norm_num : (0 : ℝ) ≤ 4))
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 249 / 250)] at h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

end

end Cslib.GameTheory.Debate.SAT
