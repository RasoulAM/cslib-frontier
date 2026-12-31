/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CslibFrontier.GameTheory.Debate.SAT.KernelEntropy
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform bound for the large sizes

A step toward Lemma A.3 of [HeckettCostaWaldchen2026, p. 36].

Graph existence needs only 1/800. The intermediate estimate 0.00067 on p. 36 is unused.

## Main results

* `lopsidedSum_le_of_four_thousand`

## References

* [HeckettCostaWaldchen2026, A.6, proof of Lemma A.3, pp. 36 to 37]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset

noncomputable section

variable {N t : ℕ}

private theorem num_le (N t : ℕ) :
    (kernelNum N t : ℚ) ≤ 36 * (6 * (t : ℚ) + 1) * (6 * t + 5) * N * N * N := by
  unfold kernelNum
  dsimp only
  push_cast
  gcongr <;> omega

private theorem den_le (N t : ℕ) {x : ℚ} (hx : 0 ≤ x)
    (h : x ≤ 3 * ((N : ℚ) - 2 * t) - 5) :
    ((t : ℚ) + 1) * x * x * x * x ≤ kernelDen N t := by
  have h1 : (2 : ℚ) * t + 1 ≤ N := by linarith
  have h2 : 2 * t + 1 ≤ N := by exact_mod_cast h1
  have h3 : (5 : ℚ) ≤ 3 * ((N : ℚ) - 2 * t) := by linarith
  have h4 : 5 ≤ 3 * (N - 2 * t) := by
    have : (5 : ℚ) ≤ 3 * ((N - 2 * t : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (show 2 * t ≤ N by omega)]
      exact h3
    exact_mod_cast this
  have hx1 : 0 ≤ 3 * ((N : ℚ) - 2 * t) - 1 := by linarith
  have hx2 : 0 ≤ 3 * ((N : ℚ) - 2 * t) - 2 := by linarith
  have hx4 : 0 ≤ 3 * ((N : ℚ) - 2 * t) - 4 := by linarith
  unfold kernelDen
  dsimp only
  push_cast [Nat.cast_sub (show 2 * t ≤ N by omega),
    Nat.cast_sub (show 1 ≤ 3 * (N - 2 * t) by omega),
    Nat.cast_sub (show 2 ≤ 3 * (N - 2 * t) by omega),
    Nat.cast_sub (show 4 ≤ 3 * (N - 2 * t) by omega), Nat.cast_sub h4]
  gcongr <;> linarith

private theorem first (hn : 4000 ≤ N) : kernelTerm N 1 ≤ 23 / (10 * N : ℚ) := by
  have hn' : (4000 : ℚ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N : ℚ) := by linarith
  have hd := den_le N 0 (x := 299 * N / 100) (by positivity) (by push_cast; linarith)
  rw [(eq_div_iff (by exact_mod_cast
    (kernelDen_pos (show 2 * 0 + 2 ≤ N by omega)).ne')).mpr (kernelTerm_succ N 0),
    show kernelTerm N 0 = 1 by simp [kernelTerm], one_mul]
  have h0 : 0 < (kernelDen N 0 : ℚ) := by exact_mod_cast kernelDen_pos (by omega)
  apply (div_le_div_iff₀ h0 (by positivity)).2
  refine (mul_le_mul_of_nonneg_right (num_le N 0) (by positivity : 0 ≤ 10 * (N : ℚ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℚ) ≤ 23))
  push_cast
  linarith [show 0 ≤ (N : ℚ) ^ 4 by positivity]

private theorem small_ratio (hn : 4000 ≤ N) (ht : 1 ≤ t) (hs : 40 * t ≤ N) :
    kernelTerm N (t + 1) ≤ kernelTerm N t * (24 * t / N : ℚ) := by
  have hn' : (4000 : ℚ) ≤ N := by exact_mod_cast hn
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hs' : (40 : ℚ) * t ≤ N := by exact_mod_cast hs
  have hp : 0 < (N : ℚ) := by linarith
  have hd := den_le N t (x := 14 * N / 5) (by positivity) (by linarith)
  have hk : 2 * t + 2 ≤ N := by omega
  rw [(eq_div_iff (by exact_mod_cast (kernelDen_pos hk).ne')).mpr (kernelTerm_succ N t),
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (kernelTerm_nonneg N t)
  apply (div_le_div_iff₀ (by exact_mod_cast kernelDen_pos hk) hp).2
  refine (mul_le_mul_of_nonneg_right (num_le N t) hp.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 24 * (t : ℚ)))
  have ha : (6 * (t : ℚ) + 1) * (6 * t + 5) ≤ 77 / 2 * t * (t + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (t : ℚ) + 2 by positivity)]
  have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (N : ℚ) ^ 4 by positivity)
  linarith [show 0 ≤ (t : ℚ) * (t + 1) * N ^ 4 by positivity]

private theorem telescoping (hn : 4000 ≤ N) (m : ℕ) (hm : 1 ≤ m) (hs : 40 * m ≤ N) :
    (∑ t ∈ Icc 1 m, kernelTerm N t) + 5 / 2 * kernelTerm N (m + 1) ≤
      kernelTerm N 1 + 5 / 2 * kernelTerm N 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := small_ratio hn (by omega : 1 ≤ m + 1) hs
    have hb : 24 * ((m + 1 : ℕ) : ℚ) / N ≤ 3 / 5 := by
      have hp : 0 < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
      apply (div_le_iff₀ hp).2
      have hh : 40 * ((m + 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast hs
      linarith
    have hu := h.trans (mul_le_mul_of_nonneg_left hb (kernelTerm_nonneg _ _))
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith [ih (by omega)]

/-- The subtotal through one fortieth of the part size has an explicit bound. -/
private theorem kernelSum_small (hn : 4000 ≤ N) :
    (∑ t ∈ Icc 1 (N / 40), kernelTerm N t) ≤ 23 / (10 * N : ℚ) * (1 + 60 / N) := by
  have h := telescoping hn (N / 40) (by omega) (by omega)
  have h2 := small_ratio hn (le_refl 1) (by omega)
  push_cast at h2
  have hb := mul_le_mul_of_nonneg_right (first hn) (show 0 ≤ 1 + 60 / (N : ℚ) by positivity)
  refine le_trans ?_ hb
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith [kernelTerm_nonneg N (N / 40 + 1)]

private theorem geometric (hn : 4000 ≤ N) :
    N * (249 / 250 : ℚ) ^ N ≤ 4000 * (249 / 250 : ℚ) ^ 4000 := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [pow_succ, mul_comm _ (249 / 250 : ℚ), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : (4000 : ℚ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith

private theorem budget :
    23 / (10 * 4000 : ℚ) * (1 + 60 / 4000) +
      4 / 3 * (4000 * (249 / 250) ^ 4000) ≤ 1 / 800 := by
  have hh : (249 / 250 : ℚ) ^ 4000 ≤ 110 / 1000000000 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    exact_mod_cast (show 249 ^ 4000 * 1000000000 ≤ 110 * 250 ^ 4000 from by decide +kernel)
  refine le_trans (b := 23 / (10 * 4000 : ℚ) * (1 + 60 / 4000) +
    4 / 3 * (4000 * (110 / 1000000000))) ?_ (by norm_num)
  gcongr

private theorem large_sum (N : ℕ) :
    (∑ t ∈ (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t),
      kernelTerm N t) ≤ (∑ t ∈ Icc 1 (N / 40), kernelTerm N t) +
        4 / 3 * (N * (249 / 250 : ℚ) ^ N) := by
  let S := (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t)
  rw [← sum_filter_add_sum_filter_not S (fun t => 40 * t ≤ N)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernelTerm_nonneg _ _)
    intro t ht
    simp only [S, mem_filter, mem_Icc] at ht ⊢
    omega
  · let U := S.filter (fun t => ¬ 40 * t ≤ N)
    have hc : #U ≤ N / 3 := by
      have h : U ⊆ Icc 1 (N / 3) := (filter_subset _ _).trans (filter_subset _ _)
      simpa using card_le_card h
    have hc' : (#U : ℚ) ≤ N / 3 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 3)).2
      exact_mod_cast (by omega : #U * 3 ≤ N)
    refine (sum_le_sum (s := U) (g := fun _ => 4 * (249 / 250 : ℚ) ^ N) ?_).trans ?_
    · intro t ht
      simp only [S, U, mem_filter, mem_Icc] at ht
      exact kernelTerm_large (by omega) ht.1.2
    · rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by ring)

/-- The bound of Lemma A.3 on p. 36 at every size from 4000 on. -/
theorem lopsidedSum_le_of_four_thousand (hn : 4000 ≤ N) :
    (∑ t ∈ (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t),
      kernelTerm N t) ≤ 1 / 800 := by
  refine (large_sum N).trans (le_trans (add_le_add (kernelSum_small hn)
    (mul_le_mul_of_nonneg_left (geometric hn) (by norm_num : (0 : ℚ) ≤ 4 / 3))) ?_)
  refine le_trans ?_ budget
  have hn' : (4000 : ℚ) ≤ N := by exact_mod_cast hn
  gcongr

end

end Cslib.GameTheory.Debate.SAT
