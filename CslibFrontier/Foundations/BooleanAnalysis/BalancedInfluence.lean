/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.Pivotal
import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing Tribes and the influence of transitive-symmetric functions

Enlarging a truth set to exactly half the cube can increase any influence
by at most twice the added fraction. For Tribes this costs at most one more
copy of the original influence. The resulting function need not retain the
symmetries of Tribes.

## Main results

* `Cslib.BitString.exists_expect_eq_zero_influence_le_add` controls the increase in each
  influence when extending a truth set to half of the cube.
* `Cslib.BitString.exists_expect_eq_zero_influence_le_of_tribes` gives an exactly unbiased
  function with small influences for every Tribes input length.
* `Cslib.BitString.expect_sub_expect_sq_mul_log_card_div_le_totalInfluence` gives the
  logarithmic lower bound from KKL when the coordinates are interchangeable.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.6,
  Exercises 4.7 and 4.16, pp. 108–109.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_superset_expect_bitVal_eq_half [Nonempty ι]
    (f : (ι → Bool) → Bool) (hf : 𝔼 x, bitVal ℝ (f x) ≤ 1 / 2) :
    ∃ g : (ι → Bool) → Bool, f ≤ g ∧ 𝔼 x, bitVal ℝ (g x) = 1 / 2 := by
  let m := 2 ^ (Fintype.card ι - 1)
  have hc : Fintype.card (ι → Bool) = m * 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, show m = 2 ^ (Fintype.card ι - 1) from rfl,
      ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  have hm : (0 : ℝ) < m := by
    unfold m
    positivity
  have hs : #{x | f x = true} ≤ m := by
    rw [Fintype.expect_eq_sum_div_card, hc, Nat.cast_mul, Nat.cast_ofNat] at hf
    simp only [bitVal, sum_boole] at hf
    rw [div_le_iff₀ (by positivity)] at hf
    exact_mod_cast (show (#{x | f x = true} : ℝ) ≤ m by linarith)
  obtain ⟨S, hS, hcard⟩ := exists_superset_card_eq hs (by
    rw [hc]
    omega)
  refine ⟨fun x => decide (x ∈ S), fun x => ?_, ?_⟩
  · cases h : f x with
    | false => exact Bool.false_le _
    | true => simp [hS (mem_filter.mpr ⟨mem_univ x, h⟩)]
  · rw [Fintype.expect_eq_sum_div_card, hc]
    simp only [bitVal, decide_eq_true_eq, sum_boole, filter_mem_eq_inter, univ_inter, hcard,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp

/-- Enlarge a truth set of density at most half to exactly half. Each coordinate
influence increases by at most the original sign bias. -/
theorem exists_expect_eq_zero_influence_le_add [Nonempty ι] (f : (ι → Bool) → Bool)
    (hf : 𝔼 x, bitVal ℝ (f x) ≤ 1 / 2) :
    ∃ g : (ι → Bool) → Bool, f ≤ g ∧ (𝔼 x, signVal (g x)) = 0 ∧
      ∀ i, influence i (fun x => signVal (g x)) ≤
        influence i (fun x => signVal (f x)) + 𝔼 x, signVal (f x) := by
  obtain ⟨g, hfg, hg⟩ := exists_superset_expect_bitVal_eq_half f hf
  have hzero : (𝔼 x, signVal (g x)) = 0 := by
    simp only [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, Fintype.expect_const,
      ← mul_expect, hg]
    norm_num
  refine ⟨g, hfg, hzero, fun i => ?_⟩
  have hd : (𝔼 x, signVal (f x)) = 𝔼 x, (signVal (f x) - signVal (g x)) := by
    rw [expect_sub_distrib, hzero, sub_zero]
  rw [influence_signVal_eq_two_mul_expect_pivotal g i true,
    influence_signVal_eq_two_mul_expect_pivotal f i true, hd, mul_expect, mul_expect,
    ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  generalize update x i (!x i) = y
  have hx := hfg x
  have hy := hfg y
  revert hx hy
  generalize f x = a, g x = b, f y = c, g y = d
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

/-- **Exactly balanced functions with small influences** [O'Donnell, Exercise 4.7][ODonnell2014].
For every positive width there is a balanced extension of Tribes whose influences
are at most twice those of Tribes. The logarithmic estimate starts at width two,
since width one gives a single coordinate and `log 1 = 0`. -/
theorem exists_expect_eq_zero_influence_le_of_tribes {w : ℕ} (hw : 1 ≤ w) :
    ∃ g : (Fin (tribesSize w * w) → Bool) → Bool, tribes w (tribesSize w) ≤ g ∧
      (𝔼 x, signVal (g x)) = 0 ∧ ∀ i, influence i (fun x => signVal (g x)) ≤
        2 * influence i (fun x => signVal (tribes w (tribesSize w) x)) ∧
        (2 ≤ w → influence i (fun x => signVal (g x)) ≤
          12 * Real.log (tribesSize w * w : ℕ) / (tribesSize w * w : ℕ)) := by
  have hs := Nat.one_le_two_pow.trans (two_pow_sub_one_le_tribesSize hw)
  have : NeZero (tribesSize w * w) := ⟨(Nat.mul_pos hs hw).ne'⟩
  obtain ⟨g, hfg, hg, hi⟩ := exists_expect_eq_zero_influence_le_add (tribes w (tribesSize w))
    (by rw [expect_bitVal_tribes]; linarith [one_div_two_le_pow_tribesSize w])
  refine ⟨g, hfg, hg, fun i => ?_⟩
  have hb : (𝔼 x, signVal (tribes w (tribesSize w) x)) ≤
      influence i (fun x => signVal (tribes w (tribesSize w) x)) := by
    rw [influence_tribes]
    simp only [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, Fintype.expect_const,
      ← mul_expect, expect_bitVal_tribes]
    have h := pow_tribesSize_add_one_lt_one_div_two w
    rw [pow_succ] at h
    have hpow : (2⁻¹ : ℝ) ^ (w - 1) = 2 * 2⁻¹ ^ w := by
      conv =>
        rhs
        rw [← Nat.sub_add_cancel hw, pow_succ]
      ring
    rw [hpow]
    have hle := pow_le_pow_of_le_one
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := w)))
      (sub_le_self _ (by positivity)) (Nat.sub_le (tribesSize w) 1)
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ w)]
  have hgi := (hi i).trans (add_le_add_right hb _)
  rw [← two_mul] at hgi
  refine ⟨hgi, fun hw' => hgi.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (influence_tribes_le hw' i) zero_le_two).trans_eq (by ring)

/-- **KKL under transitive symmetry** [O'Donnell, Exercise 4.16][ODonnell2014].
The total influence is at least the variance times one quarter of the natural
logarithm of the input length. -/
theorem expect_sub_expect_sq_mul_log_card_div_le_totalInfluence [Nonempty ι]
    (f : (ι → Bool) → Bool) [MulAction.IsPretransitive (aut f) ι] :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) * Real.log (Fintype.card ι) / 4 ≤
      totalInfluence (fun x => signVal (f x)) := by
  obtain ⟨i, hi⟩ := exists_expect_sub_expect_sq_mul_log_card_div_le_influence f
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_div] at hi
  rw [div_le_iff₀ hn] at hi
  unfold totalInfluence
  rw [sum_congr rfl (fun j _ => influence_signVal_eq_of_isPretransitive f j i),
    sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℝ)]
  exact hi

end Cslib.BitString
