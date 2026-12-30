/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import CslibFrontier.Foundations.Data.Code.LinearWeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The first weight moment and a bound on low-weight codewords

Surjective coordinate projections of a linear code have equal fibers. Counting the
nonzero coordinates of all words gives the first moment of the weight enumerator.
Evaluating the enumerator below one bounds the number of words of small weight.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The univariate weight enumerator with real coefficients. -/
local notation "W[" C "]" => Polynomial.map (Int.castRingHom ℝ) (weightPoly C)

private theorem map_weightPoly_eq_sum (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    W[C] = ∑ c : C, X ^ vecHammingWeight c.val := by
  simp only [weightPoly_eq_sum, Polynomial.map_sum, Polynomial.map_pow, map_X]

/-- The derivative of the weight enumerator at one is the sum of codeword weights. -/
theorem eval_one_derivative_weightPoly (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] :
    W[C].derivative.eval 1 = ∑ c : C, (vecHammingWeight c.val : ℝ) := by
  rw [map_weightPoly_eq_sum, derivative_sum, eval_finsetSum]
  simp [derivative_X_pow]

/-- The first weight moment of a code with no identically zero coordinate,
[Roth2006], Chapter 4, Problem 4.22(1), p. 126. Each coordinate projection
is onto the field because it is a nonzero linear functional. -/
theorem sum_vecHammingWeight_of_forall_coord_nonzero (C : Submodule F (Fin n → F))
    [Fintype C] (hC : ∀ i, ∃ c : C, c.val i ≠ 0) :
    ∑ c : C, vecHammingWeight c.val =
      n * (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F C - 1) := by
  classical
  let q := Fintype.card F
  let k := Module.finrank F C
  have hq : 0 < q := Fintype.card_pos
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [vecHammingWeight]
  have hk : 0 < k := by
    obtain ⟨c, hc⟩ := hC ⟨0, hn⟩
    have hc' : (c : C) ≠ 0 := fun h => hc (by rw [h]; rfl)
    let : Nontrivial C := nontrivial_of_ne c 0 hc'
    exact Module.finrank_pos
  have hcard : Fintype.card C = q ^ k := Module.card_eq_pow_finrank (K := F)
  have h := card_mul_sum_hammingNorm_of_fullSupport C hC
  rw [Fintype.card_fin] at h
  change q * (∑ c : C, vecHammingWeight c.val) = n * (q - 1) * Fintype.card C at h
  have hpow : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]
  rw [hcard, hpow, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right hq ((mul_comm _ _).trans h)

/-- The derivative at one of a full-support linear code's weight enumerator is
`n * (q - 1) * q ^ (k - 1)`, [Roth2006], Chapter 4, Problem 4.22(1), p. 126. -/
theorem eval_one_derivative_weightPoly_of_forall_coord_nonzero
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hC : ∀ i, ∃ c : C, c.val i ≠ 0) :
    W[C].derivative.eval 1 =
      ((n * (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F C - 1) : ℕ) : ℝ) := by
  rw [eval_one_derivative_weightPoly, ← Nat.cast_sum,
    sum_vecHammingWeight_of_forall_coord_nonzero C hC]

/-- A positive evaluation at most one bounds the number of codewords of weight
at most `t`, [Roth2006], Chapter 4, Problem 4.22(2), p. 126. -/
theorem card_weight_le_div_weightPoly (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) {z : ℝ} (hz : z ∈ Set.Ioc 0 1) :
    (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ W[C].eval z / z ^ t := by
  classical
  apply (le_div_iff₀ (pow_pos hz.1 t)).mpr
  rw [map_weightPoly_eq_sum, eval_finsetSum, card_filter]
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  by_cases hct : vecHammingWeight c.val ≤ t
  · simpa only [ite_eq_left hct, Nat.cast_one, one_mul, eval_pow, eval_X] using
      (pow_le_pow_of_le_one hz.1.le hz.2 hct)
  · simp only [ite_eq_right hct, zero_mul, eval_pow, eval_X]
    exact pow_nonneg hz.1.le _

/-- The infimum of the positive evaluation bounds also bounds the low-weight count. -/
theorem card_weight_le_sInf_weightPoly (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) :
    (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤
      sInf ((fun z : ℝ => W[C].eval z / z ^ t) '' Set.Ioc 0 1) := by
  refine le_csInf ((Set.nonempty_Ioc.mpr zero_lt_one).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact card_weight_le_div_weightPoly C t hz

private theorem eval_weightPolyMoment (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) (z : ℝ) :
    (X * W[C].derivative - Polynomial.C (t : ℝ) * W[C]).eval z =
      ∑ c : C, ((vecHammingWeight c.val : ℝ) - t) * z ^ vecHammingWeight c.val := by
  rw [map_weightPoly_eq_sum, derivative_sum]
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, derivative_X_pow, eval_pow,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  cases hw : vecHammingWeight c.val with
  | zero => simp
  | succ w =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring

/-- A positive root of `z W'(z) - t W(z)` is the strict global minimizer of `W(x) / x ^ t`
on the positive reals. Each term `x ^ (w - t)` lies above its tangent in `log x` at the root,
and the tangent terms sum to zero there. -/
private theorem eval_weightPoly_div_pow_lt (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] {t : ℕ} (ht : 0 < t) {x z : ℝ} (hz : 0 < z) (hx : 0 < x)
    (hne : x ≠ z) (hroot : (X * W[C].derivative -
      Polynomial.C (t : ℝ) * W[C]).eval z = 0) :
    W[C].eval z / z ^ t < W[C].eval x / x ^ t := by
  let L := Real.log (x / z)
  have hL : L ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (div_pos hx hz)
    fun h => hne ((div_eq_one_iff_eq hz.ne').mp h)
  have hterm (w : ℕ) :
      x ^ w / x ^ t = z ^ w / z ^ t * Real.exp (((w : ℝ) - t) * L) := by
    rw [sub_mul, Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul,
      Real.exp_log (div_pos hx hz), div_pow, div_pow]
    field_simp
  have hpos (w : ℕ) : 0 < z ^ w / z ^ t := div_pos (pow_pos hz _) (pow_pos hz _)
  rw [eval_weightPolyMoment] at hroot
  calc
    _ = ∑ c : C, z ^ vecHammingWeight c.val / z ^ t *
        (((vecHammingWeight c.val : ℝ) - t) * L + 1) := by
      rw [map_weightPoly_eq_sum, eval_finsetSum, sum_div, ← sub_eq_zero, ← sum_sub_distrib,
        ← mul_zero (-(L / z ^ t)), ← hroot, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [eval_pow, eval_X]
      ring
    _ < ∑ c : C, x ^ vecHammingWeight c.val / x ^ t := by
      simp only [hterm]
      refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hpos _).le)
        ⟨0, mem_univ _, mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero ?_ hL)) (hpos _)⟩
      rw [(vecHammingWeight_eq_zero_iff _).mpr (rfl : (0 : C).val = 0), Nat.cast_zero, zero_sub]
      exact neg_ne_zero.mpr (by exact_mod_cast ht.ne')
    _ = _ := by simp only [map_weightPoly_eq_sum, eval_finsetSum, sum_div, eval_pow, eval_X]

/-- When `t` is positive and below the mean codeword weight, `z W'(z) - t W(z)` has exactly
one positive root. The root is strictly between zero and one, minimizes the evaluation bound,
and gives the low-weight bound from [Roth2006], Chapter 4, Problem 4.22(3–4), p. 127. -/
theorem exists_weightPoly_lowWeight_root_of_lt_mean (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] {t : ℕ} (ht : 0 < t)
    (hmean : (t : ℝ) * Fintype.card C < W[C].derivative.eval 1) :
    let Q := X * W[C].derivative - Polynomial.C (t : ℝ) * W[C]
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, Q.eval z = 0 ∧
      (∀ y > 0, Q.eval y = 0 → y = z) ∧
      IsMinOn (fun x : ℝ => W[C].eval x / x ^ t) (Set.Ioc 0 1) z ∧
      (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ W[C].eval z / z ^ t := by
  intro Q
  have hQ0 : Q.eval 0 < 0 := by
    have h : W[C].eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_weightPoly_le C (Nat.zero_le _),
        weightCount_zero, Nat.cast_one, map_one]
    simpa [Q, h] using ht
  have hQ1 : 0 < Q.eval 1 := by
    have h : W[C].eval 1 = Fintype.card C := by
      simp [map_weightPoly_eq_sum, eval_finsetSum]
    simpa only [Q, eval_sub, eval_mul, eval_X, one_mul, eval_C, h, sub_pos] using hmean
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo zero_le_one Q.continuous.continuousOn
    ⟨hQ0, hQ1⟩
  refine ⟨z, hz, hz0, fun y hy hy0 => ?_, isMinOn_iff.mpr fun x hx => ?_,
    card_weight_le_div_weightPoly C t ⟨hz.1, hz.2.le⟩⟩
  · by_contra h
    exact (eval_weightPoly_div_pow_lt C ht hz.1 hy h hz0).asymm
      (eval_weightPoly_div_pow_lt C ht hy hz.1 (Ne.symm h) hy0)
  · rcases eq_or_ne x z with rfl | h
    · exact le_rfl
    · exact (eval_weightPoly_div_pow_lt C ht hz.1 hx.1 h hz0).le

/-- For a code with no identically zero coordinate, the weight moment polynomial has a
unique positive root in `(0,1)` for every positive threshold below `(1 - 1/q)n`.
This root minimizes the evaluation bound on the number of low-weight words,
[Roth2006], Chapter 4, Problem 4.22(3–4), p. 127. -/
theorem exists_weightPoly_lowWeight_root (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hC : ∀ i, ∃ c : C, c.val i ≠ 0) {t : ℕ}
    (ht : 0 < t) (ht' : (t : ℝ) < (1 - 1 / (Fintype.card F : ℝ)) * n) :
    let Q := X * W[C].derivative - Polynomial.C (t : ℝ) * W[C]
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, Q.eval z = 0 ∧
      (∀ y > 0, Q.eval y = 0 → y = z) ∧
      IsMinOn (fun x : ℝ => W[C].eval x / x ^ t) (Set.Ioc 0 1) z ∧
      (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ W[C].eval z / z ^ t := by
  refine exists_weightPoly_lowWeight_root_of_lt_mean C ht ?_
  let q := Fintype.card F
  let k := Module.finrank F C
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    simp only [hn0, Nat.cast_zero, mul_zero] at ht'
    exact (not_lt_of_ge (Nat.cast_nonneg _)) ht'
  obtain ⟨c, hc⟩ := hC ⟨0, hn⟩
  let : Nontrivial C := nontrivial_of_ne c 0 (fun h => hc (by rw [h]; rfl))
  have hk : 0 < k := Module.finrank_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hpow : (q : ℝ) ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]
  have hcard : (Fintype.card C : ℝ) = (q : ℝ) ^ k := by
    exact_mod_cast (Module.card_eq_pow_finrank (K := F) (V := C))
  have hs := eval_one_derivative_weightPoly_of_forall_coord_nonzero C hC
  change _ = ((n * (q - 1) * q ^ (k - 1) : ℕ) : ℝ) at hs
  push_cast [Nat.cast_sub hq1] at hs
  rw [hs, hcard, hpow]
  rw [show (1 - 1 / (q : ℝ)) * n = (n * ((q : ℝ) - 1)) / q by
    field_simp] at ht'
  have htq := (lt_div_iff₀ hq).mp ht'
  calc
    (t : ℝ) * ((q : ℝ) ^ (k - 1) * q) = (t * q) * q ^ (k - 1) := by ring
    _ < _ := mul_lt_mul_of_pos_right htq (pow_pos hq _)

end Cslib.Code.MacWilliamsGleason
