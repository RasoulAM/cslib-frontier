/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.Algebra.BigOperators.PiFinset
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Moments of low-degree functions

Consequences of the Bonami Lemma `‖f‖_q ≤ √(q - 1) ^ k ‖f‖_2`
(`BitString.lpNorm_le_sqrt_pow_mul_lpNorm_two`) for a real function `f` of degree at most `k` on the
cube [O'Donnell, Section 9.5][ODonnell2014]:

* **the `L^p`–`L^2` comparison** (`BitString.lpNorm_two_le_exp_mul_lpNorm`): for `0 < p ≤ 2`,
  `‖f‖_2 ≤ e ^ (k (2 / p - 1)) ‖f‖_p`, in particular `‖f‖_2 ≤ e ^ k ‖f‖_1`
  (`BitString.lpNorm_two_le_exp_mul_lpNorm_one`) [O'Donnell, Theorem 9.22][ODonnell2014];
* **the low-degree tail bound** (`BitString.dens_le_exp_neg_mul_rpow`): if `k > 0`, `f ≢ 0` and
  `t ≥ √(2 e) ^ k`, then `Pr[|f| ≥ t ‖f‖_2] ≤ exp (-(k / (2 e)) t ^ (2 / k))`
  [O'Donnell, Theorem 9.23][ODonnell2014];
* **one-sided anticoncentration** (`BitString.exp_neg_two_mul_div_four_le_dens_lt`): if `f` is
  nonconstant, `Pr[f > 𝔼 f] ≥ e ^ (-2 k) / 4` [O'Donnell, Theorem 9.24][ODonnell2014];
* **Khintchine's inequality**, the case `k = 1` of Theorems 9.21 and 9.22 [O'Donnell, Section
  9.5][ODonnell2014]: a linear form `ℓ = ∑ᵢ aᵢ xᵢ` in uniformly random signs has
  `‖ℓ‖_2 = √(∑ᵢ aᵢ ^ 2)` (`BitString.lpNorm_two_sum_mul_signVal`, the identity hash family case of
  `Probability.IsKWiseIndependentHash.expect_sq_sum_mul_sign`), so
  `‖ℓ‖_q ≤ √(q - 1) √(∑ᵢ aᵢ ^ 2)` for `q ≥ 2` (`BitString.lpNorm_sum_mul_signVal_le`) and
  `√(∑ᵢ aᵢ ^ 2) ≤ e ^ (2 / p - 1) ‖ℓ‖_p` for `0 < p ≤ 2`
  (`BitString.sqrt_sum_sq_le_exp_mul_lpNorm`).

O'Donnell states the comparison for `1 ≤ p ≤ 2`, proves the case `p = 1` and leaves general `p` to
[O'Donnell, Exercise 9.15][ODonnell2014]; the same proof gives every `0 < p ≤ 2`. For `ε > 0`, the
exponent `2` lies between `p` and `2 + ε`, so the log-convexity of moments
(`Fintype.expect_rpow_le_rpow_mul_rpow`) and the Bonami Lemma at `q = 2 + ε` bound `‖f‖_2` by
`(1 + ε) ^ (k ((2 / p - 1) / ε + (1 / p - 1 / 2)))` times `‖f‖_p`. As `log (1 + ε) ≤ ε`, the
logarithm of this factor is at most `k (2 / p - 1) + O(ε)`, and we let `ε → 0`. The tail bound is
Markov's inequality for `|f| ^ q` with `q = t ^ (2 / k) / e ≥ 2`, and the one-sided bound is
Cauchy–Schwarz for `f - 𝔼 f` against the indicator of `f > 𝔼 f`, combined with the case `p = 1`.

## Main results

* `Cslib.BitString.lpNorm_two_le_exp_mul_lpNorm`,
  `Cslib.BitString.lpNorm_two_le_exp_mul_lpNorm_one`: Theorem 9.22.
* `Cslib.BitString.dens_le_exp_neg_mul_rpow`: Theorem 9.23.
* `Cslib.BitString.exp_neg_two_mul_div_four_le_dens_lt`: Theorem 9.24.
* `Cslib.BitString.lpNorm_sum_mul_signVal_le`, `Cslib.BitString.sqrt_sum_sq_le_exp_mul_lpNorm`,
  `Cslib.BitString.khintchine_expect_pow_le`: Khintchine's inequality (norm and average-moment
  forms).
* `Cslib.BitString.expect_piFinset_avg_sub_expect_pow_le`: finite-population Marcinkiewicz–Zygmund
  symmetrization inequality for i.i.d. uniform averages over `S ^ ι`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The `L^p`–`L^2` comparison for low-degree functions**: if `f` has degree at most `k` and
`0 < p ≤ 2`, then `‖f‖_2 ≤ e ^ (k (2 / p - 1)) ‖f‖_p` [O'Donnell, Theorem 9.22][ODonnell2014]. The
book states the range `1 ≤ p ≤ 2` and leaves `p ≠ 1` to [O'Donnell, Exercise 9.15][ODonnell2014];
the proof covers `0 < p < 1` as well. -/
theorem lpNorm_two_le_exp_mul_lpNorm {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) :
    lpNorm 2 f ≤ Real.exp (k * (2 / p - 1)) * lpNorm p f := by
  rcases hp₂.eq_or_lt with rfl | hp₂
  · rw [div_self two_ne_zero, sub_self, mul_zero, Real.exp_zero, one_mul]
  set m := 𝔼 x, f x ^ 2 with hm
  have hm0 : 0 ≤ m := expect_nonneg fun x _ => sq_nonneg _
  rcases hm0.eq_or_lt with hm0 | hmpos
  · rw [lpNorm_two, ← hm, ← hm0, Real.sqrt_zero]
    exact mul_nonneg (Real.exp_pos _).le (lpNorm_nonneg _ _)
  -- every absolute moment of order `r ≠ 0` is positive
  have hpos : ∀ r : ℝ, r ≠ 0 → 0 < 𝔼 x, |f x| ^ r := by
    intro r hr
    refine (expect_nonneg fun x _ => by positivity).lt_of_ne' fun h => hmpos.ne' ?_
    have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun x => by positivity).1 h
    have hf0 (x : ι → Bool) : f x = 0 := by
      simpa only [Pi.zero_apply, Real.rpow_eq_zero (abs_nonneg _) hr, abs_eq_zero] using
        congrFun h0 x
    simp only [hm, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      expect_const_zero]
  set A := 𝔼 x, |f x| ^ p with hA
  have hApos : 0 < A := hpos p hp₀.ne'
  -- for each `ε > 0`, interpolating between `p` and `2 + ε`
  have key : ∀ ε : ℝ, 0 < ε →
      p / 2 * Real.log m ≤ Real.log A + (2 - p) * k + (2 - p) * k / 2 * ε := by
    intro ε hε
    have hD : 0 < 2 + ε - p := by linarith only [hp₂, hε]
    have hθ0 : 0 < ε / (2 + ε - p) := div_pos hε hD
    have hθ1 : ε / (2 + ε - p) < 1 := (div_lt_one hD).2 (by linarith only [hp₀, hp₂])
    have hexp : ε / (2 + ε - p) * p + (1 - ε / (2 + ε - p)) * (2 + ε) = 2 := by
      field_simp; ring
    have hhol := Fintype.expect_rpow_le_rpow_mul_rpow (f := fun x => |f x|)
      (fun x => abs_nonneg _) hθ0 hθ1 hp₀.le (by positivity : (0 : ℝ) ≤ 2 + ε)
    rw [hexp] at hhol
    simp only [Real.rpow_two, sq_abs] at hhol
    have hBpos := hpos (2 + ε) (by positivity)
    set B := 𝔼 x, |f x| ^ (2 + ε) with hB
    have hlog1 : Real.log m ≤
        ε / (2 + ε - p) * Real.log A + (1 - ε / (2 + ε - p)) * Real.log B := by real_log [hhol]
    have hbon := lpNorm_le_sqrt_pow_mul_lpNorm_two (q := 2 + ε) (by linarith only [hε]) hf
    rw [lpNorm, lpNorm_two, ← hB, ← hm] at hbon
    have hlog2 : (2 + ε)⁻¹ * Real.log B ≤ k * (Real.log (1 + ε) / 2) + Real.log m / 2 := by
      rw [show 2 + ε - 1 = 1 + ε by ring] at hbon
      real_log [hbon]
    have hlog3 : Real.log (1 + ε) ≤ ε := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε)]
    have h1 : (2 + ε - p) * Real.log m ≤ ε * Real.log A + (2 - p) * Real.log B := by
      have := mul_le_mul_of_nonneg_left hlog1 hD.le
      have e : (2 + ε - p) * (ε / (2 + ε - p) * Real.log A +
          (1 - ε / (2 + ε - p)) * Real.log B) = ε * Real.log A + (2 - p) * Real.log B := by
        field_simp; ring
      linarith only [this, e]
    have h2 := (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 + ε)).1 hlog2
    have h2p : (0 : ℝ) ≤ 2 - p := by linarith only [hp₂]
    have h3 := mul_le_mul_of_nonneg_left h2 h2p
    have h4 := mul_le_mul_of_nonneg_left hlog3
      (mul_nonneg (mul_nonneg h2p (by positivity)) (Nat.cast_nonneg k) :
        (0 : ℝ) ≤ (2 - p) * (2 + ε) * k)
    exact le_of_mul_le_mul_left (by linarith only [h1, h3, h4]) hε
  -- let `ε → 0⁺`
  have hkey : p / 2 * Real.log m ≤ Real.log A + (2 - p) * k := by
    refine ge_of_tendsto ?_ (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) (a := 0) key)
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp only [mul_zero, add_zero]))
  have hlogm : Real.log m * (1 / 2) ≤ k * (2 / p - 1) + Real.log A * p⁻¹ := by
    have e : (k : ℝ) * (2 / p - 1) + Real.log A * p⁻¹ = (Real.log A + (2 - p) * k) / p := by
      field_simp; ring
    rw [e, le_div_iff₀ hp₀]
    linarith only [hkey]
  rw [lpNorm_two, ← hm, lpNorm, ← hA]
  real_log [hlogm]

/-- **The `L^1`–`L^2` comparison for low-degree functions**: if `f` has degree at most `k`, then
`‖f‖_2 ≤ e ^ k ‖f‖_1` [O'Donnell, Theorem 9.22][ODonnell2014]. -/
theorem lpNorm_two_le_exp_mul_lpNorm_one {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) : lpNorm 2 f ≤ Real.exp k * lpNorm 1 f := by
  have h := lpNorm_two_le_exp_mul_lpNorm one_pos one_le_two hf
  rwa [div_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h

/-- If a function `f ≢ 0` of degree at most `k` has `(𝔼 |f|) ^ 2 ≤ C 𝔼 f ^ 2`, then
`e ^ (-2 k) ≤ C`: the squared `L^1`–`L^2` comparison `𝔼 f ^ 2 ≤ e ^ (2 k) (𝔼 |f|) ^ 2`
(`lpNorm_two_le_exp_mul_lpNorm_one`) and the hypothesis give `𝔼 f ^ 2 ≤ e ^ (2 k) C 𝔼 f ^ 2`.
This is the last step of both Theorem 9.24 (`exp_neg_two_mul_div_four_le_dens_lt`) and the
Gotsman–Linial Theorem [O'Donnell, Theorem 5.9][ODonnell2014]. -/
theorem exp_neg_two_mul_le_of_sq_expect_abs_le {k : ℕ} {f : (ι → Bool) → ℝ} {C : ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (hm : 0 < 𝔼 x, f x ^ 2)
    (hC : (𝔼 x, |f x|) ^ 2 ≤ C * 𝔼 x, f x ^ 2) : Real.exp (-(2 * k)) ≤ C := by
  have h22 := lpNorm_two_le_exp_mul_lpNorm_one hf
  rw [lpNorm_two, lpNorm_one] at h22
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h22 2
  rw [Real.sq_sqrt hm.le, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsq
  -- `𝔼 f ^ 2 ≤ e ^ (2 k) (𝔼 |f|) ^ 2 ≤ e ^ (2 k) C 𝔼 f ^ 2`, so `1 ≤ e ^ (2 k) C`
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  nlinarith only [hsq, hC, hm, Real.exp_pos (2 * k)]

/-- **The tail bound for low-degree functions**: if `k > 0`, `f ≢ 0` has degree at most `k`, and
`t ≥ √(2 e) ^ k`, then `Pr[|f| ≥ t ‖f‖_2] ≤ exp (-(k / (2 e)) t ^ (2 / k))`
[O'Donnell, Theorem 9.23][ODonnell2014]. The hypothesis `‖f‖_2 > 0` replaces the book's
normalization `‖f‖_2 = 1`: for `f = 0` the event is everything. -/
theorem dens_le_exp_neg_mul_rpow {k : ℕ} (hk : 0 < k) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (hf0 : 0 < lpNorm 2 f) {t : ℝ} (ht : √(2 * Real.exp 1) ^ k ≤ t) :
    (dens {x | t * lpNorm 2 f ≤ |f x|} : ℝ) ≤
      Real.exp (-(k / (2 * Real.exp 1) * t ^ (2 / k : ℝ))) := by
  classical
  set N := lpNorm 2 f with hN
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h2e : 0 < 2 * Real.exp 1 := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (pow_pos (Real.sqrt_pos.2 h2e) k) ht
  set s := t ^ (2 / k : ℝ) with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hlogs : Real.log s = 2 / k * Real.log t := Real.log_rpow ht0 _
  -- `log t ≥ (k / 2) log (2 e)`, so `s ≥ 2 e`
  have hlogt : k / 2 * Real.log (2 * Real.exp 1) ≤ Real.log t := by real_log [ht]
  set q := s / Real.exp 1 with hq
  have hqpos : 0 < q := div_pos hspos he
  have hlogq : Real.log q = 2 / k * Real.log t - 1 := by real_log [hq, hlogs]
  have h1 : k / 2 * Real.log q - Real.log t = -(k / 2) := by rw [hlogq]; field_simp; ring
  have hq2 : 2 ≤ q := by real_log [h1, hlogt]
  -- Markov's inequality for `|f| ^ q`
  set D := (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ)
  have hbon := lpNorm_le_sqrt_pow_mul_lpNorm_two hq2 hf
  rw [← hN] at hbon
  have hmain : (t * N) ^ q * D ≤ (√(q - 1) ^ k * N) ^ q := by
    calc (t * N) ^ q * D ≤ (t * N) ^ q *
          (dens ({x | (t * N) ^ q ≤ |f x| ^ q} : Finset (ι → Bool)) : ℝ) := by
          gcongr
          simp only [D]
          exact_mod_cast dens_le_dens fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact Real.rpow_le_rpow (by positivity) hx hqpos.le
      _ ≤ 𝔼 x, |f x| ^ q := Fintype.mul_dens_filter_le_expect (fun x => by positivity) _
      _ = lpNorm q f ^ q := (lpNorm_rpow hqpos.ne' f).symm
      _ ≤ (√(q - 1) ^ k * N) ^ q := Real.rpow_le_rpow (lpNorm_nonneg _ _) hbon hqpos.le
  rcases (show (0 : ℝ) ≤ D by positivity).eq_or_lt with hD0 | hDpos
  · rw [← hD0]; positivity
  -- take logarithms
  have hq1 : 0 < q - 1 := by linarith only [hq2]
  have hfinal : k / (2 * Real.exp 1) * s = k / 2 * q := by rw [hq]; field_simp
  real_log [hmain, h1, hfinal, show q - 1 ≤ q by linarith]

/-- **One-sided anticoncentration for low-degree functions**: a nonconstant function `f` of degree
at most `k` exceeds its mean with probability at least `e ^ (-2 k) / 4`
[O'Donnell, Theorem 9.24][ODonnell2014]. -/
theorem exp_neg_two_mul_div_four_le_dens_lt {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (hV : 0 < 𝔼 x, (f x - 𝔼 y, f y) ^ 2) :
    Real.exp (-(2 * k)) / 4 ≤ (dens {x | 𝔼 y, f y < f x} : ℝ) := by
  classical
  set μ := 𝔼 y, f y with hμ
  set g : (ι → Bool) → ℝ := fun x => f x - μ with hg
  have hgdeg : g ∈ lowDegree ℝ ι k := Submodule.sub_mem _ hf (const_mem_lowDegree k μ)
  set E : (ι → Bool) → ℝ := fun x => if 0 < g x then 1 else 0 with hE
  have hg0 : 𝔼 x, g x = 0 := by
    simp only [hg, expect_sub_distrib, Fintype.expect_const, hμ, sub_self]
  have habs : 𝔼 x, |g x| = 2 * 𝔼 x, E x * g x := by
    have hpt (x : ι → Bool) : |g x| = 2 * (E x * g x) - g x := by
      by_cases h : 0 < g x
      · simp only [hE, h, ite_true, abs_of_pos h]; ring
      · simp only [hE, h, ite_false, abs_of_nonpos (not_lt.1 h)]; ring
    rw [expect_congr rfl fun x _ => hpt x, expect_sub_distrib, ← mul_expect, hg0, sub_zero]
  have hcs := expect_mul_sq_le_sq_mul_sq univ E g
  have hE2 : 𝔼 x, E x ^ 2 = (dens {x | 0 < g x} : ℝ) := Fintype.expect_boole_sq _
  have hset : ({x | 0 < g x} : Finset (ι → Bool)) = ({x | μ < f x} : Finset (ι → Bool)) := by
    ext x; simp only [mem_filter, mem_univ, true_and, hg, sub_pos]
  rw [hE2, hset] at hcs
  -- `(𝔼 |g|) ^ 2 = 4 (𝔼 E g) ^ 2 ≤ 4 Pr[f > μ] 𝔼 g ^ 2`
  have hC : (𝔼 x, |g x|) ^ 2 ≤ 4 * (dens {x | μ < f x} : ℝ) * 𝔼 x, g x ^ 2 := by
    rw [habs]
    linarith only [hcs]
  linarith only [exp_neg_two_mul_le_of_sq_expect_abs_le hgdeg hV hC]

/-! ### Khintchine's inequality -/

omit [DecidableEq ι] in
/-- A linear form `x ↦ ∑ᵢ aᵢ xᵢ` in the coordinate signs has degree at most one. -/
theorem sum_mul_signVal_mem_lowDegree_one (a : ι → ℝ) :
    (fun x : ι → Bool => ∑ i, a i * signVal (x i)) ∈ lowDegree ℝ ι 1 := by
  classical
  have h : (fun x : ι → Bool => ∑ i, a i * signVal (x i)) = ∑ i, a i • chi ℝ {i} := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi_singleton]
  rw [h]
  exact sum_mem_lowDegree _ fun i _ =>
    Submodule.smul_mem _ _ (by simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) {i})

/-- A linear form `ℓ = ∑ᵢ aᵢ xᵢ` in uniformly random signs has `‖ℓ‖_2 = √(∑ᵢ aᵢ ^ 2)`: the
unbiasedness of the tug-of-war estimator
(`Probability.IsKWiseIndependentHash.expect_sq_sum_mul_sign`) for the identity hash family. -/
theorem lpNorm_two_sum_mul_signVal (a : ι → ℝ) :
    lpNorm 2 (fun x : ι → Bool => ∑ i, a i * signVal (x i)) = √(∑ i, a i ^ 2) := by
  rw [lpNorm_two]
  congr 1
  exact (Probability.isKWiseIndependentHash_id (X := ι) (Y := Bool) 2).expect_sq_sum_mul_sign
    (fun b => by rw [sq, signVal_mul_self]) (by rw [Fintype.expect_bool]; norm_num) univ a

/-- **Khintchine's inequality**, upper bound: for `q ≥ 2`, a linear form `ℓ = ∑ᵢ aᵢ xᵢ` in
uniformly random signs has `‖ℓ‖_q ≤ √(q - 1) √(∑ᵢ aᵢ ^ 2)`, the case `k = 1` of the Bonami Lemma
[O'Donnell, Theorem 9.21][ODonnell2014]. -/
theorem lpNorm_sum_mul_signVal_le {q : ℝ} (hq : 2 ≤ q) (a : ι → ℝ) :
    lpNorm q (fun x : ι → Bool => ∑ i, a i * signVal (x i)) ≤ √(q - 1) * √(∑ i, a i ^ 2) := by
  have h := lpNorm_le_sqrt_pow_mul_lpNorm_two hq (sum_mul_signVal_mem_lowDegree_one a)
  rwa [pow_one, lpNorm_two_sum_mul_signVal] at h

/-- **Khintchine's inequality**, lower bound: for `0 < p ≤ 2`, a linear form `ℓ = ∑ᵢ aᵢ xᵢ` in
uniformly random signs has `√(∑ᵢ aᵢ ^ 2) ≤ e ^ (2 / p - 1) ‖ℓ‖_p`, the case `k = 1` of the
`L^p`–`L^2` comparison [O'Donnell, Theorem 9.22][ODonnell2014]. -/
theorem sqrt_sum_sq_le_exp_mul_lpNorm {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (a : ι → ℝ) :
    √(∑ i, a i ^ 2) ≤
      Real.exp (2 / p - 1) * lpNorm p (fun x : ι → Bool => ∑ i, a i * signVal (x i)) := by
  have h := lpNorm_two_le_exp_mul_lpNorm hp₀ hp₂ (sum_mul_signVal_mem_lowDegree_one a)
  rwa [Nat.cast_one, one_mul, lpNorm_two_sum_mul_signVal] at h

/-- **Average-form `L^(2q)` Khintchine bound**: for any nonempty finite index type `ι`, `q : ℕ`,
and real vector `a : ι → ℝ`, the `(2 * q)`-th moment of the Rademacher average
`𝔼 j, a j * signVal (ε j)` is bounded by `(2 * q / |ι|) ^ q * 𝔼 j, a j ^ (2 * q)`. -/
theorem khintchine_expect_pow_le [Nonempty ι] (q : ℕ) (a : ι → ℝ) :
    𝔼 ε : ι → Bool, (𝔼 j : ι, a j * signVal (ε j)) ^ (2 * q) ≤
      (2 * (q : ℝ) / (Fintype.card ι : ℝ)) ^ q * 𝔼 j : ι, a j ^ (2 * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, pow_zero, Fintype.expect_const, mul_one, le_rfl]
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h2q : (2 : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * q)
  have hkh := pow_le_pow_left₀ (lpNorm_nonneg _ _) (lpNorm_sum_mul_signVal_le h2q a) (2 * q)
  rw [← Real.rpow_natCast, lpNorm_rpow (by positivity)] at hkh
  simp only [Real.rpow_natCast, (even_two_mul q).pow_abs] at hkh
  have hsum_nn : 0 ≤ ∑ j : ι, a j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2q_cast : ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) := by push_cast; rfl
  have hsq_le : (√(((2 * q : ℕ) : ℝ) - 1) * √(∑ j : ι, a j ^ 2)) ^ (2 * q) ≤
      (2 * (q : ℝ) * ∑ j : ι, a j ^ 2) ^ q := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hsum_nn]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hsum_nn)
      (mul_le_mul_of_nonneg_right (by linarith) hsum_nn) q
  have hpm : (𝔼 j : ι, a j ^ 2) ^ q ≤ 𝔼 j : ι, a j ^ (2 * q) := by
    have hle := pow_le_pow_left₀ (lpNorm_nonneg 2 a)
      (lpNorm_le_lpNorm_of_exponent_le (by norm_num) h2q a) (2 * q)
    rw [pow_mul, lpNorm_two_sq, ← Real.rpow_natCast (lpNorm _ a),
      lpNorm_rpow (by positivity)] at hle
    simpa only [Real.rpow_natCast, (even_two_mul q).pow_abs] using hle
  have hpull :
      𝔼 ε : ι → Bool, (𝔼 j : ι, a j * signVal (ε j)) ^ (2 * q) =
        (Fintype.card ι : ℝ)⁻¹ ^ (2 * q) *
          𝔼 ε : ι → Bool, (∑ j : ι, a j * signVal (ε j)) ^ (2 * q) := by
    simp only [Finset.expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_pow, ← mul_sum]
    ring
  rw [hpull]
  calc (Fintype.card ι : ℝ)⁻¹ ^ (2 * q) *
          𝔼 ε : ι → Bool, (∑ j : ι, a j * signVal (ε j)) ^ (2 * q)
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ (2 * q) * (2 * (q : ℝ) * ∑ j : ι, a j ^ 2) ^ q :=
        mul_le_mul_of_nonneg_left (hkh.trans hsq_le) (by positivity)
    _ = (2 * (q : ℝ) / (Fintype.card ι : ℝ)) ^ q * (𝔼 j : ι, a j ^ 2) ^ q := by
        rw [Finset.expect_eq_sum_div_card, card_univ, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        field_simp [hι_pos.ne']
    _ ≤ (2 * (q : ℝ) / (Fintype.card ι : ℝ)) ^ q * 𝔼 j : ι, a j ^ (2 * q) :=
        mul_le_mul_of_nonneg_left hpm (by positivity)

/-- **Finite-population Marcinkiewicz–Zygmund symmetrization inequality**: for i.i.d. uniform draws
`s ∈ S ^ ι` from any finite set `S` over a nonempty finite index type `ι` and `q : ℕ`, the
`(2 * q)`-th central moment of the empirical average `𝔼 j, g (s j)` is bounded by
`(2 * q / |ι|) ^ q` times the symmetrized `(2 * q)`-th moment of coordinate differences. -/
theorem expect_piFinset_avg_sub_expect_pow_le {α : Type*} [Nonempty ι] (S : Finset α)
    (g : α → ℝ) (q : ℕ) :
    𝔼 s ∈ Fintype.piFinset (fun _ : ι => S),
        (𝔼 j : ι, g (s j) - 𝔼 a ∈ S, g a) ^ (2 * q) ≤
      (2 * (q : ℝ) / (Fintype.card ι : ℝ)) ^ q *
        𝔼 s ∈ Fintype.piFinset (fun _ : ι => S),
          𝔼 s' ∈ Fintype.piFinset (fun _ : ι => S),
            𝔼 j : ι, (g (s j) - g (s' j)) ^ (2 * q) := by
  classical
  set piS := Fintype.piFinset (fun _ : ι => S)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hpi_empty : piS = ∅ := eq_empty_of_forall_notMem fun s hs =>
      notMem_empty _ (Fintype.mem_piFinset.mp hs (Classical.arbitrary ι))
    simp only [hpi_empty, expect_empty, mul_zero, le_rfl]
  have hpi_ne : piS.Nonempty :=
    ⟨fun _ => hS.choose, Fintype.mem_piFinset.mpr fun _ => hS.choose_spec⟩
  have hcard_eps : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
  have hpi_pos : (0 : ℝ) < piS.card := Nat.cast_pos.mpr hpi_ne.card_pos
  have hjen : 𝔼 s ∈ piS, (𝔼 j : ι, g (s j) - 𝔼 a ∈ S, g a) ^ (2 * q) ≤
      𝔼 s ∈ piS, 𝔼 s' ∈ piS, (𝔼 j : ι, g (s j) - 𝔼 j : ι, g (s' j)) ^ (2 * q) :=
    Finset.expect_le_expect fun s _ => by
      have hdiff : 𝔼 j : ι, g (s j) - 𝔼 a ∈ S, g a =
          𝔼 s' ∈ piS, (𝔼 j : ι, g (s j) - 𝔼 j : ι, g (s' j)) := by
        rw [Finset.expect_sub_distrib, Finset.expect_const hpi_ne,
          Cslib.ForMathlib.Finset.expect_piFinset_avg_eq S g]
      rw [hdiff]
      simpa only [Finset.expect_eq_sum_div_card, div_eq_inv_mul, ← mul_sum] using
        Real.pow_arith_mean_le_arith_mean_pow_of_even (s := piS)
          (fun _ => (piS.card : ℝ)⁻¹) (fun s' => 𝔼 j : ι, g (s j) - 𝔼 j : ι, g (s' j))
          (fun _ _ => by positivity) (by simp [hpi_pos.ne']) (even_two_mul q)
  have hsymm :
      𝔼 s ∈ piS, 𝔼 s' ∈ piS, (𝔼 j : ι, g (s j) - 𝔼 j : ι, g (s' j)) ^ (2 * q) =
        𝔼 s ∈ piS, 𝔼 s' ∈ piS, 𝔼 ε : ι → Bool,
          (𝔼 j : ι, (g (s j) - g (s' j)) * signVal (ε j)) ^ (2 * q) := by
    simp only [Finset.expect_eq_sum_div_card, card_univ, div_eq_inv_mul, hcard_eps,
      ← mul_sum, ← mul_assoc]
    have hrad : ∑ s ∈ piS, ∑ s' ∈ piS,
          ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, g (s j) -
            (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, g (s' j)) ^ (2 * q) =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, ∑ s ∈ piS, ∑ s' ∈ piS,
          ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (g (s j) - g (s' j)) *
            signVal (ε j)) ^ (2 * q) := by
      rw [sum_congr rfl fun ε _ =>
          sum_piFinset_rademacher_symmetrization_pow S g (Fintype.card ι : ℝ)⁻¹ (2 * q) ε,
        sum_const, card_univ, nsmul_eq_mul, hcard_eps, inv_mul_cancel_left₀ (by positivity)]
    rw [hrad]
    sum_ring
  refine (hjen.trans_eq hsymm).trans ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun s _ => by
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun s' _ =>
      khintchine_expect_pow_le q fun j => g (s j) - g (s' j)

end Cslib.BitString
