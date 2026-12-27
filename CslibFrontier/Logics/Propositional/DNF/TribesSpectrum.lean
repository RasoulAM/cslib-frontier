/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.TribesAsymptotics
import CslibFrontier.Logics.Propositional.DNF.ReadOnce

/-!
# Fourier one-norm of Tribes

The block DNF gives both deductions in Exercise 4.8. At the usual Tribes
parameters with `s` tribes the norm lies between `2^s / 2` and `2^(s+1)`.
Pairing variables instead gives exponential growth already at width two.

## Main results

* `Cslib.Logic.PL.sum_abs_fourierCoeff_tribes`
  computes the spectral norm for arbitrary parameters.
* `Cslib.Logic.PL.exists_width_two_large_spectralNorm`
  constructs a DNF of disjoint pairs at every input length.
* `Cslib.Logic.PL.tendsto_log_spectralNorm_tribes`
  gives the sharp rate for nearly balanced Tribes.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.8, p. 108.
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Filter Real
open scoped Topology

variable {s w n : ℕ}

private def blocks (e : Fin s × Fin w ↪ Fin n) : DNF (Fin n) :=
  (List.finRange s).map fun j => (List.finRange w).map fun i => (e (j, i), true)

private theorem blocks_nodup (e : Fin s × Fin w ↪ Fin n) :
    (CNF.vars (blocks e)).Nodup := by
  rw [CNF.vars, blocks, List.map_flatten]
  simp only [List.map_map, Function.comp_def, ← List.flatMap_def]
  refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
  · exact (List.nodup_finRange w).map fun _ _ h => congrArg Prod.snd (e.injective h)
  · refine (List.nodup_finRange s).pairwise_of_forall_ne fun j _ k _ hne a ha hb => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨l, _, he⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst (e.injective he.symm))

private theorem blocks_width (e : Fin s × Fin w ↪ Fin n) :
    ∀ t ∈ blocks e, t.length = w := by simp [blocks]

private theorem blocks_norm (e : Fin s × Fin w ↪ Fin n) :
    let q := 1 - (2⁻¹ : ℝ) ^ w
    ∑ S, |fourierCoeff (fun x => signVal ((blocks e).eval x)) S| =
      |2 * q ^ s - 1| + 2 * ((2 * q) ^ s - q ^ s) := by
  simpa only [blocks, List.length_map, List.length_finRange] using
    DNF.sum_abs_fourierCoeff_of_readOnce (blocks_nodup e) (blocks_width e)

/-- Spectral norm of the sign of Tribes, for any width and number of tribes. -/
theorem sum_abs_fourierCoeff_tribes (w s : ℕ) :
    let q := 1 - (2⁻¹ : ℝ) ^ w
    ∑ S, |fourierCoeff (fun x => signVal (tribes w s x)) S| =
      |2 * q ^ s - 1| + 2 * ((2 * q) ^ s - q ^ s) := by
  let e : Fin s × Fin w ↪ Fin (s * w) := finProdFinEquiv.toEmbedding
  have h : tribes w s = fun x => (blocks e).eval x := by
    funext x
    rw [Bool.eq_iff_iff, tribes_eq_true_iff, DNF.eval_eq_true_iff]
    simp [blocks, Term.eval_eq_true_iff, e]
  rw [h]
  exact blocks_norm e

/-- **Exercise 4.8** [O'Donnell][ODonnell2014]. Disjoint pairs, with a spare
coordinate for odd lengths, give exponential norm at width at most two.
For zero or one coordinate the formula has no terms and norm one. -/
theorem exists_width_two_large_spectralNorm (n : ℕ) :
    ∃ F : DNF (Fin n), F.length = n / 2 ∧ (CNF.vars F).Nodup ∧
      (∀ t ∈ F, t.length = 2) ∧
      (√(3 / 2 : ℝ)) ^ n / 2 ≤ ∑ S, |fourierCoeff (fun x => signVal (F.eval x)) S| := by
  let s := n / 2
  let e : Fin s × Fin 2 ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n 2))
  refine ⟨blocks e, by simp [blocks, s], blocks_nodup e, blocks_width e, ?_⟩
  rw [blocks_norm]
  rw [show 1 - (2⁻¹ : ℝ) ^ 2 = 3 / 4 by norm_num, show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num]
  have hroot : 1 ≤ √(3 / 2 : ℝ) := by rw [Real.one_le_sqrt]; norm_num
  have hpow := pow_le_pow_right₀ hroot (show n ≤ 2 * s + 1 by unfold s; omega)
  rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)] at hpow
  have hr : √(3 / 2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hh := hpow.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hs : (1 : ℝ) ≤ (3 / 2) ^ s := one_le_pow₀ (by norm_num)
  linarith [le_abs_self (2 * (3 / 4 : ℝ) ^ s - 1)]

private theorem tribes_norm_bounds {w : ℕ} (hw : 1 ≤ w) :
    (2 : ℝ) ^ tribesSize w / 2 ≤
      ∑ S, |fourierCoeff (fun x => signVal (tribes w (tribesSize w) x)) S| ∧
    ∑ S, |fourierCoeff (fun x => signVal (tribes w (tribesSize w) x)) S| ≤
      2 * (2 : ℝ) ^ tribesSize w := by
  have hs := Nat.one_le_two_pow.trans (two_pow_sub_one_le_tribesSize hw)
  have h₂ : (2 : ℝ) ≤ 2 ^ tribesSize w := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hl := one_div_two_le_pow_tribesSize w
  have hu : (1 - (2⁻¹ : ℝ) ^ w) ^ tribesSize w ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
      (sub_le_self _ (by positivity))
  rw [sum_abs_fourierCoeff_tribes]
  rw [abs_of_nonneg (by linarith), mul_pow]
  constructor <;> nlinarith

private theorem tendsto_log_norm_div_count :
    Tendsto (fun w : ℕ => log (∑ S, |fourierCoeff
      (fun x => signVal (tribes w (tribesSize w) x)) S|) / tribesSize w)
      atTop (𝓝 (log 2)) := by
  have hs : Tendsto (fun w => (tribesSize w : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono' atTop ?_ tendsto_id)
    filter_upwards [eventually_ge_atTop 1] with w hw
    exact le_trans (by simpa [Nat.sub_add_cancel hw] using
      Nat.succ_le_of_lt (Nat.lt_two_pow_self : w - 1 < 2 ^ (w - 1)))
      (two_pow_sub_one_le_tribesSize hw)
  have he := tendsto_const_nhds (x := log 2) |>.div_atTop hs
  have h₁ := (tendsto_const_nhds (x := log 2)).sub he
  have h₂ := (tendsto_const_nhds (x := log 2)).add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hs.eventually (eventually_gt_atTop 0)] with w hw h
    have hl := log_le_log (by positivity) (tribes_norm_bounds hw).1
    rw [log_div (by positivity) two_ne_zero, log_pow] at hl
    change (0 : ℝ) < tribesSize w at h
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1, hs.eventually (eventually_gt_atTop 0)] with w hw h
    obtain ⟨hl, hu⟩ := tribes_norm_bounds hw
    have hb := log_le_log (lt_of_lt_of_le (by positivity) hl) hu
    rw [log_mul two_ne_zero (by positivity), log_pow] at hb
    change (0 : ℝ) < tribesSize w at h
    field_simp
    linarith

/-- **Exercise 4.8** [O'Donnell][ODonnell2014]. For `n = tribesSize w * w`, the
base-two log of the Fourier one-norm is asymptotic to `n / log₂ n`. -/
theorem tendsto_log_spectralNorm_tribes :
    Tendsto (fun w : ℕ => log (∑ S, |fourierCoeff
      (fun x => signVal (tribes w (tribesSize w) x)) S|) * log (tribesSize w * w : ℝ) /
      ((log 2) ^ 2 * (tribesSize w * w : ℝ))) atTop (𝓝 1) := by
  have h := (tendsto_log_norm_div_count.mul tendsto_log_tribes_length_div).div_const (log 2 ^ 2)
  rw [← sq, div_self (pow_ne_zero _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne')] at h
  exact h.congr fun w => by simp only [div_mul_div_comm]; ring

end Cslib.Logic.PL
