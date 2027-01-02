/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.Extractor.RTBounds
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import CslibFrontier.Probability.PMF.Coin.Moments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for Radhakrishnan–Ta-Shma lower bounds and Layer-1 helpers

Concrete sanity and non-vacuity witnesses exercising the shared probability helpers
(`Cslib.Probability.PMF.kl_change_of_measure_lower`,
`Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`,
`choose_div_choose_odd_le_exp`, `choose_div_choose_le_pow_of_sub`, `halfMeanCoin`,
`bernoulli_card_lt_half_mean_prob`, `rademacher_one_sided_tail_ge`, and
`sum_abs_le_three_mul_of_subset_sum_le`), and the
disperser/extractor lower bounds in
`CslibFrontier.Probability.Extractor.RTBounds` instantiated via `Cslib.BitString.LinearHash`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Extractor.RTBoundsBasic

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.Probability.RTBounds
open scoped BigOperators

/-- `choose_div_choose_le_exp` holds at the `t = 0` boundary even with `M = 0`, as well as for
positive `t`. -/
example :
    (Nat.choose 0 0 : ℝ) / (Nat.choose (0 - 0) 0 : ℝ) ≤
      Real.exp (16 * (0 : ℕ) * (0 : ℕ) / (0 : ℕ)) ∧
    (4 : ℝ) / 3 ≤ Real.exp 4 := by
  have h1 := choose_div_choose_le_exp (M := 4) (D := 1) (t := 1) (by norm_num) (by norm_num)
  norm_num at h1
  exact ⟨choose_div_choose_le_exp (M := 0) (D := 0) (t := 0) (by norm_num) (by norm_num), h1⟩

/-- Concrete `c = 1 / 3` change-of-measure lower bound via `kl_change_of_measure_lower`. -/
example :
    let q : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let p : unitInterval := ⟨1 / 6, by norm_num, by norm_num⟩
    Real.exp (-((∑ a : Bool, (PMF.coin q a).toReal *
      Real.log ((PMF.coin q a).toReal / (PMF.coin p a).toReal)) + Real.log 2) / (1 / 3)) ≤
      (1 / 6 : ℝ) := by
  intro q p
  have hsupp : (PMF.coin q).support ⊆ (PMF.coin p).support := fun b _ => by
    rw [PMF.mem_support_iff]
    cases b
    · simp [PMF.coin_apply, p]
      norm_num
    · simp [PMF.coin_apply, p]
  have hQE : (1 / 3 : ℝ) ≤ ∑ a ∈ ({true} : Finset Bool), (PMF.coin q a).toReal := by
    simp [PMF.coin_apply_toReal, q]
  simpa [PMF.coin_apply_toReal, p] using kl_change_of_measure_lower (PMF.coin q) (PMF.coin p) hsupp
    {true} (c := 1 / 3) (by norm_num) hQE

/-- Concrete evaluation of product-Bernoulli mean and variance, plus scalar
Khintchine–Kahane. -/
example :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1) ∧
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2) ∧
    (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
  intro q
  have hmean : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1 := by
    simpa [q] using sum_pi_coin_bitVal_mean q (fun _ : Fin 2 => (1 : ℝ))
  have hvar : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2 := by
    simpa [q] using (sum_pi_coin_bitVal_var q (fun _ : Fin 2 => (1 : ℝ))).trans (by norm_num [q])
  have hkk : (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
    refine le_trans ?_ (sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq (![1, 2] : Fin 2 → ℝ))
    norm_num [Fin.sum_univ_two]
  exact ⟨hmean, hvar, hkk⟩

/-- Non-trivial interior and `±1/2` boundary checks for `kl_pi_coin_uniform`, plus a concrete
`heavy_light_sqrt_lower` bound at `q = 1 / 4`. -/
example :
    let tilt (δ : ℝ) (hδ : |δ| ≤ 1 / 2) : Fin 2 → unitInterval := fun i =>
      ⟨if i ∈ ({0} : Finset (Fin 2)) then 1 / 2 - δ else 1 / 2, by
        have ⟨_, _⟩ := abs_le.mp hδ
        split_ifs <;> constructor <;> linarith⟩
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4) ∧
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1) ∧
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1) ∧
    (let r : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩;
      (1 / 4 : ℝ) ≤
        ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) z).toReal *
          Real.sqrt (∑ i : Fin 2, (2 : ℝ) ^ 2 * bitVal ℝ (z i))) := by
  intro tilt
  have hkl14 : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (1 / 4 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  have hkl_pos : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (1 / 2 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  have hkl_neg : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (-1 / 2 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  let r : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hhl : (1 / 4 : ℝ) ≤ ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) z).toReal *
      Real.sqrt (∑ i : Fin 2, (2 : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    have h := heavy_light_sqrt_lower r (fun _ : Fin 2 => 2)
    have hs : min (∑ _ : Fin 2, (r : ℝ) * ((2 : ℕ) : ℝ))
        (Real.sqrt (∑ _ : Fin 2, (r : ℝ) * ((2 : ℕ) : ℝ))) = 1 := by norm_num [r]
    rw [hs, mul_one] at h
    exact h
  exact ⟨hkl14, hkl_pos, hkl_neg, hhl⟩

/-- Concrete boundary witnesses for `choose_div_choose_odd_le_exp` (`M = 3`, `D = 1`, `t = 2`),
`choose_div_choose_le_pow_of_sub` (`M = 4`, `D = 1`, `t = 2`), `bernoulli_card_lt_half_mean_prob`,
`rademacher_one_sided_tail_ge`, and `sum_abs_le_three_mul_of_subset_sum_le`. -/
example :
    let p := halfMeanCoin (Fin 4) (K := 1) le_rfl (by decide)
    (Nat.choose 3 2 : ℝ) / (Nat.choose (3 - 1) 2 : ℝ) ≤ Real.exp (9 * (1 : ℕ)) ∧
    (Nat.choose 4 2 : ℝ) / (Nat.choose (4 - 1) 2 : ℝ) ≤ ((4 : ℝ) / ((4 - 2 + 1 - 1 : ℕ) : ℝ)) ^ 1 ∧
    ∑ f : Fin 4 → Bool, ((PMF.pi fun _ : Fin 4 => PMF.coin p) f).toReal *
        (if (Finset.univ.filter fun x => f x = true).card < 1 then (1 : ℝ) else 0) ≤
      (2 / Real.exp 1) ^ 1 ∧
    (1 / 24 : ℝ) ≤ (Finset.univ.filter fun r : Fin 1 → Bool =>
        (2 * (1 : ℝ)) < ∑ y : Fin 1, (3 : ℝ) * signVal (r y)).dens ∧
    ∑ x : Fin 2, |(fun _ : Fin 2 => (1 : ℝ)) x| ≤ 3 * (1 : ℝ) * Fintype.card (Fin 2) := by
  have hodd : (Nat.choose 3 2 : ℝ) / (Nat.choose (3 - 1) 2 : ℝ) ≤ Real.exp (9 * (1 : ℕ)) :=
    choose_div_choose_odd_le_exp (M := 3) (D := 1) (t := 2) (by decide) (by decide) (by decide)
  have hpow :
      (Nat.choose 4 2 : ℝ) / (Nat.choose (4 - 1) 2 : ℝ) ≤
        ((4 : ℝ) / ((4 - 2 + 1 - 1 : ℕ) : ℝ)) ^ 1 :=
    choose_div_choose_le_pow_of_sub (M := 4) (D := 1) (t := 2) (by decide)
  have hbern :
      let p := halfMeanCoin (Fin 4) (K := 1) le_rfl (by decide)
      ∑ f : Fin 4 → Bool, ((PMF.pi fun _ : Fin 4 => PMF.coin p) f).toReal *
        (if (Finset.univ.filter fun x => f x = true).card < 1 then (1 : ℝ) else 0) ≤
      (2 / Real.exp 1) ^ 1 :=
    bernoulli_card_lt_half_mean_prob (Fin 4) (K := 1) le_rfl (by decide)
  have hrad := rademacher_one_sided_tail_ge (fun _ : Fin 1 => (3 : ℝ)) (ε := 1) (by norm_num)
    (by norm_num)
  have hsplit := sum_abs_le_three_mul_of_subset_sum_le (α := Fin 2) (u := fun _ => (1 : ℝ))
    (K := 1) (B := 1) (by decide) fun A _ => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.abs_cast, one_mul, le_refl]
  exact ⟨hodd, hpow, hbern, hrad, hsplit⟩

/-- Non-trivial `LinearHash` witness for `strongExtractor_seed_lower_bound`,
`isExtractor_isDisperser`, and `disperser_seed_lower_bound`, where both lower bounds exceed `1`
(`n = 100`, `m = 2`, `ε = 1 / 4 < 1 / 2`, `K = 16`). -/
example :
    (1 : ℝ) <
        Real.log ((Fintype.card (BitString 100) : ℝ) / 16) / (864 * (1 / 4 : ℝ) ^ 2) ∧
      Real.log ((Fintype.card (BitString 100) : ℝ) / 16) / (864 * (1 / 4 : ℝ) ^ 2) ≤
        Fintype.card (Fin 2 → BitString 100) ∧
      (1 : ℝ) <
        Real.log ((Fintype.card (BitString 100) : ℝ) / 16) / (32 * (1 / 4 : ℝ)) ∧
      Real.log ((Fintype.card (BitString 100) : ℝ) / 16) / (32 * (1 / 4 : ℝ)) ≤
        Fintype.card (Fin 2 → BitString 100) := by
  let ext : BitString 100 → (Fin 2 → BitString 100) → BitString 2 :=
    fun x rows => LinearHash.hash rows x
  have hext : IsStrongExtractor ext 4 (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      LinearHash.isStrongExtractor 100 2 (δ := 1 / 2) (by norm_num) (k := 4) (by
        rw [show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, Real.logb_self_eq_one (by norm_num)]
        norm_num)
  have hk : (4 : ℝ) ≤ Real.logb 2 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hKN : 2 * 16 ≤ Fintype.card (BitString 100) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  have hM : 2 ≤ Fintype.card (BitString 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  have hdisp : IsDisperser (fun x s => (s, ext x s)) 16 (1 / 4) :=
    isExtractor_isDisperser hext (by norm_num) hk
  have hεM : 1 ≤ (1 / 4 : ℝ) * Fintype.card ((Fin 2 → BitString 100) × BitString 2) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hDM : 2 * Fintype.card (Fin 2 → BitString 100) ≤
      Fintype.card ((Fin 2 → BitString 100) × BitString 2) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hlogN : Real.log ((Fintype.card (BitString 100) : ℝ) / 16) = 96 * Real.log 2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ 100 / 16 = (2 : ℝ) ^ (96 : ℕ) by norm_num, Real.log_pow]
    norm_num
  refine ⟨?_, strongExtractor_seed_lower_bound hext (by norm_num) hk hKN hM (by norm_num),
    ?_, disperser_seed_lower_bound hdisp hεM hDM (by norm_num)⟩ <;>
    · rw [hlogN]; linarith [Real.log_two_gt_d9]

/-- Non-trivial sharp `LinearHash` witness for `strongExtractor_entropy_loss_lower_bound` and
`strongExtractor_entropy_loss_log_lower_bound` (`n = 39`, `m = 18`, `k = 36`, `ε = 1 / 1024`,
so `262144 * K * ε² = K / 4 < K`). -/
example :
    (Fintype.card (BitString 18) : ℝ) ≤ 262144 * (2 ^ 36 : ℕ) * (1 / 1024 : ℝ) ^ 2 ∧
      Real.logb 2 (Fintype.card (BitString 18)) ≤
        36 - 2 * Real.logb 2 (1 / (1 / 1024 : ℝ)) + 19 := by
  have hext : IsStrongExtractor (fun (x : BitString 39) (rows : Fin 18 → BitString 39) =>
      LinearHash.hash rows x) 36 (1 / 1024) := by
    simpa only [show (1 / 512 : ℝ) / 2 = 1 / 1024 by norm_num] using
      LinearHash.isStrongExtractor 39 18 (δ := 1 / 512) (by norm_num) (k := 36) (by
        rw [show ((1 / 512 : ℝ)⁻¹) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num)
  have hk_log : (36 : ℝ) ≤ Real.logb 2 ((2 ^ 36 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hK4 : 4 * 2 ^ 36 ≤ Fintype.card (BitString 39) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  have hM : 2 ≤ Fintype.card (BitString 18) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  have h2k_hi : 8 * (2 : ℝ) ^ (36 : ℝ) ≤ Fintype.card (BitString 39) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  exact ⟨strongExtractor_entropy_loss_lower_bound hext (by norm_num) hk_log hK4 hM (by norm_num),
    strongExtractor_entropy_loss_log_lower_bound hext (by norm_num) h2k_hi hM (by norm_num)⟩

/-- Small-`K` (`K = 2, 4, 8`) non-vacuous `LinearHash` witnesses exercising the lifted `1 ≤ K`
(`0 ≤ k`) floor in `extractor_entropy_loss_lower_bound`, `extractor_entropy_loss_log_lower_bound`,
`strongExtractor_entropy_loss_lower_bound`, and `strongExtractor_entropy_loss_log_lower_bound`. -/
example :
    (Fintype.card (BitString 1) : ℝ) ≤ 262144 * (2 : ℕ) * (1 / 2 : ℝ) ^ 2 ∧
    Real.logb 2 (Fintype.card (BitString 1)) ≤ 1 - 2 * Real.logb 2 (1 / (1 / 2 : ℝ)) + 19 ∧
    (Fintype.card (BitString 2) : ℝ) ≤ 262144 * (4 : ℕ) * (1 / 2 : ℝ) ^ 2 ∧
    Real.logb 2 (Fintype.card (BitString 2)) ≤ 2 - 2 * Real.logb 2 (1 / (1 / 2 : ℝ)) + 19 ∧
    (Fintype.card ((Fin 1 → BitString 6) × BitString 1) : ℝ) ≤
      262144 * (8 : ℕ) * Fintype.card (Fin 1 → BitString 6) * (1 / 4 : ℝ) ^ 2 ∧
    Real.logb 2 (Fintype.card ((Fin 1 → BitString 6) × BitString 1)) ≤
      3 + Real.logb 2 (Fintype.card (Fin 1 → BitString 6)) - 2 * Real.logb 2 (1 / (1 / 4 : ℝ)) +
        19 ∧
    (Fintype.card (BitString 1) : ℝ) ≤ 262144 * (8 : ℕ) * (1 / 4 : ℝ) ^ 2 ∧
    Real.logb 2 (Fintype.card (BitString 1)) ≤ 3 - 2 * Real.logb 2 (1 / (1 / 4 : ℝ)) + 19 := by
  have hext2 : IsStrongExtractor (fun (x : BitString 4) (rows : Fin 1 → BitString 4) =>
      LinearHash.hash rows x) 1 (1 / 2) :=
    LinearHash.isStrongExtractor 4 1 (δ := 1) (by norm_num) (k := 1) (by simp)
  have hext4 : IsStrongExtractor (fun (x : BitString 5) (rows : Fin 2 → BitString 5) =>
      LinearHash.hash rows x) 2 (1 / 2) :=
    LinearHash.isStrongExtractor 5 2 (δ := 1) (by norm_num) (k := 2) (by simp)
  have hext8 : IsStrongExtractor (fun (x : BitString 6) (rows : Fin 1 → BitString 6) =>
      LinearHash.hash rows x) 3 (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      LinearHash.isStrongExtractor 6 1 (δ := 1 / 2) (by norm_num) (k := 3) (by
        rw [show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, Real.logb_self_eq_one (by norm_num)]
        norm_num)
  have hk2 : (1 : ℝ) ≤ Real.logb 2 ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hk4 : (2 : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hk8 : (3 : ℝ) ≤ Real.logb 2 ((8 : ℕ) : ℝ) := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hDM8 : 2 * Fintype.card (Fin 1 → BitString 6) ≤
      Fintype.card ((Fin 1 → BitString 6) × BitString 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  refine ⟨strongExtractor_entropy_loss_lower_bound hext2 (by norm_num) hk2 (by simp) (by simp)
      (by norm_num),
    strongExtractor_entropy_loss_log_lower_bound hext2 (by norm_num)
      (by norm_num [Fintype.card_fun]) (by simp) (by norm_num),
    strongExtractor_entropy_loss_lower_bound hext4 (by norm_num) hk4 (by simp) (by simp)
      (by norm_num),
    strongExtractor_entropy_loss_log_lower_bound hext4 (by norm_num)
      (by norm_num [Fintype.card_fun]) (by simp) (by norm_num),
    extractor_entropy_loss_lower_bound (ext := fun x s => (s, LinearHash.hash s x)) hext8
      (by norm_num) hk8 (by simp) hDM8 (by norm_num),
    extractor_entropy_loss_log_lower_bound (ext := fun x s => (s, LinearHash.hash s x)) hext8
      (by norm_num) (by norm_num [Fintype.card_fun]) hDM8 (by norm_num),
    strongExtractor_entropy_loss_lower_bound hext8 (by norm_num) hk8 (by simp) (by simp)
      (by norm_num),
    strongExtractor_entropy_loss_log_lower_bound hext8 (by norm_num)
      (by norm_num [Fintype.card_fun]) (by simp) (by norm_num)⟩

/-- Non-trivial `LinearHash` witnesses for `disperser_seed_lower_bound_high_error` at both
`ε = 1 / 2` (`n = 20, m = 2, K = 4`, LHS `= 9 > 1`) and `ε = 3 / 4 > 1 / 2`
(`n = 20, m = 3, K = 8`, LHS `= 17 / 3 > 1`). -/
example :
    (1 : ℝ) < Real.log ((Fintype.card (BitString 20) : ℝ) / 4) / Real.log (2 / (1 - 1 / 2)) ∧
    Real.log ((Fintype.card (BitString 20) : ℝ) / 4) / Real.log (2 / (1 - 1 / 2)) <
      Fintype.card (Fin 2 → BitString 20) ∧
    (1 : ℝ) < Real.log ((Fintype.card (BitString 20) : ℝ) / 8) / Real.log (2 / (1 - 3 / 4)) ∧
    Real.log ((Fintype.card (BitString 20) : ℝ) / 8) / Real.log (2 / (1 - 3 / 4)) <
      Fintype.card (Fin 3 → BitString 20) := by
  have hext_half : IsStrongExtractor (fun (x : BitString 20) (rows : Fin 2 → BitString 20) =>
      LinearHash.hash rows x) 2 (1 / 2) :=
    LinearHash.isStrongExtractor 20 2 (δ := 1) (by norm_num) (k := 2) (by simp)
  have hdisp_half : IsDisperser (fun (x : BitString 20) (s : Fin 2 → BitString 20) =>
      (s, LinearHash.hash s x)) 4 (1 / 2) :=
    isExtractor_isDisperser hext_half (by norm_num) (by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num)
  have hext_hi : IsStrongExtractor (fun (x : BitString 20) (rows : Fin 3 → BitString 20) =>
      LinearHash.hash rows x) 3 (3 / 4) :=
    (LinearHash.isStrongExtractor 20 3 (δ := 1) (by norm_num) (k := 3) (by simp)).mono
      le_rfl (by norm_num)
  have hdisp_hi : IsDisperser (fun (x : BitString 20) (s : Fin 3 → BitString 20) =>
      (s, LinearHash.hash s x)) 8 (3 / 4) :=
    isExtractor_isDisperser hext_hi (by norm_num) (by
      rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlb_half : (1 : ℝ) <
      Real.log ((Fintype.card (BitString 20) : ℝ) / 4) / Real.log (2 / (1 - 1 / 2)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ 20 / 4 = (2 : ℝ) ^ (18 : ℕ) by norm_num,
      show (2 : ℝ) / (1 - 1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow, one_lt_div (by positivity)]
    push_cast
    linarith
  have hlb_hi : (1 : ℝ) <
      Real.log ((Fintype.card (BitString 20) : ℝ) / 8) / Real.log (2 / (1 - 3 / 4)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ 20 / 8 = (2 : ℝ) ^ (17 : ℕ) by norm_num,
      show (2 : ℝ) / (1 - 3 / 4) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow, one_lt_div (by positivity)]
    push_cast
    linarith
  refine ⟨hlb_half,
    disperser_seed_lower_bound_high_error hdisp_half (by norm_num) (by norm_num) (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      norm_num),
    hlb_hi,
    disperser_seed_lower_bound_high_error hdisp_hi (by norm_num) (by norm_num) (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      norm_num)⟩

/-- Non-trivial `LinearHash` witness for `disperser_entropy_loss_lower_bound` (Theorem 1.5(b)):
`n = 210, m = 2, ε = 2⁻¹⁰⁰, K = 2²⁰⁰`, with exact boundary `4 * D = M` and LHS `> 1`. -/
example :
    (1 : ℝ) < Real.log (1 / (1 / (2 : ℝ) ^ 100)) / 64 ∧
    Real.log (1 / (1 / (2 : ℝ) ^ 100)) / 64 ≤
      (Fintype.card (Fin 2 → BitString 210) : ℝ) * (2 ^ 200 : ℕ) /
        Fintype.card ((Fin 2 → BitString 210) × BitString 2) := by
  have hext_el : IsStrongExtractor (fun (x : BitString 210) (rows : Fin 2 → BitString 210) =>
      LinearHash.hash rows x) 200 (1 / (2 : ℝ) ^ 100) := by
    have h := LinearHash.isStrongExtractor 210 2 (δ := 1 / (2 : ℝ) ^ 99) (by positivity)
      (k := 200) (by
        rw [show ((1 / (2 : ℝ) ^ 99)⁻¹) = (2 : ℝ) ^ (99 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num)
    exact h.mono le_rfl (by norm_num)
  have hdisp_el : IsDisperser (fun (x : BitString 210) (s : Fin 2 → BitString 210) =>
      (s, LinearHash.hash s x)) (2 ^ 200) (1 / (2 : ℝ) ^ 100) :=
    isExtractor_isDisperser hext_el (by norm_num) (by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num)
  have hlb_el : (1 : ℝ) < Real.log (1 / (1 / (2 : ℝ) ^ 100)) / 64 := by
    rw [one_div_one_div, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  refine ⟨hlb_el,
    disperser_entropy_loss_lower_bound hdisp_el (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num) (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num)⟩

end CslibFrontierTests.Probability.Extractor.RTBoundsBasic
