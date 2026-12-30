/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Probability.LocalitySensitiveHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.BooleanAnalysis.SmallSetExpansion
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Multi-bucket noise-stability inequalities for locality-sensitive hashing

This module develops the Fourier-analytic and hypercontractive core for the O'Donnell–Wu–Zhou
[ODonnellWuZhou2014] and Motwani–Naor–Panigrahy [MotwaniNaorPanigrahy2007] lower bounds on
locality-sensitive hashing over the Boolean hypercube `ι → Bool`:

1. **Correlated collision probabilities (`correlatedCollisionProb`, `avgCorrelatedCollisionProb`):**
   For a deterministic hash `h : (ι → Bool) → Y`, `correlatedCollisionProb ρ h` is the collision
   probability of `h` on a `ρ`-correlated random pair `(x, x + z)`, where `x` is uniform on
   `ι → Bool` and `z` flips each bit independently with probability `(1 - ρ) / 2`. It equals the
   sum of the noise stabilities `∑ b ∈ image h, Stab_ρ[1_{h = b}]`
   (`correlatedCollisionProb_eq_sum_noiseStability`), hence
   `∑ b ∈ image h, ∑ S, ρ ^ #S * (1_{h = b})^(S) ^ 2` (`correlatedCollisionProb_eq_sum_fourier`),
   with total Fourier weight `1` by Parseval (`correlatedCollisionProb_one`). For a randomized
   keyed family `(seed, hash)` over an arbitrary (possibly infinite) seed space `κ`,
   `avgCorrelatedCollisionProb seed hash ρ` equals the `seed`-weighted `tsum` of
   `correlatedCollisionProb ρ (hash k)` (`avgCorrelatedCollisionProb_eq_tsum`).
2. **Log-convexity of multi-bucket noise stability (`correlatedCollisionProb_le_rpow`,
   `avgCorrelatedCollisionProb_le_rpow`):**
   For `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, writing `θ = log ρ₁ / log ρ₂ ∈ [0, 1]` so `ρ₁ = ρ₂ ^ θ`,
   concavity of `t ↦ t ^ θ` on `[0, ∞)` applied to both the Fourier weights and the seed
   distribution yields
   `avgCorrelatedCollisionProb seed hash ρ₁ ≤ (avgCorrelatedCollisionProb seed hash ρ₂) ^ θ`
   [ODonnellWuZhou2014].
3. **Hypercontractive bound at `ρ₂ = 0` (`correlatedCollisionProb_le_zero_rpow`,
   `avgCorrelatedCollisionProb_le_zero_rpow`):**
   Applying `(1 + ρ, 2)`-hypercontractivity (`Cslib.BitString.noiseStability_indicator_le`) to each
   bucket indicator `1_{h = b}` gives `Stab_ρ[1_{h = b}] ≤ μ_b ^ (2 / (1 + ρ))`, and concavity of
   `t ↦ t ^ θ` yields
   `avgCorrelatedCollisionProb seed hash ρ ≤ (avgCorrelatedCollisionProb seed hash 0) ^ θ`
   with `θ = (1 - ρ) / (1 + ρ)` for all `0 ≤ ρ ≤ 1` [MotwaniNaorPanigrahy2007]
   [ODonnellWuZhou2014].

## Main definitions

* `Cslib.Probability.correlatedCollisionProb`: collision probability of a deterministic hash on a
  `ρ`-correlated pair in `ι → Bool`.
* `Cslib.Probability.avgCorrelatedCollisionProb`: average collision probability of a keyed hash
  family on a `ρ`-correlated pair in `ι → Bool`.

## Main results

* `Cslib.Probability.correlatedCollisionProb_eq_sum_noiseStability`,
  `Cslib.Probability.correlatedCollisionProb_eq_sum_fourier`,
  `Cslib.Probability.correlatedCollisionProb_one`,
  `Cslib.Probability.correlatedCollisionProb_zero`: bucket and Fourier formulas.
* `Cslib.Probability.avgCorrelatedCollisionProb_eq_tsum`: exact expectation decomposition over any
  seed `PMF`.
* `Cslib.Probability.correlatedCollisionProb_le_rpow`,
  `Cslib.Probability.avgCorrelatedCollisionProb_le_rpow`: log-convexity of multi-bucket noise
  stability [ODonnellWuZhou2014].
* `Cslib.Probability.correlatedCollisionProb_le_zero_rpow`,
  `Cslib.Probability.avgCorrelatedCollisionProb_le_zero_rpow`: hypercontractive collision bound at
  `ρ₂ = 0` [MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014].

## References

* [R. O'Donnell, Y. Wu, and Y. Zhou, *Optimal Lower Bounds for Locality-Sensitive Hashing (Except
  When q is Tiny)*][ODonnellWuZhou2014]
* [R. Motwani, A. Naor, and R. Panigrahy, *Lower Bounds on Locality Sensitive
  Hashing*][MotwaniNaorPanigrahy2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Probability

open Finset Real Cslib.BitString
open scoped BigOperators

/-! ### Section 1: Tangent-line Jensen inequality for `PMF`-weighted `tsum` -/

/-- Tangent-line upper bound for `t ↦ t ^ θ` (`0 ≤ θ ≤ 1`) at any base point `a > 0`:
`t ^ θ ≤ (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * t` for all `t ≥ 0`. -/
private theorem rpow_le_tangent {θ a t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ θ ≤ (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * t := by
  have ham := Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
    (div_nonneg ht ha.le) zero_le_one (add_sub_cancel θ 1)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_pos_of_pos ha θ).le
  rwa [Real.div_rpow ht ha.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha θ).ne',
    mul_add, add_comm, mul_comm (a ^ θ) (1 - θ), mul_left_comm, mul_div_assoc',
    mul_div_right_comm, ← Real.rpow_sub_one ha.ne', ← mul_assoc] at hmul

/-- `PMF`-weighted `tsum` Jensen inequality for `t ↦ t ^ θ` (`0 ≤ θ ≤ 1`) over any bounded
nonnegative function `f : κ → ℝ` (`0 ≤ f k ≤ 1`). -/
private theorem tsum_pmf_mul_rpow_le_rpow_tsum {κ : Type*} (seed : PMF κ) {f : κ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) :
    ∑' k, (seed k).toReal * (f k) ^ θ ≤ (∑' k, (seed k).toReal * f k) ^ θ := by
  have hsum_f : Summable fun k => (seed k).toReal * f k :=
    PMF.summable_toReal_mul_of_abs_le seed f (C := 1) fun k _ =>
      (abs_of_nonneg (hf0 k)).trans_le (hf1 k)
  have hsum_fθ : Summable fun k => (seed k).toReal * (f k) ^ θ :=
    PMF.summable_toReal_mul_of_abs_le seed (fun k => (f k) ^ θ) (C := 1) fun k _ =>
      (abs_of_nonneg (Real.rpow_nonneg (hf0 k) θ)).trans_le (Real.rpow_le_one (hf0 k) (hf1 k) hθ0)
  set a : ℝ := ∑' k, (seed k).toReal * f k
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp only [Real.rpow_zero, mul_one, PMF.tsum_toReal, le_rfl]
  rcases (PMF.tsum_toReal_mul_nonneg seed fun k _ => hf0 k).eq_or_lt with ha_eq | ha_pos
  · have hzero (k : κ) : (seed k).toReal * (f k) ^ θ = 0 := by
      have hkf : (seed k).toReal * f k = 0 :=
        le_antisymm
          ((hsum_f.le_tsum k fun j _ => mul_nonneg ENNReal.toReal_nonneg (hf0 j)).trans_eq
            ha_eq.symm)
          (mul_nonneg ENNReal.toReal_nonneg (hf0 k))
      rcases mul_eq_zero.mp hkf with hs | hf
      · rw [hs, zero_mul]
      · rw [hf, Real.zero_rpow hθ_pos.ne', mul_zero]
    rw [tsum_congr hzero, tsum_zero]
    exact Real.rpow_nonneg (le_of_eq ha_eq) θ
  · calc ∑' k, (seed k).toReal * (f k) ^ θ
        ≤ (1 - θ) * a ^ θ + θ * a ^ (θ - 1) * a :=
          PMF.tsum_toReal_mul_le_affine_of_support seed hsum_fθ hsum_f fun k _ =>
            rpow_le_tangent hθ0 hθ1 ha_pos (hf0 k)
      _ = a ^ θ := by
          rw [mul_assoc, Real.rpow_sub_one ha_pos.ne', div_mul_cancel₀ _ ha_pos.ne',
            ← add_mul, sub_add_cancel, one_mul]

/-! ### Section 2: Correlated collision probabilities and Fourier decomposition -/

/-- The collision probability of a deterministic hash `h : (ι → Bool) → Y` on a `ρ`-correlated
random pair `(x, x + z)` over `ι → Bool` (`x` uniform, each bit of `z` flipped independently with
probability `(1 - ρ) / 2`). -/
@[expose] noncomputable def correlatedCollisionProb {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) : ℝ :=
  𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun z => if h x = h (x + z) then 1 else 0

/-- The average collision probability of a keyed hash family `(seed, hash)` on a `ρ`-correlated
random pair `(x, x + z)` over `ι → Bool`. -/
@[expose] noncomputable def avgCorrelatedCollisionProb {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y) (ρ : ℝ) : ℝ :=
  𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun z => collisionProb seed hash x (x + z)

/-- Bucket-indicator decomposition: `correlatedCollisionProb ρ h` equals the sum of the noise
stabilities of the bucket indicators `1_{h = b}` over all `b ∈ image h`. -/
theorem correlatedCollisionProb_eq_sum_noiseStability {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h =
      ∑ b ∈ Finset.univ.image h, noiseStability ρ fun x => if h x = b then 1 else 0 := by
  have hpoint (x z : ι → Bool) :
      (if h x = h (x + z) then (1 : ℝ) else 0) =
        ∑ b ∈ Finset.univ.image h,
          (if h x = b then (1 : ℝ) else 0) * (if h (x + z) = b then 1 else 0) := by
    rw [Finset.sum_eq_single (h x) (fun _ _ hb => by rw [ite_eq_right hb.symm, zero_mul])
      (fun hnot => (hnot (Finset.mem_image_of_mem h (Finset.mem_univ x))).elim)]
    simp only [↓reduceIte, one_mul, eq_comm]
  simp only [correlatedCollisionProb, noiseStability, noiseOp]
  simp_rw [hpoint, bernoulliAverage_sum, ← bernoulliAverage_const_mul, expect_sum_comm]

/-- Fourier-weight formula: `correlatedCollisionProb ρ h` is the `ρ ^ #S`-weighted sum of squared
Fourier coefficients across all buckets `b ∈ image h`. -/
theorem correlatedCollisionProb_eq_sum_fourier {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (ρ : ℝ) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h =
      ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
        ρ ^ #S * fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_congr rfl fun b _ => noiseStability_eq_sum ρ _

/-- At `ρ = 1`, `correlatedCollisionProb 1 h = 1`. -/
theorem correlatedCollisionProb_one {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    (h : (ι → Bool) → Y) : correlatedCollisionProb 1 h = 1 := by
  simp only [correlatedCollisionProb, sub_self, zero_div, bernoulliAverage_zero,
    show ∀ x : ι → Bool, x + (fun _ => false) = x from add_zero, ↓reduceIte, Fintype.expect_const]

/-- At `ρ = 0`, `correlatedCollisionProb 0 h` is the sum of squared bucket measures. -/
theorem correlatedCollisionProb_zero {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    (h : (ι → Bool) → Y) :
    correlatedCollisionProb 0 h =
      ∑ b ∈ Finset.univ.image h, (𝔼 x : ι → Bool, if h x = b then (1 : ℝ) else 0) ^ 2 := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_congr rfl fun b _ => noiseStability_zero _

/-- Total squared Fourier mass across all buckets equals `1` (Parseval). -/
private theorem sum_bucket_fourier_sq_eq_one {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (h : (ι → Bool) → Y) :
    ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
      fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 = 1 := by
  simpa only [one_pow, one_mul] using
    (correlatedCollisionProb_eq_sum_fourier 1 h).symm.trans (correlatedCollisionProb_one h)

/-- For `0 ≤ ρ`, `0 ≤ correlatedCollisionProb ρ h`. -/
theorem correlatedCollisionProb_nonneg {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (ι → Bool) → Y) :
    0 ≤ correlatedCollisionProb ρ h := by
  rw [correlatedCollisionProb_eq_sum_noiseStability]
  exact Finset.sum_nonneg fun b _ => noiseStability_nonneg hρ _

/-- For `|ρ| ≤ 1`, `correlatedCollisionProb ρ h ≤ 1`. -/
theorem correlatedCollisionProb_le_one {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h ≤ 1 := by
  calc correlatedCollisionProb ρ h
      = ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
          ρ ^ #S * fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 :=
        correlatedCollisionProb_eq_sum_fourier ρ h
    _ ≤ ∑ b ∈ Finset.univ.image h, ∑ S : Finset ι,
          fourierCoeff (fun x => if h x = b then 1 else 0) S ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ =>
          mul_le_of_le_one_left (sq_nonneg _)
            ((le_abs_self _).trans (abs_pow ρ #S ▸ pow_le_one₀ (abs_nonneg ρ) hρ))
    _ = 1 := sum_bucket_fourier_sq_eq_one h

/-- `avgCorrelatedCollisionProb` equals the `seed`-weighted `tsum` of `correlatedCollisionProb`. -/
theorem avgCorrelatedCollisionProb_eq_tsum {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] (seed : PMF κ) (hash : κ → (ι → Bool) → Y) (ρ : ℝ) :
    avgCorrelatedCollisionProb seed hash ρ =
      ∑' k, (seed k).toReal * correlatedCollisionProb ρ (hash k) := by
  have hcol (x y : ι → Bool) :
      collisionProb seed hash x y =
        ∑' k, (seed k).toReal * (if hash k x = hash k y then (1 : ℝ) else 0) := by
    rw [collisionProb, PMF.toOuterMeasure_apply,
      ENNReal.tsum_toReal_eq fun k => ne_top_of_le_ne_top (seed.apply_ne_top k)
        (Set.indicator_apply_le fun _ => le_rfl)]
    refine tsum_congr fun k => ?_
    by_cases hxy : hash k x = hash k y
    · rw [Set.indicator_of_mem hxy, ite_eq_left hxy, mul_one]
    · rw [Set.indicator_of_notMem hxy, ite_eq_right hxy, mul_zero, ENNReal.toReal_zero]
  have hsum_ind (x y : ι → Bool) :
      Summable fun k => (seed k).toReal * (if hash k x = hash k y then (1 : ℝ) else 0) :=
    PMF.summable_toReal_mul_of_abs_le seed _ (C := 1) fun k _ => by
      split_ifs <;> simp only [abs_one, abs_zero, le_rfl, zero_le_one]
  simp only [avgCorrelatedCollisionProb, correlatedCollisionProb, Finset.expect_eq_sum_div_card,
    bernoulliAverage, hcol, ← tsum_mul_left]
  rw [Finset.sum_congr rfl fun x _ =>
      (Summable.tsum_finsetSum fun z _ => (hsum_ind x (x + z)).mul_left _).symm,
    ← Summable.tsum_finsetSum fun x _ => summable_sum fun z _ => (hsum_ind x (x + z)).mul_left _,
    ← tsum_div_const]
  refine tsum_congr fun k => ?_
  simp_rw [mul_left_comm (bernoulliWeight _ _) (seed k).toReal, ← Finset.mul_sum, mul_div_assoc]

/-! ### Section 3: O'Donnell–Wu–Zhou log-convexity of multi-bucket noise stability -/

/-- For `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, the ratio `log ρ₁ / log ρ₂` lies in `[0, 1]`. -/
private theorem log_div_log_mem_Icc {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1)
    (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    0 ≤ Real.log ρ₁ / Real.log ρ₂ ∧ Real.log ρ₁ / Real.log ρ₂ ≤ 1 := by
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ₂_pos hρ₁₂
  have hlog2_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂_pos hρ₂_lt
  have hlog1_nonpos : Real.log ρ₁ ≤ 0 := Real.log_nonpos hρ₁_pos.le hρ₁_le
  exact ⟨div_nonneg_of_nonpos hlog1_nonpos hlog2_neg.le,
    (div_le_one_of_neg hlog2_neg).mpr (Real.log_le_log hρ₂_pos hρ₁₂)⟩

/-- **Log-convexity of multi-bucket noise stability (deterministic hash)** [ODonnellWuZhou2014]:
for `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, writing `θ = log ρ₁ / log ρ₂ ∈ [0, 1]`,
`correlatedCollisionProb ρ₁ h ≤ (correlatedCollisionProb ρ₂ h) ^ θ`. -/
theorem correlatedCollisionProb_le_rpow {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1)
    (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ₁ h ≤
      (correlatedCollisionProb ρ₂ h) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  obtain ⟨hθ0, hθ1⟩ := log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  have hρ_eq : ρ₂ ^ (Real.log ρ₁ / Real.log ρ₂) = ρ₁ := by
    rw [Real.rpow_def_of_pos hρ₂_pos, mul_div_cancel₀ _ (Real.log_neg hρ₂_pos hρ₂_lt).ne,
      Real.exp_log (lt_of_lt_of_le hρ₂_pos hρ₁₂)]
  have hpow_eq (n : ℕ) : (ρ₂ ^ n) ^ (Real.log ρ₁ / Real.log ρ₂) = ρ₁ ^ n := by
    rw [← Real.rpow_natCast ρ₂ n, ← Real.rpow_mul hρ₂_pos.le,
      mul_comm (n : ℝ) (Real.log ρ₁ / Real.log ρ₂), Real.rpow_mul hρ₂_pos.le, Real.rpow_natCast,
      hρ_eq]
  have hle := (Real.concaveOn_rpow hθ0 hθ1).le_map_sum
    (t := (Finset.univ.image h) ×ˢ (Finset.univ : Finset (Finset ι)))
    (w := fun q => fourierCoeff (fun x => if h x = q.1 then 1 else 0) q.2 ^ 2)
    (p := fun q => ρ₂ ^ #q.2)
    (fun _ _ => sq_nonneg _)
    ((Finset.sum_product _ _ _).trans (sum_bucket_fourier_sq_eq_one h))
    (fun _ _ => pow_nonneg hρ₂_pos.le _)
  simpa only [smul_eq_mul, Finset.sum_product, mul_comm (fourierCoeff _ _ ^ 2), hpow_eq,
    ← correlatedCollisionProb_eq_sum_fourier] using hle

/-- Lift a deterministic `correlatedCollisionProb ρ₁ h ≤ (correlatedCollisionProb ρ₂ h) ^ θ` bound
to any randomized keyed hash family `(seed, hash)` via `tsum_pmf_mul_rpow_le_rpow_tsum`. -/
private theorem avgCorrelatedCollisionProb_le_rpow_of_pointwise {κ ι Y : Type*}
    [Fintype ι] [DecidableEq ι] (seed : PMF κ) (hash : κ → (ι → Bool) → Y)
    {ρ₁ ρ₂ θ : ℝ} (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpt : ∀ [DecidableEq Y] (k : κ),
      correlatedCollisionProb ρ₁ (hash k) ≤ (correlatedCollisionProb ρ₂ (hash k)) ^ θ) :
    avgCorrelatedCollisionProb seed hash ρ₁ ≤
      (avgCorrelatedCollisionProb seed hash ρ₂) ^ θ := by
  classical
  rw [avgCorrelatedCollisionProb_eq_tsum seed hash ρ₁,
    avgCorrelatedCollisionProb_eq_tsum seed hash ρ₂]
  have hf0 (k : κ) : 0 ≤ correlatedCollisionProb ρ₂ (hash k) :=
    correlatedCollisionProb_nonneg hρ₂0 (hash k)
  have hf1 (k : κ) : correlatedCollisionProb ρ₂ (hash k) ≤ 1 :=
    correlatedCollisionProb_le_one ((abs_of_nonneg hρ₂0).trans_le hρ₂1) (hash k)
  have hsum1 : Summable fun k => (seed k).toReal * correlatedCollisionProb ρ₁ (hash k) :=
    PMF.summable_toReal_mul_of_abs_le seed _ (C := 1) fun k _ =>
      (abs_of_nonneg (correlatedCollisionProb_nonneg hρ₁0 _)).trans_le
        (correlatedCollisionProb_le_one ((abs_of_nonneg hρ₁0).trans_le hρ₁1) _)
  have hsum2 : Summable fun k => (seed k).toReal * (correlatedCollisionProb ρ₂ (hash k)) ^ θ :=
    PMF.summable_toReal_mul_of_abs_le seed _ (C := 1) fun k _ =>
      (abs_of_nonneg (Real.rpow_nonneg (hf0 k) θ)).trans_le (Real.rpow_le_one (hf0 k) (hf1 k) hθ0)
  exact (PMF.tsum_toReal_mul_mono_support seed hsum1 hsum2 fun k _ => hpt k).trans
    (tsum_pmf_mul_rpow_le_rpow_tsum seed hθ0 hθ1 hf0 hf1)

/-- **Log-convexity of multi-bucket noise stability (randomized keyed hash family)**
[ODonnellWuZhou2014]: for any seed distribution `seed : PMF κ`, any hash family
`hash : κ → (ι → Bool) → Y`, and `0 < ρ₂ < 1`, `ρ₂ ≤ ρ₁ ≤ 1`,
`avgCorrelatedCollisionProb seed hash ρ₁ ≤`
`(avgCorrelatedCollisionProb seed hash ρ₂) ^ (log ρ₁ / log ρ₂)`. -/
theorem avgCorrelatedCollisionProb_le_rpow {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y)
    {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    avgCorrelatedCollisionProb seed hash ρ₁ ≤
      (avgCorrelatedCollisionProb seed hash ρ₂) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  obtain ⟨hθ0, hθ1⟩ := log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  exact avgCorrelatedCollisionProb_le_rpow_of_pointwise seed hash
    (lt_of_lt_of_le hρ₂_pos hρ₁₂).le hρ₁_le hρ₂_pos.le hρ₂_lt.le hθ0 hθ1 fun k =>
      correlatedCollisionProb_le_rpow hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le (hash k)

/-! ### Section 4: Hypercontractive bound at `ρ₂ = 0` -/

/-- For `0 ≤ ρ ≤ 1`, the hypercontractive exponent `(1 - ρ) / (1 + ρ)` lies in `[0, 1]`. -/
private theorem one_sub_div_one_add_mem_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ (1 - ρ) / (1 + ρ) ∧ (1 - ρ) / (1 + ρ) ≤ 1 :=
  have h1ρ : 0 < 1 + ρ := add_pos_of_pos_of_nonneg zero_lt_one hρ0
  ⟨div_nonneg (sub_nonneg.mpr hρ1) h1ρ.le,
    (div_le_one h1ρ).mpr ((sub_le_self 1 hρ0).trans (le_add_of_nonneg_right hρ0))⟩

/-- **Hypercontractive multi-bucket collision bound at `ρ₂ = 0` (deterministic hash)**
[MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014]: for `0 ≤ ρ ≤ 1`,
`correlatedCollisionProb ρ h ≤ (correlatedCollisionProb 0 h) ^ ((1 - ρ) / (1 + ρ))`. -/
theorem correlatedCollisionProb_le_zero_rpow {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : (ι → Bool) → Y) :
    correlatedCollisionProb ρ h ≤ (correlatedCollisionProb 0 h) ^ ((1 - ρ) / (1 + ρ)) := by
  set θ : ℝ := (1 - ρ) / (1 + ρ)
  obtain ⟨hθ0, hθ1⟩ := one_sub_div_one_add_mem_Icc hρ0 hρ1
  have hexp : 2 / (1 + ρ) = 1 + θ := by
    rw [one_add_div (add_pos_of_pos_of_nonneg zero_lt_one hρ0).ne', ← add_sub_assoc,
      add_right_comm, add_sub_cancel_right, one_add_one_eq_two]
  let R : Finset Y := Finset.univ.image h
  let μ : Y → ℝ := fun b => 𝔼 x : ι → Bool, if h x = b then (1 : ℝ) else 0
  have hμ_nn (b : Y) : 0 ≤ μ b :=
    Finset.expect_nonneg fun x _ => by split_ifs <;> simp only [zero_le_one, le_rfl]
  have hμ_sum : ∑ b ∈ R, μ b = 1 := by
    rw [← expect_sum_comm]
    refine (Finset.expect_congr rfl fun x _ => ?_).trans (Fintype.expect_const _)
    rw [Finset.sum_eq_single (h x) (fun _ _ hb => ite_eq_right hb.symm)
      (fun hnot => (hnot (Finset.mem_image_of_mem h (Finset.mem_univ x))).elim), ite_eq_left rfl]
  have hbucket (b : Y) :
      noiseStability ρ (fun x => if h x = b then 1 else 0) ≤ μ b * (μ b) ^ θ := by
    have hA : {x | h x = b}.indicator (1 : (ι → Bool) → ℝ) = fun x => if h x = b then 1 else 0 :=
      funext fun x => Set.indicator_apply ..
    refine (hA ▸ noiseStability_indicator_le hρ0 hρ1 {x | h x = b}).trans_eq ?_
    rw [hexp, Real.rpow_add_of_nonneg (hμ_nn b) zero_le_one hθ0, Real.rpow_one]
  calc correlatedCollisionProb ρ h
      = ∑ b ∈ R, noiseStability ρ (fun x => if h x = b then 1 else 0) :=
        correlatedCollisionProb_eq_sum_noiseStability ρ h
    _ ≤ ∑ b ∈ R, μ b * (μ b) ^ θ := Finset.sum_le_sum fun b _ => hbucket b
    _ ≤ (∑ b ∈ R, μ b * μ b) ^ θ := by
        simpa only [smul_eq_mul] using
          (Real.concaveOn_rpow hθ0 hθ1).le_map_sum (fun b _ => hμ_nn b) hμ_sum (fun b _ => hμ_nn b)
    _ = (correlatedCollisionProb 0 h) ^ θ := by
        simp only [correlatedCollisionProb_zero, sq, R, μ]

/-- **Hypercontractive multi-bucket collision bound at `ρ₂ = 0` (randomized keyed hash family)**
[MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014]: for any seed distribution `seed : PMF κ`, any
hash family `hash : κ → (ι → Bool) → Y`, and `0 ≤ ρ ≤ 1`,
`avgCorrelatedCollisionProb seed hash ρ ≤`
`(avgCorrelatedCollisionProb seed hash 0) ^ ((1 - ρ) / (1 + ρ))`. -/
theorem avgCorrelatedCollisionProb_le_zero_rpow {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    avgCorrelatedCollisionProb seed hash ρ ≤
      (avgCorrelatedCollisionProb seed hash 0) ^ ((1 - ρ) / (1 + ρ)) := by
  obtain ⟨hθ0, hθ1⟩ := one_sub_div_one_add_mem_Icc hρ0 hρ1
  exact avgCorrelatedCollisionProb_le_rpow_of_pointwise seed hash hρ0 hρ1 le_rfl zero_le_one
    hθ0 hθ1 fun k => correlatedCollisionProb_le_zero_rpow hρ0 hρ1 (hash k)

end Cslib.Probability
