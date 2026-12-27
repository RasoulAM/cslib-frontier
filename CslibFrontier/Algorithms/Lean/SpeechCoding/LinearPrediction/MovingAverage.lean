/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.InfiniteMemory

/-!
# Prediction of a moving average of order one

The sequence `e n + b • e (n - 1)`, for white noise `e` with mean square one, has a closed formula
for its optimal predictor with every memory `m`: the coefficient at lag `k` of the prediction
error filter is `(-b) ^ k * s (m - k) / s m` with `s m = 1 + b ^ 2 + ⋯ + b ^ (2 * m)`, and the
mean squared error is `s (m + 1) / s m`.

The errors tend to `max 1 (b ^ 2)`. For `|b| ≤ 1` this is the mean square of the noise. For `1 <
|b|` the filter `1 + b z⁻¹` is not a minimum delay filter, the noise is not the innovation of the
sequence, and the best prediction from the infinite past has the larger error `b ^ 2`.

## Main definitions

* `Cslib.LinearPrediction.movingAverageAutocorrelation`: the autocorrelation of the sequence.

## Main results

* `Cslib.LinearPrediction.levinson_movingAverage`: the predictors and their errors.
* `Cslib.LinearPrediction.tendsto_error_levinson_movingAverage`: the limit of the errors.
* `Cslib.LinearPrediction.norm_innovation_movingAverage_sq`: the error for the infinite past.
* `Cslib.LinearPrediction.innovation_movingAverage_ne`: for `1 < |b|` the noise is not the
  innovation.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992],
  Problem 4.12, pp. 127-128, with `b = 3`.
-/

public section

open Filter Finset Polynomial Topology
open scoped InnerProductSpace

namespace Cslib.LinearPrediction

/-- The autocorrelation of `e n + b • e (n - 1)` for white noise `e` with mean square one. -/
@[expose] def movingAverageAutocorrelation (b : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 + b ^ 2 else if k = 1 ∨ k = -1 then b else 0

/-- The sum `1 + b ^ 2 + ⋯ + b ^ (2 * (n - 1))`. -/
local notation:max "geom(" b ", " n ")" => ∑ i ∈ range n, (b ^ 2) ^ i

/-- The step of the recursion for the coefficient at the lag `k + 1`, from the memory `k + i`. -/
private theorem coeff_step (b : ℝ) (k i : ℕ) :
    (-b) ^ (k + 1) * geom(b, i) / geom(b, k + i + 1) + (-b) ^ (k + i + 1) / geom(b, k + i + 2) *
      ((-b) ^ i * geom(b, k + 1) / geom(b, k + i + 1)) =
      (-b) ^ (k + 1) * geom(b, i + 1) / geom(b, k + i + 2) := by
  have h₁ := (geom_sum_pos (sq_nonneg b) (Nat.succ_ne_zero (k + i))).ne'
  have h₂ := (geom_sum_pos (sq_nonneg b) (Nat.succ_ne_zero (k + i + 1))).ne'
  have h₇ : (-b) ^ (k + i + 1) * (-b) ^ i = (-b) ^ (k + 1) * (b ^ 2) ^ i := by
    rw [← neg_sq b, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h₈ : geom(b, k + i + 1) = geom(b, k + 1) + (b ^ 2) ^ (k + 1) * geom(b, i) := by
    rw [show k + i + 1 = k + 1 + i by ring, sum_range_add, mul_sum]
    simp only [pow_add]
  have h₉ := sum_range_succ (fun i => (b ^ 2) ^ i) (k + i + 1)
  have h₀ := sum_range_succ (fun i => (b ^ 2) ^ i) i
  have hp : (b ^ 2) ^ i * (b ^ 2) ^ (k + 1) = (b ^ 2) ^ (k + i + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [div_mul_div_comm, ← mul_assoc, h₇, div_add_div _ _ h₁ (mul_ne_zero h₂ h₁),
    div_eq_div_iff (mul_ne_zero h₁ (mul_ne_zero h₂ h₁)) h₂]
  linear_combination (-b) ^ (k + 1) * geom(b, k + i + 1) * geom(b, k + i + 2) *
    (geom(b, i) * h₉ - geom(b, k + i + 1) * h₀ - (b ^ 2) ^ i * h₈ - geom(b, i) * hp)

/-- **The optimal predictors of a moving average of order one**, for every memory `m`. The sums are
over the first powers of `b ^ 2`; the last one is empty for `k > m`. -/
theorem levinson_movingAverage (b : ℝ) (m : ℕ) :
    (levinson (movingAverageAutocorrelation b) m).error =
      (∑ i ∈ range (m + 2), (b ^ 2) ^ i) / ∑ i ∈ range (m + 1), (b ^ 2) ^ i ∧
    ∀ k, (levinson (movingAverageAutocorrelation b) m).poly.coeff k =
      (-b) ^ k * (∑ i ∈ range (m + 1 - k), (b ^ 2) ^ i) / ∑ i ∈ range (m + 1), (b ^ 2) ^ i := by
  induction m with
  | zero =>
    refine ⟨by simp [levinson, movingAverageAutocorrelation, sum_range_succ], fun k => ?_⟩
    rcases k with - | k <;> simp [levinson, coeff_one]
  | succ m ih =>
    obtain ⟨he, hc⟩ := ih
    have h₁ := (geom_sum_pos (sq_nonneg b) (Nat.succ_ne_zero m)).ne'
    have h₂ := (geom_sum_pos (sq_nonneg b) (Nat.succ_ne_zero (m + 1))).ne'
    have hf : filter (movingAverageAutocorrelation b) (m + 1)
        (levinson (movingAverageAutocorrelation b) m).poly = -(-b) ^ (m + 1) / geom(b, m + 1) := by
      rw [filter_eq_sum_range _ _ (Nat.lt_succ_of_le (natDegree_levinson_le _ m)),
        sum_eq_single_of_mem m (self_mem_range_succ m) fun k hk hkm => ?_, hc]
      · simp [movingAverageAutocorrelation]; ring
      · have := mem_range.1 hk
        rw [movingAverageAutocorrelation, ite_eq_right (by omega), ite_eq_right (by omega),
          smul_zero]
    have hr : reflection (movingAverageAutocorrelation b) m =
        (-b) ^ (m + 1) / geom(b, m + 2) := by
      rw [reflection, Predictor.nextReflection, hf, he]
      field_simp
    constructor
    · rw [error_levinson_succ, hr, he]
      have h₃ := sum_range_succ (fun i => (b ^ 2) ^ i) (m + 1)
      have h₄ : geom(b, m + 3) = 1 + b ^ 2 * geom(b, m + 2) := by
        rw [geom_sum_succ, add_comm]
      have h₅ : geom(b, m + 2) = 1 + b ^ 2 * geom(b, m + 1) := by
        rw [geom_sum_succ, add_comm]
      have h₆ : ((-b) ^ (m + 1)) ^ 2 = (b ^ 2) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, neg_sq]
      change _ = geom(b, m + 3) / geom(b, m + 2)
      rw [div_pow, h₆, h₄]
      field_simp
      linear_combination geom(b, m + 2) * h₅ + h₃
    · intro k
      rw [poly_levinson_succ, coeff_add, coeff_C_mul, hr, coeff_reflect, hc, hc]
      change _ = (-b) ^ k * geom(b, m + 2 - k) / geom(b, m + 2)
      rcases k with - | k
      · rw [revAt_le (Nat.zero_le _)]
        have h0 : geom(b, 0) = 0 := by simp
        simp only [Nat.sub_zero, Nat.sub_self, h0]
        field_simp
        simp
      rcases le_or_gt k m with hk | hk
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [revAt_le (by omega), show k + i + 1 - (k + 1) = i by omega,
          show k + i + 1 - i = k + 1 by omega, show k + i + 2 - (k + 1) = i + 1 by omega]
        exact coeff_step b k i
      · rw [revAt_eq_self_of_lt (by omega), show m + 1 - (k + 1) = 0 by omega,
          show m + 2 - (k + 1) = 0 by omega]
        simp

/-- The errors tend to the larger one of `1` and `b ^ 2`. -/
theorem tendsto_error_levinson_movingAverage (b : ℝ) :
    Tendsto (fun m => (levinson (movingAverageAutocorrelation b) m).error) atTop
      (𝓝 (max 1 (b ^ 2))) := by
  have h (m : ℕ) : (levinson (movingAverageAutocorrelation b) m).error =
      b ^ 2 + (geom(b, m + 1))⁻¹ := by
    have h₁ := (geom_sum_pos (sq_nonneg b) (Nat.succ_ne_zero m)).ne'
    rw [(levinson_movingAverage b m).1, geom_sum_succ]
    field_simp
  simp only [h]
  rcases lt_or_ge (b ^ 2) 1 with hb | hb
  · have := ((hasSum_geometric_of_lt_one (sq_nonneg b) hb).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).inv₀ (inv_ne_zero (sub_pos.2 hb).ne')
    rw [max_eq_left hb.le]
    have := this.const_add (b ^ 2)
    rwa [inv_inv, add_sub_cancel] at this
  · rw [max_eq_right hb]
    have hg : Tendsto (fun m : ℕ => geom(b, m + 1)) atTop atTop :=
      tendsto_atTop_mono (fun m => by
        have h₁ := sum_le_sum fun i (_ : i ∈ range (m + 1)) => one_le_pow₀ (n := i) hb
        rw [sum_const, card_range, nsmul_one, Nat.cast_succ] at h₁
        exact (le_add_of_nonneg_right zero_le_one).trans h₁)
        tendsto_natCast_atTop_atTop
    simpa using hg.inv_tendsto_atTop.const_add (b ^ 2)

/-- A moving average of white noise has the autocorrelation `movingAverageAutocorrelation b`. -/
theorem hasAutocorrelation_movingAverage {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : ℤ → E} (he : HasAutocorrelation e (Pi.single 0 1)) (b : ℝ) :
    HasAutocorrelation (fun n => e n + b • e (n - 1)) (movingAverageAutocorrelation b) := by
  intro i j
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he _ _,
    Pi.single_apply, movingAverageAutocorrelation]
  split_ifs <;> first | omega | ring

/-- The mean squared error of the prediction of a moving average from its infinite past. -/
theorem norm_innovation_movingAverage_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : ℤ → E} (he : HasAutocorrelation e (Pi.single 0 1)) (b : ℝ) (n : ℤ)
    [(past ℝ (fun n => e n + b • e (n - 1)) n).HasOrthogonalProjection] :
    ‖innovation ℝ (fun n => e n + b • e (n - 1)) n‖ ^ 2 = max 1 (b ^ 2) :=
  tendsto_nhds_unique ((hasAutocorrelation_movingAverage he b).tendsto_error_levinson n)
    (tendsto_error_levinson_movingAverage b)

/-- For `1 < |b|` the white noise that defines a moving average is not its innovation. -/
theorem innovation_movingAverage_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ℤ → E} (he : HasAutocorrelation e (Pi.single 0 1)) {b : ℝ} (hb : 1 < |b|) (n : ℤ)
    [(past ℝ (fun n => e n + b • e (n - 1)) n).HasOrthogonalProjection] :
    innovation ℝ (fun n => e n + b • e (n - 1)) n ≠ e n := fun h => by
  have h₁ := norm_innovation_movingAverage_sq he b n
  have h₂ := he n n
  rw [real_inner_self_eq_norm_sq, sub_self, Pi.single_eq_same] at h₂
  rw [h, h₂] at h₁
  exact ((one_lt_sq_iff_one_lt_abs b).2 hb).not_ge (h₁ ▸ le_max_right _ _)

/-- The moving average of the source, with `b = 3`: the errors start with `10` and `91 / 10`, and
tend to `9`. -/
private example : (levinson (movingAverageAutocorrelation 3) 0).error = 10 ∧
    (levinson (movingAverageAutocorrelation 3) 1).error = 91 / 10 ∧
    Tendsto (fun m => (levinson (movingAverageAutocorrelation 3) m).error) atTop (𝓝 9) := by
  have h := tendsto_error_levinson_movingAverage 3
  rw [show max (1 : ℝ) (3 ^ 2) = 9 by norm_num] at h
  refine ⟨?_, ?_, h⟩ <;>
  · rw [(levinson_movingAverage 3 _).1]; norm_num [sum_range_succ]

end Cslib.LinearPrediction
