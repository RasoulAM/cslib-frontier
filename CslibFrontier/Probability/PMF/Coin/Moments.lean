/-
Copyright (c) 2026 Sam McGuire, Abdulrahman Diaa, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Abdulrahman Diaa, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moments and oscillation of Bernoulli coin indicators

Elementary centered-moment, oscillation, and product-sum identities for the `{0, 1}` indicator
`BitString.bitVal ℝ` under `Cslib.Probability.PMF.coin` and its independent product
`PMF.pi fun _ => PMF.coin p`.

## Main results

* `Cslib.Probability.PMF.sum_coin_mul_centeredBitVal`: a centered Bernoulli indicator has mean `0`.
* `Cslib.Probability.PMF.sum_coin_mul_centeredBitVal_sq`: its second moment is `p (1 - p)`.
* `Cslib.Probability.PMF.abs_centeredBitVal_sub_le_one`: its oscillation is at most `1`.
* `Cslib.Probability.PMF.sum_pi_coin_bitVal_mean`: mean of a weighted sum of i.i.d. coin
  indicators.
* `Cslib.Probability.PMF.sum_pi_coin_bitVal_var`: variance of a weighted sum of i.i.d. coin
  indicators.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators unitInterval

/-- A centered Bernoulli indicator has mean zero under `PMF.coin r`. -/
theorem sum_coin_mul_centeredBitVal (r : I) :
    ∑ b : Bool, (coin r b).toReal * (BitString.bitVal ℝ b - r) = 0 := by
  rw [Fintype.sum_bool]
  simp only [coin_apply_toReal, BitString.bitVal_true, BitString.bitVal_false, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- A centered Bernoulli indicator has second moment `r (1 - r)` under `PMF.coin r`. -/
theorem sum_coin_mul_centeredBitVal_sq (r : I) :
    ∑ b : Bool, (coin r b).toReal * (BitString.bitVal ℝ b - r) ^ 2 = (r : ℝ) * (1 - r) := by
  rw [Fintype.sum_bool]
  simp only [coin_apply_toReal, BitString.bitVal_true, BitString.bitVal_false, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- A centered Bernoulli indicator has oscillation at most one, independently of `r`. -/
theorem abs_centeredBitVal_sub_le_one (r : ℝ) (a b : Bool) :
    |(BitString.bitVal ℝ a - r) - (BitString.bitVal ℝ b - r)| ≤ 1 := by
  rw [sub_sub_sub_cancel_right]
  cases a <;> cases b <;> norm_num

/-- Mean of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
theorem sum_pi_coin_bitVal_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : I) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((pi fun _ : ι => coin q) x).toReal *
        (∑ i, w i * BitString.bitVal ℝ (x i)) =
      (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ => coin q) (fun i b => w i * BitString.bitVal ℝ b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [coin_apply_toReal, BitString.bitVal_true, BitString.bitVal_false, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- Variance of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
theorem sum_pi_coin_bitVal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : I) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((pi fun _ : ι => coin q) x).toReal *
        (∑ i, w i * (BitString.bitVal ℝ (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  rw [sum_pi_mul_sum_sq_of_mean_zero (fun _ => coin q)
      (fun i b => w i * (BitString.bitVal ℝ b - (q : ℝ))) fun i => by
        simp only [mul_left_comm _ (w i), ← Finset.mul_sum, sum_coin_mul_centeredBitVal, mul_zero],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, mul_left_comm _ (w i ^ 2), ← Finset.mul_sum, sum_coin_mul_centeredBitVal_sq]
  ring

end Cslib.Probability.PMF
