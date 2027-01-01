/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MutualInformation.Extended
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinsker statistical-distance and covariance bounds for mutual information

General finite-`PMF` Pinsker inequalities bounding the total variation distance, `L¹` deviation,
pointwise covariance `|P(a, b) - P(a) P(b)|`, and `L²` squared deviation of a joint distribution
from the product of its marginals in terms of mutual information `mutualInfo` in bits (`log₂`).

## Main results

* `Cslib.Probability.PMF.dist_prodMarginals_le_sqrt_mutualInfo`:
  `dist joint (P_X ⊗ P_Y) ≤ √(I(X; Y) / 2)`.
* `Cslib.Probability.PMF.sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo`:
  `∑ a, ∑ b, |P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`.
* `Cslib.Probability.PMF.abs_sub_mul_le_sqrt_two_mul_mutualInfo`:
  `|P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`.
* `Cslib.Probability.PMF.inv_two_mul_log_two_mul_sum_sq_le_mutualInfo`:
  `(1 / (2 ln 2)) ∑ a, ∑ b, (P(a, b) - P(a) P(b))² ≤ I(X; Y)` with exact constant `1 / (2 ln 2)`.

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Fact 4.3 (p. 9) and Appendix B Fact B.5 (p. 30).

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`Probability.MutualInformation`,
`Probability.Divergence`, `Probability.PMF.{ExactCoupling, Map}`), Brandon Weeks
(`Probability.Divergence`, `Probability.MutualInformation.Extended`,
`Probability.MutualInformation`), Edward Lockhart (`Probability.MutualInformation.KLBridge`),
Christian Reitwiessner (`Probability.PMF.ExactCoupling`), and Josh Liebow-Feeser
(`Probability.MutualInformation`), together with upstream `Cslib.Probability.StatisticalDistance`.
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.Probability Cslib.Probability.MutualInformation

variable {α β : Type*}

/-- Statistical distance between `joint` and the product of its marginals is at most
`√(I(X; Y) / 2)`, via `KLBridge.pinsker_bits` and `Extended.extendedMutualInfo_eq_ofReal`. -/
theorem dist_prodMarginals_le_sqrt_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) ≤
      Real.sqrt (mutualInfo joint / 2) := by
  have hmi : (extendedMutualInfo joint).toReal = mutualInfo joint := by
    rw [extendedMutualInfo_eq_ofReal, ENNReal.toReal_ofReal (mutualInfo_nonneg joint)]
  exact hmi ▸ pinsker_bits (support_subset_bind_map_prodMk joint)

/-- **Raghavendra–Tan Fact 4.3 / Fact B.5** (`L¹` form) [RaghavendraTan2012, pp. 9, 30]:
`∑ a, ∑ b, |P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`. -/
theorem sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    ∑ a : α, ∑ b : β,
        |(joint (a, b)).toReal -
          ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| ≤
      Real.sqrt (2 * mutualInfo joint) := by
  have hp := dist_prodMarginals_le_sqrt_mutualInfo joint
  rw [show ∑ a : α, ∑ b : β, |(joint (a, b)).toReal -
        ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| =
      2 * dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) by
      rw [dist_eq, Fintype.sum_prod_type, mul_div_cancel₀ _ two_ne_zero]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        rw [bind_map_prodMk_apply, ENNReal.toReal_mul],
    show Real.sqrt (2 * mutualInfo joint) = 2 * Real.sqrt (mutualInfo joint / 2) by
      rw [show (2 : ℝ) * Real.sqrt (mutualInfo joint / 2) =
          Real.sqrt (2 ^ 2) * Real.sqrt (mutualInfo joint / 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring]
  linarith

/-- Pointwise Pinsker covariance bound [RaghavendraTan2012, Fact 4.3, p. 9]:
`|P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`. -/
theorem abs_sub_mul_le_sqrt_two_mul_mutualInfo [Finite α] [Finite β] (joint : PMF (α × β))
    (a : α) (b : β) :
    |(joint (a, b)).toReal - ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| ≤
      Real.sqrt (2 * mutualInfo joint) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have h1 := single_le_sum (f := fun b' : β =>
    |(joint (a, b')).toReal - ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b').toReal|)
    (fun _ _ => abs_nonneg _) (mem_univ b)
  have h2 := single_le_sum (f := fun a' : α => ∑ b' : β,
    |(joint (a', b')).toReal - ((joint.map Prod.fst) a').toReal * ((joint.map Prod.snd) b').toReal|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
  exact (h1.trans h2).trans (sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo joint)

/-- **Raghavendra–Tan Fact 4.3 / Fact B.5** (`L²` form with the exact `1 / (2 ln 2)` constant,
correcting Appendix B's dropped factor of `1/2`) [RaghavendraTan2012, pp. 9, 30]:
`(1 / (2 ln 2)) ∑_{a, b} (P(a, b) - P(a) P(b))² ≤ I(X; Y)`. -/
theorem inv_two_mul_log_two_mul_sum_sq_le_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    (1 / (2 * Real.log 2)) * ∑ a : α, ∑ b : β,
        ((joint (a, b)).toReal -
          ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal) ^ 2 ≤
      mutualInfo joint := by
  let prod := indepCoupling (joint.map Prod.fst) (joint.map Prod.snd)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hkl : 2 * dist joint prod ^ 2 ≤ Real.log 2 * mutualInfo joint := by
    refine (two_mul_dist_sq_le_sum_mul_log_div (support_subset_bind_map_prodMk joint)).trans_eq ?_
    rw [← ENNReal.toReal_ofReal (mutualInfo_nonneg joint), ← extendedMutualInfo_eq_ofReal,
      extendedMutualInfo, indepCoupling,
      toReal_klDivBits_eq_sum (support_subset_bind_map_prodMk joint), mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Real.logb, mul_div_assoc', mul_div_cancel₀ _ hlog.ne']
  have hl2 : ∑ p : α × β, ((joint p).toReal - (prod p).toReal) ^ 2 ≤
      (2 * dist joint prod) ^ 2 := by
    rw [dist_eq, mul_div_cancel₀ _ two_ne_zero]
    refine (sum_le_sum fun p _ => ?_).trans_eq (by rw [← sum_mul, sq])
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun q : α × β => |(joint q).toReal - (prod q).toReal|)
      (fun _ _ => abs_nonneg _) (mem_univ p)) (abs_nonneg _)
  rw [show ∑ a, ∑ b, ((joint (a, b)).toReal -
        ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal) ^ 2 =
        ∑ p, ((joint p).toReal - (prod p).toReal) ^ 2 by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        simp only [prod, indepCoupling, bind_map_prodMk_apply, ENNReal.toReal_mul],
    one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

private example :
    let q : PMF (Bool × Bool) := PMF.pure (true, true)
    dist q ((q.map Prod.fst).bind fun a => (q.map Prod.snd).map (a, ·)) ≤
      Real.sqrt (mutualInfo q / 2) :=
  dist_prodMarginals_le_sqrt_mutualInfo _

end Cslib.Probability.PMF
