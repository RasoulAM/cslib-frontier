/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.LossMinimization.HighProbabilityStability
import CslibFrontier.MachineLearning.LossMinimization.Hinge
import CslibFrontier.MachineLearning.LossMinimization.Squared
import CslibFrontierTests.LossMinimization

/-! Checks for replace-one stability, regularized loss minimization, smooth and squared-loss RLM,
and high-probability uniform-stability bounds: the replace-one identity and the failure of
stability for a rule that memorizes its sample, the Soft-SVM bound for a two-point problem with an
existing Soft-SVM rule, the convex-Lipschitz-bounded bound with concrete numbers, end-to-end
non-vacuous witnesses for the high-probability Tikhonov RLM generalization and excess-risk bounds,
and a Smooth & Ridge section witnessing `IsRLM.integral_trueRisk_squaredLoss_le_add` and the
`48 β / (r m)` versus `5 β / (r m)` boundary for [ShalevShwartzBenDavid2014, Corollary 13.11]. -/

namespace CslibFrontierTests.RegularizedLossMinimization

open Cslib.MachineLearning MeasureTheory
open CslibFrontierTests.LossMinimization

/-! ### A rule that memorizes its sample is not stable -/

/-- The absolute loss of the prediction `w` against the label `1` on `true` and `0` on `false`. -/
noncomputable def bitAbsLoss (w : ℝ) (z : Bool) : ℝ := |w - if z then 1 else 0|

/-- The rule that predicts the label of its only example. -/
noncomputable def memorize (S : Fin 1 → Bool) : ℝ := if S 0 then 1 else 0

theorem trueRisk_bitAbsLoss_memorize (S : Fin 1 → Bool) :
    trueRisk bitAbsLoss uniformBool (memorize S) = 1 / 2 := by
  rw [trueRisk_def, integral_fintype Integrable.of_finite]
  simp only [uniformBool, measureReal_def, smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one, Fintype.sum_bool, bitAbsLoss, memorize, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  cases S 0 <;> norm_num

theorem empiricalRisk_bitAbsLoss_memorize (S : Fin 1 → Bool) :
    empiricalRisk bitAbsLoss S (memorize S) = 0 := by
  rw [empiricalRisk_eq_sum_div]
  cases h : S 0 <;> simp [bitAbsLoss, memorize, h]

/-- The memorizing rule has expected replace-one gap `1 / 2` under the uniform distribution. -/
theorem replaceOneGap_memorize : replaceOneGap bitAbsLoss uniformBool memorize = 1 / 2 := by
  rw [← integral_trueRisk_sub_empiricalRisk bitAbsLoss uniformBool one_pos memorize
    Integrable.of_finite fun _ => Integrable.of_finite]
  simp only [trueRisk_bitAbsLoss_memorize, empiricalRisk_bitAbsLoss_memorize, sub_zero,
    integral_const, probReal_univ, one_smul]

/-- So the memorizing rule is not replace-one stable at any rate below `1 / 2`. -/
example {ε : ℝ} (hε : ε < 1 / 2) : ¬IsReplaceOneStable bitAbsLoss memorize ε := fun h => by
  have := h uniformBool
  rw [replaceOneGap_memorize] at this
  linarith

/-- A rule that ignores its sample is stable at rate `0`. -/
example : IsReplaceOneStable bitAbsLoss (fun _ : Fin 1 → Bool => (1 / 2 : ℝ)) 0 :=
  isReplaceOneStable_of_forall_le le_rfl fun _ _ _ _ => by simp

/-! ### Soft-SVM on two points -/

/-- The feature `±1` of a point of `Bool`. -/
noncomputable def feature (z : Bool) : ℝ := if z then 1 else -1

/-- Each point is labelled by its own feature, so the predictor `1` has margin `1`. -/
theorem hingeLoss_one_feature (z : Bool) : hingeLoss (1 : ℝ) (feature z) (feature z) = 0 :=
  hingeLoss_eq_zero <| by cases z <;> norm_num [feature]

theorem abs_feature (z : Bool) : |feature z| = 1 := by cases z <;> norm_num [feature]

theorem norm_feature_le (z : Bool) : ‖feature z‖ ≤ ((1 : NNReal) : ℝ) := by
  rw [Real.norm_eq_abs, abs_feature, NNReal.coe_one]

/-- The hinge loss of the two-point problem is `1`-Lipschitz. -/
theorem lipschitzWith_hingeLoss_feature (z : Bool) :
    LipschitzWith 1 fun w : ℝ => hingeLoss w (feature z) (feature z) :=
  lipschitzWith_hingeLoss_of_le (norm_feature_le z) (abs_feature z).le

/-- A Soft-SVM rule with `r = 1 / 10` exists on samples of any size. -/
theorem exists_softSVM (m : ℕ) : ∃ A : (Fin m → Bool) → ℝ,
    IsRLM (fun w z => hingeLoss w (feature z) (feature z)) (fun w => 1 / 10 * ‖w‖ ^ 2)
      Set.univ A :=
  exists_isRLM_tikhonov isClosed_univ Set.univ_nonempty
    (fun z => (continuous_hingeLoss _ _).continuousOn)
    (fun w _ z => hingeLoss_nonneg w _ _) (by norm_num) m

/-- On `100` examples, every Soft-SVM rule with `r = 1 / 10` has expected hinge risk at most
`1 / 10 + 2 / 10 = 3 / 10` under every distribution. -/
example (D : Measure Bool) [IsProbabilityMeasure D] (A : (Fin 100 → Bool) → ℝ)
    (hA : IsRLM (fun w z => hingeLoss w (feature z) (feature z)) (fun w => 1 / 10 * ‖w‖ ^ 2)
      Set.univ A) :
    ∫ S, trueRisk (fun w z => hingeLoss w (feature z) (feature z)) D (A S)
      ∂(Measure.pi fun _ : Fin 100 => D) ≤ 3 / 10 := by
  have h := hA.integral_trueRisk_hingeLoss_le (ρ := 1) norm_feature_le
    (fun z => (abs_feature z).le) (by norm_num) D (by norm_num) Integrable.of_finite
    (fun _ => Integrable.of_finite) 1 Integrable.of_finite
  have h0 : trueRisk (fun w z => hingeLoss w (feature z) (feature z)) D 1 = 0 := by
    simp only [trueRisk_def, hingeLoss_one_feature, integral_zero]
  rw [h0] at h
  norm_num at h
  linarith

/-! ### A convex-Lipschitz-bounded problem -/

/-- On `800` examples with `ρ = B = 1`, Tikhonov RLM with `r = √(2 / 800) = 1 / 20` on the unit
ball has expected hinge risk within `√(8 / 800) = 1 / 10` of every predictor in the ball. -/
example (D : Measure Bool) [IsProbabilityMeasure D] (A : (Fin 800 → Bool) → ℝ)
    (hA : IsRLM (fun w z => hingeLoss w (feature z) (feature z)) (fun w => 1 / 20 * ‖w‖ ^ 2)
      (Metric.closedBall 0 1) A) {w : ℝ} (hw : w ∈ Metric.closedBall 0 1) :
    ∫ S, trueRisk (fun w z => hingeLoss w (feature z) (feature z)) D (A S)
      ∂(Measure.pi fun _ : Fin 800 => D) ≤
      trueRisk (fun w z => hingeLoss w (feature z) (feature z)) D w + 1 / 10 := by
  have hr : (1 / 20 : ℝ) = √(2 * (1 : NNReal) ^ 2 / (1 ^ 2 * (800 : ℕ))) := by
    rw [show (2 * ((1 : NNReal) : ℝ) ^ 2 / (1 ^ 2 * ((800 : ℕ) : ℝ))) = (1 / 20) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h := hA.integral_trueRisk_le_add_sqrt
    (fun z => (convexOn_hingeLoss _ _).subset (Set.subset_univ _) (convex_closedBall 0 1))
    (fun z => (lipschitzWith_hingeLoss_feature z).lipschitzOnWith) (B := 1) (by norm_num)
    one_pos hr D (by norm_num) Integrable.of_finite (fun _ => Integrable.of_finite) hw
    (by simpa using hw) Integrable.of_finite
  have h8 : √(8 / ((800 : ℕ) : ℝ)) = 1 / 10 := by
    rw [show (8 / ((800 : ℕ) : ℝ)) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h8] at h
  simpa using h

/-- The unit ball admits Tikhonov RLM rules, so the bound above is not vacuous. -/
example : ∃ A : (Fin 800 → Bool) → ℝ,
    IsRLM (fun w z => hingeLoss w (feature z) (feature z)) (fun w => 1 / 20 * ‖w‖ ^ 2)
      (Metric.closedBall 0 1) A :=
  exists_isRLM (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (fun z => (continuous_hingeLoss _ _).continuousOn) (by fun_prop) 800

/-! ### High-probability Tikhonov RLM bounds -/

private theorem sqrt_log_ten_div_1600_le :
    √(Real.log (1 / (1 / 10 : ℝ)) / (2 * (800 : ℕ))) ≤ 1 / 20 := by
  have hlog : Real.log (1 / (1 / 10 : ℝ)) ≤ 4 := by
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc Real.log (1 / (1 / 10 : ℝ)) ≤ Real.log ((2 : ℝ) ^ 4) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 4 := by linarith
  have hdiv : Real.log (1 / (1 / 10 : ℝ)) / (2 * (800 : ℕ)) ≤ (1 / 20 : ℝ) ^ 2 := by
    push_cast
    linarith
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))

private theorem labelHinge_rlm_signs {m : ℕ} (hm : 0 < m) {K : Set ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hpos : (1 : ℝ) ∈ K) (hneg : (-1 : ℝ) ∈ K) {A : (Fin m → Bool) → ℝ}
    (hA : IsRLM (fun w z => hingeLoss w 1 (feature z)) (fun w => r * ‖w‖ ^ 2) K A) :
    A (fun _ => false) < 0 ∧ 0 < A (fun _ => true) := by
  have hconst (b : Bool) (w : ℝ) :
      empiricalRisk (fun w z => hingeLoss w 1 (feature z)) (fun _ : Fin m => b) w =
        hingeLoss w 1 (feature b) := by
    rw [empiricalRisk_eq_sum_div]
    simp [hm.ne']
  constructor
  · by_contra hle
    have hge : 0 ≤ A (fun _ => false) := not_lt.mp hle
    have hmin := hA.le (fun _ => false) hneg
    rw [hconst, hconst] at hmin
    simp only [hingeLoss_def, feature, Bool.false_eq_true, ↓reduceIte, Real.inner_apply] at hmin
    norm_num at hmin
    have h1 : 1 ≤ max (0 : ℝ) (1 + A (fun _ => false)) := le_max_of_le_right (by linarith)
    have h2 : 0 ≤ r * (A (fun _ => false)) ^ 2 := by positivity
    linarith
  · by_contra hle
    have hle' : A (fun _ => true) ≤ 0 := not_lt.mp hle
    have hmin := hA.le (fun _ => true) hpos
    rw [hconst, hconst] at hmin
    simp only [hingeLoss_def, feature, ↓reduceIte, Real.inner_apply] at hmin
    norm_num at hmin
    have h1 : 1 ≤ max (0 : ℝ) (1 - A (fun _ => true)) := le_max_of_le_right (by linarith)
    have h2 : 0 ≤ r * (A (fun _ => true)) ^ 2 := by positivity
    linarith

-- Parametric in `m` so Lean does not unfold `empiricalRisk` over concrete `Fin 800` (`> 512`).
private theorem labelHinge_tikhonov_generalization_le {m : ℕ} (hm : 0 < m) {r c δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : (Fin m → Bool) → ℝ}
    (hA : IsRLM (fun w z => hingeLoss w 1 (feature z)) (fun w => r * ‖w‖ ^ 2)
      (Metric.closedBall 0 1) A)
    (hpen : ((1 : NNReal) : ℝ) ^ 2 / (r * m) +
      (2 * ((1 : NNReal) : ℝ) ^ 2 / r + (2 - 0)) * √(Real.log (1 / δ) / (2 * m)) ≤ c)
    (D : Measure Bool) [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin m => D).real
      {S | empiricalRisk (fun w z => hingeLoss w 1 (feature z)) S (A S) + c <
        trueRisk (fun w z => hingeLoss w 1 (feature z)) D (A S)} ≤ δ := by
  have hbound := hA.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le hr
    (fun z => (convexOn_hingeLoss (1 : ℝ) (feature z)).subset (Set.subset_univ _)
      (convex_closedBall 0 1))
    (ρ := 1)
    (fun z => (lipschitzWith_hingeLoss_of_le (by norm_num) (abs_feature z).le).lipschitzOnWith)
    D hm Measurable.of_discrete (a := 0) (b := 2) (fun S z => by
      have hw : |A S| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hA.mem S
      have hmul : |feature z * A S| ≤ 1 := by rw [abs_mul, abs_feature, one_mul]; exact hw
      rw [abs_le] at hmul
      refine ⟨hingeLoss_nonneg _ _ _, ?_⟩
      rw [hingeLoss_def, Real.inner_apply, mul_one]
      exact max_le (by norm_num) (by linarith))
    hδ hδ1
  refine le_trans (measureReal_mono fun S hS => ?_) hbound
  simp only [Set.mem_ofPred_eq] at hS ⊢
  linarith

/-- End-to-end non-vacuous witness for
`IsRLM.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le`: on the two-label `Bool` hinge-loss
problem over `[-1, 1]` (`m = 800`, `r = 1 / 2`, `ρ = 1`, loss range `[0, 2]`), there exists a
Tikhonov RLM rule `A` that genuinely depends on its sample
(`A (fun _ => false) < 0 < A (fun _ => true)`) and satisfies the generalization bound combining
[BousquetElisseeff2002, Theorems 12 and 22] (Section 5.2.2, Examples 1 and 3) with additive gap at
most `1 / 3` (one-sixth of the loss range width `2`) at failure probability `δ = 1 / 10` under
every distribution `D`. -/
example : ∃ A : (Fin 800 → Bool) → ℝ,
    IsRLM (fun w z => hingeLoss w 1 (feature z)) (fun w => 1 / 2 * ‖w‖ ^ 2)
      (Metric.closedBall 0 1) A ∧
    A (fun _ => false) < 0 ∧ 0 < A (fun _ => true) ∧
    ∀ (D : Measure Bool) [IsProbabilityMeasure D],
      (Measure.pi fun _ : Fin 800 => D).real
        {S | empiricalRisk (fun w z => hingeLoss w 1 (feature z)) S (A S) + 1 / 3 <
          trueRisk (fun w z => hingeLoss w 1 (feature z)) D (A S)} ≤ 1 / 10 := by
  obtain ⟨A, hA⟩ := exists_isRLM (R := fun w : ℝ => 1 / 2 * ‖w‖ ^ 2)
    (isCompact_closedBall (0 : ℝ) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (fun z => (continuous_hingeLoss (1 : ℝ) (feature z)).continuousOn)
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn 800
  have hsigns := labelHinge_rlm_signs (by norm_num) (by norm_num) (by norm_num)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall]) hA
  have hpen : ((1 : NNReal) : ℝ) ^ 2 / (1 / 2 * (800 : ℕ)) +
      (2 * ((1 : NNReal) : ℝ) ^ 2 / (1 / 2) + (2 - 0)) *
        √(Real.log (1 / (1 / 10 : ℝ)) / (2 * (800 : ℕ))) ≤ 1 / 3 := by
    have hs := sqrt_log_ten_div_1600_le
    push_cast
    linarith
  exact ⟨A, hA, hsigns.1, hsigns.2, fun D _ =>
    labelHinge_tikhonov_generalization_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA hpen D⟩

/-- End-to-end non-vacuous witness for `IsRLM.measureReal_trueRisk_tikhonov_gt_le`: on the
unbounded two-label `Bool` hinge-loss problem over `Set.univ` (`m = 800`, `r = 1 / 5`, `ρ = 1`),
there exists a Tikhonov RLM rule `A` that genuinely depends on its sample
(`A (fun _ => false) < 0 < A (fun _ => true)`) and, with probability at least `9 / 10` under every
distribution `D`, achieves true hinge risk within `1 / 2` (half the constant-zero predictor's
risk `1`) of every comparator `u` with `|u| ≤ 1`. -/
example : ∃ A : (Fin 800 → Bool) → ℝ,
    IsRLM (fun w z => hingeLoss w 1 (feature z)) (fun w => 1 / 5 * ‖w‖ ^ 2) Set.univ A ∧
    A (fun _ => false) < 0 ∧ 0 < A (fun _ => true) ∧
    ∀ (D : Measure Bool) [IsProbabilityMeasure D] {u : ℝ}, |u| ≤ 1 →
      (Measure.pi fun _ : Fin 800 => D).real
        {S | trueRisk (fun w z => hingeLoss w 1 (feature z)) D u + 1 / 2 <
          trueRisk (fun w z => hingeLoss w 1 (feature z)) D (A S)} ≤ 1 / 10 := by
  obtain ⟨A, hA⟩ := exists_isRLM_tikhonov (r := 1 / 5) isClosed_univ Set.univ_nonempty
    (fun z => (continuous_hingeLoss (1 : ℝ) (feature z)).continuousOn)
    (fun w _ z => hingeLoss_nonneg w _ _) (by norm_num) 800
  have hsigns := labelHinge_rlm_signs (by norm_num) (by norm_num) (by norm_num)
    (Set.mem_univ 1) (Set.mem_univ (-1)) hA
  refine ⟨A, hA, hsigns.1, hsigns.2, fun D _ u hu => ?_⟩
  have hbound := hA.measureReal_trueRisk_tikhonov_gt_le (by norm_num)
    (fun z => convexOn_hingeLoss (1 : ℝ) (feature z))
    (ρ := 1)
    (fun z => (lipschitzWith_hingeLoss_of_le (by norm_num) (abs_feature z).le).lipschitzOnWith)
    D (by norm_num) Measurable.of_discrete (Set.mem_univ u) Integrable.of_finite
    (δ := 1 / 10) (by norm_num) (by norm_num)
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg u]
  have hpen : (1 / 5 : ℝ) * ‖u‖ ^ 2 + ((1 : NNReal) : ℝ) ^ 2 / (1 / 5 * (800 : ℕ)) +
      ((1 : NNReal) : ℝ) ^ 2 / (1 / 5) *
        √(Real.log (1 / (1 / 10 : ℝ)) / (2 * (800 : ℕ))) ≤ 1 / 2 := by
    have hs := sqrt_log_ten_div_1600_le
    push_cast
    linarith
  exact le_trans (measureReal_mono fun S hS => by
    simp only [Set.mem_ofPred_eq] at hS ⊢
    linarith) hbound

/-! ### Smooth & Ridge -/

private theorem continuous_squaredLoss_one (y : ℝ) :
    Continuous fun w : ℝ => squaredLoss w 1 y :=
  (differentiable_squaredLoss (1 : ℝ) y).continuous

private theorem squaredLoss_rlm_signs {m : ℕ} (hm : 0 < m) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 2) {A : (Fin m → Bool) → ℝ}
    (hA : IsRLM (fun w z => squaredLoss w 1 (feature z))
      (fun w => r * ‖w‖ ^ 2) Set.univ A) :
    A (fun _ => false) < 0 ∧ 0 < A (fun _ => true) := by
  have hconst (b : Bool) (w : ℝ) :
      empiricalRisk (fun w z => squaredLoss w 1 (feature z))
        (fun _ : Fin m => b) w = squaredLoss w 1 (feature b) := by
    rw [empiricalRisk_eq_sum_div]
    simp [hm.ne']
  constructor
  · by_contra hle
    have hge : 0 ≤ A (fun _ => false) := not_lt.mp hle
    have hmin := hA.le (fun _ => false) (Set.mem_univ (-1 : ℝ))
    rw [hconst, hconst] at hmin
    simp only [squaredLoss_def, feature, Bool.false_eq_true, ↓reduceIte,
      Real.inner_apply, Real.norm_eq_abs, sq_abs] at hmin
    nlinarith [sq_nonneg (A (fun _ => false))]
  · by_contra hle
    have hle' : A (fun _ => true) ≤ 0 := not_lt.mp hle
    have hmin := hA.le (fun _ => true) (Set.mem_univ (1 : ℝ))
    rw [hconst, hconst] at hmin
    simp only [squaredLoss_def, feature, ↓reduceIte,
      Real.inner_apply, Real.norm_eq_abs, sq_abs] at hmin
    nlinarith [sq_nonneg (A (fun _ => true))]

/-- End-to-end non-vacuous witness for `IsRLM.integral_trueRisk_squaredLoss_le_add`
([ShalevShwartzBenDavid2014, Theorem 13.1], proved via Corollary 13.11): at `ε = 1 / 10`, `B = 1`,
`m = 15000`, and `r = 1 / 30` on the two-label `Bool` regression problem (`φ _ = 1`, `y = feature`),
there exists a ridge regression rule `A` over `Set.univ` that genuinely depends on its sample
(`A (fun _ => false) < 0 < A (fun _ => true)`) and achieves expected squared risk within `1 / 10`
of every comparator `w` with `‖w‖ ≤ 1` under every distribution `D` (in particular at most `1 / 10`
under `Measure.dirac true`, strictly below the zero predictor's squared risk `1 / 2`). -/
example : ∃ A : (Fin 15000 → Bool) → ℝ,
    IsRLM (fun w z => squaredLoss w 1 (feature z)) (fun w => 1 / 30 * ‖w‖ ^ 2) Set.univ A ∧
    A (fun _ => false) < 0 ∧ 0 < A (fun _ => true) ∧
    (∀ (D : Measure Bool) [IsProbabilityMeasure D] {w : ℝ}, ‖w‖ ≤ 1 →
      ∫ S, trueRisk (fun w z => squaredLoss w 1 (feature z)) D (A S)
          ∂(Measure.pi fun _ : Fin 15000 => D) ≤
        trueRisk (fun w z => squaredLoss w 1 (feature z)) D w + 1 / 10) ∧
    ∫ S, trueRisk (fun w z => squaredLoss w 1 (feature z)) (Measure.dirac true) (A S)
        ∂(Measure.pi fun _ : Fin 15000 => Measure.dirac true) ≤ 1 / 10 := by
  obtain ⟨A, hA⟩ := exists_isRLM_tikhonov (r := 1 / 30) isClosed_univ Set.univ_nonempty
    (fun z => (continuous_squaredLoss_one (feature z)).continuousOn)
    (fun w _ z => squaredLoss_nonneg w 1 (feature z)) (by norm_num) 15000
  have hsigns := squaredLoss_rlm_signs (by norm_num) (by norm_num) (by norm_num) hA
  have hbound : ∀ (D : Measure Bool) [IsProbabilityMeasure D] {w : ℝ}, ‖w‖ ≤ 1 →
      ∫ S, trueRisk (fun w z => squaredLoss w 1 (feature z)) D (A S)
          ∂(Measure.pi fun _ : Fin 15000 => D) ≤
        trueRisk (fun w z => squaredLoss w 1 (feature z)) D w + 1 / 10 := fun D _ w hw =>
    hA.integral_trueRisk_squaredLoss_le_add (φ := fun _ => (1 : ℝ)) (y := feature)
      (fun _ => by norm_num) (fun z => (abs_feature z).le)
      (ε := 1 / 10) (B := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) D Integrable.of_finite (fun _ => Integrable.of_finite) hw Integrable.of_finite
  refine ⟨A, hA, hsigns.1, hsigns.2, hbound, ?_⟩
  have h1 := hbound (Measure.dirac true) (w := (1 : ℝ)) (by norm_num)
  have htr1 :
      trueRisk (fun w z => squaredLoss w (1 : ℝ) (feature z)) (Measure.dirac true) (1 : ℝ) = 0 := by
    rw [trueRisk_def, integral_dirac, squaredLoss_def, feature]
    norm_num
  linarith

/-- Arithmetic boundary witness for [ShalevShwartzBenDavid2014, Corollary 13.11]: at the boundary
sample size `m = 150 β B² / ε²` and regularization `r = ε / (3 B²)` (for example `β = 1`, `B = 1`,
`ε = 1 / 10`, `m = 15000`, `r = 1 / 30`), the Corollary 13.10 excess-risk bound with the source's
printed stability factor `48 β / (r m)` evaluates to `(97 / 75) ε > ε` and fails to close, whereas
the proved factor `5 β / (r m)` of `IsRLM.replaceOneGap_le_tikhonov_of_lipschitzWith_fderiv`
evaluates to `(13 / 30) ε < ε`. -/
example {β B ε r m : ℝ} (hβ : 0 < β) (hB : 0 < B) (hε : 0 < ε)
    (hm : m = 150 * β * B ^ 2 / ε ^ 2) (hr : r = ε / (3 * B ^ 2)) :
    r * B ^ 2 + 48 * β / (r * m) = 97 / 75 * ε ∧
      ε < r * B ^ 2 + 48 * β / (r * m) ∧
      r * B ^ 2 + 5 * β / (r * m) = 13 / 30 * ε ∧
      r * B ^ 2 + 5 * β / (r * m) < ε := by
  have h48 : r * B ^ 2 + 48 * β / (r * m) = 97 / 75 * ε := by
    rw [hm, hr]
    field_simp [hβ.ne', hB.ne', hε.ne']
    ring
  have h5 : r * B ^ 2 + 5 * β / (r * m) = 13 / 30 * ε := by
    rw [hm, hr]
    field_simp [hβ.ne', hB.ne', hε.ne']
    ring
  exact ⟨h48, by linarith, h5, by linarith⟩

end CslibFrontierTests.RegularizedLossMinimization
