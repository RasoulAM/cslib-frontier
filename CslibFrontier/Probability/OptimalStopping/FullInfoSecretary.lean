/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Asymptotics
public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Monotonicity
public import CslibFrontier.Probability.OptimalStopping.Secretary
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The full-information secretary problem

In the full-information secretary problem ([GilbertMosteller1966]), `n` candidates have independent
`Uniform[0, 1)` qualities `X_0, …, X_{n-1}` observed sequentially. Upon observing `X_i`, the
decision maker irrevocably decides whether to hire candidate `i` (winning iff `X_i` is the overall
maximum) or reject and continue.

This umbrella module re-exports the finite-horizon model, optimal thresholds, backward-induction
optimality, closed form (`FullInfoSecretary.Core`), minimum-deletion monotonicity
(`FullInfoSecretary.Monotonicity`), and asymptotic convergence (`FullInfoSecretary.Asymptotics`),
and establishes the uniform lower bound `gilbertMostellerConst ≤ gmValue n 0`, the rigorous
numeric bracket `gilbertMostellerConst ∈ (58 / 100, 581 / 1000)`, and strict separation from the
no-information secretary problem (`secretary_successProb_lt_fullInfo`).

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_le_gmValue_zero`:
  `gilbertMostellerConst ≤ gmValue n 0` for every `n ≥ 1`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_gt_58_div_100`,
  `.gilbertMostellerConst_lt_581_div_1000`: rigorous quantitative bracket
  `58 / 100 < gilbertMostellerConst < 581 / 1000`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.winProb_gmThresholdRule_gt_58_div_100`,
  `.secretary_successProb_lt_fullInfo`: uniform `> 0.58` lower bound and strict separation from
  every rank-based (no-information) secretary rule for `n ≥ 2`.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open Cslib.ForMathlib.MeasureTheory (ofReal_intervalIntegral_eq_lintegral)
open scoped ENNReal

/-- For every `n ≥ 1`, the optimal full-information win probability is at least
`gilbertMostellerConst`. -/
theorem gilbertMostellerConst_le_gmValue_zero {n : ℕ} (hn : 1 ≤ n) :
    gilbertMostellerConst ≤ gmValue n 0 := by
  refine le_of_tendsto tendsto_gmValue_zero ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact gmValue_zero_antitoneOn hn (hn.trans hm) hm

/-! ### Finite-`M` reduction of `gmLimIntegral` and rigorous numeric bracket `(0.58, 0.581)` -/

private theorem intervalIntegrable_exp_div {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    continuousOn_id fun _ hw =>
      (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_sq {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_one_add {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / (1 + w)) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_const.add continuousOn_id) fun w hw => by
      change 1 + w ≠ 0
      linarith [(Set.uIcc_of_le hab ▸ hw).1]).intervalIntegrable

private theorem integral_exp_div_one_add (c a b : ℝ) :
    ∫ w in a..b, Real.exp (-c * w) / (1 + w) =
      Real.exp c * ∫ u in (a + 1)..(b + 1), Real.exp (-c * u) / u := by
  rw [← intervalIntegral.integral_comp_add_right (fun u : ℝ => Real.exp (-c * u) / u) (1 : ℝ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [mul_div_assoc', ← Real.exp_add, show c + -c * (w + 1) = -c * w by ring, add_comm w 1]

/-- For every `c` and `v ∈ (0, 1)`, substituting `w = v / (1 - v t)` transforms the inner integral
`∫_0^1 exp(-c v / (1 - v t)) dt` into `∫_v^{v / (1 - v)} exp(-c w) / w² dw`. -/
private theorem gmInner_eq_integral_inv_sq {c v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (∫ t in (0 : ℝ)..1, if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0) =
      ∫ w in v..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 := by
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hv_le : v ≤ v / (1 - v) :=
    (le_div_iff₀ h1mv).mpr (mul_le_of_le_one_right hv0.le (by linarith))
  rw [intervalIntegral.integral_congr fun t ht =>
    ite_eq_left ((mul_le_of_le_one_right hv0.le
      (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht).2).trans_lt hv1)]
  let φ : ℝ → ℝ := fun w => 1 / v - 1 / w
  have hdenom (w : ℝ) (hw : w ≠ 0) : 1 - v * φ w = v / w := by
    simp only [φ]
    field_simp [hv0.ne', hw]
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := v) (b := v / (1 - v))
    (f := φ) (f' := fun w => 1 / w ^ 2) (g := fun t => Real.exp (-c * v / (1 - v * t)))
    (fun w hw => by
      have hw0 : w ≠ 0 := (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
      exact (((hasDerivAt_const w (1 / v)).sub (hasDerivAt_inv hw0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp only [φ, one_div, Pi.sub_apply])).congr_deriv
        (by ring))
    (continuousOn_const.div (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne')
    (Real.continuous_exp.comp_continuousOn <| continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) <| by
      rintro _ ⟨w, hw, rfl⟩
      have hw_pos : 0 < w := lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1
      change 1 - v * φ w ≠ 0
      rw [hdenom w hw_pos.ne']
      exact (div_pos hv0 hw_pos).ne')
  rw [show φ v = 0 by simp only [φ, sub_self],
    show φ (v / (1 - v)) = 1 by
      simp only [φ]
      field_simp [hv0.ne', h1mv.ne']
      ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hw0 : w ≠ 0 := (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
  dsimp only [Function.comp_apply]
  rw [hdenom w hw0, div_div_eq_mul_div, mul_right_comm (-c) v w, mul_div_cancel_right₀ _ hv0.ne',
    one_div, div_eq_mul_inv, mul_comm]

/-- Finite-cutoff `1D` approximation to `gmLimIntegral c`:
`gmFiniteIntegral c M = ∫_0^1 e^{-c w} / (1 + w) dw + ∫_1^M e^{-c w} / (w² (1 + w)) dw`. -/
private noncomputable def gmFiniteIntegral (c M : ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Real.exp (-c * w) / (1 + w)) +
    ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w))

/-- Swapping the integrals after substituting `w = v / (1 - v * t)` yields a density whose
width at `w > 0` is `min w 1 - w / (1 + w)`. -/
private theorem gmLimIntegral_lintegral {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (gmLimIntegral c) =
      ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
        else Real.exp (-c * w) / (w ^ 2 * (1 + w))) := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 / (1 - p.1)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.div (measurable_const.sub measurable_fst)))
  let f (w : ℝ) := Real.exp (-c * w) / w ^ 2
  let F := D.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (f p.2))
  have hF : Measurable F :=
    (ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
        (measurable_id.pow_const 2)).comp measurable_snd)).indicator hD
  unfold gmLimIntegral
  rw [ofReal_intervalIntegral_eq_lintegral zero_le_one (gmLimIntegral_inner_intervalIntegrable hc)
    (fun _ _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => by
      split_ifs
      exacts [(Real.exp_pos _).le, le_rfl])]
  calc
    _ = ∫⁻ v in Set.Ioo (0 : ℝ) 1, ∫⁻ w in Set.Ioi (0 : ℝ), F (v, w) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hvd : v ≤ v / (1 - v) :=
        (le_div_iff₀ (by linarith [hv.2])).mpr (mul_le_of_le_one_right hv.1.le (by linarith [hv.1]))
      change ENNReal.ofReal _ =
        ∫⁻ w in Set.Ioi (0 : ℝ), ({w : ℝ | (v, w) ∈ D}).indicator (fun w => ENNReal.ofReal (f w)) w
      rw [setLIntegral_indicator (show MeasurableSet {w : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_const.prodMk measurable_id)),
        show {w : ℝ | (v, w) ∈ D} ∩ Set.Ioi 0 = Set.Ioo v (v / (1 - v)) from
          Set.ext fun _ => ⟨And.left, fun hw => ⟨hw, hv.1.trans hw.1⟩⟩,
        gmInner_eq_integral_inv_sq hv.1 hv.2]
      exact ofReal_intervalIntegral_eq_lintegral hvd (intervalIntegrable_exp_div_sq hv.1 hvd)
        fun w _ => div_nonneg (Real.exp_pos _).le (sq_nonneg w)
    _ = ∫⁻ w in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) := by
      rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw1 : 0 < 1 + w := by linarith [Set.mem_Ioi.mp hw]
      have hsec : {v : ℝ | (v, w) ∈ D} ∩ Set.Ioo 0 1 = Set.Ioo (w / (1 + w)) (min w 1) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, D, Set.mem_Ioo, lt_min_iff]
        refine ⟨fun ⟨⟨hvw, hwv⟩, _, hv1⟩ => ⟨(div_lt_iff₀ hw1).mpr
            (by linarith [(lt_div_iff₀ (by linarith)).mp hwv]), hvw, hv1⟩,
          fun ⟨hlb, hvw, hv1⟩ => ⟨⟨hvw, (lt_div_iff₀ (by linarith)).mpr
            (by linarith [(div_lt_iff₀ hw1).mp hlb])⟩, (div_pos hw hw1).trans hlb, hv1⟩⟩
      change (∫⁻ v in Set.Ioo (0 : ℝ) 1,
        ({v : ℝ | (v, w) ∈ D}).indicator (fun _ => ENNReal.ofReal (f w)) v) = _
      rw [setLIntegral_indicator (show MeasurableSet {v : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_id.prodMk measurable_const)),
        hsec, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (sq_nonneg w))]
      congr 1
      split_ifs with h
      · rw [min_eq_left h]
        field_simp [hw.ne', hw1.ne']
        ring
      · rw [min_eq_right (le_of_not_ge h)]
        field_simp [hw.ne', hw1.ne']
        ring

/-- The tail of the swapped integral is bounded by integrating
`exp (-c * M) / ((1 + M) * w ^ 2)` over `w > M`. -/
private theorem gmLimIntegral_finite_bracket {c M : ℝ} (hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤ gmFiniteIntegral c M + Real.exp (-c * M) / (M * (M + 1)) := by
  let f (w : ℝ) := Real.exp (-c * w) / (1 + w)
  let g (w : ℝ) := Real.exp (-c * w) / (w ^ 2 * (1 + w))
  have hf := intervalIntegrable_exp_div_one_add (c := c) le_rfl zero_le_one
  have hg : IntervalIntegrable g volume 1 M :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuousOn_pow 2).mul (continuousOn_const.add continuousOn_id)) fun w hw =>
        mul_ne_zero (pow_ne_zero 2 (by linarith [(Set.uIcc_of_le hM.le ▸ hw).1]))
          (show 1 + w ≠ 0 by linarith [(Set.uIcc_of_le hM.le ▸ hw).1])).intervalIntegrable
  have hf_nn : ∀ w ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f w := fun _ hw =>
    div_nonneg (Real.exp_nonneg _) (by linarith [hw.1])
  have hg_nn : ∀ w ∈ Set.Icc (1 : ℝ) M, 0 ≤ g w := fun _ hw =>
    div_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith [hw.1]))
  have h1_nn : 0 ≤ ∫ w in (0 : ℝ)..1, f w := intervalIntegral.integral_nonneg zero_le_one hf_nn
  have h2_nn : 0 ≤ ∫ w in (1 : ℝ)..M, g w := intervalIntegral.integral_nonneg hM.le hg_nn
  have hlim_nn : 0 ≤ gmLimIntegral c :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => by
        split_ifs
        exacts [(Real.exp_pos _).le, le_rfl]
  have hsplit : ENNReal.ofReal (gmLimIntegral c) =
      ENNReal.ofReal (gmFiniteIntegral c M) + ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) := by
    rw [gmLimIntegral_lintegral hc.le, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      ← Set.Ioc_union_Ioi_eq_Ioi hM.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      (setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_left hw.2]).trans
        ((setLIntegral_congr Ioo_ae_eq_Ioc).symm.trans
          (ofReal_intervalIntegral_eq_lintegral zero_le_one hf fun w hw =>
            hf_nn w ⟨hw.1.le, hw.2⟩).symm),
      (setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_right hw.1.not_ge]).trans
        ((setLIntegral_congr Ioo_ae_eq_Ioc).symm.trans
          (ofReal_intervalIntegral_eq_lintegral hM.le hg fun w hw =>
            hg_nn w ⟨hw.1.le, hw.2⟩).symm),
      setLIntegral_congr_fun measurableSet_Ioi fun _ hw => by
        rw [ite_eq_right (hM.trans hw).not_ge],
      ← add_assoc, ← ENNReal.ofReal_add h1_nn h2_nn]
    rfl
  have hM0 : 0 < M := zero_lt_one.trans hM
  have htail : ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (Real.exp (-c * M) / (M * (M + 1))) := by
    refine (setLIntegral_mono_ae'
      (g := fun w => ENNReal.ofReal (Real.exp (-c * M) / (M + 1) * w ^ (-2 : ℝ)))
      measurableSet_Ioi <| Eventually.of_forall fun w hw => ?_).trans_eq ?_
    · rw [Real.rpow_neg (hM0.trans hw).le, Real.rpow_ofNat, ← div_eq_mul_inv]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show g w = Real.exp (-c * w) / (1 + w) / w ^ 2 by
        simp only [g, mul_comm (w ^ 2), div_div]]
      exact div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by linarith [hw.le])).trans
          (div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr hc.le)))
            (by positivity))) (sq_nonneg w)
    · rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0).const_mul _)]
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0]
        norm_num only [Real.rpow_neg_one, neg_add_cancel, div_neg, neg_div, neg_neg]
        congr 1
        field_simp [hM0.ne', (show M + 1 ≠ 0 by positivity)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hM0.trans hw).le _)
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hlim_nn).mp (hsplit ▸ le_self_add),
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h1_nn h2_nn) (by positivity))).mp <|
      (hsplit ▸ add_le_add_right htail _).trans_eq
        (ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) (by positivity)).symm⟩

/-- Exact partial-fractions + integration-by-parts identity rewriting `gmFiniteIntegral c M` in
terms of the finite exponential integral `∫_1^M e^{-c w} / w dw`. -/
private theorem gmFiniteIntegral_eq {c M : ℝ} (hM : 1 < M) :
    gmFiniteIntegral c M =
      Real.exp (-c) - Real.exp (-c * M) / M +
        (Real.exp c - c - 1) * (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        Real.exp c * (∫ w in M..(M + 1), Real.exp (-c * w) / w) := by
  have hint_sq := intervalIntegrable_exp_div_sq (c := c) zero_lt_one hM.le
  have hint_E1M := intervalIntegrable_exp_div (c := c) zero_lt_one hM.le
  have hibp : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2 =
      Real.exp (-c) - Real.exp (-c * M) / M -
        c * ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := M)
      (f := fun u : ℝ => -(Real.exp (-c * u) / u))
      (fun w hw => by
        have hw0 : w ≠ 0 := (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hM.le ▸ hw).1).ne'
        exact ((((hasDerivAt_id' w).const_mul (-c)).congr_deriv (mul_one (-c))).exp.fun_div
          (hasDerivAt_id' w) hw0).fun_neg.congr_deriv <| by
          field_simp [hw0]
          ring)
      (hint_sq.add (hint_E1M.const_mul c))
    rw [intervalIntegral.integral_add hint_sq (hint_E1M.const_mul c),
      intervalIntegral.integral_const_mul, mul_one, div_one] at hftc
    linarith
  have hpf : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w)) =
      (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2) -
        (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (1 + w) := by
    rw [← intervalIntegral.integral_sub hint_sq hint_E1M,
      ← intervalIntegral.integral_add (hint_sq.sub hint_E1M)
        (intervalIntegrable_exp_div_one_add (c := c) zero_le_one hM.le)]
    refine intervalIntegral.integral_congr fun w hw => ?_
    have hw1 : 1 ≤ w := (Set.uIcc_of_le hM.le ▸ hw).1
    field_simp [show w ≠ 0 by linarith, show 1 + w ≠ 0 by linarith]
    ring
  unfold gmFiniteIntegral
  rw [hpf, hibp, integral_exp_div_one_add c 0 1, integral_exp_div_one_add c 1 M]
  norm_num only
  have hmerge := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_div (c := c) (a := 1) (b := 2) zero_lt_one (by norm_num))
    (intervalIntegrable_exp_div (c := c) (a := 2) (b := M + 1) (by norm_num) (by linarith))).trans
    (intervalIntegral.integral_add_adjacent_intervals hint_E1M
      (intervalIntegrable_exp_div (c := c) (a := M) (b := M + 1)
        (zero_lt_one.trans hM) (by linarith))).symm
  linarith [congrArg (Real.exp c * ·) hmerge]

/-- Cubic Taylor polynomial of `1 / w` around `m`, with remainder
`1 / w - invTaylor m w = (w - m)⁴ / (w · m⁴) ≥ 0` on `w > 0`. -/
private noncomputable def invTaylor (m w : ℝ) : ℝ :=
  1 / m - (w - m) / m ^ 2 + (w - m) ^ 2 / m ^ 3 - (w - m) ^ 3 / m ^ 4

/-- Exact antiderivative factor `Q(c, m, w)` in monomial powers of `w - m`, satisfying
`d/dw (-e^{-c w} Q(c, m, w)) = e^{-c w} invTaylor m w`. -/
private noncomputable def invTaylorAnti (c m w : ℝ) : ℝ :=
  let u := w - m
  (1 / (m * c) - 1 / (m ^ 2 * c ^ 2) + 2 / (m ^ 3 * c ^ 3) - 6 / (m ^ 4 * c ^ 4)) +
    (-1 / (m ^ 2 * c) + 2 / (m ^ 3 * c ^ 2) - 6 / (m ^ 4 * c ^ 3)) * u +
    (1 / (m ^ 3 * c) - 3 / (m ^ 4 * c ^ 2)) * u ^ 2 -
    (1 / (m ^ 4 * c)) * u ^ 3

/-- On any interval `[a, b]` with `0 < a ≤ b` and midpoint `m = (a + b) / 2`, the exponential
integral `∫_a^b e^{-c w} / w dw` is rigorously bracketed by evaluating `invTaylorAnti` at `a, b`
plus the `4`-th order remainder `((b - a)/2)⁴ / (a m⁴) · (e^{-c a} - e^{-c b}) / c`. -/
private theorem expInt_subinterval_bounds {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    let m := (a + b) / 2
    let main := invTaylorAnti c m a * Real.exp (-c * a) -
      invTaylorAnti c m b * Real.exp (-c * b)
    let err := ((b - a) / 2) ^ 4 / (a * m ^ 4) *
      ((Real.exp (-c * a) - Real.exp (-c * b)) / c)
    main ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
      ∫ w in a..b, Real.exp (-c * w) / w ≤ main + err := by
  intro m main err
  have hm : 0 < m := half_pos (add_pos ha (ha.trans_le hab))
  have hint_P : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) * invTaylor m w) volume a b := by
    unfold invTaylor
    exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hmain_eq : ∫ w in a..b, Real.exp (-c * w) * invTaylor m w = main := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(invTaylorAnti c m t * Real.exp (-c * t)))
      (fun w _ => by
        have hu : HasDerivAt (fun t : ℝ => t - m) 1 w := (hasDerivAt_id' w).sub_const m
        have hQ : HasDerivAt (invTaylorAnti c m) _ w :=
          (((hasDerivAt_const w _).add (hu.const_mul _)).add ((hu.pow 2).const_mul _)).sub
            ((hu.pow 3).const_mul _)
        have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * w)) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).const_mul (-c)).exp
        refine (hQ.mul hexp).neg.congr_deriv ?_
        unfold invTaylorAnti invTaylor
        field_simp [hc.ne', hm.ne']
        ring)
      hint_P]
    simp only [main]
    ring
  have hint_E := intervalIntegrable_exp_div (c := c) ha hab
  have hint_exp : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hrem_id (w : ℝ) (hw : w ≠ 0) : 1 / w - invTaylor m w = (w - m) ^ 4 / (w * m ^ 4) := by
    unfold invTaylor
    field_simp [hw, hm.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [← hmain_eq]
    refine intervalIntegral.integral_mono_on hab hint_P hint_E fun w hw => ?_
    have hwpos : 0 < w := ha.trans_le hw.1
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hrem_id w hwpos.ne', show (0 : ℝ) ≤ (w - m) ^ 4 / (w * m ^ 4) by positivity])
      (Real.exp_pos _).le
  · have hJ0 : ∫ w in a..b, Real.exp (-c * w) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
      rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'), integral_exp,
        smul_eq_mul]
      ring
    rw [show main + err = ∫ w in a..b, (Real.exp (-c * w) * invTaylor m w +
        ((b - a) / 2) ^ 4 / (a * m ^ 4) * Real.exp (-c * w)) by
      rw [intervalIntegral.integral_add hint_P (hint_exp.const_mul _),
        intervalIntegral.integral_const_mul, hmain_eq, hJ0]]
    refine intervalIntegral.integral_mono_on hab hint_E (hint_P.add (hint_exp.const_mul _))
      fun w hw => ?_
    have hwpos : 0 < w := ha.trans_le hw.1
    have hmd : m = (a + b) / 2 := rfl
    have hpow4 : (w - m) ^ 4 ≤ ((b - a) / 2) ^ 4 := by
      simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg (w - m))
          (abs_le.mpr ⟨by linarith [hw.1, hmd], by linarith [hw.2, hmd]⟩) 4
    have hrem_le : (w - m) ^ 4 / (w * m ^ 4) ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) :=
      (div_le_div_of_nonneg_right hpow4 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hw.1 (by positivity)))
    rw [div_eq_mul_inv, ← one_div, mul_comm (((b - a) / 2) ^ 4 / (a * m ^ 4)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hrem_id w hwpos.ne']) (Real.exp_pos _).le

private theorem mul_bracket_eval {q x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi) :
    (if 0 ≤ q then q * lo else q * hi) ≤ q * x ∧ q * x ≤ (if 0 ≤ q then q * hi else q * lo) := by
  constructor <;> split_ifs with h
  · exact mul_le_mul_of_nonneg_left hx.1 h
  · exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge h)
  · exact mul_le_mul_of_nonneg_left hx.2 h
  · exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h)

/-- Rational bracket on `exp (c / 2)` driving the interval-arithmetic enclosure of
`gmLimIntegral c`. -/
private structure ExpBracket (c : ℝ) where
  e_lo : ℝ
  e_hi : ℝ
  he0 : 0 < e_lo
  he_lo : e_lo ≤ Real.exp (c / 2)
  he_hi : Real.exp (c / 2) ≤ e_hi

private noncomputable def expSegLo (c r_lo r_hi : ℝ) (ka kb : ℕ) : ℝ :=
  let a := (ka : ℝ) / 2
  let b := (kb : ℝ) / 2
  let m := (a + b) / 2
  let qa := invTaylorAnti c m a
  let qb := invTaylorAnti c m b
  (if 0 ≤ qa then qa * r_lo ^ ka else qa * r_hi ^ ka) -
    (if 0 ≤ qb then qb * r_hi ^ kb else qb * r_lo ^ kb)

private noncomputable def expSegHi (c r_lo r_hi : ℝ) (ka kb : ℕ) : ℝ :=
  let a := (ka : ℝ) / 2
  let b := (kb : ℝ) / 2
  let m := (a + b) / 2
  let qa := invTaylorAnti c m a
  let qb := invTaylorAnti c m b
  (if 0 ≤ qa then qa * r_hi ^ ka else qa * r_lo ^ ka) -
    (if 0 ≤ qb then qb * r_lo ^ kb else qb * r_hi ^ kb) +
    ((b - a) / 2) ^ 4 / (a * m ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c)

/-- Unified rational bracket for `gmLimIntegral c` at a concrete `c > 0` given an `ExpBracket c`. -/
private theorem gmLimIntegral_rat_bracket {c : ℝ} (hc : 0 < c) (B : ExpBracket c)
    (hcoeff_pos : 0 ≤ B.e_lo ^ 2 - c - 1) :
    let r_lo := 1 / B.e_hi
    let r_hi := 1 / B.e_lo
    let E_lo := expSegLo c r_lo r_hi 2 3 + (expSegLo c r_lo r_hi 3 5 +
      (expSegLo c r_lo r_hi 5 8 + (expSegLo c r_lo r_hi 8 16 + 0)))
    let E_hi := expSegHi c r_lo r_hi 2 3 + (expSegHi c r_lo r_hi 3 5 +
      (expSegHi c r_lo r_hi 5 8 + (expSegHi c r_lo r_hi 8 16 + 0)))
    r_lo ^ 2 - r_hi ^ 16 / 8 + (B.e_lo ^ 2 - c - 1) * E_lo +
        (r_lo ^ 14 - r_hi ^ 16) / (c * 9) ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤
        r_hi ^ 2 - r_lo ^ 16 / 8 + (B.e_hi ^ 2 - c - 1) * E_hi +
          (r_hi ^ 14 - r_lo ^ 16) / (c * 8) + r_hi ^ 16 / 72 := by
  intro r_lo r_hi E_lo E_hi
  have he_hi_pos : 0 < B.e_hi := B.he0.trans_le (B.he_lo.trans B.he_hi)
  have hpow (k : ℕ) :
      r_lo ^ k ≤ Real.exp (-c * ((k : ℝ) / 2)) ∧ Real.exp (-c * ((k : ℝ) / 2)) ≤ r_hi ^ k := by
    rw [show Real.exp (-c * ((k : ℝ) / 2)) = (Real.exp (-(c / 2))) ^ k from by
      rw [← Real.exp_natCast_mul, show (k : ℝ) * -(c / 2) = -c * ((k : ℝ) / 2) by ring]]
    have hr : r_lo ≤ Real.exp (-(c / 2)) ∧ Real.exp (-(c / 2)) ≤ r_hi := by
      rw [Real.exp_neg, ← one_div]
      exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) B.he_hi,
        one_div_le_one_div_of_le B.he0 B.he_lo⟩
    exact ⟨pow_le_pow_left₀ (by positivity) hr.1 k, pow_le_pow_left₀ (Real.exp_pos _).le hr.2 k⟩
  have hec : B.e_lo ^ 2 ≤ Real.exp c ∧ Real.exp c ≤ B.e_hi ^ 2 := by
    rw [show Real.exp c = Real.exp (c / 2) ^ 2 from by rw [sq, ← Real.exp_add, add_halves]]
    exact ⟨pow_le_pow_left₀ B.he0.le B.he_lo 2, pow_le_pow_left₀ (Real.exp_pos _).le B.he_hi 2⟩
  have hstep {k0 k1 : ℕ} (hk0 : 0 < k0) (hk01 : k0 ≤ k1) (hk1 : k1 ≤ 16) {lo hi : ℝ}
      (hrest : lo ≤ ∫ w in ((k1 : ℝ) / 2)..(8 : ℝ), Real.exp (-c * w) / w ∧
        ∫ w in ((k1 : ℝ) / 2)..(8 : ℝ), Real.exp (-c * w) / w ≤ hi) :
      expSegLo c r_lo r_hi k0 k1 + lo ≤
          ∫ w in ((k0 : ℝ) / 2)..(8 : ℝ), Real.exp (-c * w) / w ∧
        ∫ w in ((k0 : ℝ) / 2)..(8 : ℝ), Real.exp (-c * w) / w ≤
          expSegHi c r_lo r_hi k0 k1 + hi := by
    set a := (k0 : ℝ) / 2
    set b := (k1 : ℝ) / 2
    have ha : 0 < a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk01) zero_le_two
    have h1 := expInt_subinterval_bounds hc ha hab
    have ha_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) a) (hpow k0)
    have hb_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) b) (hpow k1)
    have herr := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (c := c)
        (show Real.exp (-c * a) - Real.exp (-c * b) ≤ r_hi ^ k0 - r_lo ^ k1 by
          linarith [(hpow k0).2, (hpow k1).1]) hc.le)
      (show (0 : ℝ) ≤ ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) by positivity)
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_div (c := c) ha hab)
      (intervalIntegrable_exp_div (c := c) (ha.trans_le hab)
        ((div_le_iff₀ zero_lt_two).mpr (by exact_mod_cast hk1 : (k1 : ℝ) ≤ 8 * 2)))
    rw [← hsp]
    exact ⟨add_le_add ((sub_le_sub ha_b.1 hb_b.2).trans h1.1) hrest.1,
      add_le_add (h1.2.trans (add_le_add (sub_le_sub ha_b.2 hb_b.1) herr)) hrest.2⟩
  have hE_bd : E_lo ≤ ∫ w in (1 : ℝ)..8, Real.exp (-c * w) / w ∧
      ∫ w in (1 : ℝ)..8, Real.exp (-c * w) / w ≤ E_hi := by
    have h := hstep (k0 := 2) (k1 := 3) (by decide) (by decide) (by decide) <|
      hstep (k0 := 3) (k1 := 5) (by decide) (by decide) (by decide) <|
      hstep (k0 := 5) (k1 := 8) (by decide) (by decide) (by decide) <|
      hstep (k0 := 8) (k1 := 16) (lo := 0) (hi := 0) (by decide) (by decide) le_rfl (by
        norm_num only
        simp only [intervalIntegral.integral_same, le_refl, and_self])
    simpa only [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] using h
  have hE_nn : 0 ≤ ∫ w in (1 : ℝ)..8, Real.exp (-c * w) / w :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hw =>
      div_nonneg (Real.exp_pos _).le (by linarith [hw.1])
  have htail_bd : (Real.exp (-c * 7) - Real.exp (-c * 8)) / (c * 9) ≤
        Real.exp c * ∫ w in (8 : ℝ)..9, Real.exp (-c * w) / w ∧
      Real.exp c * ∫ w in (8 : ℝ)..9, Real.exp (-c * w) / w ≤
        (Real.exp (-c * 7) - Real.exp (-c * 8)) / (c * 8) := by
    have hsh := integral_exp_div_one_add c 7 8
    norm_num only at hsh
    rw [← hsh]
    have he : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u)) volume 7 8 :=
      (by fun_prop : Continuous _).intervalIntegrable 7 8
    have hu1 := intervalIntegrable_exp_div_one_add (c := c) (by norm_num : (0 : ℝ) ≤ 7)
      (by norm_num : (7 : ℝ) ≤ 8)
    have hJ : ∫ u in (7 : ℝ)..8, Real.exp (-c * u) =
        (Real.exp (-c * 7) - Real.exp (-c * 8)) / c := by
      rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'),
        integral_exp, smul_eq_mul]
      ring
    exact ⟨by simpa only [intervalIntegral.integral_div, hJ, div_div] using
          intervalIntegral.integral_mono_on (by norm_num) (he.div_const 9) hu1 fun _ hu =>
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hu.1]) (by linarith [hu.2]),
      by simpa only [intervalIntegral.integral_div, hJ, div_div] using
          intervalIntegral.integral_mono_on (by norm_num) hu1 (he.div_const 8) fun _ hu =>
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [hu.1])⟩
  have ⟨he1, he7, he8, hfin, hfeq⟩ :=
    (⟨hpow 2, hpow 14, hpow 16, gmLimIntegral_finite_bracket hc (by norm_num : (1 : ℝ) < 8),
      gmFiniteIntegral_eq (c := c) (by norm_num : (1 : ℝ) < 8)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  norm_num only [mul_one] at he1 he7 he8 hfin hfeq
  have hmul_lo : (B.e_lo ^ 2 - c - 1) * E_lo ≤
      (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..8, Real.exp (-c * w) / w := by
    by_cases hE0 : 0 ≤ E_lo
    · exact mul_le_mul (by linarith [hec.1]) hE_bd.1 hE0 (by linarith [hec.1])
    · exact (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos (le_of_not_ge hE0)).trans
        (mul_nonneg (by linarith [hec.1]) hE_nn)
  have hmul_hi := mul_le_mul (by linarith [hec.2] : Real.exp c - c - 1 ≤ B.e_hi ^ 2 - c - 1)
    hE_bd.2 hE_nn (by linarith [hec.1, hec.2])
  exact ⟨by linarith [hfin.1, hfeq, he1.1, he8.2, hmul_lo, htail_bd.1,
        (div_le_div_of_nonneg_right (c := c * 9)
          (show r_lo ^ 14 - r_hi ^ 16 ≤ Real.exp (-c * 7) - Real.exp (-c * 8) by
            linarith [he7.1, he8.2]) (by positivity))],
    by linarith [hfin.2, hfeq, he1.2, he8.1, hmul_hi, htail_bd.2,
        (div_le_div_of_nonneg_right (c := c * 8)
          (show Real.exp (-c * 7) - Real.exp (-c * 8) ≤ r_hi ^ 14 - r_lo ^ 16 by
            linarith [he7.2, he8.1]) (by positivity))]⟩

/-- Degree-6 Taylor polynomial lower and upper bounds on `Real.exp x` for `x ∈ [0, 1]`. -/
private theorem exp_bounds_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x ∧
      Real.exp x ≤
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 * 7 / 4320 := by
  have hsum : ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hrem : x ^ 6 * (((6 : ℕ) : ℝ) + 1) / ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ)) =
      x ^ 6 * 7 / 4320 := by
    norm_num [Nat.factorial]
  exact ⟨hsum ▸ Real.sum_le_exp_of_nonneg hx0 6,
    hsum ▸ hrem ▸ Real.exp_bound' hx0 hx1 (by omega : 0 < 6)⟩

/-- Construct an `ExpBracket c` from the degree-6 Taylor polynomial of `exp (c / 2)`. -/
private noncomputable abbrev ExpBracket.ofTaylor6 {c lo hi : ℝ} (hc0 : 0 ≤ c / 2) (hc1 : c / 2 ≤ 1)
    (hlo0 : 0 < lo)
    (hlo : lo ≤ 1 + (c / 2) + (c / 2) ^ 2 / 2 + (c / 2) ^ 3 / 6 + (c / 2) ^ 4 / 24 +
      (c / 2) ^ 5 / 120)
    (hhi : 1 + (c / 2) + (c / 2) ^ 2 / 2 + (c / 2) ^ 3 / 6 + (c / 2) ^ 4 / 24 +
      (c / 2) ^ 5 / 120 + (c / 2) ^ 6 * 7 / 4320 ≤ hi) : ExpBracket c :=
  ⟨lo, hi, hlo0, hlo.trans (exp_bounds_taylor6 hc0 hc1).1,
    (exp_bounds_taylor6 hc0 hc1).2.trans hhi⟩

/-- **Rigorous lower bound on the Gilbert–Mosteller constant**:
`58 / 100 < gilbertMostellerConst`. -/
theorem gilbertMostellerConst_gt_58_div_100 : (58 / 100 : ℝ) < gilbertMostellerConst :=
  let B : ExpBracket (8044 / 10000) := ExpBracket.ofTaylor6 (lo := 305 / 204)
    (hi := 459 / 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  lt_of_lt_of_le (by
      dsimp only [B, ExpBracket.ofTaylor6, expSegLo, invTaylorAnti]
      norm_num)
    ((gmLimIntegral_rat_bracket (by norm_num) B (by norm_num)).1.trans
      (gmLimIntegral_anti gmC_pos.le (by norm_num) gmC_mem_Ioo.2.le))

/-- **Rigorous upper bound on the Gilbert–Mosteller constant**:
`gilbertMostellerConst < 581 / 1000`. -/
theorem gilbertMostellerConst_lt_581_div_1000 : gilbertMostellerConst < (581 / 1000 : ℝ) :=
  let B : ExpBracket (8043 / 10000) := ExpBracket.ofTaylor6 (lo := 299 / 200)
    (hi := 151 / 101) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  lt_of_le_of_lt
    ((gmLimIntegral_anti (by norm_num) gmC_pos.le gmC_mem_Ioo.1.le).trans
      (gmLimIntegral_rat_bracket (by norm_num) B (by norm_num)).2)
    (by
      dsimp only [B, ExpBracket.ofTaylor6, expSegHi, invTaylorAnti]
      norm_num)

/-- For every `n ≥ 1`, the Gilbert–Mosteller full-information rule wins with probability strictly
exceeding `58 / 100` (and in fact at least `gilbertMostellerConst > 0.58`). -/
theorem winProb_gmThresholdRule_gt_58_div_100 {n : ℕ} (hn : 1 ≤ n) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact lt_of_lt_of_le gilbertMostellerConst_gt_58_div_100
    (gilbertMostellerConst_le_gmValue_zero hn)

/-- **Strict separation from the no-information secretary problem**: for every `n ≥ 2` and every
rank-based rule `rule : Secretary.Rule`, the optimal full-information rule strictly beats the
no-information success probability. -/
theorem secretary_successProb_lt_fullInfo {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    Secretary.successProb rule n < winProb (gmThresholdRule n) n := by
  have hfi := winProb_gmThresholdRule_gt_58_div_100 (n := n) (by omega)
  by_cases hn5 : 5 ≤ n
  · have hno := Secretary.successProb_le_exp_neg_one_add rule (by omega : 1 ≤ n)
    have hexp_neg : Real.exp (-1) ≤ 3 / 8 := by
      have hexp1 := (exp_bounds_taylor6 zero_le_one le_rfl).1
      norm_num at hexp1
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hinv : 1 / (n : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5)
    linarith
  · have hopt := Secretary.successProb_le_successProb_optimalCutoff rule n
    set r := Secretary.optimalCutoff n
    have hr1 : 1 ≤ r := Secretary.one_le_optimalCutoff n
    have hcut_le : Secretary.successProb (Secretary.cutoffRule r) n ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hr1 with hr_eq | hr2
      · rw [← hr_eq, Secretary.successProb_cutoffRule_one (by omega : 1 ≤ n)]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      · by_cases hrn : n < r
        · rw [show r = (r - 1) + 1 by omega, Secretary.successProb_cutoffRule_succ,
            Secretary.cutoffValue_of_le (by omega)]
          norm_num
        · rw [Secretary.successProb_cutoffRule hr2 (by omega)]
          rcases (by omega : (n = 2 ∧ r = 2) ∨ (n = 3 ∧ r = 2) ∨ (n = 3 ∧ r = 3) ∨
              (n = 4 ∧ r = 2) ∨ (n = 4 ∧ r = 3) ∨ (n = 4 ∧ r = 4)) with
            ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
            simp only [hr, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4),
              Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3),
              Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 4),
              Finset.Icc_self, Finset.sum_singleton] <;> norm_num
    linarith

end Cslib.Probability.OptimalStopping.FullInfoSecretary
