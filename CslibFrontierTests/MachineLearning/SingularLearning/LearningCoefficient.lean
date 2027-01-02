/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Comparison
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.ExactPowerZeta
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Localization
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.MonomialZeta
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PartitionLimit
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PowerChartZeta
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Rules
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Submersion
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Weighted
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Zeta
import CslibFrontier.MachineLearning.SingularLearning.ModularAddition.Problem
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for the local learning coefficient and regular minima

Boundary witnesses for `LearningCoefficient` and its modules `Comparison`, `ExactPowerZeta`,
`Localization`, `MonomialZeta`, `PartitionLimit`, `Regular`, `Rules`, `Submersion`, `VolumeOrder`,
`Weighted` and `Zeta`, and for `ModularAddition.Problem`.
* `simple_part` checks the order of a general simple pole. The following example checks
  `HasVolumeOrder.zeta_rightmost` for the mixed loss `x² + y⁴`;
* the squared norm includes dimension zero for volume order and positive dimension for convergence;
* `distance_zeta` checks the general formula for powers of distance under Haar volume,
  including squared distance and absolute powers on the real line;
* tied and distinct monomial exponents give different multiplicities, pole orders and
  partition constants;
* on sufficiently small balls, volume bounds recover the monomial pole order and analyticity
  to its right.
* `other_zero` detects a second zero in a large ball, and `boundary` tests the exterior cutoff.
* a function bounded below by a positive constant has coefficient `⊤`;
* the zero function on `ℝ` has volume exponent at most `0` in the unit ball;
* `x ^ 2 + x ^ 3` has coefficient `1 / 2` at its zero critical point `0`;
* `(x + y) ^ 2` on the plane has coefficient `1 / 2` at `0`, a zero that is not isolated.
* The power chart tests give a positive limit for the normalized sublevel length
  and a simple first pole at an analytic zero.
  The Mellin examples check agreement with the integral on its convergence region.
  At `-1`, `linear_jet` gives convergence and `step_jet` gives cancellation without convergence.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LearningCoefficient

open Cslib.MachineLearning Filter MeasureTheory Module
open scoped Topology

example {K : ℝ → ℝ} {w : ℝ} {n : ℕ} (ha : AnalyticAt ℝ K w) (hn : 0 < n)
    (ho : analyticOrderAt K w = n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      Tendsto (fun ε : ℝ =>
        (sublevelVolume (fun x => |K x|) w r ε).toReal / ε ^ (n : ℝ)⁻¹) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨v, h⟩ := exists_absPowerChart ha hn ho
  exact ⟨2 * deriv v 0, mul_pos zero_lt_two h.slope, h.tendsto_sublevel⟩

example : IsAbsPowerChart id 0 1 id :=
  ⟨by decide, analyticAt_id, rfl, by simp, by simp⟩

open Cslib.ForMathlib.MellinExpansion Metric in
example {K v : ℝ → ℝ} {w : ℝ} {n : ℕ} (H : IsAbsPowerChart K w n v)
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesAt (fun t => v t - v (-t)) p 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ F : ℂ → ℂ, Meromorphic F ∧
      meromorphicOrderAt F (-((n : ℂ)⁻¹)) = (-1 : WithTop ℤ) ∧
      ∀ z : ℂ, -1 < (n : ℝ) * z.re →
        IntegrableOn (fun x => (↑|K x| : ℂ) ^ z) (ball w r) ∧
        F z = ∫ x in ball w r, (↑|K x| : ℂ) ^ z := by
  have hd : HasDerivAt v (deriv v 0) (-0) := by
    rw [neg_zero]
    exact H.analytic.differentiableAt.hasDerivAt
  have h1 : p.coeff 1 ≠ 0 := by
    have he : p.coeff 1 = deriv (fun t => v t - v (-t)) 0 := hp.deriv.symm
    rw [he]
    change deriv (v - v ∘ Neg.neg) 0 ≠ 0
    rw [(H.analytic.differentiableAt.hasDerivAt.sub
      (hd.comp 0 (hasDerivAt_id' (0 : ℝ)).neg)).deriv]
    linarith [H.slope]
  filter_upwards [H.integrableOn_iff, H.continuation hp] with r hi ⟨F, hF, he⟩
  refine ⟨F, hF.meromorphic, ?_, fun z hz => ⟨(hi z).mpr hz, he z hz⟩⟩
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'
  simpa [h1, hn, neg_div] using hF.pole_iff 0

namespace Mellin

open Set Asymptotics Cslib.ForMathlib.MellinExpansion

private def linear (j : ℕ) : ℂ := if j = 1 then 1 else 0

private theorem linear_jet :
    ∀ N : ℕ, (fun t : ℝ => (t : ℂ) - ∑ k ∈ Finset.range N, linear k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N) := by
  intro N
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) (ht' : t < 1)
  match N with
  | 0 => simpa [abs_of_pos ht] using ht'.le
  | 1 => simp [linear]
  | n + 2 =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp [linear]
    · intro j _ hj
      simp [linear, hj]

-- Agreement throughout the convergence region and failure on its boundary.
example : ∃ F : ℂ → ℂ,
    (∀ z : ℂ, -2 < z.re → F z = ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ z * (t : ℂ)) ∧
    AnalyticAt ℂ F (-1) ∧
    ¬ IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-2 : ℂ) * (t : ℂ)) (Ioc 0 1) := by
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ)) (Ioc 0 1) :=
    Complex.continuous_ofReal.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨F,h,conv,agree⟩ := exists_cpow_expansion zero_lt_one hi linear_jet
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z hz
    apply agree
    intro k hk
    have : k = 1 := by simpa [linear] using hk
    rw [this]
    norm_num
    exact hz
  · simpa using h.regular 0 (by simp [linear])
  · intro hbad
    have hlt := (conv _).mp hbad 1 (by simp [linear])
    norm_num at hlt

/-- A unit jump in sign across the origin. -/
private noncomputable def step (t : ℝ) : ℂ := if t ≤ 0 then -1 else 1

private theorem step_jet {f : ℝ → ℂ} {v : ℂ} (hf : ∀ t, 0 < t → f t = v) :
    ∀ N : ℕ, (fun t : ℝ => f t - ∑ k ∈ Finset.range N, (if k = 0 then v else 0) * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N) := by
  intro N
  apply IsBigO.of_bound ‖v‖
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  cases N with
  | zero => simp [hf t ht]
  | succ n =>
    simp [hf t ht, mul_nonneg]

-- A jump with cancelling residues at -1 on unequal sides.
example : ∃ F : ℂ → ℂ,
    (∀ z : ℂ, -1 < z.re → F z = ∫ t in Ioo (-2 : ℝ) 1, (↑|t| : ℂ) ^ z * step t) ∧
    AnalyticAt ℂ F (-1) ∧
    ¬ IntegrableOn (fun t : ℝ => (↑|t| : ℂ) ^ (-1 : ℂ) * step t) (Ioo (-2) 1) := by
  have hi : IntegrableOn step (Ioc (-2) 1) := by
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-2 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
    constructor
    · exact (integrableOn_const (C := (-1 : ℂ))).congr_fun
        (fun t ht => by simp [step, ht.2]) measurableSet_Ioc
    · exact (integrableOn_const (C := (1 : ℂ))).congr_fun
        (fun t ht => by simp [step, not_le.mpr ht.1]) measurableSet_Ioc
  have hp : ∀ t : ℝ, 0 < t → step t = 1 := fun _ ht => ite_eq_right (not_le.mpr ht)
  have hn : ∀ t : ℝ, 0 < t → step (-t) = -1 := fun _ ht => ite_eq_left (neg_nonpos.mpr ht.le)
  obtain ⟨F,h,conv,agree⟩ := exists_abs_cpow_expansion
    (by norm_num : (0 : ℝ) < 2) zero_lt_one (hi.mono_set Ioo_subset_Ioc_self)
    (step_jet hp) (step_jet (f := fun t => step (-t)) hn)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z hz
    have hs (k : ℕ) : -((k : ℝ) + 1) < z.re :=
      lt_of_le_of_lt (neg_le_neg (le_add_of_nonneg_left (Nat.cast_nonneg k))) hz
    exact agree z ⟨fun k _ => hs k, fun k _ => hs k⟩
  · simpa using h.regular 0 (by simp)
  · intro hbad
    have hlt := ((conv _).mp hbad).1 0 (by simp)
    norm_num at hlt

end Mellin

example {ι : Type*} [Fintype ι] {n : ι → ℕ} {l : ℝ}
    {u : (ι → ℝ) → ℝ} (hn : ∀ i, 0 < n i)
    (hl : IsLeast (Set.range fun i => (n i : ℝ)⁻¹) l) (hu : ContinuousAt u 0)
    (hp : 0 < u 0) :
    learningCoeff (fun x => u x * ∏ i, |x i| ^ n i) 0 = l := by
  refine (hasVolumeOrder_unit_mul_absMonomial (a := fun i => (n i : ℝ))
    (fun i => by exact_mod_cast hn i) hl hu hp ?_).learningCoeff_eq
  simp only [Real.rpow_natCast]
  exact EventuallyEq.rfl

example {K g : ℝ → ℝ} {w : ℝ} {n : ℕ} (hn : 0 < n)
    (hg : ContinuousAt g w) (hp : g w ≠ 0)
    (he : K =ᶠ[𝓝 w] fun x => (x - w) ^ n * g x) :
    HasVolumeOrder (fun x => |K x|) w (n : ℝ)⁻¹ 1 := by
  refine hasVolumeOrder_unit_mul_abs_sub_rpow (by exact_mod_cast hn)
    hg.abs (abs_pos.mpr hp) ?_
  filter_upwards [he] with x hx
  rw [hx, abs_mul, abs_pow, Real.rpow_natCast, mul_comm]

private theorem learningCoeff_eq_top_of_lower_bound {E : Type*} [PseudoMetricSpace E]
    [MeasureSpace E] (K : E → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x, δ ≤ K x) (w : E) : learningCoeff K w = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (volumeExponent_le_learningCoeff K w one_pos))
  refine top_le_iff.2 ((EReal.eq_top_iff_forall_lt _).2 fun a => ?_)
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one a)).trans_le (le_volumeExponent_of_eventually_le ?_)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε
  have hempty : Metric.ball w 1 ∩ {x | K x ≤ ε} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => absurd (hK x) (not_le.2 (lt_of_le_of_lt hx.2 hε))
  rw [sublevelVolume, hempty, measure_empty]
  exact zero_le

example : volumeExponent (fun _ : ℝ => (0 : ℝ)) 0 1 ≤ 0 := by
  refine not_lt.1 fun h => ?_
  obtain ⟨b, hb, hev⟩ := lt_volumeExponent_iff.1 (by exact_mod_cast h)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ b < 2 := by
    have h0 := ((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow hb.ne'] at h0
    exact h0.eventually (Iio_mem_nhds zero_lt_two)
  obtain ⟨ε, hε, hε2, hpos⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have hball : Metric.ball (0 : ℝ) 1 ∩ {x | (0 : ℝ) ≤ ε} = Metric.ball 0 1 :=
    Set.inter_eq_left.2 fun _ _ => le_of_lt hpos
  rw [sublevelVolume, hball, Real.volume_ball] at hε
  have : ENNReal.ofReal (2 * 1) < ENNReal.ofReal 2 := hε.trans ((ENNReal.ofReal_lt_ofReal_iff
    zero_lt_two).2 hε2)
  simp at this

example : learningCoeff (fun x : ℝ => x ^ 2 + x ^ 3) 0 = ((1 / 2 : ℝ) : EReal) := by
  have hK (x : ℝ) : HasFDerivAt (fun x : ℝ => x ^ 2 + x ^ 3)
      ((2 * x + 3 * x ^ 2) • (1 : ℝ →L[ℝ] ℝ)) x := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 3) (2 * x + 3 * x ^ 2) x := by
      convert HasDerivAt.add (hasDerivAt_pow 2 x) (hasDerivAt_pow 3 x) using 1
      norm_num
    refine HasFDerivAt.congr_fderiv h ?_
    ext
    simp
  have hg : HasDerivAt (fun x : ℝ => 2 * x + 3 * x ^ 2) 2 0 := by
    convert HasDerivAt.add (HasDerivAt.const_mul 2 (hasDerivAt_id' (0 : ℝ)))
      (HasDerivAt.const_mul 3 (hasDerivAt_pow 2 (0 : ℝ))) using 1
    norm_num
  rw [learningCoeff_eq_of_hasFDerivAt (Eventually.of_forall hK)
    (HasDerivAt.smul_const hg (1 : ℝ →L[ℝ] ℝ))
    (by norm_num) (by simp) ?_, finrank_self]
  · norm_num
  · intro v hv
    have hv2 := mul_self_pos.2 hv
    simp
    nlinarith

example : learningCoeff (fun v : EuclideanSpace ℝ (Fin 2) => (v 0 + v 1) ^ 2) 0 =
    ((1 / 2 : ℝ) : EReal) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hL : Function.Surjective L := fun t => ⟨EuclideanSpace.single 0 t, by simp [L]⟩
  simpa [L] using learningCoeff_norm_sub_sq_of_hasStrictFDerivAt (L.hasStrictFDerivAt (x := 0)) hL

example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] (K : E → ℝ) (w : E) (r : ℝ) :
    negPowerIntegral K w r 0 = volume (Metric.ball w r) := by
  simp [negPowerIntegral_eq]

example (s : ℝ) (hs : 0 < s) : ENNReal.ofReal (-1 : ℝ) ^ (-s) = ⊤ := by
  simp [hs]

example (s : ℝ) : negPowerIntegral (fun _ : ℝ => -1) 0 0 s = 0 := by
  simp [negPowerIntegral_eq]

example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] (w : E) (r : ℝ)
    (hvol : volume (Metric.ball w r) ≠ ⊤) :
    volumeExponent (fun _ => 1) w r = ⊤ := by
  apply top_unique
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s _ => ?_
  refine (EReal.coe_le_coe_iff.2 (le_max_left s 0)).trans ?_
  apply le_volumeExponent_of_negPowerIntegral_ne_top aemeasurable_const (le_max_right _ _)
  simpa [negPowerIntegral_eq] using hvol

example (s : ℝ) (hs : 0 < s) : negPowerIntegral (fun _ : ℝ => -1) 0 1 s = ⊤ := by
  have ht : ENNReal.ofReal (-1 : ℝ) ^ (-s) = ⊤ := by simp [hs]
  simp [negPowerIntegral_eq, Real.volume_ball, ht]

example (w : ℝ) : volumeExponent (fun _ => -1) w 0 = ⊤ := by
  rw [volumeExponent_eq_sSup_negPowerIntegral aemeasurable_const (by simp)]
  apply top_unique
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s _ => ?_
  refine (EReal.coe_le_coe_iff.2 (le_max_left s 0)).trans (le_sSup ?_)
  exact ⟨max s 0, ⟨le_max_right _ _, by simp [negPowerIntegral_eq]⟩, rfl⟩

example : absMonomial (fun _ : Fin 0 => 0) 0 = 1 := by
  simp [absMonomial_eq]

example : absMonomial (fun _ : Fin 1 => 0) 0 = 1 := by
  simp [absMonomial_eq]

example {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (w : ι → ℝ) (a : ι → ℝ)
    (hf : HasStrictFDerivAt f (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) w) :
    learningCoeff (absMonomial a ∘ f) w = learningCoeff (absMonomial a) (f w) :=
  learningCoeff_comp_of_hasStrictFDerivAt hf _

example :
    learningCoeff (absMonomial (fun _ : Fin 1 => 2)) 0 = (((1 : ℝ) / 2) : EReal) ∧
    learningCoeff (fun x : Fin 1 → ℝ => ‖x - 0‖ ^ 2) 0 = (((1 : ℝ) / 2) : EReal) := by
  constructor
  · rw [learningCoeff_absMonomial]
    simp [one_div, EReal.coe_inv]
    rfl
  · rw [learningCoeff_norm_sub_sq]
    simp [EReal.coe_inv]
    rfl

example (w : Fin 1 → ℝ) :
    learningCoeff (absMonomial (fun _ : Fin 1 => -2)) w = ⊤ := by
  rw [learningCoeff_absMonomial]
  simp

example :
    learningCoeff (absMonomial (fun i : Fin 2 => if i = 0 then 2 else -1)) 0 =
      (((2 : ℝ)⁻¹) : EReal) := by
  rw [learningCoeff_absMonomial]
  apply le_antisymm
  · exact iInf₂_le (0 : Fin 2) ⟨rfl, by simp⟩
  · refine le_iInf fun i => le_iInf fun hi => ?_
    by_cases h : i = 0
    · simp [h, EReal.coe_inv]
    · have hp := hi.2
      norm_num [h] at hp

private theorem mixed_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 4 := by
  by_cases h : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun he => hx (by ext i; fin_cases i <;> assumption)
    positivity
  · positivity

private theorem mixed_dilation (t : ℝ) (_ : 0 < t) (x : Fin 2 → ℝ) :
    (t ^ (![2, 1] 0 : ℝ) * x 0) ^ 2 + (t ^ (![2, 1] 1 : ℝ) * x 1) ^ 4 =
      t ^ (4 : ℝ) * (x 0 ^ 2 + x 1 ^ 4) := by
  norm_num [Real.rpow_ofNat]
  ring

-- Unequal weights are essential here. Equal quadratic weights would give 1.
example : learningCoeff (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 4) 0 =
    ((3 / 4 : ℝ) : EReal) := by
  rw [learningCoeff_of_weightedHomogeneous (wt := ![2, 1]) (D := 4)
    (by norm_num) (by fun_prop) mixed_pos mixed_dilation]
  norm_num [Fin.sum_univ_two]

private theorem norm_sq_dilation {ι : Type*} [Fintype ι] (t : ℝ) (ht : 0 < t) (x : ι → ℝ) :
    ‖fun i => t ^ (1 : ℝ) * x i‖ ^ 2 = t ^ (2 : ℝ) * ‖x‖ ^ 2 := by
  simp only [Real.rpow_one, Real.rpow_ofNat]
  change ‖t • x‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]

private theorem coeff_norm_sq (ι : Type*) [Fintype ι] :
    learningCoeff (fun x : ι → ℝ => ‖x‖ ^ 2) 0 = ((Fintype.card ι / 2 : ℝ) : EReal) := by
  simpa using learningCoeff_of_weightedHomogeneous (f := fun x : ι → ℝ => ‖x‖ ^ 2)
    (wt := fun _ => 1) zero_lt_two (by fun_prop)
    (fun x hx => by positivity) norm_sq_dilation

example : learningCoeff (fun x : Fin 0 → ℝ => ‖x‖ ^ 2) 0 = 0 := by
  rw [coeff_norm_sq]
  simp

example : learningCoeff (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)
    (0, 0) = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_mul_separate (K := fun x : Fin 1 → ℝ => ‖x‖ ^ 2)
    (L := fun y : Fin 1 → ℝ => ‖y‖ ^ 2) (fun _ h => Metric.measure_ball_pos _ _ h)
    (fun _ h => Metric.measure_ball_pos _ _ h) zero_lt_one
    (Eventually.of_forall fun _ => sq_nonneg _), coeff_norm_sq, min_self]
  simp

example {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) :
    liminf (fun n : ℝ => (partitionIntegral (fun x : ι → ℝ => ‖x‖ ^ 2) 0 r n).log /
      (Real.log n⁻¹ : EReal)) atTop = ((Fintype.card ι / 2 : ℝ) : EReal) := by
  have hm : Measurable (fun x : ι → ℝ => ‖x‖ ^ 2) := by fun_prop
  rw [liminf_log_partitionIntegral_eq_volumeExponent hm.aemeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) measure_ball_lt_top.ne, volumeExponent_eq]
  simpa using (tendsto_log_sublevelVolume_of_weightedHomogeneous
    (f := fun x : ι → ℝ => ‖x‖ ^ 2) (wt := fun _ => 1) zero_lt_two (by fun_prop)
    (fun x hx => by positivity) norm_sq_dilation hr).liminf_eq

-- The regular first factor gives equality for a second loss with no limit assumption.
example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [SFinite (volume : Measure E)]
    {L : E → ℝ} {v : E} (hL : ∀ᶠ y in 𝓝 v, 0 ≤ L y) :
    learningCoeff (fun p : (Fin 2 → ℝ) × E => ‖p.1‖ ^ 2 + L p.2) (0, v) =
      1 + learningCoeff L v := by
  rw [learningCoeff_add_separate (K := fun x : Fin 2 → ℝ => ‖x‖ ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hL, coeff_norm_sq]
  · norm_num
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht := tendsto_log_sublevelVolume_of_weightedHomogeneous
    (f := fun x : Fin 2 → ℝ => ‖x‖ ^ 2) (wt := fun _ => 1)
    zero_lt_two (by fun_prop) (fun x hx => by positivity)
    norm_sq_dilation hr
  rw [volumeExponent_eq, ht.liminf_eq]
  exact ht

private theorem tied_order : HasVolumeOrder (absMonomial (fun _ : Fin 2 => 2)) 0 (2⁻¹) 2 := by
  have h := hasVolumeOrder_absMonomial (a := fun _ : Fin 2 => 2)
    (fun _ => by norm_num) (l := 2⁻¹) ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
  simpa using h

example : HasVolumeOrder (absMonomial ![(2 : ℝ), 1]) 0 (2⁻¹) 1 := by
  have h := hasVolumeOrder_absMonomial (a := ![(2 : ℝ), 1])
    (by intro i; fin_cases i <;> norm_num) (l := 2⁻¹)
    ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩
  have he : ({i : Fin 2 | (![(2 : ℝ), 1] i)⁻¹ = (2 : ℝ)⁻¹} : Finset (Fin 2)) =
      ({0} : Finset (Fin 2)) := by
    ext i
    fin_cases i <;> norm_num
  rw [he] at h
  exact h

example {l : ℝ} {m : ℕ} (h : HasVolumeOrder (absMonomial (fun _ : Fin 2 => 2)) 0 l m) :
    l = 2⁻¹ ∧ m = 2 :=
  h.unique tied_order

/-! ### Poles of the zeta integral on the same cubes -/

example {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hz : ∀ i, -1 < a i * z.re) :
    (∫ x in Metric.ball (0 : ι → ℝ) r, (absMonomial a x : ℂ) ^ z) =
      ∏ i, (2 * (r : ℂ) ^ (1 + (a i : ℂ) * z)) / (1 + (a i : ℂ) * z) := by
  rw [(integral_absMonomial_cpow hr hz).2, absMonomialZeta_eq]

example : meromorphicOrderAt (absMonomialZeta (fun _ : Fin 2 => 2) 1)
    (-(2 : ℂ)⁻¹) = -2 := by
  rw [meromorphicOrderAt_absMonomialZeta _ one_ne_zero]
  norm_num

example : meromorphicOrderAt (absMonomialZeta ![(2 : ℝ), 1] 1)
    (-(2 : ℂ)⁻¹) = -1 := by
  rw [meromorphicOrderAt_absMonomialZeta _ one_ne_zero]
  have he : ({i : Fin 2 | 1 + ((![(2 : ℝ), 1] i : ℝ) : ℂ) * (-(2 : ℂ)⁻¹) = 0} :
      Finset (Fin 2)) = {0} := by
    ext i
    fin_cases i <;> norm_num
  rw [he]
  norm_num

open Finset in
example {ι : Type*} [Fintype ι] {a : ι → ℝ} {r l : ℝ}
    (ha : ∀ i, 0 < a i) (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    learningCoeff (absMonomial a) 0 = l ∧
    meromorphicOrderAt (absMonomialZeta a r) (-(l : ℂ)) < 0 := by
  have hv := hasVolumeOrder_absMonomial ha hl
  refine ⟨hv.learningCoeff_eq, ?_⟩
  rw [(absMonomialZeta_rightmost ha hl hr).2.1]
  have hpos := hv.2.1
  exact_mod_cast neg_lt_zero.mpr (show (0 : ℤ) < ↑(#{i | (a i)⁻¹ = l}) by exact_mod_cast hpos)

open Metric Finset in
-- Recover the monomial pole order from volume bounds without the monomial order formula.
example {ι : Type} [Fintype ι] {a : ι → ℝ} {l : ℝ} (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, meromorphicOrderAt (absMonomialZeta a r) (-(l : ℂ)) =
      ↑(-((#{i | (a i)⁻¹ = l} : ℕ) : ℤ)) ∧
        ∀ z : ℂ, -l < z.re → AnalyticAt ℂ (absMonomialZeta a r) z := by
  obtain ⟨i, hi⟩ := hl.1
  have hl' := (inv_pos.mpr (ha i)).trans_eq hi
  have hv := (hasVolumeOrder_absMonomial ha hl).zeta_rightmost hl'
  filter_upwards [self_mem_nhdsWithin, hv] with r (hr : 0 < r) h
  have hm : AEMeasurable (absMonomial a) (volume.restrict (ball (0 : ι → ℝ) r)) := by
    rw [funext (absMonomial_eq a)]
    exact (Finset.measurable_prod Finset.univ fun j _ =>
      (continuous_abs.measurable.comp (measurable_pi_apply j)).pow_const (a j)).aemeasurable
  have hb : ∀ᵐ x ∂volume.restrict (ball (0 : ι → ℝ) r), absMonomial a x ≤ ∏ j, r ^ a j := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h : ∀ j, |x j| < r := by simpa [ball_pi _ hr, Set.mem_pi] using hx
    rw [absMonomial_eq]
    exact Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      fun j _ => Real.rpow_le_rpow (abs_nonneg _) (h j).le (ha j).le
  refine h measure_ball_lt_top.ne hm ⟨_, hb⟩ _ (meromorphic_absMonomialZeta a r _) ?_
  intro z hz
  symm
  apply (integral_absMonomial_cpow hr ?_).2
  intro j
  have hlt := lt_of_le_of_lt (neg_le_neg (hl.2 (Set.mem_range_self j))) hz
  rw [mul_comm, ← div_lt_iff₀ (ha j), neg_div, one_div]
  exact hlt

section
open Metric

private theorem simple_part {G : ℂ → ℂ} (hG : Differentiable ℂ G) (p : ℂ) {c : ℂ} (hc : c ≠ 0) :
    MeromorphicAt (fun z => G z + c / (z - p)) p ∧
    meromorphicOrderAt (fun z => G z + c / (z - p)) p = -1 := by
  have hs : AnalyticAt ℂ (fun z => z - p) p := analyticAt_id.sub analyticAt_const
  have hg := hG.analyticAt p
  let L := (fun _ : ℂ => c) / (fun z => z - p)
  have ho : meromorphicOrderAt L p = -1 := by
    rw [meromorphicOrderAt_div analyticAt_const.meromorphicAt hs.meromorphicAt,
      meromorphicOrderAt_const, ite_eq_right hc, meromorphicOrderAt_id_sub_const]
    simp
  have hl : meromorphicOrderAt L p < meromorphicOrderAt G p :=
    ho.trans_lt ((by decide : (-1 : WithTop ℤ) < 0).trans_le hg.meromorphicOrderAt_nonneg)
  exact ⟨hg.meromorphicAt.add (analyticAt_const.meromorphicAt.fun_div hs.meromorphicAt),
    (meromorphicOrderAt_add_eq_right_of_lt hg.meromorphicAt hl).trans ho⟩

local notation "P" => (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 4)
local notation "R" =>
  (((3/4 : ℝ) * ENNReal.toReal (volume (Set.ofPred (fun x => P x ≤ 1))) : ℝ) : ℂ)

example : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ z : ℂ, -(3/4 : ℝ) < z.re → (∫ x in ball 0 r, (P x : ℂ) ^ z) = G z + R / (z + 3/4)) ∧
    meromorphicOrderAt (fun z => G z + R / (z + 3/4)) (-(3/4 : ℂ)) = -1 ∧
    ∀ z : ℂ, -(3/4 : ℝ) < z.re → AnalyticAt ℂ (fun w => G w + R / (w + 3/4)) z := by
  have hc : Continuous P := by fun_prop
  have hw : (∑ i : Fin 2, (![2, 1] i : ℝ)) = 3 := by norm_num [Fin.sum_univ_two]
  have hv := volume_unit_sublevel_pos_of_weightedHomogeneous (wt := ![2, 1]) (D := 4)
    (by norm_num) hc mixed_pos mixed_dilation
  have ho := hasVolumeOrder_of_weightedHomogeneous (wt := ![2, 1]) (D := 4)
    (by norm_num) hc mixed_pos mixed_dilation
  rw [hw] at ho
  filter_upwards [ho.zeta_rightmost (by norm_num), self_mem_nhdsWithin] with r h (hr : 0 < r)
  obtain ⟨G, hG, he⟩ := zeta_of_weightedHomogeneous
    (wt := ![2, 1]) (D := 4) (by norm_num) hc mixed_pos mixed_dilation hr
  rw [hw] at he
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at he h
  obtain ⟨hm, hs⟩ := simple_part hG (-(3/4 : ℂ)) (c := R)
    (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) hv).ne')
  simp only [sub_neg_eq_add] at hm hs
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) r).bddAbove_image hc.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict (ball (0 : Fin 2 → ℝ) r), P x ≤ M :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => hM ⟨x, ball_subset_closedBall hx, rfl⟩
  exact ⟨G, hG, fun z => (he z).2, hs, (h measure_ball_lt_top.ne hc.aemeasurable
    ⟨M, hb⟩ _ hm (fun z hz => ((he z).2 hz).symm)).2⟩

example (ι : Type*) [Fintype ι] :
    HasVolumeOrder (fun x : ι → ℝ => ‖x‖ ^ 2) 0 (Fintype.card ι / 2) 1 ∧
      (Nonempty ι → ∀ r : ℝ, 0 < r → ∀ z : ℂ,
        IntegrableOn (fun x : ι → ℝ => ((‖x‖ ^ 2 : ℝ) : ℂ) ^ z) (ball 0 r) ↔
          -(Fintype.card ι / 2 : ℝ) < z.re) := by
  have hp (x : ι → ℝ) (hx : x ≠ 0) : 0 < ‖x‖ ^ 2 := by positivity
  constructor
  · simpa using hasVolumeOrder_of_weightedHomogeneous (f := fun x : ι → ℝ => ‖x‖ ^ 2)
      (wt := fun _ => 1) zero_lt_two (by fun_prop) hp norm_sq_dilation
  intro _ r hr z
  obtain ⟨_, _, h⟩ := zeta_of_weightedHomogeneous (f := fun x : ι → ℝ => ‖x‖ ^ 2)
    (wt := fun _ => 1) zero_lt_two (by fun_prop) hp norm_sq_dilation hr
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using (h z).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private theorem distance_zeta (w : E) (hn : 0 < finrank ℝ E) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z : ℂ,
      (IntegrableOn (fun x : E => ((‖x - w‖ ^ a : ℝ) : ℂ) ^ z) (ball w r) ↔
        -(finrank ℝ E / a : ℝ) < z.re) ∧
      (-(finrank ℝ E / a : ℝ) < z.re →
        (∫ x in ball w r, ((‖x - w‖ ^ a : ℝ) : ℂ) ^ z) =
          G z + (((finrank ℝ E / a) * (volume (closedBall (0 : E) 1)).toReal : ℝ) : ℂ) /
            (z + ((finrank ℝ E / a : ℝ) : ℂ))) := by
  have : IsFiniteMeasure (volume.restrict (ball w r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hv := ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) one_pos).ne'
    measure_closedBall_lt_top.ne
  have hc : Continuous (fun x => ‖x - w‖ ^ a) := by fun_prop (disch := positivity)
  have hB := (ae_restrict_mem (μ := volume) (measurableSet_ball (x := w) (ε := r))).mono
    (fun x hx => Real.rpow_le_rpow (norm_nonneg (x - w))
      (show ‖x - w‖ ≤ r by simpa only [dist_eq_norm] using (mem_ball.mp hx).le) ha.le)
  apply zeta_of_exact_power_sublevels _ (div_pos (by exact_mod_cast hn) ha) hv
    hc.aemeasurable ⟨r ^ a, hB⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (Real.rpow_pos_of_pos hr a))] with ε (he : 0 < ε) (her : ε < r ^ a)
  have ht := (Real.rpow_inv_lt_iff_of_pos he.le hr.le ha).mpr her
  have hs : {x | ‖x - w‖ ^ a ≤ ε} = closedBall w (ε ^ a⁻¹) := by
    ext x
    rw [Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm,
      Real.le_rpow_inv_iff_of_pos (norm_nonneg _) he.le ha]
  rw [Measure.restrict_apply' measurableSet_ball, hs, Set.inter_eq_left.mpr
      (closedBall_subset_ball ht),
    Measure.addHaar_closedBall' volume w (Real.rpow_pos_of_pos he _).le,
    ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← div_eq_inv_mul,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos he _).le,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

example (w : E) (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IntegrableOn (fun x => ((‖x - w‖ ^ 2 : ℝ) : ℂ) ^ z) (ball w r) ↔
      -(finrank ℝ E / 2 : ℝ) < z.re := by
  simpa only [Real.rpow_ofNat] using ((distance_zeta w hn zero_lt_two hr).choose_spec.2 z).1

example (w : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (z : ℂ) :
    IntegrableOn (fun x => ((|x - w| ^ a : ℝ) : ℂ) ^ z) (ball w r) ↔ -a⁻¹ < z.re := by
  simpa [Real.norm_eq_abs] using ((distance_zeta w (by simp) ha hr).choose_spec.2 z).1

end

open scoped Real

example :
    Tendsto (fun n : ℝ => n ^ (2⁻¹ : ℝ) *
      (partitionIntegral (absMonomial (fun _ : Fin 2 => 2)) 0 1 n).toReal / Real.log n)
      atTop (𝓝 (Real.sqrt π)) := by
  have h := tendsto_absMonomial_partitionIntegral (a := fun _ : Fin 2 => 2)
    (fun _ => by norm_num) (l := 2⁻¹) ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
    (r := 1) (by norm_num)
  have hg := Real.Gamma_add_one (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hg
  norm_num at h hg ⊢
  rw [hg] at h
  convert h using 2
  ring

example :
    Tendsto (fun n : ℝ => n ^ (2⁻¹ : ℝ) *
      (partitionIntegral (absMonomial ![(2 : ℝ), 1]) 0 1 n).toReal)
      atTop (𝓝 (4 * Real.sqrt π)) := by
  have h := tendsto_absMonomial_partitionIntegral (a := ![(2 : ℝ), 1])
    (by intro i; fin_cases i <;> norm_num) (l := 2⁻¹)
    ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩ (r := 1) (by norm_num)
  have he : ({i : Fin 2 | (![(2 : ℝ), 1] i)⁻¹ = (2 : ℝ)⁻¹} : Finset (Fin 2)) = {0} := by
    ext i
    fin_cases i <;> norm_num
  have hg := Real.Gamma_add_one (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hg
  rw [he] at h
  norm_num [Fin.prod_univ_two, Finset.prod_filter] at h hg ⊢
  rw [hg] at h
  convert h using 2
  ring

section
open Metric Set
open scoped ENNReal

/-- A larger ball detects the quadratic zero away from the center. -/
theorem other_zero :
    let K := fun x : ℝ => ‖x - 1‖ ^ 2
    volumeExponent K 0 2 < learningCoeff K 0 := by
  intro K
  have hu := volumeExponent_le_learningCoeff_of_mem_ball K (w := 0) (r := 2) (x := 1)
    (by norm_num [Metric.mem_ball, Real.dist_eq])
  have he : learningCoeff K 1 = ((1 / 2 : ℝ) : EReal) := by
    simpa [K] using learningCoeff_norm_sub_sq (1 : ℝ)
  have hc : learningCoeff K 0 = ⊤ := by
    have hp : 0 < K 0 := by norm_num [K]
    have hc : ContinuousAt K 0 := by unfold K; fun_prop
    simpa only [mul_one] using
      (learningCoeff_mul_of_continuousAt_of_pos (K := fun _ => 1) hc hp).trans
        (learningCoeff_eq_top_of_lower_bound _ one_pos (fun _ => le_rfl) 0)
  rw [hc]
  exact (hu.trans he.le).trans_lt (EReal.coe_lt_top _)

/-- An exterior half-line of zeros changes the boundary coefficient before cutoff. -/
theorem boundary :
    let K := Set.indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)
    1 ∈ closure (ball (0 : ℝ) 1) ∧
    learningCoeff K 1 < volumeExponent K 0 1 ∧
    IsLeast (learningCoeff (fun _ : ℝ => (1 : ℝ)) '' closure (ball (0 : ℝ) 1))
      (volumeExponent K 0 1) := by
  intro K
  have hu : learningCoeff K 1 ≤ ((1 : ℝ) : EReal) := by
    rw [learningCoeff_le_iff]
    intro r hr
    by_contra! h
    obtain ⟨t, ht, ht0, htr⟩ := ((eventually_sublevelVolume_lt_of_lt_volumeExponent h).and
      ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds hr)))).exists
    change 0 < t at ht0
    change t < r at htr
    have hs : Ioo (1 : ℝ) (1 + r) ⊆ ball 1 r ∩ {x | K x ≤ t} := by
      intro x hx
      obtain ⟨hx, hx'⟩ := hx
      have ho : x ∉ ball (0 : ℝ) 1 := by
        simp [mem_ball, abs_of_pos (zero_lt_one.trans hx), hx.le]
      refine ⟨?_, show K x ≤ t by simpa only [K, indicator_of_notMem ho] using ht0.le⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
      linarith
    have hlt := lt_of_le_of_lt (measure_mono hs) ht
    rw [Real.volume_Ioo, Real.rpow_one, add_sub_cancel_left] at hlt
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal htr.le)
  have he : closure (ball (0 : ℝ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hcut : IsLeast (learningCoeff (fun _ : ℝ => (1 : ℝ)) '' closure (ball (0 : ℝ) 1))
      (volumeExponent K 0 1) := by
    classical
    have heq : (ball (0 : ℝ) 1).piecewise K (fun _ => 1) = fun _ => 1 := by
      funext x
      by_cases hx : x ∈ ball (0 : ℝ) 1 <;> simp [K, hx]
    simpa only [heq] using isLeast_volumeExponent_cutoff (w := (0 : ℝ)) K one_pos
      (by rw [he]; exact isCompact_closedBall _ _)
  obtain ⟨x, _, hx⟩ := hcut.1
  refine ⟨by rw [he]; exact mem_closedBall.mpr (by norm_num [Real.dist_eq]), ?_, hcut⟩
  rw [← hx, learningCoeff_eq_top_of_lower_bound _ one_pos (fun _ => le_rfl)]
  exact hu.trans_lt (EReal.coe_lt_top _)

end

end CslibFrontierTests.LearningCoefficient

/-! ## ModularAddition.lean (non-vacuity and active-neuron witnesses) -/

namespace CslibFrontierTests.ModularAddition

open Cslib.MachineLearning Cslib.MachineLearning.ModularAddition

example : ∃ w ∈ exactFitsInBall 5 9 (fourierRadius 5),
    IsMinOn (learningCoeff loss) (exactFitsInBall 5 9 (fourierRadius 5)) w :=
  exists_isMinOn_exactFitsInBall (by decide) (by norm_num)

example (l r : Fin 2 → ZMod 5 → ℝ) (j : Fin 2) : ¬ IsActive (Params.mk l r 0) j :=
  (not_isActive_iff _ j).2 (Or.inl rfl)

example : IsActive (Params.mk (fun (_ : Fin 1) (_ : ZMod 5) => (1 : ℝ)) (fun _ _ => 1)
    (fun _ _ => 1)) 0 :=
  ⟨0, 0, 0, by norm_num [contribution]⟩

end CslibFrontierTests.ModularAddition
