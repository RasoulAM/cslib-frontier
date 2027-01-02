/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.MutualInformation.Projection

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 47–48, Examples 3.2–3.3.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal NNReal

/-- Information in nats from a Gaussian input through independent additive
Gaussian noise, as half the logarithm of one plus the signal-to-noise ratio. -/
theorem measureMutualInfo_gaussianNoise (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise v) =
      ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
  let w := s + v
  have hw : s + v ≠ 0 := by positivity
  rw [measureMutualInfo_compProd_eq_lintegral]
  simp only [gaussianNoise_apply, gaussianNoise_comp_gaussianReal, klDiv_gaussianReal _ _ hv hw]
  have hi : Integrable (fun x => (x - m) ^ 2) (gaussianReal m s) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq
  have hj : Integrable (fun x => (v + (x - m) ^ 2) / (w : ℝ)) (gaussianReal m s) :=
    ((integrable_const (v : ℝ)).add hi).div_const (w : ℝ)
  have hk : Integrable (fun x => log (w / v) + (v + (x - m) ^ 2) / w) (gaussianReal m s) :=
    (integrable_const (log (w / v))).add hj
  have ha : Integrable (fun x => (log (w / v) + (v + (x - m) ^ 2) / w - 1) / 2)
      (gaussianReal m s) := (hk.sub (integrable_const 1)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall fun x => gaussianKL_nonneg (x - m) hv hw)]
  rw [integral_div, integral_sub hk (integrable_const _), integral_add (integrable_const _) hj,
    integral_div, integral_add (integrable_const _) hi, integral_sub_mean_sq_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, w, NNReal.coe_add]
  rw [add_comm (v : ℝ), div_self (by positivity), add_sub_cancel_right,
    add_div, div_self (by positivity), add_comm _ (1 : ℝ)]

private theorem regression_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (a : ℝ) (ha : a ≠ 0) (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hc : cov[X, Y; P] = a * Var[X; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      measureMutualInfo (gaussianReal (P[fun ω => a * X ω]) (a ^ 2 * Var[X; P]).toNNReal ⊗ₘ
        gaussianNoise (Var[Y - fun ω => a * X ω; P]).toNNReal) := by
  have := h.isProbabilityMeasure
  let U := fun ω => a * X ω
  let Z := Y - U
  have hg : HasGaussianLaw (fun ω => (X ω, Z ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have gu : HasGaussianLaw U P := h.fst.fun_smul a
  have hi : IndepFun X Z P := hg.indepFun_of_covariance_eq_zero (by
    rw [show Z = Y - U from rfl,
      covariance_sub_right h.fst.memLp_two h.snd.memLp_two gu.memLp_two]
    unfold U
    rw [covariance_const_mul_right, covariance_self h.fst.aemeasurable, hc, sub_self])
  let b := P[Z]
  let F := fun x : ℝ => a * x
  let G := fun y : ℝ => y - b
  have hf : MeasurableEmbedding F :=
    (show Measurable F by unfold F; fun_prop).measurableEmbedding (mul_right_injective₀ ha)
  have hg' : MeasurableEmbedding G :=
    (show Measurable G by unfold G; fun_prop).measurableEmbedding sub_left_injective
  have hind : IndepFun U (G ∘ Z) P := hi.comp hf.measurable hg'.measurable
  have hz := hg.snd.aemeasurable
  have hj := hind.map_prod_eq_prod_map_map gu.aemeasurable (hg'.measurable.comp_aemeasurable hz)
  rw [← AEMeasurable.map_map_of_aemeasurable hg'.measurable.aemeasurable hz,
    hg.snd.map_eq_gaussianReal, gu.map_eq_gaussianReal,
    show Var[U; P] = a ^ 2 * Var[X; P] from variance_const_mul a X P] at hj
  unfold G at hj
  rw [gaussianReal_map_sub_const, show P[Z] - b = 0 from sub_self _] at hj
  let T := fun p : ℝ × ℝ => (p.1, p.1 + p.2)
  have ht : Measurable T := by unfold T; fun_prop
  rw [← measureMutualInfo_map _ hf hg',
    AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg').measurable.aemeasurable h.aemeasurable]
  congr 1
  rw [show Prod.map F G ∘ (fun ω => (X ω, Y ω)) =
      T ∘ (fun ω => (U ω, (G ∘ Z) ω)) by
        ext ω <;> simp only [Prod.map, Function.comp_apply, F, G, T, Z, U, Pi.sub_apply]
        ring,
    ← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable
      (gu.aemeasurable.prodMk (hg'.measurable.comp_aemeasurable hz)), hj]
  refine Measure.ext_of_lintegral _ fun f hfm => ?_
  rw [lintegral_map hfm ht, lintegral_prod (fun z => f (T z)) (hfm.comp ht).aemeasurable,
    Measure.lintegral_compProd hfm]
  refine lintegral_congr fun x => ?_
  rw [gaussianNoise_apply, ← zero_add x, ← gaussianReal_map_const_add,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp [T, Z, U]

/-- For jointly Gaussian variables of positive variance, information in nats is
half the log reciprocal of one minus the squared correlation. Perfect correlation
of either sign gives infinite information. -/
theorem measureMutualInfo_jointlyGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (vx : 0 < Var[X; P]) (vy : 0 < Var[Y; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      if cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] then ⊤
      else ENNReal.ofReal (log (1 / (1 - cov[X, Y; P] ^ 2 / (Var[X; P] * Var[Y; P]))) / 2) := by
  have := h.isProbabilityMeasure
  have hx := h.fst.aemeasurable
  have hy := h.snd.aemeasurable
  by_cases hc : cov[X, Y; P] = 0
  · have hi := h.indepFun_of_covariance_eq_zero hc
    have he := hi.map_prod_eq_prod_map_map hx hy
    have hz : measureMutualInfo (P.map fun ω => (X ω, Y ω)) = 0 := by
      rw [measureMutualInfo_eq_zero_iff, Measure.fst_map_prodMk₀ hx hy,
        Measure.snd_map_prodMk₀ hx hy]
      exact he
    simp [hz, hc, vx.ne', vy.ne']
  let a := cov[X, Y; P] / Var[X; P]
  have ha : a ≠ 0 := div_ne_zero hc vx.ne'
  have he : cov[X, Y; P] = a * Var[X; P] := (div_mul_cancel₀ _ vx.ne').symm
  rw [regression_joint a ha h he]
  have hs : 0 < a ^ 2 * Var[X; P] := by positivity
  have hv : Var[Y - fun ω => a * X ω; P] = Var[Y; P] - a ^ 2 * Var[X; P] := by
    have hu : HasGaussianLaw (fun ω => a * X ω) P := h.fst.fun_smul a
    rw [variance_sub h.snd.memLp_two hu.memLp_two, variance_const_mul,
      covariance_const_mul_right, covariance_comm Y X, he]
    ring
  rw [hv]
  have hnneg := hv ▸ variance_nonneg (Y - fun ω => a * X ω) P
  have hi : cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] ↔ Var[Y; P] - a ^ 2 * Var[X; P] = 0 := by
    rw [he, ← mul_right_inj' vx.ne' (b := Var[Y; P] - a ^ 2 * Var[X; P]) (c := 0)]
    constructor <;> intro e <;> linarith
  simp only [hi]
  split
  next hzero =>
    rw [hzero, Real.toNNReal_zero, show gaussianNoise 0 = Kernel.id by
      ext x : 1
      rw [gaussianNoise_apply, gaussianReal_zero_var, Kernel.id_apply], Measure.compProd_id]
    let μ := gaussianReal (P[fun ω => a * X ω]) (a ^ 2 * Var[X; P]).toNNReal
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal (by positivity)
    exact (measureMutualInfo_diagonal μ fun s hs => by
      simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero]).2
  next hn =>
    have hp := lt_of_le_of_ne hnneg (Ne.symm hn)
    rw [measureMutualInfo_gaussianNoise _ _ (Real.toNNReal_pos.mpr hp).ne',
      Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hnneg]
    congr 3
    rw [he, show (a * Var[X; P]) ^ 2 / (Var[X; P] * Var[Y; P]) =
      a ^ 2 * Var[X; P] / Var[Y; P] by field_simp, show 1 - a ^ 2 * Var[X; P] / Var[Y; P] =
        (Var[Y; P] - a ^ 2 * Var[X; P]) / Var[Y; P] by rw [sub_div, div_self vy.ne']]
    field_simp
    ring

end Cslib.Probability
