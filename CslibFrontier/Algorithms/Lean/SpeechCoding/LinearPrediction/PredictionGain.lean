/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.InfiniteMemory
public import CslibFrontier.Algorithms.Lean.SpeechCoding.PredictiveQuantization
public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import CslibFrontier.Probability.MeanSquareEstimation

/-!
# The bound on the closed-loop prediction gain

A predictive coder predicts a value from the values that it has reproduced, not from the true
earlier values. The reproduced values are functions of the true earlier values, so this prediction
cannot be better than the best one from the true values. For a Gaussian process with mean zero the
best prediction is linear, and the bound is the error of the best linear prediction from the
infinite past.

The source states this for the prediction gain, which is the variance of the value divided by the
mean squared prediction error. Here it is stated for the root of the mean squared error, so that it
also makes sense if an error is zero. The coder starts at time zero, and the infinite past includes
the values before it. The process does not have to be stationary.

The predictors and the quantizers are measurable functions. They are otherwise arbitrary.

## Main results

* `Cslib.PredictiveCoder.eLpNorm_sub_condExp_le_difference`: for any process, the conditional
  expectation given the earlier inputs has at most the error of the closed-loop prediction.
* `Cslib.PredictiveCoder.enorm_innovation_le_difference`: the bound for Gaussian processes.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §7.3,
  Theorem 7.3.2, pp. 211-212
-/

public section

namespace Cslib.PredictiveCoder

open MeasureTheory ProbabilityTheory LinearPrediction Cslib.ForMathlib.MeasureTheory.L2

variable {Ω E : Type*} {C : ℕ → Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The reproduced values are functions of the earlier inputs. -/
private theorem measurable_encodeUpTo [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] (S : PredictiveCoder E C)
    (hP : ∀ n, Measurable (S.predict n))
    (hQ : ∀ n, Measurable fun e => S.dequantize n (S.quantize n e))
    {m : MeasurableSpace Ω} {X : ℕ → Ω → E} {n : ℕ} (hX : ∀ i < n, Measurable[m] (X i)) :
    Measurable[m] fun ω => S.encodeUpTo (fun i => X i ω) n := by
  induction n with
  | zero => exact measurable_pi_iff.2 fun i => i.elim0
  | succ n ih =>
    have h := ih fun i hi => hX i (by lia)
    have hp := (hP n).comp h
    refine measurable_pi_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simpa [encodeUpTo, Function.comp_def, Pi.add_def, Pi.sub_def] using
        ((hQ n).comp ((hX n (by lia)).sub hp)).add hp
    | cast i => simpa [encodeUpTo, Function.comp_def] using (measurable_pi_apply i).comp h

/-- **No closed-loop prediction is better than the conditional expectation** given the true earlier
inputs. The left side is the root of the mean squared error of the conditional expectation, and the
right side that of the closed-loop prediction. -/
theorem eLpNorm_sub_condExp_le_difference [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (S : PredictiveCoder E C)
    (hP : ∀ n, Measurable (S.predict n))
    (hQ : ∀ n, Measurable fun e => S.dequantize n (S.quantize n e))
    {X : ℕ → Ω → E} {n : ℕ} (hX : ∀ i < n, Measurable (X i)) (hXn : Integrable (X n) μ) :
    eLpNorm (X n - μ[X n | MeasurableSpace.comap (fun ω (i : Fin n) => X i ω)
      MeasurableSpace.pi]) 2 μ ≤ eLpNorm (fun ω => S.difference (fun i => X i ω) n) 2 μ := by
  let f : Ω → Fin n → E := fun ω i => X i ω
  have hf : Measurable f := measurable_pi_iff.2 fun i => hX i i.isLt
  have h (i : ℕ) (hi : i < n) : Measurable[MeasurableSpace.comap f MeasurableSpace.pi] (X i) :=
    (measurable_pi_apply (X := fun _ : Fin n => E) ⟨i, hi⟩).comp (comap_measurable f)
  exact Probability.eLpNorm_sub_condExp_le (Z := fun ω => S.predict n (S.encodeUpTo _ n))
    hf.comap_le hXn ((hP n).comp (measurable_encodeUpTo S hP hQ h)).aestronglyMeasurable

/-- **The bound on the closed-loop prediction gain**, Theorem 7.3.2: for a Gaussian process with
mean zero, the closed-loop prediction error has at least the size of the innovation, which is the
error of the best linear prediction from the infinite past. -/
theorem enorm_innovation_le_difference (S : PredictiveCoder ℝ C)
    (hP : ∀ n, Measurable (S.predict n))
    (hQ : ∀ n, Measurable fun e => S.dequantize n (S.quantize n e))
    {X : ℤ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hG : IsGaussianProcess X μ)
    (h0 : ∀ n, ∫ ω, X n ω ∂μ = 0) (n : ℕ) :
    ‖innovation ℝ (fun k => (hG.hasGaussianLaw_eval k).memLp_two.toLp (X k)) (n : ℤ)‖ₑ ≤
      eLpNorm (fun ω => S.difference (fun i => X i ω) n) 2 μ := by
  have := hG.isProbabilityMeasure
  have h2 (k : ℤ) : MemLp (X k) 2 μ := (hG.hasGaussianLaw_eval k).memLp_two
  let Y : Unit → Ω → ℝ := fun _ => X n
  let Z : Fin n → Ω → ℝ := fun i => X i
  obtain ⟨A, hA⟩ := Probability.exists_mul_covarianceMatrix_eq (μ := μ) (Y := Y) (X := Z)
    (fun _ => h2 n) fun i => h2 i
  have hZ : HasGaussianLaw (fun ω => (fun i => Z i ω, fun k => Y k ω)) μ := by
    let I : Finset ℤ := Finset.Icc 0 n
    let L : (I → ℝ) →L[ℝ] (Fin n → ℝ) × (Unit → ℝ) :=
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
        ⟨(i : ℤ), Finset.mem_Icc.2 ⟨by lia, by lia⟩⟩).prod
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj
        ⟨(n : ℤ), Finset.mem_Icc.2 ⟨by lia, le_rfl⟩⟩)
    exact (hG.hasGaussianLaw I).map_of_measurable L L.measurable
  have hc := Probability.condExp_ae_eq_affine (fun i => hX _) hZ hA ()
  let x : ℤ → Lp ℝ 2 μ := fun k => (h2 k).toLp (X k)
  have hy : ∑ i : Fin n, A () i • x i ∈ past ℝ x n :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (mem_past ℝ (by lia))
  refine le_trans ?_ (S.eLpNorm_sub_condExp_le_difference hP hQ (X := fun i => X i)
    (fun i _ => hX i) ((h2 n).integrable one_le_two))
  refine (eNorm_le_iff_norm_le.2 (norm_innovation_le hy)).trans_eq ?_
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  have hs : (∑ i : Fin n, A () i • x i : Lp ℝ 2 μ) =ᵐ[μ] fun ω => ∑ i, A () i * X i ω := by
    simpa using coeFn_sum_smul_toLp (fun i : Fin n => h2 i) Finset.univ _
  filter_upwards [Lp.coeFn_sub (x n) (∑ i : Fin n, A () i • x i), (h2 n).coeFn_toLp, hs, hc]
    with ω h₁ h₂ h₃ h₄
  have h₄' : (μ[X n | MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) MeasurableSpace.pi]) ω =
      _ := h₄
  rw [h₁, Pi.sub_apply, Pi.sub_apply, h₃, h₄', h₂]
  simp [h0, Y]

end Cslib.PredictiveCoder
