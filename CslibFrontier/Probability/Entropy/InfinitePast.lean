/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.ConditionalSurprisal
public import CslibFrontier.Probability.Entropy.TwoSided
public import Mathlib.Dynamics.Ergodic.Ergodic
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.Pointwise

/-!
# Conditioning on the infinite past in the Shannon–McMillan–Breiman theorem

For a stationary ergodic process `(Xᵢ)_{i ∈ ℤ}`, the probability of the letters `X₀, …, Xₙ₋₁`
given the infinite past is `∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)`, and
`−(1/n) log₂ ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …) → H∞ = E[−log₂ p(X₀ | X₋₁, X₋₂, …)]` almost surely:
the second half of the Markov-approximation lemma
[Cover and Thomas, Lemma 16.8.1, (16.188), p. 646][CoverThomas2006], with the book's proof
(16.191)–(16.192), p. 647. The process is the two-sided process `StationarySource.twoSided` of a
stationary source on a finite alphabet, and `p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)` is `condProbObs`, the
conditional probability of the observed letter given the σ-algebra of the letters before `i`.
`H∞` is also the conditional entropy `condEntropy` of `X₀` given the past
(`entropyInfinitePast_eq_condEntropy`), the form (16.195) used by the no-gap lemma.

Two general facts are proved on the way: `condExp_comp_ae_eq` (a measure-preserving map carries
conditional expectations along) and `ae_condProbObs_pos` (the conditional probability of the
observed value is almost surely positive).

## Main definitions

* `Cslib.Probability.StationarySource.shift`: the left shift of two-sided sequences.
* `Cslib.Probability.StationarySource.pastSigma`: the σ-algebra of the letters before `i`.
* `Cslib.Probability.StationarySource.condProbPast`: `p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)`.
* `Cslib.Probability.StationarySource.entropyInfinitePast`: `H∞`, (16.178).

## Main results

* `Cslib.Probability.StationarySource.ae_tendsto_neg_logb_prod_condProbPast`: (16.188).
* `Cslib.Probability.StationarySource.entropyInfinitePast_eq_condEntropy`: `H∞` in the form
  (16.195).
* `Cslib.Probability.condExp_comp_ae_eq`: `E[f ∘ T | T⁻¹ m] = E[f | m] ∘ T` for a
  measure-preserving `T`.
* `Cslib.Probability.ae_condProbObs_pos`: `p(X | m) > 0` almost surely.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §16.8, pp. 644–647.
-/

public section

open MeasureTheory Filter Topology

namespace Cslib.Probability

section CondExp

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- A measure-preserving map carries conditional expectations along: `E[f ∘ T | T⁻¹ m]` is
`E[f | m] ∘ T`, almost everywhere. -/
theorem condExp_comp_ae_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} [mΩ' : MeasurableSpace Ω']
    {ν : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T μ ν)
    (hm : m' ≤ mΩ') {f : Ω' → ℝ} (hf : Integrable f ν) :
    μ[f ∘ T | m'.comap T] =ᵐ[μ] ν[f | m'] ∘ T := by
  have : IsFiniteMeasure ν := hT.map_eq ▸ inferInstance
  have hm' : m'.comap T ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hT.measurable.comap_le
  have hcomp : ∀ {g : Ω' → ℝ}, Integrable g ν → ∀ t, MeasurableSet t →
      ∫ x in T ⁻¹' t, g (T x) ∂μ = ∫ x in t, g x ∂ν := fun {g} hg t ht => by
    rw [← hT.map_eq] at hg ⊢
    exact (setIntegral_map ht hg.aestronglyMeasurable hT.measurable.aemeasurable).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' (hT.integrable_comp_of_integrable hf)
    (fun s _ _ => (hT.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨t, ht, rfl⟩ := hs
    change ∫ x in T ⁻¹' t, ν[f | m'] (T x) ∂μ = ∫ x in T ⁻¹' t, f (T x) ∂μ
    rw [hcomp integrable_condExp t (hm t ht), hcomp hf t (hm t ht), setIntegral_condExp hm hf ht]
  · exact (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- The conditional probability `p(X | m)` of the observed value is almost surely positive. -/
theorem ae_condProbObs_pos {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} (hm : m ≤ mΩ) (hX : Measurable X) :
    ∀ᵐ ω ∂μ, 0 < condProbObs m μ X ω := by
  have hzero : ∀ a, μ (X ⁻¹' {a} ∩
      {ω | μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω = 0}) = 0 := fun a => by
    set q := μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m]
    have hB : MeasurableSet[m] {ω | q ω = 0} :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
    calc μ (X ⁻¹' {a} ∩ {ω | q ω = 0})
        = ∫⁻ ω in X ⁻¹' {a}, {ω | q ω = 0}.indicator 1 ω ∂μ := by
          rw [lintegral_indicator_one (hm _ hB), Measure.restrict_apply (hm _ hB), Set.inter_comm]
      _ = ∫⁻ ω, ENNReal.ofReal (q ω) * {ω | q ω = 0}.indicator 1 ω ∂μ :=
          setLIntegral_eq_lintegral_condExp_mul hm (hX (measurableSet_singleton a))
            (Measurable.indicator (f := 1) (m := m) measurable_const hB)
      _ = 0 := by
          refine (lintegral_congr fun ω => ?_).trans lintegral_zero
          by_cases h : q ω = 0 <;> simp [h]
  have hnull : ∀ᵐ ω ∂μ, ∀ a,
      ¬(X ω = a ∧ μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω = 0) :=
    ae_all_iff.2 fun a => ae_iff.2 (by simpa [Set.ofPred_and, Set.preimage] using hzero a)
  filter_upwards [hnull, ae_all_iff.2 fun a => condExp_indicator_mem_Icc (μ := μ) hm hX a]
    with ω h1 h2
  rw [condProbObs_eq]
  exact lt_of_le_of_ne (h2 _).1 fun h => h1 _ ⟨rfl, h.symm⟩

end CondExp

namespace StationarySource

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
  (S : StationarySource α)

/-- The left shift `(xᵢ) ↦ (xᵢ₊₁)` of two-sided sequences. Its body is exposed, so the
stationarity of the two-sided process, `measurePreserving_shift_twoSided`, applies to it as
stated. -/
@[expose] def shift (x : ℤ → α) : ℤ → α := fun i => x (i + 1)

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] in
@[simp] theorem shift_apply (x : ℤ → α) (i : ℤ) : shift x i = x (i + 1) := by
  rw [shift]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] in
theorem shift_iterate_apply (k : ℕ) (x : ℤ → α) (i : ℤ) : shift^[k] x i = x (i + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    push_cast
    ring_nf

/-- The σ-algebra of the letters before position `i`. -/
@[instance_reducible] def pastSigma (i : ℤ) : MeasurableSpace (ℤ → α) :=
  MeasurableSpace.comap (fun x (j : Set.Iio i) => x j) MeasurableSpace.pi

omit [MeasurableSingletonClass α] [Fintype α] in
theorem pastSigma_def (i : ℤ) :
    pastSigma (α := α) i =
      MeasurableSpace.comap (fun x (j : Set.Iio i) => x j) MeasurableSpace.pi := by
  rw [pastSigma]

omit [MeasurableSingletonClass α] [Fintype α] in
theorem pastSigma_le (i : ℤ) : pastSigma (α := α) i ≤ MeasurableSpace.pi :=
  (show Measurable fun (x : ℤ → α) (j : Set.Iio i) => x j from
    measurable_pi_iff.2 fun j => measurable_pi_apply (j : ℤ)).comap_le

omit [MeasurableSingletonClass α] [Fintype α] in
/-- The letters before position `k` are those before position `0`, shifted `k` times. -/
theorem comap_shift_iterate_pastSigma (k : ℕ) :
    (pastSigma (α := α) 0).comap shift^[k] = pastSigma k := by
  rw [pastSigma, pastSigma, MeasurableSpace.comap_comp]
  have h1 : ∀ j : Set.Iio (0 : ℤ), (j : ℤ) + k < k := fun j => by
    have := j.property; simp only [Set.mem_Iio] at this; omega
  have h2 : ∀ j : Set.Iio (k : ℤ), (j : ℤ) - k < 0 := fun j => by
    have := j.property; simp only [Set.mem_Iio] at this; omega
  have e1 : ((fun x (j : Set.Iio (0 : ℤ)) => x j) ∘ shift^[k]) =
      (fun (y : Set.Iio (k : ℤ) → α) (j : Set.Iio (0 : ℤ)) => y ⟨j + k, h1 j⟩) ∘
        fun x (j : Set.Iio (k : ℤ)) => x j := by
    funext x j; simp [shift_iterate_apply]
  have e2 : (fun x (j : Set.Iio (k : ℤ)) => x j) =
      (fun (y : Set.Iio (0 : ℤ) → α) (j : Set.Iio (k : ℤ)) => y ⟨j - k, h2 j⟩) ∘
        ((fun x (j : Set.Iio (0 : ℤ)) => x j) ∘ shift^[k]) := by
    funext x j; simp [shift_iterate_apply]
  apply le_antisymm
  · rw [e1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun j => measurable_pi_apply _).comap_le
  · conv_lhs => rw [e2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun j => measurable_pi_apply _).comap_le

/-- The conditional probability `p(xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)` of the letter `xᵢ` at position `i` of the
sequence `x`, given the letters before `i`, under the two-sided process: `condProbObs` for the
coordinate `Xᵢ` and `pastSigma i`. It is defined up to a null set. -/
noncomputable def condProbPast (i : ℤ) (x : ℤ → α) : ℝ :=
  condProbObs (pastSigma i) S.twoSided (fun y => y i) x

theorem condProbPast_def (i : ℤ) :
    S.condProbPast i = condProbObs (pastSigma i) S.twoSided (fun y => y i) := by
  funext x; rw [condProbPast]

theorem condProbPast_eq (i : ℤ) (x : ℤ → α) :
    S.condProbPast i x =
      S.twoSided[{y : ℤ → α | y i = x i}.indicator fun _ => (1 : ℝ) | pastSigma i] x := by
  rw [condProbPast_def, condProbObs_eq]
  rfl

/-- The entropy rate given the infinite past, `H∞ = E[−log₂ p(X₀ | X₋₁, X₋₂, …)]`
[Cover and Thomas, (16.178)][CoverThomas2006]. -/
noncomputable def entropyInfinitePast : ℝ :=
  ∫ x, -Real.logb 2 (S.condProbPast 0 x) ∂S.twoSided

theorem entropyInfinitePast_def :
    S.entropyInfinitePast = ∫ x, -Real.logb 2 (S.condProbPast 0 x) ∂S.twoSided := by
  rw [entropyInfinitePast]

/-- `H∞` is the conditional entropy of `X₀` given the letters before `0`, in the form (16.195).
The no-gap lemma uses the same `condEntropy`, with the past σ-algebra written as a supremum of
coordinate σ-algebras; `pastSigma_zero_eq_iSup` equates it with `pastSigma 0`. -/
theorem entropyInfinitePast_eq_condEntropy :
    S.entropyInfinitePast = condEntropy S.twoSided (fun x => x 0) (pastSigma 0) := by
  rw [entropyInfinitePast_def, condProbPast_def]
  exact integral_neg_logb_condProbObs (pastSigma_le 0) (measurable_pi_apply 0)

private lemma integrable_neg_logb_condProbPast :
    Integrable (fun x => -Real.logb 2 (S.condProbPast 0 x)) S.twoSided := by
  rw [condProbPast_def]
  exact integrable_neg_logb_condProbObs (pastSigma_le 0) (measurable_pi_apply 0)

/-- Almost surely, the observed letter has positive conditional probability given the past. -/
theorem ae_condProbPast_pos (i : ℤ) : ∀ᵐ x ∂S.twoSided, 0 < S.condProbPast i x := by
  rw [condProbPast_def]
  exact ae_condProbObs_pos (pastSigma_le i) (measurable_pi_apply i)

private lemma condProbPast_ae_eq (k : ℕ) :
    S.condProbPast k =ᵐ[S.twoSided] S.condProbPast 0 ∘ shift^[k] := by
  have hT := (S.measurePreserving_shift_twoSided : MeasurePreserving shift _ _).iterate k
  have h : ∀ a, S.twoSided[{y : ℤ → α | y k = a}.indicator fun _ => (1 : ℝ) | pastSigma k]
      =ᵐ[S.twoSided]
      S.twoSided[{y : ℤ → α | y 0 = a}.indicator fun _ => (1 : ℝ) | pastSigma 0] ∘ shift^[k] :=
    fun a => by
      have e : ({y : ℤ → α | y k = a}.indicator fun _ => (1 : ℝ)) =
          ({y : ℤ → α | y 0 = a}.indicator fun _ => (1 : ℝ)) ∘ shift^[k] := by
        funext y
        have hy : (shift^[k] y) 0 = y k := by simp [shift_iterate_apply]
        rw [Function.comp_apply]
        by_cases h : y k = a
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show shift^[k] y 0 = a by rw [hy, h])]
        · rw [Set.indicator_of_notMem h,
            Set.indicator_of_notMem (show ¬shift^[k] y 0 = a by rw [hy]; exact h)]
      have hs : MeasurableSet ((fun y : ℤ → α => y 0) ⁻¹' {a}) :=
        measurable_pi_apply 0 (measurableSet_singleton a)
      rw [← comap_shift_iterate_pastSigma k, e]
      exact condExp_comp_ae_eq hT (pastSigma_le 0) ((integrable_const 1).indicator hs)
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [Function.comp_apply, condProbPast_eq, condProbPast_eq, hx (x k), Function.comp_apply,
    shift_iterate_apply, zero_add]

/-- **Conditioning on the infinite past** (Cover and Thomas, Lemma 16.8.1, second half, (16.188)):
for a stationary source whose two-sided process is ergodic, almost surely
`−(1/n) log₂ ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …) → H∞`. The proof is the book's (16.191)–(16.192):
shifting carries `p(Xᵢ | Xᵢ₋₁, …)` to `p(X₀ | X₋₁, …)`, so the logarithm of the product is a
Birkhoff sum, to which the ergodic theorem applies. -/
theorem ae_tendsto_neg_logb_prod_condProbPast (hE : Ergodic shift S.twoSided) :
    ∀ᵐ x ∂S.twoSided, Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ *
        Real.logb 2 (∏ i ∈ Finset.range n, S.condProbPast i x)) atTop
      (𝓝 S.entropyInfinitePast) := by
  have hT : MeasurePreserving shift S.twoSided S.twoSided := hE.toMeasurePreserving
  have hcov : ∀ᵐ x ∂S.twoSided, ∀ k : ℕ, S.condProbPast k x = S.condProbPast 0 (shift^[k] x) :=
    ae_all_iff.2 fun k => S.condProbPast_ae_eq k
  have hpos : ∀ᵐ x ∂S.twoSided, ∀ k : ℕ, 0 < S.condProbPast 0 (shift^[k] x) :=
    ae_all_iff.2 fun k => (hT.iterate k).quasiMeasurePreserving.ae (S.ae_condProbPast_pos 0)
  filter_upwards [hcov, hpos, Cslib.ForMathlib.Ergodic.ae_tendsto_birkhoffAverage_integral hE
    S.integrable_neg_logb_condProbPast] with x hc hp hB
  refine hB.congr fun n => ?_
  have hprod : ∏ i ∈ Finset.range n, S.condProbPast i x =
      ∏ i ∈ Finset.range n, S.condProbPast 0 (shift^[i] x) :=
    Finset.prod_congr rfl fun i _ => hc i
  rw [hprod, Real.logb_prod _ _ fun i _ => (hp i).ne']
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_neg_distrib]
  ring

end StationarySource

end Cslib.Probability
