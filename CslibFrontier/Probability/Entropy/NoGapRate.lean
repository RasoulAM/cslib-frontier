/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.InfinitePast

/-!
# The entropy rate is the entropy given the infinite past

The second half of the no-gap lemma [Cover and Thomas, Lemma 16.8.2, p. 647][CoverThomas2006]:
the entropy rate `H` of a stationary source equals `H∞` (16.178), the expected surprisal of the
letter `X₀` of its two-sided process given the whole past `X₋₁, X₋₂, …`.

The proof is the book's. Conditioning on finitely many past letters gives the `k`-th order
entropy `Hₖ = H(X₀ | X₋₁, …, X₋ₖ)` (16.175), in the form (16.194). It equals the conditional
entropy `H(Xₖ | X₀, …, Xₖ₋₁)` of the StationarySource's blocks (16.174), which the book takes from
stationarity and which here follows from the window laws of the two-sided process
(`Cslib.Probability.StationarySource.map_twoSided_block`). `Hₖ → H` was proved for the
`StationarySource` in `Rate.lean` (`Cslib.Probability.StationarySource.tendsto_nextLetterEntropy`),
and `Hₖ → H∞` is the first half of the no-gap lemma
(`Cslib.Probability.antitone_tendsto_condEntropy_past`), so `H = H∞`.

The first step uses two general facts: given a random variable `Y` with finitely many values,
the conditional expectation of `f` is the average of `f` over the observed fiber `{Y = Y ω}`,
and the conditional entropy of `X` given `Y` is the conditional entropy of the joint law of
`(Y, X)`, `H(Y, X) − H(Y)`.

## Main results

* `Cslib.Probability.condExp_comap_ae_eq`: conditioning on a finite-valued `Y` averages over
  the fibers of `Y`.
* `Cslib.Probability.condEntropy_comap_eq`: the conditional entropy given a finite-valued `Y` is
  `PMF.conditionalEntropy` of the joint law of `(Y, X)`.
* `Cslib.Probability.StationarySource.nextLetterEntropy_eq_condEntropy`: the StationarySource's
  `Hₖ` is the conditional entropy of `X₀` given `X₋₁, …, X₋ₖ` in its two-sided process
  (16.174)–(16.175).
* `Cslib.Probability.StationarySource.pastSigma_zero_eq_iSup`: the σ-algebra of the letters
  before `0` is the supremum of the σ-algebras of `X₋₁, X₋₂, …`.
* `Cslib.Probability.StationarySource.entropyRate_eq_entropyInfinitePast`: `H = H∞`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §16.8, pp. 645–647.
-/

public section

open MeasureTheory Filter Topology

namespace Cslib.Probability

/-- `y ∑ᵢ −(xᵢ/y) log (xᵢ/y) = ∑ᵢ −xᵢ log xᵢ + y log y` when the `xᵢ ≥ 0` sum to `y`. -/
private lemma mul_sum_negMulLog_inv_mul {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {y : ℝ} (hy : ∑ i ∈ s, x i = y) :
    y * ∑ i ∈ s, Real.negMulLog (y⁻¹ * x i) =
      ∑ i ∈ s, Real.negMulLog (x i) - Real.negMulLog y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have h0 : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hy
    simp only [zero_mul, Real.negMulLog_zero, sub_zero]
    exact (Finset.sum_eq_zero fun i hi => by rw [h0 i hi, Real.negMulLog_zero]).symm
  · have h (i : ι) : Real.negMulLog (x i) =
        y⁻¹ * x i * Real.negMulLog y + y * Real.negMulLog (y⁻¹ * x i) := by
      conv_lhs => rw [show x i = y * (y⁻¹ * x i) by field_simp]
      rw [Real.negMulLog_mul]
    simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hy,
      inv_mul_cancel₀ hy0, one_mul]
    ring

section FiniteObservation

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace β] [MeasurableSingletonClass β] {Y : Ω → β}

/-- **Conditioning on a finite observation.** Given a measurable `Y` with finitely many values,
the conditional expectation of an integrable `f` given `Y` is, almost everywhere, the average of
`f` over the fiber `{Y = Y ω}`. On a null fiber the average is `0`. -/
theorem condExp_comap_ae_eq [Finite β] (hY : Measurable Y) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.comap Y ‹_›] =ᵐ[μ] fun ω =>
      (μ.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, f x ∂μ := by
  have := Fintype.ofFinite β
  set c : β → ℝ := fun b => (μ.real (Y ⁻¹' {b}))⁻¹ * ∫ x in Y ⁻¹' {b}, f x ∂μ
  change _ =ᵐ[μ] c ∘ Y
  have hm : MeasurableSpace.comap Y ‹_› ≤ mΩ := hY.comap_le
  have hcY : StronglyMeasurable[MeasurableSpace.comap Y ‹_›] (c ∘ Y) :=
    (Measurable.of_discrete.comp (comap_measurable Y)).stronglyMeasurable
  have hcYi : Integrable (c ∘ Y) μ := by
    refine Integrable.of_bound (C := ∑ b, |c b|) (hcY.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun b => |c b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ (Y ω))
  have hfib (b : β) : ∫ x in Y ⁻¹' {b}, (c ∘ Y) x ∂μ = ∫ x in Y ⁻¹' {b}, f x ∂μ := by
    rw [setIntegral_congr_fun (hY (measurableSet_singleton b))
      (fun x hx => show (c ∘ Y) x = c b from congrArg c hx), setIntegral_const, smul_eq_mul]
    by_cases h : μ.real (Y ⁻¹' {b}) = 0
    · rw [h, zero_mul, Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff).1 h),
        integral_zero_measure]
    · simp only [c]
      field_simp
  have hdisj : ∀ (s : Finset β), Set.PairwiseDisjoint ↑s fun b => Y ⁻¹' {b} :=
    fun s a _ b _ hab => Disjoint.preimage _ (Set.disjoint_singleton.2 hab)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun s _ _ => hcYi.integrableOn)
    (fun s hs _ => ?_) hcY.aestronglyMeasurable).symm
  obtain ⟨t, -, rfl⟩ := hs
  classical
  have hU : Y ⁻¹' t = ⋃ b ∈ Finset.univ.filter (· ∈ t), Y ⁻¹' {b} := by
    ext
    simp
  rw [hU, integral_biUnion_finset _ (fun b _ => hY (measurableSet_singleton b)) (hdisj _)
      (fun b _ => hcYi.integrableOn),
    integral_biUnion_finset _ (fun b _ => hY (measurableSet_singleton b)) (hdisj _)
      (fun b _ => hf.integrableOn)]
  exact Finset.sum_congr rfl fun b _ => hfib b

variable [Fintype β]

/-- The conditional entropy given a finite-valued `Y`, written with the measures of the events
`{Y = b, X = a}` and `{Y = b}`. -/
private lemma condEntropy_comap_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) (hY : Measurable Y) :
    condEntropy μ X (MeasurableSpace.comap Y ‹_›) =
      (∑ b, ∑ a, Real.negMulLog (μ.real (Y ⁻¹' {b} ∩ X ⁻¹' {a})) -
        ∑ b, Real.negMulLog (μ.real (Y ⁻¹' {b}))) / Real.log 2 := by
  set G : β → ℝ := fun b => (∑ a, Real.negMulLog
    ((μ.real (Y ⁻¹' {b}))⁻¹ * μ.real (Y ⁻¹' {b} ∩ X ⁻¹' {a}))) / Real.log 2
  have hae : (fun ω => (∑ a, Real.negMulLog
      (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | MeasurableSpace.comap Y ‹_›] ω)) /
        Real.log 2) =ᵐ[μ] G ∘ Y := by
    filter_upwards [ae_all_iff.2 fun a => condExp_comap_ae_eq hY
      ((integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton a)))] with ω hω
    simp only [Function.comp_apply, G, hω, setIntegral_indicator (hX (measurableSet_singleton _)),
      setIntegral_const, smul_eq_mul, mul_one]
  have hG : G ∘ Y = fun ω => ∑ b, (Y ⁻¹' {b}).indicator (fun _ => G b) ω := by
    funext ω
    exact ((Fintype.sum_eq_single (f := fun b => (Y ⁻¹' {b}).indicator (fun _ => G b) ω) (Y ω)
      fun b hb => Set.indicator_of_notMem (fun (h : Y ω = b) => hb h.symm) _).trans
      (Set.indicator_of_mem (show ω ∈ Y ⁻¹' {Y ω} from rfl) fun _ => G (Y ω))).symm
  rw [condEntropy, integral_congr_ae hae, hG, integral_finsetSum _ fun b _ =>
      (integrable_const _).indicator (hY (measurableSet_singleton b))]
  simp only [integral_indicator_const _ (hY (measurableSet_singleton _)), smul_eq_mul, G,
    ← mul_div_assoc, ← Finset.sum_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => mul_sum_negMulLog_inv_mul _ (fun _ => measureReal_nonneg)
    ?_
  have := sum_measureReal_preimage_singleton (μ := μ.restrict (Y ⁻¹' {b})) Finset.univ (f := X)
    fun a _ => hX (measurableSet_singleton a)
  simpa [measureReal_restrict_apply (hX (measurableSet_singleton _)), Set.inter_comm] using this

omit [IsFiniteMeasure μ] [Fintype β] in
/-- **Conditional entropy given a finite observation**: if `(Y, X)` has the law `p`, the
conditional entropy of `X` given the σ-algebra of `Y` is the conditional entropy of `p`,
`H(Y, X) − H(Y)`. -/
theorem condEntropy_comap_eq [Finite β] {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) (hY : Measurable Y)
    {p : PMF (β × α)} (hp : μ.map (fun ω => (Y ω, X ω)) = p.toMeasure) :
    condEntropy μ X (MeasurableSpace.comap Y ‹_›) = PMF.conditionalEntropy p := by
  have := Fintype.ofFinite β
  have hYX : Measurable fun ω => (Y ω, X ω) := hY.prodMk hX
  have : IsProbabilityMeasure μ := ⟨by
    simpa [Measure.map_apply hYX MeasurableSet.univ] using congrArg (· Set.univ) hp⟩
  have hjoint (b : β) (a : α) : μ.real (Y ⁻¹' {b} ∩ X ⁻¹' {a}) = (p (b, a)).toReal := by
    rw [measureReal_def, show Y ⁻¹' {b} ∩ X ⁻¹' {a} = (fun ω => (Y ω, X ω)) ⁻¹' {(b, a)} by
      ext; simp, ← Measure.map_apply hYX (measurableSet_singleton _), hp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hmarg (b : β) : μ.real (Y ⁻¹' {b}) = ((p.map Prod.fst) b).toReal := by
    rw [measureReal_def, show Y ⁻¹' {b} = (fun ω => (Y ω, X ω)) ⁻¹' (Prod.fst ⁻¹' {b}) by
      ext; simp, ← Measure.map_apply hYX (measurable_fst (measurableSet_singleton _)), hp,
      ← PMF.toMeasure_map_apply _ _ _ measurable_fst (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [condEntropy_comap_eq_sum hX hY, PMF.conditionalEntropy, PMF.entropy_eq_sum,
    PMF.entropy_eq_sum, Fintype.sum_prod_type, sub_div]
  simp only [hjoint, hmarg]

end FiniteObservation

namespace StationarySource

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (S : StationarySource α)

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The σ-algebra of the `k` letters before `0`, as a supremum over the letters, is the
σ-algebra of the window `(X₋ₖ, …, X₋₁)`. -/
private lemma iSup_comap_past (k : ℕ) :
    (⨆ j < k, MeasurableSpace.comap (fun x : ℤ → α => x (-(j : ℤ) - 1)) ‹_›) =
      MeasurableSpace.comap (fun (x : ℤ → α) (i : Fin k) => x (-(k : ℤ) + i))
        MeasurableSpace.pi := by
  refine le_antisymm (iSup₂_le fun j hj => ?_) ?_
  · have e : (fun x : ℤ → α => x (-(j : ℤ) - 1)) =
        (fun y : Fin k → α => y ⟨k - 1 - j, by omega⟩) ∘
          fun (x : ℤ → α) (i : Fin k) => x (-(k : ℤ) + i) := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun i => ?_
    have := i.isLt
    have e : ((fun b : Fin k → α => b i) ∘ fun (x : ℤ → α) (i : Fin k) => x (-(k : ℤ) + i)) =
        fun x : ℤ → α => x (-((k - 1 - i : ℕ) : ℤ) - 1) := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    exact le_iSup₂_of_le (f := fun j (_ : j < k) =>
      MeasurableSpace.comap (fun x : ℤ → α => x (-(j : ℤ) - 1)) ‹_›) (k - 1 - i) (by omega) le_rfl

/-- **The `k`-th order entropy as a conditional entropy of the two-sided process**
(Cover and Thomas, (16.174)–(16.175)). The StationarySource's
`Hₖ = H(Xₖ | X₀, …, Xₖ₋₁)` equals the conditional entropy of `X₀` given `X₋₁, …, X₋ₖ` in its
two-sided process, in the form (16.194). The book's step is stationarity; here it is
`map_twoSided_block`. -/
theorem nextLetterEntropy_eq_condEntropy (k : ℕ) :
    S.nextLetterEntropy k = condEntropy S.twoSided (fun x => x 0)
      (⨆ j < k, MeasurableSpace.comap (fun x : ℤ → α => x (-(j : ℤ) - 1)) ‹_›) := by
  set W : (ℤ → α) → Fin k → α := fun x i => x (-(k : ℤ) + i)
  set W' : (ℤ → α) → Fin (k + 1) → α := fun x i => x (-(k : ℤ) + i)
  have hW' : Measurable W' := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hcomp : (fun x : ℤ → α => (W x, x 0)) =
      (fun z : Fin (k + 1) → α => (Fin.init z, z (Fin.last k))) ∘ W' := by
    funext x
    refine Prod.ext (funext fun i => rfl) ?_
    simp [W']
  rw [iSup_comap_past, nextLetterEntropy_def]
  refine (condEntropy_comap_eq (μ := S.twoSided) (Y := W) (measurable_pi_apply 0)
    (measurable_pi_iff.2 fun i => measurable_pi_apply _) ?_).symm
  rw [hcomp, ← Measure.map_map Measurable.of_discrete hW', S.map_twoSided_block,
    PMF.toMeasure_map _ _ Measurable.of_discrete]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The σ-algebra of the letters before `0` is the supremum of the σ-algebras of the letters
`X₋₁, X₋₂, …`, the form the no-gap lemma uses. -/
theorem pastSigma_zero_eq_iSup :
    pastSigma (α := α) 0 =
      ⨆ j : ℕ, MeasurableSpace.comap (fun x : ℤ → α => x (-(j : ℤ) - 1)) ‹_› := by
  simp only [pastSigma_def, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun j => ?_)
  · have hj : (j : ℤ) < 0 := j.property
    refine le_iSup_of_le (-(j : ℤ) - 1).toNat (le_of_eq ?_)
    congr 1
    funext x
    simp only [Function.comp_apply]
    congr 1
    omega
  · exact le_iSup_of_le ⟨-(j : ℤ) - 1, by simp only [Set.mem_Iio]; omega⟩ le_rfl

/-- **No gap, second half** (Cover and Thomas, Lemma 16.8.2, `H = H∞`). The entropy rate of a
stationary source equals `H∞` (16.178), the expected surprisal of the letter `X₀` of its
two-sided process given its whole past. The proof is the book's: `Hₖ → H`
(`tendsto_nextLetterEntropy`) and `Hₖ → H∞` (the first half,
`antitone_tendsto_condEntropy_past`), with `H∞` in the form (16.195) identified with (16.178)
by `entropyInfinitePast_eq_condEntropy`, the step (16.196). -/
theorem entropyRate_eq_entropyInfinitePast : S.entropyRate = S.entropyInfinitePast := by
  have h := (antitone_tendsto_condEntropy_past (μ := S.twoSided)
    (fun (j : ℕ) (x : ℤ → α) => x (-(j : ℤ) - 1)) (fun _ => measurable_pi_apply _)
    (measurable_pi_apply 0)).2
  simp_rw [← S.nextLetterEntropy_eq_condEntropy, ← pastSigma_zero_eq_iSup,
    ← entropyInfinitePast_eq_condEntropy] at h
  exact tendsto_nhds_unique S.tendsto_nextLetterEntropy h

end StationarySource

end Cslib.Probability
