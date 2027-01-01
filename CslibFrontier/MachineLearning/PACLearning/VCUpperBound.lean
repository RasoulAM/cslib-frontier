/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.RealizableSample
import CslibFrontier.MachineLearning.PACLearning.ERM
import CslibFrontier.MachineLearning.PACLearning.VCDimension

/-! # The VC upper bound for realizable PAC learning

Let `C` be a binary concept class on a measurable domain `α` all of whose shattered finite sets
have at most `d` points. Under the Borel permissibility condition
`HasMeasurableDoubleSample (lossClass C)` (`Permissible.lean`), every consistent learner (in
particular every empirical risk minimizer) learns `C` to accuracy `ε` with confidence `1 - δ` over
every distribution realizable by `C` from

`m ≥ (8 / ε) (d log (48 / ε) + log (4 / δ))`

examples [BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1; ShalevShwartzBenDavid2014,
Section 28.3, Theorem 28.4]. Hence every permissible class of finite VC dimension (and in
particular every class of finite VC dimension on a countable domain with measurable singletons) is
PAC learnable in the realizable setting, with realizable sample complexity
`O((d log (1 / ε) + log (1 / δ)) / ε)`. The constants differ from those of the cited sources but
have the same form.

The proof applies the measurable ε-net theorem (`EpsilonNet.lean`) to the *loss class*
`{(x, y) ↦ [h x ≠ y] | h ∈ C}` and the example distribution `D`. Its growth function is at most that
of `C`. On a realizable sample a consistent learner almost surely outputs some `h ∈ C` agreeing
with every example, so if `error D h > ε` the sample is not an ε-net for the loss class. This
module also provides the loss-class transfer bridges for `HasCountableWitness`,
`IsSigmaCompactThresholdClass`, and countable classes/domains.

The learners are arbitrary semantic maps from samples to hypotheses, and no running time is
claimed. The matching `Ω(d / ε)` lower bound of Ehrenfeucht, Haussler, Kearns and Valiant is in
`VCLowerBound`, and `FundamentalTheorem` combines the two into the realizable characterization of
learnability.

## Main definitions

- `lossClass C`: the class of misclassification indicators of the concepts of `C`.

## Main results

- `mem_lossClass`: membership in the loss class.
- `growthFunction_lossClass_le`: the loss class has at most the growth function of `C`.
- `card_le_of_setShatters_lossClass`: the loss class shatters no larger finite sets than `C`.
- `HasCountableWitness.lossClass`, `IsSigmaCompactThresholdClass.lossClass`,
  `hasMeasurableDoubleSample_lossClass_of_countable`,
  `hasMeasurableDoubleSample_lossClass_of_countable_domain`: permissibility transfer bridges for
  `lossClass C`.
- `IsConsistent.ae_not_isEpsNet_of_lt_error`: a consistent learner with error above `ε` on a
  realizable sample witnesses that the sample is not an ε-net for the loss class.
- `IsConsistent.measure_pi_lt_error_mul_two_pow_le_of_hasMeasurableDoubleSample`,
  `IsConsistent.measure_pi_lt_error_mul_two_pow_le`: the tail bound
  `D^m {error D (A S) > ε} * 2 ^ ⌈εm/2⌉ ≤ 2 Π_C(2m)` when `8 ≤ εm`.
- `IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample`,
  `IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le`: **the VC upper bound** for consistent
  learners, with the explicit sample size `vcSampleSize d ε δ`.
- `isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample`,
  `isPACLearnerFor_realizableDistributions_of_vcSampleSize_le`: the corresponding
  `IsPACLearnerFor` statement.
- `sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample`,
  `sampleComplexity_realizableDistributions_le_of_hasFiniteVCDim`: the realizable sample
  complexity of a class of finite VC dimension is at most `⌈vcSampleSize (vcDim C) ε δ⌉`.
- `isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample`,
  `isPACLearnable_realizableDistributions_of_hasFiniteVCDim`: every permissible (or
  countable-domain) class of finite VC dimension is PAC learnable in the realizable setting.

## References

* [A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis dimension*][BlumerEhrenfeuchtHausslerWarmuth1989]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

/-- The *loss class* of a concept class `C` with decidable label equality: for each `h ∈ C`, the
indicator of the labeled examples `(x, y)` that `h` misclassifies. -/
def lossClass [DecidableEq β] (C : ConceptClass α β) : ConceptClass (α × β) Bool :=
  (fun h p => decide (h p.1 ≠ p.2)) '' C

theorem mem_lossClass [DecidableEq β] {C : ConceptClass α β} {f : α × β → Bool} :
    f ∈ lossClass C ↔ ∃ h ∈ C, (fun p : α × β => decide (h p.1 ≠ p.2)) = f := by
  rw [lossClass, Set.mem_image]

/-- Passing to the loss class does not increase the growth function: the misclassification
pattern on labeled points is determined by the labeling of their domain points. -/
theorem growthFunction_lossClass_le (C : ConceptClass α Bool) (m : ℕ) :
    growthFunction (lossClass C) m ≤ growthFunction C m := by
  refine growthFunction_le fun x => ?_
  have hsub : restriction (lossClass C) x ⊆
      (fun v i => decide (v i ≠ (x i).2)) '' restriction C (fun i => (x i).1) := by
    intro w hw
    obtain ⟨_, ⟨h, hh, rfl⟩, hw⟩ := mem_restriction.1 hw
    exact ⟨fun i => h (x i).1, mem_restriction.2 ⟨h, hh, fun _ => rfl⟩, funext hw⟩
  calc (restriction (lossClass C) x).ncard
      ≤ ((fun v i => decide (v i ≠ (x i).2)) '' restriction C (fun i => (x i).1)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (restriction C (fun i => (x i).1)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ growthFunction C m := ncard_restriction_le_growthFunction C _

/-- The loss class shatters no larger finite sets than `C`: two labeled points of a set shattered
by `lossClass C` have distinct domain points, and their domain points are shattered by `C`. -/
theorem card_le_of_setShatters_lossClass {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (W : Finset (α × Bool))
    (hW : SetShatters (lossClass C) ↑W) : W.card ≤ d := by
  classical
  -- Two points of `W` with the same domain point would have to be misclassified together.
  have hinj : Set.InjOn Prod.fst (W : Set (α × Bool)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq (rfl : x = x')
    by_contra hne
    have hyy : y ≠ y' := fun h => hne (by rw [h])
    obtain ⟨f, hf, hfW⟩ := hW {(x, y), (x, y')}
      (Set.insert_subset_iff.2 ⟨hp, Set.singleton_subset_iff.2 hq⟩)
    obtain ⟨h, -, rfl⟩ := mem_lossClass.1 hf
    have h1 : (x, y) ∈ ({(x, y), (x, y')} : Set (α × Bool)) := Set.mem_insert_self _ _
    have h2 : (x, y') ∈ ({(x, y), (x, y')} : Set (α × Bool)) := Set.mem_insert_of_mem _ rfl
    rw [← hfW] at h1 h2
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq] at h1 h2
    have ha : h x ≠ y := h1.1
    have hb : h x ≠ y' := h2.1
    cases hx : h x <;> cases y <;> cases y' <;> simp_all
  -- The domain points of `W` are shattered by `C`.
  have hsh : SetShatters C ↑(W.image Prod.fst) := by
    intro U hU
    obtain ⟨f, hf, hfW⟩ := hW {p | p ∈ W ∧ decide (p.1 ∈ U) ≠ p.2} fun p hp => hp.1
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    have hlab : ∀ p ∈ W, h p.1 = decide (p.1 ∈ U) := by
      rintro ⟨a, y⟩ hp
      have key : h a ≠ y ↔ decide (a ∈ U) ≠ y := by
        have := congrArg ((a, y) ∈ ·) hfW
        simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          decide_eq_true_eq, Finset.mem_coe, Set.mem_ofPred_eq] at this
        simpa [hp] using this
      revert key
      cases h a <;> cases y <;> cases decide (a ∈ U) <;> simp
    refine ⟨h, hh, ?_⟩
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hha, p, hp, rfl⟩
      rwa [hlab p hp, decide_eq_true_eq] at hha
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hU ha))
      exact ⟨by
        rw [hlab p hp, decide_eq_true_eq]
        exact ha, p, hp, rfl⟩
  calc W.card = (W.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ d := hC _ hsh

variable [MeasurableSpace α]

/-! ### Permissibility transfer to `lossClass` -/

/-- Countable witnesses transfer from a binary class `C` to its loss class `lossClass C`. -/
theorem HasCountableWitness.lossClass {C : ConceptClass α Bool} (hC : HasCountableWitness C) :
    HasCountableWitness (PACLearning.lossClass C) := by
  obtain ⟨C₀, hC₀sub, hC₀count, hC₀res⟩ := hC.exists_countable_restriction
  have hloss_eq : PACLearning.lossClass C₀ = (fun h p => decide (h p.1 ≠ p.2)) '' C₀ :=
    Set.ext fun _ => mem_lossClass
  refine ⟨?_, PACLearning.lossClass C₀, ?_, hloss_eq ▸ hC₀count.image _, fun m p w hw => ?_⟩
  · intro f hf
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    exact (measurable_of_countable (fun b : Bool × Bool => decide (b.1 ≠ b.2))).comp
      (((hC.measurable h hh).comp measurable_fst).prodMk measurable_snd)
  · intro f hf
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    exact mem_lossClass.2 ⟨h, hC₀sub hh, rfl⟩
  · obtain ⟨f, hf, hpw⟩ := mem_restriction.1 hw
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    obtain ⟨h₀, hh₀, hh₀eq⟩ := mem_restriction.1
      (hC₀res m (fun i => (p i).1) (mem_restriction.2 ⟨h, hh, fun _ => rfl⟩))
    exact mem_restriction.2 ⟨_, mem_lossClass.2 ⟨h₀, hh₀, rfl⟩,
      fun i => by simpa [hh₀eq i] using hpw i⟩

/-- For any label type with measurable equality, the loss class of a countable class of measurable
concepts has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_of_countable [MeasurableSpace β] [MeasurableEq β]
    [DecidableEq β] {C : ConceptClass α β} (hCcount : C.Countable)
    (hCmeas : ∀ h ∈ C, Measurable h) :
    HasMeasurableDoubleSample (lossClass C) := by
  have hloss_eq : lossClass C = (fun h p => decide (h p.1 ≠ p.2)) '' C :=
    Set.ext fun _ => mem_lossClass
  refine hasMeasurableDoubleSample_of_countable (hloss_eq ▸ hCcount.image _) ?_
  intro f hf
  obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert (measurableSet_misclassified (hCmeas h hh)).compl using 1
    ext p
    simp
  · convert measurableSet_misclassified (hCmeas h hh) using 1
    ext p
    simp

/-- Zero-cost compatibility bridge: on a countable domain and label space with measurable
singletons, the loss class of any concept class has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_of_countable_domain [MeasurableSingletonClass α]
    [Countable α] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] [DecidableEq β]
    (C : ConceptClass α β) :
    HasMeasurableDoubleSample (lossClass C) :=
  hasMeasurableDoubleSample_of_countable_domain (lossClass C)

/-- Being a σ-compact Carathéodory threshold class transfers from a binary concept class `C` to
its loss class `lossClass C`. -/
theorem IsSigmaCompactThresholdClass.lossClass {C : ConceptClass α Bool}
    (hC : IsSigmaCompactThresholdClass C) :
    IsSigmaCompactThresholdClass (PACLearning.lossClass C) := by
  obtain ⟨Θ, _, K, p, Φ, eval, hK, hcont, hmeas, heval, rfl⟩ :=
    isSigmaCompactThresholdClass_iff.1 hC
  refine isSigmaCompactThresholdClass_iff.2
    ⟨Θ, inferInstance, K, p, fun t j q => Φ t j q.1, fun q v => decide (eval q.1 v ≠ q.2),
    hK, fun n j q => hcont n j q.1, fun t j => (hmeas t j).comp measurable_fst, fun v => ?_, ?_⟩
  · exact (measurable_of_countable (fun b : Bool × Bool => decide (b.1 ≠ b.2))).comp
      (((heval v).comp measurable_fst).prodMk measurable_snd)
  · ext f
    simp only [mem_lossClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨n, t, ht, rfl⟩, rfl⟩
      exact ⟨n, t, ht, rfl⟩
    · rintro ⟨n, t, ht, rfl⟩
      exact ⟨_, ⟨n, t, ht, rfl⟩, rfl⟩

/-! ### Consistent learners and measurable VC upper bounds -/

/-- Under a distribution realizable by `C`, a consistent learner whose output has error greater
than `ε` almost surely witnesses that the sample is not an ε-net for the loss class of `C`. -/
theorem IsConsistent.ae_not_isEpsNet_of_lt_error [MeasurableSpace β] [DecidableEq β]
    {C : ConceptClass α β} {m : ℕ} {A : Learner α β m} (hA : IsConsistent A C)
    {D : Measure (α × β)} [SigmaFinite D] (hD : IsRealizableBy D C) (ε : ℝ) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D),
      ENNReal.ofReal ε < error D (A S) → ¬ IsEpsNet D (lossClass C) ε S := by
  filter_upwards [hA.ae_mem_versionSpace hD] with S ⟨hAC, hAS⟩ hlt hnet
  obtain ⟨i, hi⟩ := hnet _ ⟨A S, hAC, rfl⟩
    (by simpa only [error, decide_eq_true_eq] using le_of_lt hlt)
  simp [hAS i] at hi

/-- **VC tail bound for consistent learners** on an arbitrary measurable domain: if `lossClass C`
has measurable double-sample events, `D` is realizable by `C`, and `8 ≤ εm`, then a consistent
learner's output has error greater than `ε` with probability at most
`2 Π_C(2m) / 2 ^ ⌈εm/2⌉`. -/
theorem IsConsistent.measure_pi_lt_error_mul_two_pow_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {m : ℕ}
    {A : Learner α Bool m} (hA : IsConsistent A C) {D : Measure (α × Bool)}
    [IsProbabilityMeasure D] (hD : IsRealizableBy D C) {ε : ℝ} (hm : 8 ≤ ε * m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} *
        2 ^ ⌈ε * m / 2⌉₊ ≤ 2 * growthFunction C (m + m) := by
  have hle : (growthFunction (lossClass C) (m + m) : ℝ≥0∞) ≤ growthFunction C (m + m) := by
    exact_mod_cast growthFunction_lossClass_le C _
  calc Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} * 2 ^ ⌈ε * m / 2⌉₊
      ≤ Measure.pi (fun _ : Fin m => D) {S | ¬ IsEpsNet D (lossClass C) ε S} *
          2 ^ ⌈ε * m / 2⌉₊ := by
        gcongr ?_ * _
        exact measure_mono_ae (hA.ae_not_isEpsNet_of_lt_error hD ε)
    _ ≤ 2 * growthFunction (lossClass C) (m + m) :=
        measure_pi_not_isEpsNet_mul_two_pow_le_of_hasMeasurableDoubleSample D hCmeas hm
    _ ≤ 2 * growthFunction C (m + m) := by gcongr

/-- **The VC upper bound for consistent learners** on an arbitrary measurable domain
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1; ShalevShwartzBenDavid2014, Section 28.3,
Theorem 28.4]: if `lossClass C` has measurable double-sample events, every finite set shattered by
`C` has at most `d` points, `D` is realizable by `C`, `A` is consistent with `C`, and
`m ≥ (8 / ε) (d log (48 / ε) + log (4 / δ))`, then the output of `A` on `m` i.i.d. examples has
error greater than `ε` with probability at most `δ`. -/
theorem IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {A : Learner α Bool m}
    (hA : IsConsistent A C) {D : Measure (α × Bool)} [IsProbabilityMeasure D]
    (hD : IsRealizableBy D C) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : vcSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} ≤
      ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨h8, hgrowth⟩ := growthFunction_le_of_vcSampleSize_le hC hε hε1 hδ hδ1.le hm
    have hloss : (growthFunction (lossClass C) (m + m) : ℝ) ≤ growthFunction C (m + m) := by
      exact_mod_cast growthFunction_lossClass_le C _
    calc Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)}
        ≤ Measure.pi (fun _ : Fin m => D) {S | ¬ IsEpsNet D (lossClass C) ε S} :=
          measure_mono_ae (hA.ae_not_isEpsNet_of_lt_error hD ε)
      _ ≤ ENNReal.ofReal δ :=
          measure_pi_not_isEpsNet_le_of_growthFunction_le_of_hasMeasurableDoubleSample D hCmeas h8
            (by linarith)
  · have hemp : {S : LabeledSample α Bool m | ENNReal.ofReal ε < error D (A S)} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (prob_le_one (μ := D)).trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hε1.le)
    rw [hemp, measure_empty]
    exact bot_le

/-- **The VC upper bound for realizable PAC learning** on an arbitrary measurable domain
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1; ShalevShwartzBenDavid2014, Theorem 28.4]:
under `HasMeasurableDoubleSample (lossClass C)`, a class whose shattered finite sets have at most
`d` points is `(ε, δ)`-PAC learnable over the distributions it realizes from
`m ≥ (8 / ε) (d log (48 / ε) + log (4 / δ))` examples, by any consistent learner (by any learner
at all if the class is empty, since then no distribution is realizable). -/
theorem isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hm : vcSampleSize d ε.val δ.val ≤ m) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact isPACLearnerFor_realizableDistributions_empty (fun _ _ => false) ε δ
  obtain ⟨A, hA⟩ := exists_isConsistent (m := m) hne
  refine ⟨A, fun D _ hD => ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal, IsRealizableBy.optimalError_eq_zero hD, zero_add] using
    hA.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample hCmeas hC hD
      (by exact_mod_cast ε.property.1) (by exact_mod_cast δ.property.1) hm

/-- The realizable sample complexity of a class of finite VC dimension on an arbitrary measurable
domain under `HasMeasurableDoubleSample (lossClass C)` is at most
`⌈(8 / ε) (vcDim C log (48 / ε) + log (4 / δ))⌉`. -/
theorem sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
      ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ :=
  Nat.sInf_le
    (isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
      hCmeas (fun _ hW => hW.card_le_vcDim hC) (Nat.le_ceil _))

/-- **Finite VC dimension implies realizable PAC learnability** on an arbitrary measurable domain
under `HasMeasurableDoubleSample (lossClass C)`
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1]. -/
theorem isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : IsPACLearnable C (realizableDistributions C) := by
  intro ε δ
  obtain ⟨d, hd⟩ := hasFiniteVCDim_iff.1 hC
  exact ⟨_, isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    hCmeas hd (Nat.le_ceil _)⟩

/-! ### Countable-domain corollaries -/

variable [MeasurableSingletonClass α] [Countable α]

/-- **VC tail bound for consistent learners** on a countable domain: under a distribution
realizable by `C`, if `8 ≤ εm` then a consistent learner's output has error greater than `ε` with
probability at most `2 Π_C(2m) / 2 ^ ⌈εm/2⌉`. -/
theorem IsConsistent.measure_pi_lt_error_mul_two_pow_le {C : ConceptClass α Bool} {m : ℕ}
    {A : Learner α Bool m} (hA : IsConsistent A C) {D : Measure (α × Bool)}
    [IsProbabilityMeasure D] (hD : IsRealizableBy D C) {ε : ℝ} (hm : 8 ≤ ε * m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} *
        2 ^ ⌈ε * m / 2⌉₊ ≤ 2 * growthFunction C (m + m) :=
  hA.measure_pi_lt_error_mul_two_pow_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hD hm

/-- **The VC upper bound for consistent learners** on a countable domain
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1; ShalevShwartzBenDavid2014, Section 28.3]: if
every finite set shattered by `C` has at most `d` points, `D` is realizable by `C`, `A` is
consistent with `C`, and `m ≥ (8 / ε) (d log (48 / ε) + log (4 / δ))`, then the output of `A` on
`m` i.i.d. examples has error greater than `ε` with probability at most `δ`. -/
theorem IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {A : Learner α Bool m}
    (hA : IsConsistent A C) {D : Measure (α × Bool)} [IsProbabilityMeasure D]
    (hD : IsRealizableBy D C) {ε δ : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (hδ : 0 < δ) (_hδ1 : δ ≤ 1)
    (hm : vcSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} ≤
      ENNReal.ofReal δ :=
  hA.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hC hD hε hδ hm

/-- **The VC upper bound for realizable PAC learning** on a countable domain
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1]: a class whose shattered finite sets have at
most `d` points is `(ε, δ)`-PAC learnable over the distributions it realizes from
`m ≥ (8 / ε) (d log (48 / ε) + log (4 / δ))` examples, by any consistent learner (by any learner
at all if the class is empty, since then no distribution is realizable). -/
theorem isPACLearnerFor_realizableDistributions_of_vcSampleSize_le {C : ConceptClass α Bool}
    {d : ℕ} (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hm : vcSampleSize d ε.val δ.val ≤ m) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) :=
  isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hC hm

/-- The realizable sample complexity of a class of finite VC dimension on a countable domain is at
most `⌈(8 / ε) (vcDim C log (48 / ε) + log (4 / δ))⌉`. -/
theorem sampleComplexity_realizableDistributions_le_of_hasFiniteVCDim {C : ConceptClass α Bool}
    (hC : HasFiniteVCDim C) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
      ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ :=
  sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hC ε δ

/-- **Finite VC dimension implies realizable PAC learnability** on a countable domain
[BlumerEhrenfeuchtHausslerWarmuth1989, Theorem 2.1]. -/
theorem isPACLearnable_realizableDistributions_of_hasFiniteVCDim {C : ConceptClass α Bool}
    (hC : HasFiniteVCDim C) : IsPACLearnable C (realizableDistributions C) :=
  isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C) hC

end Cslib.MachineLearning.PACLearning
