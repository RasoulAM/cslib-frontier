/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.ZetaValues

/-! # Structural risk minimization

A class `H` has *uniform convergence rate* `ε` over a family `𝒟` of distributions if, for every
`D ∈ 𝒟`, sample size `m > 0` and confidence `δ > 0`, a sample of `m` i.i.d. examples is
`ε m δ`-representative for `H` with probability at least `1 - δ`; with `ε m δ → 0` as `m → ∞`
this is the uniform convergence property of [ShalevShwartzBenDavid2014, Definition 4.3], with an
explicit rate instead of a sample complexity. Structural risk minimization (SRM) handles a class
`⋃ i, H i` that is a countable union of classes `H i` with rates `ε i`. A *weighting* `w` of the
indices (positive weights with `∑ w i ≤ 1`) splits the confidence `δ` among the classes, and a
union bound gives
[ShalevShwartzBenDavid2014, Theorem 7.4]: with probability at least `1 - δ`, every `h ∈ H i`
satisfies `|L_S(h) - L_D(h)| ≤ ε i m (w i · δ)`. The SRM rule outputs a hypothesis minimizing the
resulting bound `L_S(h) + ε i m (w i · δ)` over all pairs `(i, h)` with `h ∈ H i`. With the same
probability its error is at most `L_D(h) + 2 ε i m (w i · δ)` for every `i` and `h ∈ H i`, the
excess-risk guarantee behind [ShalevShwartzBenDavid2014, Theorem 7.5].

The bounds hold for arbitrary measurable domain and label spaces, and the union bound needs no
measurability of the failure events. The SRM rule here ranges over pairs `(i, h)` and charges each
`h` the smallest bound of a class containing it; [ShalevShwartzBenDavid2014, Section 7.2] charges
`h` the bound of the first class containing it, which coincides when the bounds grow with `i`.
Learners are semantic maps: no running time is claimed.

## Main definitions

- `Weighting ι`: positive weights on `ι` with sum at most `1`, including `Weighting.geometric` and
  the Basel weighting `Weighting.basel` (`n ↦ 6 / (π · (n + 1))²`).
- `HasUniformConvergenceRate H 𝒟 ε`: `H` has uniform convergence rate `ε` over `𝒟`.
- `ucSampleComplexity H 𝒟 ε δ`: the `ℕ∞`-valued uniform convergence sample complexity
  `m^{UC}_H(ε, δ)` [ShalevShwartzBenDavid2014, Definition 4.3] (`⊤` when no finite threshold
  exists).
- `ucRate H 𝒟 m δ`: for `m > 0`, the pointwise minimal nonnegative uniform-convergence accuracy at
  fixed `(m, δ)` (taking `sInf` over `{1}` union all qualifying nonnegative accuracies; at `m = 0`
  and `δ < 1`, this falls back to `1` when `𝒟` contains a probability measure and equals `0` when
  `𝒟` contains no probability measure, in particular when `𝒟 = ∅`). By
  `ucRate_le_of_ucSampleComplexity_le`, `ucRate H 𝒟 m δ` is bounded above by every nonnegative `ε`
  with `ucSampleComplexity H 𝒟 ε δ ≤ m` (forcing `0 < m`), and hence by the infimum over those
  Lean candidates `{ε ≥ 0 : ucSampleComplexity H 𝒟 ε δ ≤ m}` when that set is nonempty. By
  contrast, [ShalevShwartzBenDavid2014, Section 7.2, Equation (7.1), p. 86] defines a minimum over
  accuracies `ε ∈ (0, 1)` (with `δ ∈ (0, 1)`) and specifies neither the extended `ε ≥ 0` domain nor
  the `m = 0` fallback; accordingly, `ucRate_le_of_ucSampleComplexity_le` bounds `ucRate H 𝒟 m δ`
  above by that Equation (7.1) minimum over `ε ∈ (0, 1)` whenever it exists and satisfies the Lean
  sample-size premise, keeping the `ε ≥ 0` extension and `m = 0` fallback separate from
  Equation (7.1).
- `IsSRM A H pen`: on every sample, `A` outputs a minimizer of `L_S(h) + pen i` over `h ∈ H i`.

## Main results

- `Weighting.tsum_basel`: the Basel weights sum to `1`.
- `Weighting.measure_pi_exists_not_isRepresentative_le`: the SRM uniform bound (Theorem 7.4) in
  representativeness form.
- `Weighting.measure_pi_exists_lt_error_le`: its one-sided form `L_D(h) ≤ L_S(h) + ε i m (w i · δ)`.
- `isRepresentative_one`, `ucSampleComplexity_pos`, `hasUniformConvergenceRate_ucRate`,
  `ucRate_mono`, `ucRate_le_of_ucSampleComplexity_le`: every nonempty sample is `1`-representative,
  `ucSampleComplexity` is positive, and `ucRate` is an attained uniform convergence rate that is
  monotone in the class, antitone in `δ`, and bounded by `ε` whenever
  `ucSampleComplexity H 𝒟 ε δ ≤ m`.
- `hasUniformConvergenceRate_finset`, `hasUniformConvergenceRate_singleton`: Hoeffding rates
  `√(log (2 |H| / δ) / (2 m))` for finite classes and `√(log (2 / δ) / (2 m))` for one hypothesis.
- `IsSRM.measure_pi_exists_lt_error_le`: the excess-risk guarantee of the SRM rule.
- `exists_isSRM`, `exists_isSRM_of_monotone`: an SRM learner exists when the penalties tend to
  infinity along the cofinite filter, or on `ℕ` whenever the penalties are monotone.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Weightings -/

/-- A *weighting* of a type `ι`: positive real weights with sum at most `1`
[ShalevShwartzBenDavid2014, Section 7.2]. SRM spends confidence `w i · δ` on the `i`-th class. The
weights are positive so that each class receives a nonzero share of the confidence. -/
structure Weighting (ι : Type*) where
  /-- The weight of each index. -/
  toFun : ι → ℝ
  /-- Every weight is positive. -/
  pos : ∀ i, 0 < toFun i
  /-- The weights are summable. -/
  summable : Summable toFun
  /-- The weights sum to at most `1`. -/
  tsum_le_one : ∑' i, toFun i ≤ 1

namespace Weighting

variable {ι κ : Type*}

instance : CoeFun (Weighting ι) fun _ => ι → ℝ := ⟨toFun⟩

/-- The geometric weighting `n ↦ 2⁻¹ ^ (n + 1)` of `ℕ`, whose weights sum to `1`. -/
noncomputable def geometric : Weighting ℕ where
  toFun n := (1 / 2 : ℝ) ^ (n + 1)
  pos n := by positivity
  summable := summable_geometric_two.mul_left (1 / 2) |>.congr fun n => by ring
  tsum_le_one := by
    rw [show (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => 1 / 2 * (1 / 2) ^ n from
      funext fun n => by ring, tsum_mul_left, tsum_geometric_two]
    norm_num

@[simp] theorem geometric_apply (n : ℕ) : geometric n = (1 / 2 : ℝ) ^ (n + 1) := by
  unfold geometric
  rfl

/-- Euler's Basel identity in normalized form: `∑' n : ℕ, 6 / (π · (n + 1))² = 1`. -/
private theorem hasSum_basel : HasSum (fun n : ℕ => 6 / (Real.pi * (n + 1)) ^ 2) 1 := by
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hconst : 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 := by field_simp [hpi]
  rw [← hconst]
  refine (h1.mul_left (6 / Real.pi ^ 2)).congr_fun fun n => ?_
  push_cast
  field_simp [hpi]

/-- The Basel weighting `n ↦ 6 / (π · (n + 1))²` of `ℕ`, the 0-indexed version of
`w(n) = 6 / (π² n²)` (`n ≥ 1`), whose weights sum to `1`
[ShalevShwartzBenDavid2014, Theorem 7.5, pp. 87-88]. -/
noncomputable def basel : Weighting ℕ where
  toFun n := 6 / (Real.pi * (n + 1)) ^ 2
  pos n := by positivity
  summable := hasSum_basel.summable
  tsum_le_one := hasSum_basel.tsum_eq.le

@[simp] theorem basel_apply (n : ℕ) : basel n = 6 / (Real.pi * (n + 1)) ^ 2 := by
  unfold basel
  rfl

/-- The Basel weights sum to `1`. -/
theorem tsum_basel : ∑' n : ℕ, basel n = 1 :=
  hasSum_basel.tsum_eq

/-- Pull a weighting back along an injection. -/
noncomputable def comap (w : Weighting κ) {e : ι → κ} (he : e.Injective) :
    Weighting ι where
  toFun i := w (e i)
  pos i := w.pos (e i)
  summable := w.summable.comp_injective he
  tsum_le_one := (tsum_comp_le_tsum_of_inj w.summable (fun i => (w.pos i).le) he).trans
    w.tsum_le_one

@[simp] theorem comap_apply (w : Weighting κ) {e : ι → κ} (he : e.Injective) (i : ι) :
    w.comap he i = w (e i) := by
  unfold comap
  rfl

/-- Every countable type has a weighting. -/
theorem nonempty [Countable ι] : Nonempty (Weighting ι) :=
  ⟨geometric.comap (Classical.choose_spec (exists_injective_nat ι))⟩

/-- Weights tend to `0` along the cofinite filter. -/
theorem tendsto_cofinite_zero (w : Weighting ι) : Tendsto w cofinite (𝓝 0) :=
  w.summable.tendsto_cofinite_zero

end Weighting

/-! ### Uniform convergence rates -/

section Rates

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]

/-- The class `H` has *uniform convergence rate* `ε` over the family `𝒟`: for every probability
measure `D ∈ 𝒟`, sample size `m > 0` and confidence `δ > 0`, `m` i.i.d. examples from `D` fail to
be `ε m δ`-representative for `H` with probability at most `δ`. On its own this is weak: for the
0-1 loss every rate `ε ≥ 1` qualifies. The uniform convergence property of
[ShalevShwartzBenDavid2014, Definition 4.3], a finite sample complexity `m_H(ε, δ)`, is a rate
with `ε m δ → 0` as `m → ∞` for every `δ > 0`, the extra hypothesis of
`isNonuniformLearnable_iUnion`. -/
@[expose] def HasUniformConvergenceRate (H : ConceptClass α β) (𝒟 : Set (Measure (α × β)))
    (ε : ℕ → ℝ → ℝ) : Prop :=
  ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 → ∀ m, 0 < m → ∀ δ : ℝ, 0 < δ →
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H (ε m δ) S} ≤ ENNReal.ofReal δ

/-- A rate can be replaced by a pointwise larger one. -/
theorem HasUniformConvergenceRate.mono {H : ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    {ε ε' : ℕ → ℝ → ℝ} (hH : HasUniformConvergenceRate H 𝒟 ε) (hε : ∀ m δ, ε m δ ≤ ε' m δ) :
    HasUniformConvergenceRate H 𝒟 ε' := by
  intro D _ hD m hm δ hδ
  exact (measure_mono fun _ hS => mt (fun hrep => hrep.mono (hε m δ)) hS).trans
    (hH D hD m hm δ hδ)

/-- Every nonempty labeled sample is `1`-representative for the 0-1 loss. -/
theorem isRepresentative_one (D : Measure (α × β)) [IsProbabilityMeasure D]
    (H : ConceptClass α β) {m : ℕ} (hm : 0 < m) (S : LabeledSample α β m) :
    IsRepresentative D H 1 S := ⟨hm, ‹_›, fun h _ => by
  have h1 : (empiricalMiscount h S : ℝ) / m ≤ 1 :=
    div_le_one_of_le₀
      (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))
      (Nat.cast_nonneg m)
  have h2 : (error D h).toReal ≤ 1 := by
    simpa only [error, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := D) (s := {p | h p.1 ≠ p.2}))
  exact abs_sub_le_iff.mpr
    ⟨by linarith [ENNReal.toReal_nonneg (a := error D h)],
     by linarith [show (0 : ℝ) ≤ (empiricalMiscount h S : ℝ) / m by positivity]⟩⟩

private theorem measure_pi_not_isRepresentative_one (D : Measure (α × β)) [IsProbabilityMeasure D]
    (H : ConceptClass α β) {m : ℕ} (hm : 0 < m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H 1 S} = 0 := by
  have hemp : {S : LabeledSample α β m | ¬ IsRepresentative D H 1 S} = ∅ :=
    Set.eq_empty_of_forall_notMem fun S hS => hS (isRepresentative_one D H hm S)
  simp only [hemp, measure_empty]

/-- The *uniform convergence sample complexity* `m^{UC}_H(ε, δ)` of `H` over `𝒟`
[ShalevShwartzBenDavid2014, Definition 4.3, p. 54]: the least positive sample size `m₀` (in `ℕ∞`,
equal to `⊤` when no finite threshold exists) such that for every `m ≥ m₀` and every `D ∈ 𝒟`,
`m` i.i.d. examples fail to be `ε`-representative for `H` with probability at most `δ`. -/
@[expose] noncomputable def ucSampleComplexity (H : ConceptClass α β)
    (𝒟 : Set (Measure (α × β))) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (m₀ : ℕ) (_ : 0 < m₀ ∧ ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H ε S} ≤ ENNReal.ofReal δ),
    (m₀ : ℕ∞)

/-- `ucSampleComplexity` is always positive (either a positive natural number or `⊤`). -/
theorem ucSampleComplexity_pos (H : ConceptClass α β) (𝒟 : Set (Measure (α × β))) (ε δ : ℝ) :
    (0 : ℕ∞) < ucSampleComplexity H 𝒟 ε δ :=
  lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) <|
    le_iInf fun _ => le_iInf fun h => by exact_mod_cast h.1

/-- The pointwise infimum of `{1}` together with all nonnegative accuracies `ε` such that `m`
i.i.d. examples fail to be `ε`-representative for `H` with probability at most `δ` under every
probability measure `D ∈ 𝒟`. For `m > 0`, `1` already satisfies the tail bound by
`isRepresentative_one`, so `ucRate H 𝒟 m δ` is the minimal nonnegative uniform-convergence
accuracy `ε_H(m, δ)` at `(m, δ)`. At `m = 0` and `δ < 1`, no accuracy satisfies the tail bound on
any probability measure (since `IsRepresentative` requires `0 < m`), so including `1` yields the
fallback `1` whenever `𝒟` contains a probability measure; if `𝒟` contains no probability measure
(in particular `𝒟 = ∅`), every nonnegative accuracy satisfies the tail condition vacuously and the
infimum is `0`. For every nonnegative `ε` with `ucSampleComplexity H 𝒟 ε δ ≤ m` (which forces
`0 < m` via `ucSampleComplexity_pos`), `ucRate_le_of_ucSampleComplexity_le` bounds `ucRate H 𝒟 m δ`
above by `ε`, and hence by the infimum over those Lean candidates
`{ε ≥ 0 : ucSampleComplexity H 𝒟 ε δ ≤ m}` when that set is nonempty. By contrast,
[ShalevShwartzBenDavid2014, Section 7.2, Equation (7.1), p. 86] defines a minimum over accuracies
`ε ∈ (0, 1)` (with `δ ∈ (0, 1)`) and specifies neither this extended `ε ≥ 0` domain nor the `m = 0`
fallback. Consequently, `ucRate_le_of_ucSampleComplexity_le` bounds `ucRate H 𝒟 m δ` above by
Equation (7.1)'s minimum over `ε ∈ (0, 1)` whenever that minimum exists and satisfies the Lean
sample-size premise, while the `ε ≥ 0` extension and `m = 0` fallback remain separate from
Equation (7.1). -/
@[expose] noncomputable def ucRate (H : ConceptClass α β) (𝒟 : Set (Measure (α × β)))
    (m : ℕ) (δ : ℝ) : ℝ :=
  sInf ({1} ∪ {ε : ℝ | 0 ≤ ε ∧ ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H ε S} ≤ ENNReal.ofReal δ})

/-- `ucRate H 𝒟` attains its defining infimum by continuity of measure from below, so it is itself
a valid uniform convergence rate for `H` over `𝒟`
[ShalevShwartzBenDavid2014, Equation (7.1), p. 86]. -/
theorem hasUniformConvergenceRate_ucRate (H : ConceptClass α β) (𝒟 : Set (Measure (α × β))) :
    HasUniformConvergenceRate H 𝒟 (ucRate H 𝒟) := by
  intro D _ hD m hm δ _
  let s : ℕ → Set (LabeledSample α β m) :=
    fun k => {S | ¬ IsRepresentative D H (ucRate H 𝒟 m δ + 1 / (k + 1 : ℝ)) S}
  have hs_mono : Monotone s := fun j k hjk S hS hrep => hS <| hrep.mono <| by
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    linarith
  have hs_union : ⋃ k, s k = {S | ¬ IsRepresentative D H (ucRate H 𝒟 m δ) S} := by
    ext S
    simp only [Set.mem_iUnion, s, Set.mem_ofPred_eq, IsRepresentative, hm, ‹IsProbabilityMeasure D›,
      true_and, not_forall, not_le]
    refine ⟨fun ⟨k, h, hh, hlt⟩ => ?_, fun ⟨h, hh, hlt⟩ => ?_⟩
    · have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      exact ⟨h, hh, by linarith⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact ⟨k, h, hh, by linarith⟩
  rw [← hs_union, hs_mono.measure_iUnion]
  refine iSup_le fun k => ?_
  have h1 : (1 : ℝ) ∈ {ε : ℝ | 0 ≤ ε ∧ ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H ε S} ≤ ENNReal.ofReal δ} :=
    ⟨zero_le_one, fun D _ _ => by rw [measure_pi_not_isRepresentative_one D H hm]; exact zero_le⟩
  obtain ⟨ε', hε'mem, hε'lt⟩ := exists_lt_of_csInf_lt ⟨1, Set.mem_union_left _ rfl⟩
    (lt_add_of_pos_right (ucRate H 𝒟 m δ) (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
  have hε' : ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H ε' S} ≤ ENNReal.ofReal δ :=
    hε'mem.elim (fun heq => heq ▸ h1.2) fun h => h.2
  exact (measure_mono (s := s k) (t := {S | ¬ IsRepresentative D H ε' S})
    fun _ hS hrep => hS (hrep.mono hε'lt.le)).trans (hε' D hD)

/-- `ucRate` is monotone in the concept class and antitone in confidence `δ`. -/
theorem ucRate_mono {H H' : ConceptClass α β} {𝒟 : Set (Measure (α × β))} {m : ℕ}
    {δ δ' : ℝ} (hHH' : H ⊆ H') (hδ : δ' ≤ δ) :
    ucRate H 𝒟 m δ ≤ ucRate H' 𝒟 m δ' := by
  refine csInf_le_csInf ⟨0, fun _ h => h.elim (fun heq => heq ▸ zero_le_one) fun h => h.1⟩
    ⟨1, Set.mem_union_left _ rfl⟩ (Set.union_subset_union_right _ fun ε ⟨hε0, hε⟩ =>
      ⟨hε0, fun D _ hD => ?_⟩)
  refine (measure_mono (s := {S | ¬ IsRepresentative D H ε S})
    (t := {S | ¬ IsRepresentative D H' ε S})
    fun _ hS hrep => hS ⟨hrep.1, hrep.2.1, fun h hh => hrep.2.2 h (hHH' hh)⟩).trans ?_
  exact (hε D hD).trans (ENNReal.ofReal_le_ofReal hδ)

/-- **Equation (7.1) monotonicity bridge** [ShalevShwartzBenDavid2014, Equation (7.1), p. 86]: if
`0 ≤ ε` and `ucSampleComplexity H 𝒟 ε δ ≤ m`, then `ucRate H 𝒟 m δ ≤ ε`. No prior
`HasUniformConvergence` hypothesis is needed because `ucSampleComplexity` returns `⊤` when no
finite threshold exists. -/
theorem ucRate_le_of_ucSampleComplexity_le {H : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} {ε δ : ℝ} (hε0 : 0 ≤ ε) {m : ℕ}
    (hm : ucSampleComplexity H 𝒟 ε δ ≤ (m : ℕ∞)) :
    ucRate H 𝒟 m δ ≤ ε := by
  have hex : ∃ m₀ ≤ m, 0 < m₀ ∧ ∀ m' ≥ m₀,
      ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
        Measure.pi (fun _ : Fin m' => D) {S | ¬ IsRepresentative D H ε S} ≤
          ENNReal.ofReal δ := by
    by_contra hno
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ucSampleComplexity H 𝒟 ε δ :=
      le_iInf fun m₀ => le_iInf fun hm₀ => by
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun h => hno ⟨m₀, h, hm₀⟩)
    exact absurd (Nat.cast_le.mp (hle.trans hm)) (by omega)
  obtain ⟨m₀, hm₀m, _, hrep⟩ := hex
  exact csInf_le ⟨0, fun _ h => h.elim (fun heq => heq ▸ zero_le_one) fun h => h.1⟩
    (Set.mem_union_right _ ⟨hε0, fun D _ hD => hrep m hm₀m D hD⟩)

/-- **Uniform convergence for a finite class**, rate form [ShalevShwartzBenDavid2014, Corollary
4.6]: a finite class `H` has uniform convergence rate `√(log (2 |H| / δ) / (2 m))` over all
distributions. -/
theorem hasUniformConvergenceRate_finset {H : Finset (α → β)}
    (hH : ∀ h ∈ H, MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    HasUniformConvergenceRate (H : Set (α → β)) Set.univ
      fun m δ => √(Real.log (2 * H.card / δ) / (2 * m)) := by
  intro D _ _ m hm δ hδ
  refine measure_pi_not_isRepresentative_le_of_log_le D hH hm (Real.sqrt_nonneg _) hδ ?_
  set L := Real.log (2 * H.card / δ)
  rcases le_or_gt L 0 with hL | hL
  · exact hL.trans (by positivity)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    rfl

/-- **Hoeffding's inequality as a rate**: one hypothesis with a measurable misclassification set
has uniform convergence rate `√(log (2 / δ) / (2 m))` over all distributions. -/
theorem hasUniformConvergenceRate_singleton {h : α → β}
    (hh : MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    HasUniformConvergenceRate {h} Set.univ fun m δ => √(Real.log (2 / δ) / (2 * m)) := by
  simpa using hasUniformConvergenceRate_finset (H := {h}) (by simpa using hh)

/-- The Hoeffding rate `√(log c / (2 m))` tends to `0` as `m → ∞`. -/
theorem tendsto_sqrt_log_div_two_mul_atTop (c : ℝ) :
    Tendsto (fun m : ℕ => √(Real.log c / (2 * m))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero, div_div] using
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log c / 2 : ℝ)).sqrt

end Rates

/-! ### The SRM rule -/

section Rule

variable {α β ι : Type*} [DecidableEq β]

/-- The learner `A` follows the *structural risk minimization* rule for the classes `H i` with
penalties `pen i` [ShalevShwartzBenDavid2014, Section 7.2]: on every sample `S`, it outputs a
hypothesis `h` of some class `H i` minimizing `L_S(h) + pen i` over all pairs `(i, h)` with
`h ∈ H i`. Choosing `pen i = ε i m (w i · δ)` makes `L_S(h) + pen i` the SRM bound. -/
@[expose] def IsSRM {m : ℕ} (A : Learner α β m) (H : ι → ConceptClass α β) (pen : ι → ℝ) : Prop :=
  ∀ S, ∃ i, A S ∈ H i ∧ ∀ j, ∀ h ∈ H j,
    (empiricalMiscount (A S) S : ℝ) / m + pen i ≤ (empiricalMiscount h S : ℝ) / m + pen j

/-- **Existence of an SRM learner.** If some class is nonempty and the penalties tend to infinity
along the cofinite filter, then every sample admits a minimizer of `L_S(h) + pen i`, so an SRM
learner exists. Only finitely many classes have penalty below any bound, and on each of them the
empirical miscount takes finitely many values. -/
theorem exists_isSRM {m : ℕ} {H : ι → ConceptClass α β} (hne : ∃ i, (H i).Nonempty)
    {pen : ι → ℝ} (hpen : Tendsto pen cofinite atTop) :
    ∃ A : Learner α β m, IsSRM A H pen := by
  classical
  obtain ⟨i₀, h₀, hh₀⟩ := hne
  have key (S : LabeledSample α β m) : ∃ i, ∃ g ∈ H i, ∀ j, ∀ h ∈ H j,
      (empiricalMiscount g S : ℝ) / m + pen i ≤ (empiricalMiscount h S : ℝ) / m + pen j := by
    set c := (empiricalMiscount h₀ S : ℝ) / m + pen i₀
    have hfin : {i | pen i ≤ c}.Finite :=
      (eventually_cofinite.1 (hpen.eventually (eventually_gt_atTop c))).subset
        fun _ hi => not_lt.2 hi
    -- Candidate pairs `(i, k)`: an index with small penalty and a miscount attained in `H i`.
    let P : Set (ι × ℕ) := {p | pen p.1 ≤ c ∧ p.2 ≤ m ∧ ∃ h ∈ H p.1, empiricalMiscount h S = p.2}
    have hmis (h : α → β) : empiricalMiscount h S ≤ m :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    have hP₀ : (i₀, empiricalMiscount h₀ S) ∈ P :=
      ⟨le_add_of_nonneg_left (by positivity), hmis h₀, h₀, hh₀, rfl⟩
    obtain ⟨⟨i, _⟩, ⟨-, -, g, hg, rfl⟩, hle⟩ := P.exists_min_image
      (fun p : ι × ℕ => (p.2 : ℝ) / m + pen p.1)
      ((hfin.prod (Set.finite_le_nat m)).subset fun p hp => ⟨hp.1, hp.2.1⟩) ⟨_, hP₀⟩
    refine ⟨i, g, hg, fun j h hh => ?_⟩
    by_cases hj : pen j ≤ c
    · exact hle (j, empiricalMiscount h S) ⟨hj, hmis h, h, hh, rfl⟩
    · calc (empiricalMiscount g S : ℝ) / m + pen i ≤ c := hle _ hP₀
        _ ≤ (empiricalMiscount h S : ℝ) / m + pen j := by
          linarith [not_le.1 hj, show (0 : ℝ) ≤ (empiricalMiscount h S : ℝ) / m by positivity]
  choose I g hg hmin using key
  exact ⟨g, fun S => ⟨I S, hg S, hmin S⟩⟩

/-- **Existence of an SRM learner for monotone penalties.** On a `ℕ`-indexed hierarchy with at
least one nonempty class, if the penalties are nondecreasing (`Monotone pen`), then an exact SRM
minimizer exists on every sample without requiring `pen` to diverge: for each attainable empirical
miscount `k ∈ {0, ..., m}`, the least index attaining `k` minimizes `pen`. -/
theorem exists_isSRM_of_monotone {m : ℕ} {H : ℕ → ConceptClass α β}
    (hne : ∃ n, (H n).Nonempty) {pen : ℕ → ℝ} (hpen : Monotone pen) :
    ∃ A : Learner α β m, IsSRM A H pen := by
  classical
  obtain ⟨n₀, h₀, hh₀⟩ := hne
  have key (S : LabeledSample α β m) : ∃ i, ∃ g ∈ H i, ∀ j, ∀ h ∈ H j,
      (empiricalMiscount g S : ℝ) / m + pen i ≤ (empiricalMiscount h S : ℝ) / m + pen j := by
    let idx (k : ℕ) : ℕ := sInf {n : ℕ | ∃ h ∈ H n, empiricalMiscount h S = k}
    let K : Finset ℕ :=
      (Finset.range (m + 1)).filter fun k => ∃ n, ∃ h ∈ H n, empiricalMiscount h S = k
    have hmis (h : α → β) : empiricalMiscount h S < m + 1 :=
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))
    have hKne : K.Nonempty :=
      ⟨empiricalMiscount h₀ S, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hmis h₀), n₀, h₀, hh₀, rfl⟩⟩
    obtain ⟨k₀, hk₀K, hk₀min⟩ := K.exists_min_image (fun k => (k : ℝ) / m + pen (idx k)) hKne
    obtain ⟨g, hg, hgk₀⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ h ∈ H n, empiricalMiscount h S = k₀})
      (Finset.mem_filter.1 hk₀K).2
    refine ⟨idx k₀, g, hg, fun j h hh => ?_⟩
    have hkK : empiricalMiscount h S ∈ K :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (hmis h), j, h, hh, rfl⟩
    have hidx : idx (empiricalMiscount h S) ≤ j := Nat.sInf_le ⟨h, hh, rfl⟩
    calc (empiricalMiscount g S : ℝ) / m + pen (idx k₀)
        = (k₀ : ℝ) / m + pen (idx k₀) := by rw [hgk₀]
      _ ≤ (empiricalMiscount h S : ℝ) / m + pen (idx (empiricalMiscount h S)) := hk₀min _ hkK
      _ ≤ (empiricalMiscount h S : ℝ) / m + pen j := add_le_add le_rfl (hpen hidx)
  choose I g hg hmin using key
  exact ⟨g, fun S => ⟨I S, hg S, hmin S⟩⟩

end Rule

/-! ### The SRM bound -/

section SRM

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β] [Countable ι]

/-- **The SRM bound** [ShalevShwartzBenDavid2014, Theorem 7.4], representativeness form: if each
class `H i` has uniform convergence rate `ε i` over `𝒟` and `w` is a weighting of the countable
index type, then for every `D ∈ 𝒟`, `m > 0` and `δ > 0`, with probability at least `1 - δ` the
sample is `ε i m (w i · δ)`-representative for every `H i` simultaneously. -/
theorem Weighting.measure_pi_exists_not_isRepresentative_le {H : ι → ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i)) (w : Weighting ι)
    (D : Measure (α × β)) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ i, ¬ IsRepresentative D (H i) (ε i m (w i * δ)) S} ≤ ENNReal.ofReal δ := by
  rw [ofPred_exists]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' i, Measure.pi (fun _ : Fin m => D)
        {S | ¬ IsRepresentative D (H i) (ε i m (w i * δ)) S}
      ≤ ∑' i, ENNReal.ofReal (w i * δ) :=
        tsum_le_tsum fun i => hH i D hD m hm _ (mul_pos (w.pos i) hδ)
    _ = ENNReal.ofReal (∑' i, w i * δ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => (mul_pos (w.pos i) hδ).le)
          (w.summable.mul_right δ)).symm
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_right]
        exact mul_le_of_le_one_left hδ.le w.tsum_le_one

/-- **The SRM bound** [ShalevShwartzBenDavid2014, Theorem 7.4]: with probability at least `1 - δ`,
every `h ∈ H i` has `L_D(h) ≤ L_S(h) + ε i m (w i · δ)`. -/
theorem Weighting.measure_pi_exists_lt_error_le {H : ι → ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i)) (w : Weighting ι)
    (D : Measure (α × β)) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ i, ∃ h ∈ H i,
          (empiricalMiscount h S : ℝ) / m + ε i m (w i * δ) < (error D h).toReal} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun S => ?_).trans
    (w.measure_pi_exists_not_isRepresentative_le hH D hD hm hδ)
  rintro ⟨i, h, hh, hlt⟩
  exact ⟨i, fun hrep => by linarith [(abs_le.1 (hrep.2.2 h hh)).1]⟩

/-- **Excess risk of SRM** [ShalevShwartzBenDavid2014, Theorem 7.5, proof]: an SRM learner whose
penalties dominate the rates `ε i m (w i · δ)` satisfies, with probability at least `1 - δ`,
`L_D(A S) ≤ L_D(h) + 2 pen i` for every `i` and every `h ∈ H i`. -/
theorem IsSRM.measure_pi_exists_lt_error_le {H : ι → ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i)) (w : Weighting ι)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {pen : ι → ℝ}
    (hpen : ∀ i, ε i m (w i * δ) ≤ pen i) {A : Learner α β m} (hA : IsSRM A H pen)
    (D : Measure (α × β)) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ i, ∃ h ∈ H i, (error D h).toReal + 2 * pen i < (error D (A S)).toReal} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun S => ?_).trans
    (w.measure_pi_exists_not_isRepresentative_le hH D hD hm hδ)
  rintro ⟨j, h, hh, hlt⟩
  rw [mem_ofPred_eq]
  by_contra! hbad
  obtain ⟨i, hAi, hmin⟩ := hA S
  linarith [(abs_le.1 (((hbad i).mono (hpen i)).2.2 _ hAi)).1,
    (abs_le.1 (((hbad j).mono (hpen j)).2.2 h hh)).2, hmin j h hh]

end SRM

end Cslib.MachineLearning.PACLearning
