/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.SRM
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.AgnosticVC
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-! # Nonuniform learnability

A class `C` is *nonuniformly learnable* if the sample size needed to compete with a hypothesis
`h ∈ C` may depend on `h` [ShalevShwartzBenDavid2014, Definition 7.1]: a single learning rule
`A : (m : ℕ) → Learner α β m` (independent of `ε` and `δ`, formalized by `IsNonuniformLearnerFor`,
with `IsNonuniformLearnable C 𝒟 := ∃ A, IsNonuniformLearnerFor A C 𝒟`) achieves, for every
accuracy `ε`, confidence `δ`, and `h ∈ C`, a sample threshold `m₀(ε, δ, h)` from which on, for
every distribution `D` of the family, the error of `A m` exceeds `L_D(h) + ε` with probability at
most `δ`. PAC learnability asks for one sample size that works for every `h` simultaneously,
measured against `optimalError D C`.

A countable union `⋃ i, H i` of classes with uniform convergence rates `ε i m δ → 0` is
nonuniformly learnable by a single `(ε, δ)`-independent SRM rule (`isNonuniformLearnable_iUnion`)
using a diagonalized confidence schedule `δ_m → 0` [ShalevShwartzBenDavid2014, Theorem 7.3], and
for a fixed confidence `δ` any SRM rule with uniform-convergence penalties `ucRate` (pointwise
minimal for `m > 0`) achieves excess risk at most `ε` over every `h ∈ H n` with probability at least
`1 - δ` whenever `m^{UC}_{H n}(ε / 2, 6 δ / (π (n + 1))²) ≤ m` under the 0-indexed Basel weighting
`Weighting.basel` [ShalevShwartzBenDavid2014, Theorem 7.5, pp. 87-88]
(`IsSRM.measure_pi_lt_error_le_of_ucSampleComplexity_le`, `IsSRM.measure_pi_lt_error_le_basel`,
`exists_srm_nonuniform_rate_basel`). In particular every countable class whose hypotheses have
measurable misclassification sets is nonuniformly learnable over all distributions
(`isNonuniformLearnable_of_countable`), even when it has infinite VC dimension and is not PAC
learnable. Every PAC learnable class is likewise nonuniformly learnable
(`IsPACLearnable.isNonuniformLearnable`). Conversely, on any domain with measurable singletons,
nonuniform learnability over a family containing the realizable distributions forces the class to
be a countable union of finite-VC classes (`IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`),
yielding the full characterization [ShalevShwartzBenDavid2014, Theorem 7.2] on countable domains
(`isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`). Any
class shattering an infinite set fails to be a countable union of finite-VC classes and is
therefore not nonuniformly learnable [ShalevShwartzBenDavid2014, Exercise 7.5.3]
(`not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`).

Section 7.4 of [ShalevShwartzBenDavid2014] further relaxes nonuniform learnability to *consistency*
of a learning rule `A : (m : ℕ) → Learner α β m` (`IsConsistentRule`, Definition 7.8), where the
sample threshold `m₀` may also depend on the distribution `D`. Every rule-level nonuniform learner
(`IsNonuniformLearnerFor`) is consistent (`IsNonuniformLearnerFor.isConsistentRule`), and on
countable domains with finite labels the `memorize` rule is universally consistent over all
functions and all distributions [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6]
(`isConsistentRule_memorize`).

The parameter conventions follow upstream `IsPACLearnable`: accuracy and confidence range over
`Set.Ioo (0 : ℝ≥0) 1` and the distribution family `𝒟` is explicit, while `IsNonuniformLearnable`
uses Definition 7.1's fixed-learner quantifier order (`∃ A, IsNonuniformLearnerFor A C 𝒟`).
For Theorem 7.5's exact sample-complexity bound `m^{UC}_{H n}(ε / 2, 6 δ / (π (n + 1))²)`, the
SRM rule takes `δ` as input as in [ShalevShwartzBenDavid2014, Section 7.2, p. 87], with 0-indexed
classes `H : ℕ → ConceptClass α β` (corresponding to 1-indexed `H_{n+1}`). `IsConsistentRule` is
named to distinguish statistical consistency of a learning rule from `IsConsistent` in
`VersionSpace` (zero empirical error on realizable samples).

## Main definitions

- `IsNonuniformLearnerFor A C 𝒟`: the single learning rule `A` nonuniformly learns `C` over `𝒟`
  [ShalevShwartzBenDavid2014, Definition 7.1].
- `IsNonuniformLearnable C 𝒟`: `C` is nonuniformly learnable over `𝒟`
  (`∃ A, IsNonuniformLearnerFor A C 𝒟`).
- `IsConsistentRule A C 𝒟`: the learning rule `A` is statistically consistent for `C` over `𝒟`
  [ShalevShwartzBenDavid2014, Definition 7.8].
- `memorize`: the Memorize learning rule returning an empirically most frequent label at each
  point [ShalevShwartzBenDavid2014, Example 7.4].

## Main results

- `IsNonuniformLearnerFor.isNonuniformLearnable`, `IsNonuniformLearnable.antitone_family`,
  `IsNonuniformLearnable.antitone_C`: fixed-learner packaging and monotonicity.
- `isNonuniformLearnable_iUnion`, `isNonuniformLearnable_iUnion_of_hasUniformConvergence`: a
  countable union of uniformly convergent classes is nonuniformly learnable by SRM.
- `isNonuniformLearnable_of_countable`: every countable class with measurable misclassification
  sets is nonuniformly learnable over all distributions.
- `IsPACLearnable.isNonuniformLearnable`: every PAC learnable class is nonuniformly learnable.
- `HasUniformConvergence.ucSampleComplexity_lt_top`,
  `HasUniformConvergence.exists_hasUniformConvergenceRate`: uniform convergence yields finite
  `ucSampleComplexity` for positive `(ε, δ)` and a vanishing rate `ucRate`.
- `IsSRM.measure_pi_lt_error_le_of_ucSampleComplexity_le`, `IsSRM.measure_pi_lt_error_le_basel`,
  `exists_srm_nonuniform_rate_basel`: **Theorem 7.5 SRM excess-risk bound** whenever
  `m^{UC}_{H n}(ε / 2, 6 δ / (π (n + 1))²) ≤ m` under `Weighting.basel`, and existence of such an
  SRM rule for monotone hierarchies via `Classical.choose`
  [ShalevShwartzBenDavid2014, Theorem 7.5, pp. 87-88].
- `IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`: nonuniform learnability over a family
  containing the realizable distributions forces a countable union of finite-VC classes.
- `isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`:
  **characterization of nonuniform learnability** on countable domains
  [ShalevShwartzBenDavid2014, Theorem 7.2].
- `not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite`,
  `not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`:
  **nonuniform no-free-lunch** for classes shattering an infinite set
  [ShalevShwartzBenDavid2014, Exercise 7.5.3].
- `IsNonuniformLearnerFor.isConsistentRule`, `IsERMLearnable.isNonuniformLearnerFor`: rule-level
  nonuniform learners (including ERM rules for ERM-learnable classes) are consistent.
- `measure_pi_memorize_error_le`, `isConsistentRule_memorize`: finite-sample excess-risk bound and
  **universal consistency of Memorize** on countable domains with finite labels
  [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The learning rule `A` *nonuniformly learns* `C` over `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1, p. 84]: a single rule `(m : ℕ) → Learner α β m`, independent of `(ε, δ)`,
achieves the nonuniform sample-size guarantee for every `ε, δ ∈ (0, 1)` and `h ∈ C`. -/
@[expose] def IsNonuniformLearnerFor (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- The class `C` is *nonuniformly learnable* over the family `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1, p. 84]: there exists a single learning rule `A : (m : ℕ) → Learner α β m`,
independent of `(ε, δ)`, such that for every accuracy `ε`, confidence `δ`, and `h ∈ C` there is a
sample size `m₀` from which on, for every probability measure `D ∈ 𝒟`, the error of `A m` exceeds
`error D h + ε` with probability at most `δ`. -/
@[expose] def IsNonuniformLearnable (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∃ A, IsNonuniformLearnerFor A C 𝒟

/-- A class with a rule-level nonuniform learner is nonuniformly learnable. -/
theorem IsNonuniformLearnerFor.isNonuniformLearnable {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsNonuniformLearnable C 𝒟 :=
  ⟨A, h⟩

/-- Nonuniform learnability is antitone in the distribution family. -/
theorem IsNonuniformLearnable.antitone_family {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (hC : IsNonuniformLearnable C 𝒟') :
    IsNonuniformLearnable C 𝒟 :=
  let ⟨A, hA⟩ := hC
  ⟨A, fun ε δ h hh =>
    let ⟨m₀, hm₀⟩ := hA ε δ h hh
    ⟨m₀, fun m hm D _ hD => hm₀ m hm D (h𝒟 hD)⟩⟩

/-- Nonuniform learnability is antitone in the class. -/
theorem IsNonuniformLearnable.antitone_C {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (hC : IsNonuniformLearnable C' 𝒟) :
    IsNonuniformLearnable C 𝒟 :=
  let ⟨A, hA⟩ := hC
  ⟨A, fun ε δ h hh => hA ε δ h (hCC' hh)⟩

/-- Strictly increasing threshold schedule built from `M`: `schedule M 0 = 0` and
`schedule M (k + 1) = max (schedule M k + 1) (M k)`. -/
private def schedule (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (schedule M k + 1) (M k)

/-- The largest stage `k` whose threshold `schedule M k` is at most `m`. -/
private noncomputable def stage (M : ℕ → ℕ) (m : ℕ) : ℕ :=
  sSup {k : ℕ | schedule M k ≤ m}

private theorem schedule_strictMono (M : ℕ → ℕ) : StrictMono (schedule M) :=
  strictMono_nat_of_lt_succ fun _ => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private theorem le_of_stage_pos (M : ℕ → ℕ) {m : ℕ} (hpos : 0 < stage M m) :
    M (stage M m - 1) ≤ m := by
  have hle : schedule M (stage M m) ≤ m :=
    Nat.sSup_mem (s := {k | schedule M k ≤ m}) ⟨0, Nat.zero_le m⟩
      ⟨m, fun k hk => ((schedule_strictMono M).id_le k).trans hk⟩
  have hj : (stage M m - 1) + 1 = stage M m := Nat.sub_add_cancel hpos
  exact (le_max_right _ _).trans (hj ▸ hle : schedule M ((stage M m - 1) + 1) ≤ m)

private theorem le_stage_of_schedule_le (M : ℕ → ℕ) {k m : ℕ} (h : schedule M k ≤ m) :
    k ≤ stage M m :=
  le_csSup ⟨m, fun j hj => ((schedule_strictMono M).id_le j).trans hj⟩ h

/-- **Countable unions of uniformly convergent classes are nonuniformly learnable**
[ShalevShwartzBenDavid2014, Definition 7.1 and Theorem 7.3, pp. 84-85]: if each class `H i` of a
countable family has uniform convergence rate `ε i` over `𝒟` with `ε i m δ → 0` as `m → ∞` for
every `δ > 0`, then `⋃ i, H i` is nonuniformly learnable over `𝒟` by a single `(ε, δ)`-independent
SRM learning rule using a diagonalized confidence schedule `δ_m = 1 / (stage M m + 1)` and penalty
`max (ε i m (w i · δ_m)) 0 + e i / m`. For the explicit Theorem 7.5 sample-complexity rate under
`w(n) = 6 / (π (n + 1))²`, see `IsSRM.measure_pi_lt_error_le_basel` and
`exists_srm_nonuniform_rate_basel`. -/
theorem isNonuniformLearnable_iUnion [DecidableEq β] [Nonempty (α → β)] {ι : Type*}
    [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i))
    (hε : ∀ i, ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε i m δ) atTop (𝓝 0)) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨w⟩ := Weighting.nonempty (ι := ι)
  have hreq (k : ℕ) : ∃ M : ℕ, ∀ m ≥ M, ∀ i, e i ≤ k →
      ε i m (w i * (1 / (k + 2 : ℝ))) ≤ 1 / (k + 2 : ℝ) := by
    have hfin : {i : ι | e i ≤ k}.Finite := (Set.finite_le_nat k).preimage he.injOn
    have hkpos : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    obtain ⟨M, hM⟩ := eventually_atTop.1 <|
      (Filter.eventually_all_finset hfin.toFinset).2 fun i _ =>
        (hε i _ (mul_pos (w.pos i) hkpos)).eventually_lt_const hkpos
    exact ⟨M, fun m hm i hi => (hM m hm i (hfin.mem_toFinset.2 hi)).le⟩
  choose M hM using hreq
  let δSeq (m : ℕ) : ℝ := 1 / (stage M m + 1 : ℝ)
  set pen : ℕ → ι → ℝ := fun m i => max (ε i m (w i * δSeq m)) 0 + (e i : ℝ) / m
  have hSRM : ∀ m, 0 < m → (∃ i, (H i).Nonempty) → ∃ A : Learner α β m, IsSRM A H (pen m) :=
    fun m hm hne => exists_isSRM hne <| Tendsto.nonneg_add_atTop (fun i => le_max_right _ _)
      (Tendsto.atTop_div_const (by exact_mod_cast hm)
        (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ he.tendsto_cofinite)))
  let A : (m : ℕ) → Learner α β m := fun m =>
    if h : 0 < m ∧ ∃ i, (H i).Nonempty then Classical.choose (hSRM m h.1 h.2)
    else fun _ => Classical.arbitrary _
  refine ⟨A, fun ε₀ δ₀ h hh => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  have hε₀ : (0 : ℝ) < ε₀.val := NNReal.coe_pos.2 ε₀.property.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (lt_min (by positivity : (0 : ℝ) < ε₀.val / 4)
    (NNReal.coe_pos.2 δ₀.property.1))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1
    ((tendsto_const_div_atTop_nhds_zero_nat (e i : ℝ)).eventually_lt_const
      (by positivity : (0 : ℝ) < ε₀.val / 4))
  refine ⟨max (max (schedule M (max k₀ (e i + 1))) m₁) 1, fun m hmm D _ hD => ?_⟩
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_of_max_le_right hmm)
  have hst : max k₀ (e i + 1) ≤ stage M m :=
    le_stage_of_schedule_le M (le_of_max_le_left (le_of_max_le_left hmm))
  have hδle : δSeq m ≤ 1 / (k₀ + 1 : ℝ) := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right ((le_max_left _ _).trans hst) 1)
  have hεm : ε i m (w i * δSeq m) ≤ δSeq m := by
    have hpos : 0 < stage M m := lt_of_lt_of_le (Nat.succ_pos _) ((le_max_right _ _).trans hst)
    have hji : e i ≤ stage M m - 1 :=
      Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hst))
    have hcast : (stage M m + 1 : ℝ) = ((stage M m - 1 : ℕ) + 2 : ℝ) := by
      exact_mod_cast (by omega : stage M m + 1 = stage M m - 1 + 2)
    simpa only [δSeq, hcast] using hM (stage M m - 1) m (le_of_stage_pos M hpos) i hji
  have h2pen : 2 * pen m i < ε₀.val := by
    have hmax : max (ε i m (w i * δSeq m)) 0 < ε₀.val / 4 :=
      max_lt (lt_of_le_of_lt (hεm.trans hδle) (hk₀.trans_le (min_le_left _ _))) (by positivity)
    linarith [hm₁ m (le_of_max_le_right (le_of_max_le_left hmm))]
  have hne : ∃ j, (H j).Nonempty := ⟨i, h, hi⟩
  have hAm : IsSRM (A m) H (pen m) := by
    simpa only [A, dite_eq_left (And.intro hm hne)] using Classical.choose_spec (hSRM m hm hne)
  refine (measure_mono fun S hS => ?_).trans <|
    (hAm.measure_pi_exists_lt_error_le hH w hm (by positivity : 0 < δSeq m)
      (fun j => (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) D hD).trans ?_
  · replace hS : error D h + ↑ε₀.val < error D (A m S) := hS
    rw [← ENNReal.ofReal_coe_nnreal] at hS
    have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun _ => measure_ne_top _ _
    ennreal_to_real at hS
    exact ⟨i, h, hi, lt_trans (add_lt_add_of_le_of_lt le_rfl h2pen) hS⟩
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hδle.trans (hk₀.le.trans (min_le_right _ _)))

/-- **Countable classes are nonuniformly learnable** [ShalevShwartzBenDavid2014, Definition 7.1
and Section 7.3]: every countable class whose hypotheses have measurable misclassification sets is
nonuniformly learnable over all distributions by a single `(ε, δ)`-independent SRM learner over
its singletons with Hoeffding rates. -/
theorem isNonuniformLearnable_of_countable [Nonempty (α → β)] {C : ConceptClass α β}
    (hC : C.Countable) (hmeas : ∀ h ∈ C, MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    IsNonuniformLearnable C Set.univ := by
  classical
  have : Countable C := hC.to_subtype
  have hU : C = ⋃ h : C, ({(h : α → β)} : ConceptClass α β) := by
    ext g
    simp
  rw [hU]
  exact isNonuniformLearnable_iUnion
    (fun h => hasUniformConvergenceRate_singleton (hmeas h h.property))
    fun _ δ _ => tendsto_sqrt_log_div_two_mul_atTop (2 / δ)

/-! ### PAC learnability implies nonuniform learnability -/

/-- Projecting a product probability measure onto its first `m₀` coordinates is measure
preserving. -/
private theorem measurePreserving_samplePrefix {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m₀ m : ℕ} (hm : m₀ ≤ m) :
    MeasurePreserving (fun (S : Fin m → Z) (i : Fin m₀) => S (Fin.castLE hm i))
      (Measure.pi fun _ : Fin m => D) (Measure.pi fun _ : Fin m₀ => D) := by
  let eqv : {j : Fin m // j.val < m₀} ≃ Fin m₀ :=
    { toFun := fun j => ⟨j.val.val, j.property⟩
      invFun := fun i => ⟨Fin.castLE hm i, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (measurePreserving_piCongrLeft (fun _ : Fin m₀ => D) eqv).comp
    (measurePreserving_fst.comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => D) (·.val < m₀)))

/-- **PAC learnability implies nonuniform learnability** [ShalevShwartzBenDavid2014, Definition
7.1 and Section 7.1, p. 84]: a PAC learnable class is nonuniformly learnable by a single
`(ε, δ)`-independent learning rule `A : (m : ℕ) → Learner α β m`, scheduled over a sequence of
`(1 / (k + 2), 1 / (k + 2))`-PAC learners by projecting onto sample prefixes. -/
theorem IsPACLearnable.isNonuniformLearnable [Nonempty (α → β)] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (h : IsPACLearnable C 𝒟) :
    IsNonuniformLearnable C 𝒟 := by
  let η (k : ℕ) : Set.Ioo (0 : ℝ≥0) 1 :=
    ⟨1 / ((k : ℝ≥0) + 2), by positivity, by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < k + 2)⟩
  choose M A₀ hA₀ using fun k => h (η k) (η k)
  let A : (m : ℕ) → Learner α β m := fun m S =>
    if hpos : 0 < stage M m then
      A₀ (stage M m - 1) (fun i => S (Fin.castLE (le_of_stage_pos M hpos) i))
    else Classical.arbitrary _
  refine ⟨A, fun ε δ c hc => ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (lt_min (NNReal.coe_pos.2 ε.property.1)
    (NNReal.coe_pos.2 δ.property.1))
  refine ⟨schedule M (k₀ + 1), fun m hm D _ hD => ?_⟩
  have hst : k₀ + 1 ≤ stage M m := le_stage_of_schedule_le M hm
  have hpos : 0 < stage M m := lt_of_lt_of_le (Nat.succ_pos _) hst
  set j := stage M m - 1
  have hk₀j : k₀ ≤ j := Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hst)
  have hηle : ((η j).val : ℝ) ≤ min (ε.val : ℝ) (δ.val : ℝ) := by
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by cast_linarith)
    have hval : ((η j).val : ℝ) = 1 / ((j : ℝ) + 2) := by
      simp [η]
    exact hval ▸ h1.trans hk₀.le
  have hεj : (η j).val ≤ ε.val := by exact_mod_cast hηle.trans (min_le_left _ _)
  have hδj : (η j).val ≤ δ.val := by exact_mod_cast hηle.trans (min_le_right _ _)
  have hmp := measurePreserving_samplePrefix D (le_of_stage_pos M hpos)
  let B : Set (LabeledSample α β (M j)) := {S₀ | optimalError D C + ↑(η j).val < error D (A₀ j S₀)}
  have hsub : {S : LabeledSample α β m | error D c + ↑ε.val < error D (A m S)} ⊆
      (fun (S : LabeledSample α β m) (i : Fin (M j)) =>
        S (Fin.castLE (le_of_stage_pos M hpos) i)) ⁻¹' B :=
    fun S hS => by
      simp only [Set.mem_ofPred_eq, A, dite_eq_left hpos] at hS
      have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
      have hεE : ((η j).val : ℝ≥0∞) ≤ ↑ε.val := by exact_mod_cast hεj
      exact lt_of_le_of_lt (add_le_add hopt hεE) hS
  exact (measure_mono hsub).trans ((Measure.le_map_apply hmp.measurable.aemeasurable B).trans <| by
    rw [hmp.map_eq]
    exact (hA₀ j D hD).trans (by exact_mod_cast hδj))

/-! ### Characterization of nonuniform learnability (Theorem 7.2) and SRM rate (Theorem 7.5) -/

/-- Every class with `HasUniformConvergence H 𝒟` has finite uniform-convergence sample complexity
for every `ε > 0` and `δ > 0` (trivializing to `m₀ = 1` when `1 ≤ ε` or `1 ≤ δ`). -/
theorem HasUniformConvergence.ucSampleComplexity_lt_top [DecidableEq β]
    {H : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (hH : HasUniformConvergence H 𝒟)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ucSampleComplexity H 𝒟 ε δ < ⊤ := by
  by_cases hε1 : 1 ≤ ε
  · refine lt_of_le_of_lt (iInf₂_le 1 ⟨one_pos, fun m hm D _ _ => ?_⟩) (ENat.natCast_lt_top 1)
    have hemp : {S : LabeledSample α β m | ¬ IsRepresentative D H ε S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun S hS =>
        hS ((isRepresentative_one D H (lt_of_lt_of_le one_pos hm) S).mono hε1)
    simp only [hemp, measure_empty, zero_le]
  · by_cases hδ1 : 1 ≤ δ
    · refine lt_of_le_of_lt (iInf₂_le 1 ⟨one_pos, fun m _ D _ _ => ?_⟩) (ENat.natCast_lt_top 1)
      exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
    · obtain ⟨m₀, hm₀⟩ := hH ε δ hε0 (not_le.1 hε1) hδ0 (not_le.1 hδ1)
      refine lt_of_le_of_lt (iInf₂_le (max m₀ 1)
        ⟨lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm D _ hD =>
          hm₀ m ((le_max_left _ _).trans hm) D hD⟩) (ENat.natCast_lt_top _)

/-- **Uniform convergence property gives a vanishing rate**: every class with
`HasUniformConvergence H 𝒟` [ShalevShwartzBenDavid2014, Definition 4.3] admits a rate
`ε : ℕ → ℝ → ℝ` satisfying `HasUniformConvergenceRate H 𝒟 ε` with `ε m δ → 0` as `m → ∞` for every
`δ > 0`, namely `ucRate H 𝒟`. -/
theorem HasUniformConvergence.exists_hasUniformConvergenceRate [DecidableEq β]
    {H : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (hH : HasUniformConvergence H 𝒟) :
    ∃ ε : ℕ → ℝ → ℝ, HasUniformConvergenceRate H 𝒟 ε ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε m δ) atTop (𝓝 0) := by
  refine ⟨ucRate H 𝒟, hasUniformConvergenceRate_ucRate H 𝒟, fun δ hδ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp
    (hH.ucSampleComplexity_lt_top (half_pos hη) hδ).ne
  refine ⟨m₀, fun m hm => ?_⟩
  have hnonneg : 0 ≤ ucRate H 𝒟 m δ :=
    Real.sInf_nonneg fun _ h => h.elim (fun heq => heq ▸ zero_le_one) fun h => h.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  refine (ucRate_le_of_ucSampleComplexity_le (half_pos hη).le ?_).trans_lt (half_lt_self hη)
  exact hm₀ ▸ Nat.cast_le.mpr hm

/-- A countable union of classes with the uniform convergence property over `𝒟` is nonuniformly
learnable over `𝒟`. -/
theorem isNonuniformLearnable_iUnion_of_hasUniformConvergence [DecidableEq β] [Nonempty (α → β)]
    {ι : Type*} [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    (hH : ∀ i, HasUniformConvergence (H i) 𝒟) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  choose ε hrate hlim using fun i => (hH i).exists_hasUniformConvergenceRate
  exact isNonuniformLearnable_iUnion hrate hlim

/-- **Explicit SRM sample-complexity bound for any weighting** [ShalevShwartzBenDavid2014,
Theorem 7.5, pp. 87-88]: if `A` is an SRM learner for `H` with minimal uniform-convergence
penalties `ucRate (H j) 𝒟 m (w j · δ)`, then for any `h ∈ H i`, once
`ucSampleComplexity (H i) 𝒟 (ε / 2) (w i · δ) ≤ m`, the excess risk of `A` over `h` exceeds `ε`
with probability at most `δ` under every `D ∈ 𝒟`. -/
theorem IsSRM.measure_pi_lt_error_le_of_ucSampleComplexity_le [DecidableEq β] {ι : Type*}
    {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))} (w : Weighting ι)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} {i : ι} {h : α → β} (hh : h ∈ H i) {m : ℕ}
    (hm : ucSampleComplexity (H i) 𝒟 ((ε.val : ℝ) / 2) (w i * δ.val) ≤ (m : ℕ∞))
    {A : Learner α β m} (hA : IsSRM A H (fun j => ucRate (H j) 𝒟 m (w j * δ.val)))
    (D : Measure (α × β)) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) :
    Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A S)} ≤ ↑δ.val := by
  have hsupp : Function.support w = Set.univ :=
    Set.eq_univ_of_forall fun j => (w.pos j).ne'
  have : Countable ι := Set.countable_univ_iff.mp (hsupp ▸ w.summable.countable_support)
  have hrate : ucRate (H i) 𝒟 m (w i * δ.val) ≤ (ε.val : ℝ) / 2 :=
    ucRate_le_of_ucSampleComplexity_le (half_pos (NNReal.coe_pos.2 ε.property.1)).le hm
  have hm_pos : 0 < m :=
    Nat.cast_pos.mp ((ucSampleComplexity_pos (H i) 𝒟 ((ε.val : ℝ) / 2) (w i * δ.val)).trans_le hm)
  refine (measure_mono fun S hS => ?_).trans
    ((hA.measure_pi_exists_lt_error_le (fun j => hasUniformConvergenceRate_ucRate (H j) 𝒟)
      w hm_pos (NNReal.coe_pos.2 δ.property.1) (fun _ => le_rfl) D hD).trans_eq
      ENNReal.ofReal_coe_nnreal)
  replace hS : error D h + ↑ε.val < error D (A S) := hS
  rw [← ENNReal.ofReal_coe_nnreal] at hS
  have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun _ => measure_ne_top _ _
  ennreal_to_real at hS
  exact ⟨i, h, hh, by linarith⟩

/-- **Explicit Theorem 7.5 SRM sample-complexity bound with Basel weighting**
[ShalevShwartzBenDavid2014, Theorem 7.5, pp. 87-88]: for 0-indexed classes `H n` with
`Weighting.basel n = 6 / (π · (n + 1))²`, any SRM learner with penalties
`ucRate (H j) 𝒟 m (Weighting.basel j · δ)` achieves excess risk at most `ε` over every `h ∈ H n`
with probability at least `1 - δ` once
`ucSampleComplexity (H n) 𝒟 (ε / 2) (6 δ / (π · (n + 1))²) ≤ m`. -/
theorem IsSRM.measure_pi_lt_error_le_basel [DecidableEq β] {H : ℕ → ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} {ε δ : Set.Ioo (0 : ℝ≥0) 1} {n : ℕ} {h : α → β}
    (hh : h ∈ H n) {m : ℕ}
    (hm : ucSampleComplexity (H n) 𝒟 ((ε.val : ℝ) / 2)
      (6 * (δ.val : ℝ) / (Real.pi * (n + 1)) ^ 2) ≤ (m : ℕ∞))
    {A : Learner α β m}
    (hA : IsSRM A H (fun j => ucRate (H j) 𝒟 m (Weighting.basel j * δ.val)))
    (D : Measure (α × β)) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) :
    Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A S)} ≤ ↑δ.val := by
  have hbm : Weighting.basel n * (δ.val : ℝ) = 6 * (δ.val : ℝ) / (Real.pi * (n + 1)) ^ 2 := by
    rw [Weighting.basel_apply, div_mul_eq_mul_div]
  exact hA.measure_pi_lt_error_le_of_ucSampleComplexity_le Weighting.basel hh (hbm ▸ hm) D hD

/-- **Existence of a Theorem 7.5 SRM rule for nested hierarchies** [ShalevShwartzBenDavid2014,
Theorem 7.5, pp. 87-88]: for a monotone hierarchy `H 0 ⊆ H 1 ⊆ ...` and fixed confidence
`δ ∈ (0, 1)`, there exists an SRM learning rule `A : (m : ℕ) → Learner α β m` (independent of `ε`
and `h`, selected via `Classical.choose` rather than an executable training algorithm) using
penalties `ucRate (H j) 𝒟 m (Weighting.basel j · δ)` that achieves excess risk at most `ε` over
every `h ∈ H n` with probability at least `1 - δ` for every `m : ℕ` satisfying
`ucSampleComplexity (H n) 𝒟 (ε / 2) (6 δ / (π · (n + 1))²) ≤ m`. -/
theorem exists_srm_nonuniform_rate_basel [DecidableEq β] [Nonempty (α → β)]
    {H : ℕ → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    (hmono : Monotone H) (δ : Set.Ioo (0 : ℝ≥0) 1) :
    ∃ A : (m : ℕ) → Learner α β m,
      (∀ m, (∃ n, (H n).Nonempty) →
        IsSRM (A m) H (fun j => ucRate (H j) 𝒟 m (Weighting.basel j * δ.val))) ∧
      ∀ ε : Set.Ioo (0 : ℝ≥0) 1, ∀ n, ∀ h ∈ H n,
        ∀ m : ℕ, ucSampleComplexity (H n) 𝒟 ((ε.val : ℝ) / 2)
          (6 * (δ.val : ℝ) / (Real.pi * (n + 1)) ^ 2) ≤ (m : ℕ∞) →
          ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
            Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤
              ↑δ.val := by
  classical
  have hpen_mono (m : ℕ) : Monotone fun j => ucRate (H j) 𝒟 m (Weighting.basel j * δ.val) := by
    intro a b hab
    refine ucRate_mono (hmono hab) ?_
    refine mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg δ.val)
    simp only [Weighting.basel_apply]
    gcongr
  have hSRM (m : ℕ) (hne : ∃ n, (H n).Nonempty) :
      ∃ A : Learner α β m, IsSRM A H (fun j => ucRate (H j) 𝒟 m (Weighting.basel j * δ.val)) :=
    exists_isSRM_of_monotone hne (hpen_mono m)
  let A : (m : ℕ) → Learner α β m := fun m =>
    if hne : ∃ n, (H n).Nonempty then Classical.choose (hSRM m hne)
    else fun _ => Classical.arbitrary _
  refine ⟨A, fun m hne =>
    by simpa only [A, dite_eq_left hne] using Classical.choose_spec (hSRM m hne),
    fun ε n h hh m hm D _ hD => ?_⟩
  have hne : ∃ k, (H k).Nonempty := ⟨n, h, hh⟩
  have hAm : IsSRM (A m) H (fun j => ucRate (H j) 𝒟 m (Weighting.basel j * δ.val)) := by
    simpa only [A, dite_eq_left hne] using Classical.choose_spec (hSRM m hne)
  exact hAm.measure_pi_lt_error_le_basel hh hm D hD

private noncomputable def nonuniformEighth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def nonuniformFifteenth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 15, by norm_num, by norm_num⟩

/-- **Converse of Theorem 7.2** [ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84-85]: on any domain
with measurable singletons, if a binary concept class `C` is nonuniformly learnable over a family
containing its realizable distributions, then `C` is a countable union of classes of finite VC
dimension. Following SSBD p. 85 (with `δ = 1 / 15 < 1 / 14` to match `card_le_of_isPACLearnerFor`),
`H n` collects the hypotheses `h ∈ C` for which sample size `n` suffices at `(1/8, 1/15)`. -/
theorem IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))}
    (hC : IsNonuniformLearnable C 𝒟) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  obtain ⟨A, hA⟩ := hC
  let H : ℕ → ConceptClass α Bool := fun n =>
    {h ∈ C | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin n => D)
        {S | error D h + ↑nonuniformEighth.val < error D (A n S)} ≤ ↑nonuniformFifteenth.val}
  refine ⟨H, Set.ext fun h => ?_, fun n => hasFiniteVCDim_iff.mpr ⟨4 * n + 1, fun W hW => ?_⟩⟩
  · simp only [Set.mem_iUnion, H, Set.mem_ofPred_eq]
    refine ⟨fun hh => ?_, fun ⟨_, hh, _⟩ => hh⟩
    obtain ⟨m₀, hm₀⟩ := hA nonuniformEighth nonuniformFifteenth h hh
    exact ⟨m₀, hh, fun D _ hD => hm₀ m₀ le_rfl D hD⟩
  · have hPAC : IsPACLearnerFor n nonuniformEighth nonuniformFifteenth (H n)
        (realizableDistributions (H n)) := ⟨A n, fun D _ ⟨h, hh, herr0⟩ => by
      rw [IsRealizableBy.optimalError_eq_zero ⟨h, hh, herr0⟩, ← herr0]
      exact hh.2 D (h𝒟 (IsRealizableBy.mono (C := H n) (C' := C) (fun _ hx => hx.1)
        ⟨h, hh, herr0⟩))⟩
    have hle := card_le_of_isPACLearnerFor hW (by norm_num [nonuniformEighth])
      (by norm_num [nonuniformFifteenth]) subset_rfl hPAC
    have hnum : (32 : ℝ) * (nonuniformEighth : ℝ) * n + 1 = ((4 * n + 1 : ℕ) : ℝ) := by
      simp only [nonuniformEighth, Set.Ioo, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      push_cast
      ring
    exact_mod_cast hnum ▸ hle

/-- **Characterization of nonuniform learnability** [ShalevShwartzBenDavid2014, Theorem 7.2,
pp. 84-85]: on a countable domain with measurable singletons, a binary concept class is
nonuniformly learnable over all distributions iff it is a countable union of classes of finite VC
dimension. -/
theorem isNonuniformLearnable_univ_iff [Countable α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) :=
  ⟨fun h => h.exists_hasFiniteVCDim_iUnion (Set.subset_univ _),
    fun ⟨_, hC, hH⟩ => hC ▸ isNonuniformLearnable_iUnion_of_hasUniformConvergence fun n =>
      hasUniformConvergence_univ_of_hasFiniteVCDim (hH n)⟩

/-- **Characterization of nonuniform learnability via PAC learnability**
[ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84-85]: on a countable domain with measurable
singletons, a binary concept class is nonuniformly learnable over all distributions iff it is a
countable union of agnostically PAC learnable classes. -/
theorem isNonuniformLearnable_univ_iff_iUnion_isPACLearnable [Countable α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, IsPACLearnable (H n) Set.univ := by
  rw [isNonuniformLearnable_univ_iff]
  simp only [isPACLearnable_univ_iff_hasFiniteVCDim]

/-! ### Nonuniform no-free-lunch (Exercise 7.5.3) -/

/-- **Diagonalization against finite-VC unions** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]:
a binary concept class that shatters an infinite set cannot be written as a countable union of
classes of finite VC dimension. -/
theorem not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite {γ : Type*}
    {C : ConceptClass γ Bool} {S : Set γ} (hinf : S.Infinite) (hS : SetShatters C S) :
    ¬ ∃ H : ℕ → ConceptClass γ Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  rintro ⟨H, hC, hH⟩
  have : Infinite S := hinf.to_subtype
  let e : ℕ ↪ γ := (Infinite.natEmbedding S).trans ⟨Subtype.val, Subtype.val_injective⟩
  let offset : ℕ → ℕ := Nat.rec 0 fun n acc => acc + (vcDim (H n) + 1)
  have hoffset_mono : StrictMono offset := strictMono_nat_of_lt_succ fun n => by
    change offset n < offset n + (vcDim (H n) + 1)
    omega
  let W : ℕ → Finset γ := fun n => (Finset.Ico (offset n) (offset (n + 1))).map e
  have hW_sub (n : ℕ) : (W n : Set γ) ⊆ S := fun _ hx => by
    obtain ⟨k, _, rfl⟩ := by simpa only [W, Finset.mem_coe, Finset.mem_map] using hx
    exact (Infinite.natEmbedding S k).property
  have hW_disj {n m : ℕ} (hnm : n ≠ m) : Disjoint (W n : Set γ) (W m : Set γ) :=
    Set.disjoint_left.2 fun _ hxn hxm => by
      obtain ⟨k₁, ⟨hk₁l, hk₁r⟩, rfl⟩ := by
        simpa only [W, Finset.mem_coe, Finset.mem_map, Finset.mem_Ico] using hxn
      obtain ⟨k₂, ⟨hk₂l, hk₂r⟩, heq⟩ := by
        simpa only [W, Finset.mem_coe, Finset.mem_map, Finset.mem_Ico] using hxm
      have hk12 := e.injective heq
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have hoff := hoffset_mono.monotone (by omega : n + 1 ≤ m)
        omega
      · have hoff := hoffset_mono.monotone (by omega : m + 1 ≤ n)
        omega
  have hbad (n : ℕ) : ∃ T ⊆ (W n : Set γ), ∀ h ∈ H n, h ⁻¹' {true} ∩ (W n : Set γ) ≠ T := by
    by_contra hno
    push Not at hno
    have hle := SetShatters.card_le_vcDim (hH n) hno
    simp only [W, Finset.card_map, Nat.card_Ico] at hle
    change offset n + (vcDim (H n) + 1) - offset n ≤ vcDim (H n) at hle
    omega
  choose T hTsub hTbad using hbad
  obtain ⟨h, hh, hhS⟩ := hS (⋃ n, T n) (Set.iUnion_subset fun n => (hTsub n).trans (hW_sub n))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hC ▸ hh)
  refine hTbad n h hn ?_
  rw [← Set.inter_eq_right.mpr (hW_sub n), ← Set.inter_assoc, hhS, Set.iUnion_inter]
  exact Set.ext fun x =>
    ⟨fun ⟨_, ⟨m, rfl⟩, hxmT, hxmW⟩ => by
      by_cases hmn : m = n
      · exact hmn ▸ hxmT
      · exact absurd (hTsub m hxmT) (Set.disjoint_left.mp (hW_disj (Ne.symm hmn)) hxmW),
     fun hx => Set.mem_iUnion.2 ⟨n, hx, hTsub n hx⟩⟩

/-- **Nonuniform no-free-lunch** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]: on any domain
with measurable singletons, a binary concept class shattering an infinite set is not nonuniformly
learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_of_setShatters_infinite [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))} {S : Set α}
    (hinf : S.Infinite) (hS : SetShatters C S) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ¬ IsNonuniformLearnable C 𝒟 := fun h =>
  not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite hinf hS
    (h.exists_hasFiniteVCDim_iUnion h𝒟)

/-- On any infinite domain with measurable singletons, the class of all Boolean functions is not
nonuniformly learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_univ [Infinite α] [MeasurableSingletonClass α]
    {𝒟 : Set (Measure (α × Bool))}
    (h𝒟 : realizableDistributions (Set.univ : ConceptClass α Bool) ⊆ 𝒟) :
    ¬ IsNonuniformLearnable (Set.univ : ConceptClass α Bool) 𝒟 := by
  classical
  refine not_isNonuniformLearnable_of_setShatters_infinite Set.infinite_univ (fun W _ => ?_) h𝒟
  refine ⟨fun x => decide (x ∈ W), Set.mem_univ _, ?_⟩
  ext x
  simp

/-! ### Consistency and Memorize (§7.4, Definition 7.8, Example 7.4, Exercise 7.6) -/

/-- The learning rule `A` is *statistically consistent* with respect to `C` and `𝒟`
[ShalevShwartzBenDavid2014, Definition 7.8, p. 92]: for every `ε, δ ∈ (0, 1)`, every `h ∈ C`, and
every probability measure `D ∈ 𝒟`, from some sample size `m₀(ε, δ, h, D)` on, the learner's error
exceeds `error D h + ε` with probability at most `δ`. Unlike `IsNonuniformLearnerFor`, the sample
threshold may depend on the distribution `D`. Named `IsConsistentRule` to distinguish it from
`IsConsistent` in `VersionSpace` (empirical zero-error consistency on realizable samples). -/
@[expose] def IsConsistentRule (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- **Nonuniform learnability implies consistency** [ShalevShwartzBenDavid2014, Section 7.4,
p. 92]: every rule-level nonuniform learner for `C` over `𝒟` is statistically consistent for `C`
over `𝒟`. -/
theorem IsNonuniformLearnerFor.isConsistentRule {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsConsistentRule A C 𝒟 := by
  intro ε δ c hc D _ hD
  obtain ⟨m₀, hm₀⟩ := h ε δ c hc
  exact ⟨m₀, fun m hm => hm₀ m hm D hD⟩

/-- Every ERM rule for an ERM-learnable class is a rule-level nonuniform learner (and hence
statistically consistent). -/
theorem IsERMLearnable.isNonuniformLearnerFor [DecidableEq β] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hC : IsERMLearnable C 𝒟) {A : (m : ℕ) → Learner α β m}
    (hA : ∀ m, IsERM (A m) C) : IsNonuniformLearnerFor A C 𝒟 := by
  intro ε δ c hc
  obtain ⟨m₀, hm₀⟩ := hC ε δ
  refine ⟨m₀, fun m hm D _ hD => (measure_mono fun S hS => ?_).trans (hm₀ m hm (A m) (hA m) D hD)⟩
  have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
  exact lt_of_le_of_lt (add_le_add hopt le_rfl) hS

/-- Statistical consistency is antitone in the distribution family. -/
theorem IsConsistentRule.antitone_family {A : (m : ℕ) → Learner α β m} {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (h : IsConsistentRule A C 𝒟') :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c hc D (h𝒟 hD)

/-- Statistical consistency is antitone in the concept class. -/
theorem IsConsistentRule.antitone_C {A : (m : ℕ) → Learner α β m} {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (h : IsConsistentRule A C' 𝒟) :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c (hCC' hc) D hD

/-- **The Memorize learning rule** [ShalevShwartzBenDavid2014, Example 7.4, p. 92]: given a sample
`S` and an input point `x`, outputs a label `y ∈ β` maximizing the empirical count of `(x, y)` in
`S`. -/
noncomputable def memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β] (m : ℕ) :
    Learner α β m := fun S x =>
  Classical.choose
    (Finset.univ.exists_max_image
      (fun y : β => (Finset.univ.filter fun i : Fin m => S i = (x, y)).card)
      Finset.univ_nonempty)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- On every sample `S` and point `x`, `memorize m S x` achieves the maximum empirical count among
all labels `y : β`. -/
theorem card_filter_le_memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β]
    {m : ℕ} (S : LabeledSample α β m) (x : α) (y : β) :
    (Finset.univ.filter fun i : Fin m => S i = (x, y)).card ≤
      (Finset.univ.filter fun i : Fin m => S i = (x, memorize m S x)).card :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image
      (fun b : β => (Finset.univ.filter fun i : Fin m => S i = (x, b)).card)
      Finset.univ_nonempty)).2 y (Finset.mem_univ y)

/-- On a countable probability space with measurable singletons, the real atom masses sum to `1`. -/
private theorem hasSum_measure_singleton_toReal {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    HasSum (fun q : γ => (μ {q}).toReal) 1 := by
  have hμ_univ : (∑' q : γ, μ {q}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hsum : Summable (fun q : γ => (μ {q}).toReal) :=
    ENNReal.summable_toReal (hμ_univ ▸ ENNReal.one_ne_top)
  have hfin : (∑' q : γ, μ {q}) ≠ ⊤ := hμ_univ ▸ ENNReal.one_ne_top
  ennreal_to_real at hμ_univ
  exact hμ_univ ▸ hsum.hasSum

/-- On a countable domain with finite labels, for any finite `F : Finset α`, the excess risk of `g`
over `h` is at most the `F`-sum `∑ x ∈ F, (D {(x, h x)} - D {(x, g x)})` plus the tail mass outside
`F ×ˢ univ`. -/
private theorem error_toReal_sub_le_finset_sum_add_tail [Countable α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β] (D : Measure (α × β)) [IsProbabilityMeasure D]
    (F : Finset α) (g h : α → β) :
    (error D g).toReal - (error D h).toReal ≤
      (∑ x ∈ F, ((D {(x, h x)}).toReal - (D {(x, g x)}).toReal)) +
        ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
          (D {q.val}).toReal := by
  classical
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hp_summable : Summable p := (hasSum_measure_singleton_toReal D).summable
  have herr_tsum (f : α → β) :
      (error D f).toReal = ∑' q : α × β, if f q.1 ≠ q.2 then p q else 0 := by
    have hD_eq : error D f = ∑' q : α × β, if f q.1 ≠ q.2 then D {q} else 0 := by
      simpa only [error, Set.indicator, Set.mem_ofPred_eq] using
        (D.tsum_indicator_apply_singleton {q | f q.1 ≠ q.2} (Set.to_countable _).measurableSet).symm
    rw [hD_eq, ENNReal.tsum_toReal_eq fun _ => by split_ifs <;> simp [measure_ne_top]]
    exact tsum_congr fun _ => by split_ifs <;> simp [p]
  have hsum_f (f : α → β) : Summable (fun q : α × β => if f q.1 ≠ q.2 then p q else 0) :=
    hp_summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> simp [p, ENNReal.toReal_nonneg])
  rw [herr_tsum g, herr_tsum h, ← (hsum_f g).tsum_sub (hsum_f h),
    ← ((hsum_f g).sub (hsum_f h)).sum_add_tsum_compl (s := F ×ˢ Finset.univ),
    show (∑ q ∈ F ×ˢ (Finset.univ : Finset β),
        ((if g q.1 ≠ q.2 then p q else 0) - (if h q.1 ≠ q.2 then p q else 0))) =
      ∑ x ∈ F, (p (x, h x) - p (x, g x)) by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [show ∀ y : β, (if g x ≠ y then p (x, y) else 0) -
            (if h x ≠ y then p (x, y) else 0) = (if h x = y then p (x, y) else 0) -
              (if g x = y then p (x, y) else 0) from fun y => by
            by_cases hg : g x = y <;> by_cases hh : h x = y <;> simp [hg, hh],
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
  exact add_le_add le_rfl ((((hsum_f g).sub (hsum_f h)).subtype _).tsum_le_tsum
    (fun q => by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := D {q.val})])
    (hp_summable.subtype _))

/-- **Finite-sample excess-risk bound for Memorize** [ShalevShwartzBenDavid2014, Exercise 7.6,
pp. 98–99]: for any finite subset `F : Finset α`, accuracy margin `η ≥ 0`, and `m > 0` i.i.d.
examples from `D`, the probability that `memorize m S` has error exceeding
`error D h + 2 * F.card * η + tailMass(F)` is at most
`2 * |F| * |β| * exp (-2 m η²)`. -/
theorem measure_pi_memorize_error_le [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D] (F : Finset α) (h : α → β) {m : ℕ}
    (hm : 0 < m) {η : ℝ} (hη : 0 ≤ η) :
    Measure.pi (fun _ : Fin m => D)
        {S | (error D h).toReal + (F.card : ℝ) * (2 * η) +
            ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
              (D {q.val}).toReal < (error D (memorize m S)).toReal} ≤
      ENNReal.ofReal ((F.card * Fintype.card β : ℕ) * (2 * Real.exp (-2 * m * η ^ 2))) := by
  let p : α × β → ℝ := fun q => (D {q}).toReal
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have hsub : {S : LabeledSample α β m | (error D h).toReal + (F.card : ℝ) * (2 * η) +
        ∑' q : ↥((K : Set (α × β))ᶜ), p q.val < (error D (memorize m S)).toReal} ⊆
      ⋃ q ∈ K, {S : LabeledSample α β m |
        η ≤ |((Finset.univ.filter fun i : Fin m => S i = q).card : ℝ) / m - p q|} := by
    intro S hS
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra! hall
    have hsum_F : (∑ x ∈ F, (p (x, h x) - p (x, memorize m S x))) ≤ (F.card : ℝ) * (2 * η) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
      have h1 := (abs_le.1 (hall (x, h x) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)).le).1
      have h2 := (abs_le.1
        (hall (x, memorize m S x) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)).le).2
      have hmem := div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).2 (card_filter_le_memorize S x (h x))) (Nat.cast_pos.2 hm).le
      linarith
    linarith [error_toReal_sub_le_finset_sum_add_tail D F (memorize m S) h, hS.out]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun q _ => by
    simpa only [decide_eq_true_eq, Set.ofPred_eq_eq_singleton, p] using
      measure_pi_le_abs_card_filter_div_sub_measure D
        (measurable_of_countable fun r : α × β => decide (r = q)) m hη).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.card_product, Finset.card_univ]

/-- **Memorize is universally consistent** [ShalevShwartzBenDavid2014, Example 7.4, p. 92; Exercise
7.6, pp. 98–99]: on any countable domain with measurable singletons and any finite nonempty label
space with measurable singletons, `memorize` is statistically consistent with respect to the class
of all functions and the family of all probability distributions. -/
theorem isConsistentRule_memorize [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β] :
    IsConsistentRule (memorize (α := α) (β := β)) Set.univ Set.univ := by
  intro ε δ h _ D _ _
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hhasSum : HasSum p 1 := hasSum_measure_singleton_toReal D
  have hε_pos : (0 : ℝ) < ε.val := NNReal.coe_pos.2 ε.property.1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hhasSum.eventually (Ioi_mem_nhds (by linarith : 1 - (ε.val : ℝ) / 2 < 1)))
  let F : Finset α := K₀.image Prod.fst
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have htail : ∑' q : ↥((K : Set (α × β))ᶜ), p q.val ≤ (ε.val : ℝ) / 2 := by
    have hsum_le : ∑ q ∈ K₀, p q ≤ ∑ q ∈ K, p q := Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨q, hq, rfl⟩, Finset.mem_univ _⟩)
      fun _ _ _ => ENNReal.toReal_nonneg
    linarith [hhasSum.tsum_eq ▸ hhasSum.summable.sum_add_tsum_compl (s := K), hK₀ K₀ subset_rfl]
  let η : ℝ := (ε.val : ℝ) / (4 * (F.card + 1 : ℕ))
  have hlim : Tendsto (fun m : ℕ =>
      ((F.card * Fintype.card β : ℕ) : ℝ) * (2 * Real.exp (-2 * m * η ^ 2))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun m : ℕ => Real.exp (-2 * (m : ℝ) * η ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.2 (by positivity : 0 < 2 * η ^ 2)) tendsto_natCast_atTop_atTop)).congr
        fun _ => congrArg Real.exp (by ring)
    simpa only [mul_zero] using (hexp.const_mul 2).const_mul ((F.card * Fintype.card β : ℕ) : ℝ)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (NNReal.coe_pos.2 δ.property.1))
  refine ⟨max m₀ 1, fun m hm => (measure_mono fun S hS => ?_).trans
    ((measure_pi_memorize_error_le D F h (lt_of_lt_of_le one_pos (le_of_max_le_right hm))
      (η := η) (by positivity)).trans <| by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hm₀ m (le_of_max_le_left hm)).le)⟩
  have hFη : (F.card : ℝ) * (2 * η) ≤ (ε.val : ℝ) / 2 := by
    rw [show η = (ε.val : ℝ) / (4 * (F.card + 1 : ℕ)) from rfl, mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith
  have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun _ => measure_ne_top _ _
  simp only [Set.mem_ofPred_eq] at hS ⊢
  rw [← ENNReal.ofReal_coe_nnreal] at hS
  ennreal_to_real at hS
  linarith

end Cslib.MachineLearning.PACLearning
