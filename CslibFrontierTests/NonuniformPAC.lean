/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.MDL
import CslibFrontier.MachineLearning.PACLearning.Nonuniform
import CslibFrontierTests.RealizablePAC

/-! Checks for nonuniform learnability, structural risk minimization and the MDL bound on the
threshold concepts `x ↦ decide (t ≤ x)` on `ℕ`, a countable class of VC dimension `1`: the
geometric weighting, an SRM learner and a learner that fails the SRM rule, a nonvacuous SRM bound
for `m = 10000` and `δ = 1/20` with an explicit gap, the unary prefix-free description of the
thresholds and its MDL bound, a description that is injective but not prefix-free, and
nonuniform learnability of the thresholds and of the indicators of finite sets of naturals, a
class of infinite VC dimension. -/

namespace CslibFrontierTests.NonuniformPAC

open Cslib.MachineLearning.PACLearning MeasureTheory
open CslibFrontierTests.RealizablePAC (thresholds)
open scoped NNReal ENNReal

/-- The threshold concept at `t`. -/
def threshold (t : ℕ) : ℕ → Bool := fun x => decide (t ≤ x)

theorem threshold_injective : Function.Injective threshold := by
  intro s t hst
  have hs := congrFun hst s
  have ht := congrFun hst t
  simp only [threshold, le_refl, decide_true] at hs ht
  have h1 : t ≤ s := by simpa using hs.symm
  have h2 : s ≤ t := by simpa using ht
  omega

theorem thresholds_eq_range : thresholds = Set.range threshold := by
  ext c
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

theorem measurableSet_misclassified_nat (h : ℕ → Bool) :
    MeasurableSet {p : ℕ × Bool | h p.1 ≠ p.2} :=
  measurableSet_misclassified (measurable_of_countable _)

/-! ### Weightings -/

example : Weighting.geometric 0 = 1 / 2 := by norm_num

example : Weighting.geometric 3 = 1 / 16 := by norm_num

example : Weighting.basel 0 = 6 / Real.pi ^ 2 := by simp

example : Weighting.basel 1 = 6 / (Real.pi * 2) ^ 2 := by
  simp only [Weighting.basel_apply, Nat.cast_one]
  norm_num

example : ∑' n : ℕ, Weighting.basel n = 1 :=
  Weighting.tsum_basel

/-! ### The SRM rule -/

/-- The learner that always outputs the threshold at `0`. -/
def alwaysZero : Learner ℕ Bool 1 := fun _ => threshold 0

/-- With penalty `t` for the class `{threshold t}`, outputting `threshold 0` follows the SRM rule
on one example: its bound is at most `1 + 0`, and every other class pays at least `1`. -/
example : IsSRM alwaysZero (fun t => {threshold t}) (fun t => (t : ℝ)) := by
  intro S
  refine ⟨0, rfl, fun j h hh => ?_⟩
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have hle : empiricalMiscount (alwaysZero S) S ≤ 1 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact le_rfl
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have : (empiricalMiscount (alwaysZero S) S : ℝ) ≤ 1 := by exact_mod_cast hle
    have : (0 : ℝ) ≤ empiricalMiscount (threshold j) S := by positivity
    simp only [Nat.cast_one, div_one, Nat.cast_zero, add_zero]
    linarith

/-- With equal penalties, `alwaysZero` violates the SRM rule on the example `(0, false)`, where
`threshold 1` is correct and `threshold 0` is not. -/
example : ¬ IsSRM alwaysZero (fun t => {threshold t}) (fun _ => (0 : ℝ)) := by
  intro hA
  obtain ⟨i, -, hmin⟩ := hA ![(0, false)]
  have := hmin 1 (threshold 1) rfl
  have h0 : empiricalMiscount (alwaysZero ![(0, false)]) ![(0, false)] = 1 := by decide
  have h1 : empiricalMiscount (threshold 1) ![(0, false)] = 0 := by decide
  rw [h0, h1] at this
  norm_num at this

/-- Penalties that grow along the indices give an SRM learner for the thresholds. -/
example (m : ℕ) : ∃ A : Learner ℕ Bool m, IsSRM A (fun t => {threshold t}) (fun t => (t : ℝ)) :=
  exists_isSRM ⟨0, threshold 0, rfl⟩ (Nat.cofinite_eq_atTop ▸ tendsto_natCast_atTop_atTop)

/-! ### The SRM bound -/

/-- `√(log (2 / (2⁻¹ · (1/20))) / (2 · 10000)) ≤ 1/50`, since `log 80 ≤ 7 log 2 < 8`. -/
theorem srm_gap_le :
    √(Real.log (2 / (Weighting.geometric 0 * (1 / 20))) / (2 * (10000 : ℕ))) ≤ 1 / 50 := by
  have hlog : Real.log (2 / (Weighting.geometric 0 * (1 / 20))) ≤ 7 * Real.log 2 := by
    have h7 : Real.log ((2 : ℝ) ^ 7) = 7 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [← h7]
    refine Real.log_le_log (by norm_num) ?_
    norm_num
  rw [show (1 / 50 : ℝ) = √((1 / 50) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by norm_num)]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- **A nonvacuous SRM bound** for the thresholds with the geometric weighting: under every
distribution, `10000` examples give, with probability at least `19/20`, `L_D(h) ≤ L_S(h) + 1/50`
for `h = threshold 0`, simultaneously with the corresponding bounds for every other threshold. -/
example (D : Measure (ℕ × Bool)) [IsProbabilityMeasure D] :
    Measure.pi (fun _ : Fin 10000 => D)
        {S | (empiricalMiscount (threshold 0) S : ℝ) / (10000 : ℕ) + 1 / 50 <
          (error D (threshold 0)).toReal} ≤ ENNReal.ofReal (1 / 20) := by
  refine (measure_mono fun S hS => ?_).trans (Weighting.geometric.measure_pi_exists_lt_error_le
    (H := fun t => {threshold t})
    (fun t => hasUniformConvergenceRate_singleton (measurableSet_misclassified_nat _))
    D (Set.mem_univ D) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 20))
  exact ⟨0, threshold 0, rfl, lt_of_le_of_lt (by linarith [srm_gap_le]) hS.out⟩

/-! ### Prefix-free descriptions and the MDL bound -/

/-- The unary codeword `1^t 0` of length `t + 1`. -/
def unary (t : ℕ) : List Bool := List.replicate t true ++ [false]

theorem unary_prefix {s t : ℕ} (h : unary s <+: unary t) : s = t := by
  have hlen := h.length_le
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton,
    add_le_add_iff_right] at hlen
  by_contra hne
  have hlt : s < t := lt_of_le_of_ne hlen hne
  have hs : s < (unary s).length := by simp [unary]
  have := h.getElem hs
  simp [unary, hlt] at this

open Classical in
/-- The unary description of a hypothesis: `unary t` for `threshold t`, and `[]` otherwise. -/
noncomputable def thresholdCode (h : ℕ → Bool) : List Bool :=
  if hh : ∃ t, threshold t = h then unary (Classical.choose hh) else []

theorem thresholdCode_threshold (t : ℕ) : thresholdCode (threshold t) = unary t := by
  have hh : ∃ s, threshold s = threshold t := ⟨t, rfl⟩
  rw [thresholdCode, dite_eq_left hh, threshold_injective (Classical.choose_spec hh)]

/-- The unary codes form a prefix-free description of the thresholds, of length `t + 1` at
`threshold t`. -/
theorem isPrefixFreeDescription_thresholdCode :
    IsPrefixFreeDescription thresholds thresholdCode := by
  rw [thresholds_eq_range]
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [thresholdCode_threshold, thresholdCode_threshold] at h
  rw [unary_prefix h]

/-- The Kraft weights of the unary description are the geometric weights. -/
example (t : ℕ) :
    isPrefixFreeDescription_thresholdCode.weighting
      ⟨threshold t, thresholds_eq_range ▸ ⟨t, rfl⟩⟩ = Weighting.geometric t := by
  simp [thresholdCode_threshold, unary]

/-- **The MDL bound for thresholds**: under every distribution, with probability at least
`1 - δ`, every threshold satisfies `L_D(threshold t) ≤ L_S(threshold t) +
√(((t + 1) log 2 + log (2 / δ)) / (2 m))`. -/
example (D : Measure (ℕ × Bool)) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D)
        {S | ∃ t : ℕ, (empiricalMiscount (threshold t) S : ℝ) / m +
          √(((t + 1 : ℕ) * Real.log 2 + Real.log (2 / δ)) / (2 * m)) <
            (error D (threshold t)).toReal} ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun S => ?_).trans
    (isPrefixFreeDescription_thresholdCode.mdl_bound
      (fun h _ => measurableSet_misclassified_nat h) D hm hδ)
  rintro ⟨t, ht⟩
  refine ⟨threshold t, thresholds_eq_range ▸ ⟨t, rfl⟩, ?_⟩
  rwa [thresholdCode_threshold, unary, List.length_append, List.length_replicate,
    List.length_singleton]

/-- The description `[]` of `fun _ => false` is a prefix of the description `[true]` of
`fun _ => true`: it is injective but not prefix-free, so Kraft's inequality does not apply. -/
example : ¬ IsPrefixFreeDescription ({fun _ => false, fun _ => true} : ConceptClass ℕ Bool)
    fun h => if h 0 then [true] else [] := by
  intro hd
  have := hd (fun _ => false) (by simp) (fun _ => true) (by simp) (by simp)
  have := congrFun this 0
  simp at this

/-! ### Nonuniform learnability -/

/-- **The thresholds are nonuniformly learnable** over all distributions. -/
example : IsNonuniformLearnable thresholds Set.univ :=
  isNonuniformLearnable_of_countable (thresholds_eq_range ▸ Set.countable_range _)
    fun h _ => measurableSet_misclassified_nat h

/-- The indicators of finite sets of naturals. -/
def finsetIndicators : ConceptClass ℕ Bool := Set.range fun s : Finset ℕ => fun x => decide (x ∈ s)

/-- The finite-set indicators shatter every finite set, so they have infinite VC dimension and are
not covered by the finite-VC theory. -/
theorem not_hasFiniteVCDim_finsetIndicators : ¬ HasFiniteVCDim finsetIndicators := by
  rw [hasFiniteVCDim_iff]
  rintro ⟨N, hN⟩
  have hsh : SetShatters finsetIndicators ↑(Finset.range (N + 1)) := by
    intro W' hW'
    have hfin : W'.Finite := (Finset.range (N + 1)).finite_toSet.subset hW'
    refine ⟨fun x => decide (x ∈ hfin.toFinset), ⟨hfin.toFinset, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Set.Finite.mem_toFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, hW' h⟩⟩
  have := hN _ hsh
  simp at this

/-- **The indicators of finite sets of naturals are nonuniformly learnable** over all
distributions, although their VC dimension is infinite. -/
example : IsNonuniformLearnable finsetIndicators Set.univ :=
  isNonuniformLearnable_of_countable (Set.countable_range _)
    fun h _ => measurableSet_misclassified_nat h

/-- **Strictness of nonuniform vs. PAC learnability** (§7.1): `finsetIndicators` is nonuniformly
learnable over all distributions, yet not PAC learnable because its VC dimension is infinite. -/
example : ¬ IsPACLearnable finsetIndicators Set.univ :=
  fun h => not_hasFiniteVCDim_finsetIndicators h.hasFiniteVCDim_of_univ

/-- **Nonuniform no-free-lunch** (Exercise 7.5.3): the class of all Boolean functions on `ℕ` is
not nonuniformly learnable over all distributions. -/
example : ¬ IsNonuniformLearnable (Set.univ : ConceptClass ℕ Bool) Set.univ :=
  not_isNonuniformLearnable_univ (Set.subset_univ _)

/-! ### Consistency and Memorize -/

/-- `memorize` outputs the majority label `true` at `0` on a sample with two `(0, true)` examples
and one `(0, false)` example. -/
example : memorize 3 ![(0, true), (0, true), (0, false)] 0 = true := by
  have hle := card_filter_le_memorize ![(0, true), (0, true), (0, false)] 0 true
  cases h : memorize 3 ![(0, true), (0, true), (0, false)] 0
  · rw [h] at hle
    exact absurd hle (by decide)
  · rfl

/-- **Universal consistency of Memorize** (Example 7.4, Exercise 7.6): on `(ℕ, Bool)`, `memorize`
is statistically consistent with respect to all Boolean functions and all distributions, even
though `Set.univ : ConceptClass ℕ Bool` is not nonuniformly learnable. -/
example : IsConsistentRule (memorize (α := ℕ) (β := Bool)) Set.univ Set.univ :=
  isConsistentRule_memorize

/-- **Positive witness for `IsNonuniformLearnerFor`**: every ERM rule for `thresholds` is a
rule-level nonuniform learner (and hence statistically consistent) over all distributions. -/
example : ∃ A : (m : ℕ) → Learner ℕ Bool m,
    IsNonuniformLearnerFor A thresholds Set.univ ∧ IsConsistentRule A thresholds Set.univ := by
  have hERM : IsERMLearnable thresholds Set.univ :=
    ((tfae_hasFiniteVCDim (C := thresholds)).out 2 6).mpr
      CslibFrontierTests.RealizablePAC.hasFiniteVCDim_thresholds
  have hne : thresholds.Nonempty := ⟨threshold 0, thresholds_eq_range ▸ ⟨0, rfl⟩⟩
  choose A hA using fun m => exists_isERM (m := m) hne
  exact ⟨A, hERM.isNonuniformLearnerFor hA, (hERM.isNonuniformLearnerFor hA).isConsistentRule⟩

/-- **Negative witness for statistical consistency**: the constant-`false` rule is not consistent
for `thresholds` over `Set.univ`, failing under `Measure.dirac (0, true)` against `threshold 0`. -/
example : ¬ IsConsistentRule (fun _ _ _ => false) thresholds Set.univ := by
  intro hcon
  let half : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : threshold 0 ∈ thresholds := thresholds_eq_range ▸ ⟨0, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hcon half half (threshold 0) h0 (Measure.dirac (0, true)) (Set.mem_univ _)
  have hbound := hm₀ m₀ le_rfl
  have herr0 : error (Measure.dirac (0, true)) (threshold 0) = 0 := by
    simp [error, threshold]
  have herrF : error (Measure.dirac (0, true)) (fun _ : ℕ => false) = 1 := by
    simp [error]
  have hall : {S : LabeledSample ℕ Bool m₀ |
      error (Measure.dirac (0, true)) (threshold 0) + ↑half.val <
        error (Measure.dirac (0, true)) (fun _ : ℕ => false)} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, herr0, herrF, zero_add]
    have : (half.val : ℝ≥0∞) < 1 := by
      simpa only [ENNReal.coe_one] using ENNReal.coe_lt_coe.mpr half.property.2
    exact this
  rw [hall, measure_univ] at hbound
  have hlt : (half.val : ℝ≥0∞) < 1 := by
    simpa only [ENNReal.coe_one] using ENNReal.coe_lt_coe.mpr half.property.2
  exact not_le_of_gt hlt hbound

/-- **Fixed-learner nonuniform learnability of an infinite-VC class** (Definition 7.1, Theorem 7.3):
a single `(ε, δ)`-independent SRM rule nonuniformly learns `finsetIndicators` over all
distributions and is therefore statistically consistent, despite `finsetIndicators` having infinite
VC dimension. -/
example : ∃ A : (m : ℕ) → Learner ℕ Bool m,
    IsNonuniformLearnerFor A finsetIndicators Set.univ ∧
      IsConsistentRule A finsetIndicators Set.univ := by
  have hcnt : finsetIndicators.Countable := Set.countable_range _
  obtain ⟨A, hA⟩ := isNonuniformLearnable_of_countable hcnt
    fun h _ => measurableSet_misclassified_nat h
  exact ⟨A, hA, hA.isConsistentRule⟩

/-- **Fixed-learner PAC implies nonuniform learnability**: every PAC learnable class (here
`thresholds`) admits a single `(ε, δ)`-independent nonuniform learner via
`IsPACLearnable.isNonuniformLearnable`. -/
example : ∃ A : (m : ℕ) → Learner ℕ Bool m, IsNonuniformLearnerFor A thresholds Set.univ :=
  (isPACLearnable_univ_iff_hasFiniteVCDim.2
    CslibFrontierTests.RealizablePAC.hasFiniteVCDim_thresholds).isNonuniformLearnable

/-- **Fixed-learner Theorem 7.2 characterization** (`isNonuniformLearnable_univ_iff` and
`isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`): `finsetIndicators` is nonuniformly
learnable iff it is a countable union of finite-VC (equivalently, agnostically PAC learnable)
classes, while `Set.univ : ConceptClass ℕ Bool` admits no fixed nonuniform learner. -/
example : (∃ H : ℕ → ConceptClass ℕ Bool, finsetIndicators = ⋃ n, H n ∧
    ∀ n, IsPACLearnable (H n) Set.univ) ∧
    ¬ ∃ A : (m : ℕ) → Learner ℕ Bool m,
      IsNonuniformLearnerFor A (Set.univ : ConceptClass ℕ Bool) Set.univ := by
  have hcnt : finsetIndicators.Countable := Set.countable_range _
  refine ⟨isNonuniformLearnable_univ_iff_iUnion_isPACLearnable.1 ?_,
    not_isNonuniformLearnable_univ (Set.subset_univ _)⟩
  exact isNonuniformLearnable_of_countable hcnt fun h _ => measurableSet_misclassified_nat h

/-! ### Explicit Theorem 7.5 SRM sample complexity with Basel weighting -/

/-- Nested finite threshold hierarchy `H_n = {threshold 0, ..., threshold n}`. -/
def thresholdPrefix (n : ℕ) : ConceptClass ℕ Bool :=
  {h | ∃ k ≤ n, h = threshold k}

theorem monotone_thresholdPrefix : Monotone thresholdPrefix := by
  rintro a b hab h ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans hab, rfl⟩

theorem hasUniformConvergence_thresholdPrefix (n : ℕ) :
    HasUniformConvergence (thresholdPrefix n) Set.univ := by
  classical
  intro ε δ hε _ hδ _
  let F : Finset (ℕ → Bool) := (Finset.range (n + 1)).image threshold
  have hF : (F : Set (ℕ → Bool)) = thresholdPrefix n := by
    ext h
    simp only [F, thresholdPrefix, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
      Set.mem_ofPred_eq, Nat.lt_succ_iff]
    exact ⟨fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩⟩
  refine ⟨Nat.ceil (Real.log (2 * F.card / δ) / (2 * ε ^ 2)) + 1, fun m hm D _ _ => ?_⟩
  rw [← hF]
  refine measure_pi_not_isRepresentative_le_of_log_le D
    (fun h _ => measurableSet_misclassified_nat h) hε.le hδ ?_
  have hceil : Real.log (2 * F.card / δ) / (2 * ε ^ 2) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm)
  exact ((div_le_iff₀ (by positivity)).1 hceil).trans_eq (by ring)

/-- Two-point probability measure on `(0, true)` with weight `p` and `(0, false)` with weight
`1 - p`, for `0 ≤ p ≤ 1`. -/
private noncomputable def bernoulliZero (p : ℝ≥0) : Measure (ℕ × Bool) :=
  (p : ℝ≥0∞) • Measure.dirac (0, true) + (1 - (p : ℝ≥0∞)) • Measure.dirac (0, false)

private theorem isProbabilityMeasure_bernoulliZero {p : ℝ≥0} (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliZero p) := by
  refine ⟨?_⟩
  have hpE : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
  simp [bernoulliZero, add_tsub_cancel_of_le hpE]

private theorem error_bernoulliZero_threshold_zero {p : ℝ≥0} :
    error (bernoulliZero p) (threshold 0) = 1 - (p : ℝ≥0∞) := by
  simp [error, bernoulliZero, threshold]

private theorem measure_pi_bernoulliZero_allTrue_pos {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (m : ℕ) :
    (0 : ℝ≥0∞) <
      Measure.pi (fun _ : Fin m => bernoulliZero p) ({fun _ => (0, true)} : Set _) := by
  have : IsProbabilityMeasure (bernoulliZero p) := isProbabilityMeasure_bernoulliZero hp1
  have hpi : ({fun _ : Fin m => (0, true)} : Set (LabeledSample ℕ Bool m)) =
      Set.univ.pi fun _ => {(0, true)} := by
    ext S
    simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  simp only [bernoulliZero, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_one, Set.indicator_of_notMem,
    Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true, mul_zero, add_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_pos (ENNReal.coe_pos.mpr hp0) m

private theorem ucRate_le_one_test (H : ConceptClass ℕ Bool) (m : ℕ) (δ : ℝ) :
    ucRate H Set.univ m δ ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨zero_le_one, fun D _ _ => by
    have hemp : {S : LabeledSample ℕ Bool m | ¬ IsRepresentative D H 1 S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun S hS => hS (isRepresentative_one D H S)
    simp only [hemp, measure_empty, zero_le]⟩

/-- **Non-UC class returns `⊤`**: `ucSampleComplexity finsetIndicators Set.univ (1 / 2) (1 / 2) = ⊤`
because for any sample size `m`, under the uniform measure on `{(0, false), ..., (2m, false)}`,
every all-`false` sample misses at least `m + 1` points, so the indicator of the missed points has
zero empirical error and true error `(m + 1) / (2 m + 1) > 1 / 2`. -/
example : ucSampleComplexity finsetIndicators Set.univ (1 / 2) (1 / 2) = ⊤ := by
  classical
  refine eq_top_iff.mpr (le_iInf fun m => le_iInf fun ⟨_, hm⟩ => ?_)
  let N : ℕ := 2 * m + 1
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by positivity
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  let D : Measure (ℕ × Bool) := (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (k, false)
  have : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp [D, Finset.sum_const, nsmul_eq_mul, ENNReal.inv_mul_cancel hN0 hNtop]
  have hfalse : D {p : ℕ × Bool | p.2 = false} = 1 := by
    simp [D, Finset.sum_const, nsmul_eq_mul, ENNReal.inv_mul_cancel hN0 hNtop]
  have hall : Measure.pi (fun _ : Fin m => D) {S | ∀ i, (S i).2 = false} = 1 := by
    have heq : {S : LabeledSample ℕ Bool m | ∀ i, (S i).2 = false} =
        Set.univ.pi fun _ => {p : ℕ × Bool | p.2 = false} := by
      ext S
      simp
    rw [heq, Measure.pi_pi]
    simp [hfalse]
  have hsub : {S : LabeledSample ℕ Bool m | ∀ i, (S i).2 = false} ⊆
      {S | ¬ IsRepresentative D finsetIndicators (1 / 2) S} := by
    intro S hS hrep
    let seen : Finset ℕ := Finset.univ.image fun i : Fin m => (S i).1
    let s : Finset ℕ := Finset.range N \ seen
    let h : ℕ → Bool := fun x => decide (x ∈ s)
    have hmis : empiricalMiscount h S = 0 := by
      simp only [empiricalMiscount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi : (S i).1 ∉ s := fun hmem => (Finset.mem_sdiff.1 hmem).2
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
      simp [h, hi, hS i]
    have herr : error D h = (N : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞) := by
      have hcard : (∑ k ∈ Finset.range N,
          if k ∈ s then (1 : ℝ≥0∞) else 0) = s.card := by
        have hsub' : s ⊆ Finset.range N := Finset.sdiff_subset
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub']
      simp [error, D, h, Set.indicator_apply, hcard]
    have hscard : m + 1 ≤ s.card := by
      have hseen : seen.card ≤ m := Finset.card_image_le.trans (by simp)
      have hsle : N - seen.card ≤ s.card := by
        simpa [s, Finset.card_range] using Finset.le_card_sdiff seen (Finset.range N)
      have hNdef : N = 2 * m + 1 := rfl
      omega
    have htoReal : (1 / 2 : ℝ) < (error D h).toReal := by
      rw [herr, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, inv_mul_eq_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
      have hcast : (m + 1 : ℝ) ≤ s.card := by exact_mod_cast hscard
      have hNcast : (N : ℝ) = 2 * m + 1 := by exact_mod_cast (rfl : N = 2 * m + 1)
      linarith
    have hbd := hrep h ⟨s, rfl⟩
    rw [hmis, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg] at hbd
    linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
    hall ▸ (measure_mono hsub).trans (hm m le_rfl D (Set.mem_univ D))
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

/-- **`ucSampleComplexity` returns `⊤` at `δ ≤ 0` and at `ε = 0`** even for the finite singleton
class `thresholdPrefix 0 = {threshold 0}`: under `bernoulliZero (1 / 2)`, every all-`(0, true)`
sample occurs with positive probability `2⁻ᵐ` and misses true error `1 / 2`, while at `ε = 0` no
odd sample size can match true error `1 / 2`. -/
example : (∀ δ ≤ 0, ucSampleComplexity (thresholdPrefix 0) Set.univ (1 / 4) δ = ⊤) ∧
    ucSampleComplexity (thresholdPrefix 0) Set.univ 0 (1 / 20) = ⊤ := by
  let half : ℝ≥0 := 1 / 2
  have : IsProbabilityMeasure (bernoulliZero half) :=
    isProbabilityMeasure_bernoulliZero (by norm_num [half])
  have herr : (error (bernoulliZero half) (threshold 0)).toReal = 1 / 2 := by
    rw [error_bernoulliZero_threshold_zero,
      ENNReal.toReal_sub_of_le (by norm_num [half]) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal]
    norm_num [half]
  refine ⟨fun δ hδ => eq_top_iff.mpr (le_iInf fun m => le_iInf fun ⟨_, hm⟩ => ?_),
    eq_top_iff.mpr (le_iInf fun m₀ => le_iInf fun ⟨_, hm₀⟩ => ?_)⟩
  · let S₀ : LabeledSample ℕ Bool m := fun _ => (0, true)
    have hS₀ :
        S₀ ∈ {S | ¬ IsRepresentative (bernoulliZero half) (thresholdPrefix 0) (1 / 4) S} := by
      intro hrep
      have hmis : empiricalMiscount (threshold 0) S₀ = 0 := by
        simp [empiricalMiscount, threshold, S₀]
      have hbd := hrep (threshold 0) ⟨0, le_rfl, rfl⟩
      rw [hmis, Nat.cast_zero, zero_div, herr] at hbd
      norm_num at hbd
    have hpos : (0 : ℝ≥0∞) < Measure.pi (fun _ : Fin m => bernoulliZero half) {S₀} :=
      measure_pi_bernoulliZero_allTrue_pos (by norm_num [half]) (by norm_num [half]) m
    have hle : Measure.pi (fun _ : Fin m => bernoulliZero half) {S₀} ≤ 0 := by
      simpa [ENNReal.ofReal_of_nonpos hδ] using
        (measure_mono (Set.singleton_subset_iff.2 hS₀)).trans
          (hm m le_rfl (bernoulliZero half) (Set.mem_univ _))
    exact absurd (hpos.trans_le hle) (lt_irrefl 0)
  · let m := 2 * m₀ + 1
    have hsub : Set.univ ⊆
        {S : LabeledSample ℕ Bool m |
          ¬ IsRepresentative (bernoulliZero half) (thresholdPrefix 0) 0 S} := by
      intro S _ hrep
      have hbd := hrep (threshold 0) ⟨0, le_rfl, rfl⟩
      rw [herr, abs_nonpos_iff, sub_eq_zero, div_eq_iff (by positivity : (m : ℝ) ≠ 0)] at hbd
      have heq : 2 * empiricalMiscount (threshold 0) S = 2 * m₀ + 1 := by
        exact_mod_cast (by linarith : (2 : ℝ) * empiricalMiscount (threshold 0) S = m)
      omega
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 20) := by
      have := (measure_mono hsub).trans (hm₀ m (by omega) (bernoulliZero half) (Set.mem_univ _))
      rwa [measure_univ] at this
    have hlt : ENNReal.ofReal (1 / 20) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
    exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

/-- **`ucRate` avoids degenerate collapse at `m = 0` and at `δ ≤ 0`**: on `thresholdPrefix 0` over
`Set.univ`, `ucRate = 1` at `m = 0` for every `δ < 1` (witnessed by `Measure.dirac (0, false)`)
and at every `m : ℕ` for every `δ ≤ 0` (witnessed by `bernoulliZero ((1 - ε) / 2)`). -/
example : (∀ δ < (1 : ℝ), ucRate (thresholdPrefix 0) Set.univ 0 δ = 1) ∧
    (∀ (m : ℕ) (δ : ℝ), δ ≤ 0 → ucRate (thresholdPrefix 0) Set.univ m δ = 1) := by
  refine ⟨fun δ hδ => le_antisymm (ucRate_le_one_test _ _ _) (le_csInf
    ⟨1, zero_le_one, fun D _ _ => by
      have hemp :
          {S : LabeledSample ℕ Bool 0 | ¬ IsRepresentative D (thresholdPrefix 0) 1 S} = ∅ :=
        Set.eq_empty_of_forall_notMem fun S hS => hS (isRepresentative_one D _ S)
      simp only [hemp, measure_empty, zero_le]⟩ fun ε ⟨_, hε⟩ => ?_),
    fun m δ hδ => le_antisymm (ucRate_le_one_test _ _ _) (le_csInf
      ⟨1, zero_le_one, fun D _ _ => by
        have hemp :
            {S : LabeledSample ℕ Bool m | ¬ IsRepresentative D (thresholdPrefix 0) 1 S} = ∅ :=
          Set.eq_empty_of_forall_notMem fun S hS => hS (isRepresentative_one D _ S)
        simp only [hemp, measure_empty, zero_le]⟩ fun ε ⟨hε0, hε⟩ => ?_)⟩
  · by_contra hlt
    push Not at hlt
    have hsub : Set.univ ⊆
        {S : LabeledSample ℕ Bool 0 |
          ¬ IsRepresentative (Measure.dirac (0, false)) (thresholdPrefix 0) ε S} := by
      intro S _ hrep
      have hbd := hrep (threshold 0) ⟨0, le_rfl, rfl⟩
      have herr : error (Measure.dirac (0, false)) (threshold 0) = 1 := by
        simp [error, threshold]
      rw [herr, ENNReal.toReal_one, Nat.cast_zero, div_zero, zero_sub, abs_neg, abs_one] at hbd
      linarith
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
      have := (measure_mono hsub).trans (hε (Measure.dirac (0, false)) (Set.mem_univ _))
      rwa [measure_univ] at this
    have hlt' : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hδ
    exact absurd (h1.trans_lt hlt') (lt_irrefl 1)
  · by_contra hlt
    push Not at hlt
    let p : ℝ≥0 := ⟨(1 - ε) / 2, by linarith⟩
    have hp0 : (0 : ℝ≥0) < p := by change (0 : ℝ) < (1 - ε) / 2; linarith
    have hp1 : p ≤ 1 := by change (1 - ε) / 2 ≤ 1; linarith
    have : IsProbabilityMeasure (bernoulliZero p) := isProbabilityMeasure_bernoulliZero hp1
    let S₀ : LabeledSample ℕ Bool m := fun _ => (0, true)
    have hS₀ : S₀ ∈ {S | ¬ IsRepresentative (bernoulliZero p) (thresholdPrefix 0) ε S} := by
      intro hrep
      have hmis : empiricalMiscount (threshold 0) S₀ = 0 := by
        simp [empiricalMiscount, threshold, S₀]
      have hbd := hrep (threshold 0) ⟨0, le_rfl, rfl⟩
      have herr : (error (bernoulliZero p) (threshold 0)).toReal = 1 - (p : ℝ) := by
        rw [error_bernoulliZero_threshold_zero,
          ENNReal.toReal_sub_of_le (by exact_mod_cast hp1) ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.coe_toReal]
      rw [hmis, Nat.cast_zero, zero_div, herr, zero_sub, abs_neg,
        abs_of_nonneg (by change (0 : ℝ) ≤ 1 - (1 - ε) / 2; linarith)] at hbd
      change 1 - (1 - ε) / 2 ≤ ε at hbd
      linarith
    have hpos : (0 : ℝ≥0∞) < Measure.pi (fun _ : Fin m => bernoulliZero p) {S₀} :=
      measure_pi_bernoulliZero_allTrue_pos hp0 hp1 m
    have hle : Measure.pi (fun _ : Fin m => bernoulliZero p) {S₀} ≤ 0 := by
      simpa [ENNReal.ofReal_of_nonpos hδ] using
        (measure_mono (Set.singleton_subset_iff.2 hS₀)).trans
          (hε (bernoulliZero p) (Set.mem_univ _))
    exact absurd (hpos.trans_le hle) (lt_irrefl 0)

/-- Non-vacuous sharp positive bounds on `ucSampleComplexity` and `ucRate` for
`thresholdPrefix 0 = {threshold 0}` at `ε = 1/20` and Basel-weighted confidence
`δ = 6 * (1/20) / π²`: `ucSampleComplexity` is concretely bounded by
`⌈log (2 / δ) / (2 ε²)⌉ + 1` (and `< ⊤` via `HasUniformConvergence.ucSampleComplexity_lt_top`),
`ucRate` at that sample size is at most `1/20` via `ucRate_le_of_ucSampleComplexity_le`, and
`ucRate_mono` holds both across classes/weights and down to `δ' = 0`. -/
example :
    let mBound : ℕ :=
      Nat.ceil (Real.log (2 / (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2)) /
        (2 * ((1 / 10 : ℝ) / 2) ^ 2)) + 1
    ucSampleComplexity (thresholdPrefix 0) Set.univ ((1 / 10 : ℝ) / 2)
        (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2) ≤ (mBound : ℕ∞) ∧
      ucRate (thresholdPrefix 0) Set.univ mBound
        (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2) ≤ (1 / 10 : ℝ) / 2 ∧
      ucRate (thresholdPrefix 0) Set.univ 100 (Weighting.basel 0 * (1 / 20)) ≤
        ucRate (thresholdPrefix 1) Set.univ 100 (Weighting.basel 1 * (1 / 20)) ∧
      ucRate (thresholdPrefix 0) Set.univ 100 (Weighting.basel 0 * (1 / 20)) ≤
        ucRate (thresholdPrefix 0) Set.univ 100 0 := by
  classical
  dsimp only
  have hle : ucSampleComplexity (thresholdPrefix 0) Set.univ ((1 / 10 : ℝ) / 2)
      (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2) ≤
    ((Nat.ceil (Real.log (2 / (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2)) /
      (2 * ((1 / 10 : ℝ) / 2) ^ 2)) + 1 : ℕ) : ℕ∞) := by
    refine iInf₂_le _ ⟨Nat.succ_pos _, fun m hm D _ _ => ?_⟩
    have hsing : (({threshold 0} : Finset (ℕ → Bool)) : Set (ℕ → Bool)) = thresholdPrefix 0 := by
      ext h
      simp [thresholdPrefix]
    rw [← hsing]
    refine measure_pi_not_isRepresentative_le_of_log_le D
      (H := {threshold 0}) (fun h _ => measurableSet_misclassified_nat h)
      (by norm_num) (by positivity) ?_
    have hceil : Real.log (2 / (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2)) /
        (2 * ((1 / 10 : ℝ) / 2) ^ 2) ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm)
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    exact ((div_le_iff₀ (by norm_num)).1 hceil).trans_eq (by ring)
  refine ⟨hle, ucRate_le_of_ucSampleComplexity_le (by norm_num) hle,
    ucRate_mono (monotone_thresholdPrefix (Nat.zero_le 1)) ?_,
    ucRate_mono subset_rfl (mul_nonneg (Weighting.basel.pos 0).le (by norm_num))⟩
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  simp only [Weighting.basel_apply]
  gcongr
  norm_num

/-- **Concrete Theorem 7.5 witness** (`exists_srm_nonuniform_rate_basel`,
`IsSRM.measure_pi_lt_error_le_basel`, and `HasUniformConvergence.ucSampleComplexity_lt_top`): for
`thresholdPrefix` and `δ = 1/20`, the Basel-weighted `ucSampleComplexity` threshold is finite, and
there exists an SRM rule `A` with Basel-weighted `ucRate` penalties achieving excess risk at most
`1/10` over `threshold 0` with probability at least `19/20` at every `m : ℕ` with
`ucSampleComplexity (thresholdPrefix 0) Set.univ ((1/10)/2) (6 * (1/20) / (π * 1)²) ≤ m`. -/
example :
    ucSampleComplexity (thresholdPrefix 0) Set.univ ((1 / 10 : ℝ) / 2)
        (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2) < ⊤ ∧
    ∃ A : (m : ℕ) → Learner ℕ Bool m,
      (∀ m, IsSRM (A m) thresholdPrefix
        (fun j => ucRate (thresholdPrefix j) Set.univ m (Weighting.basel j * (1 / 20 : ℝ)))) ∧
      ∀ m : ℕ, ucSampleComplexity (thresholdPrefix 0) Set.univ ((1 / 10 : ℝ) / 2)
          (6 * (1 / 20 : ℝ) / (Real.pi * ((0 : ℕ) + 1)) ^ 2) ≤ (m : ℕ∞) →
        ∀ (D : Measure (ℕ × Bool)) [IsProbabilityMeasure D],
          Measure.pi (fun _ : Fin m => D)
            {S | error D (threshold 0) + ((1 / 10 : ℝ≥0) : ℝ≥0∞) < error D (A m S)} ≤
              ((1 / 20 : ℝ≥0) : ℝ≥0∞) := by
  let ε₀ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 10, by norm_num, by norm_num⟩
  let δ₀ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 20, by norm_num, by norm_num⟩
  obtain ⟨A, hSRM, hbound⟩ := exists_srm_nonuniform_rate_basel (𝒟 := Set.univ)
    monotone_thresholdPrefix δ₀
  have h0 : threshold 0 ∈ thresholdPrefix 0 := ⟨0, le_rfl, rfl⟩
  refine ⟨(hasUniformConvergence_thresholdPrefix 0).ucSampleComplexity_lt_top (by norm_num)
    (by positivity), A, fun m => ?_, fun m hm D _ => ?_⟩
  · simpa [δ₀] using hSRM m ⟨0, threshold 0, h0⟩
  · exact hbound ε₀ 0 (threshold 0) h0 m (by simpa [ε₀, δ₀] using hm) D (Set.mem_univ D)

/-- Monotone bounded penalties (without diverging to infinity) admit an exact SRM learner via
`exists_isSRM_of_monotone`. -/
example (m : ℕ) : ∃ A : Learner ℕ Bool m,
    IsSRM A thresholdPrefix (fun n => 1 - 1 / (n + 1 : ℝ)) := by
  refine exists_isSRM_of_monotone (H := thresholdPrefix) ⟨0, threshold 0, 0, le_rfl, rfl⟩
    fun a b hab => ?_
  have hle : (1 : ℝ) / (b + 1 : ℝ) ≤ 1 / (a + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  linarith

end CslibFrontierTests.NonuniformPAC
