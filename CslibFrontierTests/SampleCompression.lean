/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Halving
import CslibFrontier.MachineLearning.PACLearning.Compression.Agnostic
import CslibFrontier.MachineLearning.PACLearning.Compression.MistakeBound
import CslibFrontier.MachineLearning.PACLearning.Compression.MoranYehudayoff
import CslibFrontier.MachineLearning.PACLearning.Compression.Order
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.ExpectedErrorLowerBound
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.HammingBallSharpness
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.HypergraphExcess
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.OrientationAndLearner
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.SampleCompression

/-!
# Concrete sample compression scheme and non-compressibility tests

Checks threshold, interval, halving, agnostic (`GeneralCompressionScheme`), and multiclass list
(`UnlabeledListCompressionScheme`, `UnorderedListCompressionScheme`) compression schemes on
realizable, noisy non-realizable, and infinite-label concrete classes, and proves that
`Set.univ : ConceptClass ℕ Bool` admits no finite sample compression scheme.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SampleCompression

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound

private def thresholdSample : LabeledSample ℕ Bool 4 :=
  ![(3, true), (7, false), (4, true), (0, true)]

private def intervalSample : LabeledSample ℕ Bool 5 :=
  ![(4, true), (1, false), (2, true), (8, false), (5, true)]

-- Threshold scheme keeps the largest positive example; fails on a non-realizable sample.
example : lowerSetScheme.compress thresholdSample = [2] ∧
    (∀ i, lowerSetScheme.learner thresholdSample (thresholdSample i).1 = (thresholdSample i).2) ∧
    lowerSetScheme.learner (![(1, false), (2, true)] : LabeledSample ℕ Bool 2) 1 = true := by
  decide

-- Interval scheme keeps smallest and largest positive examples.
example : (ordConnectedScheme.ofSubset lowerSetClass_subset_ordConnectedClass).compress
      thresholdSample = [3, 2] ∧
    ordConnectedScheme.compress intervalSample = [2, 4] ∧
    ∀ i, ordConnectedScheme.learner intervalSample (intervalSample i).1 =
      (intervalSample i).2 := by
  decide

private def three : Finset (Fin 2 → Bool) :=
  {fun _ => false, fun i => decide (i = 1), fun _ => true}

private theorem mistakeBound_halving_three_le :
    mistakeBound (halving three) (three : Set _) ≤ (1 : ℕ) :=
  (mistakeBound_halving_le three).trans (by decide)

private def halvingScheme : SampleCompressionScheme (three : Set (Fin 2 → Bool)) 1 :=
  .ofMistakeBound (halving three) mistakeBound_halving_three_le

private def falseSample : LabeledSample (Fin 2) Bool 3 := ![(0, false), (1, false), (0, false)]

-- Halving keeps the mistake example `[1]`, and keeps `[]` when making zero mistakes.
example : halvingScheme.compress falseSample = [1] ∧
    (∀ i, halvingScheme.learner falseSample (falseSample i).1 = (falseSample i).2) ∧
    halvingScheme.compress (![(0, false), (1, true)] : LabeledSample (Fin 2) Bool 2) = [] := by
  decide

-- Negative witness: `Set.univ : ConceptClass ℕ Bool` has infinite VC dimension, hence no scheme.
example : ¬ ∃ k : ℕ, Nonempty (SampleCompressionScheme (Set.univ : ConceptClass ℕ Bool) k) := by
  rw [exists_sampleCompressionScheme_iff_hasFiniteVCDim, hasFiniteVCDim_iff]
  rintro ⟨d, hd⟩
  have hsh : SetShatters (Set.univ : ConceptClass ℕ Bool) ↑(Finset.range (d + 1)) := by
    intro A hA
    classical
    refine ⟨fun n => decide (n ∈ A), Set.mem_univ _, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hA hx⟩⟩
  have hle := hd (Finset.range (d + 1)) hsh
  simp only [Finset.card_range] at hle
  omega

section Agnostic

open MeasureTheory
open scoped ENNReal

/-- Size-`1` general compression scheme keeping index `0` and outputting its constant label. -/
private def firstLabelScheme : GeneralCompressionScheme Bool Bool 1 where
  compress {m} _ := if h : 0 < m then [⟨0, h⟩] else []
  reconstruct xs _ := match xs with | (_, y) :: _ => y | [] => false
  length_compress_le {m} _ := by split_ifs <;> simp

/-- Non-realizable noisy distribution on `Bool × Bool` with Bayes error `1 / 4`. -/
private noncomputable def noisyBoolMeasure : Measure (Bool × Bool) :=
  ((3 / 4 : ℝ≥0∞) • Measure.dirac (false, true)) +
    ((1 / 4 : ℝ≥0∞) • Measure.dirac (false, false))

private instance : IsProbabilityMeasure noisyBoolMeasure := by
  constructor
  rw [noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, ← ENNReal.add_div]
  have h4 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
  rw [h4]
  exact ENNReal.div_self (by norm_num) (by norm_num)

-- Concrete held-out miscount `1` and error `1 / 3` on a 4-point sample.
example :
    let S : LabeledSample Bool Bool 4 := fun i =>
      if i.val = 2 then (false, false) else (false, true)
    let J := firstLabelScheme.keptSet S
    heldOutMiscount J (firstLabelScheme.learner S) S = 1 ∧
      heldOutError J (firstLabelScheme.learner S) S = 1 / 3 := by
  intro S J
  have hkeep : J = ({0} : Finset (Fin 4)) := by
    simp [J, GeneralCompressionScheme.keptSet, firstLabelScheme]
  have hlearn : firstLabelScheme.learner S = fun _ => true := by
    funext x
    simp [GeneralCompressionScheme.learner, firstLabelScheme, S]
  have hcard : Jᶜ.card = 3 := by rw [hkeep]; decide
  have hmis : heldOutMiscount J (firstLabelScheme.learner S) S = 1 := by
    rw [heldOutMiscount, hkeep, hlearn]
    decide
  refine ⟨hmis, ?_⟩
  rw [heldOutError, hmis, hcard]
  norm_num

-- Non-realizable witness (`error ≥ 1 / 4` for every hypothesis) and `< 1` Hoeffding bound.
example (h : Bool → Bool) : (1 / 4 : ℝ≥0∞) ≤ error noisyBoolMeasure h := by
  rw [error, noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  cases hb : h false
  · have h1 : (false, true) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h1, mul_one]
    exact (ENNReal.div_le_div_right (by norm_num) 4).trans le_self_add
  · have h2 : (false, false) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h2, mul_one]
    exact le_add_self

example :
    Measure.pi (fun _ : Fin 10 => noisyBoolMeasure)
        {S | Real.sqrt ((1 * Real.log (10 + 1 : ℝ) + Real.log (2 / (1 / 10 : ℝ))) /
            (2 * ((10 - 1 : ℕ) : ℝ))) ≤
          |heldOutError (firstLabelScheme.keptSet S) (firstLabelScheme.learner S) S -
            (error noisyBoolMeasure (firstLabelScheme.learner S)).toReal|} ≤
      ENNReal.ofReal (1 / 10) := by
  simpa using firstLabelScheme.measure_pi_hoeffding_gt_le (measurableReconstruction_of_countable _)
    noisyBoolMeasure (m := 10) (by omega) (δ := 1 / 10) (by norm_num)

end Agnostic

section ListCompression

open Finset

/-- Constructive unlabeled `(1, 1, 1)`-list sample compression scheme for `lowerSetClass ℕ`:
compresses a finite sample to its largest positive point (or `∅` if none exists). -/
private def lowerSetUnlabeled : UnlabeledListCompressionScheme (lowerSetClass ℕ) 1 1 1 where
  reconstruct S _ x := if h : S.Nonempty then {decide (x ≤ S.max' h)} else {false}
  list_card_le S _ x := by
    split_ifs <;> simp
  compress_exists U c hc := by
    let P : Finset ℕ := U.filter fun x => c x = true
    by_cases hP : P.Nonempty
    · refine ⟨{P.max' hP}, 0, ?_, by simp, fun x hxU => ?_⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.max'_mem P hP)).1
      · have hmax_true : c (P.max' hP) = true := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
        have hiff : c x = true ↔ x ≤ P.max' hP :=
          ⟨fun hx => Finset.le_max' P x (Finset.mem_filter.mpr ⟨hxU, hx⟩),
            fun hxm => mem_lowerSetClass.mp hc hxm hmax_true⟩
        have hcx : c x = decide (x ≤ P.max' hP) :=
          Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)
        simp [hcx]
    · refine ⟨∅, 0, Finset.empty_subset _, by simp, fun x hxU => ?_⟩
      have hfalse : c x = false :=
        Bool.eq_false_iff.mpr fun hx => hP ⟨x, Finset.mem_filter.mpr ⟨hxU, hx⟩⟩
      simp [hfalse]

-- `lowerSetClass ℕ` has `HasListDSDimLe 1 1` and exact `dsDim (lowerSetClass ℕ) = 1`.
example : HasListDSDimLe 1 1 (lowerSetClass ℕ) ∧ dsDim (lowerSetClass ℕ) = 1 := by
  have hle_list : HasListDSDimLe 1 1 (lowerSetClass ℕ) :=
    dsDim_le_of_unlabeledCompression lowerSetUnlabeled
  have hle_ds : dsDim (lowerSetClass ℕ) ≤ 1 :=
    dsDim_le_of_unlabeledListCompression lowerSetUnlabeled
  have hsh : DSShatters (lowerSetClass ℕ) (↑({0} : Finset ℕ) : Set ℕ) := by
    refine ⟨Finset.univ, fun f _ => ?_, ⟨Finset.univ_nonempty, fun f _ i => ?_⟩⟩
    · cases h0 : f ⟨0, by simp⟩
      · refine ⟨fun _ => false, mem_lowerSetClass.mpr fun _ _ _ h => by simp at h,
          funext fun x => ?_⟩
        have hx : x = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
        subst hx
        simp [h0]
      · refine ⟨fun _ => true, mem_lowerSetClass.mpr fun _ _ _ _ => rfl, funext fun x => ?_⟩
        have hx : x = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
        subst hx
        simp [h0]
    · refine ⟨fun j => !f j, Finset.mem_univ _, by simp, fun j hj => ?_⟩
      exfalso
      apply hj
      exact Subtype.ext ((Finset.mem_singleton.mp j.property).trans
        (Finset.mem_singleton.mp i.property).symm)
  have hge_ds : (1 : ℕ∞) ≤ dsDim (lowerSetClass ℕ) := by
    simpa using hsh.card_le_dsDim
  exact ⟨hle_list, le_antisymm hle_ds hge_ds⟩

/-- Infinite-label class on `ℕ → ℕ` whose concepts agree at every point with either a threshold
indicator `(if x ≤ n then 0 else 1)` or the label `2`. -/
private def natThresholdOrTwo : ConceptClass ℕ ℕ :=
  {c : ℕ → ℕ | ∃ n : ℕ, ∀ x : ℕ, c x = (if x ≤ n then 0 else 1) ∨ c x = 2}

/-- Unlabeled `(2, 1, 1)`-list compression scheme for `natThresholdOrTwo`. -/
private def natThresholdOrTwoUnlabeled :
    UnlabeledListCompressionScheme natThresholdOrTwo 2 1 1 where
  reconstruct S _ x := if h : S.Nonempty then {if x ≤ S.max' h then 0 else 1, 2} else {1, 2}
  list_card_le S _ x := by
    split_ifs <;> decide
  compress_exists U c hc := by
    rcases hc with ⟨n, hc⟩
    let P : Finset ℕ := U.filter fun x => x ≤ n
    by_cases hP : P.Nonempty
    · refine ⟨{P.max' hP}, 0, ?_, by simp, fun x hxU => ?_⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.max'_mem P hP)).1
      · have hmax_le : P.max' hP ≤ n := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
        have hiff : x ≤ n ↔ x ≤ P.max' hP :=
          ⟨fun hxn => Finset.le_max' P x (Finset.mem_filter.mpr ⟨hxU, hxn⟩),
            fun hxm => hxm.trans hmax_le⟩
        have hif : (if x ≤ P.max' hP then (0 : ℕ) else 1) = if x ≤ n then 0 else 1 := by
          by_cases hxn : x ≤ n
          · simp [hxn, hiff.mp hxn]
          · simp [hxn, mt hiff.mpr hxn]
        rcases hc x with h01 | h2
        · simp [hif, h01]
        · simp [h2]
    · refine ⟨∅, 0, Finset.empty_subset _, by simp, fun x hxU => ?_⟩
      have hnot : ¬ x ≤ n := fun hxn => hP ⟨x, Finset.mem_filter.mpr ⟨hxU, hxn⟩⟩
      rcases hc x with h01 | h2
      · simp [hnot] at h01
        simp [h01]
      · simp [h2]

private theorem two_pow_mul_succ_lt_three_pow {m : ℕ} (hm : 4 ≤ m) :
    2 ^ m * (1 + m) < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 2 ^ (k + 1) * (1 + (k + 1))
        = 2 ^ k * (2 * (k + 2)) := by ring
      _ ≤ 2 ^ k * (3 * (1 + k)) := Nat.mul_le_mul_left (2 ^ k) (by omega)
      _ = 3 * (2 ^ k * (1 + k)) := by ring
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (k + 1) := by ring

-- `natThresholdOrTwo` genuinely `2`-DS-shatters `{1}` and satisfies `HasListDSDimLe 2 3` via
-- `unlabeledListCompression_ds_bound`.
example : ListDSShatters 2 natThresholdOrTwo {1} ∧ HasListDSDimLe 2 3 natThresholdOrTwo := by
  constructor
  · let P : Finset (({1} : Finset ℕ) → ℕ) := {fun _ => 0, fun _ => 1, fun _ => 2}
    have hPcard : P.card = 3 := by
      have h01 : (fun _ : ({1} : Finset ℕ) => (0 : ℕ)) ≠ fun _ => 1 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      have h02 : (fun _ : ({1} : Finset ℕ) => (0 : ℕ)) ≠ fun _ => 2 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      have h12 : (fun _ : ({1} : Finset ℕ) => (1 : ℕ)) ≠ fun _ => 2 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      simp [P, h01, h02, h12]
    refine ⟨P, ⟨Finset.insert_nonempty _ _, fun f _ i => ⟨P, Finset.Subset.rfl, by omega, ?_⟩⟩,
      fun f hf => ?_⟩
    · intro g _ j hj
      exfalso
      apply hj
      exact Subtype.ext ((Finset.mem_singleton.mp j.property).trans
        (Finset.mem_singleton.mp i.property).symm)
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · refine ⟨fun x => if x ≤ 1 then 0 else 1, ⟨1, fun _ => Or.inl rfl⟩, fun x => ?_⟩
        have hx : x.val = 1 := Finset.mem_singleton.mp x.property
        simp [hx]
      · refine ⟨fun x => if x ≤ 0 then 0 else 1, ⟨0, fun _ => Or.inl rfl⟩, fun x => ?_⟩
        have hx : x.val = 1 := Finset.mem_singleton.mp x.property
        simp [hx]
      · exact ⟨fun _ => 2, ⟨0, fun _ => Or.inr rfl⟩, fun _ => rfl⟩
  · intro W hW
    have hb := unlabeledListCompression_ds_bound natThresholdOrTwoUnlabeled hW
    have hsum : ∑ r ∈ Finset.range 2, W.card.choose r = 1 + W.card := by
      simp [Finset.sum_range_succ]
    rw [hsum, one_mul] at hb
    change 3 ^ W.card ≤ 2 ^ W.card * (1 + W.card) at hb
    by_contra hgt
    have hlt := two_pow_mul_succ_lt_three_pow (by omega : 4 ≤ W.card)
    omega

/-- Infinite-label concept class of two-valued functions `ℕ → ℕ`. -/
private def natTwoLabelClass : ConceptClass ℕ ℕ :=
  {c : ℕ → ℕ | ∃ a b : ℕ, ∀ x : ℕ, c x = a ∨ c x = b}

/-- Unordered labeled `(2, 2, 1)`-list compression scheme for `natTwoLabelClass`: reconstructs the
set of labels occurring in the compressed labeled subset whenever at most `2` distinct labels
appear. -/
private def natTwoLabelUnordered : UnorderedListCompressionScheme natTwoLabelClass 2 2 1 where
  reconstruct T _ _ := if (T.image Prod.snd).card ≤ 2 then T.image Prod.snd else ∅
  list_card_le T _ _ := by
    split_ifs with h
    · exact h
    · simp
  compress_exists U c hc := by
    classical
    rcases hc with ⟨a, b, hc⟩
    let pick (v : ℕ) : Finset ℕ := if h : ∃ x ∈ U, c x = v then {h.choose} else ∅
    have hpick_sub (v : ℕ) : pick v ⊆ U := by
      dsimp only [pick]
      split_ifs with h
      · exact Finset.singleton_subset_iff.mpr h.choose_spec.1
      · exact Finset.empty_subset _
    have hpick_card (v : ℕ) : (pick v).card ≤ 1 := by
      dsimp only [pick]
      split_ifs <;> simp
    let S : Finset ℕ := pick a ∪ pick b
    have hScard : S.card ≤ 2 :=
      (Finset.card_union_le (pick a) (pick b)).trans (Nat.add_le_add (hpick_card a) (hpick_card b))
    let T : Finset (ℕ × ℕ) := S.image fun z => (z, c z)
    have hTimg_sub : T.image Prod.snd ⊆ {a, b} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      rcases hc z with hza | hzb
      · simp [hza]
      · simp [hzb]
    have hTimg_card : (T.image Prod.snd).card ≤ 2 :=
      (Finset.card_le_card hTimg_sub).trans Finset.card_le_two
    have hmem_of (v : ℕ) (hv : pick v ⊆ S) {x : ℕ} (hxU : x ∈ U) (hxv : c x = v) :
        c x ∈ T.image Prod.snd := by
      have hex : ∃ z ∈ U, c z = v := ⟨x, hxU, hxv⟩
      have hmemS : hex.choose ∈ S := hv (by simp [pick, hex])
      exact Finset.mem_image.mpr ⟨(hex.choose, c hex.choose),
        Finset.mem_image.mpr ⟨hex.choose, hmemS, rfl⟩, hex.choose_spec.2.trans hxv.symm⟩
    refine ⟨S, 0, Finset.union_subset (hpick_sub a) (hpick_sub b), hScard, fun x hxU => ?_⟩
    change c x ∈ if (T.image Prod.snd).card ≤ 2 then T.image Prod.snd else ∅
    simp only [hTimg_card, ↓reduceIte]
    rcases hc x with hxa | hxb
    · exact hmem_of a Finset.subset_union_left hxU hxa
    · exact hmem_of b Finset.subset_union_right hxU hxb

-- `natTwoLabelClass` genuinely `3`-DS-shatters `{0, 1}` while `listCompression_ds_bound` rules
-- out `3`-DS-shattering any `7`-element set (such as `Finset.range 7`).
example :
    ListDSShatters 3 natTwoLabelClass {0, 1} ∧
      ¬ ListDSShatters 3 natTwoLabelClass (Finset.range 7) := by
  classical
  constructor
  · let W : Finset ℕ := {0, 1}
    let lift (g : W → Fin 4) : W → ℕ := fun x => (g x).val
    have hlift_inj : Function.Injective lift := fun g₁ g₂ h =>
      funext fun x => Fin.ext (congrFun h x)
    let P : Finset (W → ℕ) := Finset.univ.image lift
    refine ⟨P, ⟨Finset.univ_nonempty.image _, fun f hf i => ?_⟩, fun f hf => ?_⟩
    · rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
      let fib : Finset (W → ℕ) :=
        Finset.univ.image fun y : Fin 4 => lift (Function.update g i y)
      have hfib_inj : Function.Injective fun y : Fin 4 => lift (Function.update g i y) :=
        fun y₁ y₂ h => by
          have h' := hlift_inj h
          simpa using congrFun h' i
      refine ⟨fib, ?_, ?_, fun h hh j hji => ?_⟩
      · intro h hh
        rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨Function.update g i y, Finset.mem_univ _, rfl⟩
      · rw [Finset.card_image_of_injective _ hfib_inj, Finset.card_univ, Fintype.card_fin]
      · rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        simp [lift, Function.update_of_ne hji]
    · rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
      let a : ℕ := (g ⟨0, by simp [W]⟩).val
      let b : ℕ := (g ⟨1, by simp [W]⟩).val
      refine ⟨fun x => if x = 0 then a else b,
        ⟨a, b, fun x => by
          by_cases hx0 : x = 0
          · exact Or.inl (by simp [hx0])
          · exact Or.inr (by simp [hx0])⟩,
        fun x => ?_⟩
      have hx := x.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h0 | h1
      · have hx0 : x = ⟨0, by simp⟩ := Subtype.ext h0
        subst hx0
        simp [a, lift]
      · have hx1 : x = ⟨1, by simp⟩ := Subtype.ext h1
        subst hx1
        simp [b, lift]
  · intro hsh
    have hb := listCompression_ds_bound natTwoLabelUnordered hsh
    rw [Finset.card_range] at hb
    have hch : Nat.choose 7 2 = 21 := by decide
    norm_num [Finset.sum_range_succ, hch] at hb

end ListCompression

section ListExpectedError

open MeasureTheory
open scoped ENNReal

/-- Geometric probability mass function on `ℕ` with `geomNatPMF n = (1 / 2) ^ (n + 1)` and full
countable support `Set.univ`. -/
private noncomputable def geomNatPMF : PMF ℕ :=
  ⟨fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top)⟩

private theorem geomNatPMF_pos (n : ℕ) : 0 < geomNatPMF n := by
  change (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _

-- Positive upper-bound witness on infinite-support `geomNatPMF : PMF ℕ` for `lowerSetClass ℕ`
-- (`HasListDSDimLe 1 1`), plus the `L = 1` bridge to measure-theoretic `error`.
example :
    geomNatPMF.support = Set.univ ∧
    (∃ A : LabeledSample ℕ Bool 3 → ℕ → Finset Bool,
      (∀ S x, (A S x).card ≤ 1) ∧
      ∀ c ∈ lowerSetClass ℕ, discreteExpectedListError geomNatPMF A c ≤ (1 : ℝ) / 4) ∧
    discreteExpectedListError geomNatPMF (fun (_ : LabeledSample ℕ Bool 3) _ => {false})
        (fun _ => false) =
      (∫⁻ _S : LabeledSample ℕ Bool 3,
        error (geomNatPMF.map fun x => (x, false)).toMeasure (fun _ => false)
        ∂Measure.pi (fun _ : Fin 3 =>
          (geomNatPMF.map fun x => (x, false)).toMeasure)).toReal := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun n =>
      (geomNatPMF.mem_support_iff n).mpr (geomNatPMF_pos n).ne', ?_, ?_⟩
  · obtain ⟨A, hAcard, hAerr⟩ := exists_listOneInclusionLearner_expectedError_le
      (L := 1) (d := 1) (m := 3) (by decide) (lowerSetClass ℕ)
      (dsDim_le_of_unlabeledCompression lowerSetUnlabeled)
    refine ⟨A, hAcard, fun c hc => ?_⟩
    have h := hAerr c hc geomNatPMF
    norm_num at h
    exact h
  · exact discreteExpectedListError_singleton_eq_lintegral_error geomNatPMF
      (fun (_ : LabeledSample ℕ Bool 3) _ => false) (fun _ => false)

-- Nonzero-error witness for `discreteExpectedListError_singleton_eq_lintegral_error`: predicting
-- constant `false` on `c x = decide (x = 0)` under `geomNatPMF` evaluates to `1 / 2` on both sides.
example :
    let c : ℕ → Bool := fun x => decide (x = 0)
    discreteExpectedListError geomNatPMF (fun (_ : LabeledSample ℕ Bool 3) _ => {false}) c =
        (∫⁻ _S : LabeledSample ℕ Bool 3,
          error (geomNatPMF.map fun x => (x, c x)).toMeasure (fun _ => false)
          ∂Measure.pi (fun _ : Fin 3 => (geomNatPMF.map fun x => (x, c x)).toMeasure)).toReal ∧
      discreteExpectedListError geomNatPMF (fun (_ : LabeledSample ℕ Bool 3) _ => {false}) c =
        (1 : ℝ) / 2 := by
  intro c
  refine ⟨discreteExpectedListError_singleton_eq_lintegral_error geomNatPMF
      (fun (_ : LabeledSample ℕ Bool 3) _ => false) c, ?_⟩
  rw [discreteExpectedListError_eq_toReal_tsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    tsum_eq_single 0 fun z hz => by
      simp only [c, hz, decide_false, Finset.mem_singleton, ↓reduceIte, mul_zero]]
  rw [ite_eq_right (by decide : ¬ c 0 ∈ ({false} : Finset Bool)), mul_one]
  change ((2⁻¹ : ℝ≥0∞) ^ (0 + 1)).toReal = (1 : ℝ) / 2
  rw [zero_add, pow_one, ENNReal.toReal_inv]
  norm_num

-- Concrete lower-bound witness on `W = {0, 1}` confirming both `discreteExpectedListError ≥ 1 / 8`
-- and vanishing probability mass `p 2 = 0` outside `W`.
example :
    ∃ (p : PMF ℕ) (c : ℕ → Bool),
      p.support ⊆ (({0, 1} : Finset ℕ) : Set ℕ) ∧
      p 2 = 0 ∧
      (1 : ℝ) / 8 ≤
        discreteExpectedListError p (fun (_ : LabeledSample ℕ Bool 1) _ => {false}) c := by
  have hW : ListDSShatters 1 (Set.univ : ConceptClass ℕ Bool) {0, 1} :=
    ⟨Finset.univ, isListPseudoCube_univ (L := 1) (by decide), fun f _ =>
      ⟨fun n => if h : n ∈ ({0, 1} : Finset ℕ) then f ⟨n, h⟩ else false, Set.mem_univ _,
        fun x => by simp only [x.property, ↓reduceDIte]⟩⟩
  obtain ⟨p, c, _, hsupp, hge⟩ := listPseudoCube_expectedError_lowerBound hW (by decide)
    (le_rfl : 1 ≤ 1) (by decide) (fun (_ : LabeledSample ℕ Bool 1) _ => {false})
    (fun _ _ => by decide)
  have h2 : p 2 = 0 := (p.apply_eq_zero_iff 2).mpr fun h => by
    have hm := hsupp h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self] at hm
  norm_num at hge
  exact ⟨p, c, hsupp, h2, hge⟩

end ListExpectedError

section ListDSWitnesses

-- Sharpness witness for `listOneInclusionExcess_le` and `listHammingBall_exact_sharpness`:
-- `listHammingBall 2 3 1 1` has size `5`, exact `DS_1 = 1`, and excess `4 = 1 * (5 - 1)`.
example :
    let B := listHammingBall 2 3 1 1
    B.card = 5 ∧
    HasListDSDimLe 1 1 (↑B : ConceptClass (Fin 2) (Fin 3)) ∧
    dsDim (↑B : ConceptClass (Fin 2) (Fin 3)) = 1 ∧
    listOneInclusionExcess 1 B = 4 ∧
    listOneInclusionExcess 1 B = 1 * (B.card - 1) := by
  intro B
  obtain ⟨hds, ⟨W, hWcard, hWsh⟩, hcard, hex, _⟩ :=
    listHammingBall_exact_sharpness 2 3 1 1 (by decide) (by decide) (by decide)
  have hcard5 : B.card = 5 := hcard.trans (by decide)
  have hex4 : listOneInclusionExcess 1 B = 4 := hex.trans (by decide)
  have hle : listOneInclusionExcess 1 B ≤ 1 * (B.card - 1) :=
    listOneInclusionExcess_le (by decide) B hds
  have hds_eq : dsDim (↑B : ConceptClass (Fin 2) (Fin 3)) = 1 := by
    have hge : (1 : ℕ∞) ≤ dsDim (↑B : ConceptClass (Fin 2) (Fin 3)) := by
      have hsh := (listDSShatters_one_iff_dsShatters.mp hWsh).card_le_dsDim
      simpa only [hWcard, Nat.cast_one] using hsh
    exact le_antisymm (hasListDSDimLe_one_iff_dsDim_le.mp hds) hge
  exact ⟨hcard5, hds, hds_eq, hex4, le_antisymm hle (by omega)⟩

-- `L = 0` boundary counterexample on the 2-element class `Finset.univ : Finset (Fin 1 → Bool)`:
-- `0`-list shattering holds on `Finset.univ` (so `¬ HasListDSDimLe 0 0`), and even though
-- `HasListDSDimLe 0 1` holds on `Fin 1`, `listOneInclusionExcess 0 C = 2 > 1 * (2 - 1)`,
-- witnessing why `1 ≤ L` is essential in `listOneInclusionExcess_le`.
example :
    let C : Finset (Fin 1 → Bool) := Finset.univ
    C.card = 2 ∧
    ¬ HasListDSDimLe 0 0 (↑C : ConceptClass (Fin 1) Bool) ∧
    HasListDSDimLe 0 1 (↑C : ConceptClass (Fin 1) Bool) ∧
    listOneInclusionExcess 0 C = 2 ∧
    1 * (C.card - 1) < listOneInclusionExcess 0 C := by
  intro C
  have hcard : C.card = 2 := by decide
  have hnot0 : ¬ HasListDSDimLe 0 0 (↑C : ConceptClass (Fin 1) Bool) := by
    intro hle
    have hsh : ListDSShatters 0 (↑C : ConceptClass (Fin 1) Bool) Finset.univ :=
      ⟨Finset.univ, isListPseudoCube_univ (L := 0) (by decide), fun f _ =>
        ⟨fun i => f ⟨i, Finset.mem_univ i⟩, Finset.mem_coe.mpr (Finset.mem_univ _), fun _ => rfl⟩⟩
    have h1 := hle Finset.univ hsh
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hds1 : HasListDSDimLe 0 1 (↑C : ConceptClass (Fin 1) Bool) := fun W _ =>
    (Finset.card_le_univ W).trans (by decide)
  have hex : listOneInclusionExcess 0 C = 2 := by
    classical
    let u₀ : {j : Fin 1 // j ≠ 0} → Bool := dropCoord 0 (fun _ => false)
    have hconst : ∀ c : Fin 1 → Bool, dropCoord (0 : Fin 1) c = u₀ :=
      fun _ => funext fun ⟨j, hj⟩ => (hj (Fin.eq_zero j)).elim
    have himg : C.image (dropCoord (0 : Fin 1)) = {u₀} := by
      ext u
      simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, hconst]
      exact ⟨fun ⟨_, hu⟩ => hu.symm, fun hu => ⟨fun _ => false, hu.symm⟩⟩
    rw [listOneInclusionExcess_eq, Fin.sum_univ_one, himg, Finset.sum_singleton,
      Finset.filter_true_of_mem fun c _ => hconst c, hcard]
  exact ⟨hcard, hnot0, hds1, hex, by omega⟩

end ListDSWitnesses

end CslibFrontierTests.SampleCompression
