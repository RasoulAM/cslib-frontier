/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.PACLearning.AgnosticFiniteClass
import CslibFrontier.MachineLearning.PACLearning.EpsilonApproximation
import CslibFrontierTests.RealizablePAC

/-! Checks for agnostic PAC learning of finite classes and ε-approximations: a noisy distribution
that no class realizes but under which the two constant hypotheses have optimal error `1 / 2`;
positive and negative witnesses for `IsRepresentative` and `IsEpsApprox` (including empty-sample
and infinite-measure rejections); and the agnostic Occam bound for the constants with explicit
parameters, together with a matching check that zero examples do not suffice. -/

namespace CslibFrontierTests.AgnosticPAC

open Cslib.MachineLearning.PACLearning MeasureTheory
open CslibFrontierTests.RealizablePAC (constants card_constants const_mem_constants half
  measurableSet_misclassified_constants not_isPACLearnerFor_constants_zero)
open scoped NNReal ENNReal

/-! ### A noisy distribution -/

/-- The point `false` labeled `true` or `false` with probability `1 / 2` each. -/
noncomputable def noisy : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)

instance : IsProbabilityMeasure noisy := by
  constructor
  simp only [noisy, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Every hypothesis errs with probability `1 / 2` under `noisy`. -/
theorem error_noisy (h : Bool → Bool) : error noisy h = 2⁻¹ := by
  cases hf : h false <;> simp [noisy, error, hf]

/-- `noisy` is realizable by no class, so the realizable-case theorems say nothing about it. -/
example (C : ConceptClass Bool Bool) : noisy ∉ realizableDistributions C := by
  rintro ⟨h, -, hh⟩
  rw [error_noisy] at hh
  exact absurd hh (by norm_num)

/-- The best error of the constants under `noisy` is `1 / 2`, so the agnostic guarantee is
nonvacuous: it promises error at most `1 / 2 + ε`, not `ε`. -/
theorem optimalError_noisy_constants :
    optimalError noisy (constants : Set (Bool → Bool)) = 2⁻¹ := by
  refine le_antisymm (iInf₂_le _ (const_mem_constants true) |>.trans_eq (error_noisy _)) ?_
  exact le_iInf₂ fun h _ => (error_noisy h).ge

/-- At dimension zero a singleton class attains its optimal population error with no data,
even for distributions with label noise. -/
example (h : Bool → Bool) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    IsPACLearnerFor 0 ε δ {h} Set.univ := by
  refine ⟨fun _ => h, ?_⟩
  intro D _ _
  have hle : error D h ≤ error D h + (ε.val : ℝ≥0∞) := le_add_of_nonneg_right bot_le
  simp [optimalError, not_lt.mpr hle]

/-! ### Representative samples -/

/-- The sample that sees both labels of `false` estimates the error of each constant exactly. -/
example : IsRepresentative noisy (constants : Set (Bool → Bool)) 0
    (![(false, true), (false, false)] : LabeledSample Bool Bool 2) := by
  refine ⟨by decide, inferInstance, fun h hh => ?_⟩
  simp only [constants, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hh
  have hS (b : Bool) : empiricalMiscount (fun _ => b)
      (![(false, true), (false, false)] : LabeledSample Bool Bool 2) = 1 := by
    cases b <;> decide
  rcases hh with rfl | rfl <;>
  · rw [hS, error_noisy]
    norm_num

/-- A single example never estimates the error of a constant to within `1 / 4`: its empirical
error is `0` or `1`, while the true error is `1 / 2`. -/
example (S : LabeledSample Bool Bool 1) :
    ¬ IsRepresentative noisy (constants : Set (Bool → Bool)) (1 / 4) S := by
  intro hS
  have h := hS.2.2 _ (const_mem_constants true)
  rw [error_noisy] at h
  have hle : empiricalMiscount (fun _ => true) S ≤ 1 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  interval_cases hk : empiricalMiscount (fun _ => true) S <;>
    · rw [abs_le] at h
      norm_num at h

/-- An empty sample (`m = 0`) is never representative, even on a probability measure and at
tolerance `1`. -/
example : ¬ IsRepresentative noisy (constants : Set (Bool → Bool)) 1
    (Fin.elim0 : LabeledSample Bool Bool 0) :=
  fun hS => Nat.lt_irrefl 0 hS.1

/-- An infinite counting measure fails `IsRepresentative` even on a nonempty sample whose empirical
miscount is `0` and whose `ENNReal.toReal` error is `0`. -/
example :
    ¬ IsRepresentative ((Measure.count : Measure ℕ).map fun n => (n, true))
      ({fun n : ℕ => decide (n = 0)} : ConceptClass ℕ Bool) 0
      (fun _ : Fin 1 => (0, true)) := by
  intro hS
  have hprob : ((Measure.count : Measure ℕ).map fun n => (n, true)) Set.univ = 1 :=
    hS.2.1.measure_univ
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    Measure.count_apply_infinite Set.infinite_univ] at hprob
  exact ENNReal.top_ne_one hprob

/-! ### ε-approximations -/

/-- The fair Bernoulli probability measure on `Bool`. -/
noncomputable def fairBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairBool := by
  constructor
  simp only [fairBool, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- On `fairBool`, the balanced 2-point sample is a `1 / 4`-approximation for `{id}`. -/
example : IsEpsApprox fairBool ({id} : ConceptClass Bool Bool) (1 / 4)
    (![true, false] : Fin 2 → Bool) := by
  refine ⟨by decide, inferInstance, fun g hg => ?_⟩
  rcases Set.mem_singleton_iff.1 hg with rfl
  have hcard :
      (Finset.univ.filter fun i : Fin 2 => (![true, false] : Fin 2 → Bool) i = true).card = 1 := by
    decide
  have hmeas : fairBool {z : Bool | z = true} = 2⁻¹ := by
    simp [fairBool]
  simp only [id_eq]
  rw [hcard, hmeas]
  norm_num

/-- An empty sample (`m = 0`) is never an ε-approximation, even on a probability measure and at
tolerance `1`. -/
example : ¬ IsEpsApprox fairBool ({id} : ConceptClass Bool Bool) 1
    (Fin.elim0 : Fin 0 → Bool) :=
  fun hS => Nat.lt_irrefl 0 hS.1

/-- An infinite counting measure fails `IsEpsApprox` even on a nonempty sample whose empirical hit
count is `0` and whose `ENNReal.toReal` measure is `0`. -/
example :
    ¬ IsEpsApprox (Measure.count : Measure ℕ)
      ({fun n : ℕ => decide (1 ≤ n)} : ConceptClass ℕ Bool) (1 / 2)
      (fun _ : Fin 1 => (0 : ℕ)) := by
  intro hS
  have hprob : (Measure.count : Measure ℕ) Set.univ = 1 := hS.2.1.measure_univ
  rw [Measure.count_apply_infinite Set.infinite_univ] at hprob
  exact ENNReal.top_ne_one hprob

/-! ### The agnostic Occam bound -/

/-- Seventeen examples suffice to learn the constants agnostically to accuracy and confidence
`1 / 2`, because `2 log (2 · 2 / (1 / 2)) = 6 log 2 ≤ (1 / 2)² · 17`. -/
theorem isPACLearnerFor_constants_seventeen :
    IsPACLearnerFor 17 half half (constants : Set (Bool → Bool)) Set.univ := by
  refine isPACLearnerFor_univ_of_log_le measurableSet_misclassified_constants ?_
  simp only [card_constants, half, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  rw [show (2 * 2 / (1 / 2) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- Zero examples do not suffice, already for the realizable distributions. -/
theorem not_isPACLearnerFor_constants_univ_zero :
    ¬ IsPACLearnerFor 0 half half (constants : Set (Bool → Bool)) Set.univ :=
  fun h => not_isPACLearnerFor_constants_zero (h.antitone_family (Set.subset_univ _))

/-- The agnostic sample complexity of the constants at `(1/2, 1/2)` lies in `[1, 17]`; the upper
bound is `⌈2 log 8 / (1 / 2)²⌉ = ⌈24 log 2⌉ = 17`. -/
example : 1 ≤ sampleComplexity IsPACLearnerFor (constants : Set (Bool → Bool)) half half
      Set.univ ∧
    sampleComplexity IsPACLearnerFor (constants : Set (Bool → Bool)) half half Set.univ ≤ 17 := by
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 => not_isPACLearnerFor_constants_univ_zero ?_, ?_⟩
  · have hmem := Nat.sInf_mem (⟨17, isPACLearnerFor_constants_seventeen⟩ :
      {m | IsPACLearnerFor m half half (constants : Set (Bool → Bool)) Set.univ}.Nonempty)
    unfold sampleComplexity at h0
    rwa [h0] at hmem
  · refine (sampleComplexity_univ_le_of_finite measurableSet_misclassified_constants
      half half).trans ?_
    refine Nat.ceil_le.2 ?_
    simp only [card_constants, half, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [show (2 * 2 / (1 / 2) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow,
      div_le_iff₀ (by norm_num)]
    push_cast
    linarith [Real.log_two_lt_d9]

/-- Agnostic PAC learnability of a finite class needs no inhabited hypothesis space: with an empty
label type there are no hypotheses at all, and the empty class is still learnable. -/
example : IsPACLearnable ((∅ : Finset (Bool → Empty)) : Set (Bool → Empty)) Set.univ :=
  isPACLearnable_univ_of_finite (by simp)

end CslibFrontierTests.AgnosticPAC
