/-
Copyright (c) 2026 Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.LinearPseudoDimension
import CslibFrontier.MachineLearning.PACLearning.NatarajanAgnostic
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound
import CslibFrontier.MachineLearning.PACLearning.PseudoDimension
import CslibFrontierTests.NatarajanDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-! # Tests for Pollard pseudo-dimension, Natarajan, and PAC lower bounds -/

set_option linter.privateModule false

/-! ## MachineLearning/PACLearning/PseudoDimension.lean -/

section
namespace CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension

open Cslib.MachineLearning.PACLearning

/-- Constant real-valued functions `{x ↦ c | c ∈ ℝ}` on `Unit` have pseudo-dimension `1`. -/
def constRealClass : Set (Unit → ℝ) :=
  Set.range fun c : ℝ => fun _ : Unit => c

theorem pseudoDim_constRealClass : pseudoDim constRealClass = 1 := by
  apply le_antisymm
  · refine pseudoDim_le_iff.mpr fun d x _ h => ?_
    have hcard : d ≤ 1 := by simpa using Fintype.card_le_of_injective x h.injective
    exact_mod_cast hcard
  · have h1 : PseudoShatters constRealClass (fun _ : Fin 1 => ()) (fun _ => 0) := fun b =>
      ⟨fun _ => if b 0 then 1 else -1, ⟨_, rfl⟩, fun i => by
        fin_cases i; cases hb : b 0 <;> simp [hb]⟩
    exact h1.le_pseudoDim

end CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension
end

/-! ## MachineLearning/PACLearning/NatarajanLowerBound.lean -/

section
namespace CslibFrontierTests.MachineLearning.PACLearning.NatarajanLowerBound

open MeasureTheory
open scoped NNReal
open Cslib.MachineLearning.PACLearning
open CslibFrontierTests.NatarajanDimension

/-! ### Concrete binary numerical lower bounds -/

/-- Concrete binary realizable confidence lower bound: any `(1/8, 1/16)`-PAC learner for all
Boolean functions on `Fin 2` requires at least `5` samples (`log 8 / (1/2) = 6 log 2 > 4.15`). -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 2) Bool)
      (realizableDistributions Set.univ)) :
    5 ≤ m := by
  have h := realizable_log_lower_bound (x₀ := (0 : Fin 2)) (x₁ := (1 : Fin 2))
    (c₀ := fun _ => false) (c₁ := fun x => decide (x = 0))
    (Set.mem_univ _) (Set.mem_univ _) (by decide) (by decide)
    (by norm_num) subset_rfl hlearn
  have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
    rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h1 : ((⟨1 / 8, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1) : ℝ) = 1 / 8 := by norm_num
  have h2 : ((⟨1 / 16, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1) : ℝ) = 1 / 16 := by norm_num
  rw [h1, h2, hlog8] at h
  have hsimp : 3 * Real.log 2 / (4 * (1 / 8 : ℝ)) = 6 * Real.log 2 := by ring
  have hcoe : (4 : ℝ) < m := by nlinarith [Real.log_two_gt_d9]
  exact_mod_cast hcoe

/-- Concrete 3-class (`|Y| = 3`) agnostic Natarajan-dimension lower bound: `Set.univ` on
`Fin 32 → Fin 3` Natarajan-shatters `Finset.univ` (witnessed by distinct labels `0` and `2`), so
every randomized agnostic `(1/8, 1/8)`-PAC learner requires at least `4` samples
(`(1/2)² · 32 / (128 · (1/8)²) = 4`). -/
example {m : ℕ}
    (hlearn : IsRPACLearnerFor.{0, 0, 0} m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 8, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) (Fin 3)) Set.univ) :
    4 ≤ m := by
  have hshat :
      NatarajanShatters (Set.univ : ConceptClass (Fin 32) (Fin 3))
        ↑(Finset.univ : Finset (Fin 32)) := by
    refine ⟨fun _ => 0, fun _ => 2, fun _ _ => (by decide : (0 : Fin 3) ≠ 2), fun B _ => ?_⟩
    classical
    refine ⟨fun x => if x ∈ B then 0 else 2, Set.mem_univ _,
      fun x hx => by simp [hx], fun x hx => by simp [hx.2]⟩
  have h := natarajan_agnostic_dim_lower_bound_randomized hshat (by norm_num) (by norm_num) hlearn
  have hcoe : (4 : ℝ) ≤ m := by
    simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_ofNat] at h
    linarith
  exact_mod_cast hcoe

/-- Concrete binary agnostic VC-dimension lower bound: any agnostic `(1/8, 1/8)`-PAC learner for
all Boolean functions on `Fin 32` requires at least `4` samples (`(1/2)² · 32 / 2 = 4`). -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 8, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) Bool) Set.univ) :
    4 ≤ m := by
  have hshat :
      SetShatters (Set.univ : ConceptClass (Fin 32) Bool) ↑(Finset.univ : Finset (Fin 32)) := by
    intro T _
    classical
    exact ⟨fun x => decide (x ∈ T), Set.mem_univ _, by ext x; simp⟩
  have h := agnostic_vc_lower_bound hshat (by norm_num) (by norm_num) hlearn
  have hcoe : (4 : ℝ) ≤ m := by
    simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_ofNat] at h
    linarith
  exact_mod_cast hcoe

/-- Non-vacuous binary realizable and agnostic `sampleComplexity` lower bounds on
`Fin 2 → Bool` (`vcDim = 2`). -/
example :
    let e8 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
    let d16 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
    ((2 - 1 : ℝ) + 8 * Real.log (1 / (2 * (d16 : ℝ)))) / (64 * (e8 : ℝ)) ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) e8 d16
        (realizableDistributions Set.univ) ∧
    ((2 : ℝ) + 64 * Real.log (1 / (4 * (d16 : ℝ)))) / (1024 * (e8 : ℝ) ^ 2) ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) e8 d16
        Set.univ := by
  intro e8 d16
  have hshat :
      SetShatters (Set.univ : ConceptClass (Fin 2) Bool) ↑(Finset.univ : Finset (Fin 2)) := by
    intro T _
    classical
    exact ⟨fun x => decide (x ∈ T), Set.mem_univ _, by ext x; simp⟩
  have hfin : HasFiniteVCDim (Set.univ : ConceptClass (Fin 2) Bool) :=
    ⟨2, by rintro _ ⟨W, rfl, _⟩; exact (Finset.card_le_univ W).trans (by simp)⟩
  have hvc : vcDim (Set.univ : ConceptClass (Fin 2) Bool) = 2 := by
    apply le_antisymm
    · refine csSup_le ⟨2, ⟨Finset.univ, by simp, hshat⟩⟩ ?_
      rintro _ ⟨W, rfl, _⟩
      exact (Finset.card_le_univ W).trans (by simp)
    · exact le_csSup hfin ⟨Finset.univ, by simp, hshat⟩
  refine ⟨?_, ?_⟩
  · have hlearn := (isPACLearnable_realizableDistributions_iff_hasFiniteVCDim.mpr hfin) e8 d16
    have hlb := sampleComplexity_realizable_ge_of_vcDim hfin (by rw [hvc])
      (by norm_num [e8]) (by norm_num [d16]) subset_rfl hlearn
    simpa [hvc] using hlb
  · have hlearn := (isPACLearnable_univ_iff_hasFiniteVCDim.mpr hfin) e8 d16
    have hlb := sampleComplexity_univ_ge_of_vcDim hfin (by rw [hvc]; norm_num)
      (by norm_num [e8]) (by norm_num [d16]) hlearn
    simpa [hvc] using hlb

/-! ### Concrete 3-class two-sided Theorem 29.3 sandwiches on `orderedThresholds3` (`ℤ → Fin 3`) -/

/-- Two-sided realizable and agnostic Theorem 29.3 sandwiches for `orderedThresholds3`
(`Ndim = 2`, `k = 3`) at `ε = 1/8, δ = 1/16`:
* realizable: `3 ≤ sampleComplexity ≤ ⌈natarajanSampleSize 2 3 (1/8) (1/16)⌉₊`,
* agnostic: `6 ≤ sampleComplexity ≤ ⌈natarajanAgnosticSampleSize 2 3 (1/16) (1/16)⌉₊`. -/
example :
    let e8 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
    let d16 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
    (3 ≤ sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
        (realizableDistributions orderedThresholds3) ∧
      sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
          (realizableDistributions orderedThresholds3) ≤
        ⌈natarajanSampleSize 2 3 (1 / 8) (1 / 16)⌉₊) ∧
    (6 ≤ sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ ∧
      sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ ≤
        ⌈natarajanAgnosticSampleSize 2 3 (1 / 16) (1 / 16)⌉₊) := by
  intro e8 d16
  have hfin : HasFiniteNatarajanDim orderedThresholds3 := by
    rw [HasFiniteNatarajanDim, natarajanDim_orderedThresholds3]
    exact ENat.natCast_ne_top 2
  have hdim := untop_natarajanDim_eq hfin natarajanDim_orderedThresholds3
  have h1 : (e8 : ℝ) = 1 / 8 := by norm_num [e8]
  have h2 : (d16 : ℝ) = 1 / 16 := by norm_num [d16]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlearn := (isPACLearnable_realizableDistributions_of_hasFiniteNatarajanDim hfin) e8 d16
    have hlb := sampleComplexity_realizable_ge_of_natarajanDim natarajanDim_orderedThresholds3
      (by norm_num) (by norm_num [e8]) (by norm_num [d16]) subset_rfl hlearn
    have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
      rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [h1, h2, hlog8] at hlb
    have hsimp : (((2 : ℕ) : ℝ) - 1 + 8 * (3 * Real.log 2)) / (64 * (1 / 8 : ℝ)) =
        1 / 8 + 3 * Real.log 2 := by norm_num; ring
    have hcoe : (2 : ℝ) < sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
        (realizableDistributions orderedThresholds3) := by
      nlinarith [Real.log_two_gt_d9]
    exact_mod_cast hcoe
  · simpa [hdim, Fintype.card_fin, e8, d16] using
      sampleComplexity_realizableDistributions_le_of_hasFiniteNatarajanDim hfin e8 d16
  · have hlearn := (isPACLearnable_univ_of_hasFiniteNatarajanDim hfin) e8 d16
    have hlb := sampleComplexity_univ_ge_of_natarajanDim natarajanDim_orderedThresholds3
      (by norm_num) (by norm_num [e8]) (by norm_num [d16]) hlearn
    have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
      rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h1, h2, hlog4] at hlb
    have hsimp : (((2 : ℕ) : ℝ) + 64 * (2 * Real.log 2)) / (1024 * (1 / 8 : ℝ) ^ 2) =
        1 / 8 + 8 * Real.log 2 := by norm_num; ring
    have hcoe : (5 : ℝ) < sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ := by
      nlinarith [Real.log_two_gt_d9]
    exact_mod_cast hcoe
  · have hq : ((e8.val : ℝ) / 2) = 1 / 16 := by norm_num [e8]
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have h := sampleComplexity_univ_le_of_hasFiniteNatarajanDim hfin e8 d16
    rw [hdim, hcard, hq] at h
    simpa [d16] using h

/-! ### 6-way multiclass fundamental theorem (`tfae_hasFiniteNatarajanDim`): positive & negative -/

/-- Positive 6-way equivalence witness on `orderedThresholds3` (`ℤ → Fin 3`). -/
example : HasUniformConvergence orderedThresholds3 Set.univ ∧
    IsERMLearnable orderedThresholds3 Set.univ ∧
    IsPACLearnable orderedThresholds3 Set.univ ∧
    IsPACLearnable orderedThresholds3 (realizableDistributions orderedThresholds3) ∧
    IsERMLearnable orderedThresholds3 (realizableDistributions orderedThresholds3) := by
  have hfin : HasFiniteNatarajanDim orderedThresholds3 := by
    rw [HasFiniteNatarajanDim, natarajanDim_orderedThresholds3]
    exact ENat.natCast_ne_top 2
  have htfae := tfae_hasFiniteNatarajanDim (C := orderedThresholds3)
  exact ⟨(htfae.out 6 1).mp hfin, (htfae.out 6 2).mp hfin, (htfae.out 6 3).mp hfin,
    (htfae.out 6 4).mp hfin, (htfae.out 6 5).mp hfin⟩

/-- Negative 3-class witness: all functions `ℕ → Fin 3` have infinite Natarajan dimension and are
therefore not even randomized realizable PAC learnable. -/
example : ¬ IsRPACLearnable (Set.univ : ConceptClass ℕ (Fin 3))
    (realizableDistributions (Set.univ : ConceptClass ℕ (Fin 3))) := by
  rw [isRPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim, HasFiniteNatarajanDim]
  intro hfin
  obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hshat : NatarajanShatters (Set.univ : ConceptClass ℕ (Fin 3)) ↑(Finset.range (d + 1)) := by
    refine ⟨fun _ => 0, fun _ => 1, fun _ _ => (by decide : (0 : Fin 3) ≠ 1), fun B _ => ?_⟩
    classical
    refine ⟨fun x => if x ∈ B then 0 else 1, Set.mem_univ _,
      fun x hx => by simp [hx], fun x hx => by simp [hx.2]⟩
  have hle := natarajanDim_le_iff.mp hd_eq.ge (Finset.range (d + 1)) hshat
  rw [Finset.card_range] at hle
  exact Nat.not_succ_le_self d (WithTop.coe_le_coe.mp hle)

end CslibFrontierTests.MachineLearning.PACLearning.NatarajanLowerBound
end

/-! ## MachineLearning/PACLearning/AgnosticLowerBound.lean -/

section
namespace CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound

open Cslib.MachineLearning.PACLearning
open scoped NNReal

/-- Concrete arithmetic check on `agnostic_combine_dim_log_bound`: at `d = 64`, `ε = 1/4`,
`δ = 1/8`, combining the dimension and confidence bounds yields `m ≥ 2`. -/
example {m : ℕ}
    (hdim : (1 - 4 * (1 / 8 : ℝ)) ^ 2 * (64 : ℝ) / (128 * (1 / 4 : ℝ) ^ 2) ≤ m)
    (hlog : Real.log (1 / (4 * (1 / 8 : ℝ))) / (8 * (1 / 4 : ℝ) ^ 2) ≤ m) :
    2 ≤ m := by
  have h := agnostic_combine_dim_log_bound (d := 64) (m := m) (ε := 1 / 4) (δ := 1 / 8)
    (by norm_num) (by norm_num) hdim hlog
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsimp : (1 / (4 * (1 / 8 : ℝ))) = 2 := by norm_num
  rw [hsimp] at h
  have hm : (1 : ℝ) < m := by linarith
  have hm' : 1 < m := by exact_mod_cast hm
  omega

/-- Concrete binary realizable combined lower bound on `Fin 16 → Bool`: at `ε = 1/8`, `δ = 1/16`,
`((16 - 1) + 8 log 8) / (64 * (1/8)) = (15 + 24 log 2) / 8 > 3.95`, forcing `4 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 16) Bool)
      (realizableDistributions Set.univ)) :
    4 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 16) Bool)
      ↑(Finset.univ : Finset (Fin 16)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := realizable_sample_complexity_lower_bound hshat (by decide)
    (by norm_num) (by norm_num) subset_rfl hlearn
  have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
    rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog8] at h
  have hm : (3 : ℝ) < m := by linarith
  have hm' : 3 < m := by exact_mod_cast hm
  omega

/-- Concrete binary agnostic combined lower bound on `Fin 32 → Bool`: at `ε = 1/4`, `δ = 1/16`,
`(32 + 64 log 4) / (1024 * (1/16)) = (32 + 128 log 2) / 64 > 1.88`, forcing `2 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsRPACLearnerFor.{_, _, 0} m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) Bool) Set.univ) :
    2 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 32) Bool)
      ↑(Finset.univ : Finset (Fin 32)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := agnostic_sample_complexity_lower_bound_randomized hshat Finset.univ_nonempty
    (by norm_num) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  have hm : (1 : ℝ) < m := by linarith
  have hm' : 1 < m := by exact_mod_cast hm
  omega

/-- Concrete binary agnostic confidence lower bound on `Fin 2 → Bool`: at `ε = 1/4`, `δ = 1/16`,
`log 4 / (8 * (1/16)) = 4 log 2 > 2.77`, forcing `3 ≤ m`. -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 2) Bool) Set.univ) :
    3 ≤ m := by
  have h := agnostic_log_lower_bound (x₀ := (0 : Fin 2))
    (c₀ := fun _ => false) (c₁ := fun _ => true)
    (Set.mem_univ _) (Set.mem_univ _) (by decide) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  norm_num at h
  have hm : (2 : ℝ) < m := by linarith
  have hm' : 2 < m := by exact_mod_cast hm
  omega

end CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound
end

/-! ## MachineLearning/PACLearning/LinearPseudoDimension.lean -/

section
namespace CslibFrontierTests.MachineLearning.PACLearning.LinearPseudoDimension

open Cslib.MachineLearning.PACLearning

/-- Zero-subspace boundary witnesses on both `ℝ → ℝ` (infinite domain) and `Empty → ℝ`
(empty domain), together with empty-tuple shattering. -/
example :
    pseudoDim ((⊥ : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)) = 0 ∧
      pseudoDim ({0} : Set (ℝ → ℝ)) = 0 ∧
      pseudoDim ((⊥ : Submodule ℝ (Empty → ℝ)) : Set (Empty → ℝ)) = 0 ∧
      PseudoShatters ((⊥ : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)) Fin.elim0 Fin.elim0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pseudoDim_submodule, finrank_bot]
    rfl
  · rw [show ({0} : Set (ℝ → ℝ)) = ((⊥ : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)) by ext; simp,
      pseudoDim_submodule, finrank_bot]
    rfl
  · rw [pseudoDim_submodule, finrank_bot]
    rfl
  · exact fun _ => ⟨0, Submodule.zero_mem _, fun i => i.elim0⟩

/-- Two-parameter redundant linear parameterization `(a, b) ↦ (x ↦ (a + b) * x)` on `ℝ`:
parameter dimension is `2`, while the actual function space is 1-dimensional. -/
def redundantLinearForm : (ℝ × ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := (p.1 + p.2) * x
  map_add' p q := funext fun x => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' r p := funext fun x => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]; ring

/-- Redundant parameterization witness: `redundantLinearForm` has a 2-dimensional parameter space
`ℝ × ℝ`, a 1-dimensional range `ℝ ∙ id`, and exact pseudo-dimension `1 < 2`. -/
example :
    Module.finrank ℝ (ℝ × ℝ) = 2 ∧
      Module.finrank ℝ (LinearMap.range redundantLinearForm) = 1 ∧
      pseudoDim (Set.range redundantLinearForm) = 1 := by
  have hparam : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hrange : LinearMap.range redundantLinearForm = ℝ ∙ (id : ℝ → ℝ) := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨p.1 + p.2, funext fun x => rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(1, 0), funext fun x => by simp [redundantLinearForm]⟩
  have hid : (id : ℝ → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h (1 : ℝ))
  have hdim : Module.finrank ℝ (LinearMap.range redundantLinearForm) = 1 := by
    rw [hrange, finrank_span_singleton hid]
  refine ⟨hparam, hdim, ?_⟩
  rw [pseudoDim_range_linearMap, hdim]
  rfl

/-- Affine-line boundary witnesses: `![0, 1]` is pseudo-shattered, whereas repeated points
`![0, 0]` and three distinct points `![0, 1, 2]` are not. -/
example :
    (∃ θ : Fin 2 → ℝ, PseudoShatters (Set.range affineLineForm) ![0, 1] θ) ∧
      (¬ ∃ θ : Fin 2 → ℝ, PseudoShatters (Set.range affineLineForm) ![0, 0] θ) ∧
      (¬ ∃ θ : Fin 3 → ℝ, PseudoShatters (Set.range affineLineForm) ![0, 1, 2] θ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_pseudoShatters_affineLine_iff]
    refine ⟨le_rfl, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [exists_pseudoShatters_affineLine_iff]
    rintro ⟨-, hinj⟩
    have h01 : (0 : Fin 2) = 1 := hinj (by simp)
    exact absurd h01 (by decide)
  · rw [exists_pseudoShatters_affineLine_iff]
    rintro ⟨hle, -⟩
    omega

/-- `d = 0` boundary checks: `homogeneousForm 0` has pseudo-dimension `0` and `affineForm 0`
(constant functions on `Fin 0 → ℝ`) has pseudo-dimension `1`. -/
example :
    pseudoDim (Set.range (homogeneousForm 0)) = 0 ∧
      pseudoDim (Set.range (affineForm 0)) = 1 := by
  constructor
  · simpa using pseudoDim_range_homogeneousForm 0
  · simpa using pseudoDim_range_affineForm 0

/-- Infinite-dimensional sharpness witness: `⊤ : Submodule ℝ (ℕ → ℝ)` is not finite-dimensional
and has `pseudoDim = ⊤`, showing `[FiniteDimensional ℝ H]` cannot be dropped from
`pseudoDim_submodule`. -/
example :
    ¬ FiniteDimensional ℝ (⊤ : Submodule ℝ (ℕ → ℝ)) ∧
      pseudoDim ((⊤ : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) = ⊤ := by
  have hnotfin : ¬ FiniteDimensional ℝ (⊤ : Submodule ℝ (ℕ → ℝ)) := by
    intro hfin
    have hfinPi : FiniteDimensional ℝ (ℕ → ℝ) :=
      Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := ℕ → ℝ))
    let n : ℕ := Module.finrank ℝ (ℕ → ℝ) + 1
    let v : Fin n → ℕ → ℝ := fun i => Pi.single i.val (1 : ℝ)
    have hli : LinearIndependent ℝ v := by
      refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
      have hval := congrFun hc j.val
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply,
        Pi.zero_apply] at hval
      have hsum : ∑ i : Fin n, c i * (if j.val = i.val then (1 : ℝ) else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : j.val ≠ i.val := fun h => hij (Fin.ext h).symm
          simp [hne]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      exact hsum.symm.trans hval
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hle
    omega
  exact ⟨hnotfin, pseudoDim_submodule_eq_top (⊤ : Submodule ℝ (ℕ → ℝ)) hnotfin⟩

end CslibFrontierTests.MachineLearning.PACLearning.LinearPseudoDimension
end
