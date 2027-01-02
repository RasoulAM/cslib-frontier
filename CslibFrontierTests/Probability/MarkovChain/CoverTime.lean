/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MarkovChain.Matthews
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for Cover Time, Commute Time, and Matthews' Bounds

Concrete random-walk commute-time, cover-time, visit-time, and Matthews upper/lower bound
evaluations on complete graphs `K₂ = completeGraph (Fin 2)` and `K₃ = completeGraph (Fin 3)`,
including tightness witnesses and a proper-subset witness starting outside `{0, 1}`.
The unit-current identity is also evaluated on a singleton, across an edge of `K₃`, and
between the nonadjacent endpoints of a path.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.MarkovChain.CoverTime

open Cslib.Probability Cslib.Probability.MarkovChain Finset
open Cslib.ForMathlib.SimpleGraph Matrix
open scoped ENNReal

/-- On `K₂` (`completeGraph (Fin 2)`), `edgeFinset` has cardinality `1`, so both the commute time
between `0` and `1` and the cover time from `0` are bounded by `2`. -/
example :
    commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) 0 1 ≤ 2 ∧
      coverTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) 0 ≤ 2 := by
  have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected :=
    SimpleGraph.connected_top
  have hedge : #(SimpleGraph.completeGraph (Fin 2)).edgeFinset = 1 := by decide
  refine ⟨?_, ?_⟩
  · have h := commuteTime_randomWalk_le_of_adj hconn (u := (0 : Fin 2)) (v := 1) (by decide)
    rw [hedge] at h
    simpa using h
  · have h := coverTime_randomWalk_le hconn (0 : Fin 2)
    rw [hedge] at h
    simpa using h

/-- On `K₃` (`completeGraph (Fin 3)`), `edgeFinset` has cardinality `3`, so the commute time
between `0` and `1` is at most `6`, the cover time from `0` is at most `12`, and Markov's
inequality bounds `5 * coverSurvival (randomWalk K₃) 4 0 ≤ 12`. -/
example :
    commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 1 ≤ 6 ∧
      coverTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 ≤ 12 ∧
      5 * coverSurvival (randomWalk (SimpleGraph.completeGraph (Fin 3))) 4 0 ≤ 12 := by
  have hconn : (SimpleGraph.completeGraph (Fin 3)).Connected :=
    SimpleGraph.connected_top
  have hedge : #(SimpleGraph.completeGraph (Fin 3)).edgeFinset = 3 := by decide
  have hcomm : commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 1 ≤ 6 := by
    have h := commuteTime_randomWalk_le_of_adj hconn (u := (0 : Fin 3)) (v := 1) (by decide)
    rw [hedge] at h
    simpa using h.trans (by norm_num : (2 : ℝ≥0∞) * (3 : ℕ) ≤ 6)
  have hcov : coverTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 ≤ 12 := by
    have h := coverTime_randomWalk_le hconn (0 : Fin 3)
    rw [hedge, Fintype.card_fin] at h
    simpa using h.trans (by norm_num : (2 : ℝ≥0∞) * (3 : ℕ) * (2 : ℕ) ≤ 12)
  refine ⟨hcomm, hcov, ?_⟩
  have hsurv := (mul_coverSurvival_le_coverTime
    (P := randomWalk (SimpleGraph.completeGraph (Fin 3))) 4 0).trans hcov
  rw [show ((4 : ℕ) : ℝ≥0∞) + 1 = 5 by norm_num] at hsurv
  exact hsurv

/-- Concrete boundary identities for `visitTime` on `K₂`: visiting `∅` or `{0}` from `0` takes
time `0`, and inserting the starting state `0` does not change `visitTime`. -/
example :
    visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) ∅ 0 = 0 ∧
      visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {0} 0 = 0 ∧
      visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {0, 1} 0 =
        visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {1} 0 :=
  ⟨visitTime_empty (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) 0,
    visitTime_singleton_self (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) 0,
    visitTime_insert_self (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) {1} 0⟩

private abbrev K₂ : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
private abbrev K₃ : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)

/-- The singleton has neither a voltage drop nor a commute, despite having no edges. -/
example :
    effectiveResistance (G := SimpleGraph.completeGraph (Fin 1)) SimpleGraph.connected_top 0 0 =
      0 ∧ commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 1))) 0 0 = 0 := by
  refine ⟨effectiveResistance_self _ _, ?_⟩
  rw [commuteTime_randomWalk_eq_mul_effectiveResistance SimpleGraph.connected_top]
  simp

/-- A direct resistor and a two-edge path in parallel give `R(0,1) = 2/3` on the triangle.
The voltages are checked electrically, without using hitting times to obtain resistance. -/
example :
    effectiveResistance (G := K₃) SimpleGraph.connected_top 0 1 = 2 / 3 ∧
      commuteTime (randomWalk K₃) 0 1 = 4 ∧ commuteTime (randomWalk K₃) 0 0 = 0 := by
  let φ : Fin 3 → ℝ := ![1 / 3, -(1 / 3), 0]
  have hφ : K₃.lapMatrix ℝ *ᵥ φ = Pi.single 0 1 - Pi.single 1 1 := by
    funext x
    rw [SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.neighborFinset_eq_filter, sum_filter,
      Fin.sum_univ_three]
    fin_cases x <;> norm_num [φ, Pi.single_apply, SimpleGraph.top_adj]
  have hR : effectiveResistance (G := K₃) SimpleGraph.connected_top 0 1 = 2 / 3 := by
    rw [effectiveResistance_eq_voltage SimpleGraph.connected_top hφ]
    norm_num [φ]
  refine ⟨hR, ?_, ?_⟩
  · have hedge : #K₃.edgeFinset = 3 := by decide
    rw [commuteTime_randomWalk_eq_mul_effectiveResistance SimpleGraph.connected_top, hR, hedge]
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [commuteTime_randomWalk_eq_mul_effectiveResistance SimpleGraph.connected_top]
    simp

/-- Two unit resistors in series give resistance `2` and commute time `8` along a two-edge path. -/
example :
    effectiveResistance (SimpleGraph.connected_pathGraph_add_one 2) 0 2 = 2 ∧
      commuteTime (randomWalk (SimpleGraph.pathGraph 3)) 0 2 = 8 := by
  let φ : Fin 3 → ℝ := ![2, 1, 0]
  have hφ : (SimpleGraph.pathGraph 3).lapMatrix ℝ *ᵥ φ = Pi.single 0 1 - Pi.single 2 1 := by
    funext x
    rw [SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.neighborFinset_eq_filter, sum_filter,
      Fin.sum_univ_three]
    fin_cases x <;> norm_num [φ, Pi.single_apply, SimpleGraph.pathGraph_adj]
  have hR : effectiveResistance (SimpleGraph.connected_pathGraph_add_one 2) 0 2 = 2 := by
    rw [effectiveResistance_eq_voltage _ hφ]
    norm_num [φ]
  refine ⟨hR, ?_⟩
  have hedge : #(SimpleGraph.pathGraph 3).edgeFinset = 2 := by decide
  rw [commuteTime_randomWalk_eq_mul_effectiveResistance (SimpleGraph.connected_pathGraph_add_one 2),
    hR, hedge]
  norm_num

private theorem hittingTime_K₂_of_ne {x y : Fin 2} (hxy : x ≠ y) :
    hittingTime (randomWalk K₂) y x = 1 := by
  have hdeg : K₂.degree x = 1 := by fin_cases x <;> decide
  have hstep := hittingTime_eq_of_ne (P := randomWalk K₂) hxy
  rw [Fin.sum_univ_two] at hstep
  have hself : randomWalk K₂ x x = 0 :=
    randomWalk_apply_of_not_adj (show 0 < K₂.degree x by omega) (K₂.loopless.irrefl x)
  have hadj : randomWalk K₂ x y = 1 := by
    rw [randomWalk_apply_of_adj hxy, hdeg]
    simp
  fin_cases x <;> fin_cases y <;> simp_all

/-- On `K₂`, Matthews' upper and lower bounds coincide and pin down `coverTime = 1` and
`maxCoverTime = 1`. -/
example :
    coverTime (randomWalk K₂) 0 = 1 ∧ maxCoverTime (randomWalk K₂) = 1 := by
  have hmax : maxHittingTime (randomWalk K₂) ≤ 1 :=
    maxHittingTime_le_iff.mpr fun x y => by
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · rw [hittingTime_K₂_of_ne hxy]
  have hup : maxCoverTime (randomWalk K₂) ≤ 1 := by
    have h := (maxCoverTime_le_harmonic_mul_maxHittingTime (randomWalk K₂)).trans
      (mul_le_mul_right hmax _)
    simpa [harmonic] using h
  have hlo : 1 ≤ coverTime (randomWalk K₂) 0 := by
    have h := harmonic_mul_le_visitTime_of_le (P := randomWalk K₂) (A := Finset.univ) (m := 1)
      (fun a _ b _ hab => (hittingTime_K₂_of_ne hab).ge) (0 : Fin 2)
    simpa [coverTime, harmonic] using h
  exact ⟨le_antisymm ((coverTime_le_maxCoverTime _ 0).trans hup) hlo,
    le_antisymm hup (hlo.trans (coverTime_le_maxCoverTime _ 0))⟩

private theorem hittingTime_K₃_of_ne {x y : Fin 3} (hxy : x ≠ y) :
    hittingTime (randomWalk K₃) y x = 2 := by
  have hstep (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      hittingTime (randomWalk K₃) b a = 1 + (2 : ℝ≥0∞)⁻¹ * hittingTime (randomWalk K₃) b c := by
    have hdeg : K₃.degree a = 2 := by fin_cases a <;> decide
    have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
    rw [hittingTime_eq_of_ne hab, huniv,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton,
      randomWalk_apply_of_not_adj (show 0 < K₃.degree a by omega) (K₃.loopless.irrefl a),
      zero_mul, zero_add, hittingTime_self, mul_zero, zero_add, randomWalk_apply_of_adj hac, hdeg]
    simp only [Nat.cast_ofNat]
  have hex : ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
  obtain ⟨z, hxz, hyz⟩ := hex
  have h1 := hstep x y z hxy hxz hyz
  have h2 := hstep z y x hyz.symm hxz.symm hxy.symm
  have hf1 : hittingTime (randomWalk K₃) y x ≠ ⊤ :=
    hittingTime_randomWalk_ne_top SimpleGraph.connected_top y x
  have hf2 : hittingTime (randomWalk K₃) y z ≠ ⊤ :=
    hittingTime_randomWalk_ne_top SimpleGraph.connected_top y z
  ennreal_to_real at h1 h2 ⊢
  linarith

/-- On `K₃`, `t_hit = 2` and `H₂ = 3 / 2`, so Matthews' upper and lower bounds coincide at `3`
and pin down `coverTime (randomWalk K₃) 0 = 3` and `maxCoverTime (randomWalk K₃) = 3`.
Proposition 11.4 on the proper subset `{0, 1}` starting outside at `2` also gives
`2 ≤ visitTime (randomWalk K₃) {0, 1} 2`. -/
example :
    coverTime (randomWalk K₃) 0 = 3 ∧
      maxCoverTime (randomWalk K₃) = 3 ∧
      2 ≤ visitTime (randomWalk K₃) {0, 1} 2 := by
  have hmax : maxHittingTime (randomWalk K₃) ≤ 2 :=
    maxHittingTime_le_iff.mpr fun x y => by
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · rw [hittingTime_K₃_of_ne hxy]
  have hH2 : ENNReal.ofReal (harmonic (Fintype.card (Fin 3) - 1) : ℝ) * 2 = 3 := by
    have hval : (harmonic (Fintype.card (Fin 3) - 1) : ℝ) = 3 / 2 := by
      simp only [Fintype.card_fin, Nat.reduceSub, harmonic, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      norm_num
    rw [hval, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (3 / 2 : ℝ) * 2 = 3 by norm_num, ENNReal.ofReal_ofNat]
  have hup : maxCoverTime (randomWalk K₃) ≤ 3 :=
    ((maxCoverTime_le_harmonic_mul_maxHittingTime _).trans (mul_le_mul_right hmax _)).trans_eq hH2
  have hlo : 3 ≤ coverTime (randomWalk K₃) 0 := by
    have h := harmonic_mul_le_visitTime_of_le (P := randomWalk K₃) (A := Finset.univ) (m := 2)
      (fun a _ b _ hab => (hittingTime_K₃_of_ne hab).ge) (0 : Fin 3)
    rw [Finset.card_univ, hH2] at h
    exact h
  have hsub : 2 ≤ visitTime (randomWalk K₃) {0, 1} 2 := by
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have h := harmonic_mul_le_visitTime_of_le (P := randomWalk K₃) (A := ({0, 1} : Finset (Fin 3)))
      (m := 2) (fun a _ b _ hab => (hittingTime_K₃_of_ne hab).ge) (2 : Fin 3)
    rw [hcard] at h
    simpa [harmonic] using h
  exact ⟨le_antisymm ((coverTime_le_maxCoverTime _ 0).trans hup) hlo,
    le_antisymm hup (hlo.trans (coverTime_le_maxCoverTime _ 0)), hsub⟩

end CslibFrontierTests.Probability.MarkovChain.CoverTime
