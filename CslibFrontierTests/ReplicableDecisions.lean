/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.Probability.ReplicableDecisions.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite graph-selector regression examples

Actual line graphs of odd and even class distance exercise the full graph wrapper.
The one-edge and two-edge cases have no neighborhood-correct law; disconnected forced
classes and an empty forced class have zero profiles. No native decision procedure is used.
-/

set_option linter.privateModule false

open scoped ENNReal
open Cslib.ReplicableDecisions

namespace CslibFrontierTests.ReplicableDecisions

private abbrev lineGraph (n : ℕ) := SimpleGraph.pathGraph (n + 1)

private def lineProblem (n : ℕ) (hn : 0 < n) : Problem (Fin (n + 1)) where
  graph := lineGraph n
  forcedZero := {0}
  forcedOne := {⟨n, Nat.lt_succ_self n⟩}
  disjoint := by
    rw [Set.disjoint_left]
    intro v hz ho
    simp only [Set.mem_singleton_iff] at hz ho
    have heq := congrArg Fin.val (hz.symm.trans ho)
    simp only [Fin.val_zero] at heq
    omega

private theorem lineProblem_classDistance (n : ℕ) (hn : 0 < n) :
    (lineProblem n hn).classDistance = n := by
  simpa [lineProblem, Problem.classDistance, Problem.distanceFrom] using
    SimpleGraph.edist_pathGraph (0 : Fin (n + 1)) ⟨n, Nat.lt_succ_self n⟩

-- The exact equations include actual laws attaining the bounds and all-law lower bounds.
example :
    (lineProblem 3 (by decide)).jointProfile = ENNReal.ofReal (1 / 3 : ℝ) ∧
      (lineProblem 3 (by decide)).correctProfile = ENNReal.ofReal (1 / 2 : ℝ) ∧
      (lineProblem 3 (by decide)).neighborhoodProfile = 1 := by
  obtain ⟨hj, hc, hn⟩ :=
    (lineProblem 3 (by decide)).finite_profiles (lineProblem_classDistance 3 (by decide))
  exact ⟨by norm_num at hj ⊢; exact hj, by norm_num at hc ⊢; exact hc,
    by norm_num at hn ⊢; exact hn⟩

example :
    IsOptimum (lineProblem 4 (by decide)).Correct (lineProblem 4 (by decide)).Boundary (1 / 2) ∧
      IsOptimum (lineProblem 4 (by decide)).NeighborhoodCorrect
        (lineProblem 4 (by decide)).Boundary 1 := by
  constructor
  · have h := (lineProblem 4 (by decide)).correct_optimum (lineProblem_classDistance 4 (by decide))
    norm_num at h
    exact h
  · have h :=
      (lineProblem 4 (by decide)).neighborhood_optimum
        (lineProblem_classDistance 4 (by decide)) (by decide)
    norm_num at h
    exact h

example : (lineProblem 1 (by decide)).neighborhoodProfile = ⊤ :=
  (lineProblem 1 (by decide)).neighborhoodProfile_eq_top
    (lineProblem_classDistance 1 (by decide)) (by decide)

example : ¬∃ f, (lineProblem 2 (by decide)).NeighborhoodCorrect f :=
  (lineProblem 2 (by decide)).not_neighborhoodCorrect_of_classDistance_le_two
    (lineProblem_classDistance 2 (by decide)) (by decide)

-- On the two-edge line the joint mixture consists only of the two constants.
example : (lineProblem 2 (by decide)).jointProfile = ENNReal.ofReal (1 / 2 : ℝ) := by
  simpa using
    ((lineProblem 2 (by decide)).finite_profiles (lineProblem_classDistance 2 (by decide))).1

private def disconnected : Problem Bool where
  graph := ⊥
  forcedZero := {false}
  forcedOne := {true}
  disjoint := by simp

private theorem disconnected_distance : disconnected.classDistance = ⊤ := by
  simp [disconnected, Problem.classDistance, Problem.distanceFrom, SimpleGraph.edist_bot]

example : disconnected.jointProfile = 0 ∧ disconnected.correctProfile = 0 ∧
    disconnected.neighborhoodProfile = 0 :=
  disconnected.infinite_profiles disconnected_distance

private def emptyClass : Problem Unit where
  graph := ⊥
  forcedZero := ∅
  forcedOne := Set.univ
  disjoint := by simp

example : emptyClass.jointProfile = 0 ∧ emptyClass.correctProfile = 0 ∧
    emptyClass.neighborhoodProfile = 0 := by
  apply emptyClass.infinite_profiles
  simp [emptyClass, Problem.classDistance, Problem.distanceFrom]

-- Mixed forced-false, indifferent, and forced-true vertices check both acceptance and rejection.
example (G : SimpleGraph (Fin 3)) :
    let Γ : Fin 3 → Set Bool := fun v =>
      match v.val with
      | 0 => {false}
      | 1 => Set.univ
      | _ => {true}
    let P := Problem.ofAcceptableSets G Γ
    (P.Accepts 0 false ∧ ¬P.Accepts 0 true) ∧
      (P.Accepts 1 false ∧ P.Accepts 1 true) ∧
      (¬P.Accepts 2 false ∧ P.Accepts 2 true) := by
  intro Γ P
  have h0 : (Γ 0).Nonempty := ⟨false, Set.mem_singleton_self false⟩
  have h1 : (Γ 1).Nonempty := Set.univ_nonempty
  have h2 : (Γ 2).Nonempty := ⟨true, Set.mem_singleton_self true⟩
  simp only [P, Problem.ofAcceptableSets_accepts_iff G Γ 0 h0,
    Problem.ofAcceptableSets_accepts_iff G Γ 1 h1,
    Problem.ofAcceptableSets_accepts_iff G Γ 2 h2]
  simp [Γ]

end CslibFrontierTests.ReplicableDecisions
