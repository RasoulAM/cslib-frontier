/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
import CslibFrontier.GameTheory.Debate.SAT.KernelEntropy
import CslibFrontier.GameTheory.Debate.SAT.KernelTail
import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubWeights
import CslibFrontier.GameTheory.Debate.SAT.StubCoefficients
import CslibFrontier.GameTheory.Debate.SAT.SingletonSum
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEntropy
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEstimates
import CslibFrontier.GameTheory.Debate.SAT.StubBalance
import CslibFrontier.GameTheory.Debate.SAT.KernelBound
import CslibFrontier.GameTheory.Debate.SAT.KernelBatches
import CslibFrontier.GameTheory.Debate.SAT.BalancedCount
import CslibFrontier.GameTheory.Debate.SAT.InvertibleCount
import CslibFrontier.GameTheory.Debate.SAT.CubicExistence

/-!
# Tests for the SAT debate configuration counts

These examples exercise the endpoints of the counting estimates and the change of method
in the graph existence proof.
-/

namespace Cslib.GameTheory.Debate.SAT

open Finset

example : kernelTerm 3 1 = 27 / 28 ∧ kernelTerm 3 2 = 0 ∧
    kernelNum 3 1 = 0 ∧ kernelDen 3 0 = 1120 ∧ singletonMajorant 3 0 = 81 / 28 := by
  decide +kernel

example : kernelTerm 1 1 * kernelDen 1 0 = kernelTerm 1 0 * kernelNum 1 0 :=
  kernelTerm_succ 1 0

example : ∀ k : ℕ, ((0 : ℕ).choose k : ℝ) ≤ 4 * (0 : ℕ).choose (3 * k) := by
  intro k
  simpa using choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple 0 k

example : 0 < kernelDen 2 0 ∧ singletonMajorant 0 0 = 0 ∧ singletonMajorant 3 1 = 0 := by
  decide +kernel

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | (fun _ : Finset (Fin 1) => True) (stubBoundary σ C)}) = 0 := by
  rw [stubBoundary_firstMoment 1 2 (fun _ => True)]
  decide

example : (∑ σ : Equiv.Perm (Fin 3 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 349920 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 0 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : oddStubs ({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 3)) = ∅ ∧
    stubBoundary (1 : Equiv.Perm (Fin 1 × Fin 3)) {0} = {0} ∧
    stubMatrix (1 : Equiv.Perm (Fin 1 × Fin 3)) 0 0 = 1 := by
  decide

example : 1 ∈ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧
    87 ∈ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧ 88 ∉ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧
    21 / 1250 + (1 / 100000 : ℚ) < 19 / 1000 := by
  decide +kernel

example {σ : Equiv.Perm (Fin 4 × Fin 3)} :
    #(stubBoundary σ {0, 1}) ≠ 1 := by
  intro h
  have := Nat.odd_iff.mp (odd_of_stubBoundary_singleton h)
  simp at this

open Classical in
-- At exactly one percent the large-set estimate still counts these configurations.
example :
    (∑ σ : Equiv.Perm (Fin 100 × Fin 3),
      (#{C ∈ powersetCard 9 univ | #(stubBoundary σ C) = 1} : ℚ)) / (3 * 100).factorial ≤
        4 * (991 / 1000 : ℚ) ^ 100 := by
  refine le_trans ?_ (large_boundary_moment (N := 100) (k := 9) (by decide) (by decide))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun σ _ => Nat.cast_le.mpr (card_le_card ?_)
  intro C h
  obtain ⟨hm, he⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm, he.le⟩

open Classical in
example {N : ℕ} (hn : 2000 ≤ N) :
    ∃ σ : Equiv.Perm (Fin N × Fin 3), CubicBipartite (stubGraph σ) ∧
      (stubMatrix σ).det ≠ 0 := by
  have h := simple_invertible_probability hn
  rw [le_div_iff₀ (by positivity)] at h
  obtain ⟨σ, hσ⟩ := card_pos.mp ((Nat.cast_pos (α := ℚ)).mp (lt_of_lt_of_le (by positivity) h))
  exact ⟨σ, (mem_filter.mp hσ).2⟩

example : KernelBound.loopOn (fun _ => True) 3 1 0 28 0 = 27 ∧
    KernelBound.loopOn (fun _ => False) 3 1 0 28 0 = 0 := by
  decide +kernel

open Classical in
example :
    let P (N : ℕ) := ∃ G : Fin N → Fin N → Prop, CubicBipartite G ∧
      ∀ C : Finset (Fin N), 7 * N / 80 < #C → #C ≤ 2 * (7 * N / 80) →
        N / 100 + 1 ≤ #(parityBoundary (fun i => {a | G i a}) C)
    P 2000 ∧ P 3999 ∧ P 4000 := by
  intro P
  have h (N : ℕ) (hn : 2000 ≤ N) : P N := by
    obtain ⟨G, hd, _, _, he⟩ := exists_cubic hn
    refine ⟨G, hd, fun C a b => ?_⟩
    have := he C a b
    omega
  exact ⟨h 2000 le_rfl, h 3999 (by decide), h 4000 (by decide)⟩

end Cslib.GameTheory.Debate.SAT
