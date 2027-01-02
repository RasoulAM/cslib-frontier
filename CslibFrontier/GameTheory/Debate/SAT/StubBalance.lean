/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
public import CslibFrontier.GameTheory.Debate.SAT.Switch
import CslibFrontier.GameTheory.Debate.SAT.StubCoefficients
import Mathlib.Data.Nat.Choose.Cast

/-!
# Balance in the configuration model

An unbalanced kernel gives a nonempty row set or column set with empty odd boundary.
Counting the possible sizes gives (7) in [HeckettCostaWaldchen2026, Appendix A.6, p. 36].

The invertibility bound uses the resulting mass of simple balanced configurations.

## Main results

* `unbalanced_probability_le`

## References

* [HeckettCostaWaldchen2026, A.6, (7), p. 36]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset Matrix
noncomputable section

variable {N : ℕ}

private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)

private def bad (N : ℕ) : Finset ℕ :=
  (Icc 1 (N / 3)).filter fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t

private def witnesses (σ : Deal N) : ℚ :=
  ∑ t ∈ bad N, (#{C ∈ powersetCard (2 * t) univ | stubBoundary σ C = ∅} : ℚ)

private theorem size_eq {σ : Deal N} {C : Finset (Fin N)} (h : stubBoundary σ C = ∅) :
    ∃ t, #C = 2 * t ∧ t ≤ N / 3 := by
  have hc : 0 < #{T ∈ powersetCard (3 * #C) (univ : Finset (Fin N × Fin 3)) |
      oddStubs T = ∅} := by
    refine card_pos.mpr ⟨(C ×ˢ univ).image σ, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, ?_⟩, h⟩⟩
    rw [card_image_of_injective _ σ.injective, card_product, card_univ, Fintype.card_fin,
      mul_comm]
  rw [card_oddStubs_empty] at hc
  split_ifs at hc with he
  · have hl : 3 * #C / 2 ≤ N := by
      by_contra! hn
      rw [Nat.choose_eq_zero_of_lt hn, mul_zero] at hc
      exact lt_irrefl _ hc
    exact ⟨#C / 2, by omega, by omega⟩
  · exact (lt_irrefl _ hc).elim

private theorem witness {σ : Deal N}
    (h : ¬ BalancedSpace (LinearMap.ker (stubMatrix σ)ᵀ.mulVecLin)) :
    1 ≤ witnesses σ := by
  unfold BalancedSpace at h
  push Not at h
  obtain ⟨x, hx, hx0, hxw⟩ := h
  let C : Finset (Fin N) := {i | x i ≠ 0}
  have hp : 0 < #C := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hb : stubBoundary σ C = ∅ := by
    have he : (stubMatrix σ)ᵀ *ᵥ x = 0 := hx
    ext a
    simp [C, mem_stubBoundary_iff, he]
  obtain ⟨t, ht, hu⟩ := size_eq hb
  have hm : t ∈ bad N := by
    change 45 * N ≤ 100 * #C → 55 * N < 100 * #C at hxw
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hu⟩, by omega⟩
  unfold witnesses
  refine le_trans ?_ (single_le_sum (f := fun t =>
    (#{C ∈ powersetCard (2 * t) univ | stubBoundary σ C = ∅} : ℚ))
    (fun _ _ => by positivity) hm)
  exact_mod_cast (card_pos.mpr ⟨C, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, ht⟩, hb⟩⟩ :
    0 < #{C ∈ powersetCard (2 * t) univ | stubBoundary σ C = ∅})

private theorem witnesses_nonneg (σ : Deal N) : 0 ≤ witnesses σ := by
  unfold witnesses
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem mean_witnesses (N : ℕ) :
    (∑ σ : Deal N, witnesses σ) / (3 * N).factorial =
      ∑ t ∈ bad N, kernelTerm N t := by
  unfold witnesses
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  rw [← div_eq_mul_inv]
  rw [← Nat.cast_sum, mean_empty_stubBoundary, kernelTerm,
    Nat.cast_choose ℚ (by omega : 6 * t ≤ 3 * N), div_div_eq_mul_div]
  push_cast
  ring

open Classical in
/-- Equation (7) on p. 36. A matching can fail balance on either side. Inverting the permutation
shows that the two witness counts have the same mean. -/
theorem unbalanced_probability_le (N : ℕ) :
    (#{σ : Equiv.Perm (Fin N × Fin 3) | ¬ BalancedMatrix (stubMatrix σ)} : ℚ) /
      (3 * N).factorial ≤
        2 * ∑ t ∈ (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t),
          kernelTerm N t := by
  have hinv : (∑ σ : Deal N, witnesses σ.symm) = ∑ σ : Deal N, witnesses σ :=
    Equiv.sum_comp (Equiv.inv (Deal N)) witnesses
  change _ ≤ 2 * ∑ t ∈ bad N, kernelTerm N t
  rw [← mean_witnesses, two_mul, ← add_div, ← sum_boole]
  conv_rhs => lhs; rhs; rw [← hinv]
  rw [← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun σ _ => ?_
  split_ifs with h
  · exact add_nonneg (witnesses_nonneg σ) (witnesses_nonneg σ.symm)
  · by_cases ht : BalancedSpace (LinearMap.ker (stubMatrix σ)ᵀ.mulVecLin)
    · have hw : ¬ BalancedSpace (LinearMap.ker (stubMatrix σ.symm)ᵀ.mulVecLin) := by
        rw [stubMatrix_symm, transpose_transpose]
        exact fun hb => h ⟨hb, ht⟩
      exact (witness hw).trans (le_add_of_nonneg_left (witnesses_nonneg σ))
    · exact (witness ht).trans (le_add_of_nonneg_right (witnesses_nonneg σ.symm))

end

end Cslib.GameTheory.Debate.SAT
