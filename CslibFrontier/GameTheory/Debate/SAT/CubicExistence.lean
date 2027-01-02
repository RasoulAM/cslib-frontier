/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite
public import Mathlib.Data.Fintype.Perm
public import CslibFrontier.Foundations.Data.BitString.Parity.Boundary
import CslibFrontier.GameTheory.Debate.SAT.InvertibleCount
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEstimates

/-!
# Existence of cubic graphs for the SAT debate

The proof combines (E1), (E2) and (E3) of [HeckettCostaWaldchen2026, p. 31].
Lemma A.3 on p. 36 follows from a finite computation below 4000 and an analytic estimate
from 4000 on. The theorem `exists_cubic` covers every size at least 2000.

On p. 30 the large-set conclusion is non-strict. Here equality is excluded even if
100 divides the size, since the count includes the equality case.

## Main results

* `exists_cubic`

## References

* [HeckettCostaWaldchen2026, Appendix A, theorem on p. 30 and A.1, p. 31]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)

private def small (σ : Deal N) : Finset (Finset (Fin N)) :=
  {C | 3 ≤ #C ∧ #C ≤ 7 * N / 80 ∧ #(stubBoundary σ C) = 1}

private def large (σ : Deal N) : Finset (Finset (Fin N)) :=
  {C | #C ∈ Ioc (7 * N / 80) (2 * (7 * N / 80)) ∧ #(stubBoundary σ C) ≤ N / 100}

private def good (σ : Deal N) :=
  (CubicBipartite (stubGraph σ) ∧ (stubMatrix σ).det ≠ 0) ∧ small σ = ∅ ∧ large σ = ∅

open Classical in
private theorem margin (hn : 2000 ≤ N) :
    219 / 100000 < (#{σ : Deal N | good σ} : ℚ) / (3 * N).factorial := by
  let P (σ : Deal N) := CubicBipartite (stubGraph σ) ∧ (stubMatrix σ).det ≠ 0
  have hc : (#{σ : Deal N | P σ} : ℚ) ≤ (#{σ : Deal N | good σ} : ℚ) +
      (∑ σ : Deal N, (#(small σ) : ℚ)) + ∑ σ : Deal N, (#(large σ) : ℚ) := by
    rw [← sum_boole, ← sum_boole, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    by_cases hp : P σ
    · rw [ite_eq_left hp]
      by_cases h : good σ
      · rw [ite_eq_left h]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
      rw [ite_eq_right h, zero_add]
      have he : 0 < #(small σ) + #(large σ) := by
        by_contra! hh
        exact h ⟨hp, card_eq_zero.mp (by omega), card_eq_zero.mp (by omega)⟩
      exact_mod_cast he
    · rw [ite_eq_right hp]
      positivity
  have hc' := div_le_div_of_nonneg_right hc (show (0 : ℚ) ≤ (3 * N).factorial by positivity)
  rw [add_div, add_div] at hc'
  have h₁ : 19 / 1000 ≤ (#{σ : Deal N | P σ} : ℚ) / (3 * N).factorial :=
    simple_invertible_probability hn
  have h₂ : (∑ σ : Deal N, (#(small σ) : ℚ)) / (3 * N).factorial < 21 / 1250 :=
    small_boundary_expectation hn
  have h₃ : (∑ σ : Deal N, (#(large σ) : ℚ)) / (3 * N).factorial ≤ 1 / 100000 :=
    large_boundary_expectation hn
  linarith only [hc', h₁, h₂, h₃]

private theorem small_ok {σ : Deal N} (h : good σ) (C : Finset (Fin N))
    (hc : #C ≤ 7 * N / 80) : #(stubBoundary σ C) ≠ 1 := by
  intro he
  have ho := Nat.odd_iff.mp (odd_of_stubBoundary_singleton he)
  by_cases hl : 3 ≤ #C
  · have hm : C ∈ small σ := mem_filter.mpr ⟨mem_univ _, hl, hc, he⟩
    rw [h.2.1] at hm
    exact notMem_empty _ hm
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show #C = 1 by omega)
  have hd := (cubicBipartite_iff_card_filter (stubGraph σ)).mp h.1.1
  rw [stubBoundary_eq_parityBoundary h.1.1, parityBoundary_singleton, hd.1 i] at he
  contradiction

private theorem large_ok {σ : Deal N} (h : good σ) (C : Finset (Fin N))
    (hl : 7 * N / 80 < #C) (hu : #C ≤ 2 * (7 * N / 80)) :
    N < 100 * #(stubBoundary σ C) := by
  by_contra! he
  have hm : C ∈ large σ := mem_filter.mpr ⟨mem_univ _, mem_Ioc.mpr ⟨hl, hu⟩, by omega⟩
  rw [h.2.2] at hm
  exact notMem_empty _ hm

open Classical in
/-- The graph existence theorem of [HeckettCostaWaldchen2026, p. 30].
The larger sets have boundary size strictly greater than one percent of the part size. -/
theorem exists_cubic (hn : 2000 ≤ N) :
    let r := 7 * N / 80
    ∃ G : Fin N → Fin N → Prop, CubicBipartite G ∧
      Odd (Fintype.card {σ : Equiv.Perm (Fin N) // ∀ v, G (σ v) v}) ∧
      (∀ C : Finset (Fin N), #C ≤ r → #(parityBoundary (fun i => {a | G i a}) C) ≠ 1) ∧
      (∀ C : Finset (Fin N), r < #C → #C ≤ 2 * r →
        N < 100 * #(parityBoundary (fun i => {a | G i a}) C)) := by
  have hp := margin hn
  rw [lt_div_iff₀ (by positivity)] at hp
  have hc : 0 < #{σ : Deal N | good σ} := by
    exact Nat.cast_pos (α := ℚ) |>.mp (lt_trans (by positivity) hp)
  obtain ⟨σ, hσ⟩ := card_pos.mp hc
  have h := (mem_filter.mp hσ).2
  refine ⟨stubGraph σ, ?_⟩
  refine ⟨h.1.1, ?_, ?_, ?_⟩
  · have hd := h.1.2
    rw [stubMatrix_eq_parityCoeffMatrix h.1.1] at hd
    convert (det_parityCoeffMatrix_ne_zero_iff_odd.mp hd) using 1
    congr!
  · intro C hc
    have hm := small_ok h C hc
    rw [stubBoundary_eq_parityBoundary h.1.1] at hm
    convert hm using 1
    congr!
  · intro C hl hu
    have hm := large_ok h C hl hu
    rw [stubBoundary_eq_parityBoundary h.1.1] at hm
    convert hm using 1
    congr!

end

end Cslib.GameTheory.Debate.SAT
