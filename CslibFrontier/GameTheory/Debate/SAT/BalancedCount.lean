/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
public import CslibFrontier.GameTheory.Debate.SAT.Switch
import CslibFrontier.GameTheory.Debate.SAT.StubBalance
import CslibFrontier.GameTheory.Debate.SAT.KernelBatches
import CslibFrontier.GameTheory.Debate.SAT.Simplicity

/-!
# Counting simple balanced graphs

Subtract the probability of imbalance from the simplicity bound and count the
matchings above each simple graph to give the input for the invertibility estimate.

## Main results

* `balanced_count_lower`

## References

* [HeckettCostaWaldchen2026, A.1, p. 31] for the `6^(2N)` matchings per simple graph
* [HeckettCostaWaldchen2026, A.5 and A.6, (6), (7) and (10), pp. 36 to 37]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)

open Classical in
/-- The simple balanced graphs retain at least 0.1235 of the total matching mass. -/
theorem balanced_count_lower (hn : 2000 ≤ N) :
    247 * (3 * N).factorial ≤ 2000 *
      (#{G : Fin N → Fin N → Prop | CubicBipartite G ∧ BalancedMatrix (parityCoeffMatrix G)} *
        6 ^ (2 * N)) := by
  let S : Finset (Fin N → Fin N → Prop) :=
    {G | CubicBipartite G ∧ BalancedMatrix (parityCoeffMatrix G)}
  let A : Finset (Deal N) := {σ | CubicBipartite (stubGraph σ)}
  let B : Finset (Deal N) := {σ | ¬ BalancedMatrix (stubMatrix σ)}
  have hsub : A ⊆ ({σ | stubGraph σ ∈ S} : Finset (Deal N)) ∪ B := by
    intro σ hσ
    have hc := (mem_filter.mp hσ).2
    by_cases h : BalancedMatrix (stubMatrix σ)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, ?_⟩⟩)
      rw [stubMatrix_eq_parityCoeffMatrix hc] at h
      refine ⟨hc, ?_⟩
      convert h using 1
      congr!
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_stubGraph_mem S (fun G hG => (mem_filter.mp hG).2.1)] at hc
  have ha : 63 / 500 ≤ (#A : ℚ) / (3 * N).factorial := simple_probability_ge hn
  have hs := lopsidedSum_le hn
  have hb : (#B : ℚ) / (3 * N).factorial ≤ 2 * (1 / 800) :=
    (unbalanced_probability_le N).trans (by gcongr)
  rw [le_div_iff₀ (by positivity)] at ha
  rw [div_le_iff₀ (by positivity)] at hb
  have hu : (#A : ℚ) ≤ ↑(#S * 6 ^ (2 * N)) + (#B : ℚ) := by exact_mod_cast hc
  have hl : 247 * ((3 * N).factorial : ℚ) ≤ 2000 * ↑(#S * 6 ^ (2 * N)) := by
    linarith only [ha, hb, hu]
  exact_mod_cast hl

end

end Cslib.GameTheory.Debate.SAT
