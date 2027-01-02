/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.BalancedCount
import CslibFrontier.GameTheory.Debate.SAT.CorankLayers

/-!
# Simple matchings with invertible binary matrix

The proof combines the mass of the balanced family with the switch count to obtain estimate (E1)
of [HeckettCostaWaldchen2026, p. 31].

The graph proof uses this lower bound.

## Main results

* `simple_invertible_probability`

## References

* [HeckettCostaWaldchen2026, A.1, (E1), p. 31 and A.7, p. 40]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

open Classical in
/-- Estimate (E1) on p. 31. -/
theorem simple_invertible_probability (hn : 2000 ≤ N) :
    19 / 1000 ≤
      (#{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ) ∧
        (stubMatrix σ).det ≠ 0} : ℚ) / (3 * N).factorial := by
  let S : Finset (Fin N → Fin N → Prop) :=
    {G | CubicBipartite G ∧ (parityCoeffMatrix G).det ≠ 0}
  have hc : #{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ) ∧
      (stubMatrix σ).det ≠ 0} = #S * 6 ^ (2 * N) := by
    rw [← card_stubGraph_mem S (fun G hg => (mem_filter.mp hg).2.1)]
    congr 1
    ext σ
    simp only [S, mem_filter, mem_univ, true_and]
    refine and_congr_right fun h => ?_
    rw [stubMatrix_eq_parityCoeffMatrix h]
    congr!
  have h := balanced_count_lower hn
  have hu := mul_le_mul_of_nonneg_right (balanced_count_le hn)
    (by positivity : (0 : ℚ) ≤ 6 ^ (2 * N))
  rw [hc, le_div_iff₀ (by positivity)]
  unfold S
  push_cast
  replace h := Nat.cast_le (α := ℚ) |>.mpr h
  push_cast at h
  linarith only [h, hu, show (0 : ℚ) ≤ (3 * N).factorial by positivity]

end

end Cslib.GameTheory.Debate.SAT
