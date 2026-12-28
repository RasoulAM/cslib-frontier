/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.SimpleGap
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxTwoSAT
import CslibFrontier.Computability.PCP.Approximation.MaxCut

/-!
# Fixed-power lower bounds for gap Max-Cut

The Max-2SAT graph compiler produces `21` simple edges per clause and maps a formula value `v`
to the cut fraction `(18 + 2 * v) / 21`. Thus the Max-2SAT gap bounds under SH and randomized SH
give lower bounds in the number of simple edges for unweighted Max-Cut.

## Main results

* `Cslib.Complexity.gapSimpleMaxCut_power_lower_bounds`: deterministic and bounded-error lower
  bounds for distinguishing cut fractions above and below the two thresholds.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM SimpleMaxCut

/-- A gap Max-Cut solver would contradict SH in the deterministic case or randomized SH in the
bounded-error case, at every positive exponent power below one in the number of simple edges.
The reduction gives completeness `97 / 105` and soundness `97 / 105 - 1 / (315 * 2 ^ 77)`.
Relaxing either threshold preserves the bound as long as the gap stays positive. -/
theorem gapSimpleMaxCut_power_lower_bounds {c s p : ℝ} (hc : c ≤ 97 / 105)
    (hs : 97 / 105 - 1 / (315 * 2 ^ 77) ≤ s) (hsc : s < c) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.deterministic (fun G => G.induced.edgeFinset.card) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph ErrorModel.bounded (fun G => G.induced.edgeFinset.card) p) := by
  let P : GapKSATSpec := ⟨2, 7 / 10, 7 / 10 - 1 / (30 * 2 ^ 77),
    by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hy, hn⟩ := mapsTo_twoSATGraph_gap (P := P) le_rfl
    (by simpa only [show (18 + 2 * P.completeness) / 21 = 97 / 105 by norm_num [P]] using hc)
    (by simpa only [show (18 + 2 * P.soundness) / 21 =
      97 / 105 - 1 / (315 * 2 ^ 77) by norm_num [P]] using hs) hsc
  have hsize (φ : CNF ℕ) :
      ((twoSATGraph φ).induced.edgeFinset.card + 1 : ℝ) ≤
        (↑(21 : ℕ) + 1 : ℝ) * (φ.length + 1 : ℝ) ^ (1 : ℝ) := by
    rw [card_edgeFinset_twoSATGraph, Real.rpow_one]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) φ.length]
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapSimpleMaxCut c s)
      encGraph E (fun G => G.induced.edgeFinset.card) p) :
      SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E List.length p := by
    simpa only [one_mul] using h.of_polyTime_promiseReduction computableInPolyTime_twoSATGraph
      hy hn hsize zero_le_one hp.le
  obtain ⟨hdet, hrand⟩ := gapMaxTwoSAT_power_lower_bounds (P := P) le_rfl le_rfl le_rfl hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

private example (h : rSH) :
    ¬SolvesWithErrorInPowerExpTime (GapSimpleMaxCut (97 / 105) (97 / 105 - 1 / (315 * 2 ^ 77)))
      encGraph ErrorModel.bounded (fun G => G.induced.edgeFinset.card) (1 / 2) :=
  (gapSimpleMaxCut_power_lower_bounds le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)).2 h

end Cslib.Complexity
