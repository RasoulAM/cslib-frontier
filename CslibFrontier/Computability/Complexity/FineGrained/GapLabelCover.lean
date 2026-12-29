/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.SelectedComposition
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSPAmplified
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence

/-!
# Edge-count lower bounds for gap Label Cover

The projection incidence graph uses one left vertex per amplified 2-CSP edge occurrence.
The two projections check the two endpoint labels. This preserves perfect completeness,
halves the guaranteed violation fraction, and keeps the edge count linear.

## Main results

* `Cslib.Complexity.gapLabelCover_power_lower_bounds` gives deterministic and bounded-error
  edge-count lower bounds under SH and randomized SH, respectively.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- Well-formed projection Label Cover with `128²` left labels and `128` right labels at
soundness `1 - 1 / 2 ^ 62` has no deterministic or bounded-error solver under SH or randomized
SH, respectively, at any positive power below one of the edge count. The time bound permits
a polynomial factor in the encoded input length. -/
theorem gapLabelCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapLabelCover (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet
        1 (1 - 1 / 2 ^ 62)).restrict {g | g.WellFormed})
      (Graph.encoding (encPi (encProd encBool (encPi encBool))))
      ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapLabelCover (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet
        1 (1 - 1 / 2 ^ 62)).restrict {g | g.WellFormed})
      (Graph.encoding (encPi (encProd encBool (encPi encBool))))
      ErrorModel.bounded (fun g => g.edges.length) p) := by
  let pairs : List (SelectedAlphabet × SelectedAlphabet) := Finset.univ.toList
  let a : SelectedAlphabet := (false, fun _ => false)
  let b : SelectedAlphabet := (true, fun _ => false)
  obtain ⟨hy, hn⟩ := LabelCoverIncidence.mapsTo_reduce pairs (by simp [pairs]) a b
    (by decide) (1 - 1 / 2 ^ 61)
  rw [show (1 + (1 - 1 / 2 ^ 61) : ℝ) / 2 = 1 - 1 / 2 ^ 62 by norm_num] at hy hn
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime
        ((GapLabelCover (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet
          1 (1 - 1 / 2 ^ 62)).restrict {g | g.WellFormed})
        (Graph.encoding (encPi (encProd encBool (encPi encBool))))
        E (fun g => g.edges.length) p) :
      SolvesWithErrorInPowerExpTime
        ((GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
        (Graph.encoding encConstraintTable) E (fun g => g.edges.length) p := by
    refine h.of_polyTime_linear_promiseReduction
      (LabelCoverIncidence.isPolyTime_reduce pairs a b (encProd encBool (encPi encBool)))
      ?_ ?_ (LabelCoverIncidence.length_edges_reduce_le pairs a b) hp.le
    · intro g hg
      exact ⟨hy hg.1, LabelCoverIncidence.wellFormed_reduce pairs a b hg.2⟩
    · intro g hg
      exact ⟨hn hg.1, LabelCoverIncidence.wellFormed_reduce pairs a b hg.2⟩
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
