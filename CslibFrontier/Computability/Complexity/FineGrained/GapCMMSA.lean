/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.CMMSA
import CslibFrontier.Computability.Complexity.FineGrained.GapLabelCoverRepeated
import CslibFrontier.Computability.PCP.Approximation.LabelCover.MinRep

/-!
# Formula-count lower bounds for constant-gap CMMSA

Weighted Min-Rep produces one monotone formula per edge of a Label Cover instance.
For each constant gap `g ≥ 1`, repeat Label Cover until its soundness is below `1 / g²`.
The repetition count determines the bound on literals per formula and the exponent range.

## Main results

* `Cslib.Complexity.exists_gapCMMSA_power_lower_bounds` gives SH and randomized SH lower
  bounds for the proportion-one CMMSA promise, measured in the number of listed formulas.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For every fixed gap `g ≥ 1`, there is a positive repetition count `k` such that the
proportion-one CMMSA promise with at most `2 * 128^(2*k)` literals per formula has
formula-count power lower bounds for `0 < p` and `k * p < 1`. SH applies to deterministic
solvers and randomized SH to bounded-error seeded solvers. The time bound includes a
polynomial factor in encoded input length. -/
theorem exists_gapCMMSA_power_lower_bounds {g : ℝ} (hg : 1 ≤ g) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let target := GapCMMSA (2 * 128 ^ (2 * k)) g 1
      (SH → ¬SolvesWithErrorInPowerExpTime target CMMSAInstance.encoding
        ErrorModel.deterministic (fun I => I.formulas.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime target CMMSAInstance.encoding
        ErrorModel.bounded (fun I => I.formulas.length) p) := by
  let δ : ℝ := 1 / (2 * g ^ 2)
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hδg : δ < 1 / g ^ 2 := by
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  obtain ⟨k, hk, hlower⟩ := exists_gapLabelCover_smallSoundness_power_lower_bounds hδ hδ1
  have hcard : Fintype.card (Fin k → SelectedAlphabet × SelectedAlphabet) = 128 ^ (2 * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      ConstraintGraph.card_alphabet_composeSelected, pow_mul, pow_two]
  obtain ⟨f, hf, hy, hn, hsize⟩ := exists_GapLabelCover_GapCMMSA_reduction
    (β := Fin k → SelectedAlphabet × SelectedAlphabet) (γ := Fin k → SelectedAlphabet)
    (encRepeatedProjection (encProd encBool (encPi encBool))) hg hδg
  rw [hcard] at hy hn
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hkp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime (GapCMMSA (2 * 128 ^ (2 * k)) g 1)
        CMMSAInstance.encoding E (fun I => I.formulas.length) p) :
      SolvesWithErrorInPowerExpTime
        ((GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet)
          (Fin k → SelectedAlphabet) 1 δ).restrict {G | G.WellFormed})
        (Graph.encoding (encRepeatedProjection (encProd encBool (encPi encBool))))
        E (fun G => G.edges.length) p :=
    h.of_polyTime_linear_promiseReduction hf (fun G hG => hy hG.1) (fun G hG => hn hG.1)
      (K := 1) (fun G => by rw [hsize, one_mul]; omega) hp.le
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
