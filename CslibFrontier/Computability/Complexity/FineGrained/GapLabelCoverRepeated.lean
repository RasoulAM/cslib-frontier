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
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness

/-!
# Edge-count lower bounds for repeated Label Cover

Remove loops from amplified binary CSP and take the incidence projections before using parallel
repetition. For each fixed number of rounds `k`, the resulting graph has at most
`(2 * (m + 1)) ^ k` edges for `m) source edges. A target power `p` therefore pulls back
to the source power `k * p`.

## Main results

* `Cslib.Complexity.gapLabelCover_repeated_power_lower_bounds` transfers the amplified 2-CSP
  lower bound under SH and randomized SH to the repeated projection gap.

## References

* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For each fixed positive number of rounds `k`, well-formed repeated Label Cover has an
edge-count lower bound at any power `p` with `0 < p` and `k * p < 1`. SH applies to
deterministic solvers and randomized SH to bounded-error solvers. The left and right alphabet
sizes are `128^(2*k)` and `128^k`, and the time bound allows a polynomial factor in the
encoded input length. -/
theorem gapLabelCover_repeated_power_lower_bounds {k : ℕ} (hk : 0 < k)
    {p : ℝ} (hp : 0 < p) (hp' : (k : ℝ) * p < 1) :
    let soundness : ℝ := (1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / 21)
    let target := (GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet)
      (Fin k → SelectedAlphabet) 1 soundness).restrict {g | g.WellFormed}
    let encoding := Graph.encoding (encRepeatedProjection (encProd encBool (encPi encBool)))
    (SH → ¬SolvesWithErrorInPowerExpTime target encoding
      ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime target encoding
      ErrorModel.bounded (fun g => g.edges.length) p) := by
  dsimp only
  obtain ⟨f, hf, hy, hn, hsize, hwf⟩ := exists_GapTwoCSP_GapLabelCover_pow_reduction
    (false, fun _ : Fin 6 => false) (true, fun _ => false) (by decide)
    (encProd encBool (encPi encBool)) (ε := 1 / 2 ^ 61) (by positivity) (by norm_num) hk
  rw [labelCover_repetitionSoundness_selectedAlphabet] at hy hn
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime
        ((GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet) (Fin k → SelectedAlphabet)
          1 ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / 21))).restrict {g | g.WellFormed})
        (Graph.encoding (encRepeatedProjection (encProd encBool (encPi encBool))))
        E (fun g => g.edges.length) p) :
      SolvesWithErrorInPowerExpTime
        ((GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
        (Graph.encoding encConstraintTable) E (fun g => g.edges.length) ((k : ℝ) * p) := by
    refine h.of_polyTime_promiseReduction hf ?_ ?_ (K := 2 ^ k)
      (b := (k : ℝ)) ?_ k.cast_nonneg hp.le
    · intro g hg
      exact ⟨hy hg.1, hwf g hg.2⟩
    · intro g hg
      exact ⟨hn hg.1, hwf g hg.2⟩
    · intro g
      rw [Real.rpow_natCast]
      have hcast : ((f g).edges.length : ℝ) ≤ (2 * (g.edges.length + 1)) ^ k := by
        exact_mod_cast hsize g
      rw [mul_pow] at hcast
      have hunit : 1 ≤ ((g.edges.length : ℝ) + 1) ^ k :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) g.edges.length])
      push_cast
      linarith
  have hkp : 0 < (k : ℝ) * p := mul_pos (by exact_mod_cast hk) hp
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_power_lower_bounds hkp hp'
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
