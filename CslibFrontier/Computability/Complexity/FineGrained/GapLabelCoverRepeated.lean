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
`(2 * (m + 1)) ^ k` edges for `m` source edges. A target power `p` therefore pulls back
to the source power `k * p`.

## Main results

* `Cslib.Complexity.gapLabelCover_repeated_power_lower_bounds` transfers the amplified 2-CSP
  lower bound under SH and randomized SH to the repeated projection gap.
* `Cslib.Complexity.exists_gapLabelCover_smallSoundness_power_lower_bounds` gives the lower bound
  at a specified soundness threshold in `(0, 1)` by choosing a repetition count whose soundness
  bound is at most that threshold.

## References

* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

private theorem gapLabelCover_repeated_power_lower_bounds_of_le {k : ℕ} (hk : 0 < k)
    {δ p : ℝ} (hs : (1 - 1 / (6000 * 2 ^ 186) : ℝ) ^ ((k : ℝ) / 21) ≤ δ)
    (hδ : δ < 1) (hp : 0 < p) (hp' : (k : ℝ) * p < 1) :
    let target := (GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet)
      (Fin k → SelectedAlphabet) 1 δ).restrict {g | g.WellFormed}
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
          1 δ).restrict {g | g.WellFormed})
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
      have hno := hn hg.1
      refine ⟨?_, hwf g hg.2⟩
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hno ⊢
      exact ⟨hno.1.trans hs, hδ⟩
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
      ErrorModel.bounded (fun g => g.edges.length) p) :=
  gapLabelCover_repeated_power_lower_bounds_of_le hk le_rfl
    (Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos (by exact_mod_cast hk) (by norm_num)))
    hp hp'

/-- For any soundness threshold `δ ∈ (0, 1)`, a positive number of repetition rounds `k` gives
SH and randomized SH lower bounds for well-formed Label Cover with perfect completeness and
soundness `δ`. The same `k` works for every edge-count power `p` with `0 < p` and `k * p < 1`. -/
theorem exists_gapLabelCover_smallSoundness_power_lower_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let target := (GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet)
        (Fin k → SelectedAlphabet) 1 δ).restrict {g | g.WellFormed}
      let encoding := Graph.encoding (encRepeatedProjection (encProd encBool (encPi encBool)))
      (SH → ¬SolvesWithErrorInPowerExpTime target encoding
        ErrorModel.deterministic (fun g => g.edges.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime target encoding
        ErrorModel.bounded (fun g => g.edges.length) p) := by
  obtain ⟨k, hk, hs⟩ := exists_labelCover_repetitionSoundness_le hδ
  exact ⟨k, hk, fun _ hp hkp => gapLabelCover_repeated_power_lower_bounds_of_le hk hs hδ1 hp hkp⟩

end Cslib.Complexity
