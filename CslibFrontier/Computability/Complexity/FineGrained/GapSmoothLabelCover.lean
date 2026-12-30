/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmoothHardness
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSPAmplified

/-!
# Edge-count lower bounds for smooth, large-image Label Cover

Apply the smooth incidence reduction and parallel repetition to amplified binary CSP.
Smooth incidence with parameter `t` enumerates tuples of `t + 1` source edges, and `k`
rounds of repetition raise the resulting edge count to the `k`th power.

## Main results

* `Cslib.Complexity.gapSmoothLabelCover_power_lower_bounds` transfers SH and randomized SH
  to well-formed smooth, large-image instances with edge-count power `p` below
  `1 / ((t + 1) * k)`.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For fixed smooth incidence parameter `t` and positive repetition count `k`, SH and
randomized SH rule out deterministic and bounded-error seeded solvers, respectively, on the
well-formed smooth Label Cover promise at its stated soundness, smoothness, and projection
image size. The time bound has edge-count power `p > 0` with `(t + 1) * k * p < 1` and a
polynomial factor in the actual encoded input length. -/
theorem gapSmoothLabelCover_power_lower_bounds (t : ℕ) {k : ℕ} (hk : 0 < k)
    {p : ℝ} (hp : 0 < p) (hp' : (((t + 1) * k : ℕ) : ℝ) * p < 1) :
    let soundness : ℝ := (1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / (28 * (t : ℝ) + 21))
    let target := (GapSmoothLabelCover (Fin k → Fin (t + 1) → SelectedAlphabet × SelectedAlphabet)
      (Fin k → (Fin t → SelectedAlphabet × SelectedAlphabet) × SelectedAlphabet)
      soundness (1 / ((t : ℝ) + 1)) ((128 ^ (2 * t)) ^ k)).restrict {g | g.WellFormed}
    let encoding := Graph.encoding
      (encRepeatedProjection (LabelCoverSmooth.encSmoothRight t (encProd encBool (encPi encBool))))
    (SH → ¬SolvesWithErrorInPowerExpTime target encoding
      ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime target encoding
      ErrorModel.bounded (fun g => g.edges.length) p) := by
  dsimp only
  obtain ⟨f, hf, hy, hn, hsize, hwf⟩ := exists_GapTwoCSP_GapSmoothLabelCover_pow_reduction
    (α := SelectedAlphabet)
    (false, fun _ : Fin 6 => false) (true, fun _ => false) (by decide)
    (encProd encBool (encPi encBool)) (ε := 1 / 2 ^ 61) (by norm_num) t hk
  rw [labelCover_smooth_logAlphabet_selectedAlphabet,
    ConstraintGraph.card_alphabet_composeSelected, ← pow_mul 128 2 t,
    show (1 - (1 / 2 ^ 61 / 2 : ℝ) ^ 3 / 6000) = 1 - 1 / (6000 * 2 ^ 186) by norm_num]
    at hy hn
  let degree := (t + 1) * k
  let K := (2 ^ (t + 1) * ((t + 1) * 2)) ^ k
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime
        ((GapSmoothLabelCover (Fin k → Fin (t + 1) → SelectedAlphabet × SelectedAlphabet)
          (Fin k → (Fin t → SelectedAlphabet × SelectedAlphabet) × SelectedAlphabet)
          ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / (28 * (t : ℝ) + 21)))
          (1 / ((t : ℝ) + 1)) ((128 ^ (2 * t)) ^ k)).restrict {g | g.WellFormed})
        (Graph.encoding (encRepeatedProjection
          (LabelCoverSmooth.encSmoothRight t (encProd encBool (encPi encBool)))))
        E (fun g => g.edges.length) p) :
      SolvesWithErrorInPowerExpTime
        ((GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).restrict {g | g.WellFormed})
        (Graph.encoding encConstraintTable) E (fun g => g.edges.length) ((degree : ℝ) * p) := by
    refine h.of_polyTime_promiseReduction hf ?_ ?_ (K := K)
      (b := (degree : ℝ)) ?_ degree.cast_nonneg hp.le
    · intro g hg
      refine ⟨?_, hwf g hg.2⟩
      -- The generic and specialized promises synthesize different decidable equality instances.
      convert @hy g hg.1
    · intro g hg
      refine ⟨?_, hwf g hg.2⟩
      convert @hn g hg.1
    · intro g
      rw [Real.rpow_natCast]
      have hcount : (f g).edges.length ≤ K * (g.edges.length + 1) ^ degree :=
        (hsize g).trans_eq (by
          rw [show degree = (t + 1) * k from rfl, pow_mul (g.edges.length + 1) (t + 1) k]
          simp only [K, mul_pow, mul_assoc, mul_comm])
      have hcast : ((f g).edges.length : ℝ) ≤ (K : ℝ) * (g.edges.length + 1) ^ degree := by
        exact_mod_cast hcount
      have hunit : 1 ≤ ((g.edges.length : ℝ) + 1) ^ degree :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) g.edges.length])
      linarith
  have hdegree : 0 < (degree : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) hk)
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_amplified_power_lower_bounds (mul_pos hdegree hp) hp'
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
