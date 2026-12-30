/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.MaxExactThreeLin
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Complexity.FineGrained.GapLabelCoverRepeated
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness

/-!
# Equation-count lower bounds for Max-E3LIN-2

Håstad's Long Code reduction uses repeated Label Cover at low soundness and large alphabet
size. For fixed alphabets the number of output equations is linear in the number of listed
projection edges, so the reduction preserves the exponent power from Label Cover.

## Main results

* `Cslib.Complexity.exists_gapExactThreeLin_power_lower_bounds` gives SH and randomized SH
  lower bounds at completeness `1 - δ` and soundness `1/2 + ε`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For fixed `δ, ε > 0` with `1/2 + ε < 1 - δ`, some positive repetition count `k` gives
lower bounds for distinguishing Max-E3LIN-2 systems of value at least `1 - δ` from those of
value at most `1/2 + ε`. Each equation uses three distinct variables. At equation-count powers
`0 < p` and `k * p < 1`, SH rules out deterministic solvers and randomized SH rules out
bounded-error seeded solvers, allowing polynomial overhead in encoded input length. -/
theorem exists_gapExactThreeLin_power_lower_bounds {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 1 - δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let target := GapExactThreeLin (1 - δ) (1 / 2 + ε)
      let encoding := encCSP encBool encNat
      (SH → ¬SolvesWithErrorInPowerExpTime target encoding
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime target encoding ErrorModel.bounded List.length p) := by
  obtain ⟨k, hk, f, K, hf, hy, hn, hsize⟩ :=
    exists_GapLabelCover_GapExactThreeLin_reduction hδ hε hgap
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := gapLabelCover_repeated_power_lower_bounds hk hp hkp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime (GapExactThreeLin (1 - δ) (1 / 2 + ε))
        (encCSP encBool encNat) E List.length p) :
      SolvesWithErrorInPowerExpTime
        ((GapLabelCover (Fin k → SelectedAlphabet × SelectedAlphabet) (Fin k → SelectedAlphabet)
          1 ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / 21))).restrict {g | g.WellFormed})
        (Graph.encoding (encRepeatedProjection (encProd encBool (encPi encBool))))
        E (fun g => g.edges.length) p :=
    h.of_polyTime_linear_promiseReduction hf (fun g hg => hy hg.1) (fun g hg => hn hg.1)
      (K := K) hsize hp.le
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
