/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.MaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSmoothLabelCover
import CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness

/-!
# Clause-count lower bounds for perfect-completeness Max-E3SAT

Apply Håstad's perfect-completeness reduction to smooth, large-image Label Cover with the
required constant parameters. For fixed alphabets and noise scales, each edge contributes
at most a constant number of clauses. Thus the reduction preserves the exponent power.

## Main results

* `Cslib.Complexity.exists_gapMaxExactThreeSAT_one_power_lower_bounds` gives SH and randomized SH
  lower bounds at every soundness threshold strictly between `7/8` and `1`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- For each `ε ∈ (0, 1/8)`, there is a positive integer `d` such that SH and randomized SH
give lower bounds for distinguishing satisfiable exact 3-CNF formulas from formulas of value at
most `7/8 + ε`, with three distinct variables per clause in both branches. SH rules out
deterministic solvers and randomized SH rules out bounded-error seeded solvers for clause-count
powers `0 < p` and `d * p < 1`. The time bound includes polynomial overhead in the encoded
formula length. -/
theorem exists_gapMaxExactThreeSAT_one_power_lower_bounds {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapMaxExactThreeSAT 1 (7 / 8 + ε)) encCNF
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapMaxExactThreeSAT 1 (7 / 8 + ε)) encCNF
        ErrorModel.bounded List.length p) := by
  obtain ⟨η, ζ, minImg, hη0, hη1, hζ, hred⟩ :=
    exists_GapSmoothLabelCover_GapMaxExactThreeSAT_one_reduction hε hε1
  obtain ⟨t, k, hk, hlower⟩ := exists_gapSmoothLabelCover_power_lower_bounds hη0 hη1 hζ minImg
  let β := Fin k → Fin (t + 1) → SelectedAlphabet × SelectedAlphabet
  let γ := Fin k → (Fin t → SelectedAlphabet × SelectedAlphabet) × SelectedAlphabet
  let encG : γ ↪ List Bool := encPi (LabelCoverSmooth.encSmoothRight t
    (encProd encBool (encPi encBool)))
  obtain ⟨f, K, hf, hy, hn, hsize⟩ := hred (β := β) encG
  refine ⟨(t + 1) * k, Nat.mul_pos (Nat.succ_pos _) hk, fun p hp hdp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hdp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime (GapMaxExactThreeSAT 1 (7 / 8 + ε)) encCNF
        E List.length p) :
      SolvesWithErrorInPowerExpTime
        ((GapSmoothLabelCover β γ η ζ minImg).restrict {g | g.WellFormed})
        (Graph.encoding (encPi encG)) E (fun g => g.edges.length) p :=
    h.of_polyTime_linear_promiseReduction hf (fun g hg => hy hg.1) (fun g hg => hn hg.1)
      (K := K) hsize hp.le
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
