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
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PolyTime

/-!
# Equation- and variable-count lower bounds for Max-E3LIN-2

Håstad's Long Code reduction uses repeated Label Cover at low soundness and large alphabet
size. For fixed alphabets the number of output equations is linear in the number of listed
projection edges, so the reduction preserves the exponent power from Label Cover. Every equation
on the target promise has three variables, giving the same powers for the distinct-variable count.

## Main results

* `Cslib.Complexity.exists_gapExactThreeLin_power_lower_bounds` gives SH and randomized SH
  equation-count lower bounds at completeness `1 - δ` and soundness `1/2 + ε`.
* `Cslib.Complexity.exists_gapExactThreeLin_numVars_power_lower_bounds` gives the bounds in
  the number of distinct occurring variables.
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

private def widthThreeGuard (F : CSP Bool ℕ) : CSP Bool ℕ :=
  if F.all (fun e => decide (e.scope.length ≤ 3)) then F else []

private theorem computableInPolyTime_widthThreeGuard :
    ComputableInPolyTime widthThreeGuard (encCSP encBool encNat) (encCSP encBool encNat) := by
  polytime [widthThreeGuard]

private theorem widthThreeGuard_eq_self {F : CSP Bool ℕ} (hF : ∀ e ∈ F, e.scope.length ≤ 3) :
    widthThreeGuard F = F :=
  ite_eq_left (List.all_eq_true.mpr fun e he => decide_eq_true (hF e he))

private theorem numVars_widthThreeGuard_le (F : CSP Bool ℕ) :
    (widthThreeGuard F).numVars ≤ 3 * F.length := by
  unfold widthThreeGuard
  split_ifs with hw
  · rw [Nat.mul_comm]
    exact (List.toFinset_card_le F.vars).trans
      (List.length_flatMap_le (by simpa using hw))
  · simp [CSP.numVars, CSP.vars]

/-- For fixed `δ, ε > 0` with `1/2 + ε < 1 - δ`, the Max-E3LIN-2 lower bounds also hold
when the exponent measures distinct occurring variables. A positive `k` works for every
power `0 < p < 1/k`, with polynomial overhead in encoded input length. -/
theorem exists_gapExactThreeLin_numVars_power_lower_bounds {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 1 - δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let target := GapExactThreeLin (1 - δ) (1 / 2 + ε)
      let encoding := encCSP encBool encNat
      (SH → ¬SolvesWithErrorInPowerExpTime target encoding
        ErrorModel.deterministic CSP.numVars p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime target encoding ErrorModel.bounded CSP.numVars p) := by
  obtain ⟨k, hk, hlower⟩ := exists_gapExactThreeLin_power_lower_bounds hδ hε hgap
  let Q := GapExactThreeLin (1 - δ) (1 / 2 + ε)
  let encoding := encCSP encBool encNat
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hkp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime Q encoding E CSP.numVars p) :
      SolvesWithErrorInPowerExpTime Q encoding E List.length p := by
    refine h.of_polyTime_linear_promiseReduction computableInPolyTime_widthThreeGuard ?_ ?_
      (K := 3) (fun F => (numVars_widthThreeGuard_le F).trans (Nat.le_add_right _ 3)) hp.le
    · intro F hF
      have hwidth := (mem_yes_GapExactThreeLin.mp hF).1
      rwa [widthThreeGuard_eq_self fun e he => (hwidth e he).1.le]
    · intro F hF
      have hwidth := ((mem_no_GapExactThreeLin hgap).mp hF).1
      rwa [widthThreeGuard_eq_self fun e he => (hwidth e he).1.le]
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

end Cslib.Complexity
