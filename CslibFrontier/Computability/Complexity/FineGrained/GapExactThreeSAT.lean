/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SATWidthGuard

/-!
# Fixed-power lower bounds for gap exact-width 3SAT

Repeating literals in short clauses preserves the native Max-3SAT gap. The existing padding
reduction sends a formula containing an empty clause to a fixed contradiction and otherwise
preserves the clause count. On the exact-width promise, the width guard is the identity and its
total variable-count bound gives the second clock measure.

## Main results

* `Cslib.Complexity.gapExactThreeSAT_power_lower_bounds` and
  `Cslib.Complexity.gapExactThreeSAT_numVars_power_lower_bounds`: fixed-power bounds in the
  clause count and in the distinct-variable count, respectively.
* `Cslib.Complexity.gapExactThreeSAT_power_lower_bounds_of_polyTime_linear_reduction`:
  transfer the clause-count bound through a reduction with linear growth in the target measure.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- A polynomial-time reduction from the native exact-width gap with linear growth in the
target measure preserves the exponent power. -/
theorem gapExactThreeSAT_power_lower_bounds_of_polyTime_linear_reduction
    {β : Type} {enc : β ↪ List Bool} {Q : PromiseProblem β} {μ : β → ℕ} {f : CNF ℕ → β} {K : ℕ}
    (hf : ComputableInPolyTime f encCNF enc)
    (hy : Set.MapsTo f (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes Q.yes)
    (hn : Set.MapsTo f (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77))).no Q.no)
    (hlen : ∀ φ, μ (f φ) ≤ K * (φ.length + 1)) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.bounded μ p) := by
  obtain ⟨pad, hpad, hpy, hpn, hplen⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT
      (s := 1 - 1 / (3 * 2 ^ 77)) (by norm_num) (by norm_num)
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 3 * K)
    (hf.comp hpad) (hy.comp hpy) (hn.comp hpn) ?_ hp hp'
  intro φ
  calc
    μ (f (pad φ)) ≤ K * ((pad φ).length + 1) := hlen (pad φ)
    _ ≤ K * (3 * (φ.length + 1)) := Nat.mul_le_mul_left K (by
      have h := hplen φ
      omega)
    _ = 3 * K * (φ.length + 1) := by ac_rfl

/-- Under SH or randomized SH, there is no deterministic or bounded-error solver, respectively,
for the native gap on exact-width 3CNF at any positive clause-count power below one. Clauses
may repeat literals. -/
theorem gapExactThreeSAT_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.bounded List.length p) :=
  gapExactThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 1)
    ComputableInPolyTime.id' (fun _ h => h) (fun _ h => h) (fun _ => by simp) hp hp'

/-- The native exact-width gap also has lower bounds at every positive power below one in the
distinct-variable count, with polynomial overhead in the encoded input length. -/
theorem gapExactThreeSAT_numVars_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.deterministic CNF.numVars p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.bounded CNF.numVars p) := by
  refine gapExactThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 3)
    computableInPolyTime_widthGuard ?_ ?_
    (fun φ => (numVars_widthGuard_le φ).trans (Nat.mul_le_mul_left 3 (Nat.le_succ _))) hp hp'
  · intro φ hφ
    have hwidth := (yes_GapExactThreeSAT ▸ hφ).1
    rwa [widthGuard_eq_self fun c hc => (hwidth c hc).le]
  · intro φ hφ
    have hs : (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 := by norm_num
    have hwidth := ((mem_no_GapExactThreeSAT hs).mp hφ).1
    rwa [widthGuard_eq_self fun c hc => (hwidth c hc).le]

end Cslib.Complexity
