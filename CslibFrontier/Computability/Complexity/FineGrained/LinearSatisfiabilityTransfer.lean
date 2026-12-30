/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis

/-!
# Paired linear transfers from the Satisfiability Hypothesis

A polynomial-time reduction from width-three SAT whose target size is at most `K * m + K`
for `m` clauses preserves the power in the exponent when pulling a solver back to SAT.
The same reduction can therefore give a deterministic and a bounded-error lower bound,
under `SH` and `rSH` respectively.

## Main results

* `Cslib.Complexity.power_lower_bounds_of_linear_reduction`: both transfers from a single
  reduction witness.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-- For `0 < p < 1`, the same width-three SAT reduction rules out deterministic deciders
under `SH` and bounded-error solvers under `rSH`. Supplying the reduction once keeps its
encoding, size measure, correctness proof, and affine size bound the same in both transfers. -/
theorem power_lower_bounds_of_linear_reduction
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → (φ ∈ SAT ↔ f φ ∈ B)) {K : ℕ}
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * φ.length + K) :
    (SH → ¬DecidableInPowerExpTime B enc μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet B) enc ErrorModel.bounded μ p) :=
  ⟨fun h => h.not_decidableInPowerExpTime_of_linear_reduction hp hp₁ hf hmem hsize,
    fun h => h.not_solvesWithErrorInPowerExpTime_of_linear_reduction hp hp₁ hf hmem hsize⟩

end Cslib.Complexity
