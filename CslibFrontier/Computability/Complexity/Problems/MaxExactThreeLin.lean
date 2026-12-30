/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.CSP.UnsatVal

/-!
# Gap Max-E3LIN-2 with three distinct variables per equation

The promise compares the maximum satisfied fraction of Boolean parity equations with given
completeness and soundness thresholds. Each equation uses exactly three distinct variables.

## Main definitions

* `Cslib.Complexity.GapExactThreeLin`: the distinct-variable Max-E3LIN-2 promise.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL

/-- The gap problem of **MAX-E3LIN-2** (`[Hastad2001]`, Definition 2.5): parity equations over
three distinct variables (`CSP Bool ℕ` under `CSP.paritySem`), separating systems of value
`1 - unsatVal ≥ c` from those of value `≤ s` (with `s < c`). -/
@[expose] noncomputable def GapExactThreeLin (c s : ℝ) : PromiseProblem (CSP Bool ℕ) :=
  (PromiseProblem.gapMax (fun F => 1 - F.unsatVal CSP.paritySem) (fun _ => c) (fun _ => s)).restrict
    {F | ∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup}

/-- Yes-instances of `GapExactThreeLin c s`: distinct 3-variable parity systems of value at least
`c`. -/
theorem mem_yes_GapExactThreeLin {c s : ℝ} {F : CSP Bool ℕ} :
    F ∈ (GapExactThreeLin c s).yes ↔
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧ c ≤ 1 - F.unsatVal CSP.paritySem := by
  simp only [GapExactThreeLin, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

/-- No-instances of `GapExactThreeLin c s` for `s < c`: distinct 3-variable parity systems of value
at most `s`. -/
theorem mem_no_GapExactThreeLin {c s : ℝ} (hsc : s < c) {F : CSP Bool ℕ} :
    F ∈ (GapExactThreeLin c s).no ↔
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧ 1 - F.unsatVal CSP.paritySem ≤ s := by
  simp only [GapExactThreeLin, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

end Cslib.Complexity
