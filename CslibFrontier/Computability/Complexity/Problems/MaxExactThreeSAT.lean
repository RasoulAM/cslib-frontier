/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal

/-!
# Gap Max-E3SAT with three distinct variables per clause

The yes and no branches compare the maximum satisfied clause fraction with the completeness
and soundness thresholds. Both branches require three distinct variables in each clause.

## Main definitions

* `Cslib.Complexity.GapMaxExactThreeSAT`: the distinct-variable promise with arbitrary
  completeness and soundness thresholds.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL

/-- The gap problem of **MAX-E3SAT with completeness `c` and soundness `s`**, on formulas with
three distinct variables per clause (`CNF.IsExactThreeDistinct`). Unlike
`Cslib.Complexity.GapExactThreeSAT s` (which fixes completeness `1` and permits repeated literals),
this problem allows imperfect completeness `c < 1` and matches the distinct-variable model of
`Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx` and `[Hastad2001]` Theorem 6.1. -/
@[expose] noncomputable def GapMaxExactThreeSAT (c s : ℝ) : PromiseProblem (CNF ℕ) :=
  (PromiseProblem.gapMax (fun φ => 1 - φ.unsatVal) (fun _ => c) (fun _ => s)).restrict
    {φ | φ.IsExactThreeDistinct}

/-- Yes-instances of `GapMaxExactThreeSAT c s`. -/
theorem mem_yes_GapMaxExactThreeSAT {c s : ℝ} {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT c s).yes ↔ φ.IsExactThreeDistinct ∧ c ≤ 1 - φ.unsatVal := by
  simp only [GapMaxExactThreeSAT, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

/-- At perfect completeness, yes-instances are exactly the satisfiable E3-CNF formulas with
three distinct variables per clause. -/
theorem mem_yes_GapMaxExactThreeSAT_one {s : ℝ} {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT 1 s).yes ↔ φ.IsExactThreeDistinct ∧ φ.Satisfiable := by
  rw [mem_yes_GapMaxExactThreeSAT, ← CNF.unsatVal_eq_zero_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => le_antisymm (by linarith) φ.unsatVal_nonneg, fun h => by linarith⟩

/-- No-instances of `GapMaxExactThreeSAT c s` for `s < c`. -/
theorem mem_no_GapMaxExactThreeSAT {c s : ℝ} (hsc : s < c) {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT c s).no ↔ φ.IsExactThreeDistinct ∧ 1 - φ.unsatVal ≤ s := by
  simp only [GapMaxExactThreeSAT, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

end Cslib.Complexity
