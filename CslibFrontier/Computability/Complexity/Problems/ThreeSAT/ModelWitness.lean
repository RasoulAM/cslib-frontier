/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Problems.SAT.DistinctVerifier
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-!
# Canonical 3SAT model words

## Main results

* `ThreeSAT.modelWitness` gives one bit per occurring variable in first-occurrence order.
* `ThreeSAT.searchDomain_modelWitness` identifies the domain with the existing 3SAT language.

## References

The canonical words and their use in compiler witness transport are library constructions.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL

/-- A satisfying assignment for a width-at-most-three CNF, in first-occurrence variable order
with exactly one bit per occurring variable. -/
@[expose] def ThreeSAT.modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  (φ.all fun c => decide (c.length ≤ 3)) = true ∧
    w.length = φ.distinctVars.length ∧ SAT.distinctVerifier (φ, w) = true

/-- Canonical ordinary witnesses give exactly the existing 3SAT language. -/
theorem ThreeSAT.searchDomain_modelWitness : searchDomain modelWitness = ThreeSAT := by
  ext φ
  rw [mem_searchDomain]
  constructor
  · rintro ⟨w, hw, _, he⟩
    exact ⟨by simpa only [List.all_eq_true, decide_eq_true_eq] using hw,
      SAT.readAssignment φ.distinctVars w, he⟩
  · rintro ⟨hw, σ, hσ⟩
    refine ⟨φ.distinctVars.map σ, ?_, by simp, ?_⟩
    · simpa only [List.all_eq_true, decide_eq_true_eq] using hw
    · exact (CNF.eval_congr fun _ hv =>
        SAT.readAssignment_map σ (CNF.mem_distinctVars.mpr hv)).trans hσ

end Cslib.Complexity
