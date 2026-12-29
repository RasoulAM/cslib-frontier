/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.PCP.Encoded.ThreeSAT

/-!
# Edge-count lower bounds for gap 2-CSP over eight labels

The compact formula graph has three edges per 3-CNF clause. It preserves satisfiability, and
every labelling violates at least one edge for each clause falsified by its induced assignment.
The fraction of violated constraints is therefore at least one third of the source gap.

## Main results

* `Cslib.Complexity.gapTwoCSP_eightLabels_power_lower_bounds` gives edge-count lower bounds
  for well-formed constraint graphs over eight labels under SH and randomized SH.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP.Encoded Turing.MultiTapeTM

/-- At soundness `s` from `1 - 1 / (9 * 2 ^ 77)` up to (but excluding) one, SH rules out
deterministic gap 2-CSP solvers over eight labels, and randomized SH rules out bounded-error
solvers. The promise is restricted to well-formed encodings. The time bounds are exponential in
any positive power below one of the edge count, with polynomial overhead in the input length. -/
theorem gapTwoCSP_eightLabels_power_lower_bounds {s p : ℝ}
    (hs : 1 - 1 / (9 * 2 ^ 77) ≤ s) (hs' : s < 1) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded (fun g => g.edges.length) p) := by
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 3)
    (Graph.isPolyTime_ofCompactCNF (ComputableInPolyTime.id' (encIn := encCNF))) ?_ ?_ ?_ hp hp'
  · intro φ hφ
    have hyes := yes_GapThreeSAT ▸ hφ
    exact ⟨mem_yes_GapTwoCSP.2 ((Graph.satisfiable_ofCompactCNF_iff φ hyes.1).2 hyes.2),
      Graph.wellFormed_ofCompactCNF φ⟩
  · intro φ hφ
    have hno := (mem_no_GapThreeSAT (by norm_num)).1 hφ
    have hgap := Graph.le_unsatVal_ofCompactCNF φ ((CNF.le_unsatVal_iff φ).1 hno.2)
    refine ⟨(mem_no_GapTwoCSP hs').2 ?_, Graph.wellFormed_ofCompactCNF φ⟩
    linarith
  · intro φ
    rw [Graph.length_edges_ofCompactCNF]
    omega

end Cslib.Complexity
