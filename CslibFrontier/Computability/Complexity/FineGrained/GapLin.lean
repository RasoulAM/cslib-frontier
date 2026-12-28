/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.GapLin
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis

/-!
# Equation-count lower bounds for GapLin

Padding to width three and applying the seven-equation gadget transfers the native Max-3SAT
gap to systems of Boolean linear equations. The equation count grows linearly on every input,
including the empty formula and formulas with empty clauses.

## Main results

* `Cslib.Complexity.gapLin_power_lower_bounds`: deterministic and bounded-error lower bounds
  in the equation count under SH and randomized SH, respectively.
-/

public section

namespace Cslib.Complexity

/-- For completeness `4 / 7` and soundness `4 / 7 * (1 - 1 / (6 * 2 ^ 77))`, SH excludes
deterministic GapLin solvers and randomized SH excludes bounded-error solvers at every positive
exponent power below one in the number of equations, with polynomial encoding overhead. -/
theorem gapLin_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapLin (4 / 7) (4 / 7 * (1 - 1 / (6 * 2 ^ 77))))
      XORSAT.encoding ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapLin (4 / 7) (4 / 7 * (1 - 1 / (6 * 2 ^ 77))))
      XORSAT.encoding ErrorModel.bounded List.length p) := by
  let s : ℝ := 1 - 1 / (3 * 2 ^ 77)
  obtain ⟨f, hf, hfy, hfn, hlen⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT (s := s)
      (by norm_num [s]) (by norm_num [s])
  obtain ⟨hgy, hgn⟩ := GapLin.mapsTo_reduce (s₀ := s)
    (s := 4 / 7 * (1 - 1 / (6 * 2 ^ 77))) (by norm_num [s]) (by norm_num)
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 14)
    (GapLin.computableInPolyTime_reduce.comp hf) (hgy.comp hfy) (hgn.comp hfn) ?_ hp hp'
  intro φ
  rw [Function.comp_apply, GapLin.length_reduce]
  have h := hlen φ
  omega

end Cslib.Complexity
