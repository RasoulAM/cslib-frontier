/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.MaxSATApproximation
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis

/-!
# Search approximation lower bounds for Max-3SAT

An approximation algorithm returns assignment bits using the same first-occurrence encoding as SAT.
Its score is the number of clauses satisfied by that assignment, counted with multiplicity.
On a satisfiable formula an `r`-approximation must produce a score of at least `m / r`. On a
gap no-instance every assignment has score at most `s * m`. When `s < 1 / r`, a rational
threshold separates the two cases and its test takes polynomial time. Empty formulas are accepted
directly. This gives the search consequence of Corollary 5.1 and its randomized extension in
Theorem 7.1(b) of [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH].

## Main results

* `Cslib.Complexity.maxThreeSAT_approximation_power_lower_bounds`: conditional lower bounds
  on deterministic and bounded-error approximation.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*, Corollary 5.1 and Theorem 7.1(b)]
  [MITHardnessGroup2026SH]
-/

public section

namespace Cslib.Complexity

/-- Under SH there is no deterministic `r`-approximation for Max-3SAT at any positive
exponent power below one in the clause count. Under randomized SH the same bound holds
for success probability at least two thirds. This is the search consequence of
[MITHardnessGroup2026SH, Corollary 5.1 and Theorem 7.1(b)]. -/
theorem maxThreeSAT_approximation_power_lower_bounds {r p : ℝ} (hr : 1 ≤ r)
    (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxThreeSATInPowerExpTime r 0 p) ∧
    (rSH → ¬ApproximatesMaxThreeSATInPowerExpTime r (1 / 3) p) := by
  have hs : (0 : ℝ) < 1 - 1 / (3 * 2 ^ 77) := by norm_num
  have hgap : (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 / r := by
    apply (lt_div_iff₀ (zero_lt_one.trans_le hr)).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hr'
  obtain ⟨hdet, hrand⟩ := gapThreeSAT_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hr hgap),
    fun hSH h => hrand hSH (h.solves_gap (E := ErrorModel.bounded) hr hgap)⟩

private example (h : rSH) : ¬ApproximatesMaxThreeSATInPowerExpTime 1 (1 / 3) (1 / 2) :=
  (maxThreeSAT_approximation_power_lower_bounds (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 h

end Cslib.Complexity
