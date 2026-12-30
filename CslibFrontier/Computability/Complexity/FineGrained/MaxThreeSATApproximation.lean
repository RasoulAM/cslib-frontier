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
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness

/-!
# Search approximation lower bounds for Max-3SAT

An approximation algorithm returns assignment bits using the same first-occurrence encoding as SAT.
Its score is the number of clauses satisfied by that assignment, counted with multiplicity.
On a satisfiable formula an `r`-approximation must produce a score of at least `m / r`. On a
gap no-instance every assignment has score at most `s * m`. When `s < 1 / r`, a rational
threshold separates the two cases and its test takes polynomial time. Empty formulas are accepted
directly. This gives the search consequence of Corollary 5.1 and its randomized extension in
Theorem 7.1(b) of [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH].
The perfect-completeness Max-E3SAT gap gives the search bound above a retained fraction of
`7 / 8` on satisfiable exact 3-CNF, at a ratio-dependent range of exponent powers.

## Main results

* `Cslib.Complexity.maxThreeSAT_approximation_power_lower_bounds`: conditional lower bounds
  on deterministic and bounded-error approximation.
* `Cslib.Complexity.maxThreeSAT_approximation_numVars_power_lower_bounds`: the corresponding
  fixed-power bounds in the number of distinct occurring variables.
* `Cslib.Complexity.exists_maxExactThreeSAT_satisfiable_approximation_power_lower_bounds`:
  conditional lower bounds for assignment search on satisfiable distinct-variable exact 3-CNF.
* `Cslib.Complexity.exists_maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds`:
  the corresponding bounds in the number of distinct occurring variables.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*, Corollary 5.1 and Theorem 7.1(b)]
  [MITHardnessGroup2026SH]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private theorem maxThreeSAT_approximation_power_lower_bounds_of_gap {r p : ℝ} {μ : CNF ℕ → ℕ}
    (hr : 1 ≤ r) (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77)))
    (hDecision :
      let Q := GapThreeSAT (1 - 1 / (3 * 2 ^ 77))
      (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 3}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  have hs : (0 : ℝ) < 1 - 1 / (3 * 2 ^ 77) := by norm_num
  have hgap : (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 / r := by
    apply (lt_div_iff₀ (zero_lt_one.trans_le hr)).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hr'
  obtain ⟨hdet, hrand⟩ := hDecision
  exact ⟨fun hSH h => hdet hSH (h.solves_gapThreeSAT (E := ErrorModel.deterministic) hr hgap),
    fun hSH h => hrand hSH (h.solves_gapThreeSAT (E := ErrorModel.bounded) hr hgap)⟩

/-- Under SH there is no deterministic `r`-approximation for Max-3SAT at any positive
exponent power below one in the clause count. Under randomized SH the same bound holds
for success probability at least two thirds. This is the search consequence of
[MITHardnessGroup2026SH, Corollary 5.1 and Theorem 7.1(b)]. -/
theorem maxThreeSAT_approximation_power_lower_bounds {r p : ℝ} (hr : 1 ≤ r)
    (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxThreeSATInPowerExpTime r 0 p) ∧
    (rSH → ¬ApproximatesMaxThreeSATInPowerExpTime r (1 / 3) p) :=
  maxThreeSAT_approximation_power_lower_bounds_of_gap hr hr' (gapThreeSAT_power_lower_bounds hp hp')

/-- The fixed-power Max-3SAT search bounds also hold with the number of distinct occurring
variables as the clock measure. The search score counts satisfied clauses. -/
theorem maxThreeSAT_approximation_numVars_power_lower_bounds {r p : ℝ} (hr : 1 ≤ r)
    (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 3}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r (1 / 3) p) :=
  maxThreeSAT_approximation_power_lower_bounds_of_gap hr hr'
    (gapThreeSAT_numVars_power_lower_bounds hp hp')

private example (h : rSH) : ¬ApproximatesMaxThreeSATInPowerExpTime 1 (1 / 3) (1 / 2) :=
  (maxThreeSAT_approximation_power_lower_bounds (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 h

private theorem exists_satisfiable_approximation_bounds_of_gap {r : ℝ}
    (hr : 1 ≤ r) (hr' : r < 8 / 7)
    {μ : CNF ℕ → ℕ} (hDecision : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
        let Q := GapMaxExactThreeSAT 1 (7 / 8 + ε)
        (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
        (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hthreshold : (7 / 8 : ℝ) < 1 / r := (lt_div_iff₀ hr0).2 (by linarith)
  obtain ⟨ε, hε, hupper⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (sub_pos.mpr hthreshold))
  obtain ⟨hε1, hεr⟩ := lt_min_iff.mp hupper
  obtain ⟨d, hd, hlower⟩ := hDecision ε hε hε1
  refine ⟨d, hd, fun p hp hdp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hdp
  have solve {E : ErrorModel}
      (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure
        {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable} μ r E.yesErr p) :
      SolvesWithErrorInPowerExpTime (GapMaxExactThreeSAT 1 (7 / 8 + ε)) encCNF E μ p := by
    refine h.solves_gap_of_score_bounds (c := 1) (s := 7 / 8 + ε) hr0
      (by linarith) (by linarith) ?_ ?_
    · intro φ hφ
      have hy := mem_yes_GapMaxExactThreeSAT_one.mp hφ
      exact ⟨hy, by rw [(CNF.unsatVal_eq_zero_iff φ).mpr hy.2, sub_self]⟩
    · intro φ hφ
      linarith [(mem_no_GapMaxExactThreeSAT (by linarith)).mp hφ |>.2]
  exact ⟨fun hSH h => hdet hSH (solve h), fun hrSH h => hrand hrSH (solve h)⟩

/-- For each approximation factor `1 ≤ r < 8/7`, some positive integer `d` gives clause-count
power lower bounds for approximation search at every `0 < p < 1/d`. The assignment score
guarantee is required only on satisfiable formulas with exactly three distinct variables per
clause. SH rules out zero-error search and randomized SH rules out search with error at most
one third, with polynomial overhead in encoded input length. -/
theorem exists_maxExactThreeSAT_satisfiable_approximation_power_lower_bounds {r : ℝ}
    (hr : 1 ≤ r) (hr' : r < 8 / 7) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTime D r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTime D r (1 / 3) p) :=
  exists_satisfiable_approximation_bounds_of_gap hr hr'
    (fun _ => exists_gapMaxExactThreeSAT_one_power_lower_bounds)

/-- For each approximation factor `1 ≤ r < 8/7`, some positive integer `d` gives variable-count
power lower bounds for approximation search at every `0 < p < 1/d`. The score guarantee applies
on satisfiable exact 3-CNF with distinct variables per clause. The time measure counts distinct
occurring variables and allows polynomial overhead in encoded input length. SH rules out
zero-error search and randomized SH rules out search with error at most one third. -/
theorem exists_maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds {r : ℝ}
    (hr : 1 ≤ r) (hr' : r < 8 / 7) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r (1 / 3) p) :=
  exists_satisfiable_approximation_bounds_of_gap hr hr'
    (fun _ => exists_gapMaxExactThreeSAT_one_numVars_power_lower_bounds)

end Cslib.Complexity
