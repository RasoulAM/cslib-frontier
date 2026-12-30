/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.MaxSATApproximation
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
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
When clauses may repeat literals, the native exact-width gap gives search bounds at every
positive power below one, for ratios below the inverse of its soundness threshold.
For both exact-width domains, a nonempty satisfiable instance already rules out factors below
one at any runtime.

## Main results

* `Cslib.Complexity.maxThreeSAT_approximation_power_lower_bounds`: conditional lower bounds
  on deterministic and bounded-error approximation.
* `Cslib.Complexity.maxThreeSAT_approximation_numVars_power_lower_bounds`: the corresponding
  fixed-power bounds in the number of distinct occurring variables.
* `Cslib.Complexity.maxExactThreeSAT_satisfiable_approximation_power_lower_bounds` and
  `Cslib.Complexity.maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds`:
  fixed-power bounds on satisfiable exact-width formulas allowing repeated literals.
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

private theorem native_soundness_lt_inv_factor {r : ℝ}
    (hr : 1 ≤ r) (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) :
    (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 / r := by
  have hs : (0 : ℝ) < 1 - 1 / (3 * 2 ^ 77) := by norm_num
  apply (lt_div_iff₀ (zero_lt_one.trans_le hr)).mpr
  rw [mul_comm]
  exact (lt_div_iff₀ hs).mp hr'

private theorem maxThreeSAT_approximation_power_lower_bounds_of_gap {r p : ℝ} {μ : CNF ℕ → ℕ}
    (hr : 1 ≤ r) (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77)))
    (hDecision :
      let Q := GapThreeSAT (1 - 1 / (3 * 2 ^ 77))
      (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 3}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  have hgap := native_soundness_lt_inv_factor hr hr'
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

private theorem approximation_power_lower_bounds_of_satisfiable_gap
    {Q : PromiseProblem (CNF ℕ)} {D : Set (CNF ℕ)} {μ : CNF ℕ → ℕ} {r s p : ℝ}
    (hr : 0 < r) (hs : s < 1) (hgap : s < 1 / r)
    (hy : ∀ φ ∈ Q.yes, φ ∈ D ∧ φ.Satisfiable) (hn : ∀ φ ∈ Q.no, 1 - s ≤ φ.unsatVal)
    (hDecision : (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  have solve {E : ErrorModel}
      (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r E.yesErr p) :
      SolvesWithErrorInPowerExpTime Q encCNF E μ p := by
    refine h.solves_gap_of_score_bounds (c := 1) hr hs hgap (fun φ hφ => ?_) hn
    obtain ⟨hD, hsat⟩ := hy φ hφ
    exact ⟨hD, by rw [(CNF.unsatVal_eq_zero_iff φ).mpr hsat, sub_self]⟩
  exact ⟨fun hSH h => hDecision.1 hSH (solve h), fun hrSH h => hDecision.2 hrSH (solve h)⟩

private def exactThreeFactorWitness : CNF ℕ := [[(0, true), (1, true), (2, true)]]

private theorem exactThreeFactorWitness_satisfiable : exactThreeFactorWitness.Satisfiable :=
  ⟨fun _ => true, rfl⟩

private theorem not_approx_of_factor_lt_one {D : Set (CNF ℕ)} {μ : CNF ℕ → ℕ} {r p : ℝ}
    (hD : exactThreeFactorWitness ∈ D) (hr : r < 1) :
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  have hne : exactThreeFactorWitness ≠ [] := by simp [exactThreeFactorWitness]
  have hsat := exactThreeFactorWitness_satisfiable
  exact ⟨fun _ h => hr.not_ge (h.one_le_factor hD hsat hne zero_lt_one),
    fun _ h => hr.not_ge (h.one_le_factor hD hsat hne (by norm_num))⟩

private theorem maxExactThreeSAT_approximation_power_lower_bounds_of_gap
    {μ : CNF ℕ → ℕ} {r p : ℝ} (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77)))
    (hDecision :
      let Q := GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77))
      (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure ExactThreeSAT μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure ExactThreeSAT μ r (1 / 3) p) := by
  by_cases hsmall : r < 1
  · exact not_approx_of_factor_lt_one
      ⟨by simp [exactThreeFactorWitness], exactThreeFactorWitness_satisfiable⟩ hsmall
  have hr := le_of_not_gt hsmall
  have hs : (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 := by norm_num
  refine approximation_power_lower_bounds_of_satisfiable_gap (zero_lt_one.trans_le hr)
    hs (native_soundness_lt_inv_factor hr hr') ?_
    (fun _ hφ => ((mem_no_GapExactThreeSAT hs).mp hφ).2) hDecision
  intro φ hφ
  rw [yes_GapExactThreeSAT] at hφ
  exact ⟨hφ, hφ.2⟩

/-- On satisfiable formulas with exactly three literal occurrences per clause, the native
exact-width gap rules out approximation search at each positive power below one in the clause
count, for the stated range of approximation factors. Clauses may repeat literals. -/
theorem maxExactThreeSAT_satisfiable_approximation_power_lower_bounds {r p : ℝ}
    (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxSATOnInPowerExpTime ExactThreeSAT r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTime ExactThreeSAT r (1 / 3) p) :=
  maxExactThreeSAT_approximation_power_lower_bounds_of_gap hr'
    (gapExactThreeSAT_power_lower_bounds hp hp')

/-- The native exact-width search bound on satisfiable formulas allowing repeated literals
also holds at every positive power below one in the number of distinct occurring variables. -/
theorem maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds {r p : ℝ}
    (hr' : r < 1 / (1 - 1 / (3 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure ExactThreeSAT CNF.numVars r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure ExactThreeSAT CNF.numVars r (1 / 3) p) :=
  maxExactThreeSAT_approximation_power_lower_bounds_of_gap hr'
    (gapExactThreeSAT_numVars_power_lower_bounds hp hp')

private theorem exists_satisfiable_approximation_bounds_of_gap {r : ℝ}
    (hr' : r < 8 / 7)
    {μ : CNF ℕ → ℕ} (hDecision : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
        let Q := GapMaxExactThreeSAT 1 (7 / 8 + ε)
        (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic μ p) ∧
        (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded μ p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  by_cases hsmall : r < 1
  · exact ⟨1, Nat.one_pos, fun _ _ _ => not_approx_of_factor_lt_one
      ⟨by decide, exactThreeFactorWitness_satisfiable⟩ hsmall⟩
  have hr0 : 0 < r := zero_lt_one.trans_le (le_of_not_gt hsmall)
  have hthreshold : (7 / 8 : ℝ) < 1 / r := (lt_div_iff₀ hr0).2 (by linarith)
  obtain ⟨ε, hε, hupper⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (sub_pos.mpr hthreshold))
  obtain ⟨hε1, hεr⟩ := lt_min_iff.mp hupper
  obtain ⟨d, hd, hlower⟩ := hDecision ε hε hε1
  refine ⟨d, hd, fun p hp hdp => ?_⟩
  refine approximation_power_lower_bounds_of_satisfiable_gap (s := 7 / 8 + ε) hr0
    (by linarith) (by linarith) ?_ ?_ (hlower p hp hdp)
  · intro φ hφ
    have hy := mem_yes_GapMaxExactThreeSAT_one.mp hφ
    exact ⟨hy, hy.2⟩
  · intro φ hφ
    linarith [(mem_no_GapMaxExactThreeSAT (by linarith)).mp hφ |>.2]

/-- For each approximation factor `r < 8/7`, some positive integer `d` gives clause-count
power lower bounds for approximation search at every `0 < p < 1/d`. The assignment score
guarantee is required only on satisfiable formulas with exactly three distinct variables per
clause. SH rules out zero-error search and randomized SH rules out search with error at most
one third, with polynomial overhead in encoded input length. -/
theorem exists_maxExactThreeSAT_satisfiable_approximation_power_lower_bounds {r : ℝ}
    (hr' : r < 8 / 7) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTime D r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTime D r (1 / 3) p) :=
  exists_satisfiable_approximation_bounds_of_gap hr'
    (fun _ => exists_gapMaxExactThreeSAT_one_power_lower_bounds)

/-- For each approximation factor `r < 8/7`, some positive integer `d` gives variable-count
power lower bounds for approximation search at every `0 < p < 1/d`. The score guarantee applies
on satisfiable exact 3-CNF with distinct variables per clause. The time measure counts distinct
occurring variables and allows polynomial overhead in encoded input length. SH rules out
zero-error search and randomized SH rules out search with error at most one third. -/
theorem exists_maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds {r : ℝ}
    (hr' : r < 8 / 7) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | φ.IsExactThreeDistinct ∧ φ.Satisfiable}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r (1 / 3) p) :=
  exists_satisfiable_approximation_bounds_of_gap hr'
    (fun _ => exists_gapMaxExactThreeSAT_one_numVars_power_lower_bounds)

end Cslib.Complexity
