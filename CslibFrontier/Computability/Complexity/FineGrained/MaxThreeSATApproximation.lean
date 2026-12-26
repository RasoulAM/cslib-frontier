/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.PolyTime

/-!
# Search approximation lower bounds for Max-3SAT

An approximation algorithm returns assignment bits using the same first-occurrence encoding as SAT.
Its score is the number of clauses satisfied by that assignment, counted with multiplicity.
On a satisfiable formula an `r`-approximation must produce a score of at least `m / r`. On a
gap no-instance every assignment has score at most `s * m`. When `s < 1 / r`, a rational
threshold separates the two cases and its test takes polynomial time. Empty formulas are accepted
directly. This gives the search consequence of Corollary 5.1 and its randomized extension in
Theorem 7.1(b) of [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH].

## Main definitions

* `Cslib.Complexity.ApproximatesMaxThreeSATInPowerExpTime`: time and success bounds for
  returning an approximate assignment.

## Main results

* `Cslib.Complexity.ApproximatesMaxThreeSATInPowerExpTime.solves_gap`: test the score to
  solve the gap decision problem using a single call to a search algorithm.
* `Cslib.Complexity.maxThreeSAT_approximation_power_lower_bounds`: conditional lower bounds
  on deterministic and bounded-error approximation.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*, Corollary 5.1 and Theorem 7.1(b)]
  [MITHardnessGroup2026SH]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- On formulas of width at most three, return an assignment whose satisfied-clause count
multiplied by `r` is at least the optimum, with failure probability at most `ε`.
The output uses `SAT.assignment`, with missing bits interpreted as false.
The running time is exponential in the `p`-th power of the clause count, with a polynomial
factor in the encoded input length. -/
@[expose] def ApproximatesMaxThreeSATInPowerExpTime (r ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime {φ : CNF ℕ | ∀ c ∈ φ, c.length ≤ 3}
    (fun φ w => (φ.length : ℝ) * (1 - φ.unsatVal) ≤
      r * (φ.length - φ.countUnsat (SAT.assignment φ w) : ℕ))
    encCNF encBits ε List.length p

private def passesCutoff (num den : ℕ) (x : CNF ℕ × List Bool) : Bool :=
  x.1.isEmpty || decide (den * x.1.countUnsat (SAT.assignment x.1 x.2) < num * x.1.length)

private theorem computableInPolyTime_passesCutoff (num den : ℕ) :
    ComputableInPolyTime (passesCutoff num den) (encProd encCNF encBits) encBool := by
  polytime [passesCutoff, CNF.countUnsat]

private example : passesCutoff 1 2 ([], []) = true ∧
    passesCutoff 1 2 ([[]], []) = false := by decide

private example : passesCutoff 1 2 ([[(42, true)]], [true]) = true ∧
    passesCutoff 1 2 ([[(42, true)]], [false]) = false := by decide

/-- When `s < 1 / r`, a single approximation call solves the perfect-completeness gap
problem. On no-instances the score test rejects every returned assignment. -/
theorem ApproximatesMaxThreeSATInPowerExpTime.solves_gap {r s p : ℝ} {E : ErrorModel}
    (h : ApproximatesMaxThreeSATInPowerExpTime r E.yesErr p)
    (hr : 1 ≤ r) (hgap : s < 1 / r) :
    SolvesWithErrorInPowerExpTime (GapThreeSAT s) encCNF E List.length p := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hs : s < 1 := hgap.trans_le ((div_le_iff₀ hr_pos).mpr (by simpa using hr))
  obtain ⟨num, den, hden, hlow, hhigh⟩ :=
    exists_nat_div_nat_btwn (sub_pos.mpr hs) (show 1 - 1 / r < 1 - s by linarith)
  have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have habove := (lt_div_iff₀ hden_pos).mp hlow
  have hbelow := (div_lt_iff₀ hden_pos).mp hhigh
  refine SearchesWithErrorInPowerExpTime.solvesWithError h
    (fun φ hφ => (yes_GapThreeSAT (s := s) ▸ hφ).1)
    (computableInPolyTime_passesCutoff num den) ?_ ?_
  · intro φ hφ w hgood
    have hsat : φ.Satisfiable := (yes_GapThreeSAT (s := s) ▸ hφ).2
    by_cases hempty : φ = []
    · simp [hempty, passesCutoff]
    have hm : 0 < (φ.length : ℝ) := by exact_mod_cast List.length_pos_iff_ne_nil.mpr hempty
    rw [(CNF.unsatVal_eq_zero_iff φ).mpr hsat, sub_zero, mul_one,
      Nat.cast_sub (φ.countUnsat_le_length _)] at hgood
    have hscore : (φ.length : ℝ) / r ≤ φ.length - φ.countUnsat (SAT.assignment φ w) :=
      (div_le_iff₀ hr_pos).mpr (by simpa only [mul_comm] using hgood)
    have hcount : (φ.countUnsat (SAT.assignment φ w) : ℝ) ≤ (1 - 1 / r) * φ.length := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
      linarith
    have hcut : (den : ℝ) * φ.countUnsat (SAT.assignment φ w) < num * (φ.length : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcount hden_pos.le, mul_lt_mul_of_pos_right habove hm]
    have hcut_nat : den * φ.countUnsat (SAT.assignment φ w) < num * φ.length := by
      exact_mod_cast hcut
    simp [passesCutoff, hcut_nat]
  · intro φ hφ w
    have hg := ((mem_no_GapThreeSAT hs).mp hφ).2
    have hm : 0 < φ.length := CNF.length_pos_of_unsatVal_pos ((sub_pos.mpr hs).trans_le hg)
    have hcount := (le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < φ.length)).mp
      (hg.trans (φ.unsatVal_le (SAT.assignment φ w)))
    have hcut : (num : ℝ) * φ.length ≤ den * (φ.countUnsat (SAT.assignment φ w) : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcount hden_pos.le,
        mul_lt_mul_of_pos_right hbelow (Nat.cast_pos.mpr hm : (0 : ℝ) < φ.length)]
    have hcut_nat : num * φ.length ≤ den * φ.countUnsat (SAT.assignment φ w) := by
      exact_mod_cast hcut
    simp [passesCutoff, List.ne_nil_of_length_pos hm, Nat.not_lt.mpr hcut_nat]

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
