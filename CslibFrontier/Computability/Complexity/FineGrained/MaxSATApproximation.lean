/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.GapETH
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.PolyTime

/-!
# Search approximation for fixed-width Max-SAT

The score reads each variable's bit at its first occurrence position in the full literal list,
with missing bits read as false. A rational threshold for the fraction of falsified clauses
separates scores from successful approximation outputs on yes-inputs from scores of every output
on no-inputs. Testing this threshold uses one search call and a polynomial-time score computation.
Empty formulas are accepted directly.

## Main definitions

* `Cslib.Complexity.ApproximatesMaxSATInPowerExpTime`: fixed-width approximation search.
* `Cslib.Complexity.ApproximatesMaxSATOnInPowerExpTime`: approximation search on a specified
  domain of formulas.
* `Cslib.Complexity.ApproximatesMaxSATOnInPowerExpTimeWithMeasure`: approximation search with
  a specified input measure in the exponent.

## Main results

* `Cslib.Complexity.ApproximatesMaxSATInPowerExpTime.solves_gap`: solve a gap with completeness
  `c` and soundness `s` when `s < c / r` for approximation factor `r`.
* `Cslib.Complexity.ApproximatesMaxSATOnInPowerExpTimeWithMeasure.one_le_factor`: a successful
  approximation must have factor at least one when the domain includes a nonempty satisfiable CNF.
* `Cslib.Complexity.ApproximatesMaxSATOnInPowerExpTimeWithMeasure.solves_gapThreeSAT`: the
  width-three case with perfect completeness.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- On formulas in `D`, return an assignment whose satisfied-clause count
multiplied by `r` is at least the optimum, with failure probability at most `ε`.
`SAT.assignment` reads the bit at each variable's first occurrence position in the full literal
list, with missing bits interpreted as false.
The running time is exponential in the `p`-th power of `μ`, with a polynomial factor in the
encoded input length. -/
@[expose] def ApproximatesMaxSATOnInPowerExpTimeWithMeasure (D : Set (CNF ℕ))
    (μ : CNF ℕ → ℕ) (r ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime D
    (fun φ w => (φ.length : ℝ) * (1 - φ.unsatVal) ≤
      r * (φ.length - φ.countUnsat (SAT.assignment φ w) : ℕ))
    encCNF encBits ε μ p

/-- Approximate Max-SAT on `D`, with the clause count as the exponent measure. -/
@[expose] def ApproximatesMaxSATOnInPowerExpTime (D : Set (CNF ℕ)) (r ε p : ℝ) : Prop :=
  ApproximatesMaxSATOnInPowerExpTimeWithMeasure D List.length r ε p

/-- Approximate Max-SAT on all formulas of width at most `k`. -/
@[expose] def ApproximatesMaxSATInPowerExpTime (k : ℕ) (r ε p : ℝ) : Prop :=
  ApproximatesMaxSATOnInPowerExpTime {φ | ∀ c ∈ φ, c.length ≤ k} r ε p

/-- On a nonempty satisfiable formula the optimum is its positive clause count. If some seed
must succeed on that formula, the approximation factor is at least one at any time bound. -/
theorem ApproximatesMaxSATOnInPowerExpTimeWithMeasure.one_le_factor
    {D : Set (CNF ℕ)} {μ : CNF ℕ → ℕ} {r ε p : ℝ} {φ : CNF ℕ}
    (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r ε p)
    (hφ : φ ∈ D) (hsat : φ.Satisfiable) (hne : φ ≠ []) (hε : ε < 1) : 1 ≤ r := by
  classical
  by_contra! hlt
  have hzero : φ.unsatVal = 0 := (CNF.unsatVal_eq_zero_iff φ).mpr hsat
  have hlen : 0 < (φ.length : ℝ) := by exact_mod_cast List.length_pos_iff_ne_nil.mpr hne
  have hfail (w : List Bool) : ¬ (φ.length : ℝ) * (1 - φ.unsatVal) ≤
      r * (φ.length - φ.countUnsat (SAT.assignment φ w) : ℕ) := by
    let score : ℕ := φ.length - φ.countUnsat (SAT.assignment φ w)
    have hscore : (score : ℝ) ≤ φ.length := by exact_mod_cast Nat.sub_le _ _
    have hbound : r * (score : ℝ) < φ.length := calc
      _ ≤ max r 0 * (score : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max r 0 * φ.length := mul_le_mul_of_nonneg_left hscore (le_max_right _ _)
      _ < 1 * φ.length := mul_lt_mul_of_pos_right (max_lt hlt zero_lt_one) hlen
      _ = φ.length := one_mul _
    simpa only [score, hzero, sub_zero, mul_one] using hbound.not_ge
  obtain ⟨_, _, ℓ, V, _, _, _, _, _, _, _, _, herr⟩ := h
  have hbad := herr φ hφ
  rw [acceptCount_congr (W := fun _ => true) (fun w => decide_eq_true (hfail (V (φ, w)))) (ℓ φ),
    acceptCount_true, Nat.cast_pow, Nat.cast_ofNat] at hbad
  exact (not_le.mpr (mul_lt_of_lt_one_left (by positivity) hε)) hbad

private def passesCutoff (num den : ℕ) (x : CNF ℕ × List Bool) : Bool :=
  x.1.isEmpty || decide (den * x.1.countUnsat (SAT.assignment x.1 x.2) < num * x.1.length)

private theorem computableInPolyTime_passesCutoff (num den : ℕ) :
    ComputableInPolyTime (passesCutoff num den) (encProd encCNF encBits) encBool := by
  polytime [passesCutoff, CNF.countUnsat]

private example : passesCutoff 1 2 ([], []) = true ∧
    passesCutoff 1 2 ([[]], []) = false := by decide

private example : passesCutoff 1 2 ([[(42, true)]], [true]) = true ∧
    passesCutoff 1 2 ([[(42, true)]], [false]) = false := by decide

/-- Score an approximate assignment to decide a promise whose yes-inputs belong to the
search domain. The test uses the score bound on no-inputs for every assignment. -/
theorem ApproximatesMaxSATOnInPowerExpTimeWithMeasure.solves_gap_of_score_bounds
    {Q : PromiseProblem (CNF ℕ)} {D : Set (CNF ℕ)} {μ : CNF ℕ → ℕ}
    {r c s p : ℝ} {E : ErrorModel}
    (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r E.yesErr p)
    (hr : 0 < r) (hs : s < 1) (hgap : s < c / r)
    (hy : ∀ φ ∈ Q.yes, φ ∈ D ∧ φ.unsatVal ≤ 1 - c)
    (hn : ∀ φ ∈ Q.no, 1 - s ≤ φ.unsatVal) :
    SolvesWithErrorInPowerExpTime Q encCNF E μ p := by
  obtain ⟨num, den, hden, hlow, hhigh⟩ :=
    exists_nat_div_nat_btwn (sub_pos.mpr hs) (show 1 - c / r < 1 - s by linarith)
  have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have habove := (lt_div_iff₀ hden_pos).mp hlow
  have hbelow := (div_lt_iff₀ hden_pos).mp hhigh
  refine SearchesWithErrorInPowerExpTime.solvesWithError h (fun φ hφ => (hy φ hφ).1)
    (computableInPolyTime_passesCutoff num den) ?_ ?_
  · intro φ hφ w hgood
    by_cases hempty : φ = []
    · simp [hempty, passesCutoff]
    have hm : 0 < (φ.length : ℝ) := by exact_mod_cast List.length_pos_iff_ne_nil.mpr hempty
    rw [Nat.cast_sub (φ.countUnsat_le_length _)] at hgood
    have hc : c ≤ 1 - φ.unsatVal := by linarith [(hy φ hφ).2]
    have hscore : (φ.length : ℝ) * c / r ≤
        φ.length - φ.countUnsat (SAT.assignment φ w) :=
      (div_le_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hc hm.le).trans
        (by simpa only [mul_comm] using hgood))
    have hcount : (φ.countUnsat (SAT.assignment φ w) : ℝ) ≤ (1 - c / r) * φ.length := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_comm c]
      linarith
    have hcut : (den : ℝ) * φ.countUnsat (SAT.assignment φ w) < num * (φ.length : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcount hden_pos.le, mul_lt_mul_of_pos_right habove hm]
    have hcut_nat : den * φ.countUnsat (SAT.assignment φ w) < num * φ.length := by
      exact_mod_cast hcut
    simp [passesCutoff, hcut_nat]
  · intro φ hφ w
    have hg := hn φ hφ
    have hm : 0 < φ.length := CNF.length_pos_of_unsatVal_pos ((sub_pos.mpr hs).trans_le hg)
    have hcount := (le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < φ.length)).mp
      (hg.trans (φ.unsatVal_le (SAT.assignment φ w)))
    have hcut : (num : ℝ) * φ.length ≤ den * (φ.countUnsat (SAT.assignment φ w) : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcount hden_pos.le,
        mul_lt_mul_of_pos_right hbelow (Nat.cast_pos.mpr hm : (0 : ℝ) < φ.length)]
    have hcut_nat : num * φ.length ≤ den * φ.countUnsat (SAT.assignment φ w) := by
      exact_mod_cast hcut
    simp [passesCutoff, List.ne_nil_of_length_pos hm, Nat.not_lt.mpr hcut_nat]

/-- When soundness is below completeness divided by `r`, a single approximation call solves
the gap problem. On no-instances the score test rejects every returned assignment. -/
theorem ApproximatesMaxSATInPowerExpTime.solves_gap {P : GapKSATSpec} {r p : ℝ} {E : ErrorModel}
    (h : ApproximatesMaxSATInPowerExpTime P.width r E.yesErr p)
    (hgap : P.soundness < P.completeness / r) :
    SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E List.length p := by
  have hr : 0 < r := by
    by_contra! hle
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos P.completeness_pos.le hle))
      (P.soundness_nonneg.trans_lt hgap)
  exact ApproximatesMaxSATOnInPowerExpTimeWithMeasure.solves_gap_of_score_bounds h hr
    (P.soundness_lt_completeness.trans_le P.completeness_le_one)
    hgap (fun _ hφ => mem_yes_GapKSAT.mp hφ) (fun _ hφ => (mem_no_GapKSAT.mp hφ).2)

/-- Max-3SAT search approximation specializes fixed-width Max-SAT to width three. -/
abbrev ApproximatesMaxThreeSATInPowerExpTime := ApproximatesMaxSATInPowerExpTime 3

/-- The perfect-completeness score test works whenever `s < 1 / r`. -/
theorem ApproximatesMaxSATOnInPowerExpTimeWithMeasure.solves_gapThreeSAT {r s p : ℝ}
    {E : ErrorModel} {μ : CNF ℕ → ℕ}
    (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure {φ | ∀ c ∈ φ, c.length ≤ 3} μ r E.yesErr p)
    (hr : 1 ≤ r) (hgap : s < 1 / r) :
    SolvesWithErrorInPowerExpTime (GapThreeSAT s) encCNF E μ p := by
  have hs : s < 1 := hgap.trans_le ((div_le_iff₀ (zero_lt_one.trans_le hr)).mpr (by simpa using hr))
  refine ApproximatesMaxSATOnInPowerExpTimeWithMeasure.solves_gap_of_score_bounds h
    (zero_lt_one.trans_le hr) hs hgap (fun φ hφ => ?_)
    (fun _ hφ => ((mem_no_GapThreeSAT hs).mp hφ).2)
  obtain ⟨hwidth, hsat⟩ := yes_GapThreeSAT (s := s) ▸ hφ
  exact ⟨hwidth, by simp [(CNF.unsatVal_eq_zero_iff φ).mpr hsat]⟩

end Cslib.Complexity
