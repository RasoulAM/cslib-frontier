/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.MaxSATApproximation
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SATWidthGuard
import CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness
import CslibFrontier.Computability.PCP.Approximation.MaxTwoSAT

/-!
# Lower bounds for gap Max-2SAT

Padding to exact width three and then applying the ten-clause gadget of
[GareyJohnsonStockmeyer1976, Theorem 1.1] transfers the wrapped de Bruijn gap to width two with
linear clause growth. The completeness threshold becomes `7 / 10`, and the shortfall from that
threshold is one tenth of the original Max-3SAT gap.

Starting from Håstad's perfect-completeness Max-E3SAT gap gives soundness arbitrarily close to
`11 / 16`. This excludes approximation factors below `56 / 55` at positive exponent powers
below a bound depending on the chosen gap or factor.

## Main results

* `Cslib.Complexity.gapMaxTwoSAT_power_lower_bounds`: deterministic and bounded-error
  lower bounds for the resulting promise problem under the respective satisfiability hypotheses.
* `Cslib.Complexity.gapMaxTwoSAT_numVars_power_lower_bounds`: the corresponding fixed-power
  decision bounds in the number of distinct occurring variables.
* `Cslib.Complexity.maxTwoSAT_approximation_power_lower_bounds`: the bounds for algorithms
  returning approximate assignments.
* `Cslib.Complexity.maxTwoSAT_approximation_numVars_power_lower_bounds`: the corresponding
  fixed-power search bounds in the distinct-variable count.
* `Cslib.Complexity.exists_gapMaxTwoSAT_power_lower_bounds`: the lower bounds at soundness above
  `11 / 16`, with a gap-dependent exponent range.
* `Cslib.Complexity.exists_gapMaxTwoSAT_numVars_power_lower_bounds`: the corresponding decision
  bounds in the number of distinct occurring variables.
* `Cslib.Complexity.exists_maxTwoSAT_approximation_power_lower_bounds`: the corresponding search
  bounds below approximation factor `56 / 55`.
* `Cslib.Complexity.exists_maxTwoSAT_approximation_numVars_power_lower_bounds`: the corresponding
  search bounds in the number of distinct occurring variables.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The clause-count bounds for the wrapped de Bruijn Max-3SAT gap transfer to Max-2SAT and to
larger widths. A deterministic solver would contradict SH, and a bounded-error solver would
contradict randomized SH, for every power strictly between zero and one. -/
theorem gapMaxTwoSAT_power_lower_bounds {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : 7 / 10 - 1 / (30 * 2 ^ 77) ≤ P.soundness)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF ErrorModel.bounded List.length p) := by
  let s : ℝ := 1 - 1 / (3 * 2 ^ 77)
  have hs' : (6 + s) / 10 ≤ P.soundness := by
    calc
      (6 + s) / 10 = 7 / 10 - 1 / (30 * 2 ^ 77) := by norm_num [s]
      _ ≤ P.soundness := hs
  obtain ⟨f, hf, hfy, hfn, hlenf⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT (s := s)
      (by norm_num [s]) (by norm_num [s])
  obtain ⟨g, hg, hgy, hgn, hleng⟩ :=
    exists_linear_clause_reduction_GapExactThreeSAT_GapKSAT hw hc hs'
  have hsize (φ : CNF ℕ) :
      ((g (f φ)).length + 1 : ℝ) ≤ (↑(21 : ℕ) + 1 : ℝ) * (φ.length + 1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (show (g (f φ)).length + 1 ≤ (21 + 1) * (φ.length + 1) by
      have h₁ := hlenf φ
      have h₂ := hleng (f φ)
      omega)
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapKSAT P)
      encCNF E List.length p) :
      SolvesWithErrorInPowerExpTime (GapThreeSAT s) encCNF E List.length p := by
    simpa only [one_mul] using h.of_polyTime_promiseReduction (hg.comp hf)
      (hgy.comp hfy) (hgn.comp hfn) hsize zero_le_one hp.le
  obtain ⟨hdet, hrand⟩ := gapThreeSAT_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

/-- For completeness at most `7 / 10` and soundness above `11 / 16`, some positive `d` gives
Max-2SAT gap lower bounds for every clause-count power `0 < p < 1/d`. SH excludes deterministic
solvers and randomized SH excludes bounded-error seeded solvers. The same reduction works when
the target permits longer clauses. -/
theorem exists_gapMaxTwoSAT_power_lower_bounds {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : 11 / 16 < P.soundness) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
        ErrorModel.bounded List.length p) := by
  let ε : ℝ := 10 * (P.soundness - 11 / 16)
  have hε : 0 < ε := mul_pos (by norm_num) (sub_pos.mpr hs)
  have hε' : ε < 1 / 8 := by
    dsimp [ε]
    linarith [P.soundness_lt_completeness]
  let s : ℝ := 7 / 8 + ε
  have hs1 : s < 1 := by
    dsimp [s]
    linarith
  have hgadget : (6 + s) / 10 ≤ P.soundness := by
    dsimp [s, ε]
    linarith
  obtain ⟨d, hd, hlower⟩ := exists_gapMaxExactThreeSAT_one_power_lower_bounds hε hε'
  obtain ⟨f, hf, hy, hn, hsize⟩ := exists_linear_clause_reduction_GapExactThreeSAT_GapKSAT
    hw hc hgadget
  refine ⟨d, hd, fun p hp hdp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hdp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E List.length p) :
      SolvesWithErrorInPowerExpTime (GapMaxExactThreeSAT 1 s) encCNF E List.length p := by
    refine h.of_polyTime_linear_promiseReduction hf ?_ ?_ (K := 10)
      (fun φ => (hsize φ).trans (by omega)) hp.le
    · intro φ hφ
      obtain ⟨hwidth, hsat⟩ := mem_yes_GapMaxExactThreeSAT_one.mp hφ
      exact hy (yes_GapExactThreeSAT.symm ▸ ⟨fun c hc => (hwidth c hc).1, hsat⟩)
    · intro φ hφ
      obtain ⟨hwidth, hval⟩ := (mem_no_GapMaxExactThreeSAT hs1).mp hφ
      exact hn ((mem_no_GapExactThreeSAT hs1).mpr ⟨fun c hc => (hwidth c hc).1, by linarith⟩)
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

private theorem solves_widthTwo_gapKSAT_of_numVars {P : GapKSATSpec} {p : ℝ} {E : ErrorModel}
    (hw : 2 ≤ P.width) (hp : 0 ≤ p)
    (h : SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E CNF.numVars p) :
    SolvesWithErrorInPowerExpTime (GapKSAT { P with width := 2 }) encCNF E List.length p := by
  let P₂ : GapKSATSpec := { P with width := 2 }
  obtain ⟨hy, hn⟩ := GapKSAT_subset_of_le (P₁ := P₂) (P₂ := P) hw le_rfl le_rfl
  refine h.of_polyTime_linear_promiseReduction computableInPolyTime_widthGuard ?_ ?_
    (K := 3) (fun φ => (numVars_widthGuard_le φ).trans (Nat.le_add_right _ 3)) hp
  · intro φ hφ
    have hwidth := (mem_yes_GapKSAT.mp hφ).1
    rw [widthGuard_eq_self fun c hc => (hwidth c hc).trans (by decide : 2 ≤ 3)]
    exact hy hφ
  · intro φ hφ
    have hwidth := (mem_no_GapKSAT.mp hφ).1
    rw [widthGuard_eq_self fun c hc => (hwidth c hc).trans (by decide : 2 ≤ 3)]
    exact hn hφ

/-- For the native Max-2SAT gap at completeness `7 / 10` and soundness
`7 / 10 - 1 / (30 * 2 ^ 77)`, the deterministic and bounded-error lower bounds hold for every
positive power below one in the number of distinct occurring variables. The target permits
any width at least two, and either threshold can be relaxed while keeping a positive gap. -/
theorem gapMaxTwoSAT_numVars_power_lower_bounds {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : 7 / 10 - 1 / (30 * 2 ^ 77) ≤ P.soundness)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
      ErrorModel.deterministic CNF.numVars p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded CNF.numVars p) := by
  obtain ⟨hdet, hrand⟩ := gapMaxTwoSAT_power_lower_bounds (P := { P with width := 2 })
    le_rfl hc hs hp hp'
  exact ⟨fun hSH h => hdet hSH (solves_widthTwo_gapKSAT_of_numVars hw hp.le h),
    fun hrSH h => hrand hrSH (solves_widthTwo_gapKSAT_of_numVars hw hp.le h)⟩

/-- For completeness at most `7 / 10` and soundness above `11 / 16`, the Max-2SAT gap bounds
also hold in the number of distinct occurring variables. Some positive `d` works for every
power `0 < p < 1/d`. The promise may allow clauses longer than two literals. -/
theorem exists_gapMaxTwoSAT_numVars_power_lower_bounds {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : 11 / 16 < P.soundness) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
        ErrorModel.deterministic CNF.numVars p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
        ErrorModel.bounded CNF.numVars p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapMaxTwoSAT_power_lower_bounds (P := { P with width := 2 })
    le_rfl hc hs
  refine ⟨d, hd, fun p hp hdp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hdp
  exact ⟨fun hSH h => hdet hSH (solves_widthTwo_gapKSAT_of_numVars hw hp.le h),
    fun hrSH h => hrand hrSH (solves_widthTwo_gapKSAT_of_numVars hw hp.le h)⟩

private theorem unit_mem_widthTwo :
    [[(0, true)]] ∈ ({φ | ∀ c ∈ φ, c.length ≤ 2} : Set (CNF ℕ)) := by
  simp

private theorem not_approx_maxTwoSAT_of_factor_lt_one {r p : ℝ} {μ : CNF ℕ → ℕ}
    (hr : r < 1) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) :=
  ⟨fun _ h => hr.not_ge (h.one_le_factor unit_mem_widthTwo zero_lt_one),
    fun _ h => hr.not_ge (h.one_le_factor unit_mem_widthTwo (by norm_num))⟩

private theorem maxTwoSAT_approximation_bounds_of_gap {P : GapKSATSpec} {r p : ℝ}
    {μ : CNF ℕ → ℕ} (hw : P.width = 2) (hr : 0 < r) (hgap : P.soundness < P.completeness / r)
    (hDecision :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded μ p)) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  obtain ⟨hdet, hrand⟩ := hDecision
  have solve {E : ErrorModel}
      (h : ApproximatesMaxSATOnInPowerExpTimeWithMeasure
        {φ | ∀ c ∈ φ, c.length ≤ 2} μ r E.yesErr p) :
      SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF E μ p :=
    h.solves_gap_of_score_bounds hr P.soundness_lt_one hgap
      (fun _ hφ => by simpa only [Set.mem_ofPred_eq, hw] using mem_yes_GapKSAT.mp hφ)
      (fun _ hφ => (mem_no_GapKSAT.mp hφ).2)
  exact ⟨fun hSH h => hdet hSH (solve h), fun hrSH h => hrand hrSH (solve h)⟩

private theorem maxTwoSAT_fixed_power_approximation_bounds {r p : ℝ} {μ : CNF ℕ → ℕ}
    (hr' : r < (7 / 10) / (7 / 10 - 1 / (30 * 2 ^ 77)))
    (hDecision : ∀ {P : GapKSATSpec}, 2 ≤ P.width → P.completeness ≤ 7 / 10 →
      7 / 10 - 1 / (30 * 2 ^ 77) ≤ P.soundness →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded μ p)) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  by_cases hr : r < 1
  · exact not_approx_maxTwoSAT_of_factor_lt_one hr
  have hr0 : 0 < r := zero_lt_one.trans_le (le_of_not_gt hr)
  let P : GapKSATSpec := ⟨2, 7 / 10, 7 / 10 - 1 / (30 * 2 ^ 77),
    by norm_num, by norm_num, by norm_num⟩
  have hs : 0 < P.soundness := by norm_num [P]
  have hgap : P.soundness < P.completeness / r := by
    apply (lt_div_iff₀ hr0).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hr'
  exact maxTwoSAT_approximation_bounds_of_gap (P := P) rfl hr0 hgap
    (hDecision le_rfl le_rfl le_rfl)

/-- For factor `r` strictly below the ratio of the completeness and soundness thresholds,
SH rules out deterministic Max-2SAT approximation at every positive exponent power below one
in the clause count. Randomized SH gives the same bound for success probability two thirds. -/
theorem maxTwoSAT_approximation_power_lower_bounds {r p : ℝ}
    (hr' : r < (7 / 10) / (7 / 10 - 1 / (30 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxSATInPowerExpTime 2 r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATInPowerExpTime 2 r (1 / 3) p) :=
  maxTwoSAT_fixed_power_approximation_bounds hr'
    (fun hw hc hs => gapMaxTwoSAT_power_lower_bounds hw hc hs hp hp')

/-- The native Max-2SAT search lower bounds also hold at every positive power below one in
the distinct-variable count. The approximation guarantee counts satisfied clauses. -/
theorem maxTwoSAT_approximation_numVars_power_lower_bounds {r p : ℝ}
    (hr' : r < (7 / 10) / (7 / 10 - 1 / (30 * 2 ^ 77))) (hp : 0 < p) (hp' : p < 1) :
    let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
    (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r 0 p) ∧
    (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r (1 / 3) p) :=
  maxTwoSAT_fixed_power_approximation_bounds hr'
    (fun hw hc hs => gapMaxTwoSAT_numVars_power_lower_bounds hw hc hs hp hp')

private theorem exists_maxTwoSAT_approximation_power_lower_bounds_of_gap {r : ℝ}
    {μ : CNF ℕ → ℕ} (hr' : r < 56 / 55)
    (hDecision : ∀ {P : GapKSATSpec}, 2 ≤ P.width → P.completeness ≤ 7 / 10 →
      11 / 16 < P.soundness → ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
        (SH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF
          ErrorModel.deterministic μ p) ∧
        (rSH → ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded μ p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D μ r (1 / 3) p) := by
  by_cases hr : r < 1
  · exact ⟨1, Nat.one_pos, fun _ _ _ => not_approx_maxTwoSAT_of_factor_lt_one hr⟩
  have hr0 : 0 < r := zero_lt_one.trans_le (le_of_not_gt hr)
  have hrat : (11 / 16 : ℝ) < (7 / 10) / r := (lt_div_iff₀ hr0).mpr (by linarith)
  obtain ⟨s, hs, hupper⟩ := exists_between (lt_min (by norm_num : (11 / 16 : ℝ) < 7 / 10) hrat)
  obtain ⟨hsc, hgap⟩ := lt_min_iff.mp hupper
  let P : GapKSATSpec := ⟨2, 7 / 10, s, by linarith, hsc, by norm_num⟩
  obtain ⟨d, hd, hlower⟩ := hDecision (P := P) le_rfl le_rfl hs
  exact ⟨d, hd, fun p hp hdp =>
    maxTwoSAT_approximation_bounds_of_gap rfl hr0 hgap (hlower p hp hdp)⟩

/-- For every factor below `56 / 55`, there is a positive `d` such that SH excludes zero-error
Max-2SAT approximation and randomized SH excludes error at most one third at every clause-count
power `0 < p < 1/d`. The clock allows polynomial overhead in the encoded formula length. -/
theorem exists_maxTwoSAT_approximation_power_lower_bounds {r : ℝ} (hr' : r < 56 / 55) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesMaxSATInPowerExpTime 2 r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATInPowerExpTime 2 r (1 / 3) p) :=
  exists_maxTwoSAT_approximation_power_lower_bounds_of_gap hr'
    exists_gapMaxTwoSAT_power_lower_bounds

/-- The Max-2SAT search bounds below approximation factor `56 / 55` also hold when the clock
measures distinct occurring variables. Some positive `d` works at every power `0 < p < 1/d`. -/
theorem exists_maxTwoSAT_approximation_numVars_power_lower_bounds {r : ℝ} (hr' : r < 56 / 55) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set (CNF ℕ) := {φ | ∀ c ∈ φ, c.length ≤ 2}
      (SH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r 0 p) ∧
      (rSH → ¬ApproximatesMaxSATOnInPowerExpTimeWithMeasure D CNF.numVars r (1 / 3) p) :=
  exists_maxTwoSAT_approximation_power_lower_bounds_of_gap hr'
    exists_gapMaxTwoSAT_numVars_power_lower_bounds

private example (h : rSH) : ¬ApproximatesMaxSATInPowerExpTime 2 1 (1 / 3) (1 / 2) :=
  (maxTwoSAT_approximation_power_lower_bounds (by norm_num) (by norm_num) (by norm_num)).2 h

private example (h : rSH) :
    let P : GapKSATSpec := ⟨2, 7 / 10, 7 / 10 - 1 / (30 * 2 ^ 77),
      by norm_num, by norm_num, by norm_num⟩
    ¬SolvesWithErrorInPowerExpTime (GapKSAT P) encCNF ErrorModel.bounded List.length (1 / 2) := by
  intro P
  exact (gapMaxTwoSAT_power_lower_bounds (P := P) le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)).2 h

end Cslib.Complexity
