/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Assignment
public import CslibFrontier.Computability.PCP.Approximation.GapLin
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeLin
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.PolyTime

/-!
# Equation- and variable-count lower bounds for GapLin

Padding to width three and applying the seven-equation gadget transfers the native Max-3SAT
gap to systems of Boolean linear equations. The equation count grows linearly on every input,
including the empty formula and formulas with empty clauses. Each equation lists at most
three variable occurrences.

Håstad's Max-E3LIN-2 gap transfers to the same encoding with arbitrary completeness near one
and soundness near one half. Scoring a returned assignment against a rational cutoff transfers
both bounds to search. The width-three promise also bounds the number of distinct labels
linearly in the number of equations, giving lower bounds with a variable-count clock.

## Main definitions

* `Cslib.Complexity.ApproximatesMaxLinInPowerExpTime`: the bound for returning an approximate
  assignment using the compressed label order, with the equation count as the clock parameter.
* `Cslib.Complexity.ApproximatesMaxLinInPowerExpTimeWithMeasure`: the same search bound with
  a specified clock parameter.

## Main results

* `Cslib.Complexity.gapLin_widthThree_power_lower_bounds` and
  `Cslib.Complexity.gapLin_widthThree_numVars_power_lower_bounds`: the width-three bounds in the
  equation count and the distinct variable count, respectively.
* `Cslib.Complexity.gapLin_power_lower_bounds`: deterministic and bounded-error lower bounds
  in the equation count under SH and randomized SH, respectively.
* `Cslib.Complexity.maxLin_approximation_power_lower_bounds`: the corresponding search bounds.
* `Cslib.Complexity.maxLin_widthThree_approximation_power_lower_bounds` and
  `Cslib.Complexity.maxLin_widthThree_approximation_numVars_power_lower_bounds`: the search
  bounds for width-three inputs with the two respective clock measures.
* `Cslib.Complexity.exists_gapLin_widthThree_power_lower_bounds`: the width-three decision bound
  at completeness `1 - δ` and soundness `1/2 + ε`, with a gap-dependent exponent range.
* `Cslib.Complexity.exists_gapLin_widthThree_numVars_power_lower_bounds`: the corresponding
  decision bound in the number of distinct occurring variables.
* `Cslib.Complexity.exists_maxLin_widthThree_approximation_power_lower_bounds`: the width-three
  search bound above retained fraction `1/2`, with a ratio-dependent exponent range.
* `Cslib.Complexity.exists_maxLin_widthThree_approximation_numVars_power_lower_bounds`: the
  corresponding search bound in the number of distinct occurring variables.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The GapLin lower bounds hold even when every equation lists at most three variable
occurrences. The clock measures the equation count with polynomial encoding overhead. -/
theorem gapLin_widthThree_power_lower_bounds {s p : ℝ}
    (hs : 4 / 7 * (1 - 1 / (3 * 2 ^ 77)) < s) (hsL : s ≤ 4 / 7)
    (hp : 0 < p) (hp' : p < 1) :
    let Q := (GapLin (4 / 7) s).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
    (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.bounded List.length p) := by
  let s₀ : ℝ := 1 - 1 / (3 * 2 ^ 77)
  obtain ⟨f, hf, hfy, hfn, hlen⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT (s := s₀)
      (by norm_num [s₀]) (by norm_num [s₀])
  obtain ⟨hgy, hgn⟩ := GapLin.mapsTo_reduce (s₀ := s₀) hs hsL
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 14)
    (GapLin.computableInPolyTime_reduce.comp hf) ?_ ?_ ?_ hp hp'
  · exact fun φ hφ => ⟨hgy (hfy hφ), fun _ he => GapLin.width_reduce (f φ) he⟩
  · exact fun φ hφ => ⟨hgn (hfn hφ), fun _ he => GapLin.width_reduce (f φ) he⟩
  · intro φ
    rw [Function.comp_apply, GapLin.length_reduce]
    have h := hlen φ
    omega

/-- For completeness `4 / 7` and any soundness above `(4 / 7) * (1 - 1 / (3 * 2 ^ 77))`
and at most `4 / 7`, SH excludes deterministic GapLin solvers and randomized SH excludes
bounded-error solvers at every positive exponent power below one in the equation count. The
time bound allows polynomial encoding overhead. -/
theorem gapLin_power_lower_bounds {s p : ℝ}
    (hs : 4 / 7 * (1 - 1 / (3 * 2 ^ 77)) < s) (hsL : s ≤ 4 / 7)
    (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapLin (4 / 7) s)
      XORSAT.encoding ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapLin (4 / 7) s)
      XORSAT.encoding ErrorModel.bounded List.length p) := by
  let Q := (GapLin (4 / 7) s).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
  have restrict {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime (GapLin (4 / 7) s) XORSAT.encoding E List.length p) :
      SolvesWithErrorInPowerExpTime Q XORSAT.encoding E List.length p :=
    h.of_polyTime_linear_promiseReduction (r := id) ComputableInPolyTime.id'
      (fun _ hx => hx.1) (fun _ hx => hx.1) (K := 1) (fun _ => by simp) hp.le
  obtain ⟨hdet, hrand⟩ := gapLin_widthThree_power_lower_bounds hs hsL hp hp'
  exact ⟨fun hSH h => hdet hSH (restrict h), fun hSH h => hrand hSH (restrict h)⟩

/-- For fixed positive `δ` and `ε` with `1/2 + ε < 1 - δ`, a single positive repetition count
`k` gives the width-three `GapLin` lower bound at completeness `1 - δ` and soundness
`1/2 + ε` for all equation-count powers `0 < p < 1/k`. -/
theorem exists_gapLin_widthThree_power_lower_bounds {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 1 - δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let Q := (GapLin (1 - δ) (1 / 2 + ε)).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
      (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding
        ErrorModel.bounded List.length p) := by
  have hsmall : 1 / 2 + ε / 2 < 1 - δ := by linarith
  obtain ⟨k, hk, hlower⟩ := exists_gapExactThreeLin_power_lower_bounds hδ (half_pos hε) hsmall
  obtain ⟨hy, hn⟩ := toGapLin_mapsTo (s := 1 / 2 + ε / 2) (by linarith) (by linarith) hgap.le
  let Q := (GapLin (1 - δ) (1 / 2 + ε)).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hkp
  have pullback {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime Q XORSAT.encoding E List.length p) :
      SolvesWithErrorInPowerExpTime (GapExactThreeLin (1 - δ) (1 / 2 + ε / 2))
        (encCSP encBool encNat) E List.length p := by
    refine h.of_polyTime_linear_promiseReduction computableInPolyTime_toGapLin ?_ ?_
      (K := 1) (fun F => by simpa only [one_mul] using length_toGapLin_le F) hp.le
    · intro F hF
      exact ⟨hy hF, width_toGapLin fun e he => ((mem_yes_GapExactThreeLin.mp hF).1 e he).1⟩
    · intro F hF
      exact ⟨hn hF, width_toGapLin fun e he =>
        (((mem_no_GapExactThreeLin hsmall).mp hF).1 e he).1⟩
  exact ⟨fun hSH h => hdet hSH (pullback h), fun hrSH h => hrand hrSH (pullback h)⟩

private def widthThreeGuard (F : XORSAT.System) : XORSAT.System :=
  if F.all (fun e => decide (e.vars.length ≤ 3)) then F else []

private theorem computableInPolyTime_widthThreeGuard :
    ComputableInPolyTime widthThreeGuard XORSAT.encoding XORSAT.encoding := by
  polytime [widthThreeGuard, XORSAT.encoding]

private theorem widthThreeGuard_eq_self {F : XORSAT.System} (hF : ∀ e ∈ F, e.vars.length ≤ 3) :
    widthThreeGuard F = F :=
  ite_eq_left (List.all_eq_true.mpr fun e he => decide_eq_true (hF e he))

private theorem length_labels_widthThreeGuard_le (F : XORSAT.System) :
    (XORSAT.labels (widthThreeGuard F)).length ≤ 3 * F.length := by
  unfold widthThreeGuard
  split_ifs with hw
  · rw [Nat.mul_comm]
    exact (XORSAT.length_labels_le F).trans (List.length_flatMap_le (by simpa using hw))
  · simp [XORSAT.labels]

private theorem solves_gapLin_widthThree_of_numVars {L s p : ℝ} {E : ErrorModel} (hp : 0 ≤ p) :
    let Q := (GapLin L s).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
    SolvesWithErrorInPowerExpTime Q XORSAT.encoding E (fun F => (XORSAT.labels F).length) p →
    SolvesWithErrorInPowerExpTime Q XORSAT.encoding E List.length p := by
  intro Q h
  refine h.of_polyTime_linear_promiseReduction computableInPolyTime_widthThreeGuard ?_ ?_
    (K := 3) (fun F => (length_labels_widthThreeGuard_le F).trans (Nat.le_add_right _ 3)) hp
  · intro F hF
    rw [widthThreeGuard_eq_self hF.2]
    exact hF
  · intro F hF
    rw [widthThreeGuard_eq_self hF.2]
    exact hF

/-- For width-three systems, the GapLin bound at completeness `4 / 7` and admissible
soundness `s` holds for every `0 < p < 1` in the number of distinct occurring variables. -/
theorem gapLin_widthThree_numVars_power_lower_bounds {s p : ℝ}
    (hs : 4 / 7 * (1 - 1 / (3 * 2 ^ 77)) < s) (hsL : s ≤ 4 / 7)
    (hp : 0 < p) (hp' : p < 1) :
    let Q := (GapLin (4 / 7) s).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
    let μ := fun F => (XORSAT.labels F).length
    (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.bounded μ p) := by
  obtain ⟨hdet, hrand⟩ := gapLin_widthThree_power_lower_bounds hs hsL hp hp'
  exact ⟨fun hSH h => hdet hSH (solves_gapLin_widthThree_of_numVars hp.le h),
    fun hrSH h => hrand hrSH (solves_gapLin_widthThree_of_numVars hp.le h)⟩

/-- The width-three decision bound at completeness `1 - δ` and soundness `1/2 + ε`
also holds when the exponent measures distinct occurring variables. Each fixed positive
separated gap gives a positive `k` that works for every `0 < p < 1/k`. -/
theorem exists_gapLin_widthThree_numVars_power_lower_bounds {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 1 - δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let Q := (GapLin (1 - δ) (1 / 2 + ε)).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
      (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding
        ErrorModel.deterministic (fun F => (XORSAT.labels F).length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding
        ErrorModel.bounded (fun F => (XORSAT.labels F).length) p) := by
  obtain ⟨k, hk, hlower⟩ := exists_gapLin_widthThree_power_lower_bounds hδ hε hgap
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hkp
  exact ⟨fun hSH h => hdet hSH (solves_gapLin_widthThree_of_numVars hp.le h),
    fun hrSH h => hrand hrSH (solves_gapLin_widthThree_of_numVars hp.le h)⟩

/-- On systems in `D`, return an assignment satisfying at least fraction `ρ` of the maximum
equation count. Output bits follow the compressed variable labels. The exponent measures `μ`,
and the clock includes seed preparation and polynomial overhead in the encoded input length. -/
@[expose] def ApproximatesMaxLinInPowerExpTimeWithMeasure (D : Set XORSAT.System)
    (μ : XORSAT.System → ℕ) (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime D
    (fun F w => ∀ a : ℕ → Bool, ρ * F.countSat a ≤ F.countSat (XORSAT.assignment F w))
    XORSAT.encoding encBits ε μ p

/-- Return a `ρ`-approximate assignment on systems in `D`, with the number of equations as
the clock parameter. -/
@[expose] def ApproximatesMaxLinInPowerExpTime (ρ ε p : ℝ)
    (D : Set XORSAT.System := Set.univ) : Prop :=
  ApproximatesMaxLinInPowerExpTimeWithMeasure D List.length ρ ε p

private theorem ApproximatesMaxLinInPowerExpTimeWithMeasure.solves_gap {L s ρ p : ℝ}
    {E : ErrorModel} {D S : Set XORSAT.System} {μ : XORSAT.System → ℕ} (hSD : S ⊆ D)
    (hL : 0 < L) (hs : 0 ≤ s) (hgap : s < ρ * L)
    (h : ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime ((GapLin L s).restrict S) XORSAT.encoding E μ p := by
  obtain ⟨num, den, hden, hlow, hhigh⟩ := exists_nat_div_nat_btwn (hs.trans_lt hgap) hgap
  have hρ : 0 ≤ ρ := by
    by_contra! hρ
    exact (mul_nonpos_of_nonpos_of_nonneg hρ.le hL.le).not_gt (hs.trans_lt hgap)
  let test (x : XORSAT.System × List Bool) :=
    decide (num * x.1.length < den * x.1.countSat (XORSAT.assignment x.1 x.2))
  have htest : ComputableInPolyTime test (encProd XORSAT.encoding encBits) encBool := by
    have := XORSAT.computableInPolyTime_countSat_assignment
    have hlen := ComputableInPolyTime.length_list_binary'
      (enc := encAffineEquation encNat) (ComputableInPolyTime.fst XORSAT.encoding encBits)
    unfold test
    fun_prop
  have hscore (F : XORSAT.System) (w : List Bool) :
      num * F.length < den * F.countSat (XORSAT.assignment F w) ↔
        (num : ℝ) / den * F.length < F.countSat (XORSAT.assignment F w) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hden), ← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [mul_comm (den : ℝ)]
  refine SearchesWithErrorInPowerExpTime.solvesWithError h (fun _ hF => hSD hF.2) htest ?_ ?_
  · intro F hF w hw
    obtain ⟨a, ha⟩ := mem_yes_GapLin.1 hF.1
    have hlen : 0 < (F.length : ℝ) := by
      apply (Nat.cast_nonneg _).lt_of_ne
      intro hz
      exact hL.not_ge (by simpa only [← hz, div_zero] using ha)
    exact decide_eq_true ((hscore F w).2 (calc
      (num : ℝ) / den * F.length < ρ * L * F.length := mul_lt_mul_of_pos_right hhigh hlen
      _ ≤ ρ * F.countSat a := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hlen).1 ha) hρ
      _ ≤ F.countSat (XORSAT.assignment F w) := hw a))
  · intro F hF w
    by_cases hzero : F.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero hzero
      simp [test, Cslib.Logic.PL.AffineSystem.countSat]
    have hlen : 0 < (F.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
    have hno := (mem_no_GapLin.1 hF.1).2 (XORSAT.assignment F w)
    exact decide_eq_false fun ht => (not_lt_of_ge
      (((div_lt_iff₀ hlen).1 hno).le.trans (mul_le_mul_of_nonneg_right hlow.le hlen.le)))
      ((hscore F w).1 ht)

private theorem maxLin_approximation_power_lower_bounds_on {ρ p : ℝ} {D : Set XORSAT.System}
    {μ : XORSAT.System → ℕ}
    (hD : {F | ∀ e ∈ F, e.vars.length ≤ 3} ⊆ D)
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ)
    (hDecision : ∀ {s : ℝ}, 4 / 7 * (1 - 1 / (3 * 2 ^ 77)) < s → s ≤ 4 / 7 →
      let Q := (GapLin (4 / 7) s).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
      (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.deterministic μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.bounded μ p)) :
    (SH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ (1 / 3) p) := by
  let s₀ : ℝ := (4 / 7) * (1 - 1 / (3 * 2 ^ 77))
  have hgap : s₀ < ρ * (4 / 7) := by
    rw [mul_comm ρ]
    exact mul_lt_mul_of_pos_left hρ (by norm_num)
  obtain ⟨s, hs, hupper⟩ := exists_between (lt_min hgap (show s₀ < 4 / 7 by norm_num [s₀]))
  obtain ⟨hgap', hsL⟩ := lt_min_iff.mp hupper
  have hs' : 0 ≤ s := (show 0 ≤ s₀ by norm_num [s₀]).trans hs.le
  obtain ⟨hdet, hrand⟩ := hDecision hs hsL.le
  exact ⟨fun hSH h => hdet hSH
      (ApproximatesMaxLinInPowerExpTimeWithMeasure.solves_gap hD (by norm_num) hs' hgap' h),
    fun hSH h => hrand hSH
      (ApproximatesMaxLinInPowerExpTimeWithMeasure.solves_gap hD (by norm_num) hs' hgap' h)⟩

/-- For a retained fraction above `1 - 1 / (3 * 2 ^ 77)`, SH excludes zero-error assignment
search and randomized SH excludes search with error at most one third, at each fixed positive
exponent power below one in the equation count. -/
theorem maxLin_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p) :=
  maxLin_approximation_power_lower_bounds_on (Set.subset_univ _) hρ
    (fun hs hsL => gapLin_widthThree_power_lower_bounds hs hsL hp hp')

/-- The MaxLin search bounds already hold for algorithms required to approximate systems with
at most three variable occurrences per equation. -/
theorem maxLin_widthThree_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
    (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p D) :=
  maxLin_approximation_power_lower_bounds_on (Set.Subset.rfl) hρ
    (fun hs hsL => gapLin_widthThree_power_lower_bounds hs hsL hp hp')

/-- For a retained fraction above `1 - 1 / (3 * 2 ^ 77)`, the width-three MaxLin search bounds
hold at every `0 < p < 1` in the number of distinct occurring variables. -/
theorem maxLin_widthThree_approximation_numVars_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
    let μ := fun F => (XORSAT.labels F).length
    (SH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ (1 / 3) p) :=
  maxLin_approximation_power_lower_bounds_on (Set.Subset.rfl) hρ
    (fun hs hsL => gapLin_widthThree_numVars_power_lower_bounds hs hsL hp hp')

private theorem exists_maxLin_widthThree_approximation_bounds_of_gap {ρ : ℝ}
    {μ : XORSAT.System → ℕ} (hρ : 1 / 2 < ρ)
    (hDecision : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → 1 / 2 + ε < 1 - δ →
      ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
        let Q := (GapLin (1 - δ) (1 / 2 + ε)).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
        (SH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.deterministic μ p) ∧
        (rSH → ¬SolvesWithErrorInPowerExpTime Q XORSAT.encoding ErrorModel.bounded μ p)) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
      (SH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ 0 p) ∧
      (rSH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ (1 / 3) p) := by
  obtain ⟨δ, ε, hδ, hε, hgap, hratio⟩ :=
    exists_approximation_gap_parameters (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hρ
  obtain ⟨k, hk, hlower⟩ := hDecision hδ hε hgap
  refine ⟨k, hk, fun p hp hkp => ?_⟩
  obtain ⟨hdet, hrand⟩ := hlower p hp hkp
  have hL : 0 < 1 - δ := by linarith
  have hs : 0 ≤ 1 / 2 + ε := by linarith
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (Set.Subset.rfl) hL hs hratio),
    fun hrSH h => hrand hrSH (h.solves_gap (Set.Subset.rfl) hL hs hratio)⟩

/-- For any fixed retained fraction `ρ > 1/2`, there is a positive integer `k` such that
width-three MaxLin assignment search at every equation-count power `0 < p < 1/k` is ruled out
under SH at zero error and under randomized SH at error at most one third. The time bound
allows polynomial overhead in the encoded input length. -/
theorem exists_maxLin_widthThree_approximation_power_lower_bounds {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
      (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p D) ∧
      (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p D) :=
  exists_maxLin_widthThree_approximation_bounds_of_gap hρ
    exists_gapLin_widthThree_power_lower_bounds

/-- For any fixed retained fraction `ρ > 1/2`, the width-three MaxLin search bounds hold
with the number of distinct occurring variables as the clock parameter. Some positive `k`
works for every variable-count power `0 < p < 1/k`. -/
theorem exists_maxLin_widthThree_approximation_numVars_power_lower_bounds {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℝ, 0 < p → (k : ℝ) * p < 1 →
      let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
      let μ := fun F => (XORSAT.labels F).length
      (SH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ 0 p) ∧
      (rSH → ¬ApproximatesMaxLinInPowerExpTimeWithMeasure D μ ρ (1 / 3) p) :=
  exists_maxLin_widthThree_approximation_bounds_of_gap hρ
    exists_gapLin_widthThree_numVars_power_lower_bounds

end Cslib.Complexity
