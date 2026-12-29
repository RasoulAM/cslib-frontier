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
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Equation-count lower bounds for GapLin

Padding to width three and applying the seven-equation gadget transfers the native Max-3SAT
gap to systems of Boolean linear equations. The equation count grows linearly on every input,
including the empty formula and formulas with empty clauses. Each equation lists at most
three variable occurrences.

Scoring a returned assignment against a rational cutoff also transfers the bound to search.

## Main definitions

* `Cslib.Complexity.ApproximatesMaxLinInPowerExpTime`: the bound for returning an approximate
  assignment using the compressed label order.

## Main results

* `Cslib.Complexity.gapLin_widthThree_power_lower_bounds`: the bounds on the width-three promise.
* `Cslib.Complexity.gapLin_power_lower_bounds`: deterministic and bounded-error lower bounds
  in the equation count under SH and randomized SH, respectively.
* `Cslib.Complexity.maxLin_approximation_power_lower_bounds`: the corresponding search bounds.
* `Cslib.Complexity.maxLin_widthThree_approximation_power_lower_bounds`: the search bounds
  when only width-three inputs need a correct assignment.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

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

/-- On systems in `D`, return an assignment satisfying at least fraction `ρ` of the maximum
equation count. Output bits follow the compressed variable labels. The clock measures equations,
includes seed preparation and allows polynomial overhead in the encoded input length. -/
@[expose] def ApproximatesMaxLinInPowerExpTime (ρ ε p : ℝ)
    (D : Set XORSAT.System := Set.univ) : Prop :=
  SearchesWithErrorInPowerExpTime D
    (fun F w => ∀ a : ℕ → Bool, ρ * F.countSat a ≤ F.countSat (XORSAT.assignment F w))
    XORSAT.encoding encBits ε List.length p

private theorem ApproximatesMaxLinInPowerExpTime.solves_gap {L s ρ p : ℝ} {E : ErrorModel}
    {D S : Set XORSAT.System} (hSD : S ⊆ D)
    (hL : 0 < L) (hs : 0 ≤ s) (hgap : s < ρ * L)
    (h : ApproximatesMaxLinInPowerExpTime ρ E.yesErr p D) :
    SolvesWithErrorInPowerExpTime ((GapLin L s).restrict S) XORSAT.encoding E List.length p := by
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
    (hD : {F | ∀ e ∈ F, e.vars.length ≤ 3} ⊆ D)
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p D) := by
  let s₀ : ℝ := (4 / 7) * (1 - 1 / (3 * 2 ^ 77))
  have hgap : s₀ < ρ * (4 / 7) := by
    rw [mul_comm ρ]
    exact mul_lt_mul_of_pos_left hρ (by norm_num)
  obtain ⟨s, hs, hupper⟩ := exists_between (lt_min hgap (show s₀ < 4 / 7 by norm_num [s₀]))
  obtain ⟨hgap', hsL⟩ := lt_min_iff.mp hupper
  have hs' : 0 ≤ s := (show 0 ≤ s₀ by norm_num [s₀]).trans hs.le
  obtain ⟨hdet, hrand⟩ := gapLin_widthThree_power_lower_bounds hs hsL.le hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap hD (by norm_num) hs' hgap'),
    fun hSH h => hrand hSH (h.solves_gap hD (by norm_num) hs' hgap')⟩

/-- For a retained fraction above `1 - 1 / (3 * 2 ^ 77)`, SH excludes zero-error assignment
search and randomized SH excludes search with error at most one third, at each fixed positive
exponent power below one in the equation count. -/
theorem maxLin_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p) :=
  maxLin_approximation_power_lower_bounds_on (Set.subset_univ _) hρ hp hp'

/-- The MaxLin search bounds already hold for algorithms required to approximate systems with
at most three variable occurrences per equation. -/
theorem maxLin_widthThree_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    let D : Set XORSAT.System := {F | ∀ e ∈ F, e.vars.length ≤ 3}
    (SH → ¬ApproximatesMaxLinInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesMaxLinInPowerExpTime ρ (1 / 3) p D) :=
  maxLin_approximation_power_lower_bounds_on (fun _ h => h) hρ hp hp'

end Cslib.Complexity
