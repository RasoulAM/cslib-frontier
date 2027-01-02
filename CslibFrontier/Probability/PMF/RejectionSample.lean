/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Geometric
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Ring

/-!
# Exact Las Vegas rejection sampling on `PMF`

Given a proposal-and-accept step `step : PMF (Option α)` that outputs `some a` on acceptance and
`none` on rejection with strictly positive acceptance probability (`step none < 1`), this module
defines the exact rejection-sampled output distribution `rejectionSample step h : PMF α` and proves
its equivalence to the unbounded Las Vegas `while`-loop exit law (`Cslib.Probability.PMF.loopExit`),
its one-step fixed-point equation, and the exact joint law of `(trials, output)` showing that:

* the accepted output has law `rejectionSample step h`,
* the number of proposals `N ≥ 1` has shifted geometric law `1 + geometric (step none).toReal`
  with exact expectation `(1 - (step none).toReal)⁻¹`, and
* the trial count `N` and accepted output `a` are mutually independent (formalizing the
  rejection-sampling timing-independence remark in [CanonneKamathSteinke2020, §5.4, footnote 13 in
  arXiv v6 / footnote 12 in arXiv v5]).

## Main definitions

* `Cslib.Probability.PMF.rejectionSample`: exact output `PMF α` of repeating `step : PMF (Option α)`
  until acceptance (`some a`).
* `Cslib.Probability.PMF.rejectionTrialLoop`: joint `(trials, output)` exit law of the Las Vegas
  rejection loop built via `Cslib.Probability.PMF.loopExit`.

## Main results

* `Cslib.Probability.PMF.rejectionSample_apply`: pointwise formula
  `step (some a) / (1 - step none)`.
* `Cslib.Probability.PMF.toOuterMeasure_isSome_eq_one_sub_none`:
  `step.toOuterMeasure {o | o.isSome} = 1 - step none`.
* `Cslib.Probability.PMF.rejectionTrialLoop_apply`,
  `Cslib.Probability.PMF.rejectionTrialLoop_eq_prod`: pointwise formula and exact independence /
  product law for `(trials, accepted output)`.
* `Cslib.Probability.PMF.rejectionSample_map_some`:
  `(rejectionSample step h).map some = loopExit (· = none) (fun _ => step) none`.
* `Cslib.Probability.PMF.rejectionSample_fixed_point`: one-step fixed-point equation.
* `Cslib.Probability.PMF.rejectionTrialLoop_tsum_trials`: exact expected proposal count
  `(1 - (step none).toReal)⁻¹`.
-/

open scoped ENNReal

public section

namespace Cslib.Probability.PMF

section RejectionSample

variable {α : Type*}

/-- The acceptance probability `Pr[o.isSome]` of `step : PMF (Option α)` equals `1 - step none`. -/
theorem toOuterMeasure_isSome_eq_one_sub_none (step : PMF (Option α)) :
    step.toOuterMeasure {o : Option α | o.isSome} = 1 - step none := by
  have hcompl : ({o : Option α | o.isSome} : Set (Option α))ᶜ = {none} := by
    ext o
    cases o <;> simp
  have hadd := toOuterMeasure_add_compl_ennreal step {o : Option α | o.isSome}
  rw [hcompl, PMF.toOuterMeasure_apply_singleton] at hadd
  exact ENNReal.eq_sub_of_add_eq (step.apply_ne_top none) hadd

/-- The sum over `a : α` of `step (some a)` equals `1 - step none`. -/
theorem tsum_some_eq_one_sub_none (step : PMF (Option α)) :
    (∑' a : α, step (some a)) = 1 - step none := by
  have hsum := step.tsum_coe
  rw [tsum_option_eq, add_comm] at hsum
  exact ENNReal.eq_sub_of_add_eq (step.apply_ne_top none) hsum

private theorem one_sub_none_ne_zero {step : PMF (Option α)} (h : step none < 1) :
    1 - step none ≠ 0 :=
  (tsub_pos_of_lt h).ne'

private theorem one_sub_none_ne_top (step : PMF (Option α)) :
    1 - step none ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- Exact output distribution of repeating `step : PMF (Option α)` until it returns `some a`,
given `step none < 1` (positive acceptance probability). -/
noncomputable def rejectionSample (step : PMF (Option α)) (h : step none < 1) : PMF α :=
  ⟨fun a => step (some a) / (1 - step none), by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, tsum_some_eq_one_sub_none]
    exact ENNReal.mul_inv_cancel (one_sub_none_ne_zero h) (one_sub_none_ne_top step)⟩

/-- Pointwise mass formula for `rejectionSample`. -/
theorem rejectionSample_apply (step : PMF (Option α)) (h : step none < 1) (a : α) :
    rejectionSample step h a = step (some a) / (1 - step none) := by
  rfl

/-- One-step fixed-point equation for `rejectionSample`. -/
theorem rejectionSample_fixed_point (step : PMF (Option α)) (h : step none < 1) :
    rejectionSample step h =
      step.bind fun o => Option.elim' (rejectionSample step h) PMF.pure o := by
  ext a
  rw [PMF.bind_apply, tsum_option_eq]
  simp only [Option.elim'_none, Option.elim'_some, PMF.pure_apply]
  rw [tsum_eq_single a (fun b hb => by simp [hb.symm]), ite_eq_left rfl, mul_one,
    rejectionSample_apply, div_eq_mul_inv]
  have h1 : step none + (1 - step none) = 1 := add_tsub_cancel_of_le (PMF.coe_le_one step none)
  calc step (some a) * (1 - step none)⁻¹
      = step (some a) * ((step none + (1 - step none)) * (1 - step none)⁻¹) := by
        rw [h1, one_mul]
    _ = step none * (step (some a) * (1 - step none)⁻¹) + step (some a) := by
        rw [add_mul, ENNReal.mul_inv_cancel (one_sub_none_ne_zero h) (one_sub_none_ne_top step),
          mul_add, mul_one]
        ring

/-- Joint `(trials, output)` Las Vegas rejection loop: starting from `(0, none)`, each active step
increments the proposal counter and draws `step : PMF (Option α)`, stopping once `some a` is
drawn. -/
@[expose] noncomputable def rejectionTrialLoop (step : PMF (Option α)) : PMF (ℕ × Option α) :=
  loopExit (fun s : ℕ × Option α => s.2 = none)
    (fun s => step.map fun o => (s.1 + 1, o)) (0, none)

/-- Exact `N`-step law of `rejectionTrialLoop step` starting from `(j, none)`: accepted states
`(k, some a)` (`j + 1 ≤ k ≤ j + N`) carry mass `step none ^ (k - j - 1) * step (some a)`,
and the unique active state `(j + N, none)` carries mass `step none ^ N`. -/
theorem rejectionTrialIter_apply (step : PMF (Option α)) (N j : ℕ) (s : ℕ × Option α) :
    loopIter (fun u : ℕ × Option α => u.2 = none)
      (fun u => step.map fun o => (u.1 + 1, o)) N (j, none) s =
      match s with
      | (k, none) => if k = j + N then (step none) ^ N else 0
      | (k, some a) =>
          if j + 1 ≤ k ∧ k ≤ j + N then (step none) ^ (k - (j + 1)) * step (some a) else 0 := by
  induction N generalizing j with
  | zero =>
    rcases s with ⟨k, o⟩
    cases o with
    | none =>
      by_cases hkj : k = j
      · subst hkj
        simp [loopIter_zero, PMF.pure_apply]
      · simp [loopIter_zero, PMF.pure_apply, hkj]
    | some a => simp [loopIter_zero, PMF.pure_apply]
  | succ N ih =>
    have hstep :
        loopIter (fun u : ℕ × Option α => u.2 = none)
          (fun u => step.map fun o => (u.1 + 1, o)) (N + 1) (j, none) =
          step.bind fun o =>
            match o with
            | none =>
                loopIter (fun u : ℕ × Option α => u.2 = none)
                  (fun u => step.map fun o => (u.1 + 1, o)) N (j + 1, none)
            | some a => PMF.pure (j + 1, some a) := by
      rw [loopIter_succ, loopStep_of_holds (cond := fun u : ℕ × Option α => u.2 = none) rfl,
        PMF.bind_map]
      refine congrArg (step.bind ·) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some a => exact loopIter_of_not_holds (by simp) N
    rw [hstep, PMF.bind_apply, tsum_option_eq]
    rcases s with ⟨k, o⟩
    cases o with
    | none =>
      rw [tsum_eq_zero_iff.mpr (fun a => by simp [PMF.pure_apply]), add_zero, ih]
      dsimp only
      by_cases hk : k = j + 1 + N
      · rw [ite_eq_left hk, ite_eq_left (by omega), pow_succ']
      · rw [ite_eq_right hk, ite_eq_right (by omega), mul_zero]
    | some a =>
      rw [ih, tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb.symm]), PMF.pure_apply]
      simp only [Prod.mk.injEq, and_true]
      by_cases hkj : k = j + 1
      · subst hkj
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
        simp
      · by_cases hlt : j + 1 + 1 ≤ k ∧ k ≤ j + 1 + N
        · rw [ite_eq_left hlt, ite_eq_right hkj, ite_eq_left (by omega), mul_zero, add_zero,
            show k - (j + 1) = (k - (j + 1 + 1)) + 1 by omega, pow_succ', mul_assoc]
        · rw [ite_eq_right hlt, ite_eq_right hkj, ite_eq_right (by omega), mul_zero, mul_zero,
            add_zero]

/-- Pointwise mass formula for `rejectionTrialLoop step` under `step none < 1`: active states
`(k, none)` have mass `0`, and accepted states `(k, some a)` (`k ≥ 1`) have mass
`step none ^ (k - 1) * step (some a)`. -/
theorem rejectionTrialLoop_apply (step : PMF (Option α)) (h : step none < 1)
    (s : ℕ × Option α) :
    rejectionTrialLoop step s =
      match s with
      | (_, none) => 0
      | (k, some a) => if 1 ≤ k then (step none) ^ (k - 1) * step (some a) else 0 := by
  have hsup (u : ℕ × Option α) :
      (⨆ N : ℕ, Set.indicator {z : ℕ × Option α | ¬z.2 = none}
        (loopIter (fun v : ℕ × Option α => v.2 = none)
          (fun v => step.map fun o => (v.1 + 1, o)) N (0, none)) u) =
        match u with
        | (_, none) => 0
        | (k, some a) => if 1 ≤ k then (step none) ^ (k - 1) * step (some a) else 0 := by
    rcases u with ⟨k, o⟩
    cases o with
    | none => simp
    | some a =>
      have hmem : (k, some a) ∈ {z : ℕ × Option α | ¬z.2 = none} := by simp
      dsimp only
      by_cases hk : 1 ≤ k
      · rw [ite_eq_left hk]
        refine le_antisymm (iSup_le fun N => ?_) (le_iSup_of_le k ?_)
        · rw [Set.indicator_of_mem hmem, rejectionTrialIter_apply]
          simp only [zero_add]
          split_ifs
          · exact le_rfl
          · exact zero_le
        · rw [Set.indicator_of_mem hmem, rejectionTrialIter_apply]
          simp [hk]
      · rw [ite_eq_right hk]
        refine le_antisymm (iSup_le fun N => ?_) zero_le
        rw [Set.indicator_of_mem hmem, rejectionTrialIter_apply]
        dsimp only
        rw [ite_eq_right (fun hle => hk (by omega))]
  have hhasSum : HasSum (fun u : ℕ × Option α =>
      ⨆ N : ℕ, Set.indicator {z : ℕ × Option α | ¬z.2 = none}
        (loopIter (fun v : ℕ × Option α => v.2 = none)
          (fun v => step.map fun o => (v.1 + 1, o)) N (0, none)) u) 1 := by
    simp_rw [hsup]
    let f : ℕ → Option α → ℝ≥0∞ := fun k o =>
      match o with
      | none => 0
      | some a => if 1 ≤ k then (step none) ^ (k - 1) * step (some a) else 0
    rw [CompleteLattice.summable.hasSum_iff,
      show (fun b : ℕ × Option α => match b with
        | (_, none) => (0 : ℝ≥0∞)
        | (k, some a) => if 1 ≤ k then (step none) ^ (k - 1) * step (some a) else 0) =
        fun u => f u.1 u.2 from funext fun ⟨_, o⟩ => by cases o <;> rfl,
      tsum_prod]
    have hinner (k : ℕ) : (∑' o : Option α, f k o) =
        if 1 ≤ k then (step none) ^ (k - 1) * (1 - step none) else 0 := by
      rw [tsum_option_eq]
      by_cases hk : 1 ≤ k
      · simp [f, hk, ENNReal.tsum_mul_left, tsum_some_eq_one_sub_none]
      · simp [f, hk]
    simp_rw [hinner]
    rw [← Function.Injective.tsum_eq Nat.succ_injective
      (f := fun k : ℕ => if 1 ≤ k then (step none) ^ (k - 1) * (1 - step none) else 0)
      (fun k hk => by cases k with | zero => simp at hk | succ n => exact ⟨n, rfl⟩)]
    simp only [Nat.succ_eq_add_one, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.inv_mul_cancel (one_sub_none_ne_zero h) (one_sub_none_ne_top step)]
  exact (loopExit_apply_of_hasSum hhasSum s).trans (hsup s)

/-- **Joint law and independence of proposal count and accepted output:** under `step none < 1`,
`rejectionTrialLoop step` is the exact product of `1 + geometric (step none).toReal` (proposal
count) and `rejectionSample step h` (accepted output). -/
theorem rejectionTrialLoop_eq_prod (step : PMF (Option α)) (h : step none < 1) :
    rejectionTrialLoop step =
      (geometric (step none).toReal ENNReal.toReal_nonneg
        (by simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_lt_toReal (step.apply_ne_top none) ENNReal.one_ne_top).mpr h)).bind
          fun k => (rejectionSample step h).map fun a => (k + 1, some a) := by
  have hp_lt : (step none).toReal < 1 := by ennreal_to_real using h
  have h1sub : ENNReal.ofReal (1 - (step none).toReal) = 1 - step none := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (step.apply_ne_top none)]
  have hpow (k : ℕ) : ENNReal.ofReal ((step none).toReal ^ k) = (step none) ^ k := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (step.apply_ne_top none)]
  ext ⟨k, o⟩
  rw [rejectionTrialLoop_apply step h, PMF.bind_apply]
  cases o with
  | none =>
    exact (tsum_eq_zero_iff.mpr fun j => by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun a => by simp), mul_zero]).symm
  | some a =>
    dsimp only
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk, tsum_eq_single (k - 1)]
      · rw [PMF.map_apply, tsum_eq_single a (fun b hb => by simp [hb.symm])]
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
        rw [ite_eq_left (show (k, some a) = (k - 1 + 1, some a) from Prod.ext hk1.symm rfl),
          geometric_apply, ENNReal.ofReal_mul (sub_nonneg.mpr hp_lt.le), h1sub, hpow,
          rejectionSample_apply, div_eq_mul_inv]
        calc step none ^ (k - 1) * step (some a)
            = step none ^ (k - 1) * step (some a) * ((1 - step none) * (1 - step none)⁻¹) := by
              rw [ENNReal.mul_inv_cancel (one_sub_none_ne_zero h) (one_sub_none_ne_top step),
                mul_one]
          _ = (1 - step none) * step none ^ (k - 1) * (step (some a) * (1 - step none)⁻¹) := by
              ring
      · intro j hj
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b => by
          have hne : k ≠ j + 1 := by omega
          simp [hne], mul_zero]
    · rw [ite_eq_right hk]
      exact (tsum_eq_zero_iff.mpr fun j => by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b => by
          have hne : k ≠ j + 1 := by omega
          simp [hne], mul_zero]).symm

/-- **Las Vegas `while`-loop equivalence:** `(rejectionSample step h).map some` equals the exit
distribution `loopExit (· = none) (fun _ => step) none` of repeating `step` until `some a`. -/
theorem rejectionSample_map_some (step : PMF (Option α)) (h : step none < 1) :
    (rejectionSample step h).map some = loopExit (· = none) (fun _ => step) none := by
  have hmap : (rejectionTrialLoop step).map Prod.snd =
      loopExit (· = none) (fun _ => step) none := by
    have hcomm : ∀ u : ℕ × Option α, u.2 = none →
        step = (step.map fun o => (u.1 + 1, o)).map Prod.snd := fun u _ => by
      rw [PMF.map_comp]
      exact (PMF.map_id step).symm
    exact (loopExit_map (g := Prod.snd) (cond := fun s : ℕ × Option α => s.2 = none)
      (cond' := (· = none)) (fun _ => Iff.rfl) hcomm (0, none)).symm
  rw [← hmap, rejectionTrialLoop_eq_prod step h, PMF.map_bind]
  simp_rw [PMF.map_comp]
  have hcomp : ∀ k : ℕ, (Prod.snd ∘ fun a : α => (k + 1, some a)) = some := fun _ => rfl
  simp_rw [hcomp, PMF.bind_const]

/-- The proposal count under `rejectionTrialLoop step` has shifted geometric distribution
`(geometric (step none).toReal).map (· + 1)`. -/
theorem rejectionTrialLoop_map_fst (step : PMF (Option α)) (h : step none < 1) :
    (rejectionTrialLoop step).map Prod.fst =
      (geometric (step none).toReal ENNReal.toReal_nonneg
        (by simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_lt_toReal (step.apply_ne_top none) ENNReal.one_ne_top).mpr h)).map
          (· + 1) := by
  rw [rejectionTrialLoop_eq_prod step h, PMF.map_bind]
  simp_rw [PMF.map_comp]
  change ((geometric _ _ _).bind fun k => (rejectionSample step h).map fun _ => k + 1) = _
  have hconst (k : ℕ) : (rejectionSample step h).map (fun _ => k + 1) = PMF.pure (k + 1) := by
    rw [← PMF.bind_pure_comp]
    exact PMF.bind_const _ _
  simp_rw [hconst]
  exact PMF.bind_pure_comp (· + 1) _

/-- **Expected proposal count of rejection sampling:** the expected number of iterations of
`rejectionTrialLoop step` equals `(1 - (step none).toReal)⁻¹`. -/
theorem rejectionTrialLoop_tsum_trials (step : PMF (Option α)) (h : step none < 1) :
    (∑' s : ℕ × Option α, (rejectionTrialLoop step s).toReal * (s.1 : ℝ)) =
      (1 - (step none).toReal)⁻¹ := by
  have hp_lt : (step none).toReal < 1 := by ennreal_to_real using h
  have htsum : (∑' s : ℕ × Option α, (rejectionTrialLoop step s) * (s.1 : ℝ≥0∞)) =
      ∑' k : ℕ, geometric (step none).toReal ENNReal.toReal_nonneg hp_lt k *
        ((k + 1 : ℕ) : ℝ≥0∞) := by
    have h1 := tsum_map_mul (rejectionTrialLoop step) Prod.fst (fun n : ℕ => (n : ℝ≥0∞))
    rw [rejectionTrialLoop_map_fst step h, tsum_map_mul] at h1
    exact h1.symm
  have hleft := ENNReal.tsum_toReal_eq (f := fun s : ℕ × Option α =>
      rejectionTrialLoop step s * (s.1 : ℝ≥0∞))
    fun s => ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (ENNReal.natCast_ne_top _)
  have hright := ENNReal.tsum_toReal_eq (f := fun k : ℕ =>
      geometric (step none).toReal ENNReal.toReal_nonneg hp_lt k * ((k + 1 : ℕ) : ℝ≥0∞))
    fun k => ENNReal.mul_ne_top (PMF.apply_ne_top _ k) (ENNReal.natCast_ne_top _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hleft hright
  rw [← hleft, htsum, hright]
  simpa only [Nat.cast_add, Nat.cast_one] using
    geometric_tsum_succ_expect ENNReal.toReal_nonneg hp_lt

end RejectionSample

end Cslib.Probability.PMF
