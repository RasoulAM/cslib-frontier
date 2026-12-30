/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.BulkOps
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Field queries for Forney's algorithm

This module implements Step 3 of [Roth2006], §6.6, Figure 6.2, p. 195, from the coefficients
of the locator `Λ` and evaluator `Ω` (Roth's `Γ`). For each code locator we use one Horner
pass at its inverse to evaluate both polynomials and the formal derivative of `Λ`.

## Main definitions

* `Cslib.Query.forney`: field-query program for Step 3 of [Roth2006], Figure 6.2.
* `Cslib.Query.forneyImpl`: compiled implementation of `Cslib.Query.forney` using direct
  degree-indexed, right-nested Horner accumulation.

## Main results

* `Cslib.Query.forney_eq_forneyImpl`: `@[csimp]` equality replacing `Cslib.Query.forney`
  with `Cslib.Query.forneyImpl`.
* `Cslib.Query.eval_forney` gives the error-word formula under the honest oracle.
* `Cslib.Query.countQueries_forney_le` bounds the field queries for all `n` positions by
  `n * (12 * L)`. Taking `L = |J|` gives the order of growth on p. 196 for this stage,
  including the zero-error shortcut. The explicit constant is original.

Coefficient reads, indexing, zero tests and control flow are free. The bound counts queries
only and makes no claim about machine running time.
-/

public section

namespace Cslib.Query

open FieldQuery Polynomial

variable {F : Type} {n : ℕ}

/-- The three Horner accumulators at one point. -/
private structure ForneyValues (F : Type) where
  /-- Error locator. -/
  locator : F
  /-- Formal derivative of the error locator. -/
  slope : F
  /-- Error evaluator. -/
  evaluator : F

private def forneyHorner [Zero F] (x : F) :
    ℕ → (ℕ → F) → (ℕ → F) → FreeM (FieldQuery F) (ForneyValues F)
  | 0, a, _ => pure ⟨a 0, 0, 0⟩
  | L + 1, a, b => do
    let r ← forneyHorner x L (fun i => a (i + 1)) (fun i => b (i + 1))
    let y ← doAdd (← doMul r.locator x) (a 0)
    let d ← doAdd (← doMul r.slope x) r.locator
    let z ← doAdd (← doMul r.evaluator x) (b 0)
    return ⟨y, d, z⟩

private theorem eval_forneyHorner [Field F] (x : F) {L : ℕ} {Λ Ω : F[X]}
    (hΛ : Λ.natDegree ≤ L) (hΩ : Ω.degree < L) :
    (forneyHorner x L Λ.coeff Ω.coeff).eval honest =
      ⟨Λ.eval x, Λ.derivative.eval x, Ω.eval x⟩ := by
  induction L generalizing Λ Ω with
  | zero =>
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hΩ
    rw [eq_C_of_natDegree_le_zero hΛ, hΩ]
    simp [forneyHorner]
  | succ L ih =>
    have ha : Λ.divX.natDegree ≤ L := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hb : Ω.divX.degree < L := by
      rw [degree_lt_iff_coeff_zero] at hΩ ⊢
      intro i hi
      rw [coeff_divX]
      exact hΩ _ (Nat.succ_le_succ hi)
    have shift (p : F[X]) : (fun i => p.coeff (i + 1)) = p.divX.coeff :=
      funext fun _ => coeff_divX.symm
    have val (p : F[X]) : p.divX.eval x * x + p.coeff 0 = p.eval x := by
      simpa using congrArg (eval x) (divX_mul_X_add p)
    have slope : Λ.divX.derivative.eval x * x + Λ.divX.eval x = Λ.derivative.eval x := by
      simpa [derivative_mul] using congrArg (fun p => eval x (derivative p)) (divX_mul_X_add Λ)
    simp only [forneyHorner, shift, FreeM.eval_bind, ih ha hb, doAdd, doMul, FreeM.eval_lift,
      honest, FreeM.eval_pure, val, slope]

private theorem countQueries_forneyHorner [Zero F] (oracle : {ι : Type} → FieldQuery F ι → ι)
    (x : F) (L : ℕ) (a b : ℕ → F) :
    (forneyHorner x L a b).countQueries oracle = 6 * L := by
  induction L generalizing a b with
  | zero => simp [forneyHorner]
  | succ L ih =>
    simp only [forneyHorner, FreeM.countQueries_bind, ih, doAdd, doMul, FreeM.countQueries_lift,
      FreeM.countQueries_pure]
    omega

private def forneyHornerLoop [Zero F] (x : F) (a b : ℕ → F) :
    ℕ → ForneyValues F → FreeM (FieldQuery F) (ForneyValues F)
  | 0, r => pure r
  | k + 1, r => do
    let y ← doAdd (← doMul r.locator x) (a k)
    let d ← doAdd (← doMul r.slope x) r.locator
    let z ← doAdd (← doMul r.evaluator x) (b k)
    forneyHornerLoop x a b k ⟨y, d, z⟩

private theorem forneyHorner_bind_loop [Zero F] (x : F) (a b : ℕ → F) :
    ∀ (L off : ℕ),
      (forneyHorner x L (fun i => a (i + off)) (fun i => b (i + off))) >>=
          forneyHornerLoop x a b off =
        forneyHornerLoop x a b (L + off) ⟨a (L + off), 0, 0⟩
  | 0, off => by
    simp only [forneyHorner, LawfulMonad.pure_bind, Nat.zero_add]
  | L + 1, off => by
    simp only [forneyHorner, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Nat.zero_add]
    have ha : (fun i => a (i + 1 + off)) = (fun i => a (i + (off + 1))) :=
      funext fun i => congrArg a ((Nat.add_right_comm i 1 off).trans (Nat.add_assoc i off 1))
    have hb : (fun i => b (i + 1 + off)) = (fun i => b (i + (off + 1))) :=
      funext fun i => congrArg b ((Nat.add_right_comm i 1 off).trans (Nat.add_assoc i off 1))
    have hstep :
        (fun r : ForneyValues F => do
          let y ← doAdd (← doMul r.locator x) (a off)
          let d ← doAdd (← doMul r.slope x) r.locator
          let z ← doAdd (← doMul r.evaluator x) (b off)
          forneyHornerLoop x a b off ⟨y, d, z⟩) =
        forneyHornerLoop x a b (off + 1) := rfl
    rw [ha, hb, hstep, forneyHorner_bind_loop x a b L (off + 1), Nat.add_assoc,
      Nat.add_comm 1 off, ← Nat.add_assoc]

/-- Forney's output step for locators `loc`, column multipliers `v`, locator coefficients
`a 0, …, a L` and evaluator coefficients `b 0, …, b (L - 1)`, in increasing degree order.
When `L = 0` the evaluator has no coefficients and the output is the zero word. -/
def forney [Zero F] [DecidableEq F] (L : ℕ) (loc v : Fin n → F) (a b : ℕ → F) :
    FreeM (FieldQuery F) (Fin n → F) :=
  if L = 0 then pure (fun _ => 0) else
    FreeM.tabulate n fun i => do
      let x ← doInv (loc i)
      let r ← forneyHorner x L a b
      if r.locator = 0 then
        let num ← doMul (← doSub 0 (loc i)) r.evaluator
        let den ← doMul (v i) r.slope
        doMul num (← doInv den)
      else
        return 0

/-- Compiled implementation of `Cslib.Query.forney` using direct degree-indexed, right-nested
Horner accumulation without shift-closure nesting. -/
def forneyImpl [Zero F] [DecidableEq F] (L : ℕ) (loc v : Fin n → F) (a b : ℕ → F) :
    FreeM (FieldQuery F) (Fin n → F) :=
  if L = 0 then pure (fun _ => 0) else
    FreeM.tabulate n fun i => do
      let x ← doInv (loc i)
      let r ← forneyHornerLoop x a b L ⟨a L, 0, 0⟩
      if r.locator = 0 then
        let num ← doMul (← doSub 0 (loc i)) r.evaluator
        let den ← doMul (v i) r.slope
        doMul num (← doInv den)
      else
        return 0

/-- Unconditional `@[csimp]` replacement of `Cslib.Query.forney` by the direct-indexed
compiled implementation `Cslib.Query.forneyImpl`. -/
@[csimp] theorem forney_eq_forneyImpl : @forney = @forneyImpl := by
  funext F n instZ instDec L loc v a b
  unfold forney forneyImpl
  have hhorner (x : F) : forneyHorner x L a b = forneyHornerLoop x a b L ⟨a L, 0, 0⟩ := by
    simpa only [Nat.add_zero, forneyHornerLoop, _root_.bind_pure] using
      forneyHorner_bind_loop x a b L 0
  simp only [hhorner]

/-- The honest oracle computes the piecewise formula of [Roth2006], Figure 6.2, Step 3.
For arbitrary inputs the formula uses Lean's totalized inversion, including `0⁻¹ = 0`. -/
theorem eval_forney [Field F] [DecidableEq F] (loc v : Fin n → F) {L : ℕ} {Λ Ω : F[X]}
    (hΛ : Λ.natDegree ≤ L) (hΩ : Ω.degree < L) :
    (forney L loc v Λ.coeff Ω.coeff).eval honest = fun i =>
      if Λ.eval (loc i)⁻¹ = 0 then
        -loc i * Ω.eval (loc i)⁻¹ / (v i * Λ.derivative.eval (loc i)⁻¹)
      else 0 := by
  funext i
  unfold forney
  split
  · subst L
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hΩ
    simp [hΩ]
  · simp only [FreeM.eval_tabulate, FreeM.eval_bind, doInv, FreeM.eval_lift, honest,
      eval_forneyHorner _ hΛ hΩ]
    split <;> simp [doMul, doSub, honest, div_eq_mul_inv]

/-- Each Horner round takes six queries. An inverse locator and at most five queries to
compute the error value add at most six more per position when `L > 0`. -/
theorem countQueries_forney_le [Zero F] [DecidableEq F]
    (oracle : {ι : Type} → FieldQuery F ι → ι) (L : ℕ) (loc v : Fin n → F) (a b : ℕ → F) :
    (forney L loc v a b).countQueries oracle ≤ n * (12 * L) := by
  unfold forney
  split
  · simp
  · rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulate]
    refine (Finset.sum_le_card_nsmul _ _ (12 * L) ?_).trans (by simp)
    intro i _
    rw [← FreeM.countQueries_eq_cost_one]
    simp only [FreeM.countQueries_bind, doInv, FreeM.countQueries_lift, countQueries_forneyHorner]
    split <;> simp [doMul, doSub] <;> omega

end Cslib.Query
