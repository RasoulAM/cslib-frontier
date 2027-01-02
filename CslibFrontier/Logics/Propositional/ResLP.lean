/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize

/-!
# DAG resolution over linear inequalities

In the Res(LP) rules of [Hirsch and Sluch][HirschSluch2026], §2.3, a line is a
disjunction of integer linear inequalities. We use `Ineq` for the atoms and a finite
set of labels for each line. A table interprets each label. The proof may reuse any
earlier line. A common positive denominator encodes all rational multipliers of
one LP inference. The identity in `Step.add` checks coefficients and the constant.
Adding a finite set of disjuncts at once allows iterated weakening in one step.
We use the integer-line convention of Res(LP*), including the Boolean box axioms.
The default elsewhere in the source is binary rational coefficients.
The source allows a refutation to end with the singleton false constant `-1 ≥ 0`.
We require an empty disjunction. Dropping the constant takes one additional line with no
variable occurrences, so it increases the support measure by exactly one.

These size measures underestimate printed size by ignoring premise references,
variable names and signs. The lower bound in `ResLP.Tseitin` uses this direction.

## Main definitions

* `Cslib.Logic.PL.ResLP.Step` and `Cslib.Logic.PL.ResLP.Refutation`: syntax and references.
* `Cslib.Logic.PL.ResLP.symbols` and `Cslib.Logic.PL.ResLP.unary`: two symbol counts.

## Main results

* `Cslib.Logic.PL.ResLP.Refutation.not_satisfiable`: soundness.

## References

* [E. A. Hirsch and D. Sluch, *Eliminating rounding and tropical resolution*][HirschSluch2026]
-/

open Finset
noncomputable section

public section
namespace Cslib.Logic.PL.ResLP

variable {F A : Type*} [DecidableEq F] [DecidableEq A]

/-- Clause inequalities, the two Boolean bounds, and a split on one variable. -/
inductive Axiom (φ : CNF F) (Q : A → Ineq F) : Finset A → Prop
  | clause (a) (c) (hc : c ∈ φ) (eq : Q a = c.toIneq) : Axiom φ Q {a}
  | lower (a i) (eq : Q a = Ineq.nonneg i) : Axiom φ Q {a}
  | upper (a i) (eq : Q a = Ineq.leOne i) : Axiom φ Q {a}
  | split (a b) (i : F)
      (lo : Q a = ⟨Finsupp.single i 1, 1⟩)
      (hi : Q b = ⟨Finsupp.single i (-1), 0⟩) : Axiom φ Q {a, b}

/-- Proof lines may be used arbitrarily often. A premise index need only be earlier. -/
inductive Step (φ : CNF F) (Q : A → Ineq F)
    (D : ℕ → Finset A) (i : ℕ) : Prop
  | ax (ax : Axiom φ Q (D i))
  | weak (j) (lt : j < i) (sub : D j ⊆ D i)
  | drop (j) (lt : j < i) (a : A) (c : (Q a).coeff = 0)
      (pos : 0 < (Q a).bound) (past : D j = insert a (D i))
  | add (ctx : Finset A) (b : A) (s : Finset ℕ) (u : ℕ → ℕ) (a : ℕ → A)
      (w : ℕ → ℕ) (den : ℕ) (pos : 0 < den)
      (past : ∀ j ∈ s, u j < i ∧ D (u j) = insert (a j) ctx)
      (eq : den • Q b = ∑ j ∈ s, w j • Q (a j))
      (result : D i = insert b ctx)

/-- A refutation in the first `n` lines of `D`, with labels interpreted by `Q`. -/
structure Refutation (φ : CNF F) (Q : A → Ineq F)
    (D : ℕ → Finset A) (n : ℕ) : Prop where
  /-- All references point to strictly earlier lines. -/
  steps : ∀ i < n, Step φ Q D i
  /-- The empty disjunction is derived. -/
  endLine : ∃ i < n, D i = ∅

/-- This lower estimate for unary size counts only line separators and
nonzero variable coefficients in each written line. -/
@[expose] def symbols (Q : A → Ineq F) (D : ℕ → Finset A) (n : ℕ) :=
  n + ∑ i ∈ range n, ∑ a ∈ D i, (Q a).coeff.support.card

/-- Unary coefficient magnitudes, constants, and separators. This still ignores
variable names, signs and premise references. -/
@[expose] def unary (Q : A → Ineq F) (D : ℕ → Finset A) (n : ℕ) :=
  n + ∑ i ∈ range n, ∑ a ∈ D i, ((Q a).l1Norm + (Q a).bound.natAbs + 1)

/-- **Soundness**: a CNF with a Res(LP) refutation is unsatisfiable. Under a satisfying
assignment some disjunct of every line holds. -/
theorem Refutation.not_satisfiable {φ : CNF F} {Q : A → Ineq F} {D : ℕ → Finset A} {n : ℕ}
    (pr : Refutation φ Q D n) : ¬ φ.Satisfiable := by
  rintro ⟨x, hx⟩
  have line (i : ℕ) : i < n → ∃ a ∈ D i, (Q a).Holds x := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    cases pr.steps i hi with
    | ax ax =>
      generalize D i = L at ax ⊢
      cases ax with
      | clause a c hc eq =>
        exact ⟨a, mem_singleton_self a, eq ▸ (Clause.holds_toIneq_iff x c).2
          ((CNF.eval_eq_true_iff ..).1 hx c hc)⟩
      | lower a v eq => exact ⟨a, mem_singleton_self a, eq ▸ Ineq.holds_nonneg x v⟩
      | upper a v eq => exact ⟨a, mem_singleton_self a, eq ▸ Ineq.holds_leOne x v⟩
      | split a b v lo up =>
        cases h : x v
        · exact ⟨b, by simp, by rw [up, Ineq.Holds, Ineq.lhs_mk_single, h]; simp⟩
        · exact ⟨a, by simp, by rw [lo, Ineq.Holds, Ineq.lhs_mk_single, h]; simp⟩
    | weak j lt sub =>
      obtain ⟨a, ha, h⟩ := ih j lt (lt.trans hi)
      exact ⟨a, sub ha, h⟩
    | drop j lt a c pos past =>
      obtain ⟨b, hb, h⟩ := ih j lt (lt.trans hi)
      rw [past, mem_insert] at hb
      rcases hb with rfl | hb
      · refine absurd h ?_
        rw [Ineq.Holds, Ineq.lhs_eq_finsuppSum, c, Finsupp.sum_zero_index]
        exact not_le.2 pos
      · exact ⟨b, hb, h⟩
    | add ctx b s u a w den pos past eq result =>
      rw [result]
      by_cases hc : ∃ c ∈ ctx, (Q c).Holds x
      · obtain ⟨c, hc, h⟩ := hc
        exact ⟨c, mem_insert_of_mem hc, h⟩
      simp only [not_exists, not_and] at hc
      refine ⟨b, mem_insert_self .., ?_⟩
      have each (j) (hj : j ∈ s) : (Q (a j)).Holds x := by
        obtain ⟨c, m, h⟩ := ih (u j) (past j hj).1 ((past j hj).1.trans hi)
        rw [(past j hj).2, mem_insert] at m
        rcases m with rfl | m
        · exact h
        · exact absurd h (hc c m)
      have hb := congrArg Ineq.bound eq
      have hl := congrArg (Ineq.lhs x) eq
      simp only [Ineq.bound_nsmul, Ineq.bound_sum, Ineq.lhs_nsmul, Ineq.lhs_sum, nsmul_eq_mul]
        at hb hl
      have : (den : ℤ) * (Q b).bound ≤ den * (Q b).lhs x := by
        rw [hb, hl]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (each j hj) (by positivity)
      exact le_of_mul_le_mul_left this (by exact_mod_cast pos)
  obtain ⟨i, hi, e⟩ := pr.endLine
  obtain ⟨a, ha, -⟩ := line i hi
  simp [e] at ha

omit [DecidableEq F] [DecidableEq A] in
/-- Charging the unary magnitudes also pays for every nonzero occurrence. -/
theorem symbols_le_unary (Q : A → Ineq F) (D : ℕ → Finset A) (n : ℕ) :
    symbols Q D n ≤ unary Q D n := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  refine sum_le_sum fun a _ => ?_
  exact (Q a).card_support_le_l1Norm.trans (by omega)

end Cslib.Logic.PL.ResLP
