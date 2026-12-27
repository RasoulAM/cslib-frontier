/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Binding and substitution for pure type systems

Annotated lambda terms and dependent products share one de Bruijn binding operation. Sorts are
arbitrary; typing axioms and product rules are supplied separately. Unlike the existing locally
nameless untyped syntax, terms contain type annotations and dependent products, and substitution
acts on these annotations too.

## Main results

* `Term.rename_rename`: renaming is functorial.
* `Term.subst_subst`: capture-avoiding simultaneous substitutions compose.
* `Term.subst_instantiate`: substitution commutes with beta instantiation.

This is the sort-constant specialization of the raw pseudoterm syntax in [Barendregt1991],
Definition 2.1(i) (printed p. 128, restated in §3, p. 135), matching the sort-only constant
convention of [Barendregt1992], §5.2. Bound variables are natural-number indices.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

/-- Raw annotated terms of a pure type system, with de Bruijn variable indices. -/
inductive Term (S : Type u) where
  /-- A sort constant. -/
  | sort : S → Term S
  /-- A variable, indexed from the innermost binder. -/
  | bvar : Nat → Term S
  /-- Function application. -/
  | app : Term S → Term S → Term S
  /-- An annotated abstraction; the binder scopes over the body, not the annotation. -/
  | lam : Term S → Term S → Term S
  /-- A dependent product; the binder scopes over the codomain, not the domain. -/
  | pi : Term S → Term S → Term S
  deriving DecidableEq

namespace Term

variable {S : Type u}

/-- Extend a variable renaming through one binder. -/
@[expose] def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Capture-avoiding simultaneous renaming of variables. -/
@[expose] def rename (ρ : Nat → Nat) : Term S → Term S
  | sort s => sort s
  | bvar n => bvar (ρ n)
  | app f a => app (rename ρ f) (rename ρ a)
  | lam A t => lam (rename ρ A) (rename (liftRen ρ) t)
  | pi A B => pi (rename ρ A) (rename (liftRen ρ) B)

/-- Extend a simultaneous substitution through one binder. -/
@[expose] def liftSub (σ : Nat → Term S) : Nat → Term S
  | 0 => bvar 0
  | n + 1 => rename Nat.succ (σ n)

/-- Capture-avoiding simultaneous substitution, including in type annotations. -/
@[expose] def subst (σ : Nat → Term S) : Term S → Term S
  | sort s => sort s
  | bvar n => σ n
  | app f a => app (subst σ f) (subst σ a)
  | lam A t => lam (subst σ A) (subst (liftSub σ) t)
  | pi A B => pi (subst σ A) (subst (liftSub σ) B)

/-- Replace the innermost variable by `a` and remove its binder. -/
@[expose] def instantiate (t a : Term S) : Term S :=
  subst (fun | 0 => a | n + 1 => bvar n) t

/-- A lifted renaming fixes variable `0`. -/
@[simp, scoped grind =] theorem liftRen_zero (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

/-- A lifted renaming shifts positive variable indices through `ρ`. -/
@[simp, scoped grind =] theorem liftRen_succ (ρ : Nat → Nat) (n : Nat) :
    liftRen ρ (n + 1) = ρ n + 1 := rfl

/-- A lifted substitution leaves variable `0` unchanged. -/
@[simp, scoped grind =] theorem liftSub_zero (σ : Nat → Term S) : liftSub σ 0 = bvar 0 := rfl

/-- A lifted substitution weakens `σ n` at variable index `n + 1`. -/
@[simp, scoped grind =] theorem liftSub_succ (σ : Nat → Term S) (n : Nat) :
    liftSub σ (n + 1) = rename Nat.succ (σ n) := rfl

/-- Lifting the identity renaming yields the identity renaming. -/
@[simp, scoped grind =] theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

/-- Lifting a renaming distributes over function composition. -/
theorem liftRen_comp (ρ τ : Nat → Nat) : liftRen (ρ ∘ τ) = liftRen ρ ∘ liftRen τ := by
  funext n
  cases n <;> rfl

/-- Renaming by the identity function leaves every term unchanged. -/
@[simp, scoped grind =] theorem rename_id (t : Term S) : rename id t = t := by
  induction t with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [rename, ihf, iha]
  | lam _ _ ihA iht => simp [rename, ihA, iht]
  | pi _ _ ihA ihB => simp [rename, ihA, ihB]

/-- Sequential variable renamings compose into a single renaming. -/
@[scoped grind =] theorem rename_rename (ρ τ : Nat → Nat) (t : Term S) :
    rename ρ (rename τ t) = rename (ρ ∘ τ) t := by
  induction t generalizing ρ τ with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [rename, ihf, iha]
  | lam _ _ ihA iht => simp [rename, ihA, iht, liftRen_comp]
  | pi _ _ ihA ihB => simp [rename, ihA, ihB, liftRen_comp]

/-- Lifting the identity substitution `bvar` yields `bvar`. -/
@[simp, scoped grind =] theorem liftSub_bvar : liftSub (@bvar S) = bvar := by
  funext n
  cases n <;> rfl

/-- Substituting each variable by itself leaves every term unchanged. -/
@[simp, scoped grind =] theorem subst_bvar (t : Term S) : subst bvar t = t := by
  induction t with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [subst, ihf, iha]
  | lam _ _ ihA iht => simp [subst, ihA, iht]
  | pi _ _ ihA ihB => simp [subst, ihA, ihB]

/-- Applying a substitution after a renaming precomposes the substitution with the renaming. -/
@[scoped grind =] theorem subst_rename (σ : Nat → Term S) (ρ : Nat → Nat) (t : Term S) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  have hl : ∀ (σ : Nat → Term S) (ρ : Nat → Nat),
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ) := by
    intro σ ρ
    funext n
    cases n <;> rfl
  induction t generalizing σ ρ with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [subst, rename, ihf, iha]
  | lam _ _ ihA iht => simp [subst, rename, ihA, iht, hl]
  | pi _ _ ihA ihB => simp [subst, rename, ihA, ihB, hl]

/-- Renaming a substituted term renames each image of the substitution. -/
@[scoped grind =] theorem rename_subst (ρ : Nat → Nat) (σ : Nat → Term S) (t : Term S) :
    rename ρ (subst σ t) = subst (fun n => rename ρ (σ n)) t := by
  have hl : ∀ (ρ : Nat → Nat) (σ : Nat → Term S),
      (fun n => rename (liftRen ρ) (liftSub σ n)) =
        liftSub (fun n => rename ρ (σ n)) := by
    intro ρ σ
    funext n
    cases n with
    | zero => rfl
    | succ n => simp only [liftSub_succ, rename_rename]; rfl
  induction t generalizing σ ρ with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [subst, rename, ihf, iha]
  | lam _ _ ihA iht => simp [subst, rename, ihA, iht, hl]
  | pi _ _ ihA ihB => simp [subst, rename, ihA, ihB, hl]

/-- A lifted substitution commutes with weakening by `Nat.succ`. -/
@[scoped grind =] theorem subst_liftSub_rename (σ : Nat → Term S) (t : Term S) :
    subst (liftSub σ) (rename Nat.succ t) = rename Nat.succ (subst σ t) := by
  rw [subst_rename, rename_subst]
  rfl

/-- Sequential capture-avoiding substitutions compose into a single substitution. -/
@[scoped grind =] theorem subst_subst (σ τ : Nat → Term S) (t : Term S) :
    subst σ (subst τ t) = subst (fun n => subst σ (τ n)) t := by
  have hl : ∀ (σ τ : Nat → Term S),
      (fun n => subst (liftSub σ) (liftSub τ n)) =
        liftSub (fun n => subst σ (τ n)) := by
    intro σ τ
    funext n
    cases n with
    | zero => rfl
    | succ n => exact subst_liftSub_rename σ (τ n)
  induction t generalizing σ τ with
  | sort _ | bvar _ => rfl
  | app _ _ ihf iha => simp [subst, ihf, iha]
  | lam _ _ ihA iht => simp [subst, ihA, iht, hl]
  | pi _ _ ihA ihB => simp [subst, ihA, ihB, hl]

/-- Substituting variables according to `ρ` agrees with `rename ρ`. -/
theorem subst_eq_rename (ρ : Nat → Nat) (t : Term S) :
    subst (fun n => bvar (ρ n)) t = rename ρ t := by
  exact (subst_rename bvar ρ t).symm.trans (subst_bvar _)

/-- Instantiating a weakened term cancels the shift and ignores the argument. -/
@[simp, scoped grind =] theorem instantiate_rename_succ (t a : Term S) :
    instantiate (rename Nat.succ t) a = t := by
  simp only [instantiate, subst_rename]
  exact subst_bvar t

/-- Variable renaming distributes over beta instantiation. -/
@[scoped grind =] theorem rename_instantiate (ρ : Nat → Nat) (t a : Term S) :
    rename ρ (instantiate t a) =
      instantiate (rename (liftRen ρ) t) (rename ρ a) := by
  simp only [instantiate, rename_subst, subst_rename]
  congr 1
  funext n
  cases n <;> rfl

/-- Capture-avoiding substitution distributes over beta instantiation. -/
@[scoped grind =] theorem subst_instantiate (σ : Nat → Term S) (t a : Term S) :
    subst σ (instantiate t a) =
      instantiate (subst (liftSub σ) t) (subst σ a) := by
  simp only [instantiate, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => exact (instantiate_rename_succ (σ n) (subst σ a)).symm

end Term

end Cslib.LambdaCalculus.PureTypeSystem
