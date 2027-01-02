/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec
public import CslibFrontier.Computability.PRAM.Tables
import CslibFrontier.Computability.PRAM.IndexedRead

/-!
# Terms over tables

A `TableTerm` computes with constants, lookups, binary operations, comparisons and
conditionals. Its value `TableTerm.den` depends only on the table view, independently
of the placement of the tables in memory.

## Main results

`Tables.Holds.evaluates` proves that a safe term evaluates to its denotation
on any addressable layout holding the view, within its step and register bounds.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits BinOp)

variable {M w : ℕ}

/-- Terms over tables named by `ι`. -/
inductive TableTerm (ι : Type*) where
  /-- A constant. -/
  | lit (n : ℕ)
  /-- The entry of table `a` at the index `i`. -/
  | get (a : ι) (i : TableTerm ι)
  /-- A binary operation of the machine. -/
  | bin (op : BinOp) (s t : TableTerm ι)
  /-- One if `s < t`, else zero. -/
  | lt (s t : TableTerm ι)
  /-- One if `s = t`, else zero. -/
  | eq (s t : TableTerm ι)
  /-- `s` if `c` is not zero, else `t`. -/
  | ite (c s t : TableTerm ι)

variable {ι : Type*} {len : ι → ℕ}

namespace TableTerm

/-- The value of a term when table `a` holds `ρ a x` at index `x`. A lookup outside a
table returns whatever `ρ` has there; `Safe` excludes it. -/
@[expose] def den (ρ : ι → ℕ → ℕ) : TableTerm ι → ℕ
  | lit n => n
  | get a i => ρ a (den ρ i)
  | bin op s t => op.eval (den ρ s) (den ρ t)
  | lt s t => if den ρ s < den ρ t then 1 else 0
  | eq s t => if den ρ s = den ρ t then 1 else 0
  | ite c s t => if den ρ c = 0 then den ρ t else den ρ s

/-- Compile a lookup at a literal index to a fixed address. Only dynamic
indices need an addition at run time. -/
def compile (base : ι → ℕ) : TableTerm ι → Expr
  | lit n => .literal n
  | get a i => match i with
    | lit j => .load (.literal (base a + j))
    | _ => .readIndexed (base a) (compile base i)
  | bin op s t => .bin op (compile base s) (compile base t)
  | lt s t => .less (compile base s) (compile base t)
  | eq s t => .equal (compile base s) (compile base t)
  | ite c s t => .select (compile base c) (compile base s) (compile base t)

/-- Every lookup that is performed is inside its table, and every constant, every result
of a binary operation and the result one of an equality test fit a word. Only the
selected arm of a conditional is checked. -/
@[expose] def Safe (len : ι → ℕ) (w : ℕ) (ρ : ι → ℕ → ℕ) : TableTerm ι → Prop
  | lit n => Fits w n
  | get a i => Safe len w ρ i ∧ den ρ i < len a
  | bin op s t => Safe len w ρ s ∧ Safe len w ρ t ∧ Fits w (op.eval (den ρ s) (den ρ t))
  | lt s t => Safe len w ρ s ∧ Safe len w ρ t
  | eq s t => Safe len w ρ s ∧ Safe len w ρ t ∧ Fits w 1
  | ite c s t => Safe len w ρ c ∧ if den ρ c = 0 then Safe len w ρ t else Safe len w ρ s

/-- A bound on the instructions of the compiled term. -/
@[expose] def steps : TableTerm ι → ℕ
  | lit _ => 1
  | get _ i => match i with
    | lit _ => 2
    | _ => steps i + 3
  | bin _ s t => steps s + steps t + 1
  | lt s t => steps s + steps t + 1
  | eq s t => steps s + steps t + 1
  | ite c s t => steps c + 1 + max (steps s) (steps t)

/-- A bound on the local words of the compiled term. -/
@[expose] def registers : TableTerm ι → ℕ
  | lit _ => 1
  | get _ i => max (registers i) 2
  | bin _ s t => max (registers s) (registers t + 1)
  | lt s t => max (registers s) (registers t + 1)
  | eq s t => max (registers s) (registers t + 1)
  | ite c s t => max (registers c) (max (registers s) (registers t))

end TableTerm

namespace Tables

variable {T : Tables len M}

/-- **A safe term evaluates to its value** on every memory that holds the tables. -/
theorem Holds.evaluates {ρ : ι → ℕ → ℕ} {memory : Memory M w} (holds : T.Holds ρ memory)
    (width : M ≤ 2 ^ w) {t : TableTerm ι} (safe : t.Safe len w ρ) :
    Evaluates memory (t.compile fun a => (T.block a).base) (t.den ρ) t.steps t.registers := by
  induction t with
  | lit n => exact Evaluates.literal memory safe
  | get a i ih =>
    let j : Fin (len a) := ⟨i.den ρ, safe.2⟩
    have fit := Fin.val_lt_of_le ((T.block a).cell j) width
    rw [TableTerm.den, ← holds a j]
    have h := (ih safe.1).readIndexed (addr := (T.block a).cell j) rfl fit
    cases i with
    | lit k => exact (Evaluates.readAt _ _ fit).mono le_rfl (le_max_left ..)
    | _ => exact h
  | bin op s t ihs iht => exact (ihs safe.1).bin (iht safe.2.1) safe.2.2
  | lt s t ihs iht => exact (ihs safe.1).less (iht safe.2)
  | eq s t ihs iht => exact (ihs safe.1).equal (iht safe.2.1) safe.2.2
  | ite c s t ihc ihs iht =>
    refine (ihc safe.1).select ?_
    have hsafe := safe.2
    by_cases hc : c.den ρ = 0
    · simp only [TableTerm.den, hc, ↓reduceIte] at hsafe ⊢
      exact (iht hsafe).mono (le_max_right _ _) (le_max_right _ _)
    · simp only [TableTerm.den, hc, ↓reduceIte] at hsafe ⊢
      exact (ihs hsafe).mono (le_max_left _ _) (le_max_left _ _)

end Tables

end Cslib.PRAM
