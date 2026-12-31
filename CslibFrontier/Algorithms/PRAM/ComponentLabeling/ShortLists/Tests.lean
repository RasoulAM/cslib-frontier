/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Operations

/-!
# Boolean tests for list phases

Any nonzero word counts as true. Disjunction and conversion to a stored
Boolean both use the literal one.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

variable {m R w x y : ℕ} {ρ : View R} {e f g : Term R} {p q : Prop}

/-- A test computes a safe word that is nonzero exactly when the property holds. -/
@[expose] def Test (m w : ℕ) (ρ : View R) (e : Term R) (p : Prop) : Prop :=
  e.Safe (Segmented.rows (2 * m)) w ρ ∧ (e.den ρ ≠ 0 ↔ p)

/-- Conjunction of word tests. -/
@[expose] def both (e f : Term R) : Term R := .ite e f (.lit 0)

/-- Disjunction of word tests. -/
@[expose] def either (e f : Term R) : Term R := .ite e (.lit 1) f

/-- One or zero. -/
@[expose] def flag (e : Term R) : Term R := .ite e (.lit 1) (.lit 0)

namespace Test

theorem nz (h : Eval m w ρ e x) : Test m w ρ e (x ≠ 0) :=
  ⟨h.1, by rw [h.2]⟩

theorem lt (h : Eval m w ρ e x) (k : Eval m w ρ f y) :
    Test m w ρ (.lt e f) (x < y) :=
  ⟨(h.lt k).1, by rw [(h.lt k).2]; exact Nat.one_ne_zero.ite_ne_right_iff⟩

theorem cong (h : Test m w ρ e p) (he : p ↔ q) : Test m w ρ e q := ⟨h.1, h.2.trans he⟩

theorem choose (h : Test m w ρ e p) [Decidable p] (u : Eval m w ρ f x) (v : Eval m w ρ g y) :
    Eval m w ρ (.ite e f g) (if p then x else y) := by
  have he : Eval m w ρ e (e.den ρ) := ⟨h.1, rfl⟩
  split
  · rename_i pos
    exact he.yes (h.2.2 pos) u
  · rename_i neg
    exact he.no (not_not.1 (mt h.2.1 neg)) v

variable (one : WordRAM.Fits w 1)
include one

theorem eq (h : Eval m w ρ e x) (k : Eval m w ρ f y) :
    Test m w ρ (.eq e f) (x = y) := by
  have eval := h.eq k one
  exact ⟨eval.1, by rw [eval.2]; exact Nat.one_ne_zero.ite_ne_right_iff⟩

theorem zero (h : Eval m w ρ e x) : Test m w ρ (.eq e (.lit 0)) (x = 0) :=
  eq one h (.lit (Nat.two_pow_pos w))

omit one in
theorem and (h : Test m w ρ e p) (k : Test m w ρ f q) : Test m w ρ (both e f) (p ∧ q) := by
  classical
  have z := h.choose (f := f) (x := f.den ρ) ⟨k.1, rfl⟩ (.lit (Nat.two_pow_pos w))
  refine ⟨z.1, ?_⟩
  unfold both
  rw [z.2]
  by_cases hp : p <;> simp [hp, k.2]

theorem or (h : Test m w ρ e p) (k : Test m w ρ f q) : Test m w ρ (either e f) (p ∨ q) := by
  classical
  have z := h.choose (.lit one) (g := f) (y := f.den ρ) ⟨k.1, rfl⟩
  refine ⟨z.1, ?_⟩
  unfold either
  rw [z.2]
  by_cases hp : p <;> simp [hp, k.2]

theorem word (h : Test m w ρ e p) [Decidable p] :
    Eval m w ρ (flag e) (if p then 1 else 0) :=
  h.choose (.lit one) (.lit (Nat.two_pow_pos w))

end Test

theorem Good.read_row {k : ℕ} {a : Input} {ρ : View R} (G : Good m a k ρ)
    (W : PRAM.Segmented.Width (2 * m) w) (c : Cell) {i : ℕ} (hi : i < c.used m)
    (ready : c.level ≤ k) :
    Row m w ρ (read c i) (value m a c i) :=
  ⟨G.read_eval W c hi ready, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
