/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Rat.Defs

/-!
# Fractran

A Fractran program [Conway1987] is a finite list of positive fractions `f₁/g₁, …, f_k/g_k` in
lowest terms. From a positive integer `n`, a step uses the first fraction whose denominator
divides `n` and moves to `fᵢ n / gᵢ`; when no denominator divides `n`, `n` has no step. We take the
fractions as positive rationals, so that they are in lowest terms by construction.

The *first-return set* of a program is the set of `e` such that the run from `2 ^ e` reaches a
power of two after at least one step (`Fractran.firstReturnSet`). Conway shows that every partial
computable function is computed by a Fractran program in the sense that the run from `2 ^ e` next
reaches `2 ^ (f e)`; in particular first-return sets can be `Σ₁`-hard.

## Main definitions

* `Cslib.Machines.Fractran`: Fractran programs.
* `Cslib.Machines.Fractran.step`: a step, in the form of Mathlib's `StateTransition`.
* `Cslib.Machines.Fractran.firstReturnSet`: inputs whose run returns to a power of two.

## References

* [J. H. Conway, *FRACTRAN: a simple universal programming language for arithmetic*][Conway1987]
-/

public section

namespace Cslib.Machines

/-- A Fractran program: a list of positive rational numbers. -/
structure Fractran where
  /-- The fractions, tried in order. -/
  fractions : List ℚ
  /-- Every fraction is positive. -/
  pos : ∀ q ∈ fractions, 0 < q

namespace Fractran

variable (P : Fractran)

/-- One step from `n`: multiply by the first fraction whose denominator divides `n`. -/
@[expose] def step (n : ℕ) : Option ℕ :=
  (P.fractions.find? fun q => q.den ∣ n).map fun q => n / q.den * q.num.natAbs

/-- The first-return set: the `e` whose run from `2 ^ e` reaches a power of two after at least
one step. -/
@[expose] def firstReturnSet : Set ℕ :=
  {e | ∃ m, StateTransition.Reaches₁ P.step (2 ^ e) (2 ^ m)}

@[simp] theorem mem_firstReturnSet {e : ℕ} :
    e ∈ P.firstReturnSet ↔ ∃ m, StateTransition.Reaches₁ P.step (2 ^ e) (2 ^ m) := Iff.rfl

end Fractran

end Cslib.Machines
