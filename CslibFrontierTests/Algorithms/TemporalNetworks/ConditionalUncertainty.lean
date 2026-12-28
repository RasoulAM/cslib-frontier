/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
meta import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker

/-!
# Executable regression tests for `CSTNU.isControllable`

Compiled `#guard` checks exercising `CSTNU.isControllable` and `CSTNU.isControllableDirect` on:

* well-formed controllable and uncontrollable networks (`some true` and `some false`, plus
  agreement with `CSTNU.isControllableDirect`);
* all five isolated `CSTNU.WellFormed` failure modes (`0 = lower < upper`, `upper < lower`,
  duplicate `obs`, duplicate `tgt`, and `obs p = tgt k`), each returning `none`.

Theorem-level boundary witnesses (including the constructive `0 = lower` strategy, vacuous
`upper < lower` controllability, and the `g = 0` scaling counterexample) live beside the checker
as `private example`s in `ConditionalUncertainty.Checker`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty

open Cslib.Algorithms.TemporalNetworks

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and deadline
`t(1) ≤ t(0) + 2` (`isControllable = some true`). -/
def deadlineControllable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((2 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and impossible
deadline `t(1) ≤ t(0) + 1` (`isControllable = some false`). -/
def deadlineUncontrollable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((1 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 3-vertex, 1-proposition, 1-link network with proposition `0` observed at `0` and
branching constraint on vertex `2`. -/
def condControllable : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if x = 1 ∧ y = 2 ∧ l 0 = some true then (0 : WithTop ℤ)
    else if x = 0 ∧ y = 2 ∧ l 0 = some false then (0 : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- 5-vertex, 0-proposition, 2-link network over `ℤ` with non-empty `[0, 1]` duration intervals
(`0 = lower < upper`, injective `obs`, injective `tgt`, `obs_ne_tgt`) violating `0 < lower`. -/
def overlapZ : CSTNU (Fin 5) (Fin 0) (Fin 2) ℤ where
  zero := 4
  obs := Fin.elim0
  con x y _ :=
    if x = 2 ∧ y = 0 then (-1 : ℤ)
    else if x = 3 ∧ y = 2 then (1 : ℤ)
    else ⊤
  act := ![1, 0]
  tgt := ![2, 3]
  lower := ![0, 0]
  upper := ![1, 1]

/-- 2-vertex, 0-proposition, 1-link network with inverted bounds `lower = 3 > 1 = upper`. -/
def invertedLinkCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![3]
  upper := ![1]

/-- Ill-formed network where two distinct propositions share observation vertex `1`. -/
def dupObsCSTNU : CSTNU (Fin 2) (Fin 2) (Fin 0) ℤ where
  zero := 0
  obs := ![1, 1]
  con _ _ _ := ⊤
  act := Fin.elim0
  tgt := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Ill-formed network where two distinct contingent links share target vertex `1`. -/
def dupTgtCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 2) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0, 0]
  tgt := ![1, 1]
  lower := ![1, 1]
  upper := ![2, 2]

/-- Ill-formed network where proposition `0` is observed at contingent target vertex `1`. -/
def obsEqTgtCSTNU : CSTNU (Fin 2) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![1]
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

#guard deadlineControllable.isControllable == some true
#guard deadlineControllable.isControllableDirect == true
#guard deadlineUncontrollable.isControllable == some false
#guard deadlineUncontrollable.isControllableDirect == false
#guard condControllable.isControllable == some true

#guard overlapZ.isControllable == none
#guard invertedLinkCSTNU.isControllable == none
#guard dupObsCSTNU.isControllable == none
#guard dupTgtCSTNU.isControllable == none
#guard obsEqTgtCSTNU.isControllable == none

end CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty
