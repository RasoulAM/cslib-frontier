/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies with varying sources that a load can bring down)

import CslibFrontier.Languages.Electrical.SupplyFloorRangeFailure

/-! # Tests for supplies with varying sources that a load can bring down

An invented source behind 3 Ω, with 220 µF at the load and a floor of 4.5 V.

* **A rest state below the floor** refutes the conclusion for all sources in a range that has the
  constant one of the certificate, with and without steps of the load.
* **A load that steps above its peak**, with a series resistance of the capacitor, refutes the
  statement for loads that may jump (`jumps = true`). This certificate does not refute the one for
  `jumps = false`, since a piece starts above the peak. Whether another trajectory does is not
  decided here.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyFloorRangeFailure

open Cslib.Electrical

/-- The source is the input port. -/
def supply : Netlist where
  nodes := 2
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 3⟩,
    ⟨2, 0, .capacitor (11 / 50000)⟩]

/-- At 6 V a constant load of 23/45 A keeps the voltage at 67/15 V. It draws 1541/675 W, below the
limit of 2.3 W in the example that follows. -/
def atRest : SupplyFailureCert :=
  ⟨23 / 45, [6, 67 / 15, -23 / 45, 23 / 45, 0, 23 / 45],
    [⟨1, [[6], [67 / 15], [-23 / 45], [23 / 45], [], [23 / 45]]⟩], 0⟩

/-- **The supply does not hold up** for sources between 5.9 V and 6 V. -/
example (jumps : Bool) :
    ¬supply.HoldsUpWithin 2 0 ⟨9 / 2, 0, 0, 23 / 10⟩ [⟨59 / 10, 6⟩] jumps := by
  refine (SupplyFailureCert.dropsWithin_of_check (cert := atRest) (u := [6]) (by decide +kernel)
    (fun j => ?_) (.inr (by decide +kernel))).not_holdsUpWithin
  have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.is_lt
  simp only [hj]
  constructor <;> norm_num

/-- The same with a series resistance of 0.1 Ω. -/
def real : Netlist where
  nodes := 3
  inputs := 0
  branches := [⟨1, 0, .voltageSource 6 none⟩, ⟨1, 2, .resistor 3⟩, ⟨2, 3, .resistor (1 / 10)⟩,
    ⟨3, 0, .capacitor (11 / 50000)⟩]

/-- A load that steps from 0 to 31 A. The voltage falls at once to 3 V, so the load then draws 93 W,
below the limit of 100 W in the example that follows. -/
def step : SupplyFailureCert :=
  ⟨0, [6, 6, 6, 0, 0, 0, 0, 0],
    [⟨11 / 500000, [[6], [3, -3], [6, -3], [-1, -1], [1, 1], [-30], [-30], [31, 1]]⟩], 0⟩

example : ¬real.HoldsUpWithin 2 0 ⟨9 / 2, 0, 0, 100⟩ [] true :=
  (SupplyFailureCert.dropsWithin_of_check (cert := step) (u := []) (by decide +kernel)
    (fun j => j.elim0) (.inl rfl)).not_holdsUpWithin

/-- It steps above the peak, 200/9 A. -/
example : step.startsWithin real ⟨9 / 2, 0, 0, 100⟩ = false := by decide +kernel

end CslibFrontierTests.SupplyFloorRangeFailure
