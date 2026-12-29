/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit.Semantics
public import CslibFrontier.Languages.Electrical.RatInterval

/-!
# Ranges of the input signals of a netlist

A source of a netlist whose value is not fixed is an input port, and a requirement that must hold
for every value of the source declares a range for it.

## Main definitions

* `Cslib.Electrical.SignalRange`: the range of an input, a `Cslib.Electrical.RatInterval`.
* `Cslib.Electrical.Netlist.InputsWithin`: the inputs of a netlist are in their ranges.
-/

public section

namespace Cslib.Electrical

/-- The range of an input signal: a rational interval. -/
abbrev SignalRange := RatInterval

namespace Netlist

/-- The input values `v` are in the ranges `U`, one per port of `c`. A port without a range is at
`0`. -/
@[expose] def InputsWithin (c : Netlist) (U : List SignalRange) (v : Fin c.inputs → ℝ) : Prop :=
  ∀ j : Fin c.inputs, v j ∈ (U.getD j default).toSet

end Netlist

end Cslib.Electrical
