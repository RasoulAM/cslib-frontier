/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis

/-!
# Nonlinear cost over the Zhegalkin basis

The basis-independent weight counts precisely the conjunctions in a Zhegalkin program.
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

/-- In the Zhegalkin basis, precisely conjunction is nonaffine, so the native nonlinear cost
equals the existing conjunction-gate cost. -/
@[simp] theorem nonlinearCost_eq_andCost : nonlinearCost interpretation = andCost := by
  funext op
  cases op with
  | one => exact nonlinearCost_full_con (k := 2) true
  | xor => exact nonlinearCost_fullBinaryXor
  | and => exact nonlinearCost_fullBinaryAnd

end Cslib.Circuits.Boolean.Zhegalkin
