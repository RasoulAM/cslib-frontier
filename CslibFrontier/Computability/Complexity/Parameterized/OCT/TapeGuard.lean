/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RestartBudget
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Isolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Tactic.PolyTime

/-!
# A polynomial-time restart test for OCT

Compare the full threshold with the available fuel on a deterministic multitape machine.
Powers of two and the binomial coefficient stay in binary. For the block length, converting
the binary quotient back to unary is safe because the block has at most `k + 1` elements.

## Main results

* `Cslib.Complexity.OCT.Isolation.grid_le_budget` relates the cubic grid to the isolation budget.
* `Cslib.Complexity.OCT.computableInPolyTime_restartTest` certifies the exact comparison.

## References

Adapted from SiliconRaven's [OCT/TapeGuard.lean][original] and [OCT/Envelope.lean][envelope].

[envelope]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Envelope.lean

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeGuard.lean
-/

public section

namespace Cslib.Complexity.OCT

/-- A common budget for a cubic grid and the associated family of isolating weights. -/
@[expose] def Isolation.budget (c k : ℕ) :=
  2 + c * (k + 1) ^ 3 + 2 ^ (13 * Isolation.width c k * (Isolation.width c k + 1))

/-- A single budget covers both the grid length and the isolation bound. -/
theorem Isolation.grid_le_budget {c k L : ℕ} (h : L ≤ c * (k + 1) ^ 3) :
    L ≤ Isolation.budget c k ∧ Isolation.bound L ≤ Isolation.budget c k := by
  have hb := Isolation.bound_le (Isolation.width_spec h)
  unfold Isolation.budget
  omega

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Operands of the restart test for a single schedule index. -/
structure RestartInput where
  /-- The deletion budget. -/
  k : ℕ
  /-- The encoded instance length. -/
  inputLength : ℕ
  /-- The coefficient in the cubic bound on the isolation grid. -/
  c : ℕ
  /-- The schedule index used to determine the block length. -/
  index : ℕ
  /-- The available fuel, compared inclusively with the threshold. -/
  fuel : ℕ

/-- The right-associated framed tuple `(k, inputLength, c, index, fuel)`, all five fields unary. -/
enc_structure encRestartInput : RestartInput where
  k : encUnary,
  inputLength : encUnary,
  c : encUnary,
  index : encUnary,
  fuel : encUnary

-- The four delimiters and the unary words agree with the original packed operands.
private example (x : RestartInput) :
    encRestartInput x =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (x.k, x.inputLength, x.c, x.index, x.fuel) := rfl

/-- A deterministic multitape machine decides whether the full restart threshold fits the fuel
in time polynomial in the length of the five encoded operands. -/
theorem computableInPolyTime_restartTest :
    ComputableInPolyTime (fun x : RestartInput => decide
      (Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel))
      encRestartInput encBool := by
  have hm : ComputableInPolyTime (fun x : RestartInput => x.k + 1)
      encRestartInput encUnary := by polytime
  have hq : ComputableInPolyTime (fun x : RestartInput => Rates.block (x.k + 1) x.index)
      encRestartInput encNat := by
    simp only [Rates.block, Nat.ceilDiv_eq_add_pred_div]
    polytime
  have hb : ComputableInPolyTime (fun x : RestartInput => Rates.block (x.k + 1) x.index)
      encRestartInput encUnary := by
    apply (binary_min_unary' hm hq).of_enc_eq
    intro x
    exact congrArg encUnary (min_eq_right (Rates.block_bounds (i := x.index)
      (Nat.succ_pos x.k)).2.1).symm
  have hw : ComputableInPolyTime (fun x : RestartInput => Isolation.width x.c x.k)
      encRestartInput encUnary := by
    unfold Isolation.width
    polytime
  simp only [Resources.base, Dimension.d, Isolation.budget, pow_two]
  apply binary_le'
  · polytime
  · polytime

end Cslib.Complexity.OCT
