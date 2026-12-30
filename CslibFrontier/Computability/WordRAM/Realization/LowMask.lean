/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Overflow-Free Low-Bit Mask `Memory.Prog` Primitive

Provides `lowMaskProg`, a zero-memory-cost (`memoryCost = 0`) pure-register `Memory.Prog`
computing `2 ^ k - 1` for `0 ≤ k ≤ w` without underflow at `k = 0` or Word-RAM overflow at
`k = w` (including at `w = 0`), together with its `Memory.spec` equations and frontier-bounded
`RealizesBounded .exact` certificates.

## Main definitions

* `Cslib.WordRAM.Realization.lowMaskProg`: pure `Memory.Prog` computing `2 ^ k - 1` as `0` when
  `k = 0` and `(1 <<< (k - 1)) + ((1 <<< (k - 1)) - 1)` otherwise.

## Main results

* `Cslib.WordRAM.Realization.lowMaskProg_eq_pure`: `lowMaskProg k` equals `pure (2 ^ k - 1)`.
* `Cslib.WordRAM.Realization.clientResult_lowMaskProg`,
  `Cslib.WordRAM.Realization.clientState_lowMaskProg`,
  `Cslib.WordRAM.Realization.memoryCost_lowMaskProg`,
  `Cslib.WordRAM.Realization.validHistory_lowMaskProg`: `Memory.spec` result, state, cost, and
  unconditional history-admissibility lemmas for `lowMaskProg`.
* `Cslib.WordRAM.Realization.realizesBounded_lowMaskProg`: parameter-free `RealizesBounded .exact`
  (`¬ReadsWidth`) certificate for `lowMaskProg` on `k ≤ w`.
* `Cslib.WordRAM.Realization.realizesBounded_lowMask`: `RealizesBounded .exact` certificate for
  `fun k => (pure (2 ^ k - 1) : Memory.Prog ℕ)` on `k ≤ w`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure Cslib.DataStructure.Memory

/-- Overflow-free low-bit mask `2 ^ k - 1` in `Memory.Prog` for every `0 ≤ k ≤ w` (including
`k = 0`, `k = w`, and `w = 0`). -/
def lowMaskProg (k : ℕ) : Memory.Prog ℕ :=
  if k = 0 then pure 0
  else pure ((1 <<< (k - 1)) + ((1 <<< (k - 1)) - 1))

/-- `lowMaskProg k` equals `pure (2 ^ k - 1)` in the pure `Memory.Prog` model. -/
theorem lowMaskProg_eq_pure (k : ℕ) :
    lowMaskProg k = pure (2 ^ k - 1) := by
  dsimp only [lowMaskProg]
  by_cases hk : k = 0
  · subst hk
    rfl
  · rw [ite_eq_right hk, Nat.two_pow_pred_add_sub_one (Nat.pos_of_ne_zero hk)]

/-- `lowMaskProg k` evaluates to `2 ^ k - 1` under `Memory.spec 0`. -/
@[simp] theorem clientResult_lowMaskProg (k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (lowMaskProg k) = 2 ^ k - 1 := by
  rw [lowMaskProg_eq_pure]
  rfl

/-- `lowMaskProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_lowMaskProg (k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (lowMaskProg k) = s := by
  rw [lowMaskProg_eq_pure]
  rfl

/-- `lowMaskProg` issues zero memory operations. -/
@[simp] theorem memoryCost_lowMaskProg (k : ℕ) (s : Memory.State) :
    memoryCost (lowMaskProg k) s = 0 := by
  rw [lowMaskProg_eq_pure]
  rfl

/-- `lowMaskProg` is unconditionally history-admissible at every word width `w`. -/
theorem validHistory_lowMaskProg {w : ℕ} (k : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lowMaskProg k)) := by
  rw [lowMaskProg_eq_pure]
  trivial

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `lowMaskProg` on
`0 ≤ k ≤ w`, valid at every width including `w = 0`. -/
theorem realizesBounded_lowMaskProg :
    RealizesBounded .exact lowMaskProg WordEncoding.encode WordEncoding.encode
      (fun w k _ => k ≤ w) (fun _ _ => 0) := by
  realize
  all_goals
    first
    | omega
    | (rw [Nat.shiftLeft_eq, Nat.one_mul]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, Nat.one_mul]
       exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
         (Nat.pow_le_pow_right (by decide) h))
    | (rw [Nat.two_pow_pred_add_sub_one (by omega)]
       exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos d) Nat.one_pos)
         (Nat.pow_le_pow_right (by decide) h))

/-- Exact-basis `RealizesBounded` certificate for `fun k => (pure (2 ^ k - 1) : Memory.Prog ℕ)` on
`0 ≤ k ≤ w`. Because `realize` skips matching on `pure`, callers invoking it via `realize` should
use a named `def` (such as `lowMaskProg` or `Store.lowMaskProg`). -/
theorem realizesBounded_lowMask :
    RealizesBounded .exact (fun k : ℕ => (pure (2 ^ k - 1) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w k _ => k ≤ w) (fun _ _ => 0) :=
  realizesBounded_lowMaskProg.congr lowMaskProg_eq_pure

end Cslib.WordRAM.Realization
