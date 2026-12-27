/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.CheckNatIntervals

/-!
# Tests for `check_nat_intervals` and `Cslib.checkNatInterval_sound`

Regression tests verifying that `blocks`, `of`, and `depth` remain ordinary unreserved identifiers
when `CslibFrontier.Tactic.CheckNatIntervals` is imported, and exercising `check_nat_intervals`
(positive, empty-range, and failing-predicate cases) and `Cslib.checkNatInterval_sound`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.CheckNatIntervals

/-! ### Non-reserved tokens before and after `open Cslib` -/

private structure IntervalShape where
  blocks : ℕ
  of : ℕ
  depth : ℕ

example (blocks of depth : ℕ) :
    let s : IntervalShape := { blocks, of, depth }
    s.blocks + s.of + s.depth = blocks + of + depth :=
  rfl

open Cslib

example (blocks of depth : ℕ) (h : blocks = depth) :
    let s : IntervalShape := ⟨blocks, of, depth⟩
    s.blocks + s.of = s.depth + of := by
  dsimp only
  rw [h]

/-! ### `checkNatInterval_sound` -/

example (i : ℕ) (hi : i < 8) : decide (5 ≤ 5 + i ∧ 5 + i < 13) = true :=
  checkNatInterval_sound (fun n => decide (5 ≤ n ∧ n < 13)) 3 5 i hi (by decide +kernel)

example : checkNatInterval (fun n => decide (n < 12)) 3 5 = false := by
  decide +kernel

/-! ### `check_nat_intervals` command -/

private def inTwelve (n : ℕ) : Prop := n < 12

private instance (n : ℕ) : Decidable (inTwelve n) :=
  inferInstanceAs (Decidable (n < 12))

check_nat_intervals inTwelve_all for inTwelve with 3 blocks of depth 2

example : inTwelve 11 :=
  inTwelve_all ⟨11, by decide⟩

check_nat_intervals empty_all for (fun _ : ℕ => False) with 0 blocks of depth 2

example (n : Fin (0 * 2 ^ 2)) : False :=
  empty_all n

private def ltFive (n : ℕ) : Prop := n < 5

private instance (n : ℕ) : Decidable (ltFive n) :=
  inferInstanceAs (Decidable (n < 5))

/--
error: Tactic `decide` proved that the proposition
  checkNatInterval (fun i => decide (ltFive i)) 2 (1 * 2 ^ 2) = true
is false
-/
#guard_msgs in
check_nat_intervals ltFive_fail for ltFive with 2 blocks of depth 2

end CslibFrontierTests.Tactic.CheckNatIntervals
