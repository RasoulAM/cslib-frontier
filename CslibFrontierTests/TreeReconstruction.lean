/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (executable regression checks)

import CslibFrontier.Algorithms.Lean.TreeReconstruction.Recognition
meta import CslibFrontier.Algorithms.Lean.TreeReconstruction.Recognition
meta import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-! Executable checks for rational tree reconstruction. -/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.Algorithms.Lean.TreeReconstruction

private def roundTrip (d : ℕ → ℕ → ℚ) (s : List ℕ) : Bool :=
  match reconstruct d s with
  | none => false
  | some u => u.leaves.length == s.length &&
    s.all fun a => u.leaves.contains a && s.all fun b => u.pathLength a b == d a b

#guard (reconstruct (fun _ _ : ℕ => 0) []).isNone
#guard roundTrip (fun _ _ => 0) [7]
#guard roundTrip (fun _ _ => 0) [0, 1, 2]
#guard roundTrip (fun a b => |(a : ℚ) - b| / 2) [6, 1, 3, 0]
-- Two cherries separated by an internal edge of length three.
#guard roundTrip (fun a b => if a = b then 0 else if a / 2 = b / 2 then 2 else 5) [0, 2, 1, 3]

#guard (recognize (fun _ _ : ℕ => 0) [7]).failure.isNone
#guard (recognize (fun _ _ : ℕ => 0) [0, 1, 2]).checks == 81
#guard (recognize (fun a b : ℕ => |(a : ℚ) - b| / 2) [6, 1, 3, 0]).failure.isNone
#guard (recognize (fun _ _ : ℕ => 1) [0, 1]).checks == 1
#guard (recognize (fun a b : ℕ => if a < b then 1 else 0) [0, 1]).failure.isSome
#guard (recognize (fun a b : ℕ => if a = b then 0 else -1) [0, 1]).failure.isSome

-- Shortest-path distances on the four-cycle. Only the opposite pairs cost two.
private def cycleDist (a b : ℕ) : ℚ :=
  if a = b then 0 else if a % 2 = b % 2 then 2 else 1

#guard match recognize cycleDist [0, 1, 2, 3] with
  | ⟨n, some q⟩ => n == 40 && q.a == 0 && q.b == 2 && q.c == 1 && q.e == 3
  | _ => false
