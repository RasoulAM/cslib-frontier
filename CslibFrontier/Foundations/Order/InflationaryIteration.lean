/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Order/Iterate.lean`)

public import CslibFrontier.Init
public import Mathlib.Order.Lattice

/-!
# Inflationary iteration of a monotone map

If the starting point lies below its image, taking the supremum of the current
value and its image at each step is the same as applying the map alone.
-/

public section

namespace Cslib.ForMathlib

/-- In the increasing iteration of a monotone map, the previous stage is
already contained in the image of that stage. -/
theorem succ_eq_map_of_succ_eq_sup {α : Type*} [SemilatticeSup α] {f : α → α}
    (hf : Monotone f) {w : ℕ → α} (h₀ : w 0 ≤ f (w 0))
    (hstep : ∀ n, w (n + 1) = w n ⊔ f (w n)) (n : ℕ) :
    w (n + 1) = f (w n) := by
  have hgrow (n : ℕ) : w n ≤ f (w n) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have hnext : w n ≤ w (n + 1) := (hstep n).symm ▸ le_sup_left
      calc
        w (n + 1) = f (w n) := (hstep n).trans (sup_eq_right.mpr ih)
        _ ≤ f (w (n + 1)) := hf hnext
  exact (hstep n).trans (sup_eq_right.mpr (hgrow n))

end Cslib.ForMathlib
