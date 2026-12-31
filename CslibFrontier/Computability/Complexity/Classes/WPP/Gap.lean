/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Complementing a wide gap

`gap_compl_spec` is the pointwise complement calculation shared by ordinary, length-dependent,
and oracle wide gaps. It does not depend on a model of computation.
-/

public section

namespace Cslib.Complexity

/-- Subtracting a zero-or-target gap from its nonzero target exchanges its two values. -/
theorem gap_compl_spec {g f : ℤ} {P : Prop} (hn : f ≠ 0) (hr : g = 0 ∨ g = f)
    (hP : P ↔ g = f) : (f - g = 0 ∨ f - g = f) ∧ (¬P ↔ f - g = f) := by
  rcases hr with rfl | rfl <;> simp [hP, hn.symm]

end Cslib.Complexity
