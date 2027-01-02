/-
Copyright (c) 2026 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Signed threshold conversion for SBP

The ordinary and oracle SBP inclusions in A₀PP use the same pointwise conversion from a
natural count and threshold to a signed gap and threshold.

## Main results

* `Cslib.Complexity.sbp_to_a0pp_bounds`: the strict inequalities for the doubled count.
-/

public section

namespace Cslib.Complexity

/-- Doubling an SBP count and using the signed cutoff `2 * k - 1` gives the strict
A₀PP inequalities, including when a member attains the SBP cutoff. -/
theorem sbp_to_a0pp_bounds {p : Prop} {f k : ℕ}
    (h : (p → k ≤ f) ∧ (¬ p → 2 * f < k)) :
    (p → 2 * (k : ℤ) - 1 < ((f + f : ℕ) : ℤ)) ∧
      (¬ p → 0 ≤ ((f + f : ℕ) : ℤ) ∧ 2 * ((f + f : ℕ) : ℤ) < 2 * (k : ℤ) - 1) := by
  constructor
  · intro hp
    have := h.1 hp
    omega
  · intro hp
    have := h.2 hp
    omega

end Cslib.Complexity
