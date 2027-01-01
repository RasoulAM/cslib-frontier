/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol

/-! # Depth of deterministic communication protocols -/

public section

namespace Cslib.Communication.Protocol

/-- A zero-depth protocol is a single output leaf. -/
theorem depth_eq_zero_iff_exists_output {X Y Z : Type*} {p : Protocol X Y Z} :
    p.depth = 0 ↔ ∃ z, p = .output z := by
  cases p <;> simp

/-- With at most one bit, the shared output depends on at most one input. The sender
chooses between two fixed output leaves. A constant protocol can use either input. -/
theorem run_eq_left_or_right_of_depth_le_one {X Y Z : Type*} {p : Protocol X Y Z}
    (hp : p.depth ≤ 1) :
    (∃ f : X → Z, p.run = fun x _ => f x) ∨ (∃ g : Y → Z, p.run = fun _ y => g y) := by
  rcases p with z | ⟨send, p₀, p₁⟩ | ⟨send, p₀, p₁⟩
  · exact Or.inl ⟨fun _ => z, rfl⟩
  all_goals
    change max p₀.depth p₁.depth + 1 ≤ 1 at hp
    obtain ⟨z₀, rfl⟩ := depth_eq_zero_iff_exists_output.mp (by omega : p₀.depth = 0)
    obtain ⟨z₁, rfl⟩ := depth_eq_zero_iff_exists_output.mp (by omega : p₁.depth = 0)
  · exact Or.inl ⟨fun x => cond (send x) z₁ z₀, rfl⟩
  · exact Or.inr ⟨fun y => cond (send y) z₁ z₀, rfl⟩

end Cslib.Communication.Protocol
