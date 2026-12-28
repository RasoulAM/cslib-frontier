/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature

/-!
# Depth of a stored polymorphic instance

All arrow descriptors in a copied slot are reachable from its root.
The other rows are leaves. Consequently, when a slot admits an instance,
it has a valuation no deeper anywhere than that instance itself. This
is stronger than bounding only the depth of the designated root.

## Main results

* `Signature.Live.bounded` controls the entire slot, even the padding.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

namespace Signature

variable {s : Signature} {Base : Type u} {X : Type v}

private theorem Reachable.depth_le {i : Fin s.size} (hi : s.Reachable i)
    {τ : Fin s.size → Mono Base X} (h : s.Holds τ) :
    (τ i).arrowDepth ≤ (τ s.root).arrowDepth := by
  induction hi with
  | root => exact le_rfl
  | child hj edge choice ih =>
    rw [h _ hj _ _ edge, Ty.arrowDepth] at ih
    rcases choice with rfl | rfl <;> omega

theorem Live.bounded (live : s.Live) {a : Mono Base X} (adm : s.Admits a) :
    ∃ τ, s.edges.Holds τ ∧ τ s.root = a ∧ ∀ i, (τ i).arrowDepth ≤ a.arrowDepth := by
  classical
  obtain ⟨τ, ok, rfl⟩ := adm
  let σ i := if s.Reachable i then τ i else τ s.root
  refine ⟨σ, ?_, ite_eq_left .root, fun i => ?_⟩
  · intro i j k edge
    have here := live i (by simp [edge])
    have left := Reachable.child here edge (c := j) (.inl rfl)
    have right := Reachable.child here edge (c := k) (.inr rfl)
    simp only [σ, ite_eq_left here, ite_eq_left left, ite_eq_left right, ok _ here _ _ edge]
  · unfold σ
    split
    · exact Reachable.depth_le (by assumption) ok
    · exact le_rfl

end Signature

end Cslib.LambdaCalculus.HindleyMilner
