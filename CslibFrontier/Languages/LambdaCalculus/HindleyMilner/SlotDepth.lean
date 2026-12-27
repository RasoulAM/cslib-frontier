/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Slot
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim

/-!
# Depth of a stored polymorphic instance

All arrow descriptors in a copied slot are reachable from its root.
The other rows are leaves. Consequently, when a slot admits an instance,
it has a valuation no deeper anywhere than that instance itself. This
is stronger than bounding only the depth of the designated root.

## Main results

* `Slot.save_live` proves reachability of every stored arrow.
* `Signature.Live.bounded` controls the entire slot, even the padding.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

namespace Signature

variable {s t : Signature} {Base : Type u} {X : Type v}

/-- Unreachable positions are inert leaves. -/
@[expose] def Live (s : Signature) : Prop :=
  ∀ i, s.edges i ≠ none → s.Reachable i

private theorem Reachable.map {i : Fin s.size} (hi : s.Reachable i) (f : Fin s.size → Fin t.size)
    (root : f s.root = t.root)
    (step : ∀ x y z, s.edges x = some (y, z) → t.edges (f x) = some (f y, f z)) :
    t.Reachable (f i) := by
  induction hi with
  | root => rw [root]; exact .root
  | child _ edge choice ih =>
    exact .child ih (step _ _ _ edge) (choice.imp (congrArg f) (congrArg f))

theorem trim_reachable (s : Signature) (i : Fin s.trim.size) : s.trim.Reachable i := by
  have reachable := (s.reachable_iff _).mpr ⟨i, rfl⟩
  generalize eq : s.origin i = v at reachable
  induction reachable generalizing i with
  | root =>
    rw [s.origin.injective (eq.trans s.origin_root.symm)]
    exact .root
  | @child j _ _ _ hj edge choice ih =>
    obtain ⟨k, rfl⟩ := (s.reachable_iff _).mp hj
    rw [← s.origin_edges] at edge
    obtain ⟨⟨x, y⟩, e, pair⟩ := Option.map_eq_some_iff.mp edge
    cases pair
    rw [← eq] at choice
    exact .child (ih k rfl) e (choice.imp (fun h => s.origin.injective h)
      (fun h => s.origin.injective h))

private theorem Reachable.depth_le {i : Fin s.size} (hi : s.Reachable i)
    {τ : Fin s.size → Mono Base X} (h : s.edges.Holds τ) :
    (τ i).arrowDepth ≤ (τ s.root).arrowDepth := by
  induction hi with
  | root => exact le_rfl
  | child _ edge choice ih =>
    rw [h _ _ _ edge, Ty.arrowDepth] at ih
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
    simp only [σ, ite_eq_left here, ite_eq_left left, ite_eq_left right, ok _ _ _ edge]
  · unfold σ
    split
    · exact Reachable.depth_le (by assumption) ok
    · exact le_rfl

end Signature

namespace Slot

variable {b : ℕ}

theorem blank_live (b : ℕ) : (blank b).signature.Live :=
  fun _ edge => (edge rfl).elim

theorem save_live {s : Signature} (fits : s.trim.size ≤ b + 1) :
    (save s.trim fits).signature.Live := by
  let swap := Equiv.swap (s.trim.root.castLE fits) (0 : Fin (b + 1))
  let f := swap ∘ Fin.castLE fits
  have root : f s.trim.root = 0 := by simp [f, swap]
  have step (i j k) (h : s.trim.edges i = some (j, k)) :
      (save s.trim fits).edges (f i) = some (f j, f k) := by
    have undo : swap (f i) = i.castLE fits := by simp [f, swap]
    rw [save_edges]
    dsimp only
    erw [undo, Signature.pad_edges, h]
    rfl
  intro i edge
  change Fin (b + 1) at i
  change (save s.trim fits).edges i ≠ none at edge
  by_cases hi : (swap i).val < s.trim.size
  · let j : Fin s.trim.size := ⟨_, hi⟩
    have cast : j.castLE fits = swap i := rfl
    have eq : f j = i := by simp [f, cast, swap]
    rw [← eq]
    exact (s.trim_reachable j).map (t := (save s.trim fits).signature) f root step
  · rw [save_edges] at edge
    simp only [swap] at hi
    simp [Signature.pad, hi] at edge

end Slot

end Cslib.LambdaCalculus.HindleyMilner
