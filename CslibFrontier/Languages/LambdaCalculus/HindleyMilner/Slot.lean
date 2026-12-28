/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Pool
public import Mathlib.Logic.Equiv.Basic

/-!
# A fixed address for the root of a polymorphic instance

A use has room for `b+1` entries and always refers to entry zero. Put the
root there by exchanging two addresses, including all incoming references.
The caller's scoped rows can then be resolved before any signature is
available. The initial slot with no arrows admits every monotype.

## Main results

* `Slot.save_iff` preserves every root instance of a signature that fits.
* `Slot.save_edges` specifies the stored descriptors, including the root swap.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A live graph rooted at zero in a block with one root and `b` other rows.
Unreachable rows carry no arrow descriptors. -/
structure Slot (b : ℕ) where
  /-- Ordered child addresses. Leaves carry no descriptor. -/
  edges : Arrows (b + 1)
  /-- Unreachable positions carry no arrow descriptors. -/
  live : (⟨b + 1, 0, edges⟩ : Signature).Live

namespace Slot

variable {Base : Type u} {X : Type v} {a : Mono Base X} {b : ℕ}

/-- Read the slot as a signature. -/
@[expose] def signature (s : Slot b) : Signature := ⟨b + 1, 0, s.edges⟩

/-- Initial state for unresolved calls. -/
@[expose] def blank (b : ℕ) : Slot b :=
  ⟨fun _ => none, fun _ h => (h rfl).elim⟩

theorem blank_admits (b : ℕ) (a : Mono Base X) : (blank b).signature.Admits a :=
  ⟨fun _ => a, fun _ _ _ _ h => (by cases h), rfl⟩

/-- Fail-closed slot whose root points to itself, admitting no monotype. -/
@[expose] def reject (b : ℕ) : Slot b where
  edges i := if i = 0 then some (0, 0) else none
  live i h := by
    by_cases hi : i = 0
    · exact hi ▸ .root
    · simp [hi] at h

/-- The fail-closed rejection slot admits no monotype. -/
theorem reject_not_admits (b : ℕ) (a : Mono Base X) : ¬ (reject b).signature.Admits a := by
  rintro ⟨τ, ok, _⟩
  have h := ok (reject b).signature.root .root (reject b).signature.root (reject b).signature.root
    (by simp [signature, reject])
  have hd := congrArg Ty.arrowDepth h
  simp only [Ty.arrowDepth] at hd
  omega

private theorem reroot_live (r : Fin (b + 1)) (edges : Arrows (b + 1))
    (live : (⟨b + 1, r, edges⟩ : Signature).Live) :
    (⟨b + 1, 0, fun i =>
      (edges ((Equiv.swap r 0).symm i)).map (Prod.map (Equiv.swap r 0) (Equiv.swap r 0))⟩ :
      Signature).Live := by
  intro i h
  let sw := Equiv.swap r 0
  have hsrc : edges (sw.symm i) ≠ none := by
    intro eq
    apply h
    change (edges (sw.symm i)).map (Prod.map sw sw) = none
    rw [eq]
    rfl
  have hr := live (sw.symm i) hsrc
  have hmap := hr.map (t := ⟨b + 1, 0, fun j =>
    (edges (sw.symm j)).map (Prod.map sw sw)⟩) sw (by simp [sw])
    (fun x y z eq => by
      change edges x = some (y, z) at eq
      change (edges (sw.symm (sw x))).map (Prod.map sw sw) = some (sw y, sw z)
      rw [Equiv.symm_apply_apply, eq]
      rfl)
  simpa [sw] using hmap

/-- Move the root to the address expected by the caller. -/
def reroot (r : Fin (b + 1)) (edges : Arrows (b + 1))
    (live : (⟨b + 1, r, edges⟩ : Signature).Live) : Slot b where
  edges i := (edges ((Equiv.swap r 0).symm i)).map (Prod.map (Equiv.swap r 0) (Equiv.swap r 0))
  live := reroot_live r edges live

theorem reroot_edges (r i : Fin (b + 1)) (edges : Arrows (b + 1))
    (live : (⟨b + 1, r, edges⟩ : Signature).Live) :
    (reroot r edges live).edges (Equiv.swap r 0 i) =
      (edges i).map (Prod.map (Equiv.swap r 0) (Equiv.swap r 0)) := by
  simp only [reroot, Equiv.symm_apply_apply]

theorem reroot_iff (r : Fin (b + 1)) (edges : Arrows (b + 1))
    (live : (⟨b + 1, r, edges⟩ : Signature).Live) :
    (reroot r edges live).signature.Admits a ↔
      (⟨b + 1, r, edges⟩ : Signature).Admits a := by
  have root : Equiv.swap r 0 r = 0 := by simp
  rw [signature, (reroot r edges live).live.admits_iff, live.admits_iff]
  dsimp only
  constructor
  · rintro ⟨τ, ok, val⟩
    refine ⟨τ ∘ Equiv.swap r 0, fun i j k h => ?_, ?_⟩
    · apply ok
      rw [reroot_edges, h]
      rfl
    · rw [Function.comp_apply, root]
      exact val
  · rintro ⟨τ, ok, val⟩
    refine ⟨τ ∘ (Equiv.swap r 0).symm, ?_, ?_⟩
    · intro i j k h
      obtain ⟨x, rfl⟩ := (Equiv.swap r 0).surjective i
      rw [reroot_edges, Option.map_eq_some_iff] at h
      obtain ⟨⟨y, z⟩, edge, eq⟩ := h
      cases eq
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using! ok x y z edge
    · dsimp only [Function.comp_apply]
      simpa only [Equiv.symm_swap, Equiv.swap_apply_right] using! val

/-- Store a live signature that fits, padding unused rows and moving its root to zero. -/
def save (s : Signature) (fits : s.size ≤ b + 1) (live : s.Live) : Slot b :=
  let t := s.pad fits
  reroot t.root t.edges (Signature.pad_live fits live)

theorem save_iff {s : Signature} (fits : s.size ≤ b + 1) (live : s.Live) :
    (save s fits live).signature.Admits a ↔ s.Admits a :=
  (reroot_iff (b := b) (s.pad fits).root (s.pad fits).edges (Signature.pad_live fits live)).trans
    (Signature.pad_admits_iff fits)

theorem save_edges {s : Signature} (fits : s.size ≤ b + 1) (live : s.Live) (i : Fin (b + 1)) :
    (save s fits live).edges i =
      let swap := Equiv.swap (s.root.castLE fits) 0
      ((s.pad fits).edges (swap i)).map (Prod.map swap swap) := by
  simp only [save, reroot, Equiv.symm_swap, Signature.pad]

end Slot

end Cslib.LambdaCalculus.HindleyMilner
