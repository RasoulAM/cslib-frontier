/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Rename
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Strategies

/-!
# Avoider-enforcer games: a dead cell

A *dead* cell is a cell that lies in no avoider set. Adding a free dead cell to an avoider-enforcer
game, and letting the other player move first, does not change the winner
(`Cslib.GameTheory.Positional.avoiderWinsAt_insert_dead_iff`): the player to move may claim the
dead cell, and gains nothing by claiming another cell instead. For the enforcer this is switch
domination (`Cslib.GameTheory.Positional.AvoiderWinsAt.of_dominated`). For the avoider, holding the
dead cell instead of another cell `x` never completes an avoider set, so the avoider plays as if
they held `x`, with the two cells exchanged.

So the first move of a game can be passed to either player by one dead cell, without changing the
avoider sets.

## Main results

* `Cslib.GameTheory.Positional.avoiderWinsAt_insert_dead_iff`: a free dead cell passes the first
  move to the other player.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C] {A : J → Finset C} {z : C}

/-- The avoider holding a dead cell `z` instead of a cell `x` does not lose a won position: the
avoider plays as if holding `x`, with `x` and `z` exchanged. -/
private theorem AvoiderWinsAt.claim_dead (hz : ∀ j, z ∉ A j) {p : Role} {F M : Finset C} {x : C}
    (hx : x ∈ F) (hzF : z ∈ F) (hxM : x ∉ M) (hzM : z ∉ M)
    (h : AvoiderWinsAt A p (F.erase x) (insert x M)) :
    AvoiderWinsAt A p (F.erase z) (insert z M) := by
  by_cases hxz : x = z
  · exact hxz ▸ h
  let e := (Equiv.swap x z).toEmbedding
  have hmap (S : Finset C) (y : C) : y ∈ S.map e ↔ Equiv.swap x z y ∈ S := by
    simp [e, Finset.mem_map_equiv]
  have hF : (F.erase x).map e = F.erase z := by
    ext y
    rw [hmap, Finset.mem_erase, Finset.mem_erase, Equiv.swap_apply_def]
    split_ifs <;> grind
  have hM : (insert x M).map e = M ∪ {z} := by
    ext y
    rw [hmap, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Equiv.swap_apply_def]
    split_ifs <;> grind
  have hw := (avoiderWinsAt_map_iff e A).2 h
  rw [hF, hM] at hw
  have := AvoiderWinsAt.transfer (B := A) (S := {z}) (S' := {z}) (F := F.erase z) (M := M)
    (fun N _ hl j hj => hl j fun w hw => ?_) hw
  · simpa [Finset.union_singleton] using this
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hw
  have hyN : y ∈ N := by
    have := hj hy
    simp only [Finset.mem_union, Finset.mem_singleton] at this
    exact this.resolve_right fun h => hz j (h ▸ hy)
  by_cases hyx : y = x
  · simp [e, hyx]
  · have hyz : y ≠ z := fun h => hz j (h ▸ hy)
    simp [e, Equiv.swap_apply_of_ne_of_ne hyx hyz, hyN]

/-- **A free dead cell passes the first move to the other player**: with a dead cell `z` added to
the free cells, the avoider wins with `p` to move exactly when they win without it with the other
player to move. -/
theorem avoiderWinsAt_insert_dead_iff (hz : ∀ j, z ∉ A j) {p : Role} {F M : Finset C}
    (hzF : z ∉ F) (hFM : Disjoint (insert z F) M) :
    AvoiderWinsAt A p (insert z F) M ↔ AvoiderWinsAt A p.other F M := by
  have hzM : z ∉ M := Finset.disjoint_left.1 hFM (Finset.mem_insert_self _ _)
  have hdead {q : Role} :
      AvoiderWinsAt A q F (insert z M) ↔ AvoiderWinsAt A q F M := by
    have hsub (N : Finset C) (j : J) : A j ⊆ N ∪ {z} ↔ A j ⊆ N ∪ ∅ := by
      rw [Finset.union_singleton, Finset.union_empty, Finset.subset_insert_iff_of_notMem (hz j)]
    constructor <;> intro h
    · simpa using AvoiderWinsAt.transfer (S := {z}) (S' := ∅)
        (fun N _ hl j => (hsub N j).not.1 (hl j)) (by simpa [Finset.union_singleton] using h)
    · simpa [Finset.union_singleton] using AvoiderWinsAt.transfer (S := ∅) (S' := {z})
        (fun N _ hl j => (hsub N j).not.2 (hl j)) (by simpa using h)
  have hne : (insert z F).Nonempty := Finset.insert_nonempty _ _
  have hz' : (insert z F).erase z = F := Finset.erase_insert hzF
  cases p with
  | avoider =>
    refine ⟨fun h => ?_, fun h => .avoider z (Finset.mem_insert_self _ _) (by
      rw [hz']
      exact hdead.2 h)⟩
    cases h with
    | done hF => exact absurd hF hne.ne_empty
    | avoider x hx h =>
      refine hdead.1 (hz' ▸ AvoiderWinsAt.claim_dead hz hx (Finset.mem_insert_self _ _) ?_ hzM h)
      exact Finset.disjoint_left.1 hFM hx
  | enforcer =>
    refine ⟨fun h => ?_, fun h => .enforcer hne fun x hx => ?_⟩
    · cases h with
      | done hF => exact absurd hF hne.ne_empty
      | enforcer _ h => exact hz' ▸ h z (Finset.mem_insert_self _ _)
    · exact AvoiderWinsAt.of_dominated (fun j h => absurd h (hz j)) (Finset.mem_insert_self _ _)
        hx (Finset.disjoint_left.1 hFM hx) (hz'.symm ▸ h)

end Cslib.GameTheory.Positional
