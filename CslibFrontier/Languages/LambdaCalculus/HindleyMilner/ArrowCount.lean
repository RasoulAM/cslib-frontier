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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Arrows and slot capacity

A compact signature with `a` arrow descriptors occupies at most `2a + 1`
descriptor rows. Every non-root vertex must be a child of some
arrow. Shared children only reduce the space needed. Saving a signature
preserves the number of arrows even though it permutes addresses and
adds padding.

## Main results

* `Signature.trim_le_arrows` bounds the number of reachable vertices.
* `Slot.save_count` counts the constructor rows introduced at the next use.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

variable {n b : ℕ}

/-- Constructor vertices, excluding leaves and padding. -/
@[expose] def Arrows.vertices (g : Arrows n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (g i).isSome

/-- The number of binary arrow descriptors in the entire table. -/
@[expose] def Arrows.count (g : Arrows n) := g.vertices.card

theorem Arrows.mem_vertices (g : Arrows n) (i : Fin n) :
    i ∈ g.vertices ↔ (g i).isSome := by simp [vertices]

theorem Arrows.count_eq (g : Arrows n) : g.count = ∑ i, (g i).isSome.toNat := by
  rw [count, vertices, Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _ => by cases (g i).isSome <;> rfl)

namespace Signature

variable (s : Signature)

private theorem parent (i : Fin s.trim.size) (ne : i ≠ s.trim.root) :
    ∃ j a c, s.trim.edges j = some (a, c) ∧ (i = a ∨ i = c) := by
  cases s.trim_reachable i with
  | root => exact (ne rfl).elim
  | child _ edge choice => exact ⟨_, _, _, edge, choice⟩

theorem trim_le_arrows : s.trim.size ≤ 2 * s.trim.edges.count + 1 := by
  let g := s.trim.edges
  let l := g.vertices.image (fun i => ((g i).getD (i, i)).1)
  let r := g.vertices.image (fun i => ((g i).getD (i, i)).2)
  have cover : Finset.univ ⊆ insert s.trim.root (l ∪ r) := by
    intro i _
    rw [Finset.mem_insert, Finset.mem_union]
    by_cases eq : i = s.trim.root
    · exact .inl eq
    obtain ⟨j, a, c, edge, child⟩ := s.parent i eq
    have live : j ∈ g.vertices := (g.mem_vertices j).mpr (by simp [g, edge])
    rcases child with rfl | rfl
    · exact .inr (.inl (Finset.mem_image.mpr ⟨j, live, by simp [g, edge]⟩))
    · exact .inr (.inr (Finset.mem_image.mpr ⟨j, live, by simp [g, edge]⟩))
  have le := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at le
  have left : l.card ≤ g.count := Finset.card_image_le
  have right : r.card ≤ g.count := Finset.card_image_le
  rw [two_mul]
  exact le.trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add left right)) 1)

end Signature

namespace Slot

theorem blank_count (b : ℕ) : (blank b).edges.count = 0 := by
  simp [Arrows.count_eq, blank]

theorem save_count {s : Signature} (fits : s.size ≤ b + 1) (live : s.Live) :
    (save s fits live).edges.count = s.edges.count := by
  let swap := Equiv.swap (s.root.castLE fits) (0 : Fin (b + 1))
  let f := swap ∘ Fin.castLE fits
  have eq : (save s fits live).edges.vertices = s.edges.vertices.image f := by
    ext i
    rw [Arrows.mem_vertices, save_edges, Finset.mem_image]
    dsimp only
    erw [Option.isSome_map]
    change ((s.pad fits).edges (swap i)).isSome = true ↔ _
    constructor
    · intro hit
      by_cases hi : (swap i).val < s.size
      · let j : Fin s.size := ⟨(swap i).val, hi⟩
        have cast : j.castLE fits = swap i := rfl
        erw [← cast, Signature.pad_edges, Option.isSome_map] at hit
        exact ⟨j, (Arrows.mem_vertices _ _).mpr hit, by simp [f, cast, swap]⟩
      · simp [Signature.pad, hi] at hit
    · rintro ⟨j, live, rfl⟩
      have undo : swap (f j) = j.castLE fits := by simp [f, swap]
      erw [undo, Signature.pad_edges, Option.isSome_map]
      exact (Arrows.mem_vertices _ _).mp live
  rw [Arrows.count, eq, Finset.card_image_of_injective]
  · rfl
  exact swap.injective.comp (Fin.castLE_injective fits)

end Slot

end Cslib.LambdaCalculus.HindleyMilner
