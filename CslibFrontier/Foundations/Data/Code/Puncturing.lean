/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.BitString.Parity.Complete
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact distance under puncturing and binary parity extension

[GuruswamiRudraSudan2025, Exercise 1.7, pp. 24–25]. A coordinate in which a closest
pair differs gives a puncturing of exact distance one less, provided the original
distance is at least two. Appending parity sends odd minimum distance to the next
even distance.

## Main results

* `Cslib.Code.exists_card_eq_minDist_puncture`: an exact-distance, size-preserving puncturing.
* `Cslib.Code.card_eq_and_minDist_image_parityComplete`: size and distance after parity extension.
-/

public section

namespace Cslib.Code

open Finset

/-- Removing a coordinate removes its contribution to Hamming distance. -/
private theorem hammingDist_succAbove_add {n : ℕ} {α : Type*} [DecidableEq α]
    (i : Fin (n + 1)) (x y : Fin (n + 1) → α) :
    hammingDist (x ∘ i.succAbove) (y ∘ i.succAbove) + (if x i ≠ y i then 1 else 0) =
      hammingDist x y := by
  simp only [hammingDist, card_filter, Function.comp_apply]
  rw [Fin.sum_univ_succAbove _ i, add_comm]

/-- A code of exact distance `d ≥ 2` can be punctured at some coordinate to get the same
number of codewords and exact distance `d - 1` [GuruswamiRudraSudan2025, Exercise 1.7(1)].
The condition `d ≥ 2` ensures distinct codewords survive deletion. -/
theorem exists_card_eq_minDist_puncture {n d : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin (n + 1) → α)} (hd : 2 ≤ d) (hC : minDist C = (d : ℕ∞)) :
    ∃ i : Fin (n + 1), Nat.card (puncture C i.succAbove) = Nat.card C ∧
      minDist (puncture C i.succAbove) = ((d - 1 : ℕ) : ℕ∞) := by
  have hnt : C.Nontrivial := by
    rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hC]
    exact ENat.natCast_ne_top _
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_hammingDist_eq_minDist hnt
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hbound (u v : Fin (n + 1) → α) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
      d - 1 ≤ hammingDist (u ∘ i.succAbove) (v ∘ i.succAbove) := by
    have h := minDist_le_hammingDist hu hv hne
    rw [hC, Nat.cast_le] at h
    have hd' := hammingDist_succAbove_add i u v
    split at hd' <;> omega
  have hrestrict : C.InjOn (· ∘ i.succAbove) := by
    intro u hu v hv he
    by_contra hne
    have h := hbound u v hu hv hne
    change u ∘ i.succAbove = v ∘ i.succAbove at he
    rw [he, hammingDist_self] at h
    omega
  refine ⟨i, ?_⟩
  have hp : puncture C i.succAbove = (· ∘ i.succAbove) '' C := by
    ext w
    exact mem_puncture
  rw [hp]
  refine ⟨Nat.card_image_of_injOn hrestrict, le_antisymm ?_ (le_minDist_iff.mpr ?_)⟩
  · have hdist := hammingDist_succAbove_add i x y
    rw [ite_eq_left hi] at hdist
    rw [hC, Nat.cast_inj] at hmin
    have he : hammingDist (x ∘ i.succAbove) (y ∘ i.succAbove) = d - 1 := by omega
    exact (minDist_le_hammingDist (C := (· ∘ i.succAbove) '' C) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (fun h => hxy (hrestrict hx hy h))).trans_eq (congrArg Nat.cast he)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact_mod_cast hbound u v hu hv (fun h => hne (congrArg (· ∘ i.succAbove) h))

/-- Appending the parity bit preserves code size and changes an odd minimum distance
`d` to exactly `d + 1` [GuruswamiRudraSudan2025, Exercise 1.7(2)]. -/
theorem card_eq_and_minDist_image_parityComplete {n d : ℕ} {C : Set (Fin n → Bool)}
    (hd : Odd d) (hC : minDist C = (d : ℕ∞)) :
    Nat.card (BitString.parityComplete false '' C) = Nat.card C ∧
      minDist (BitString.parityComplete false '' C) = ((d + 1 : ℕ) : ℕ∞) := by
  refine ⟨Nat.card_image_of_injective (BitString.parityComplete_injective false n) C, ?_⟩
  have hnt : C.Nontrivial := by
    rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hC]
    exact ENat.natCast_ne_top _
  have hodd : d % 2 = 1 := Nat.odd_iff.mp hd
  refine le_antisymm ?_ (le_minDist_iff.mpr ?_)
  · obtain ⟨x, hx, y, hy, _, he⟩ := exists_hammingDist_eq_minDist hnt
    rw [hC, Nat.cast_inj] at he
    have hdist := BitString.hammingDist_parityComplete false x y
    rw [he, hodd] at hdist
    exact (minDist_le_hammingDist (C := BitString.parityComplete false '' C) ⟨x, hx, rfl⟩
      ⟨y, hy, rfl⟩ (hammingDist_pos.mp (by omega))).trans_eq (congrArg Nat.cast hdist)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have h := minDist_le_hammingDist hx hy (fun he => hne (congrArg _ he))
    rw [hC, Nat.cast_le] at h
    rw [BitString.hammingDist_parityComplete]
    exact_mod_cast (by omega : d + 1 ≤ hammingDist x y + hammingDist x y % 2)

-- At distance one a puncture need not preserve cardinality.
private example :
    Nat.card (puncture (Set.univ : Set (Fin 1 → Bool)) (0 : Fin 1).succAbove) ≠
      Nat.card (Set.univ : Set (Fin 1 → Bool)) := by
  have h : (puncture (Set.univ : Set (Fin 1 → Bool)) (0 : Fin 1).succAbove) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ =>
      mem_puncture.mpr ⟨fun _ => false, Set.mem_univ _, Subsingleton.elim _ _⟩⟩
  rw [h, Nat.card_univ, Nat.card_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  decide

end Cslib.Code
