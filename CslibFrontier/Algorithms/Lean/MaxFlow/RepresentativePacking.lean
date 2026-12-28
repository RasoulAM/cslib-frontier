/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.KonigAndKernels

/-!
# Packing systems of distinct representatives

This independent application characterizes when column lists admit a Latin rectangle with `k`
rows. Each row is a system of distinct representatives, and each column uses each symbol at most
once. Different rows may use the same symbol in different columns.
The column type is arbitrary. Zero rows are always possible, and for a positive row count
either side of the criterion implies that the columns are finite.

## Main results

* `exists_representative_packing_iff` gives an exact subset criterion by combining capacitated
  bipartite subgraph existence with Kőnig's bipartite edge-coloring theorem.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Function

private theorem exists_representative_packing_iff_of_finite {I X : Type*} [Finite I] [Fintype X]
    [DecidableEq X] (A : I → Finset X) (k : ℕ) :
    (∃ f : Fin k → I → X, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ A i)) ↔
    ∀ U : Finset I, U.card * k ≤ ∑ x : X, min k (U.filter fun i => x ∈ A i).card := by
  let : DecidableEq I := Classical.decEq I
  let : Fintype I := Fintype.ofFinite I
  let G : Finset (X × I) := univ.filter fun p => p.1 ∈ A p.2
  have hG (x : X) (i : I) : (x, i) ∈ G ↔ x ∈ A i := by simp [G]
  have hHall := exists_capacitated_subgraph_iff G (fun _ => k) (fun _ => k)
  simp only [sum_const, smul_eq_mul, hG] at hHall
  rw [← hHall]
  constructor
  · rintro ⟨f, hrow, hcol, hallowed⟩
    let edge (p : Fin k × I) : X × I := (f p.1 p.2, p.2)
    let M := univ.image edge
    have hM (x : X) (i : I) : (x, i) ∈ M ↔ ∃ c, f c i = x := by
      simp only [M, mem_image, mem_univ, true_and, Prod.exists, edge, Prod.mk.injEq]
      constructor
      · rintro ⟨c, j, h, hji⟩
        subst j
        exact ⟨c, h⟩
      · rintro ⟨c, h⟩
        exact ⟨c, i, h, rfl⟩
    refine ⟨M, ?_, ?_, ?_⟩
    · rintro ⟨x, i⟩ hp
      obtain ⟨c, rfl⟩ := (hM x i).mp hp
      exact (hG _ _).mpr (hallowed c i)
    · intro x
      rw [filter_image]
      refine card_image_le.trans ?_
      calc
        _ ≤ (univ : Finset (Fin k)).card := by
          refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
          rintro ⟨c, i⟩ hp ⟨d, j⟩ hq (rfl : c = d)
          exact Prod.ext rfl (hrow c ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
        _ = k := by rw [card_univ, Fintype.card_fin]
    · intro i
      have hfiber : M.filter (fun p => p.2 = i) = univ.image (fun c => (f c i, i)) := by
        ext ⟨x, j⟩
        simp only [mem_filter, hM, mem_image, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨c, hc⟩, hji⟩
          subst j
          exact ⟨c, hc, rfl⟩
        · rintro ⟨c, hc, hij⟩
          subst j
          exact ⟨⟨c, hc⟩, rfl⟩
      rw [hfiber, card_image_of_injective _ (fun _ _ h => hcol i (congrArg Prod.fst h)),
        card_univ, Fintype.card_fin]
  · rintro ⟨M, hMG, hleft, hright⟩
    obtain ⟨color, hbound, hproper⟩ :=
      (Cslib.Combinatorics.Choosability.bipartite_indexed_edgeColoring_iff
        M Prod.fst Prod.snd k).mpr ⟨hleft, fun i => (hright i).le⟩
    have hexhaust (c : Fin k) (i : I) :
        ∃ e ∈ M, e.2 = i ∧ color e = c.val := by
      have hsurj := surjOn_of_injOn_of_card_le (s := M.filter fun e => e.2 = i)
        (t := range k) color (fun e he => mem_range.mpr (hbound e (mem_filter.mp he).1))
        (fun e he d hd h => by
          obtain ⟨heM, hei⟩ := mem_filter.mp he
          obtain ⟨hdM, hdi⟩ := mem_filter.mp hd
          exact not_ne_iff.mp (fun hne => hproper e heM d hdM hne (Or.inr (hei.trans hdi.symm)) h))
        (by rw [card_range, hright])
      obtain ⟨e, he, hc⟩ := hsurj (mem_range.mpr c.isLt)
      exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hc⟩
    choose edge hmem hcolumn hcolor using hexhaust
    refine ⟨fun c i => (edge c i).1, ?_, ?_, ?_⟩
    · intro c i j h
      have he : edge c i = edge c j := not_ne_iff.mp fun hne =>
        hproper _ (hmem c i) _ (hmem c j) hne (Or.inl h) ((hcolor c i).trans (hcolor c j).symm)
      exact (hcolumn c i).symm.trans ((congrArg Prod.snd he).trans (hcolumn c j))
    · intro i c d h
      have he : edge c i = edge d i := Prod.ext h ((hcolumn c i).trans (hcolumn d i).symm)
      exact Fin.ext ((hcolor c i).symm.trans ((congrArg color he).trans (hcolor d i)))
    · intro c i
      have he := (hG (edge c i).1 (edge c i).2).mp (hMG (hmem c i))
      simpa only [hcolumn c i] using he

/-- There are `k` rows of distinct representatives of `A` with no repeated symbol in a column
if and only if, for every finite column subset `U`, the sum of the available incidences in `U`
capped at `k` per symbol is at least `U.card * k`. The column type may be infinite. -/
theorem exists_representative_packing_iff {I X : Type*} [Fintype X]
    [DecidableEq X] (A : I → Finset X) (k : ℕ) :
    (∃ f : Fin k → I → X, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ A i)) ↔
    ∀ U : Finset I, U.card * k ≤ ∑ x : X, min k (U.filter fun i => x ∈ A i).card := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun _ _ => by simp,
      fun _ => ⟨Fin.elim0, fun c => c.elim0, fun _ c => c.elim0, fun c => c.elim0⟩⟩
  have hkpos := Nat.pos_of_ne_zero hk
  constructor
  · rintro ⟨f, hrow, hcol, hallowed⟩
    let c : Fin k := ⟨0, hkpos⟩
    let := Finite.of_injective (f c) (hrow c)
    exact (exists_representative_packing_iff_of_finite A k).mp ⟨f, hrow, hcol, hallowed⟩
  · intro h
    let : Fintype I := fintypeOfFinsetCardLe (Fintype.card X) fun U =>
      Nat.le_of_mul_le_mul_right (calc
        U.card * k ≤ ∑ x : X, min k (U.filter fun i => x ∈ A i).card := h U
        _ ≤ ∑ _ : X, k := sum_le_sum fun _ _ => min_le_left _ _
        _ = Fintype.card X * k := by rw [sum_const, card_univ, smul_eq_mul]) hkpos
    exact (exists_representative_packing_iff_of_finite A k).mpr h

-- Zero rows are possible even with no available symbols.
private example :
    ∃ f : Fin 0 → Unit → Fin 0, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ (∅ : Finset (Fin 0))) :=
  (exists_representative_packing_iff (fun _ : Unit => ∅) 0).mpr (by decide)

-- Infinitely many columns still admit zero rows, even with no available symbols.
private example :
    ∃ f : Fin 0 → ℕ → Fin 0, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ (∅ : Finset (Fin 0))) :=
  (exists_representative_packing_iff (fun _ : ℕ => ∅) 0).mpr (by simp)

-- With one symbol and infinitely many columns, two columns obstruct even one row.
private example :
    ¬ ∃ f : Fin 1 → ℕ → Fin 1, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ (univ : Finset (Fin 1))) := by
  intro h
  exact (by decide : ¬ (range 2).card * 1 ≤
    ∑ x : Fin 1, min 1 ((range 2).filter fun _ => x ∈ (univ : Finset (Fin 1))).card)
    ((exists_representative_packing_iff (fun _ : ℕ => univ) 1).mp h (range 2))

-- Two identical lists can be packed with both symbols used in both rows.
private example :
    ∃ f : Fin 2 → Fin 2 → Fin 3, (∀ c, Injective (f c)) ∧
      (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ ({0, 1} : Finset (Fin 3))) ∧
      univ.image (f 0) = univ.image (f 1) := by
  obtain ⟨f, hrow, hcol, hallowed⟩ :=
    (exists_representative_packing_iff (fun _ : Fin 2 => ({0, 1} : Finset (Fin 3))) 2).mpr
      (by decide)
  have himage (c : Fin 2) : univ.image (f c) = ({0, 1} : Finset (Fin 3)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hallowed c i
    · rw [card_image_of_injective _ (hrow c)]
      decide
  exact ⟨f, hrow, hcol, hallowed, (himage 0).trans (himage 1).symm⟩

-- Two available symbols in each column still give only five capped incidences for six cells.
private example :
    let A (i : Fin 3) : Finset (Fin 4) := if i = 2 then {0, 2} else {0, 1}
    (∀ i, 2 ≤ (A i).card) ∧
      ¬ ∃ f : Fin 2 → Fin 3 → Fin 4, (∀ c, Injective (f c)) ∧
        (∀ i, Injective (fun c => f c i)) ∧ (∀ c i, f c i ∈ A i) := by
  dsimp only
  refine ⟨by decide, fun h => ?_⟩
  exact (by decide : ¬ (univ : Finset (Fin 3)).card * 2 ≤
    ∑ x : Fin 4, min 2 (univ.filter fun i : Fin 3 =>
      x ∈ (if i = 2 then {0, 2} else {0, 1} : Finset (Fin 4))).card)
    ((exists_representative_packing_iff _ 2).mp h univ)

end Cslib.Algorithms.Lean.MaxFlow
