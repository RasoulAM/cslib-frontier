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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Maximum partial assignments with degree quotas

For a finite bipartite edge set, a partial assignment selects edges subject to left and right
degree bounds. Its maximum cardinality is the minimum of `partialQuotaCut` over right vertex
subsets. This independent formulation applies even when the right quotas cannot all be filled.

## Main results

* `card_le_partialQuotaCut` bounds every feasible assignment by every cut.
* `exists_card_eq_partialQuotaCut` attains the bound with an assignment and a cut.

The proof uses `exists_capacitated_subgraph_iff` for exact right quotas.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The right quotas outside `U`, plus each left vertex's quota capped by its number of
available neighbors in `U`. -/
@[expose] def partialQuotaCut (G : Finset (L × R)) (a : L → ℕ) (b : R → ℕ)
    (U : Finset R) : ℕ :=
  (∑ r ∈ univ \ U, b r) + ∑ l : L, min (a l) (U.filter fun r => (l, r) ∈ G).card

/-- Every partial assignment obeying both degree bounds has at most `partialQuotaCut G a b U`
edges for every right vertex subset `U`. -/
theorem card_le_partialQuotaCut {G M : Finset (L × R)} {a : L → ℕ} {b : R → ℕ}
    (hMG : M ⊆ G) (hL : ∀ l, (M.filter fun p => p.1 = l).card ≤ a l)
    (hR : ∀ r, (M.filter fun p => p.2 = r).card ≤ b r) (U : Finset R) :
    M.card ≤ partialQuotaCut G a b U := by
  let degree (r : R) := (M.filter fun p => p.2 = r).card
  have hHall := (exists_capacitated_subgraph_iff G a degree).mp ⟨M, hMG, hL, fun _ => rfl⟩ U
  have hcard : M.card = ∑ r : R, degree r :=
    card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)
  rw [partialQuotaCut, hcard, ← sum_sdiff (subset_univ U)]
  exact add_le_add (sum_le_sum fun r _ => hR r) hHall

/-- A bound on the right-quota deficit gives a partial assignment losing at most that many
edges from the sum of right quotas. Add one universal left vertex per unit of deficit. -/
private theorem exists_partial_of_deficit_le (G : Finset (L × R)) (a : L → ℕ) (b : R → ℕ)
    (d : ℕ) (h : ∀ U : Finset R,
      (∑ r ∈ U, b r) ≤ (∑ l : L, min (a l) (U.filter fun r => (l, r) ∈ G).card) + d) :
    ∃ M : Finset (L × R), M ⊆ G ∧
      (∀ l, (M.filter fun p => p.1 = l).card ≤ a l) ∧
      (∀ r, (M.filter fun p => p.2 = r).card ≤ b r) ∧ (∑ r : R, b r) ≤ M.card + d := by
  let e := Equiv.sumProdDistrib L (Fin d) R
  let G' := (G.disjSum (univ : Finset (Fin d × R))).map e.symm.toEmbedding
  let a' := Sum.elim a (fun (_ : Fin d) => 1)
  have hReal (l : L) (r : R) : (Sum.inl l, r) ∈ G' ↔ (l, r) ∈ G := by
    simp [G', e, mem_map_equiv]
  have hDummy (i : Fin d) (r : R) : (Sum.inr i, r) ∈ G' := by
    simp [G', e, mem_map_equiv]
  have hHall : ∀ U : Finset R, ∑ r ∈ U, b r ≤
      ∑ l, min (a' l) (U.filter fun r => (l, r) ∈ G').card := by
    intro U
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp
    · rw [Fintype.sum_sum_type]
      have hpos : 1 ≤ U.card := card_pos.mpr hU
      simpa only [a', Sum.elim_inl, Sum.elim_inr, hReal, hDummy, filter_true,
        min_eq_left hpos, ← card_eq_sum_ones, card_univ, Fintype.card_fin]
        using h U
  obtain ⟨N, hNG, hNL, hNR⟩ := (exists_capacitated_subgraph_iff G' a' b).mpr hHall
  let S := N.map e.toEmbedding
  have hRealMem (p : L × R) : p ∈ S.toLeft ↔ (Sum.inl p.1, p.2) ∈ N := by
    simp [S, e, mem_map_equiv]
  have hDummyMem (p : Fin d × R) : p ∈ S.toRight ↔ (Sum.inr p.1, p.2) ∈ N := by
    simp [S, e, mem_map_equiv]
  let leftEdge : L × R ↪ (L ⊕ Fin d) × R := Function.Embedding.inl.prodMap (.refl R)
  let dummyEdge : Fin d × R ↪ (L ⊕ Fin d) × R := Function.Embedding.inr.prodMap (.refl R)
  have hLeftMap : S.toLeft.map leftEdge ⊆ N := by
    rintro _ hp
    obtain ⟨p, hpLeft, rfl⟩ := mem_map.mp hp
    exact (hRealMem p).mp hpLeft
  have hDummyMap : S.toRight.map dummyEdge ⊆ N := by
    rintro _ hp
    obtain ⟨p, hpRight, rfl⟩ := mem_map.mp hp
    exact (hDummyMem p).mp hpRight
  have hD : S.toRight.card ≤ d := calc
    S.toRight.card = ∑ i : Fin d, (S.toRight.filter fun p => p.1 = i).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : Fin d, 1 := by
      refine sum_le_sum fun i _ => le_trans ?_ (hNL (Sum.inr i))
      simpa only [filter_map, Function.comp_def, dummyEdge, Function.Embedding.coe_prodMap,
        Prod.map_fst, Function.Embedding.inr_apply, Sum.inr.injEq, card_map] using
        card_le_card (filter_subset_filter (fun p => p.1 = Sum.inr i) hDummyMap)
    _ = d := by simp only [← card_eq_sum_ones, card_univ, Fintype.card_fin]
  refine ⟨S.toLeft, fun p hp => (hReal _ _).mp (hNG ((hRealMem p).mp hp)), ?_, ?_, ?_⟩
  · intro l
    refine le_trans ?_ (hNL (Sum.inl l))
    simpa only [filter_map, Function.comp_def, leftEdge, Function.Embedding.coe_prodMap,
      Prod.map_fst, Function.Embedding.inl_apply, Sum.inl.injEq, card_map] using
      card_le_card (filter_subset_filter (fun p => p.1 = Sum.inl l) hLeftMap)
  · intro r
    refine le_trans ?_ (hNR r).le
    simpa only [filter_map, Function.comp_def, leftEdge, Function.Embedding.coe_prodMap,
      Prod.map_snd, Function.Embedding.refl_apply, card_map] using
      card_le_card (filter_subset_filter (fun p => p.2 = r) hLeftMap)
  · calc
      (∑ r : R, b r) = N.card := by
        rw [card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)]
        simp only [hNR]
      _ = S.toLeft.card + S.toRight.card := by rw [card_toLeft_add_card_toRight, card_map]
      _ ≤ S.toLeft.card + d := Nat.add_le_add_left hD _

/-- A feasible partial assignment `M` and a right vertex subset `U` attain the same value.
Together with `card_le_partialQuotaCut`, this certifies that `M` has maximum cardinality and
`U` minimizes the cut bound. -/
theorem exists_card_eq_partialQuotaCut (G : Finset (L × R)) (a : L → ℕ) (b : R → ℕ) :
    ∃ (M : Finset (L × R)) (U : Finset R), M ⊆ G ∧
      (∀ l, (M.filter fun p => p.1 = l).card ≤ a l) ∧
      (∀ r, (M.filter fun p => p.2 = r).card ≤ b r) ∧ M.card = partialQuotaCut G a b U := by
  obtain ⟨U, _, hU⟩ := exists_min_image univ (partialQuotaCut G a b)
    (univ_nonempty : (univ : Finset (Finset R)).Nonempty)
  let d := (∑ r : R, b r) - partialQuotaCut G a b U
  have hUtotal : partialQuotaCut G a b U ≤ ∑ r : R, b r := by
    simpa [partialQuotaCut] using hU ∅ (mem_univ ∅)
  obtain ⟨M, hMG, hL, hR, hSize⟩ := exists_partial_of_deficit_le G a b d fun V => by
    have hmin := hU V (mem_univ V)
    have hsplit := sum_sdiff (f := b) (subset_univ V)
    dsimp only [d]
    simp only [partialQuotaCut] at hmin hUtotal ⊢
    omega
  refine ⟨M, U, hMG, hL, hR, le_antisymm (card_le_partialQuotaCut hMG hL hR U) ?_⟩
  dsimp only [d] at hSize
  omega

-- Right vertices 0 and 1 have identical neighborhoods. Each quota can be met
-- separately, but together they request three edges from two unit-capacity left vertices.
-- Right vertex 2 lies in a separate component.
private example :
    let G : Finset (Fin 4 × Fin 3) := {(0, 0), (1, 0), (0, 1), (1, 1), (2, 2), (3, 2)}
    let a : Fin 4 → ℕ := fun _ => 1
    let b : Fin 3 → ℕ := fun r => if r = 1 then 2 else 1
    ∃ (M : Finset (Fin 4 × Fin 3)) (U : Finset (Fin 3)),
      M ⊆ G ∧ (∀ l, (M.filter fun p => p.1 = l).card ≤ a l) ∧
      (∀ r, (M.filter fun p => p.2 = r).card ≤ b r) ∧
      M.card = partialQuotaCut G a b U ∧ M.card = 3 ∧ M.card < ∑ r, b r := by
  intro G a b
  obtain ⟨M, U, hMG, hL, hR, hEq⟩ := exists_card_eq_partialQuotaCut G a b
  have hCut : partialQuotaCut G a b {0, 1} = 3 := by decide
  have hUpper := (card_le_partialQuotaCut hMG hL hR {0, 1}).trans_eq hCut
  let M₀ : Finset (Fin 4 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hLower : 3 ≤ M.card := by
    have hSize : M₀.card = 3 := by decide
    calc
      3 = M₀.card := hSize.symm
      _ ≤ partialQuotaCut G a b U :=
        card_le_partialQuotaCut (M := M₀) (by decide) (by decide) (by decide) U
      _ = M.card := hEq.symm
  have hSize := le_antisymm hUpper hLower
  have hDemand : ∑ r, b r = 4 := by decide
  refine ⟨M, U, hMG, hL, hR, hEq, hSize, ?_⟩
  rw [hSize, hDemand]
  decide

-- An available edge cannot be selected when its left endpoint has zero quota.
private example :
    ∃ (M : Finset (Unit × Unit)) (U : Finset Unit),
      M.card = partialQuotaCut {((), ())} (fun _ => 0) (fun _ => 1) U ∧ M.card = 0 := by
  let G : Finset (Unit × Unit) := {((), ())}
  obtain ⟨M, U, hMG, hL, hR, hEq⟩ := exists_card_eq_partialQuotaCut G (fun _ => 0) (fun _ => 1)
  have hCut : partialQuotaCut G (fun _ => 0) (fun _ => 1) univ = 0 := by decide
  exact ⟨M, U, hEq, Nat.eq_zero_of_le_zero
    ((card_le_partialQuotaCut hMG hL hR univ).trans_eq hCut)⟩

-- With no left vertices, even a positive right quota gives an optimum of zero.
private example :
    ∃ (M : Finset (Fin 0 × Unit)) (U : Finset Unit),
      M.card = partialQuotaCut ∅ (fun _ : Fin 0 => 1) (fun _ => 2) U ∧ M.card = 0 := by
  obtain ⟨M, U, hM, _, _, hEq⟩ := exists_card_eq_partialQuotaCut
    (∅ : Finset (Fin 0 × Unit)) (fun _ => 1) (fun _ => 2)
  exact ⟨M, U, hEq, card_eq_zero.mpr (subset_empty.mp hM)⟩

end Cslib.Algorithms.Lean.MaxFlow
