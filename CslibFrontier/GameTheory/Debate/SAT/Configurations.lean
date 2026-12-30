/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.DoubledPairs
public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite

/-!
# From stub matchings to cubic bipartite graphs

The graph of a stub matching records adjacency and forgets multiplicities. It is
cubic exactly when no vertex pair is joined twice or more. For any fixed simple
cubic graph, ordering the neighbours at each vertex on both sides recovers a
matching. Each graph therefore has the same number of matchings, which explains
the equal likelihood of simple graphs [HeckettCostaWaldchen2026, Appendix A.1, p. 31].

## Main definitions

* `stubGraph`

## Main results

* `cubicBipartite_stubGraph_iff`
* `card_stubGraph_eq`
* `card_stubGraph_mem`

## References

* [HeckettCostaWaldchen2026, A.1, p. 31]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

/-- Underlying adjacency, forgetting multiplicities. -/
@[expose] def stubGraph (σ : Equiv.Perm (Fin N × Fin 3)) (i a : Fin N) : Prop :=
  ∃ t, (σ (i, t)).1 = a

instance (σ : Equiv.Perm (Fin N × Fin 3)) (i a : Fin N) : Decidable (stubGraph σ i a) :=
  inferInstanceAs (Decidable (∃ t, (σ (i, t)).1 = a))

private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)

private theorem reverse_edge {σ : Deal N} {i a : Fin N} (h : stubGraph σ i a) :
    stubGraph σ.symm a i := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨(σ (i, t)).2, by rw [Prod.mk.eta, Equiv.symm_apply_apply]⟩

/-- Reversing the matching transposes adjacency. -/
theorem stubGraph_symm (σ : Equiv.Perm (Fin N × Fin 3)) (i a : Fin N) :
    stubGraph σ.symm a i ↔ stubGraph σ i a :=
  ⟨reverse_edge (σ := σ.symm), reverse_edge⟩

private theorem degree_iff (σ : Deal N) :
    (∀ i, #{a | stubGraph σ i a} = 3) ↔ doubledPairs σ = 0 := by
  have he (i) : ({a | stubGraph σ i a} : Finset _) = univ.image (fun t => (σ (i, t)).1) := by
    ext
    simp only [mem_filter, mem_image, mem_univ, true_and]
    rfl
  have hi (i) : #{a | stubGraph σ i a} = 3 ↔ Function.Injective (fun t => (σ (i, t)).1) := by
    rw [he]
    simpa only [card_univ, Fintype.card_fin, coe_univ, Set.injOn_univ] using
      (card_image_iff (s := univ) (f := fun t => (σ (i, t)).1))
  simp only [hi, doubledPairs, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const,
    Prod.forall, not_le, Nat.lt_succ_iff, card_le_one, mem_filter, true_and]
  constructor
  · exact fun h i _ _ ht _ hu => h i (ht.trans hu.symm)
  · exact fun h i t u he => h i _ t he u rfl

/-- Simplicity is equivalent to the underlying graph having degree three on both sides. -/
theorem cubicBipartite_stubGraph_iff (σ : Equiv.Perm (Fin N × Fin 3)) :
    CubicBipartite (stubGraph σ) ↔ doubledPairs σ = 0 := by
  rw [cubicBipartite_iff_card_filter]
  refine ⟨fun h => (degree_iff σ).mp h.1, fun h => ⟨(degree_iff σ).mpr h, fun a => ?_⟩⟩
  have hc := (degree_iff σ.symm).mpr ((doubledPairs_symm σ).trans h) a
  simpa only [stubGraph_symm] using hc

-- Three parallel edges give one doubled pair.
private example : doubledPairs (1 : Equiv.Perm (Fin 1 × Fin 3)) = 1 ∧
    ¬ CubicBipartite (stubGraph (1 : Equiv.Perm (Fin 1 × Fin 3))) := by
  rw [cubicBipartite_stubGraph_iff]
  decide

-- Swapping the vertex and stub labels gives the complete graph on two parts of size three.
private example : CubicBipartite (stubGraph (Equiv.prodComm (Fin 3) (Fin 3))) := by
  rw [cubicBipartite_stubGraph_iff]
  decide

private abbrev Orders (G : Fin N → Fin N → Prop) :=
  ∀ i, Fin 3 ≃ {a // G i a}

variable {G : Fin N → Fin N → Prop} [∀ i a, Decidable (G i a)]

private def orderOf (hd : ∀ i, #{a | G i a} = 3) (σ : Deal N)
    (h : stubGraph σ = G) : Orders G := fun i =>
  Equiv.ofBijective (fun t => ⟨(σ (i, t)).1, h ▸ show stubGraph σ i _ from ⟨t, rfl⟩⟩)
    ((Fintype.bijective_iff_surjective_and_card _).mpr (by
      constructor
      · rintro ⟨a, ha⟩
        rw [← h] at ha
        obtain ⟨t, ht⟩ := ha
        exact ⟨t, Subtype.ext ht⟩
      · rw [Fintype.card_fin, Fintype.card_subtype, hd]))

private def wire (row : Orders G) (col : Orders (flip G)) (p : Fin N × Fin 3) :
    Fin N × Fin 3 :=
  let a := row p.1 p.2
  (a.val, (col a.val).symm ⟨p.1, a.property⟩)

omit [∀ i a, Decidable (G i a)] in
private theorem wire_iff (row : Orders G) (col : Orders (flip G)) (i a : Fin N)
    (t u : Fin 3) :
    wire row col (i, t) = (a, u) ↔ (row i t).val = a ∧ (col a u).val = i := by
  unfold wire
  dsimp only
  rw [Prod.mk.injEq]
  apply and_congr_right
  rintro rfl
  rw [Equiv.symm_apply_eq, eq_comm, Subtype.ext_iff]

omit [∀ i a, Decidable (G i a)] in
private theorem wire_inverse (row : Orders G) (col : Orders (flip G)) :
    Function.LeftInverse (wire col row) (wire row col) := by
  rintro ⟨i, t⟩
  generalize he : wire row col (i, t) = q
  obtain ⟨a, u⟩ := q
  exact (wire_iff col row a i u t).mpr ((wire_iff row col i a t u).mp he).symm

private def matchOrders (row : Orders G) (col : Orders (flip G)) : Deal N :=
  ⟨wire row col, wire col row, wire_inverse row col, wire_inverse col row⟩

omit [∀ i a, Decidable (G i a)] in
private theorem matchOrders_graph (row : Orders G) (col : Orders (flip G)) :
    stubGraph (matchOrders row col) = G := by
  funext i a
  apply propext
  exact ⟨fun ⟨t, ht⟩ => ht ▸ (row i t).property,
    fun h => ⟨(row i).symm ⟨a, h⟩, congrArg Subtype.val ((row i).apply_symm_apply _)⟩⟩

private def ordersEquiv (hd : CubicBipartite G) :
    {σ : Deal N // stubGraph σ = G} ≃ Orders G × Orders (fun a i => G i a) where
  toFun σ := (orderOf ((cubicBipartite_iff_card_filter G).mp hd).1 σ.val σ.property,
    orderOf (G := fun a i => G i a) ((cubicBipartite_iff_card_filter G).mp hd).2 σ.val.symm (by
      refine Eq.trans ?_ (congrArg flip σ.property)
      exact funext fun a => funext fun i => propext (stubGraph_symm _ _ _)))
  invFun o := ⟨matchOrders o.1 o.2, matchOrders_graph _ _⟩
  left_inv := by
    rintro ⟨σ, h⟩
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i, t⟩
    generalize he : σ (i, t) = q
    obtain ⟨a, u⟩ := q
    apply (wire_iff _ _ i a t u).mpr
    exact ⟨congrArg Prod.fst he, congrArg Prod.fst (σ.symm_apply_eq.mpr he.symm)⟩
  right_inv := by
    rintro ⟨row, col⟩
    exact Prod.ext (funext fun i => Equiv.ext fun t => Subtype.ext rfl)
      (funext fun a => Equiv.ext fun u => Subtype.ext rfl)

private theorem card_orders (h : ∀ i, #{a | G i a} = 3) :
    Fintype.card (Orders G) = 6 ^ N := by
  have hc (i) : Fintype.card (Fin 3 ≃ {a // G i a}) = 6 := by
    have he : Fintype.card {a // G i a} = 3 := by rw [Fintype.card_subtype, h]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq he).symm, Fintype.card_fin]
    rfl
  simp [Orders, Fintype.card_pi, hc]

open Classical in
omit [∀ i a, Decidable (G i a)] in
/-- Each fixed cubic graph arises from exactly `6 ^ (2 * N)` stub matchings
[HeckettCostaWaldchen2026, Appendix A.1, p. 31]. -/
theorem card_stubGraph_eq (hd : CubicBipartite G) :
    #{σ : Equiv.Perm (Fin N × Fin 3) | stubGraph σ = G} = 6 ^ (2 * N) := by
  have hdeg := (cubicBipartite_iff_card_filter G).mp hd
  rw [← Fintype.card_subtype, Fintype.card_congr (ordersEquiv hd), Fintype.card_prod,
    card_orders hdeg.1, card_orders (G := fun a i => G i a) hdeg.2, two_mul, pow_add]

open Classical in
/-- Counting matchings over a family of simple cubic graphs multiplies its size by
the same factor for every family. -/
theorem card_stubGraph_mem (S : Finset (Fin N → Fin N → Prop))
    (h : ∀ G ∈ S, CubicBipartite G) :
    #{σ : Equiv.Perm (Fin N × Fin 3) | stubGraph σ ∈ S} = #S * 6 ^ (2 * N) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat fun G hG => card_stubGraph_eq (h G hG)

end

end Cslib.GameTheory.Debate.SAT
