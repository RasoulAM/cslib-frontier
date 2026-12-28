/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndexedEdgeColoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equitable coloring of indexed bipartite edges

A finite set of edge IDs has two endpoint maps. At each endpoint, split its incident edges
into full blocks of size `k` and at most one smaller block. Kőnig's indexed edge-coloring
criterion gives a proper coloring on the resulting clones. Each full block then contains
every color, and each block contains each color at most once.

The formulation uses edge IDs to allow parallel edges. De Werra studied equitable edge
colorings, in which the incident counts of any two colors at a vertex differ by at most one.

To test a proposed palette of `k` colors for a bipartite `f`-coloring without computing a
coloring, take `f` as the per-color vertex capacity on each side and check that every degree
is at most `k` times its capacity. For positive capacities, this is equivalent to checking
that every ceiling of degree divided by capacity is at most `k`. The degree bounds also
handle zero capacities, which are feasible only at isolated vertices.

## Main results

* `Cslib.Combinatorics.exists_equitable_bipartite_indexed_edgeColoring`: all per-color endpoint
  counts lie between the floor and ceiling of degree divided by the palette size.
* `Cslib.Combinatorics.bipartite_indexed_edgeColoring_capacity_iff`: simultaneous vertex
  capacities can be met in every color exactly when the total degrees meet the scaled capacities.

## References

* [DeWerra1971], abstract on p. 3, gives background on equitable edge coloring.
* [Konig1916] gives background on bipartite edge coloring.
* [ZhouNishizeki1999], §2, p. 272, defines `f`-coloring and records the known bipartite
  optimum for positive capacities. The capacity criterion here is an independent formulation.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics

open Finset

/-- Split each endpoint fiber into clones that can be properly colored with `k` colors.
Any such coloring balances the counts in the original fiber. -/
private theorem exists_endpointClones {ι A : Type*} [DecidableEq A]
    (E : Finset ι) (f : ι → A) {k : ℕ} (hk : 0 < k) :
    ∃ clone : ι → A × ℕ, (∀ p, (E.filter fun e => clone e = p).card ≤ k) ∧
      ∀ col : ι → ℕ, (∀ e ∈ E, col e < k) →
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, clone e₁ = clone e₂ → col e₁ = col e₂ → e₁ = e₂) →
        ∀ v c, c < k →
          (E.filter fun e => f e = v).card / k ≤
              (E.filter fun e => f e = v ∧ col e = c).card ∧
            (E.filter fun e => f e = v ∧ col e = c).card ≤
              (E.filter fun e => f e = v).card ⌈/⌉ k := by
  classical
  let fiber := fun v => E.filter fun e => f e = v
  let order (v : A) := (fiber v).equivFin
  let rank (v : A) (e : ι) : ℕ :=
    if he : e ∈ fiber v then (order v ⟨e, he⟩).val else 0
  let clone (e : ι) := (f e, rank (f e) e / k)
  let block (v : A) (j : ℕ) := E.filter fun e => clone e = (v, j)
  have memBlock {v j e} : e ∈ block v j ↔ e ∈ fiber v ∧ rank v e / k = j := by
    simp only [block, fiber, clone, mem_filter, Prod.mk.injEq, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun h => by rw [h]
  have rankOfMem {v e} (he : e ∈ fiber v) :
      rank v e = (order v ⟨e, he⟩).val := dite_eq_left he
  have blockSize (v : A) (j : ℕ) : (block v j).card ≤ k := by
    rw [← card_range k]
    refine card_le_card_of_injOn (fun e => rank v e % k)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)) ?_
    intro e he e' he' hmod
    obtain ⟨heF, heJ⟩ := memBlock.mp he
    obtain ⟨he'F, he'J⟩ := memBlock.mp he'
    change rank v e % k = rank v e' % k at hmod
    have hr : rank v e = rank v e' := by
      rw [← Nat.div_add_mod (rank v e) k, ← Nat.div_add_mod (rank v e') k, heJ, he'J, hmod]
    rw [rankOfMem heF, rankOfMem he'F] at hr
    exact congrArg Subtype.val ((order v).injective (Fin.ext hr))
  refine ⟨clone, fun (v, j) => blockSize v j, ?_⟩
  intro col hlt hproper v c hc
  let colored := E.filter fun e => f e = v ∧ col e = c
  have degreeBound : (fiber v).card ≤ ((fiber v).card ⌈/⌉ k) * k := by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  constructor
  · rw [← card_range ((fiber v).card / k)]
    apply card_le_card_of_surjOn (fun e => rank v e / k)
    intro j hj
    have full : (j + 1) * k ≤ (fiber v).card :=
      (Nat.le_div_iff_mul_le hk).mp (mem_range.mp hj)
    have fullSize : k ≤ (block v j).card := by
      rw [← card_range k]
      apply card_le_card_of_surjOn (fun e => rank v e % k)
      intro i hi
      have hi' := mem_range.mp hi
      have hr : k * j + i < (fiber v).card := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j k] at full
        omega
      let e := (order v).symm ⟨k * j + i, hr⟩
      have her : rank v e.val = k * j + i := by
        rw [rankOfMem e.property]
        change ((order v) ((order v).symm ⟨k * j + i, hr⟩)).val = _
        rw [Equiv.apply_symm_apply]
      exact ⟨e.val, memBlock.mpr ⟨e.property, by
        rw [her, Nat.mul_add_div hk, Nat.div_eq_of_lt hi', Nat.add_zero]⟩,
        by
          change rank v e.val % k = i
          rw [her, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']⟩
    have hmem {e} (he : e ∈ block v j) := (mem_filter.mp he).1
    obtain ⟨e, he, hec⟩ := surjOn_of_injOn_of_card_le col
      (fun _ he => mem_range.mpr (hlt _ (hmem he)))
      (fun _ he _ he' h => hproper _ (hmem he) _ (hmem he')
        ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h)
      (by simpa only [card_range] using fullSize) (mem_range.mpr hc)
    obtain ⟨hef, hej⟩ := memBlock.mp he
    exact ⟨e, mem_filter.mpr ⟨hmem he, (mem_filter.mp hef).2, hec⟩, hej⟩
  · rw [← card_range ((fiber v).card ⌈/⌉ k)]
    refine card_le_card_of_injOn (s := colored) (fun e => rank v e / k) ?_ ?_
    · intro e he
      obtain ⟨heE, hev, _⟩ := mem_filter.mp he
      have hef : e ∈ fiber v := mem_filter.mpr ⟨heE, hev⟩
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hk, rankOfMem hef]
      exact (order v ⟨e, hef⟩).isLt.trans_le degreeBound
    · intro e he e' he' hj
      obtain ⟨heE, hev, hec⟩ := mem_filter.mp he
      obtain ⟨he'E, he'v, he'c⟩ := mem_filter.mp he'
      change rank v e / k = rank v e' / k at hj
      exact hproper e heE e' he'E
        (by simp only [clone, hev, he'v, hj]) (hec.trans he'c.symm)

/-- For a positive palette size `k`, a finite set of bipartite edge IDs has a coloring in
which the number of edges of any given color incident to a vertex is between the floor
and ceiling of its degree divided by `k`. Distinct IDs may have the same endpoints. -/
theorem exists_equitable_bipartite_indexed_edgeColoring {ι A B : Type*}
    [DecidableEq A] [DecidableEq B] (E : Finset ι) (left : ι → A) (right : ι → B)
    {k : ℕ} (hk : 0 < k) :
    ∃ col : ι → ℕ, (∀ e ∈ E, col e < k) ∧
      (∀ a c, c < k →
        (E.filter fun e => left e = a).card / k ≤
            (E.filter fun e => left e = a ∧ col e = c).card ∧
          (E.filter fun e => left e = a ∧ col e = c).card ≤
            (E.filter fun e => left e = a).card ⌈/⌉ k) ∧
      (∀ b c, c < k →
        (E.filter fun e => right e = b).card / k ≤
            (E.filter fun e => right e = b ∧ col e = c).card ∧
          (E.filter fun e => right e = b ∧ col e = c).card ≤
            (E.filter fun e => right e = b).card ⌈/⌉ k) := by
  obtain ⟨leftClone, hl, hlBalance⟩ := exists_endpointClones E left hk
  obtain ⟨rightClone, hr, hrBalance⟩ := exists_endpointClones E right hk
  obtain ⟨col, hlt, hproper⟩ :=
    (Choosability.bipartite_indexed_edgeColoring_iff E leftClone rightClone k).2 ⟨hl, hr⟩
  have separated (e₁ : ι) (he₁ : e₁ ∈ E) (e₂ : ι) (he₂ : e₂ ∈ E)
      (hEnds : leftClone e₁ = leftClone e₂ ∨ rightClone e₁ = rightClone e₂)
      (hColor : col e₁ = col e₂) : e₁ = e₂ := by
    by_contra hne
    exact hproper e₁ he₁ e₂ he₂ hne hEnds hColor
  exact ⟨col, hlt, hlBalance col hlt (fun e₁ h₁ e₂ h₂ h => separated e₁ h₁ e₂ h₂ (Or.inl h)),
    hrBalance col hlt (fun e₁ h₁ e₂ h₂ h => separated e₁ h₁ e₂ h₂ (Or.inr h))⟩

private theorem endpoint_degree_le_mul_of_color_capacity {ι A : Type*} [DecidableEq A]
    {E : Finset ι} (f : ι → A) (cap : A → ℕ) {k : ℕ} {col : ι → ℕ}
    (hlt : ∀ e ∈ E, col e < k)
    (hcap : ∀ v c, c < k → (E.filter fun e => f e = v ∧ col e = c).card ≤ cap v)
    (v : A) : (E.filter fun e => f e = v).card ≤ k * cap v := by
  rw [card_eq_sum_card_fiberwise (f := col) (t := range k)
    (fun _ he => mem_range.mpr (hlt _ (mem_filter.mp he).1))]
  calc
    _ ≤ ∑ c ∈ range k, cap v := by
      exact sum_le_sum fun c hc => by simpa only [filter_filter] using hcap v c (mem_range.mp hc)
    _ = k * cap v := by simp

/-- An assignment of the edge IDs to a palette of `k` colors, allowing unused colors and
respecting both vertex capacity functions in each color, exists exactly when every vertex
degree is at most `k` times its capacity.

For positive capacities, test a proposed palette for bipartite `f`-coloring without computing
the coloring by checking that the ceiling of degree divided by capacity at every vertex is
at most `k`. See [ZhouNishizeki1999], §2, p. 272, for background on the known bipartite optimum.
The degree bounds permit zero capacity only at isolated vertices. A palette of size zero is
feasible precisely when the edge set is empty. -/
theorem bipartite_indexed_edgeColoring_capacity_iff {ι A B : Type*}
    [DecidableEq A] [DecidableEq B] (E : Finset ι) (left : ι → A) (right : ι → B)
    (k : ℕ) (leftCap : A → ℕ) (rightCap : B → ℕ) :
    (∃ col : ι → ℕ, (∀ e ∈ E, col e < k) ∧
      (∀ a c, c < k → (E.filter fun e => left e = a ∧ col e = c).card ≤ leftCap a) ∧
      (∀ b c, c < k → (E.filter fun e => right e = b ∧ col e = c).card ≤ rightCap b)) ↔
    (∀ a, (E.filter fun e => left e = a).card ≤ k * leftCap a) ∧
      (∀ b, (E.filter fun e => right e = b).card ≤ k * rightCap b) := by
  constructor
  · rintro ⟨col, hlt, hl, hr⟩
    exact ⟨endpoint_degree_le_mul_of_color_capacity left leftCap hlt hl,
      endpoint_degree_le_mul_of_color_capacity right rightCap hlt hr⟩
  · rintro ⟨hl, hr⟩
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · have hE : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
        have hpos : 0 < (E.filter fun x => left x = left e).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
        exact hpos.not_ge (by simpa only [Nat.zero_mul] using hl (left e))
      subst E
      exact ⟨fun _ => 0, by simp⟩
    · obtain ⟨col, hlt, hlBalance, hrBalance⟩ :=
        exists_equitable_bipartite_indexed_edgeColoring E left right hk
      exact ⟨col, hlt,
        fun a c hc => (hlBalance a c hc).2.trans ((ceilDiv_le_iff_le_mul hk).mpr (hl a)),
        fun b c hc => (hrBalance b c hc).2.trans ((ceilDiv_le_iff_le_mul hk).mpr (hr b))⟩

-- Five parallel IDs and two parallel IDs form disconnected components; vertex 2 is isolated.
private example :
    let endpoint (e : ℕ) : ℕ := if e < 5 then 0 else 1
    ∃ col : ℕ → ℕ, (∀ e ∈ range 7, col e < 2) ∧ ∀ c < 2,
      (2 ≤ ((range 7).filter fun e => endpoint e = 0 ∧ col e = c).card ∧
        ((range 7).filter fun e => endpoint e = 0 ∧ col e = c).card ≤ 3) ∧
      ((range 7).filter fun e => endpoint e = 1 ∧ col e = c).card = 1 ∧
      ((range 7).filter fun e => endpoint e = 2 ∧ col e = c).card = 0 := by
  intro endpoint
  have h0 : ((range 7).filter fun e => endpoint e = 0).card = 5 := by decide
  have h1 : ((range 7).filter fun e => endpoint e = 1).card = 2 := by decide
  have h2 : ((range 7).filter fun e => endpoint e = 2).card = 0 := by decide
  obtain ⟨col, hlt, hl, hr⟩ :=
    exists_equitable_bipartite_indexed_edgeColoring (range 7) endpoint endpoint (by decide : 0 < 2)
  refine ⟨col, hlt, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · have h := hl 0 c hc
    rw [h0] at h
    exact h
  · have h := hr 1 c hc
    rw [h1] at h
    exact le_antisymm h.2 h.1
  · have h := hl 2 c hc
    rw [h2] at h
    exact Nat.eq_zero_of_le_zero h.2

-- With one color every edge at the vertex belongs to that color.
private example :
    ∃ col : ℕ → ℕ, (∀ e ∈ range 5, col e < 1) ∧
      ((range 5).filter fun e => col e = 0).card = 5 := by
  obtain ⟨col, hlt, hl, _⟩ :=
    exists_equitable_bipartite_indexed_edgeColoring (range 5) (fun _ => 0) (fun _ => 0)
      Nat.zero_lt_one
  have h := hl 0 0 Nat.zero_lt_one
  simp only [true_and, filter_true, card_range] at h
  exact ⟨col, hlt, le_antisymm h.2 h.1⟩

-- Two parallel IDs fit in one color with capacity two at both endpoints.
private example :
    let left : ℕ → Fin 2 := fun _ => 0
    let right : ℕ → Fin 2 := fun _ => 1
    ∃ col : ℕ → ℕ, (∀ e ∈ range 2, col e < 1) ∧
      ((range 2).filter fun e => left e = 0 ∧ col e = 0).card ≤ 2 ∧
      ((range 2).filter fun e => right e = 1 ∧ col e = 0).card ≤ 2 := by
  intro left right
  obtain ⟨col, hlt, hl, hr⟩ :=
    (bipartite_indexed_edgeColoring_capacity_iff (range 2) left right 1
      (fun _ => 2) (fun _ => 2)).2 (by decide)
  exact ⟨col, hlt, hl 0 0 Nat.zero_lt_one, hr 1 0 Nat.zero_lt_one⟩

-- The same palette is infeasible when the right incident capacity is zero.
private example :
    let left : ℕ → Fin 2 := fun _ => 0
    let right : ℕ → Fin 2 := fun _ => 1
    ¬ (∃ col : ℕ → ℕ, (∀ e ∈ range 2, col e < 1) ∧
      (∀ a c, c < 1 → ((range 2).filter fun e => left e = a ∧ col e = c).card ≤ 2) ∧
      (∀ b c, c < 1 → ((range 2).filter fun e => right e = b ∧ col e = c).card ≤ 0)) := by
  intro left right
  rw [bipartite_indexed_edgeColoring_capacity_iff (leftCap := fun _ => 2)
    (rightCap := fun _ => 0)]
  decide

-- The empty edge set admits zero colors, even with zero vertex capacity.
private example :
    ∃ col : ℕ → ℕ, ∀ e ∈ (∅ : Finset ℕ), col e < 0 := by
  obtain ⟨col, hlt, _, _⟩ :=
    (bipartite_indexed_edgeColoring_capacity_iff (∅ : Finset ℕ)
      (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (fun _ => 0)).2 (by simp)
  exact ⟨col, hlt⟩

end Cslib.Combinatorics
