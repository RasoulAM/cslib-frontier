/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.NegativeTriangle
public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Set.Card
import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Algorithms.TemporalNetworks.SmallestNetwork
import Mathlib.Basic.Finite.Sum

/-!
# Negative triangles from smallest temporal networks

A network of time constraints often has constraints that follow from others. This file shows that
finding a smallest network with the same schedules is at least as hard as finding the pairs that lie
on a negative triangle of a weighted graph (`ShortestPaths.OnNegTriangle`). By
[VassilevskaWilliamsWilliams2018] (Theorem 1.1 of the conference version), if negative triangles can
be detected in time `O(n ^ (3 - δ))` for some `δ > 0`, up to polylogarithmic factors in the size of
the weights, then so can all-pairs shortest paths, for some other `δ > 0`. This suggests that the
cubic time of the known methods for dense networks is hard to improve by a polynomial factor.

## The reduction

A tripartite graph with weights `A i k`, `B k j` and `C i j` gives a network with one time-point for
each vertex (`triangleNetwork`). There are constraints from `i` to `k`, from `k` to `j` and from `i`
to `j`. The weights of `A` and `B` are shifted by a constant `S`, and a weight `c` of `C` becomes
`2 * S - 1 - c`. So `i`, `j` and `k` form a negative triangle if and only if the constraint from `i`
to `j` follows from the other two (`isNegTriangle_iff`).

The constraints only lead from one part to a later one, so no two time-points are at a fixed
distance, and the smallest network is unique. If `S` is large enough that the constraints from `k`
to `j` are nonnegative, that network is also dispatchable. If the graph has an arc from `i` to `j`,
the smallest network leaves it out exactly if the pair is on a negative triangle
(`ne_top_iff_of_ncard_le`).

## Scope

* The given network is dispatchable (`isDispatchable_triangleNetwork`) and has no uncertain
  durations. So the reduction also applies to networks that are known to be dispatchable, and it
  does so whether or not the result has to be dispatchable.
* This is the correctness of the reduction. The network has `|I| + |K| + |J|` time-points, but
  nothing is proved here about the running time of a program that writes it down. The statement
  about all-pairs shortest paths is not formalized here either.
  `CslibFrontier.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences` has reductions of the
  source that count queries.
* The cubic bound is of interest for dense networks. For networks with few constraints, faster
  methods are known.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.triangleNetwork`: the network of a weighted tripartite graph.

## Main results

* `Cslib.Algorithms.TemporalNetworks.ne_top_iff_of_ncard_le`: a smallest network with the same
  schedules has a constraint from `i` to `j` if and only if the graph has an arc there that is on no
  negative triangle.
* `Cslib.Algorithms.TemporalNetworks.hasNegTriangle_iff_exists_eq_top`: the graph has a negative
  triangle if and only if the smallest network leaves out one of these arcs.

## References

* [Vassilevska Williams and Williams, *Subcubic Equivalences Between Path, Matrix, and Triangle
  Problems*][VassilevskaWilliamsWilliams2018]. Negating the weights of one side to turn a negative
  triangle into a comparison is from Section 2. The source does not consider temporal networks.
* [Aho, Garey and Ullman, *The Transitive Reduction of a Directed Graph*][AhoGareyUllman1972],
  Theorem 4, which reduces transitive closure to transitive reduction in this way, without weights:
  an arc between two outer layers is left out exactly if there is a path through the middle.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths MinTropical

variable {I J K : Type*}

/-- The network of a weighted tripartite graph. The time-points are its vertices, and `S` shifts the
weights. -/
@[expose] def triangleNetwork (S : ℤ) (A : Matrix I K (MinTropical (WithTop ℤ)))
    (B : Matrix K J (MinTropical (WithTop ℤ))) (C : Matrix I J (MinTropical (WithTop ℤ))) :
    I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ
  | .inl i, .inr (.inl k) => untrop (A i k) + S
  | .inr (.inl k), .inr (.inr j) => untrop (B k j) + S
  | .inl i, .inr (.inr j) => (untrop (C i j)).map fun c => 2 * S - 1 - c
  | _, _ => ⊤

variable {A : Matrix I K (MinTropical (WithTop ℤ))} {B : Matrix K J (MinTropical (WithTop ℤ))}
  {C : Matrix I J (MinTropical (WithTop ℤ))} {S : ℤ}

/-- The way through `k` is no longer than the entry from `i` to `j` if and only if the three form a
negative triangle. -/
theorem isNegTriangle_iff {i : I} {j : J} {k : K} (hij : C i j ≠ 0) :
    IsNegTriangle A B C i j k ↔
      triangleNetwork S A B C (.inl i) (.inr (.inl k)) +
        triangleNetwork S A B C (.inr (.inl k)) (.inr (.inr j)) ≤
      triangleNetwork S A B C (.inl i) (.inr (.inr j)) := by
  simp only [IsNegTriangle, triangleNetwork]
  cases hc : untrop (C i j) with
  | top => exact absurd (untrop_injective (hc.trans untrop_zero.symm)) hij
  | coe c =>
    cases untrop (A i k) with
    | top => simp [WithTop.map_coe, -WithTop.coe_sub, -WithTop.coe_mul]
    | coe a =>
      cases untrop (B k j) with
      | top => simp [WithTop.map_coe, -WithTop.coe_sub, -WithTop.coe_mul]
      | coe b => rw [WithTop.map_coe]; norm_cast; omega

/-! ### Shortest distances -/

/-- The three parts, in the order of the arcs. -/
private def rank : I ⊕ K ⊕ J → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem rank_lt {x y : I ⊕ K ⊕ J} (h : triangleNetwork S A B C x y ≠ ⊤) :
    rank x < rank y := by
  rcases x with i | k | j <;> rcases y with i' | k' | j' <;> simp_all [triangleNetwork, rank]

private theorem rank_le_of_isWalk {x y : I ⊕ K ⊕ J} : ∀ {p},
    (distanceGraph (triangleNetwork S A B C)).IsWalk (fun _ => True) x y p → rank x ≤ rank y
  | [], h => (congrArg rank h).le
  | a :: _, ⟨h, _, hp⟩ => h ▸ (rank_lt a.property).le.trans (rank_le_of_isWalk hp)

/-- There are always shortest distances, because no walk leads back. -/
private theorem exists_dist [Finite I] [Finite J] [Finite K] :
    ∃ d, IsShortestDistanceMatrix (triangleNetwork S A B C) d :=
  exists_isShortestDistanceMatrix_iff_walkWeight_nonneg.mpr fun
    | _, [], _ => le_rfl
    | _, a :: _, ⟨h, _, hp⟩ => absurd ((rank_lt a.property).trans_le (rank_le_of_isWalk hp))
        (h ▸ lt_irrefl _)

/-- A network with constraints from one part to a later one is dispatchable if the ones between the
last two parts are nonnegative. -/
private theorem isDispatchable_of_rank_lt [Finite I] [Finite J] [Finite K]
    {D : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ} (hr : ∀ x y, D x y ≠ ⊤ → rank x < rank y)
    (hD : ∀ k j, 0 ≤ D (.inr (.inl k)) (.inr (.inr j))) : IsDispatchable D :=
  isDispatchable_iff_hasVeePaths.mpr <| hasVeePaths_of_merge (rank := rank)
    (fun x y h => hr x y h.ne_top) fun x y z c e hc he _ hneg => by
      have h₁ := hr x y (hc ▸ WithTop.coe_ne_top)
      have h₂ := hr y z (he ▸ WithTop.coe_ne_top)
      rcases y with _ | k | _ <;> rcases z with _ | _ | j <;> simp only [rank] at h₁ h₂ <;>
        try omega
      exact absurd hneg (not_lt.mpr (by exact_mod_cast he ▸ hD k j))

section Distances

variable {d : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ}

/-- A shortest path between different time-points starts with an arc. -/
private theorem exists_arc (hd : IsShortestDistanceMatrix (triangleNetwork S A B C) d)
    {x y : I ⊕ K ⊕ J} (hxy : x ≠ y) (ht : d x y ≠ ⊤) :
    rank x < rank y ∧ ∃ z, rank x < rank z ∧ (z = y ∨ rank z < rank y) ∧
      triangleNetwork S A B C x z + d z y ≤ d x y := by
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨p, hp, hpw⟩ := hd.walk x y w hw.symm
  cases p with
  | nil => exact absurd hp hxy
  | cons a p =>
    obtain ⟨rfl, -, hp⟩ := hp
    have hr := rank_lt a.property
    rw [ArcGraph.walkWeight_cons] at hpw
    refine ⟨hr.trans_le (rank_le_of_isWalk hp), _, hr, ?_, ?_⟩
    · cases p with
      | nil => exact .inl hp
      | cons b p =>
        obtain ⟨hb, -, hp⟩ := hp
        exact .inr ((congrArg rank hb.symm).trans_lt
          ((rank_lt b.property).trans_le (rank_le_of_isWalk hp)))
    · rw [← hw, ← hpw, WithTop.coe_add, coe_distanceGraph_weight]
      exact add_le_add_right (hd.le_walkWeight hp) _

/-- Between neighbouring parts, only the arc itself is a path. -/
private theorem le_dist (hd : IsShortestDistanceMatrix (triangleNetwork S A B C) d)
    {x y : I ⊕ K ⊕ J} (hr : rank y = rank x + 1) : triangleNetwork S A B C x y ≤ d x y := by
  by_cases ht : d x y = ⊤
  · simp [ht]
  obtain ⟨-, z, h₁, rfl | h₂, h⟩ := exists_arc hd (by rintro rfl; omega) ht
  · rwa [hd.self, add_zero] at h
  · omega

/-- No two time-points are at a fixed distance. -/
private theorem eq_of_atFixedDistance (hd : IsShortestDistanceMatrix (triangleNetwork S A B C) d)
    (x y : I ⊕ K ⊕ J) (h : AtFixedDistance d x y) : x = y :=
  by_contra fun hxy => absurd (exists_arc hd hxy h.ne_top).1
    (exists_arc hd (Ne.symm hxy) h.symm.ne_top).1.not_gt

private theorem rank_lt_of_linkMatrix (hd : IsShortestDistanceMatrix (triangleNetwork S A B C) d)
    (x y : I ⊕ K ⊕ J) (h : linkMatrix d x y ≠ ⊤) : rank x < rank y := by
  unfold linkMatrix at h
  split_ifs at h with hl
  · refine (exists_arc hd ?_ h).1
    rintro rfl
    exact hl.not_atFixedDistance (hd.atFixedDistance_self x)
  · exact absurd rfl h

/-- The links from the first to the last part are the arcs on no negative triangle. -/
private theorem isLink_iff (hd : IsShortestDistanceMatrix (triangleNetwork S A B C) d) (i : I)
    (j : J) : IsLink d (.inl i) (.inr (.inr j)) ↔ C i j ≠ 0 ∧ ¬ OnNegTriangle A B C i j := by
  have hC : triangleNetwork S A B C (.inl i) (.inr (.inr j)) ≠ ⊤ ↔ C i j ≠ 0 := by
    simp only [triangleNetwork, ne_eq, WithTop.map_eq_top_iff]
    exact not_congr ⟨fun h => untrop_injective (h.trans untrop_zero.symm), fun h => by simp [h]⟩
  constructor
  · intro h
    have no (k : K) (hk : triangleNetwork S A B C (.inl i) (.inr (.inl k)) +
        triangleNetwork S A B C (.inr (.inl k)) (.inr (.inr j)) ≤ d (.inl i) (.inr (.inr j))) :
        False := by
      rcases h.or_of_eq (.inr (.inl k)) (le_antisymm ((add_le_add (hd.le _ _) (hd.le _ _)).trans hk)
        (hd.tri _ _ _)) with h | h <;> simpa using eq_of_atFixedDistance hd _ _ h
    obtain ⟨-, z, h₁, hz, hle⟩ := exists_arc hd (by simp) h.ne_top
    rcases z with _ | k | j' <;> simp only [rank] at h₁ hz <;> try omega
    · exact (no k ((add_le_add_right (le_dist hd (by simp [rank])) _).trans hle)).elim
    · obtain rfl : j' = j := by simpa using hz
      rw [hd.self, add_zero] at hle
      have hc := hC.mp (ne_top_of_le_ne_top h.ne_top hle)
      exact ⟨hc, fun ⟨k, hk⟩ => no k (((isNegTriangle_iff hc).mp hk).trans hle)⟩
  · rintro ⟨hc, hno⟩
    have ht := ne_top_of_le_ne_top (hC.mpr hc) (hd.le _ _)
    refine ⟨fun h => by simpa using eq_of_atFixedDistance hd _ _ h, ht, fun z hz => ?_⟩
    by_contra! hn
    have hzi : z ≠ .inl i := fun h => hn.1 (h ▸ hd.atFixedDistance_self _)
    have hzj : z ≠ .inr (.inr j) := fun h => hn.2 (h ▸ hd.atFixedDistance_self _)
    have hz' := WithTop.add_ne_top.mp (hz.trans_ne ht)
    have h₁ := (exists_arc hd hzi.symm hz'.1).1
    have h₂ := (exists_arc hd hzj hz'.2).1
    rcases z with _ | k | _ <;> simp only [rank] at h₁ h₂ <;> try omega
    exact hno ⟨k, (isNegTriangle_iff hc).mpr ((add_le_add (le_dist hd (by simp [rank]))
      (le_dist hd (by simp [rank]))).trans (hz.le.trans (hd.le _ _)))⟩

end Distances

/-! ### Smallest networks -/

section Smallest

variable [Finite I] [Finite J] [Finite K]

/-- The network of a graph is dispatchable. -/
theorem isDispatchable_triangleNetwork (hB : ∀ k j, 0 ≤ untrop (B k j) + S) :
    IsDispatchable (triangleNetwork S A B C) :=
  isDispatchable_of_rank_lt (fun _ _ => rank_lt) hB

/-- **A smallest network shows which arcs are on a negative triangle.** Let `E` have the same
schedules as the network of the graph, and no more entries than any dispatchable network that has
them. Then `E` has an entry from `i` to `j` if and only if the graph has an arc there that is on no
negative triangle. -/
theorem ne_top_iff_of_ncard_le (hB : ∀ k j, 0 ≤ untrop (B k j) + S)
    {E : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ}
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph (triangleNetwork S A B C)).IsFeasiblePotential (fun _ => True) s)
    (hmin : ∀ E' : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ, IsDispatchable E' →
      (∀ s, (distanceGraph E').IsFeasiblePotential (fun _ => True) s ↔
        (distanceGraph (triangleNetwork S A B C)).IsFeasiblePotential (fun _ => True) s) →
      {e : (I ⊕ K ⊕ J) × (I ⊕ K ⊕ J) | E e.1 e.2 ≠ ⊤}.ncard ≤
        {e : (I ⊕ K ⊕ J) × (I ⊕ K ⊕ J) | E' e.1 e.2 ≠ ⊤}.ncard) (i : I) (j : J) :
    E (.inl i) (.inr (.inr j)) ≠ ⊤ ↔ C i j ≠ 0 ∧ ¬ OnNegTriangle A B C i j := by
  obtain ⟨d, hd⟩ := exists_dist (S := S) (A := A) (B := B) (C := C)
  have hl := isGreatest_linkMatrix_of_isFeasiblePotential_iff hd (eq_of_atFixedDistance hd)
  have heq := Set.eq_of_subset_of_ncard_le
    (s := {e : (I ⊕ K ⊕ J) × (I ⊕ K ⊕ J) | linkMatrix d e.1 e.2 ≠ ⊤})
    (fun e he => ne_top_of_le_ne_top he (hl.2 hs e.1 e.2))
    (hmin _ (isDispatchable_of_rank_lt (rank_lt_of_linkMatrix hd) fun k j => by
      unfold linkMatrix
      split_ifs
      exacts [(hB k j).trans
        (le_dist hd (x := .inr (.inl k)) (y := .inr (.inr j)) rfl), le_top]) hl.1)
    (Set.toFinite _)
  refine (Set.ext_iff.mp heq (.inl i, .inr (.inr j))).symm.trans (Iff.trans ?_ (isLink_iff hd i j))
  simp only [Set.mem_ofPred_eq, linkMatrix]
  split_ifs with h
  · exact iff_of_true h.ne_top h
  · simp [h]

/-- **A smallest network decides whether there is a negative triangle**: there is one if and only if
the network leaves out an arc from `I` to `J`. -/
theorem hasNegTriangle_iff_exists_eq_top (hB : ∀ k j, 0 ≤ untrop (B k j) + S)
    {E : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ}
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph (triangleNetwork S A B C)).IsFeasiblePotential (fun _ => True) s)
    (hmin : ∀ E' : I ⊕ K ⊕ J → I ⊕ K ⊕ J → WithTop ℤ, IsDispatchable E' →
      (∀ s, (distanceGraph E').IsFeasiblePotential (fun _ => True) s ↔
        (distanceGraph (triangleNetwork S A B C)).IsFeasiblePotential (fun _ => True) s) →
      {e : (I ⊕ K ⊕ J) × (I ⊕ K ⊕ J) | E e.1 e.2 ≠ ⊤}.ncard ≤
        {e : (I ⊕ K ⊕ J) × (I ⊕ K ⊕ J) | E' e.1 e.2 ≠ ⊤}.ncard) :
    HasNegTriangle A B C ↔ ∃ i j, C i j ≠ 0 ∧ E (.inl i) (.inr (.inr j)) = ⊤ := by
  refine exists₂_congr fun i j => ?_
  have h := ne_top_iff_of_ncard_le hB hs hmin i j
  have hc : OnNegTriangle A B C i j → C i j ≠ 0 := fun ⟨_, hk⟩ => hk.ne_zero_right
  change OnNegTriangle A B C i j ↔ _
  tauto

end Smallest

/-! Three vertices with weights `1`, `1` and `-3` form a negative triangle, and the constraint from
the first to the last follows from the others. With the weight `-2` it does not. -/

private def oneTriangle (c : ℤ) : Unit ⊕ Unit ⊕ Unit → Unit ⊕ Unit ⊕ Unit → WithTop ℤ :=
  triangleNetwork 4 (fun _ _ => trop 1) (fun _ _ => trop 1) fun _ _ => trop (c : WithTop ℤ)

example : (oneTriangle (-3) (.inl ()) (.inr (.inl ())), oneTriangle (-3) (.inr (.inl ()))
    (.inr (.inr ())), oneTriangle (-3) (.inl ()) (.inr (.inr ()))) = (5, 5, 10) := by decide

example : oneTriangle (-2) (.inl ()) (.inr (.inr ())) = 9 := by decide

end Cslib.Algorithms.TemporalNetworks
