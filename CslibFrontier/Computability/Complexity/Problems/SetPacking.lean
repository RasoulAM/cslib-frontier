/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Set Packing

`SetPacking` is `SET PACKING`, problem 4 of the Main Theorem of [Karp][Karp1972] (p. 94); see also
[Garey and Johnson, Problem SP3][GareyJohnson1979]. Its instances
(`Cslib.Complexity.SetPackingInstance`, encoded by `Cslib.Complexity.encSetPacking`) pair a list of
sets of natural numbers with a number `k`. An instance is in the problem when at least `k` of the
listed sets, taken at different positions of the list, are pairwise disjoint.

Karp asks whether a family `{Sⱼ}` contains `ℓ` mutually disjoint sets, for a positive integer `ℓ`.

* `k` is any natural number. With `k = 0` the empty selection is a packing, and a `k` above the
  number of listed sets has none.
* The list is Karp's indexed family `{Sⱼ}`, so a set listed twice occupies two positions. Two
  equal non-empty sets are never disjoint, so a collection read as a set of sets differs only when
  the empty set is listed twice.

`NP` membership uses `subsetVerifier`: the certificate selects distinct positions of the list, and
`SetPacking.isPacking` checks that they are positions of the list whose sets are pairwise
disjoint.

## The reduction from independent set

Karp reduces `CLIQUE` to `SET PACKING` [Karp1972, p. 97]; this module uses the standard
transformation from independent sets, which is the same construction on the complement graph.
`IndependentSet.toSetPacking` takes the incidence dual (`SetSystem.incidenceDual`) of the edge
set system (`VertexCover.edgeSetSystem`) over the distinct declared vertices. This gives one set
for each distinct declared vertex `v`: the positions of the proper edges (the listed edges between
two distinct declared vertices) that have `v` as an endpoint. Two distinct vertices have disjoint
sets exactly when no proper edge joins them, so `m` vertices form an independent set exactly when
`m` of the sets are pairwise disjoint (`IndependentSet.toSetPacking_mem_iff`). Listing each
vertex once matters: two copies of an isolated vertex would give two disjoint empty sets.

## Main definitions

* `Cslib.Complexity.SetPackingInstance`, `Cslib.Complexity.encSetPacking`.
* `Cslib.Complexity.SetPacking`: the decision problem.
* `Cslib.Complexity.SetPacking.isPacking`, with
  `Cslib.Complexity.SetPacking.isPacking_eq_true_iff`: the executable test that selected entries
  are positions of the list whose sets are pairwise disjoint.
* `Cslib.Complexity.IndependentSet.toSetPacking`: the reduction from `IndependentSet`.

## Main results

* `Cslib.Complexity.SetPacking.mem_NP`: `SetPacking ∈ NP encSetPacking`.
* `Cslib.Complexity.IndependentSet.toSetPacking_mem_iff`,
  `Cslib.Complexity.IndependentSet.computableInPolyTime_toSetPacking`,
  `Cslib.Complexity.polyTimeReducible_IndependentSet_SetPacking`: the reduction.
* `Cslib.Complexity.SetPacking_npHard`, `Cslib.Complexity.SetPacking_npComplete`: `SetPacking` is
  `NP`-complete.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem SP3.
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], problem 4 of the Main
  Theorem (p. 94) and `CLIQUE ∝ SET PACKING` (p. 97).
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- An instance `(sets, k)` of **Set Packing**. -/
@[ext]
structure SetPackingInstance where
  /-- The collection of sets, in order; a set may be listed more than once. -/
  sets : List (List ℕ)
  /-- The number of pairwise disjoint sets asked for. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Framed `encNatSetList` followed by binary `encNat`, encoding `SetPackingInstance`. -/
enc_structure encSetPacking : SetPackingInstance where
  sets : encNatSetList,
  k : encNat

attribute [fun_prop] encSetPacking_sets_polyTime encSetPacking_k_polyTime encSetPacking_mk_polyTime

/-- The instances with at least `k` pairwise disjoint sets, Karp's `SET PACKING` [Karp1972,
problem 4 of the Main Theorem]: at least `k` positions of the list of sets such that the sets at
two different selected positions have no common element. See also [Garey and Johnson, Problem
SP3][GareyJohnson1979]. -/
def SetPacking : Set SetPackingInstance :=
  {x | ∃ I : Finset ℕ, (∀ i ∈ I, i < x.sets.length) ∧ x.k ≤ I.card ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ x.sets.getD i [], u ∉ x.sets.getD j []}

namespace SetPacking

/-- Whether every entry of `I` is a position of `sets` and the sets at two different entries are
disjoint. For example, `isPacking [[1, 2], [2, 3], [4]] [0, 2] = true`, while
`isPacking [[1, 2], [2, 3], [4]] [0, 1] = false` and `isPacking [] [0] = false`. -/
def isPacking (sets : List (List ℕ)) (I : List ℕ) : Bool :=
  I.all (fun i => decide (i < sets.length)) && I.all fun i => I.all fun j =>
    i == j || (sets.getD i []).all fun u => !(sets.getD j []).contains u

/-- `isPacking sets I` holds exactly when every entry of `I` is a position of `sets` and the sets
at two different entries of `I` have no common element. -/
theorem isPacking_eq_true_iff (sets : List (List ℕ)) (I : List ℕ) :
    isPacking sets I = true ↔ (∀ i ∈ I, i < sets.length) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ sets.getD i [], u ∉ sets.getD j [] := by
  simp only [isPacking, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  refine and_congr_right' (forall₂_congr fun i _ => forall₂_congr fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, false_or, ne_eq, not_false_eq_true, forall_const, ← Bool.not_eq_true,
      List.contains_iff_mem]

/-- The packing test is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isPacking :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isPacking p.1 p.2)
      (encProd encNatSetList (encList encUnary)) encBool := by
  unfold isPacking
  fun_prop

/-! ### Membership in `NP` -/

/-- The check of a selection `q.2` of positions of the instance `q.1`: it has at least `k` entries,
and `isPacking` holds. Only `mem_NP` uses it, on duplicate-free selections of positions. -/
private def check (q : SetPackingInstance × List ℕ) : Bool :=
  decide (q.1.k ≤ q.2.length) && isPacking q.1.sets q.2

/-- The check of a selection of positions is polynomial-time. -/
@[fun_prop]
private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encSetPacking (encList encUnary)) encBool := by
  unfold check
  fun_prop

/-- `SetPacking` belongs to `NP`: the certificate selects positions of the list of sets, and the
check counts them and tests `isPacking`. -/
theorem mem_NP : SetPacking ∈ NP encSetPacking := by
  have hvs : ComputableInPolyTime (fun x : SetPackingInstance => List.range x.sets.length)
      encSetPacking (encList encUnary) := by fun_prop
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (vs := fun x => List.range x.sets.length)
    (P := fun x I => x.k ≤ I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ x.sets.getD i [], u ∉ x.sets.getD j [])
    hvs computableInPolyTime_check fun x l hl hvl => by
      have hb : ∀ i ∈ l, i < x.sets.length := fun i hi => List.mem_range.1 (hvl i hi)
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, isPacking_eq_true_iff,
        List.toFinset_card_of_nodup hl, List.mem_toFinset]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hb, h.2⟩⟩
  convert hmem using 1
  ext x
  simp only [SetPacking, Set.mem_ofPred_eq, List.mem_range]

end SetPacking

/-! ### Reduction from independent sets -/

namespace IndependentSet

/-- **The reduction from `IndependentSet`**: the sets of the incidence dual of the edge set
system over the distinct declared vertices, one for each distinct declared vertex `v` (the
positions of the proper edges at `v`), and the same target. -/
def toSetPacking (x : IndependentSetInstance) : SetPackingInstance :=
  ⟨(SetSystem.incidenceDual
    ⟨x.graph.distinctVertices, (VertexCover.edgeSetSystem x.graph).sets⟩).sets, x.m⟩

/-- The set of `v` in `toSetPacking`: the positions of the proper edges of `G` at `v`. -/
private def column (G : Graph) (v : ℕ) : List ℕ :=
  (List.range (VertexCover.edgeSetSystem G).sets.length).filter
    fun j => decide (v ∈ (VertexCover.edgeSetSystem G).sets.getD j [])

private theorem toSetPacking_eq (G : Graph) (m : ℕ) :
    toSetPacking ⟨G, m⟩ = ⟨G.distinctVertices.map (column G), m⟩ :=
  rfl

private theorem mem_column {G : Graph} {v j : ℕ} :
    j ∈ column G v ↔ ∃ h : j < (VertexCover.properEdges G).length,
      v = (VertexCover.properEdges G)[j].1 ∨ v = (VertexCover.properEdges G)[j].2 := by
  have hlen : (VertexCover.edgeSetSystem G).sets.length = (VertexCover.properEdges G).length :=
    List.length_map _
  simp only [column, List.mem_filter, List.mem_range, decide_eq_true_eq, hlen]
  constructor
  · rintro ⟨hj, h⟩
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj)] at h
    exact ⟨hj, by simpa [VertexCover.edgeSetSystem] using h⟩
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem _ _ (hlen ▸ hj)]
    simpa [VertexCover.edgeSetSystem] using h

/-- The sets of two distinct declared vertices are disjoint exactly when no edge joins them. -/
private theorem disjoint_column_iff {G : Graph} {u v : ℕ} (hu : u ∈ G.vertices)
    (hv : v ∈ G.vertices) (huv : u ≠ v) :
    (∀ w ∈ column G u, w ∉ column G v) ↔ ¬G.toSimpleGraph.Adj u v := by
  constructor
  · intro h hadj
    obtain ⟨-, he | he⟩ := Graph.toSimpleGraph_adj.1 hadj
    · have hmem : (u, v) ∈ VertexCover.properEdges G :=
        VertexCover.mem_properEdges.2 ⟨he, hu, hv, huv⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      exact h j (mem_column.2 ⟨hj, Or.inl (by rw [hjeq])⟩)
        (mem_column.2 ⟨hj, Or.inr (by rw [hjeq])⟩)
    · have hmem : (v, u) ∈ VertexCover.properEdges G :=
        VertexCover.mem_properEdges.2 ⟨he, hv, hu, huv.symm⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      exact h j (mem_column.2 ⟨hj, Or.inr (by rw [hjeq])⟩)
        (mem_column.2 ⟨hj, Or.inl (by rw [hjeq])⟩)
  · intro hna w hwu hwv
    obtain ⟨hj, hu'⟩ := mem_column.1 hwu
    obtain ⟨_, hv'⟩ := mem_column.1 hwv
    obtain ⟨he, -, -, hne⟩ := VertexCover.mem_properEdges.1 (List.getElem_mem hj)
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact hna (Graph.toSimpleGraph_adj.2 ⟨huv, Or.inl (by rw [hu', hv']; exact he)⟩)
    · exact hna (Graph.toSimpleGraph_adj.2 ⟨huv, Or.inr (by rw [hu', hv']; exact he)⟩)
    · exact huv (hu'.trans hv'.symm)

/-- The reduction `toSetPacking` is polynomial-time. -/
theorem computableInPolyTime_toSetPacking :
    ComputableInPolyTime toSetPacking encIndependentSetInstance encSetPacking := by
  unfold toSetPacking
  fun_prop

/-- **Independent sets are packings of the edge sets of their vertices.** `m` distinct declared
vertices with no edge between them give `m` pairwise disjoint sets, and conversely. -/
theorem toSetPacking_mem_iff (x : IndependentSetInstance) :
    toSetPacking x ∈ SetPacking ↔ x ∈ IndependentSet := by
  obtain ⟨G, m⟩ := x
  rw [mem_IndependentSet_iff_mk, toSetPacking_eq]
  have hnd : G.distinctVertices.Nodup := G.nodup_distinctVertices
  have hmem : ∀ v, v ∈ G.distinctVertices ↔ v ∈ G.vertices := fun v => Graph.mem_distinctVertices
  have hlen : (G.distinctVertices.map (column G)).length = G.distinctVertices.length :=
    List.length_map _
  have hset : ∀ i, i < G.distinctVertices.length → (G.distinctVertices.map (column G)).getD i [] =
      column G (G.distinctVertices.getD i 0) := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have hget : ∀ u ∈ G.distinctVertices,
      G.distinctVertices.getD (G.distinctVertices.idxOf u) 0 = u := fun u hu => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hu]
  constructor
  · rintro ⟨I, hI, hk, hpack⟩
    simp only [hlen] at hI
    obtain ⟨I', hsub, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ I.card from hk)
    have hval : ∀ i ∈ I', G.distinctVertices.getD i 0 ∈ G.vertices := fun i hi => by
      rw [List.getD_eq_getElem _ _ (hI i (hsub hi))]
      exact (hmem _).1 (List.getElem_mem _)
    have hinj : Set.InjOn (fun i => G.distinctVertices.getD i 0) ↑I' := by
      intro i hi j hj hij
      simp only [List.getD_eq_getElem _ _ (hI i (hsub hi)),
        List.getD_eq_getElem _ _ (hI j (hsub hj))] at hij
      exact hnd.getElem_inj_iff.1 hij
    refine ⟨I'.image fun i => G.distinctVertices.getD i 0, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact hval i hi
    · refine (SimpleGraph.isNIndepSet_iff _ _ _).2 ⟨?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        have hij : i ≠ j := fun h => huv (h ▸ rfl)
        have := hpack i (hsub hi) j (hsub hj) hij
        rw [hset i (hI i (hsub hi)), hset j (hI j (hsub hj))] at this
        exact (disjoint_column_iff (hval i hi) (hval j hj) huv).1 this
      · rw [Finset.card_image_of_injOn hinj, hcard]
  · rintro ⟨S, hS, hind⟩
    obtain ⟨hind, hcard⟩ := (SimpleGraph.isNIndepSet_iff _ _ _).1 hind
    have hinj : Set.InjOn (fun v => G.distinctVertices.idxOf v) ↑S := fun v hv w _ h =>
      (List.idxOf_inj ((hmem v).2 (hS v hv))).1 h
    refine ⟨S.image fun v => G.distinctVertices.idxOf v, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      rw [hlen]
      exact List.idxOf_lt_length_iff.2 ((hmem v).2 (hS v hv))
    · change m ≤ _
      rw [Finset.card_image_of_injOn hinj, hcard]
    · intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
      have huv : u ≠ v := fun h => hij (h ▸ rfl)
      have hlt : ∀ w ∈ S, G.distinctVertices.idxOf w < G.distinctVertices.length := fun w hw =>
        List.idxOf_lt_length_iff.2 ((hmem w).2 (hS w hw))
      rw [hset _ (hlt u hu), hset _ (hlt v hv), hget u ((hmem u).2 (hS u hu)),
        hget v ((hmem v).2 (hS v hv))]
      exact (disjoint_column_iff (hS u hu) (hS v hv) huv).2 (hind hu hv huv)

end IndependentSet

/-- `IndependentSet` reduces to `SetPacking` in polynomial time via
`IndependentSet.toSetPacking`. -/
theorem polyTimeReducible_IndependentSet_SetPacking :
    PolyTimeReducible encIndependentSetInstance encSetPacking IndependentSet SetPacking :=
  ⟨IndependentSet.toSetPacking, IndependentSet.computableInPolyTime_toSetPacking,
    fun x => (IndependentSet.toSetPacking_mem_iff x).symm⟩

/-- `SetPacking` is `NP`-hard. -/
theorem SetPacking_npHard : NPHard encSetPacking SetPacking :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_SetPacking

/-- **`SetPacking` is NP-complete** [Karp1972, Main Theorem, problem 4], with the target in binary
and any `k ∈ ℕ`; see also [Garey and Johnson, Problem SP3][GareyJohnson1979]. -/
theorem SetPacking_npComplete : NPComplete encSetPacking SetPacking :=
  ⟨SetPacking.mem_NP, SetPacking_npHard⟩

end Cslib.Complexity
