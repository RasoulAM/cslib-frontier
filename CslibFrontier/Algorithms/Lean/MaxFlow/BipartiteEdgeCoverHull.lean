/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteEdges
import CslibFrontier.Algorithms.Lean.MaxFlow.PerfectMatchingHull
import CslibFrontier.Foundations.Analysis.Convex.GeneratorOptimum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Basic

/-!
# The unit-box bipartite edge-cover polytope

This independent formulation describes the convex hull of bipartite edge-cover indicators
by support constraints, bounds in `[0, 1]`, and lower bounds on the row and column sums.
The proof gives each possible edge a pair of auxiliary vertices. The complement of the
internal matching entry represents the edge-cover entry, with projection restricted to
graph edges.

## Main definitions

* `IsEdgeCover` says that a finite set of graph edges covers every vertex on both sides.
* `edgeCoverPolytope` is the fractional edge-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_edgeCoverPolytope_iff` characterizes feasible indicators.
* `edgeCoverPolytope_eq_convexHull` identifies the region with the hull of edge-cover indicators.
* `edgeCoverPolytope_nonempty_iff` characterizes feasibility by the absence of isolated vertices.
* `exists_edgeCover_isLeast_iff` characterizes integral attainment for signed linear objectives.

## References

* `matchingPolytopeWithCoverage_eq_convexHull` in `PerfectMatchingHull.lean`.
* Mathlib's `AffineMap.image_convexHull`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix
open Cslib.Algorithms.Lean.Matroid (bipartiteEdges mem_bipartiteEdges)

variable {L R : Type*}

/-- An edge cover uses only graph edges and meets every vertex on both sides. -/
@[expose] def IsEdgeCover (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, G e = true) ∧ (∀ i, ∃ j, (i, j) ∈ M) ∧ ∀ j, ∃ i, (i, j) ∈ M

/-- The fractional bipartite edge covers with every entry in the unit interval. -/
@[expose] def edgeCoverPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) : Set (Matrix L R ℝ) :=
  {x | (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i j, G (i, j) = false → x i j = 0) ∧
    (∀ i, 1 ≤ ∑ j, x i j) ∧ ∀ j, 1 ≤ ∑ i, x i j}

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private theorem one_le_sum_indicator_iff {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    1 ≤ (∑ t, if p t then (1 : ℝ) else 0) ↔ ∃ t, p t := by
  simp only [sum_boole, Nat.one_le_cast, one_le_card, filter_nonempty_iff, mem_univ, true_and]

/-- An indicator satisfies the unit-box edge-cover constraints exactly when its edge set
covers the graph. -/
theorem matchingIndicator_mem_edgeCoverPolytope_iff (G : L × R → Bool) (M : Finset (L × R)) :
    matchingIndicator M ∈ edgeCoverPolytope G ↔ IsEdgeCover G M := by
  constructor
  · intro ⟨_, hz, hr, hc⟩
    exact ⟨(matchingIndicator_support_iff G M).mp hz,
      fun i => (one_le_sum_indicator_iff _).mp (hr i),
      fun j => (one_le_sum_indicator_iff _).mp (hc j)⟩
  · intro ⟨hs, hl, hr⟩
    refine ⟨?_, (matchingIndicator_support_iff G M).mpr hs,
      fun i => (one_le_sum_indicator_iff _).mpr (hl i),
      fun j => (one_le_sum_indicator_iff _).mpr (hr j)⟩
    intro i j
    by_cases he : (i, j) ∈ M <;> simp [matchingIndicator, he, zero_le_one]

omit [DecidableEq L] [DecidableEq R] in
private theorem convex_edgeCoverPolytope (G : L × R → Bool) :
    Convex ℝ (edgeCoverPolytope G) := by
  let entry (i : L) (j : R) := entryLinearMap ℝ ℝ i j
  have entry_apply (i : L) (j : R) (x : Matrix L R ℝ) : entry i j x = x i j := rfl
  have row (i : L) : Convex ℝ {x : Matrix L R ℝ | 1 ≤ ∑ j, x i j} := by
    simpa only [LinearMap.sum_apply, entry_apply] using
      convex_halfSpace_ge (∑ j, entry i j).isLinear 1
  have col (j : R) : Convex ℝ {x : Matrix L R ℝ | 1 ≤ ∑ i, x i j} := by
    simpa only [LinearMap.sum_apply, entry_apply] using
      convex_halfSpace_ge (∑ i, entry i j).isLinear 1
  intro x ⟨hx, hzx, hrx, hcx⟩ y ⟨hy, hzy, hry, hcy⟩ a b ha hb hab
  exact ⟨fun i j =>
      ⟨(convex_halfSpace_ge (entry i j).isLinear 0) (hx i j).1 (hy i j).1 ha hb hab,
       (convex_halfSpace_le (entry i j).isLinear 1) (hx i j).2 (hy i j).2 ha hb hab⟩,
    fun i j h => (convex_hyperplane (entry i j).isLinear 0) (hzx i j h) (hzy i j h) ha hb hab,
    fun i => row i (hrx i) (hry i) ha hb hab, fun j => col j (hcx j) (hcy j) ha hb hab⟩

-- Each pair has an internal edge. Only graph edges have external connections.
private def coverGadget (G : L × R → Bool) : (L ⊕ (L × R)) × (R ⊕ (L × R)) → Bool
  | (.inl _, .inl _) => false
  | (.inl i, .inr e) => G e && decide (e.1 = i)
  | (.inr e, .inl j) => G e && decide (e.2 = j)
  | (.inr e, .inr f) => decide (e = f)

-- Normalize the external entry by the mass at its incident vertex.
private noncomputable def coverSpoke {V E : Type*} [DecidableEq V]
    (endpoint : E → V) (weight : E → ℝ) (mass : V → ℝ) (v : V) (e : E) : ℝ :=
  if endpoint e = v then weight e / mass v else 0

private theorem coverSpoke_nonneg {V E : Type*} [DecidableEq V]
    (endpoint : E → V) {weight : E → ℝ} {mass : V → ℝ} {v : V} {e : E}
    (hw : 0 ≤ weight e) (hm : 1 ≤ mass v) :
    0 ≤ coverSpoke endpoint weight mass v e := by
  unfold coverSpoke
  split
  · exact div_nonneg hw (zero_le_one.trans hm)
  · exact le_rfl

private theorem coverSpoke_zero {V E : Type*} [DecidableEq V]
    (endpoint : E → V) {G : E → Bool} {weight : E → ℝ} {mass : V → ℝ} {v : V} {e : E}
    (hz : G e = false → weight e = 0) (h : (G e && decide (endpoint e = v)) = false) :
    coverSpoke endpoint weight mass v e = 0 := by
  by_cases he : endpoint e = v
  · have hg : G e = false := by simpa [he] using h
    simp [coverSpoke, he, hz hg]
  · simp [coverSpoke, he]

private theorem coverSpoke_capacity {V E : Type*} [Fintype V] [DecidableEq V]
    (endpoint : E → V) {weight : E → ℝ} {mass : V → ℝ} {e : E}
    (hw : 0 ≤ weight e) (hm : 1 ≤ mass (endpoint e)) :
    (∑ v, coverSpoke endpoint weight mass v e) + (1 - weight e) ≤ 1 := by
  simp only [coverSpoke, sum_ite_eq, mem_univ, ite_true]
  exact (add_le_add_left (div_le_self hw hm) _).trans_eq (add_sub_cancel _ _)

private noncomputable def coverLift (x : Matrix L R ℝ) :
    Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ :=
  of fun
    | .inl _, .inl _ => 0
    | .inl i, .inr e => coverSpoke Prod.fst (fun f => x f.1 f.2) (fun k => ∑ j, x k j) i e
    | .inr e, .inl j => coverSpoke Prod.snd (fun f => x f.1 f.2) (fun k => ∑ i, x i k) j e
    | .inr e, .inr f => diagonal (fun e => 1 - x e.1 e.2) e f

private theorem coverLift_mem {G : L × R → Bool} {x : Matrix L R ℝ}
    (hx : x ∈ edgeCoverPolytope G) :
    coverLift x ∈ matchingPolytopeWithCoverage (coverGadget G)
      (univ.map ⟨Sum.inl, Sum.inl_injective⟩) (univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  obtain ⟨hb, hz, hr, hc⟩ := hx
  let weight (e : L × R) := x e.1 e.2
  let rowMass (i : L) := ∑ j, x i j
  let colMass (j : R) := ∑ i, x i j
  have row i : ∑ v, coverLift x (.inl i) v = 1 := by
    simp [coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ← sum_div,
      (zero_lt_one.trans_le (hr i)).ne']
  have col j : ∑ u, coverLift x u (.inl j) = 1 := by
    simp [coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type, ← sum_div,
      (zero_lt_one.trans_le (hc j)).ne']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | e) (j | f)
    · exact le_rfl
    · exact coverSpoke_nonneg Prod.fst (weight := weight) (mass := rowMass) (hb f.1 f.2).1 (hr i)
    · exact coverSpoke_nonneg Prod.snd (weight := weight) (mass := colMass) (hb e.1 e.2).1 (hc j)
    · by_cases he : e = f <;> simp [coverLift, he, (hb f.1 f.2).2]
  · rintro (i | e) (j | f) h
    · rfl
    · exact coverSpoke_zero Prod.fst (weight := weight) (mass := rowMass) (hz f.1 f.2) h
    · exact coverSpoke_zero Prod.snd (weight := weight) (mass := colMass) (hz e.1 e.2) h
    · have hne : e ≠ f := by simpa [coverGadget] using h
      simp [coverLift, hne]
  · rintro (i | e)
    · exact (row i).le
    · simpa only [coverLift, Fintype.sum_sum_type, of_apply, diagonal_apply, sum_ite_eq,
        mem_univ, ite_true, weight, colMass] using
        coverSpoke_capacity Prod.snd (weight := weight) (mass := colMass) (hb e.1 e.2).1 (hc e.2)
  · rintro (j | e)
    · exact (col j).le
    · simpa only [coverLift, Fintype.sum_sum_type, of_apply, diagonal_apply, sum_ite_eq',
        mem_univ, ite_true, weight, rowMass] using
        coverSpoke_capacity Prod.fst (weight := weight) (mass := rowMass) (hb e.1 e.2).1 (hr e.1)
  · exact forall_mem_map.mpr fun i _ => row i
  · exact forall_mem_map.mpr fun j _ => col j

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private noncomputable def coverProjection (G : L × R → Bool) :
    Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ →ᵃ[ℝ] Matrix L R ℝ :=
  let internal : Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ →ₗ[ℝ] Matrix L R ℝ :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0
  AffineMap.const ℝ _ (of fun i j => if G (i, j) = true then 1 else 0) - internal.toAffineMap

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem coverProjection_apply (G : L × R → Bool)
    (A : Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ) (i : L) (j : R) :
    coverProjection G A i j =
      if G (i, j) = true then 1 - A (.inr (i, j)) (.inr (i, j)) else 0 := by
  change (if G (i, j) = true then 1 else 0) -
    (if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0) A = _
  split <;> simp_all

private theorem exists_projected_edge {V W E : Type*} {P : (V ⊕ E) → (W ⊕ E) → Prop}
    {valid : E → Prop} {v : V}
    (hcovered : ∃ t, P (.inl v) t)
    (hedge : ∀ t, P (.inl v) t → Sum.elim (fun _ => False) valid t)
    (huniq : ∀ a b t, P a t → P b t → a = b) :
    ∃ e, valid e ∧ ¬ P (.inr e) (.inr e) := by
  obtain ⟨w | e, he⟩ := hcovered
  · exact False.elim (hedge _ he)
  · exact ⟨e, hedge _ he, fun hi => Sum.inl_ne_inr (huniq _ _ _ he hi)⟩

omit [Fintype L] [Fintype R] in
private theorem coverProjection_matchingIndicator [Finite L] [Finite R] {G : L × R → Bool}
    {M : Finset ((L ⊕ (L × R)) × (R ⊕ (L × R)))}
    (hM : IsMatching (coverGadget G) M)
    (hl : ∀ i : L, Sum.inl i ∈ matchedLeft M)
    (hr : ∀ j : R, Sum.inl j ∈ matchedRight M) :
    coverProjection G (matchingIndicator M) ∈ matchingIndicator '' {N | IsEdgeCover G N} := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  let N : Finset (L × R) :=
    (bipartiteEdges G).filter fun e => (Sum.inr e, Sum.inr e) ∉ M
  have mem_N e : e ∈ N ↔ G e = true ∧ (Sum.inr e, Sum.inr e) ∉ M := by
    rw [mem_filter, mem_bipartiteEdges]
  refine ⟨N, ⟨fun e he => ((mem_N e).mp he).1, ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨⟨i', j⟩, ⟨hg, hi⟩, hn⟩ :=
      exists_projected_edge (valid := fun e => G e = true ∧ e.1 = i)
        (mem_matchedLeft.mp (hl i))
        (by rintro (j | e) he <;> simpa [coverGadget] using hM.1 _ he) hM.2.2
    exact ⟨j, hi ▸ (mem_N _).mpr ⟨hg, hn⟩⟩
  · intro j
    obtain ⟨⟨i, j'⟩, ⟨hg, hj⟩, hn⟩ :=
      exists_projected_edge (P := fun t u => (u, t) ∈ M)
        (valid := fun e => G e = true ∧ e.2 = j) (mem_matchedRight.mp (hr j))
        (by rintro (i | e) he <;> simpa [coverGadget] using hM.1 _ he)
        (fun a b t => hM.2.1 t a b)
    exact ⟨i, hj ▸ (mem_N _).mpr ⟨hg, hn⟩⟩
  · ext i j
    rw [coverProjection_apply]
    by_cases hg : G (i, j) = true <;>
      by_cases hm : (Sum.inr (i, j), Sum.inr (i, j)) ∈ M <;>
      simp [matchingIndicator, mem_N, hg, hm]

/-- The unit-box bipartite edge-cover polytope is the convex hull of edge-cover indicators. -/
theorem edgeCoverPolytope_eq_convexHull (G : L × R → Bool) :
    edgeCoverPolytope G = convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_edgeCoverPolytope G))
  · intro x hx
    have hy := coverLift_mem hx
    rw [matchingPolytopeWithCoverage_eq_convexHull] at hy
    have hp := Set.mem_image_of_mem (coverProjection G) hy
    rw [(coverProjection G).image_convexHull] at hp
    have hproj : coverProjection G (coverLift x) = x := by
      ext i j
      rw [coverProjection_apply]
      cases h : G (i, j)
      · simpa only [h, Bool.false_eq_true, ite_false] using (hx.2.1 i j h).symm
      · simp [coverLift]
    refine hproj ▸ convexHull_mono ?_ hp
    rintro _ ⟨_, ⟨M, ⟨hM, hl, hr⟩, rfl⟩, rfl⟩
    exact coverProjection_matchingIndicator hM
      (fun i => hl (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
      (fun j => hr (mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  · rintro _ ⟨M, hM, rfl⟩
    exact (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem exists_edgeCover_iff [Finite L] [Finite R] (G : L × R → Bool) :
    (∃ M, IsEdgeCover G M) ↔ (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  constructor
  · rintro ⟨M, hs, hl, hr⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := hl i
      exact ⟨j, hs _ hj⟩
    · obtain ⟨i, hi⟩ := hr j
      exact ⟨i, hs _ hi⟩
  · rintro ⟨hl, hr⟩
    let _ := Fintype.ofFinite L
    let _ := Fintype.ofFinite R
    exact ⟨bipartiteEdges G, fun _ he => mem_bipartiteEdges.mp he,
      fun i => (hl i).imp fun _ => mem_bipartiteEdges.mpr,
      fun j => (hr j).imp fun _ => mem_bipartiteEdges.mpr⟩

omit [DecidableEq L] [DecidableEq R] in
/-- The unit-box edge-cover region is feasible exactly when every vertex has an incident edge. -/
theorem edgeCoverPolytope_nonempty_iff (G : L × R → Bool) :
    (edgeCoverPolytope G).Nonempty ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  classical
  rw [edgeCoverPolytope_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty]
  exact exists_edgeCover_iff G

/-- Every real linear objective has a minimum on the unit-box region at an edge-cover indicator
exactly when the graph has no isolated vertices. The objective coefficients may have any sign. -/
theorem exists_edgeCover_isLeast_iff (G : L × R → Bool)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) :
    (∃ M, IsEdgeCover G M ∧
      IsLeast (objective '' edgeCoverPolytope G) (objective (matchingIndicator M))) ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  rw [← exists_edgeCover_iff G]
  refine ⟨fun ⟨M, hM, _⟩ => ⟨M, hM⟩, ?_⟩
  intro h
  obtain ⟨M, hM, hmin⟩ := Cslib.ForMathlib.exists_minimizing_index_convexHull
    (Set.toFinite {M | IsEdgeCover G M}) h matchingIndicator objective
  refine ⟨M, hM, ⟨⟨_, (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [edgeCoverPolytope_eq_convexHull] at hx
  exact hmin x hx

-- Both edges are forced by the two leaves of the star, and together share the center.
private example :
    let G : Unit × Bool → Bool := fun _ => true
    let M : Finset (Unit × Bool) := {((), false), ((), true)}
    (∀ x ∈ edgeCoverPolytope G, x = matchingIndicator M) ∧
      matchingIndicator M ∈ convexHull ℝ (matchingIndicator '' {N | IsEdgeCover G N}) ∧
      ¬ IsMatching G M := by
  intro G M
  refine ⟨?_, ?_, by decide⟩
  · intro x hx
    ext i j
    cases i
    have hlow : 1 ≤ x () j := by simpa using hx.2.2.2 j
    have hone := le_antisymm (hx.1 () j).2 hlow
    cases j <;> simpa [matchingIndicator, M] using hone
  · rw [← edgeCoverPolytope_eq_convexHull, matchingIndicator_mem_edgeCoverPolytope_iff]
    unfold IsEdgeCover
    decide

-- Two disconnected edges cover the graph. A positive entry between components is forbidden.
private example :
    let G : Bool × Bool → Bool := fun e => e.1 == e.2
    let H := convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M})
    matchingIndicator ({(false, false), (true, true)} : Finset (Bool × Bool)) ∈ H ∧
      (of fun (_ _ : Bool) => (1 : ℝ)) ∉ H := by
  intro G H
  dsimp only [H]
  rw [← edgeCoverPolytope_eq_convexHull]
  refine ⟨(matchingIndicator_mem_edgeCoverPolytope_iff _ _).mpr ?_, ?_⟩
  · unfold IsEdgeCover
    decide
  · intro h
    exact one_ne_zero (h.2.1 false true rfl)

-- The complete two-by-two graph attains the signed minimum at a three-edge cover.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let M : Finset (Bool × Bool) := {(false, true), (true, false), (true, true)}
    let objective := entryLinearMap ℝ ℝ false false - entryLinearMap ℝ ℝ true true
    IsEdgeCover G M ∧ objective (matchingIndicator M) = -1 ∧
      IsLeast (objective '' edgeCoverPolytope G) (-1) := by
  intro G M objective
  have hM : IsEdgeCover G M := by
    unfold IsEdgeCover
    decide
  have hval : objective (matchingIndicator M) = -1 := by
    change matchingIndicator M false false - matchingIndicator M true true = -1
    norm_num [matchingIndicator, M]
  refine ⟨hM, hval, ⟨⟨_, (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM, hval⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  change -1 ≤ x false false - x true true
  simpa only [zero_sub] using sub_le_sub (hx.1 false false).1 (hx.1 true true).2

-- The single left vertex is isolated when the right side is empty.
private example : edgeCoverPolytope (fun _ : Unit × Fin 0 => false) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [edgeCoverPolytope_nonempty_iff]
  exact fun h => isEmptyElim (h.1 ()).choose

-- The right vertex `true` is isolated although every left vertex has a neighbor.
private example : ¬ (edgeCoverPolytope fun e : Bool × Bool => !e.2).Nonempty := by
  rw [edgeCoverPolytope_nonempty_iff]
  rintro ⟨_, hr⟩
  obtain ⟨i, hi⟩ := hr true
  cases hi

-- With neither side inhabited, the empty cover supplies the unique matrix.
private example :
    matchingIndicator (∅ : Finset (Fin 0 × Fin 0)) ∈
      edgeCoverPolytope (fun _ => false) := by
  rw [matchingIndicator_mem_edgeCoverPolytope_iff]
  unfold IsEdgeCover
  decide

end Cslib.Algorithms.Lean.MaxFlow
