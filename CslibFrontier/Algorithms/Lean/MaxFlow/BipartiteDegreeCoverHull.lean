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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Basic

/-!
# The unit-box bipartite degree-cover polytope

This independent formulation describes the convex hull of bipartite degree-cover indicators
by support constraints, bounds in `[0, 1]`, and natural lower bounds on row and column sums.
The proof gives each possible edge a pair of auxiliary vertices. The complement of the
internal matching entry represents the degree-cover entry, with projection restricted to
graph edges. The construction uses one covered slot per unit of demand and applies the
unit-capacity matching constraint to each auxiliary vertex.

## Main definitions

* `IsDegreeCover` says that a finite set of graph edges meets the lower degree demands.
* `degreeCoverPolytope` is the fractional degree-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_degreeCoverPolytope_iff` characterizes feasible indicators.
* `degreeCoverPolytope_eq_convexHull` gives the hull for arbitrary natural lower degree demands.

## References

* `matchingPolytopeWithCoverage_eq_convexHull` in `PerfectMatchingHull.lean`.
* Mathlib's `AffineMap.image_convexHull`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix
open Cslib.Algorithms.Lean.Matroid (bipartiteEdges mem_bipartiteEdges)

variable {L R : Type*}

/-- A degree cover uses only graph edges and meets each vertex's lower degree demand. -/
@[expose] def IsDegreeCover [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ)
    (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, G e = true) ∧
    (∀ i, dL i ≤ #(M.filter fun e => e.1 = i)) ∧
    ∀ j, dR j ≤ #(M.filter fun e => e.2 = j)

/-- Fractional degree covers with unit entry bounds, zero entries off the graph, and natural
lower bounds on the row and column sums. -/
@[expose] def degreeCoverPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) : Set (Matrix L R ℝ) :=
  {x | (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i j, G (i, j) = false → x i j = 0) ∧
    (∀ i, (dL i : ℝ) ≤ ∑ j, x i j) ∧ ∀ j, (dR j : ℝ) ≤ ∑ i, x i j}

private theorem card_filter_incident {T E : Type*} [Fintype T] [DecidableEq E]
    (M : Finset E) (edge : T ↪ E) (p : E → Prop) [DecidablePred p]
    (h : ∀ e, e ∈ Set.range edge ↔ p e) :
    #(univ.filter fun t => edge t ∈ M) = #(M.filter p) := by
  classical
  have hpre : (univ.filter fun t => edge t ∈ M) = M.preimage edge edge.injective.injOn := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_preimage]
  rw [hpre, Finset.card_preimage]
  exact congrArg Finset.card (filter_congr fun e _ => h e)

private theorem card_filter_left [Fintype R] [DecidableEq L] [DecidableEq R]
    (M : Finset (L × R)) (i : L) :
    #(univ.filter fun j => (i, j) ∈ M) = #(M.filter fun e => e.1 = i) := by
  apply card_filter_incident M ⟨Prod.mk i, Prod.mk_right_injective i⟩ (fun e => e.1 = i)
  rintro ⟨i', j⟩
  simp [eq_comm]

private theorem card_filter_right [Fintype L] [DecidableEq L] [DecidableEq R]
    (M : Finset (L × R)) (j : R) :
    #(univ.filter fun i => (i, j) ∈ M) = #(M.filter fun e => e.2 = j) := by
  apply card_filter_incident M ⟨fun i => (i, j), Prod.mk_left_injective j⟩ (fun e => e.2 = j)
  rintro ⟨i, j'⟩
  simp [eq_comm]

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- An indicator lies in the degree-cover polytope exactly when its edge set meets
the graph support and lower degree constraints. -/
theorem matchingIndicator_mem_degreeCoverPolytope_iff
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) (M : Finset (L × R)) :
    matchingIndicator M ∈ degreeCoverPolytope G dL dR ↔ IsDegreeCover G dL dR M := by
  have hb (i : L) (j : R) : 0 ≤ matchingIndicator M i j ∧ matchingIndicator M i j ≤ 1 := by
    by_cases he : (i, j) ∈ M <;> simp [matchingIndicator, he, zero_le_one]
  simp only [degreeCoverPolytope, Set.mem_ofPred_eq, IsDegreeCover, hb, implies_true, true_and,
    matchingIndicator_support_iff]
  simp only [matchingIndicator, of_apply, sum_boole, Nat.cast_le, card_filter_left,
    card_filter_right]

omit [DecidableEq L] [DecidableEq R] in
private theorem convex_degreeCoverPolytope (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) : Convex ℝ (degreeCoverPolytope G dL dR) := by
  let entry (i : L) (j : R) := entryLinearMap ℝ ℝ i j
  have entry_apply (i : L) (j : R) (x : Matrix L R ℝ) : entry i j x = x i j := rfl
  have row (i : L) : Convex ℝ {x : Matrix L R ℝ | (dL i : ℝ) ≤ ∑ j, x i j} := by
    simpa only [LinearMap.sum_apply, entry_apply] using
      convex_halfSpace_ge (∑ j, entry i j).isLinear (dL i)
  have col (j : R) : Convex ℝ {x : Matrix L R ℝ | (dR j : ℝ) ≤ ∑ i, x i j} := by
    simpa only [LinearMap.sum_apply, entry_apply] using
      convex_halfSpace_ge (∑ i, entry i j).isLinear (dR j)
  intro x ⟨hx, hzx, hrx, hcx⟩ y ⟨hy, hzy, hry, hcy⟩ a b ha hb hab
  exact ⟨fun i j =>
      ⟨(convex_halfSpace_ge (entry i j).isLinear 0) (hx i j).1 (hy i j).1 ha hb hab,
       (convex_halfSpace_le (entry i j).isLinear 1) (hx i j).2 (hy i j).2 ha hb hab⟩,
    fun i j h => (convex_hyperplane (entry i j).isLinear 0) (hzx i j h) (hzy i j h) ha hb hab,
    fun i => row i (hrx i) (hry i) ha hb hab, fun j => col j (hcx j) (hcy j) ha hb hab⟩

/-- One slot for each unit of demand at a vertex. -/
private abbrev CoverSlot {V : Type*} (d : V → ℕ) := Σ v, Fin (d v)

-- Each pair has an internal edge. Only graph edges have external connections.
private def coverGadget (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    (CoverSlot dL ⊕ (L × R)) × (CoverSlot dR ⊕ (L × R)) → Bool
  | (.inl _, .inl _) => false
  | (.inl i, .inr e) => G e && decide (e.1 = i.1)
  | (.inr e, .inl j) => G e && decide (e.2 = j.1)
  | (.inr e, .inr f) => decide (e = f)

-- Normalize the external entry by the mass at its incident vertex.
private noncomputable def coverSpoke {V E : Type*} [DecidableEq V]
    (endpoint : E → V) (weight : E → ℝ) (mass : V → ℝ) (v : V) (e : E) : ℝ :=
  if endpoint e = v then weight e / mass v else 0

private theorem coverSpoke_nonneg {V E : Type*} [DecidableEq V]
    (endpoint : E → V) {weight : E → ℝ} {mass : V → ℝ} {v : V} {e : E}
    (hw : 0 ≤ weight e) (hm : 0 ≤ mass v) :
    0 ≤ coverSpoke endpoint weight mass v e := by
  unfold coverSpoke
  split
  · exact div_nonneg hw hm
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
    (endpoint : E → V) (d : V → ℕ) {weight : E → ℝ} {mass : V → ℝ} {e : E}
    (hw : 0 ≤ weight e) (hm : (d (endpoint e) : ℝ) ≤ mass (endpoint e)) :
    (∑ v : CoverSlot d, coverSpoke endpoint weight mass v.1 e) + (1 - weight e) ≤ 1 := by
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    coverSpoke, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have h := mul_le_mul_of_nonneg_right hm (div_nonneg hw ((Nat.cast_nonneg _).trans hm))
  have hmass : mass (endpoint e) * (weight e / mass (endpoint e)) ≤ weight e := by
    by_cases hz : mass (endpoint e) = 0
    · simpa [hz] using hw
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hz]
  exact (add_le_add_left (h.trans hmass) _).trans_eq (add_sub_cancel _ _)

private noncomputable def coverLift (dL : L → ℕ) (dR : R → ℕ) (x : Matrix L R ℝ) :
    Matrix (CoverSlot dL ⊕ (L × R)) (CoverSlot dR ⊕ (L × R)) ℝ :=
  of fun
    | .inl _, .inl _ => 0
    | .inl i, .inr e => coverSpoke Prod.fst (fun f => x f.1 f.2) (fun k => ∑ j, x k j) i.1 e
    | .inr e, .inl j => coverSpoke Prod.snd (fun f => x f.1 f.2) (fun k => ∑ i, x i k) j.1 e
    | .inr e, .inr f => diagonal (fun e => 1 - x e.1 e.2) e f

private theorem coverLift_mem {G : L × R → Bool} {dL : L → ℕ} {dR : R → ℕ}
    {x : Matrix L R ℝ} (hx : x ∈ degreeCoverPolytope G dL dR) :
    coverLift dL dR x ∈ matchingPolytopeWithCoverage (coverGadget G dL dR)
      (univ.map ⟨Sum.inl, Sum.inl_injective⟩) (univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  obtain ⟨hb, hz, hr, hc⟩ := hx
  let weight (e : L × R) := x e.1 e.2
  let rowMass (i : L) := ∑ j, x i j
  let colMass (j : R) := ∑ i, x i j
  have row (i : CoverSlot dL) : ∑ v, coverLift dL dR x (.inl i) v = 1 := by
    have hpos : (0 : ℝ) < dL i.1 := by exact_mod_cast (Nat.zero_lt_of_lt i.2.isLt)
    simp [coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ← sum_div,
      (hpos.trans_le (hr i.1)).ne']
  have col (j : CoverSlot dR) : ∑ u, coverLift dL dR x u (.inl j) = 1 := by
    have hpos : (0 : ℝ) < dR j.1 := by exact_mod_cast (Nat.zero_lt_of_lt j.2.isLt)
    simp [coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type, ← sum_div,
      (hpos.trans_le (hc j.1)).ne']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | e) (j | f)
    · exact le_rfl
    · exact coverSpoke_nonneg Prod.fst (weight := weight) (mass := rowMass) (hb f.1 f.2).1
        ((Nat.cast_nonneg _).trans (hr i.1))
    · exact coverSpoke_nonneg Prod.snd (weight := weight) (mass := colMass) (hb e.1 e.2).1
        ((Nat.cast_nonneg _).trans (hc j.1))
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
        coverSpoke_capacity Prod.snd dR (weight := weight) (mass := colMass) (hb e.1 e.2).1 (hc e.2)
  · rintro (j | e)
    · exact (col j).le
    · simpa only [coverLift, Fintype.sum_sum_type, of_apply, diagonal_apply, sum_ite_eq',
        mem_univ, ite_true, weight, rowMass] using
        coverSpoke_capacity Prod.fst dL (weight := weight) (mass := rowMass) (hb e.1 e.2).1 (hr e.1)
  · exact forall_mem_map.mpr fun i _ => row i
  · exact forall_mem_map.mpr fun j _ => col j

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private noncomputable def coverProjection (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    Matrix (CoverSlot dL ⊕ (L × R)) (CoverSlot dR ⊕ (L × R)) ℝ →ᵃ[ℝ] Matrix L R ℝ :=
  let internal : Matrix (CoverSlot dL ⊕ (L × R)) (CoverSlot dR ⊕ (L × R)) ℝ →ₗ[ℝ] Matrix L R ℝ :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0
  AffineMap.const ℝ _ (of fun i j => if G (i, j) = true then 1 else 0) - internal.toAffineMap

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem coverProjection_apply (G : L × R → Bool) {dL : L → ℕ} {dR : R → ℕ}
    (A : Matrix (CoverSlot dL ⊕ (L × R)) (CoverSlot dR ⊕ (L × R)) ℝ) (i : L) (j : R) :
    coverProjection G dL dR A i j =
      if G (i, j) = true then 1 - A (.inr (i, j)) (.inr (i, j)) else 0 := by
  change (if G (i, j) = true then 1 else 0) -
    (if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0) A = _
  split <;> simp_all

-- The auxiliary IDs matched to slots at a fixed vertex give distinct projected neighbors.
private theorem demand_le_projected_degree {V W E T : Type*} {d : V → ℕ} {v : V}
    {P : (CoverSlot d ⊕ E) → (W ⊕ E) → Prop}
    {edge : T → E} {valid : T → Prop} {neighbors : Finset T}
    (hcovered : ∀ k : Fin (d v), ∃ u, P (.inl ⟨v, k⟩) u)
    (hedge : ∀ k u, P (.inl ⟨v, k⟩) u → ∃ t, u = .inr (edge t) ∧ valid t)
    (hmem : ∀ t, valid t → ¬ P (.inr (edge t)) (.inr (edge t)) → t ∈ neighbors)
    (huniq : ∀ a b u, P a u → P b u → a = b) :
    d v ≤ #neighbors := by
  have h : ∀ k : Fin (d v), ∃ t : neighbors, P (.inl ⟨v, k⟩) (.inr (edge t)) := by
    intro k
    obtain ⟨u, hu⟩ := hcovered k
    obtain ⟨t, rfl, ht⟩ := hedge k u hu
    exact ⟨⟨t, hmem t ht fun hi => Sum.inl_ne_inr (huniq _ _ _ hu hi)⟩, hu⟩
  choose mate hmate using h
  have hinj : Function.Injective mate := by
    intro k k' hk
    have heq := huniq _ _ _ (hmate k) (hk ▸ hmate k')
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective heq)).2
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective mate hinj

omit [Fintype L] [Fintype R] in
private theorem coverProjection_matchingIndicator [Finite L] [Finite R]
    {G : L × R → Bool} {dL : L → ℕ} {dR : R → ℕ}
    {M : Finset ((CoverSlot dL ⊕ (L × R)) × (CoverSlot dR ⊕ (L × R)))}
    (hM : IsMatching (coverGadget G dL dR) M)
    (hl : ∀ i : CoverSlot dL, Sum.inl i ∈ matchedLeft M)
    (hr : ∀ j : CoverSlot dR, Sum.inl j ∈ matchedRight M) :
    coverProjection G dL dR (matchingIndicator M) ∈
      matchingIndicator '' {N | IsDegreeCover G dL dR N} := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  let N : Finset (L × R) :=
    (bipartiteEdges G).filter fun e => (Sum.inr e, Sum.inr e) ∉ M
  have mem_N e : e ∈ N ↔ G e = true ∧ (Sum.inr e, Sum.inr e) ∉ M := by
    rw [mem_filter, mem_bipartiteEdges]
  refine ⟨N, ⟨fun e he => ((mem_N e).mp he).1, ?_, ?_⟩, ?_⟩
  · intro i
    rw [← card_filter_left]
    refine demand_le_projected_degree (edge := Prod.mk i) (valid := fun j => G (i, j) = true)
      (fun k => mem_matchedLeft.mp (hl ⟨i, k⟩)) ?_ ?_ hM.2.2
    · rintro k (j | ⟨i', j⟩) he
      · cases hM.1 _ he
      · have ⟨hg, hi⟩ : G (i', j) = true ∧ i' = i := by
          simpa [coverGadget] using hM.1 _ he
        exact ⟨j, by rw [hi], hi ▸ hg⟩
    · exact fun j hg hn => mem_filter.mpr ⟨mem_univ _, (mem_N _).mpr ⟨hg, hn⟩⟩
  · intro j
    rw [← card_filter_right]
    refine demand_le_projected_degree (P := fun t u => (u, t) ∈ M)
      (edge := fun i => (i, j)) (valid := fun i => G (i, j) = true)
      (fun k => mem_matchedRight.mp (hr ⟨j, k⟩)) ?_ ?_ (fun a b u => hM.2.1 u a b)
    · rintro k (i | ⟨i, j'⟩) he
      · cases hM.1 _ he
      · have ⟨hg, hj⟩ : G (i, j') = true ∧ j' = j := by
          simpa [coverGadget] using hM.1 _ he
        exact ⟨i, by rw [hj], hj ▸ hg⟩
    · exact fun i hg hn => mem_filter.mpr ⟨mem_univ _, (mem_N _).mpr ⟨hg, hn⟩⟩
  · ext i j
    rw [coverProjection_apply]
    by_cases hg : G (i, j) = true <;>
      by_cases hm : (Sum.inr (i, j), Sum.inr (i, j)) ∈ M <;>
      simp [matchingIndicator, mem_N, hg, hm]

/-- The unit-box region with natural lower degree demands is the convex hull of indicators of
edge sets that meet those demands. This equality includes infeasible demands. -/
theorem degreeCoverPolytope_eq_convexHull (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    degreeCoverPolytope G dL dR =
      convexHull ℝ (matchingIndicator '' {M | IsDegreeCover G dL dR M}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_degreeCoverPolytope G dL dR))
  · intro x hx
    have hy := coverLift_mem hx
    rw [matchingPolytopeWithCoverage_eq_convexHull] at hy
    have hp := Set.mem_image_of_mem (coverProjection G dL dR) hy
    rw [(coverProjection G dL dR).image_convexHull] at hp
    have hproj : coverProjection G dL dR (coverLift dL dR x) = x := by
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
    exact (matchingIndicator_mem_degreeCoverPolytope_iff G dL dR M).mpr hM

-- A finite edge set can meet demands on infinite vertex types.
private example :
    IsDegreeCover (fun _ : ℕ × ℕ => true) (fun i => if i = 0 then 1 else 0)
      (fun j => if j = 0 then 1 else 0) {(0, 0)} := by
  refine ⟨by simp, ?_, ?_⟩
  all_goals
    intro v
    by_cases hv : v = 0 <;> simp [hv, Finset.filter_nonempty_iff]

-- The demand-two vertex uses both distinct edges, while the isolated vertex has zero demand.
private example :
    let G : Bool × Bool → Bool := fun e => !e.1
    let dL : Bool → ℕ := fun i => if i then 0 else 2
    let dR : Bool → ℕ := fun _ => 1
    let M : Finset (Bool × Bool) := {(false, false), (false, true)}
    matchingIndicator M ∈ convexHull ℝ (matchingIndicator '' {N | IsDegreeCover G dL dR N}) := by
  intro G dL dR M
  rw [← degreeCoverPolytope_eq_convexHull, matchingIndicator_mem_degreeCoverPolytope_iff]
  unfold IsDegreeCover
  decide

-- A single allowed edge cannot meet demand two, even with zero demand on its other endpoint.
private example :
    degreeCoverPolytope (fun _ : Unit × Unit => true) (fun _ => 0) (fun _ => 2) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  have h := hx.2.2.2 ()
  simp only [Fintype.sum_unique, Nat.cast_ofNat] at h
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (h.trans (hx.1 () ()).2)

end Cslib.Algorithms.Lean.MaxFlow
