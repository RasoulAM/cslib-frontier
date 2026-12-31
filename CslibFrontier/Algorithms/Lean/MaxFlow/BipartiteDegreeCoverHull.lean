/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
public import Mathlib.Analysis.Convex.Extreme
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteDegrees
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteEdges
import CslibFrontier.Algorithms.Lean.MaxFlow.PerfectMatchingHull
import CslibFrontier.Foundations.Analysis.Convex.BoxExtremePoints
import CslibFrontier.Foundations.Analysis.Convex.GeneratorOptimum
import CslibFrontier.Foundations.Analysis.Convex.TightGenerators
import Mathlib.Data.Matrix.Basic

/-!
# The unit-box bipartite degree-cover polytope

This independent formulation describes the convex hull of bipartite degree-cover indicators
by support constraints, bounds in `[0, 1]`, and natural lower and upper bounds on row and
column sums.
Taking equal lower and upper bounds gives the convex hull for prescribed exact margins.
The extreme points of the degree-interval region are exactly those indicators, and a real linear
objective on a nonempty region attains its minimum at one of them.
Given a lower objective bound on the degree-feasible indicators, the slice at that bound
is the convex hull of the indicators attaining it.
Taking the cardinalities of the opposite sides as upper bounds gives the corresponding
hull and extreme-point descriptions for lower degree demands alone.
The proof gives each possible edge a pair of auxiliary vertices. The complement of the
internal matching entry represents the degree-cover entry, with projection restricted to
graph edges. Each vertex gets one slot per unit of its upper bound. Coverage is required
at both ports of each edge and at the slots for the lower demands.

## Main definitions

* `IsDegreeCover` says that a finite set of graph edges meets the lower degree demands.
* `degreeIntervalPolytope` is the fractional region with both degree bounds.
* `degreeCoverPolytope` is the fractional degree-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_degreeCoverPolytope_iff` characterizes feasible indicators.
* `matchingIndicator_mem_degreeIntervalPolytope_iff` adds both upper degree counts to that
  characterization.
* `degreeIntervalPolytope_eq_convexHull` gives the hull for simultaneous degree bounds.
* `exactMarginPolytope_eq_convexHull` gives the hull for prescribed row and column sums.
* `degreeIntervalPolytope_objective_eq_convexHull` describes the slice at a lower objective bound
  on the degree-feasible indicators.
* `extremePoints_degreeIntervalPolytope` identifies its extreme points with feasible indicators.
* `exists_degreeInterval_extremePoint_isLeast` gives a minimizing indicator for a real linear
  objective.
* `degreeCoverPolytope_eq_convexHull` gives the hull for arbitrary natural lower degree demands.
* `extremePoints_degreeCoverPolytope` identifies its extreme points with degree-cover indicators.
* `exists_degreeCover_extremePoint_isLeast` specializes linear attainment to lower demands.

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

/-- The unit-box degree-cover region with natural lower and upper bounds at both endpoints. -/
@[expose] def degreeIntervalPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    Set (Matrix L R ℝ) :=
  {x | x ∈ degreeCoverPolytope G dL dR ∧
    (∀ i, ∑ j, x i j ≤ (uL i : ℝ)) ∧ ∀ j, ∑ i, x i j ≤ (uR j : ℝ)}

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- An indicator lies in the degree-cover polytope exactly when its edge set meets
the graph support and lower degree constraints. -/
theorem matchingIndicator_mem_degreeCoverPolytope_iff
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) (M : Finset (L × R)) :
    matchingIndicator M ∈ degreeCoverPolytope G dL dR ↔ IsDegreeCover G dL dR M := by
  have hb (i : L) (j : R) : 0 ≤ matchingIndicator M i j ∧ matchingIndicator M i j ≤ 1 := by
    by_cases he : (i, j) ∈ M <;> simp [matchingIndicator, he, zero_le_one]
  obtain ⟨hrow, hcol⟩ := sum_degree_indicators (A := ℝ) M
  simp only [degreeCoverPolytope, Set.mem_ofPred_eq, IsDegreeCover, hb, implies_true, true_and,
    matchingIndicator_support_iff]
  simp only [matchingIndicator, of_apply, hrow, hcol, Nat.cast_le]

/-- An indicator lies in the degree interval polytope exactly when its edge set is a degree
cover whose incident-edge counts respect the upper bounds on both sides. -/
theorem matchingIndicator_mem_degreeIntervalPolytope_iff
    (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ)
    (M : Finset (L × R)) :
    matchingIndicator M ∈ degreeIntervalPolytope G dL dR uL uR ↔
      IsDegreeCover G dL dR M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ uR j := by
  obtain ⟨hrow, hcol⟩ := sum_degree_indicators (A := ℝ) M
  simp only [degreeIntervalPolytope, Set.mem_ofPred_eq,
    matchingIndicator_mem_degreeCoverPolytope_iff]
  simp only [matchingIndicator, of_apply, hrow, hcol, Nat.cast_le]

omit [DecidableEq L] [DecidableEq R] in
private theorem convex_degreeIntervalPolytope (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    Convex ℝ (degreeIntervalPolytope G dL dR uL uR) := by
  let entry (i : L) (j : R) := entryLinearMap ℝ ℝ i j
  let row (i : L) := ∑ j : R, entry i j
  let col (j : R) := ∑ i : L, entry i j
  have row_apply (i : L) (x : Matrix L R ℝ) : row i x = ∑ j, x i j :=
    LinearMap.sum_apply _ _ _
  have col_apply (j : R) (x : Matrix L R ℝ) : col j x = ∑ i, x i j :=
    LinearMap.sum_apply _ _ _
  have lowerRow (i : L) : Convex ℝ {x : Matrix L R ℝ | (dL i : ℝ) ≤ ∑ j, x i j} := by
    simpa only [row_apply] using convex_halfSpace_ge (row i).isLinear (dL i : ℝ)
  have lowerCol (j : R) : Convex ℝ {x : Matrix L R ℝ | (dR j : ℝ) ≤ ∑ i, x i j} := by
    simpa only [col_apply] using convex_halfSpace_ge (col j).isLinear (dR j : ℝ)
  have upperRow (i : L) : Convex ℝ {x : Matrix L R ℝ | (∑ j, x i j) ≤ (uL i : ℝ)} := by
    simpa only [row_apply] using convex_halfSpace_le (row i).isLinear (uL i : ℝ)
  have upperCol (j : R) : Convex ℝ {x : Matrix L R ℝ | (∑ i, x i j) ≤ (uR j : ℝ)} := by
    simpa only [col_apply] using convex_halfSpace_le (col j).isLinear (uR j : ℝ)
  intro x ⟨⟨hx, hzx, hrx, hcx⟩, hux, hvx⟩ y ⟨⟨hy, hzy, hry, hcy⟩, huy, hvy⟩ a b ha hb hab
  exact ⟨⟨fun i j =>
      ⟨convex_halfSpace_ge (entry i j).isLinear 0 (hx i j).1 (hy i j).1 ha hb hab,
       convex_halfSpace_le (entry i j).isLinear 1 (hx i j).2 (hy i j).2 ha hb hab⟩,
    fun i j h => convex_hyperplane (entry i j).isLinear 0 (hzx i j h) (hzy i j h) ha hb hab,
    fun i => lowerRow i (hrx i) (hry i) ha hb hab,
    fun j => lowerCol j (hcx j) (hcy j) ha hb hab⟩,
    fun i => upperRow i (hux i) (huy i) ha hb hab,
    fun j => upperCol j (hvx j) (hvy j) ha hb hab⟩

/-- The mandatory and optional slots at each vertex. For a feasible interval the total
number of slots is its upper bound. -/
private abbrev CoverSlot {V : Type*} (d u : V → ℕ) := Σ v, Fin (d v) ⊕ Fin (u v - d v)

-- Each pair has an internal edge. Only graph edges have external connections.
private def coverGadget (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    (CoverSlot dL uL ⊕ (L × R)) × (CoverSlot dR uR ⊕ (L × R)) → Bool
  | (.inl _, .inl _) => false
  | (.inl i, .inr e) => G e && decide (e.1 = i.1)
  | (.inr e, .inl j) => G e && decide (e.2 = j.1)
  | (.inr e, .inr f) => decide (e = f)

private def coveredSlots {V E : Type*} [Fintype V] [Fintype E]
    (d u : V → ℕ) : Finset (CoverSlot d u ⊕ E) :=
  univ.filter fun v => (match v with
    | .inl ⟨_, .inl _⟩ => true
    | .inl ⟨_, .inr _⟩ => false
    | .inr _ => true) = true

-- All slots of a given kind get the same fraction of each incident edge.
private noncomputable def slotFraction {d u : ℕ} (mass : ℝ) :
    Fin d ⊕ Fin (u - d) → ℝ
  | .inl _ => 1 / mass
  | .inr _ => ((mass - d) / (u - d : ℕ)) / mass

private theorem slotFraction_nonneg {d u : ℕ} {mass : ℝ} (hd : (d : ℝ) ≤ mass)
    (k : Fin d ⊕ Fin (u - d)) : 0 ≤ slotFraction mass k := by
  have hm := (Nat.cast_nonneg _).trans hd
  cases k with
  | inl k => exact div_nonneg zero_le_one hm
  | inr k => exact div_nonneg (div_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _)) hm

private theorem slotFraction_mandatory {d u : ℕ} {mass : ℝ}
    (hd : (d : ℝ) ≤ mass) (k : Fin d) :
    mass * slotFraction mass (Sum.inl k : Fin d ⊕ Fin (u - d)) = 1 := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  simp [slotFraction, (hpos.trans_le hd).ne']

private theorem slotFraction_mass {d u : ℕ} {mass : ℝ}
    (hd : (d : ℝ) ≤ mass) (hu : mass ≤ u) (k : Fin d ⊕ Fin (u - d)) :
    mass * slotFraction mass k ≤ 1 := by
  cases k with
  | inl k => exact (slotFraction_mandatory hd k).le
  | inr k =>
    have hpos : (0 : ℝ) < (u - d : ℕ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
    have hdu : d ≤ u := by exact_mod_cast hd.trans hu
    have hle : mass - d ≤ ((u - d : ℕ) : ℝ) := by rwa [Nat.cast_sub hdu, sub_le_sub_iff_right]
    by_cases hz : mass = 0
    · simp [hz]
    · rw [slotFraction, ← mul_div_assoc, mul_div_cancel_left₀ _ hz]
      exact (div_le_one hpos).mpr hle

private theorem sum_slotFraction {d u : ℕ} {mass : ℝ}
    (hd : (d : ℝ) ≤ mass) (hu : mass ≤ u) (hm : mass ≠ 0) :
    ∑ k : Fin d ⊕ Fin (u - d), slotFraction mass k = 1 := by
  simp only [Fintype.sum_sum_type, slotFraction, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_div_assoc, mul_one, ← add_div]
  by_cases hdu : d = u
  · subst u
    have heq := le_antisymm hd hu
    simp [heq, hm]
  · have hle : d ≤ u := by exact_mod_cast hd.trans hu
    have hn : ((u - d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hdu)).ne'
    rw [mul_div_cancel_left₀ _ hn, add_sub_cancel, div_self hm]

private noncomputable def coverSpoke {V E : Type*} [DecidableEq V]
    {d u : V → ℕ} (endpoint : E → V) (weight : E → ℝ) (mass : V → ℝ)
    (s : CoverSlot d u) (e : E) : ℝ :=
  if endpoint e = s.1 then weight e * slotFraction (mass s.1) s.2 else 0

private theorem coverSpoke_nonneg {V E : Type*} [DecidableEq V]
    {d u : V → ℕ} (endpoint : E → V) {weight : E → ℝ} {mass : V → ℝ}
    {s : CoverSlot d u} {e : E} (hw : 0 ≤ weight e) (hm : (d s.1 : ℝ) ≤ mass s.1) :
    0 ≤ coverSpoke endpoint weight mass s e := by
  unfold coverSpoke
  split
  · exact mul_nonneg hw (slotFraction_nonneg hm s.2)
  · exact le_rfl

private theorem coverSpoke_zero {V E : Type*} [DecidableEq V]
    {d u : V → ℕ} (endpoint : E → V) {G : E → Bool} {weight : E → ℝ} {mass : V → ℝ}
    {s : CoverSlot d u} {e : E}
    (hz : G e = false → weight e = 0) (h : (G e && decide (endpoint e = s.1)) = false) :
    coverSpoke endpoint weight mass s e = 0 := by
  by_cases he : endpoint e = s.1
  · have hg : G e = false := by simpa [he] using h
    simp [coverSpoke, he, hz hg]
  · simp [coverSpoke, he]

private theorem sum_coverSpoke_slots {V E : Type*} [Fintype V] [DecidableEq V]
    {d u : V → ℕ} (endpoint : E → V) {weight : E → ℝ} {mass : V → ℝ} (e : E)
    (hd : (d (endpoint e) : ℝ) ≤ mass (endpoint e)) (hu : mass (endpoint e) ≤ u (endpoint e))
    (hzero : mass (endpoint e) = 0 → weight e = 0) :
    ∑ s : CoverSlot d u, coverSpoke endpoint weight mass s e = weight e := by
  simp only [Fintype.sum_sigma, coverSpoke,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  by_cases hm : mass (endpoint e) = 0
  · simp [hzero hm]
  · rw [← mul_sum, sum_slotFraction hd hu hm, mul_one]

private noncomputable def coverLift (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ)
    (x : Matrix L R ℝ) : Matrix (CoverSlot dL uL ⊕ (L × R)) (CoverSlot dR uR ⊕ (L × R)) ℝ :=
  of fun
    | .inl _, .inl _ => 0
    | .inl i, .inr e => coverSpoke Prod.fst (fun f => x f.1 f.2) (fun k => ∑ j, x k j) i e
    | .inr e, .inl j => coverSpoke Prod.snd (fun f => x f.1 f.2) (fun k => ∑ i, x i k) j e
    | .inr e, .inr f => diagonal (fun e => 1 - x e.1 e.2) e f

private theorem coverLift_mem {G : L × R → Bool} {dL uL : L → ℕ} {dR uR : R → ℕ}
    {x : Matrix L R ℝ} (hx : x ∈ degreeIntervalPolytope G dL dR uL uR) :
    coverLift dL dR uL uR x ∈ matchingPolytopeWithCoverage (coverGadget G dL dR uL uR)
      (coveredSlots dL uL) (coveredSlots dR uR) := by
  obtain ⟨⟨hb, hz, hr, hc⟩, hu, hv⟩ := hx
  let A := coverLift dL dR uL uR x
  have row (i : CoverSlot dL uL) :
      ∑ v, A (.inl i) v = (∑ j, x i.1 j) * slotFraction (∑ j, x i.1 j) i.2 := by
    simp [A, coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_mul]
  have col (j : CoverSlot dR uR) :
      ∑ u, A u (.inl j) = (∑ i, x i j.1) * slotFraction (∑ i, x i j.1) j.2 := by
    simp [A, coverLift, coverSpoke, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_mul]
  have portRow (e : L × R) : ∑ v, A (.inr e) v = 1 := by
    have he := sum_coverSpoke_slots (d := dR) (u := uR) Prod.snd
      (weight := fun f => x f.1 f.2) (mass := fun j => ∑ i, x i j) e (hc e.2) (hv e.2)
      (fun h => (sum_eq_zero_iff_of_nonneg (fun i _ => (hb i e.2).1)).mp h e.1 (mem_univ _))
    simp [A, coverLift, Fintype.sum_sum_type, diagonal_apply, he]
  have portCol (e : L × R) : ∑ u, A u (.inr e) = 1 := by
    have he := sum_coverSpoke_slots (d := dL) (u := uL) Prod.fst
      (weight := fun f => x f.1 f.2) (mass := fun i => ∑ j, x i j) e (hr e.1) (hu e.1)
      (fun h => (sum_eq_zero_iff_of_nonneg (fun j _ => (hb e.1 j).1)).mp h e.2 (mem_univ _))
    simp [A, coverLift, Fintype.sum_sum_type, diagonal_apply, he]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | e) (j | f)
    · exact le_rfl
    · exact coverSpoke_nonneg Prod.fst (s := i) (e := f)
        (weight := fun e => x e.1 e.2) (mass := fun k => ∑ j, x k j) (hb f.1 f.2).1 (hr i.1)
    · exact coverSpoke_nonneg Prod.snd (s := j) (e := e)
        (weight := fun f => x f.1 f.2) (mass := fun k => ∑ i, x i k) (hb e.1 e.2).1 (hc j.1)
    · by_cases he : e = f <;> simp [coverLift, he, sub_nonneg.mpr (hb f.1 f.2).2]
  · rintro (i | e) (j | f) h
    · rfl
    · exact coverSpoke_zero Prod.fst (s := i) (e := f)
        (weight := fun e => x e.1 e.2) (mass := fun k => ∑ j, x k j) (hz f.1 f.2) h
    · exact coverSpoke_zero Prod.snd (s := j) (e := e)
        (weight := fun f => x f.1 f.2) (mass := fun k => ∑ i, x i k) (hz e.1 e.2) h
    · have hne : e ≠ f := by simpa [coverGadget] using h
      simp [coverLift, hne]
  · rintro (i | e)
    · rw [row]
      exact slotFraction_mass (hr i.1) (hu i.1) i.2
    · exact (portRow e).le
  · rintro (j | e)
    · rw [col]
      exact slotFraction_mass (hc j.1) (hv j.1) j.2
    · exact (portCol e).le
  · rintro (⟨i, k | k⟩ | e) h
    · rw [row]
      exact slotFraction_mandatory (hr i) k
    · simp [coveredSlots] at h
    · exact portRow e
  · rintro (⟨j, k | k⟩ | e) h
    · rw [col]
      exact slotFraction_mandatory (hc j) k
    · simp [coveredSlots] at h
    · exact portCol e

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private noncomputable def coverProjection (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    Matrix (CoverSlot dL uL ⊕ (L × R)) (CoverSlot dR uR ⊕ (L × R)) ℝ →ᵃ[ℝ] Matrix L R ℝ :=
  let internal :
      Matrix (CoverSlot dL uL ⊕ (L × R)) (CoverSlot dR uR ⊕ (L × R)) ℝ →ₗ[ℝ] Matrix L R ℝ :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0
  AffineMap.const ℝ _ (of fun i j => if G (i, j) = true then 1 else 0) - internal.toAffineMap

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem coverProjection_apply (G : L × R → Bool) {dL uL : L → ℕ} {dR uR : R → ℕ}
    (A : Matrix (CoverSlot dL uL ⊕ (L × R)) (CoverSlot dR uR ⊕ (L × R)) ℝ) (i : L) (j : R) :
    coverProjection G dL dR uL uR A i j =
      if G (i, j) = true then 1 - A (.inr (i, j)) (.inr (i, j)) else 0 := by
  change (if G (i, j) = true then 1 else 0) -
    (if G (i, j) = true then entryLinearMap ℝ ℝ (.inr (i, j)) (.inr (i, j)) else 0) A = _
  split <;> simp_all

-- Saturation at a port writes its projected weight as the sum over external connections.
private theorem projected_port {V E : Type*} [Fintype V] [Fintype E]
    {d u : V → ℕ} {G : E → Bool} (A : (CoverSlot d u ⊕ E) → E → ℝ) (e : E)
    (hport : ∑ a, A a e = 1)
    (hoff : ∀ f, f ≠ e → A (.inr f) e = 0)
    (hz : G e = false → ∀ s, A (.inl s) e = 0) :
    (if G e = true then 1 - A (.inr e) e else 0) = ∑ s, A (.inl s) e := by
  classical
  cases hg : G e
  · simp [hz hg]
  · have hinternal : ∑ f, A (.inr f) e = A (.inr e) e :=
      sum_eq_single_of_mem e (mem_univ e) fun f _ h => hoff f h
    rw [Fintype.sum_sum_type, hinternal] at hport
    simp only [ite_true]
    rw [← hport, add_sub_cancel_right]

-- By incidence, summing projected weights at a vertex counts exactly its slot sums.
private theorem projected_degree_bounds {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {d u : V → ℕ} (endpoint : E → V) (A : CoverSlot d u → E → ℝ) (p : E → ℝ) (v : V)
    (hdu : d v ≤ u v) (hp : ∀ e, p e = ∑ s, A s e)
    (hz : ∀ s e, endpoint e ≠ s.1 → A s e = 0)
    (hn : ∀ s e, 0 ≤ A s e) (hu : ∀ s, ∑ e, A s e ≤ 1)
    (hd : ∀ k : Fin (d v), ∑ e, A ⟨v, .inl k⟩ e = 1) :
    (d v : ℝ) ≤ ∑ e, (if endpoint e = v then p e else 0) ∧
      (∑ e, (if endpoint e = v then p e else 0)) ≤ (u v : ℝ) := by
  have hsum : (∑ e, (if endpoint e = v then p e else 0)) =
      ∑ k : Fin (d v) ⊕ Fin (u v - d v), ∑ e, A ⟨v, k⟩ e := by
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [hp, Fintype.sum_sigma]
    by_cases hv : endpoint e = v
    · subst v
      rw [ite_eq_left rfl, sum_eq_single_of_mem (endpoint e) (mem_univ _)]
      intro w _ hw
      have hzero (k : Fin (d w) ⊕ Fin (u w - d w)) : A ⟨w, k⟩ e = 0 := hz ⟨w, k⟩ e hw.symm
      simp only [hzero, sum_const_zero]
    · have hzero (k : Fin (d v) ⊕ Fin (u v - d v)) : A ⟨v, k⟩ e = 0 := hz ⟨v, k⟩ e hv
      simp only [hv, ite_false, hzero, sum_const_zero]
  rw [hsum, Fintype.sum_sum_type]
  simp only [hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hle := sum_le_sum (g := fun _ => (1 : ℝ)) (s := univ)
    (fun (k : Fin (u v - d v)) _ => hu ⟨v, .inr k⟩)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hdu] at hle
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _), ?_⟩
  simpa only [add_comm] using (le_sub_iff_add_le.mp hle)

private theorem coverProjection_mem {G : L × R → Bool} {dL uL : L → ℕ} {dR uR : R → ℕ}
    (hL : ∀ i, dL i ≤ uL i) (hR : ∀ j, dR j ≤ uR j)
    {A : Matrix (CoverSlot dL uL ⊕ (L × R)) (CoverSlot dR uR ⊕ (L × R)) ℝ}
    (hA : A ∈ matchingPolytopeWithCoverage (coverGadget G dL dR uL uR)
      (coveredSlots dL uL) (coveredSlots dR uR)) :
    coverProjection G dL dR uL uR A ∈ degreeIntervalPolytope G dL dR uL uR := by
  obtain ⟨⟨hn, hz, hrow, hcol⟩, hl, hr⟩ := hA
  let p (e : L × R) := coverProjection G dL dR uL uR A e.1 e.2
  have left (e : L × R) : p e = ∑ s : CoverSlot dL uL, A (.inl s) (.inr e) := by
    dsimp only [p]
    rw [coverProjection_apply]
    exact projected_port (fun a f => A a (.inr f)) e (hr _ (by simp [coveredSlots]))
      (fun f hf => hz _ _ (by simp [coverGadget, hf]))
      (fun hg s => hz _ _ (by simp [coverGadget, hg]))
  have right (e : L × R) : p e = ∑ s : CoverSlot dR uR, A (.inr e) (.inl s) := by
    dsimp only [p]
    rw [coverProjection_apply]
    exact projected_port (fun a f => A (.inr f) a) e (hl _ (by simp [coveredSlots]))
      (fun f hf => hz _ _ (by simp [coverGadget, Ne.symm hf]))
      (fun hg s => hz _ _ (by simp [coverGadget, hg]))
  have hslot (s : CoverSlot dL uL) (t : CoverSlot dR uR) : A (.inl s) (.inl t) = 0 :=
    hz _ _ rfl
  have row (i : L) : (dL i : ℝ) ≤ ∑ j, p (i, j) ∧ ∑ j, p (i, j) ≤ (uL i : ℝ) := by
    simpa [Fintype.sum_prod_type_right] using
      projected_degree_bounds Prod.fst (fun s e => A (.inl s) (.inr e)) p i (hL i) left
        (fun s e he => hz _ _ (by simp [coverGadget, he])) (fun s e => hn _ _)
        (fun s => by
          simpa only [Fintype.sum_sum_type, hslot, sum_const_zero, zero_add] using hrow (.inl s))
        (fun k => by simpa only [Fintype.sum_sum_type, hslot, sum_const_zero, zero_add] using
          (hl (.inl ⟨i, .inl k⟩) (by simp [coveredSlots])))
  have col (j : R) : (dR j : ℝ) ≤ ∑ i, p (i, j) ∧ ∑ i, p (i, j) ≤ (uR j : ℝ) := by
    simpa [Fintype.sum_prod_type] using
      projected_degree_bounds Prod.snd (fun s e => A (.inr e) (.inl s)) p j (hR j) right
        (fun s e he => hz _ _ (by simp [coverGadget, he])) (fun s e => hn _ _)
        (fun s => by
          simpa only [Fintype.sum_sum_type, hslot, sum_const_zero, zero_add] using hcol (.inl s))
        (fun k => by simpa only [Fintype.sum_sum_type, hslot, sum_const_zero, zero_add] using
          (hr (.inl ⟨j, .inl k⟩) (by simp [coveredSlots])))
  refine ⟨⟨?_, ?_, fun i => (row i).1, fun j => (col j).1⟩, fun i => (row i).2, fun j => (col j).2⟩
  · intro i j
    constructor
    · change 0 ≤ p (i, j)
      rw [left]
      exact sum_nonneg fun _ _ => hn _ _
    · rw [coverProjection_apply]
      split
      · exact sub_le_self _ (hn _ _)
      · exact zero_le_one
  · intro i j h
    simp [coverProjection_apply, h]

private theorem coverProjection_indicator {G : L × R → Bool} {dL uL : L → ℕ} {dR uR : R → ℕ}
    (hL : ∀ i, dL i ≤ uL i) (hR : ∀ j, dR j ≤ uR j)
    {M : Finset ((CoverSlot dL uL ⊕ (L × R)) × (CoverSlot dR uR ⊕ (L × R)))}
    (hM : matchingIndicator M ∈ matchingPolytopeWithCoverage (coverGadget G dL dR uL uR)
      (coveredSlots dL uL) (coveredSlots dR uR)) :
    coverProjection G dL dR uL uR (matchingIndicator M) ∈
      matchingIndicator '' {N | IsDegreeCover G dL dR N ∧
        (∀ i, #(N.filter fun e => e.1 = i) ≤ uL i) ∧
        ∀ j, #(N.filter fun e => e.2 = j) ≤ uR j} := by
  classical
  let N : Finset (L × R) := (bipartiteEdges G).filter fun e => (Sum.inr e, Sum.inr e) ∉ M
  have mem_N e : e ∈ N ↔ G e = true ∧ (Sum.inr e, Sum.inr e) ∉ M := by
    rw [mem_filter, mem_bipartiteEdges]
  have heq : matchingIndicator N = coverProjection G dL dR uL uR (matchingIndicator M) := by
    ext i j
    rw [coverProjection_apply]
    by_cases hg : G (i, j) = true <;>
      by_cases hm : (Sum.inr (i, j), Sum.inr (i, j)) ∈ M <;>
      simp [matchingIndicator, mem_N, hg, hm]
  have hN : matchingIndicator N ∈ degreeIntervalPolytope G dL dR uL uR := by
    rw [heq]
    exact coverProjection_mem hL hR hM
  exact ⟨N, (matchingIndicator_mem_degreeIntervalPolytope_iff _ _ _ _ _ _).mp hN, heq⟩

/-- The unit-box region with natural lower and upper degree bounds on both sides is the convex
hull of indicators of graph edge sets satisfying those bounds. Infeasible intervals are allowed. -/
theorem degreeIntervalPolytope_eq_convexHull (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    degreeIntervalPolytope G dL dR uL uR =
      convexHull ℝ (matchingIndicator '' {M | IsDegreeCover G dL dR M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ uR j}) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_degreeIntervalPolytope G dL dR uL uR))
  · intro x hx
    have hL i : dL i ≤ uL i := by exact_mod_cast (hx.1.2.2.1 i).trans (hx.2.1 i)
    have hR j : dR j ≤ uR j := by exact_mod_cast (hx.1.2.2.2 j).trans (hx.2.2 j)
    have hy := coverLift_mem hx
    rw [matchingPolytopeWithCoverage_eq_convexHull] at hy
    have hp := Set.mem_image_of_mem (coverProjection G dL dR uL uR) hy
    rw [(coverProjection G dL dR uL uR).image_convexHull] at hp
    have hproj : coverProjection G dL dR uL uR (coverLift dL dR uL uR x) = x := by
      ext i j
      rw [coverProjection_apply]
      cases h : G (i, j)
      · simpa only [h, Bool.false_eq_true, ite_false] using (hx.1.2.1 i j h).symm
      · simp [coverLift]
    refine hproj ▸ convexHull_mono ?_ hp
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    exact coverProjection_indicator hL hR
      ((matchingIndicator_mem_matchingPolytopeWithCoverage_iff _ _ _ _).mpr hM)
  · rintro _ ⟨M, hM, rfl⟩
    exact (matchingIndicator_mem_degreeIntervalPolytope_iff _ _ _ _ _ _).mpr hM

/-- The real unit-box matrices supported on the graph with prescribed natural row and column
sums form the convex hull of indicators of graph edge sets with those exact incident-edge
counts. The equality also holds for infeasible margins. -/
theorem exactMarginPolytope_eq_convexHull (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) :
    {x : Matrix L R ℝ | (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      (∀ i j, G (i, j) = false → x i j = 0) ∧
      (∀ i, ∑ j, x i j = (dL i : ℝ)) ∧ ∀ j, ∑ i, x i j = (dR j : ℝ)} =
      convexHull ℝ (matchingIndicator '' {M | (∀ e ∈ M, G e = true) ∧
        (∀ i, #(M.filter fun e => e.1 = i) = dL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) = dR j}) := by
  have hEdges :
      {M | IsDegreeCover G dL dR M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ dL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ dR j} =
      {M | (∀ e ∈ M, G e = true) ∧
        (∀ i, #(M.filter fun e => e.1 = i) = dL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) = dR j} := by
    ext M
    simp only [Set.mem_ofPred_eq, IsDegreeCover]
    constructor
    · rintro ⟨⟨hs, hl, hr⟩, hul, hur⟩
      exact ⟨hs, fun i => le_antisymm (hul i) (hl i), fun j => le_antisymm (hur j) (hr j)⟩
    · rintro ⟨hs, hl, hr⟩
      exact ⟨⟨hs, fun i => (hl i).ge, fun j => (hr j).ge⟩,
        fun i => (hl i).le, fun j => (hr j).le⟩
  rw [← hEdges, ← degreeIntervalPolytope_eq_convexHull G dL dR dL dR]
  ext x
  simp only [degreeIntervalPolytope, degreeCoverPolytope, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hs, hl, hr⟩
    exact ⟨⟨hb, hs, fun i => (hl i).ge, fun j => (hr j).ge⟩,
      fun i => (hl i).le, fun j => (hr j).le⟩
  · rintro ⟨⟨hb, hs, hl, hr⟩, hul, hur⟩
    exact ⟨hb, hs, fun i => le_antisymm (hul i) (hl i), fun j => le_antisymm (hur j) (hr j)⟩

/-- Given a lower bound for a real linear objective on the degree-feasible indicators, the
slice of the polytope at that bound is the convex hull of the indicators attaining it.
The coefficients may have any sign. -/
theorem degreeIntervalPolytope_objective_eq_convexHull (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) (c : ℝ)
    (hc : ∀ M, IsDegreeCover G dL dR M →
      (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) →
      (∀ j, #(M.filter fun e => e.2 = j) ≤ uR j) →
      c ≤ objective (matchingIndicator M)) :
    {x | x ∈ degreeIntervalPolytope G dL dR uL uR ∧ objective x = c} =
      convexHull ℝ (matchingIndicator '' {M |
        (IsDegreeCover G dL dR M ∧
          (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) ∧
          ∀ j, #(M.filter fun e => e.2 = j) ≤ uR j) ∧
        objective (matchingIndicator M) = c}) := by
  simpa only [← degreeIntervalPolytope_eq_convexHull G dL dR uL uR, Set.mem_ofPred_eq,
    LinearMap.neg_apply, neg_inj]
    using Cslib.ForMathlib.convexHull_image_linearMap_eq
      (S := {M | IsDegreeCover G dL dR M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ uR j})
      (V := matchingIndicator) (C := -objective) (d := -c) (fun M ⟨hcover, hL, hR⟩ =>
        neg_le_neg (hc M hcover hL hR))

/-- The extreme points of the unit-box degree-interval region are exactly the indicators of
graph edge sets satisfying both endpoint degree intervals. -/
theorem extremePoints_degreeIntervalPolytope (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ) :
    (degreeIntervalPolytope G dL dR uL uR).extremePoints ℝ =
      matchingIndicator '' {M | IsDegreeCover G dL dR M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ uL i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ uR j} := by
  refine Set.Subset.antisymm
    (degreeIntervalPolytope_eq_convexHull G dL dR uL uR ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨M, hM, rfl⟩
  refine Cslib.ForMathlib.mem_extremePoints_of_binary_entries
    ((matchingIndicator_mem_degreeIntervalPolytope_iff G dL dR uL uR M).mpr hM)
    (fun _ hx => hx.1.1) ?_
  intro i j
  simp only [matchingIndicator, of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A real linear objective on a nonempty degree-interval region attains its minimum at a
feasible indicator that is an extreme point. The coefficients may have any sign. -/
theorem exists_degreeInterval_extremePoint_isLeast (G : L × R → Bool)
    (dL : L → ℕ) (dR : R → ℕ) (uL : L → ℕ) (uR : R → ℕ)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) (hne : (degreeIntervalPolytope G dL dR uL uR).Nonempty) :
    ∃ M, matchingIndicator M ∈ (degreeIntervalPolytope G dL dR uL uR).extremePoints ℝ ∧
      IsLeast (objective '' degreeIntervalPolytope G dL dR uL uR)
        (objective (matchingIndicator M)) := by
  have hhull := degreeIntervalPolytope_eq_convexHull G dL dR uL uR
  rw [hhull, convexHull_nonempty_iff, Set.image_nonempty] at hne
  obtain ⟨M, hM, hmin⟩ :=
    Cslib.ForMathlib.exists_minimizing_index_convexHull (Set.toFinite _) hne
      matchingIndicator objective
  have hvertex : matchingIndicator M ∈ (degreeIntervalPolytope G dL dR uL uR).extremePoints ℝ := by
    rw [extremePoints_degreeIntervalPolytope]
    exact Set.mem_image_of_mem _ hM
  refine ⟨M, hvertex, ⟨⟨_, extremePoints_subset hvertex, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmin x (hhull ▸ hx)

omit [DecidableEq L] [DecidableEq R] in
private theorem degreeIntervalPolytope_card_eq (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    degreeIntervalPolytope G dL dR (fun _ => Fintype.card R) (fun _ => Fintype.card L) =
      degreeCoverPolytope G dL dR := by
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_, fun j => ?_⟩⟩
  · simpa using sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (fun j _ => (h.1 i j).2)
  · simpa using sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (fun i _ => (h.1 i j).2)

private theorem degreeInterval_covers_card_eq (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    {M | IsDegreeCover G dL dR M ∧
      (∀ i : L, #(M.filter fun e => e.1 = i) ≤ Fintype.card R) ∧
      ∀ j : R, #(M.filter fun e => e.2 = j) ≤ Fintype.card L} =
    {M | IsDegreeCover G dL dR M} := by
  ext M
  simp only [Set.mem_ofPred_eq]
  rw [← matchingIndicator_mem_degreeIntervalPolytope_iff G dL dR
    (fun _ => Fintype.card R) (fun _ => Fintype.card L) M, degreeIntervalPolytope_card_eq,
    matchingIndicator_mem_degreeCoverPolytope_iff]

/-- The unit-box region with natural lower degree demands is the convex hull of indicators of
edge sets that meet those demands. This equality includes infeasible demands. -/
theorem degreeCoverPolytope_eq_convexHull (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    degreeCoverPolytope G dL dR =
      convexHull ℝ (matchingIndicator '' {M | IsDegreeCover G dL dR M}) := by
  rw [← degreeIntervalPolytope_card_eq, degreeIntervalPolytope_eq_convexHull,
    degreeInterval_covers_card_eq]

/-- The extreme points of the unit-box region with natural lower degree demands are exactly
the indicators of graph edge sets meeting those demands. -/
theorem extremePoints_degreeCoverPolytope (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ) :
    (degreeCoverPolytope G dL dR).extremePoints ℝ =
      matchingIndicator '' {M | IsDegreeCover G dL dR M} := by
  rw [← degreeIntervalPolytope_card_eq, extremePoints_degreeIntervalPolytope,
    degreeInterval_covers_card_eq]

/-- A real linear objective on a nonempty region with lower degree demands attains its minimum
at a degree-cover indicator that is an extreme point. -/
theorem exists_degreeCover_extremePoint_isLeast (G : L × R → Bool) (dL : L → ℕ) (dR : R → ℕ)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) (hne : (degreeCoverPolytope G dL dR).Nonempty) :
    ∃ M, matchingIndicator M ∈ (degreeCoverPolytope G dL dR).extremePoints ℝ ∧
      IsLeast (objective '' degreeCoverPolytope G dL dR) (objective (matchingIndicator M)) := by
  rw [← degreeIntervalPolytope_card_eq G dL dR] at hne ⊢
  exact exists_degreeInterval_extremePoint_isLeast G dL dR _ _ objective hne

-- The half-filled complete two-by-two matrix has unit margins.
private example :
    (of fun (_ _ : Bool) => (1 / 2 : ℝ)) ∈ convexHull ℝ
      (matchingIndicator '' {M : Finset (Bool × Bool) |
        (∀ e ∈ M, (fun _ : Bool × Bool => true) e = true) ∧
        (∀ i, #(M.filter fun e => e.1 = i) = 1) ∧
        ∀ j, #(M.filter fun e => e.2 = j) = 1}) := by
  rw [← exactMarginPolytope_eq_convexHull (fun _ => true) (fun _ => 1) (fun _ => 1)]
  refine ⟨fun i j => ?_, fun _ _ h => Bool.noConfusion h, fun i => ?_, fun j => ?_⟩
  · norm_num
  · norm_num [Fintype.sum_bool]
  · norm_num [Fintype.sum_bool]

-- Both margins are one, but the sole entry is forbidden.
private example :
    convexHull ℝ (matchingIndicator '' {M : Finset (Unit × Unit) |
      (∀ e ∈ M, (fun _ : Unit × Unit => false) e = true) ∧
      (∀ i, #(M.filter fun e => e.1 = i) = 1) ∧
      ∀ j, #(M.filter fun e => e.2 = j) = 1}) = ∅ := by
  rw [← exactMarginPolytope_eq_convexHull (fun _ => false) (fun _ => 1) (fun _ => 1)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, hsupport, hrow, _⟩
  have hzero : x () () = 0 := hsupport () () rfl
  have hone : x () () = 1 := by simpa only [Fintype.sum_unique, Nat.cast_one] using hrow ()
  exact zero_ne_one (hzero.symm.trans hone)

-- Both edges have price -1. The left cap of one excludes their joint indicator.
private example :
    let G : Unit × Bool → Bool := fun _ => true
    let P := degreeIntervalPolytope G (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    let objective := -(entryLinearMap ℝ ℝ () false + entryLinearMap ℝ ℝ () true)
    (∃ M, matchingIndicator M ∈ P.extremePoints ℝ ∧
      objective (matchingIndicator M) = -1 ∧ IsLeast (objective '' P) (-1)) ∧
      matchingIndicator ({((), false), ((), true)} : Finset (Unit × Bool)) ∉ P := by
  intro G P objective
  have hsingle : matchingIndicator ({((), false)} : Finset (Unit × Bool)) ∈ P := by
    apply (matchingIndicator_mem_degreeIntervalPolytope_iff ..).mpr
    unfold IsDegreeCover
    decide
  obtain ⟨M, hvertex, hmin⟩ :=
    exists_degreeInterval_extremePoint_isLeast G _ _ _ _ objective ⟨_, hsingle⟩
  have hprice : objective (matchingIndicator ({((), false)} : Finset (Unit × Bool))) = -1 := by
    change -(matchingIndicator {((), false)} () false +
      matchingIndicator {((), false)} () true) = -1
    norm_num [matchingIndicator]
  have hval : objective (matchingIndicator M) = -1 := by
    apply le_antisymm
    · rw [← hprice]
      exact hmin.2 (Set.mem_image_of_mem _ hsingle)
    · have hcap := (extremePoints_subset hvertex).2.1 ()
      simp only [Fintype.sum_bool, Nat.cast_one] at hcap
      change -1 ≤ -(matchingIndicator M () false + matchingIndicator M () true)
      exact neg_le_neg (by simpa only [add_comm] using hcap)
  refine ⟨⟨M, hvertex, hval, hval ▸ hmin⟩, ?_⟩
  intro h
  have hcap := h.2.1 ()
  norm_num [Fintype.sum_bool, matchingIndicator] at hcap

-- The two single-edge indicators tie at price -1 per edge with left degree one.
-- Their midpoint is a fractional optimum.
private example :
    let G : Unit × Bool → Bool := fun _ => true
    let objective := -(entryLinearMap ℝ ℝ () false + entryLinearMap ℝ ℝ () true)
    let x := of fun (_ : Unit) (_ : Bool) => (1 / 2 : ℝ)
    x ∈ convexHull ℝ (matchingIndicator '' {M |
      (IsDegreeCover G (fun _ => 1) (fun _ => 0) M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ 1) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ 1) ∧
      objective (matchingIndicator M) = -1}) ∧
    ∀ M, x ≠ matchingIndicator M := by
  intro G objective x
  have hbound (M : Finset (Unit × Bool)) (_ : IsDegreeCover G (fun _ => 1) (fun _ => 0) M)
      (hL : ∀ i, #(M.filter fun e => e.1 = i) ≤ 1)
      (_ : ∀ j, #(M.filter fun e => e.2 = j) ≤ 1) : -1 ≤ objective (matchingIndicator M) := by
    have hrow := (sum_degree_indicators (A := ℝ) M).1 ()
    change (∑ j : Bool, matchingIndicator M () j) = _ at hrow
    have hcap : (#(M.filter fun e => e.1 = ()) : ℝ) ≤ 1 := by exact_mod_cast hL ()
    change -1 ≤ -(matchingIndicator M () false + matchingIndicator M () true)
    exact neg_le_neg (by simpa only [Fintype.sum_bool, add_comm] using hrow.le.trans hcap)
  refine ⟨?_, ?_⟩
  · rw [← degreeIntervalPolytope_objective_eq_convexHull _ _ _ _ _ _ _ hbound]
    refine ⟨?_, ?_⟩
    · norm_num [x, G, degreeIntervalPolytope, degreeCoverPolytope, Fintype.sum_bool]
    · change -((1 / 2 : ℝ) + 1 / 2) = -1
      norm_num
  · intro M h
    have hentry := congrArg (fun y : Matrix Unit Bool ℝ => y () false) h
    by_cases he : ((), false) ∈ M <;> norm_num [x, matchingIndicator, he] at hentry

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

-- On a disconnected graph, one tight interval requires its edge and the other forbids its edge.
private example :
    let G : Bool × Bool → Bool := fun e => e.1 == e.2
    let d : Bool → ℕ := fun v => if v then 0 else 1
    matchingIndicator {(false, false)} ∈
      convexHull ℝ (matchingIndicator '' {M | IsDegreeCover G d d M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ d i) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ d j}) ∧
      matchingIndicator {(false, false)} ∈ (degreeIntervalPolytope G d d d d).extremePoints ℝ := by
  intro G d
  rw [← degreeIntervalPolytope_eq_convexHull]
  suffices h : matchingIndicator {(false, false)} ∈
      (degreeIntervalPolytope G d d d d).extremePoints ℝ from ⟨extremePoints_subset h, h⟩
  rw [extremePoints_degreeIntervalPolytope]
  refine ⟨_, ?_, rfl⟩
  unfold IsDegreeCover
  decide

-- Each row and column has mass 3/2, strictly between the lower and upper bounds.
private example :
    (of fun (_ _ : Bool) => (3 / 4 : ℝ)) ∈
      convexHull ℝ (matchingIndicator '' {M |
        IsDegreeCover (fun _ : Bool × Bool => true) (fun _ => 1) (fun _ => 1) M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ 2) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ 2}) := by
  rw [← degreeIntervalPolytope_eq_convexHull]
  norm_num [degreeIntervalPolytope, degreeCoverPolytope, Fintype.sum_bool, Matrix.of_apply]

-- Contradictory bounds at the same endpoint leave both the hull and extreme-point set empty.
private example :
    let G : Unit × Unit → Bool := fun _ => true
    convexHull ℝ (matchingIndicator '' {M | IsDegreeCover G (fun _ => 1) (fun _ => 0) M ∧
      (∀ i, #(M.filter fun e => e.1 = i) ≤ 0) ∧ ∀ j, #(M.filter fun e => e.2 = j) ≤ 1}) = ∅ ∧
      (degreeIntervalPolytope G (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)).extremePoints
        ℝ = ∅ := by
  intro G
  rw [← degreeIntervalPolytope_eq_convexHull]
  have hempty :
      degreeIntervalPolytope G (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    have h := (hx.1.2.2.1 ()).trans (hx.2.1 ())
    norm_num at h
  rw [hempty, extremePoints_empty]
  exact ⟨rfl, rfl⟩

-- With an empty opposite side, an optional slot can remain unmatched at a zero-mass vertex.
private example (objective : Matrix Unit (Fin 0) ℝ →ₗ[ℝ] ℝ) :
    let G : Unit × Fin 0 → Bool := fun _ => true
    let P := degreeIntervalPolytope G (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    matchingIndicator (∅ : Finset (Unit × Fin 0)) ∈
      convexHull ℝ (matchingIndicator '' {M |
        IsDegreeCover G (fun _ => 0) (fun _ => 0) M ∧
        (∀ i, #(M.filter fun e => e.1 = i) ≤ 1) ∧
        ∀ j, #(M.filter fun e => e.2 = j) ≤ 0}) ∧
      matchingIndicator (∅ : Finset (Unit × Fin 0)) ∈ P.extremePoints ℝ ∧
        IsLeast (objective '' P) (objective (matchingIndicator ∅)) := by
  intro G P
  rw [← degreeIntervalPolytope_eq_convexHull]
  have hempty : matchingIndicator (∅ : Finset (Unit × Fin 0)) ∈ P := by
    apply (matchingIndicator_mem_degreeIntervalPolytope_iff ..).mpr
    unfold IsDegreeCover
    decide
  obtain ⟨M, hvertex, hmin⟩ :=
    exists_degreeInterval_extremePoint_isLeast G _ _ _ _ objective ⟨_, hempty⟩
  have hM : M = ∅ := Finset.eq_empty_of_forall_notMem fun e => Fin.elim0 e.2
  subst M
  exact ⟨hempty, hvertex, hmin⟩

-- On one supported edge, the zero lift has a port and an optional slot on each side.
-- The zero row and column masses exercise both port saturation calls at mass zero.
private example :
    coverLift (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (0 : Matrix Unit Unit ℝ) ∈
      matchingPolytopeWithCoverage
        (coverGadget (fun _ : Unit × Unit => true) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (fun _ => 1))
        (coveredSlots (fun _ => 0) (fun _ => 1)) (coveredSlots (fun _ => 0) (fun _ => 1)) := by
  apply coverLift_mem
  norm_num [degreeIntervalPolytope, degreeCoverPolytope]

end Cslib.Algorithms.Lean.MaxFlow
