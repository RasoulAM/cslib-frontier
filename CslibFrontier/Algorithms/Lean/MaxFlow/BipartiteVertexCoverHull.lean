/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The bipartite vertex cover polytope

Complementing the right coordinates of the unit-box polytope turns each edge constraint into
a comparison. Peeling off the smallest positive level preserves these comparisons.
Clamping at one relates the unbounded cover dominant to the unit-box polytope. The weighted
optimum over the dominant is attained by a cover indicator exactly for nonnegative prices.
These are independent formulations.

## Main definitions

* `vertexCoverIndicator` gives the zero-one coordinates of a cover.
* `vertexCoverPolytope` gives the unit-box fractional covers.
* `vertexCoverDominant` gives the nonnegative fractional covers with no upper bounds.

## Main results

* `vertexCoverPolytope_eq_convexHull` identifies the polytope with the hull of cover indicators.
* `vertexCoverDominant_eq_upperClosure_convexHull` identifies the dominant with the upward closure
  of the hull of cover indicators.
* `exists_weightedVertexCover_optimal_iff` characterizes prices for which a cover indicator
  minimizes the weighted sum on the dominant.
* `exists_maxMatching_min_fractionalVertexCover` gives the attained minimum total weight.

## References

* `BipartiteMatching.lean` supplies the cover and matching model and König's theorem.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset

variable {L R : Type*}

open Classical in
/-- The zero-one vector on the disjoint union of the two sides of a vertex cover. -/
@[expose] noncomputable def vertexCoverIndicator (C : VertexCover L R) : L ⊕ R → ℝ :=
  Sum.elim (fun u => if u ∈ C.left then 1 else 0) (fun v => if v ∈ C.right then 1 else 0)

/-- Fractional vertex covers in the unit box, with an edge constraint on every graph edge. -/
@[expose] def vertexCoverPolytope (G : L × R → Bool) : Set (L ⊕ R → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ∀ u v, G (u, v) = true → 1 ≤ x (.inl u) + x (.inr v)}

/-- The nonnegative fractional vertex covers, with no upper bound on any coordinate. -/
@[expose] def vertexCoverDominant (G : L × R → Bool) : Set (L ⊕ R → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ u v, G (u, v) = true → 1 ≤ x (.inl u) + x (.inr v)}

private theorem polytope_subset_dominant (G : L × R → Bool) :
    vertexCoverPolytope G ⊆ vertexCoverDominant G :=
  fun _ ⟨hx, he⟩ => ⟨fun i => (hx i).1, he⟩

private theorem isUpperSet_vertexCoverDominant (G : L × R → Bool) :
    IsUpperSet (vertexCoverDominant G) :=
  fun _ _ hxy ⟨hx, he⟩ => ⟨fun i => (hx i).trans (hxy i),
    fun u v huv => (he u v huv).trans (add_le_add (hxy (.inl u)) (hxy (.inr v)))⟩

private theorem indicator_mem {G : L × R → Bool} {C : VertexCover L R}
    (hC : IsVertexCover G C) : vertexCoverIndicator C ∈ vertexCoverPolytope G := by
  classical
  refine ⟨?_, ?_⟩
  · rintro (u | v) <;> simp only [vertexCoverIndicator, Sum.elim_inl, Sum.elim_inr] <;>
      split <;> simp [Set.mem_Icc, zero_le_one]
  · intro u v he
    change 1 ≤ (if u ∈ C.left then 1 else 0) + (if v ∈ C.right then 1 else 0 : ℝ)
    rcases hC u v he with h | h
    · rw [ite_eq_left h, le_add_iff_nonneg_right]
      split
      · exact zero_le_one
      · exact le_rfl
    · rw [ite_eq_left h, le_add_iff_nonneg_left]
      split
      · exact zero_le_one
      · exact le_rfl

private theorem convex_vertexCoverPolytope (G : L × R → Bool) :
    Convex ℝ (vertexCoverPolytope G) := by
  intro x ⟨hx, hxe⟩ y ⟨hy, hye⟩ a b ha hb hab
  refine ⟨fun i => (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab, ?_⟩
  intro u v he
  change 1 ≤ (a * x (.inl u) + b * y (.inl u)) + (a * x (.inr v) + b * y (.inr v))
  linarith [mul_le_mul_of_nonneg_left (hxe u v he) ha,
    mul_le_mul_of_nonneg_left (hye u v he) hb]

-- This involution complements the right coordinates, keeping the left coordinates fixed.
private noncomputable def complementRight (z : L ⊕ R → ℝ) : L ⊕ R → ℝ :=
  Sum.elim (fun u => z (.inl u)) (fun v => 1 - z (.inr v))

open Classical in
private noncomputable def positiveSupport [Fintype L] [Fintype R]
    (z : L ⊕ R → ℝ) : Finset (L ⊕ R) :=
  univ.filter fun i => 0 < z i

open Classical in
private noncomputable def coverAtPositiveLevel [Fintype L] [Fintype R]
    (z : L ⊕ R → ℝ) : VertexCover L R :=
  ⟨univ.filter fun u => 0 < z (.inl u), univ.filter fun v => ¬ 0 < z (.inr v)⟩

private theorem peel_mem_hull [Finite L] [Finite R] (G : L × R → Bool)
    (z : L ⊕ R → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (he : ∀ u v, G (u, v) = true → z (.inr v) ≤ z (.inl u)) :
    complementRight z ∈ convexHull ℝ (vertexCoverIndicator '' {C | IsVertexCover G C}) := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  induction hn : (positiveSupport z).card using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    let C := coverAtPositiveLevel z
    have hC : IsVertexCover G C := by
      intro u v huv
      simp only [C, coverAtPositiveLevel, mem_filter, mem_univ, true_and]
      exact or_iff_not_imp_right.2 fun hv => (not_not.mp hv).trans_le (he u v huv)
    have hCmem : vertexCoverIndicator C ∈
        convexHull ℝ (vertexCoverIndicator '' {D | IsVertexCover G D}) :=
      subset_convexHull ℝ _ (Set.mem_image_of_mem vertexCoverIndicator hC)
    let level (i : L ⊕ R) : ℝ := if 0 < z i then 1 else 0
    have hindicator : complementRight level = vertexCoverIndicator C := by
      funext i
      cases i with
      | inl u => simp [complementRight, level, vertexCoverIndicator, C, coverAtPositiveLevel]
      | inr v =>
        by_cases h : 0 < z (.inr v) <;>
          simp [complementRight, level, vertexCoverIndicator, C, coverAtPositiveLevel, h]
    have hz0 (i) (hi : ¬ 0 < z i) : z i = 0 := le_antisymm (le_of_not_gt hi) (hz i).1
    have hbinary (hw : ∀ i, 0 < z i → z i = 1) :
        complementRight z = vertexCoverIndicator C := by
      rw [← hindicator]
      apply congrArg complementRight
      funext i
      by_cases hi : 0 < z i
      · simpa only [level, ite_eq_left hi] using hw i hi
      · simpa only [level, ite_eq_right hi] using hz0 i hi
    by_cases hs : (positiveSupport z).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (positiveSupport z) z hs
      have ha : 0 < z j := (mem_filter.1 hj).2
      have hmin' (i) (hi : 0 < z i) : z j ≤ z i := hmin i (mem_filter.2 ⟨mem_univ _, hi⟩)
      by_cases ht : z j < 1
      · let a := z j
        have hd : 0 < 1 - a := sub_pos.2 ht
        let rescale : ℝ → ℝ := fun t => max 0 ((t - a) / (1 - a))
        have hmono : Monotone rescale :=
          fun _ _ h => max_le_max_left _ (div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le)
        have hzero : rescale 0 = 0 := by
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha.le) hd.le)
        have hone : rescale 1 = 1 := by
          simp [rescale, div_self hd.ne', zero_le_one]
        let w := rescale ∘ z
        have hw (i) : w i ∈ Set.Icc 0 1 :=
          ⟨hzero ▸ hmono (hz i).1, hone ▸ hmono (hz i).2⟩
        have hsupport (i) : i ∈ positiveSupport w ↔ a < z i := by
          simp [positiveSupport, w, rescale, lt_max_iff, div_pos_iff_of_pos_right hd]
        have hcard : (positiveSupport w).card < n := by
          rw [← hn]
          refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨j, hj, ?_⟩)
          · intro i hi
            exact mem_filter.2 ⟨mem_univ _, ha.trans ((hsupport i).1 hi)⟩
          · exact fun h => lt_irrefl a ((hsupport j).1 h)
        have hwmem := ih _ hcard w hw (fun u v huv => hmono (he u v huv)) rfl
        have hmix (i) : z i = a * level i + (1 - a) * w i := by
          by_cases hi : 0 < z i
          · have hnonneg : 0 ≤ (z i - a) / (1 - a) :=
              div_nonneg (sub_nonneg.2 (hmin' i hi)) hd.le
            simp only [level, ite_eq_left hi, w, Function.comp_apply, rescale, max_eq_right hnonneg,
              mul_div_cancel₀ _ hd.ne']
            ring
          · simp [level, w, hz0 i hi, hzero]
        have hcomb : complementRight z =
            a • vertexCoverIndicator C + (1 - a) • complementRight w := by
          rw [← hindicator]
          funext i
          cases i with
          | inl u => exact hmix (.inl u)
          | inr v =>
            change 1 - z (.inr v) = a * (1 - level (.inr v)) + (1 - a) * (1 - w (.inr v))
            linarith [hmix (.inr v)]
        rw [hcomb]
        exact convex_convexHull ℝ _ hCmem hwmem ha.le hd.le (by ring)
      · have hj1 : z j = 1 := le_antisymm (hz j).2 (le_of_not_gt ht)
        simpa only [hbinary (fun i hi => le_antisymm (hz i).2 (hj1 ▸ hmin' i hi))] using hCmem
    · simpa only [hbinary (fun i hi => (hs ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩).elim)] using hCmem

/-- The unit-box bipartite vertex cover polytope is the convex hull of cover indicators. -/
theorem vertexCoverPolytope_eq_convexHull [Finite L] [Finite R] (G : L × R → Bool) :
    vertexCoverPolytope G =
      convexHull ℝ (vertexCoverIndicator '' {C | IsVertexCover G C}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_vertexCoverPolytope G))
  · intro x ⟨hx, he⟩
    have hz (i) : complementRight x i ∈ Set.Icc 0 1 := by
      cases i with
      | inl u => exact hx (.inl u)
      | inr v => exact ⟨sub_nonneg.2 (hx (.inr v)).2, sub_le_self _ (hx (.inr v)).1⟩
    have hze u v (h : G (u, v) = true) :
        complementRight x (.inr v) ≤ complementRight x (.inl u) :=
      (sub_le_iff_le_add).2 (he u v h)
    have hflip : complementRight (complementRight x) = x := by
      funext i
      cases i <;> simp [complementRight]
    exact hflip ▸ peel_mem_hull G (complementRight x) hz hze
  · rintro _ ⟨C, hC, rfl⟩
    exact indicator_mem hC

/-- The bipartite cover dominant is the upward closure of the convex hull of cover indicators. -/
theorem vertexCoverDominant_eq_upperClosure_convexHull [Finite L] [Finite R]
    (G : L × R → Bool) :
    vertexCoverDominant G =
      (upperClosure (convexHull ℝ (vertexCoverIndicator '' {C | IsVertexCover G C})) : Set _) := by
  rw [← vertexCoverPolytope_eq_convexHull]
  refine Set.Subset.antisymm ?_
    (upperClosure_min (polytope_subset_dominant G) (isUpperSet_vertexCoverDominant G))
  intro x ⟨hx, he⟩
  refine mem_upperClosure.mpr ⟨fun i => min (x i) 1, ⟨?_, ?_⟩, fun i => min_le_left _ _⟩
  · exact fun i => ⟨le_min (hx i) zero_le_one, min_le_right _ _⟩
  · intro u v huv
    simp only [add_min, min_add, le_min_iff]
    exact ⟨⟨he u v huv, le_add_of_nonneg_right (hx (.inr v))⟩,
      ⟨le_add_of_nonneg_left (hx (.inl u)), le_add_of_nonneg_right zero_le_one⟩⟩

variable [Fintype L] [Fintype R]

private theorem sum_vertexCoverIndicator (C : VertexCover L R) :
    ∑ i, vertexCoverIndicator C i = (C.size : ℝ) := by
  classical
  simp [Fintype.sum_sum_type, vertexCoverIndicator, VertexCover.size]

private theorem weighted_lower_bound {G : L × R → Bool} (p : L ⊕ R → ℝ)
    (hp : ∀ i, 0 ≤ p i) {b : ℝ}
    (hbound : ∀ C, IsVertexCover G C → b ≤ ∑ i, p i * vertexCoverIndicator C i)
    {x : L ⊕ R → ℝ} (hx : x ∈ vertexCoverDominant G) : b ≤ ∑ i, p i * x i := by
  let total : ((L ⊕ R) → ℝ) →ₗ[ℝ] ℝ := ∑ i, p i • LinearMap.proj i
  have htotal (y : L ⊕ R → ℝ) : total y = ∑ i, p i * y i := by
    simp [total, LinearMap.sum_apply, smul_eq_mul]
  rw [vertexCoverDominant_eq_upperClosure_convexHull] at hx
  obtain ⟨y, hy, hyx⟩ := mem_upperClosure.mp hx
  have hsubset : vertexCoverIndicator '' {C | IsVertexCover G C} ⊆ {z | b ≤ total z} := by
    rintro _ ⟨C, hC, rfl⟩
    simpa only [Set.mem_ofPred_eq, htotal] using hbound C hC
  have hy' : b ≤ total y :=
    convexHull_min hsubset (convex_halfSpace_ge total.isLinear b) hy
  rw [htotal] at hy'
  exact hy'.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyx i) (hp i))

/-- Every nonnegative price vector admits an actual cover whose indicator minimizes the
weighted sum over the entire fractional cover dominant. -/
private theorem exists_weightedVertexCover_optimal (G : L × R → Bool) (p : L ⊕ R → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    ∃ C, IsVertexCover G C ∧
      ∀ x ∈ vertexCoverDominant G, (∑ i, p i * vertexCoverIndicator C i) ≤ ∑ i, p i * x i := by
  classical
  let : Finite (VertexCover L R) :=
    Finite.of_injective (fun C : VertexCover L R => (C.left, C.right)) (by
      rintro ⟨l, r⟩ ⟨l', r'⟩ h
      cases h
      rfl)
  let := Fintype.ofFinite (VertexCover L R)
  let covers := univ.filter (IsVertexCover G)
  have hmem (C) : C ∈ covers ↔ IsVertexCover G C := by
    simp [covers]
  have hnonempty : covers.Nonempty :=
    ⟨⟨univ, univ⟩, (hmem _).2 (fun u _ _ => Or.inl (mem_univ u))⟩
  obtain ⟨C, hC, hmin⟩ :=
    covers.exists_min_image (fun C => ∑ i, p i * vertexCoverIndicator C i) hnonempty
  exact ⟨C, (hmem _).1 hC, fun _ hx => weighted_lower_bound p hp (fun D hD =>
    hmin D ((hmem D).2 hD)) hx⟩

/-- A cover indicator minimizes the weighted sum over the fractional cover dominant exactly
when every vertex price is nonnegative. Raising a coordinate with negative price decreases cost. -/
theorem exists_weightedVertexCover_optimal_iff (G : L × R → Bool) (p : L ⊕ R → ℝ) :
    (∃ C, IsVertexCover G C ∧
      ∀ x ∈ vertexCoverDominant G, (∑ i, p i * vertexCoverIndicator C i) ≤ ∑ i, p i * x i) ↔
      ∀ i, 0 ≤ p i := by
  classical
  refine ⟨?_, exists_weightedVertexCover_optimal G p⟩
  rintro ⟨C, hC, hmin⟩ i
  let x := vertexCoverIndicator C
  let bump (j : L ⊕ R) : ℝ := if j = i then 1 else 0
  have hle : x ≤ x + bump := by
    intro j
    change x j ≤ x j + bump j
    apply le_add_of_nonneg_right
    dsimp only [bump]
    split <;> first | exact zero_le_one | rfl
  have hfeas := isUpperSet_vertexCoverDominant G hle (polytope_subset_dominant G (indicator_mem hC))
  have hcost : (∑ j, p j * (x + bump) j) = (∑ j, p j * x j) + p i := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, bump, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  exact nonneg_of_le_add_right (hcost ▸ hmin (x + bump) hfeas)

/-- A minimum vertex cover gives a feasible fractional cover of the same weight, and every
fractional cover has at least that weight. -/
theorem IsMinVertexCover.fractional_optimal {G : L × R → Bool} {C : VertexCover L R}
    (hC : IsMinVertexCover G C) :
    vertexCoverIndicator C ∈ vertexCoverPolytope G ∧
      (∑ i, vertexCoverIndicator C i) = (C.size : ℝ) ∧
      ∀ x ∈ vertexCoverPolytope G, (C.size : ℝ) ≤ ∑ i, x i := by
  refine ⟨indicator_mem hC.1, sum_vertexCoverIndicator C, ?_⟩
  intro x hx
  refine (weighted_lower_bound (fun _ => 1) (fun _ => zero_le_one) ?_
    (polytope_subset_dominant G hx)).trans_eq (by simp)
  intro D hD
  rw [show (∑ i, (1 : ℝ) * vertexCoverIndicator D i) = (D.size : ℝ) by
    simpa only [one_mul] using sum_vertexCoverIndicator D]
  exact_mod_cast hC.2 D hD

/-- The minimum total fractional cover weight equals the maximum matching size, attained by
the indicator of an actual vertex cover. -/
theorem exists_maxMatching_min_fractionalVertexCover (G : L × R → Bool) :
    ∃ (M : Finset (L × R)) (C : VertexCover L R),
      IsMaxMatching G M ∧ IsVertexCover G C ∧ vertexCoverIndicator C ∈ vertexCoverPolytope G ∧
      (∑ i, vertexCoverIndicator C i) = (M.card : ℝ) ∧
      ∀ x ∈ vertexCoverPolytope G, (M.card : ℝ) ≤ ∑ i, x i := by
  obtain ⟨M, C, hM, hC, heq⟩ := exists_maxMatching_eq_minVertexCover G
  obtain ⟨hfeas, hcost, hlower⟩ := hC.fractional_optimal
  exact ⟨M, C, hM, hC.1, hfeas, heq ▸ hcost, heq ▸ hlower⟩

private example :
    (fun _ : Unit ⊕ Unit => (1 / 2 : ℝ)) ∈
      convexHull ℝ (vertexCoverIndicator '' {C | IsVertexCover (fun _ => true) C}) := by
  rw [← vertexCoverPolytope_eq_convexHull]
  constructor
  · intro i
    exact ⟨one_half_pos.le, one_half_lt_one.le⟩
  · intro u v he
    exact (add_halves (1 : ℝ)).ge

-- A saturated clamp can discard a feasible coordinate above one.
private example :
    (fun _ : Unit ⊕ Fin 0 => (2 : ℝ)) ∈ vertexCoverDominant (fun _ => false) ∧
      (fun _ : Unit ⊕ Fin 0 => (2 : ℝ)) ∉
        convexHull ℝ (vertexCoverIndicator '' {C | IsVertexCover (fun _ => false) C}) := by
  refine ⟨⟨fun _ => zero_le_two, fun _ v => Fin.elim0 v⟩, ?_⟩
  rw [← vertexCoverPolytope_eq_convexHull]
  intro hx
  have hupper : (2 : ℝ) ≤ 1 := (hx.1 (.inl ())).2
  exact (not_le_of_gt one_lt_two) hupper

-- A negative price on an isolated vertex prevents attainment even when there is an edge.
private example :
    let G : Bool × Unit → Bool := Prod.fst
    let p : Bool ⊕ Unit → ℝ := Sum.elim (fun u => if u then 1 else -1) (fun _ => 1)
    ¬ ∃ C, IsVertexCover G C ∧
      ∀ x ∈ vertexCoverDominant G, (∑ i, p i * vertexCoverIndicator C i) ≤ ∑ i, p i * x i := by
  dsimp only
  rw [exists_weightedVertexCover_optimal_iff]
  intro hp
  have h := hp (Sum.inl false)
  norm_num at h

-- The cheaper endpoint alone attains the minimum cost on a single edge.
private example :
    let G : Unit × Unit → Bool := fun _ => true
    let p : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => 2)
    let C : VertexCover Unit Unit := ⟨{()}, ∅⟩
    IsVertexCover G C ∧ (∑ i, p i * vertexCoverIndicator C i) = 1 ∧
      ∀ x ∈ vertexCoverDominant G, (∑ i, p i * vertexCoverIndicator C i) ≤ ∑ i, p i * x i := by
  dsimp only
  have hcost : (∑ i, Sum.elim (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => 2) i *
      vertexCoverIndicator (⟨{()}, ∅⟩ : VertexCover Unit Unit) i) = 1 := by
    simp [Fintype.sum_sum_type, vertexCoverIndicator]
  refine ⟨fun u _ _ => Or.inl (by simp), hcost, fun x hx => ?_⟩
  rw [hcost]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul]
  linarith [hx.1 (.inr ()), hx.2 () () rfl]

-- Zero prices admit an optimal cover even when the graph has an edge.
private example :
    let G : Unit × Unit → Bool := fun _ => true
    ∃ C, IsVertexCover G C ∧
      ∀ x ∈ vertexCoverDominant G,
        (∑ i, (0 : ℝ) * vertexCoverIndicator C i) ≤ ∑ i, (0 : ℝ) * x i :=
  (exists_weightedVertexCover_optimal_iff (fun _ : Unit × Unit => true) (fun _ => 0)).2
    (fun _ => le_rfl)

end Cslib.Algorithms.Lean.MaxFlow
