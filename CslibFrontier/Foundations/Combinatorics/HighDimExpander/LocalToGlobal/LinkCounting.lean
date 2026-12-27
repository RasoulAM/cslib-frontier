/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.GreedyBianchi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vertex-link counting, spectral bounds, and disjoint bad triangles (`T₀`)

Combinatorial and spectral counting infrastructure inside a vertex link `X_v = W.link 1 {v} hv`,
leading to the Step 3 `T₀` lower bound on bad link triangles disjoint from the heavy link vertices
`S_v = {u ∈ X_v(1) : ρ({v, u}) ≥ θ}`.

## Main definitions

* `Cslib.HighDimExpander.WeightedPureComplex.linkBadEdges`: bad link edges `B_v` whose cone with
  `v` is a bad triangle.
* `Cslib.HighDimExpander.WeightedPureComplex.heavyLinkVerts`: high-edge-defect link vertices
  `S_v = {u ∈ X_v(1) : ρ({v, u}) ≥ θ}`.
* `Cslib.HighDimExpander.WeightedPureComplex.linkBadEdgesOfCard`: partition pieces `B_v^c` of
  `B_v` indexed by `|e ∩ S_v| = c`.
* `Cslib.HighDimExpander.WeightedPureComplex.disjointBadLinkTriangles`: bad link triangles `T₀`
  disjoint from `S_v`.

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_one_s_indicator_le`: generic `S_{1, s}`
  expander-mixing upper bound for indicator sets.
* `Cslib.HighDimExpander.WeightedPureComplex.light_vertex_T0_lower`: lower bound on the weight of
  disjoint bad link triangles `T₀` in terms of `B_v^0`, `θ`, `λ`, and `μ_v`.

## Implementation notes

The recurring vertex-link subsets (`linkBadEdges`, `heavyLinkVerts`, `linkBadEdgesOfCard`,
`disjointBadLinkTriangles`) are defined once as `protected` definitions so Step 3 statements avoid
inline `let` bindings and `DecidablePred` instance mismatches. Double-counting identities reuse
`sum_linkLevel_eq_superset` and `PureComplex.level_filter_subset_eq_powersetCard` from
`HighDimExpander.Basic`.

## References

* [DiksteinDinur2019]: Y. Dikstein and I. Dinur, *Agreement testing theorems on layered set
  systems* (arXiv:1909.00638v1), swap-walk mixing in links.
* [DiksteinDinur2024]: Y. Dikstein and I. Dinur, *Coboundary and cosystolic expansion without
  dependence on dimension or degree* (arXiv:2304.01608v3), local-to-global link counting.
-/

public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ} {Γ : Type*} [Group Γ]

section LinkSets

open Classical in
/-- Bad link edges at vertex `v`: edges `e ∈ X_v(2)` whose cone `{v} ∪ e` is a bad triangle. -/
protected noncomputable def linkBadEdges (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : Finset (Finset α) :=
  (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)

open Classical in
/-- Heavy vertices in the vertex link `X_v`: vertices `u ∈ X_v(1)` with `ρ({v, u}) ≥ θ`. -/
protected noncomputable def heavyLinkVerts (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) (θ : ℝ) : Finset α :=
  (W.link 1 {v} hv).complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})

/-- Bad link edges at `v` meeting `heavyLinkVerts φ hv θ` in exactly `c` vertices. -/
protected noncomputable def linkBadEdgesOfCard (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (θ : ℝ) (c : ℕ) : Finset (Finset α) :=
  (W.linkBadEdges φ v).filter (fun e => (e ∩ W.heavyLinkVerts φ hv θ).card = c)

open Classical in
/-- Bad link triangles `T₀` in `X_v(3)` disjoint from `heavyLinkVerts φ hv θ`. -/
protected noncomputable def disjointBadLinkTriangles (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (θ : ℝ) : Finset (Finset α) :=
  (W.complex.linkLevel {v} 3).filter
    (fun t => t ∈ φ.badTriangles ∧ Disjoint t (W.heavyLinkVerts φ hv θ))

@[simp]
protected theorem mem_linkBadEdges (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} {e : Finset α} :
    e ∈ W.linkBadEdges φ v ↔ e ∈ W.complex.linkLevel {v} 2 ∧ {v} ∪ e ∈ φ.badTriangles := by
  unfold WeightedPureComplex.linkBadEdges
  exact mem_filter

private theorem mem_heavyLinkVerts (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} {u : α} :
    u ∈ W.heavyLinkVerts φ hv θ ↔
      u ∈ (W.link 1 {v} hv).complex.verts ∧ θ ≤ W.edgeDefect φ {v, u} := by
  unfold WeightedPureComplex.heavyLinkVerts
  exact mem_filter

private theorem mem_linkBadEdgesOfCard (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} {c : ℕ} {e : Finset α} :
    e ∈ W.linkBadEdgesOfCard φ hv θ c ↔
      e ∈ W.linkBadEdges φ v ∧ (e ∩ W.heavyLinkVerts φ hv θ).card = c := by
  unfold WeightedPureComplex.linkBadEdgesOfCard
  exact mem_filter

@[simp]
protected theorem mem_disjointBadLinkTriangles (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} {t : Finset α} :
    t ∈ W.disjointBadLinkTriangles φ hv θ ↔
      t ∈ W.complex.linkLevel {v} 3 ∧ t ∈ φ.badTriangles ∧
        Disjoint t (W.heavyLinkVerts φ hv θ) := by
  unfold WeightedPureComplex.disjointBadLinkTriangles
  exact mem_filter

/-- Every bad link edge lies in `W.complex.linkLevel {v} 2`. -/
protected theorem linkBadEdges_subset (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : W.linkBadEdges φ v ⊆ W.complex.linkLevel {v} 2 :=
  fun _ he => (W.mem_linkBadEdges φ).mp he |>.1

/-- Every vertex in `heavyLinkVerts` forms a singleton in level `1` of the link. -/
protected theorem heavyLinkVerts_mem_level_one (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) (θ : ℝ)
    {u : α} (hu : u ∈ W.heavyLinkVerts φ hv θ) :
    ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1 :=
  PureComplex.mem_level.mpr
    ⟨(W.link 1 {v} hv).complex.mem_verts_iff.mp ((W.mem_heavyLinkVerts φ hv).mp hu).1,
      card_singleton u⟩

/-- Unfolding lemma for `linkBadEdgesOfCard` as a filtered subset of `linkBadEdges`. -/
protected theorem linkBadEdgesOfCard_eq (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (θ : ℝ) (c : ℕ) :
    W.linkBadEdgesOfCard φ hv θ c =
      (W.linkBadEdges φ v).filter (fun e => (e ∩ W.heavyLinkVerts φ hv θ).card = c) := by
  unfold WeightedPureComplex.linkBadEdgesOfCard
  rfl

/-- The total `L.weight 2`-mass of `linkBadEdges` equals `vertexStarDefect φ v`. -/
protected theorem sum_weight_linkBadEdges_eq (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) :
    ∑ e ∈ W.linkBadEdges φ v, (W.link 1 {v} hv).weight 2 e = W.vertexStarDefect φ v := by
  classical
  unfold WeightedPureComplex.linkBadEdges vertexStarDefect
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [W.link_weight_eq hv]
  split_ifs <;> simp

end LinkSets

section SharedSpectralAndCounting

omit [Group Γ] in
/-- Algebraic identity `√(μ / θ * μ) = μ / √θ` for `0 ≤ μ`. -/
protected theorem sqrt_div_mul_self {μ θ : ℝ} (hμ : 0 ≤ μ) :
    Real.sqrt (μ / θ * μ) = μ / Real.sqrt θ := by
  have hsq : μ / θ * μ = μ ^ 2 / θ := by ring
  rw [hsq, Real.sqrt_div (sq_nonneg μ), Real.sqrt_sq hμ]

omit [Group Γ] in
/-- Generic `S_{1, s}` expander-mixing upper bound for indicator sets. -/
protected theorem swapWalk_one_s_indicator_le {k : ℕ} (L : WeightedPureComplex α k)
    {s : ℕ} (hs : 1 ≤ s) (hsk : 1 + s ≤ k) {lam : ℝ} (hL : L.IsTwoSidedHDX lam)
    {A B : Finset (Finset α)} (hA : A ⊆ L.complex.level 1) (hB : B ⊆ L.complex.level s)
    {aBound bBound : ℝ} (haB : ∑ x ∈ A, L.weight 1 x ≤ aBound)
    (hbB : ∑ y ∈ B, L.weight s y ≤ bBound) :
    wdot (L.complex.level 1) (L.weight 1) (fun x => if x ∈ A then 1 else 0)
        (L.swapWalk 1 s (fun y => if y ∈ B then 1 else 0)) ≤
      aBound * bBound + Real.sqrt s * lam * Real.sqrt (aBound * bBound) := by
  set pA := ∑ x ∈ A, L.weight 1 x
  set pB := ∑ y ∈ B, L.weight s y
  have hpA0 : 0 ≤ pA := sum_nonneg fun x _ => L.weight_nonneg 1 x
  have hpB0 : 0 ≤ pB := sum_nonneg fun y _ => L.weight_nonneg s y
  have ha0 : 0 ≤ aBound := hpA0.trans haB
  have hem := L.swapWalk_expander_mixing (a := 1) (b := s) le_rfl hs hsk hL hA hB
  have hup := (abs_le.mp hem).2
  have hone_s : ((1 : ℕ) : ℝ) * (s : ℝ) = (s : ℝ) := by ring
  rw [hone_s] at hup
  have h1pA : Real.sqrt (pA * (1 - pA)) ≤ Real.sqrt pA :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h1pB : Real.sqrt (pB * (1 - pB)) ≤ Real.sqrt pB :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hprod : Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB)) ≤
      Real.sqrt (aBound * bBound) := by
    calc
      Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB))
          ≤ Real.sqrt pA * Real.sqrt pB :=
            mul_le_mul h1pA h1pB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (pA * pB) := (Real.sqrt_mul hpA0 pB).symm
      _ ≤ Real.sqrt (aBound * bBound) :=
            Real.sqrt_le_sqrt (mul_le_mul haB hbB hpB0 ha0)
  have hmul_ab : pA * pB ≤ aBound * bBound := mul_le_mul haB hbB hpB0 ha0
  have hcoeff : 0 ≤ Real.sqrt s * lam := mul_nonneg (Real.sqrt_nonneg _) hL.1
  calc
    wdot (L.complex.level 1) (L.weight 1) (fun x => if x ∈ A then 1 else 0)
        (L.swapWalk 1 s (fun y => if y ∈ B then 1 else 0))
        ≤ pA * pB + Real.sqrt s * lam *
            (Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB))) := by linarith
    _ ≤ aBound * bBound + Real.sqrt s * lam * Real.sqrt (aBound * bBound) := by
        linarith [mul_le_mul_of_nonneg_left hprod hcoeff]

omit [Group Γ] in
/-- Counting edges across triangles via the swap walk `S_{1,2}`. -/
private theorem three_mul_wdot_swapWalk_one_two {k : ℕ} (L : WeightedPureComplex α k)
    (SA : Finset (Finset α)) (B : Finset (Finset α)) :
    3 * wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) =
      ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B ∧ t \ e ∈ SA then (1 : ℝ) else 0) := by
  -- Step 1: rewrite `3 * wdot` via `weight_mul_condWeight` as a sum over pairs `(s, e)`.
  have hL : 3 * wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) =
      ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
        L.weight 3 (e ∪ s) * (if e ∈ B ∧ s ∈ SA then (1 : ℝ) else 0) := by
    unfold wdot swapWalk
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hwm := L.weight_mul_condWeight hs he
    have hch : ((1 + 2 : ℕ).choose 2 : ℝ) = 3 := by norm_num
    rw [hch] at hwm
    by_cases h1 : s ∈ SA <;> by_cases h2 : e ∈ B
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
      linarith
    · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
  -- Step 2: re-index `(s, e) ↦ (e ∪ s, s)` using `sum_linkLevel_eq_superset` and swap sums.
  calc
    3 * wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0))
        = ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
            L.weight 3 (e ∪ s) * (if (e ∪ s) \ s ∈ B ∧ s ∈ SA then (1 : ℝ) else 0) := by
          rw [hL]
          refine sum_congr rfl fun s _ => sum_congr rfl fun e he => ?_
          obtain ⟨_, hdisj, _, _⟩ := PureComplex.mem_linkLevel.mp he
          rw [union_sdiff_cancel_right hdisj]
    _ = ∑ s ∈ L.complex.level 1, ∑ t ∈ (L.complex.level 3).filter (fun t => s ⊆ t),
            L.weight 3 t * (if t \ s ∈ B ∧ s ∈ SA then (1 : ℝ) else 0) :=
          sum_congr rfl fun s hs => sum_linkLevel_eq_superset L.complex hs (r := 1) (t := 2)
            (fun t => L.weight 3 t * (if t \ s ∈ B ∧ s ∈ SA then (1 : ℝ) else 0))
    _ = ∑ t ∈ L.complex.level 3, L.weight 3 t *
            ∑ e ∈ t.powersetCard 2, (if e ∈ B ∧ t \ e ∈ SA then (1 : ℝ) else 0) := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun t ht => ?_
          rw [mul_sum, ← sum_filter, L.complex.level_filter_subset_eq_powersetCard ht]
          refine sum_bij (fun s _ => t \ s) ?_ ?_ ?_ ?_
          · intro s hs
            obtain ⟨hst, hsc⟩ := mem_powersetCard.mp hs
            exact mem_powersetCard.mpr
              ⟨sdiff_subset, by rw [card_sdiff_of_subset hst, (PureComplex.mem_level.mp ht).2, hsc]⟩
          · intro s₁ h1 s₂ h2 heq
            rw [← Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h1).1,
              ← Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h2).1, heq]
          · intro e he
            obtain ⟨het, hec⟩ := mem_powersetCard.mp he
            refine ⟨t \ e, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, Finset.sdiff_sdiff_eq_self het⟩
            rw [card_sdiff_of_subset het, (PureComplex.mem_level.mp ht).2, hec]
          · intro s hs
            rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1]

omit [Group Γ] in
/-- The `k`-th link level at `{u}` in `W.link 1 {v} hv` equals `W.complex.linkLevel {v, u} k`. -/
protected theorem link_singleton_linkLevel_eq (W : WeightedPureComplex α d) {v u : α}
    (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) (k : ℕ) :
    (W.link 1 {v} hv).complex.linkLevel {u} k = W.complex.linkLevel {v, u} k := by
  have h := W.complex.link_linkLevel_eq hv (mem_filter.mp hu).1 k
  rwa [singleton_union] at h

omit [Group Γ] in
/-- Conditional link weights inside `W.link 1 {v} hv` at `{u}` match `W.condWeight 2 {v, u}`. -/
protected theorem link_singleton_condWeight_eq (W : WeightedPureComplex α d) {v u : α}
    (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) {k : ℕ}
    (σ : Finset α) :
    (W.link 1 {v} hv).condWeight 1 {u} k σ = W.condWeight 2 {v, u} k σ := by
  simpa only [singleton_union] using
    W.link_condWeight_eq (r := 1) (t := 1) (u := k) (σ := σ) hv hu

/-- Link degree at `u ∈ X_v(1)` equals `W.edgeDefect φ {v, u}`. -/
protected theorem link_deg_eq_edgeDefect (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {u : α} (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) :
    ∑ w ∈ (W.link 1 {v} hv).complex.linkLevel {u} 1,
        (W.link 1 {v} hv).condWeight 1 {u} 1 w *
          (if {u} ∪ w ∈ W.linkBadEdges φ v then (1 : ℝ) else 0) =
      W.edgeDefect φ {v, u} := by
  set L := W.link 1 {v} hv
  have hL : L.complex.linkLevel {u} 1 = W.complex.linkLevel {v, u} 1 :=
    W.link_singleton_linkLevel_eq hv hu 1
  rw [hL]
  unfold edgeDefect
  refine sum_congr rfl fun w hw => ?_
  rw [W.link_singleton_condWeight_eq hv hu w]
  congr 1
  have hwL : w ∈ L.complex.linkLevel {u} 1 := hL ▸ hw
  obtain ⟨_, hdisj, hunion, hcard⟩ := PureComplex.mem_linkLevel.mp hwL
  have huw_in : {u} ∪ w ∈ W.complex.linkLevel {v} 2 := by
    obtain ⟨hface, hdv, hvunion⟩ := mem_filter.mp hunion
    refine PureComplex.mem_linkLevel.mpr ⟨?_, ?_, ?_, ?_⟩
    · rwa [union_comm]
    · rwa [union_comm]
    · rwa [union_comm {u} w]
    · rw [card_union_of_disjoint hdisj.symm, card_singleton, hcard]
  have heq_tri : ({v} : Finset α) ∪ ({u} ∪ w) = {v, u} ∪ w := by
    rw [← union_assoc, singleton_union]
  by_cases hbad : {v, u} ∪ w ∈ φ.badTriangles <;>
    simp only [W.mem_linkBadEdges φ, huw_in, true_and, heq_tri, hbad, ↓reduceIte]

/-- Averaging `W.edgeDefect φ {v, u}` over link vertices `u ∈ X_v(1)` recovers `μ_v`. -/
private theorem sum_weight_mul_edgeDefect_eq_vertexStarDefect (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) :
    ∑ u ∈ (W.link 1 {v} hv).complex.verts,
        (W.link 1 {v} hv).weight 1 {u} * W.edgeDefect φ {v, u} =
      W.vertexStarDefect φ v := by
  set L := W.link 1 {v} hv
  have hbij : ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} =
      ∑ s ∈ L.complex.level 1, L.weight 1 s * ∑ w ∈ L.complex.linkLevel s 1,
        L.condWeight 1 s 1 w * (if s ∪ w ∈ W.linkBadEdges φ v then (1 : ℝ) else 0) := by
    rw [← L.complex.sum_verts_eq_sum_level_one]
    refine sum_congr rfl fun u hu => ?_
    have huL : ({u} : Finset α) ∈ L.complex.level 1 :=
      PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp hu, card_singleton u⟩
    rw [W.link_deg_eq_edgeDefect φ hv huL]
  rw [hbij, L.sum_chain_rule_union (r := 1) (t := 1)
    (fun e => if e ∈ W.linkBadEdges φ v then (1 : ℝ) else 0)]
  unfold vertexStarDefect
  refine sum_congr rfl fun e he => ?_
  rw [W.link_weight_eq hv]
  simp only [W.mem_linkBadEdges φ, he, true_and]

/-- Markov bound on the high-edge-defect subset `S_v = {u ∈ X_v(1) : ρ({v, u}) ≥ θ}`. -/
protected theorem markov_heavy_link_verts (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} (hθ : 0 < θ) :
    ∑ u ∈ W.heavyLinkVerts φ hv θ, (W.link 1 {v} hv).weight 1 {u} ≤
      W.vertexStarDefect φ v / θ := by
  set L := W.link 1 {v} hv
  set S := W.heavyLinkVerts φ hv θ
  have htot := W.sum_weight_mul_edgeDefect_eq_vertexStarDefect φ hv
  have hmark : θ * ∑ u ∈ S, L.weight 1 {u} ≤
      ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} := by
    rw [mul_sum]
    calc
      ∑ u ∈ S, θ * L.weight 1 {u}
          ≤ ∑ u ∈ S, L.weight 1 {u} * W.edgeDefect φ {v, u} := by
            refine sum_le_sum fun u hu => ?_
            have hρ := ((W.mem_heavyLinkVerts φ hv).mp hu).2
            nlinarith [L.weight_nonneg 1 {u}]
      _ ≤ ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} := by
            refine sum_le_sum_of_subset_of_nonneg
              (fun u hu => ((W.mem_heavyLinkVerts φ hv).mp hu).1)
              fun u _ _ => mul_nonneg (L.weight_nonneg 1 {u}) (W.edgeDefect_nonneg φ {v, u})
  exact (le_div_iff₀' hθ).mpr (htot ▸ hmark)

/-- Markov bound on the singleton-image of `heavyLinkVerts` in `W.link 1 {v} hv`. -/
protected theorem sum_weight_image_heavyLinkVerts_le (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} (hθ : 0 < θ) :
    ∑ s ∈ (W.heavyLinkVerts φ hv θ).image (fun u => ({u} : Finset α)),
        (W.link 1 {v} hv).weight 1 s ≤
      W.vertexStarDefect φ v / θ := by
  rw [sum_image fun _ _ _ _ h => singleton_injective h]
  exact W.markov_heavy_link_verts φ hv hθ

end SharedSpectralAndCounting

section DisjointTriangleCounting

/-- Helper: `{x, y, z}.powersetCard 2 = {{x, y}, {y, z}, {z, x}}` for distinct `x, y, z`. -/
private theorem triple_powersetCard_two {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {y, z}, {z, x}} := by
  ext e
  simp only [mem_powersetCard, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hes, hec⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
    have ha := hes (mem_insert_self a {b})
    have hb := hes (mem_insert_of_mem (mem_singleton_self b))
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (pair_comm _ _))
    · exact Or.inl (pair_comm _ _)
    · exact (hab rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact (hab rfl).elim
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun a ha => ?_, card_pair hxy⟩
      simp only [mem_insert, mem_singleton] at ha ⊢
      tauto
    · refine ⟨fun a ha => ?_, card_pair hyz⟩
      simp only [mem_insert, mem_singleton] at ha ⊢
      tauto
    · refine ⟨fun a ha => ?_, card_pair hxz.symm⟩
      simp only [mem_insert, mem_singleton] at ha ⊢
      tauto

/-- Helper: in a triangle `{u, w, z} ∈ linkLevel {v} 3`, if `{v, u, w}` is the unique bad
vertical triangle above its edges, then `{u, w, z}` itself is bad. -/
private theorem bad_tri_of_link_edge (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v u w z : α} (h : ({u, w, z} : Finset α) ∈ W.complex.linkLevel {v} 3)
    (huw : u ≠ w) (hwz : w ≠ z) (hzu : z ≠ u)
    (hbad : ({v} : Finset α) ∪ {u, w} ∈ φ.badTriangles)
    (hf1 : ({v} : Finset α) ∪ {w, z} ∉ φ.badTriangles)
    (hf2 : ({v} : Finset α) ∪ {z, u} ∉ φ.badTriangles) :
    ({u, w, z} : Finset α) ∈ φ.badTriangles := by
  obtain ⟨_, hdisj, hunion, _⟩ := PureComplex.mem_linkLevel.mp h
  have mk3 : ∀ a b : α, a ≠ b → ({a, b} : Finset α) ⊆ {u, w, z} →
      ({v, a, b} : Finset α) ∈ W.complex.level 3 := fun a b hab hsub => by
    refine PureComplex.mem_level.mpr ⟨W.complex.down_closed hunion fun c hc => ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hc
      rcases hc with hcv | hca | hcb
      · rw [hcv]
        exact mem_union_right _ (mem_singleton_self v)
      · rw [hca]
        exact mem_union_left _ (hsub (mem_insert_self a {b}))
      · rw [hcb]
        exact mem_union_left _ (hsub (mem_insert_of_mem (mem_singleton_self b)))
    · rw [← singleton_union, union_comm {v},
        card_union_of_disjoint (hdisj.mono_left hsub), card_pair hab, card_singleton]
  exact W.bad_triangle_of_unique_bad_edge
    (W.complex.linkLevel_subset_level {v} 3 h)
    (mk3 u w huw (fun _ hc => by
      simp only [mem_insert, mem_singleton] at hc ⊢
      tauto))
    (mk3 w z hwz (fun _ hc => by
      simp only [mem_insert, mem_singleton] at hc ⊢
      tauto))
    (mk3 z u hzu (fun _ hc => by
      simp only [mem_insert, mem_singleton] at hc ⊢
      tauto))
    (by rwa [singleton_union] at hbad)
    (by rwa [singleton_union] at hf1)
    (by rwa [singleton_union] at hf2)

/-- Helper `Finset.mem` reduction for `t.powersetCard 1 = {{x}, {y}, {z}}`. -/
private theorem triple_powersetCard_one {x y z : α} :
    ({x, y, z} : Finset α).powersetCard 1 = {{x}, {y}, {z}} := by
  ext e
  simp only [mem_powersetCard, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hes, hec⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp hec
    have ha := hes (mem_singleton_self a)
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [true_or, or_true]
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨singleton_subset_iff.mpr (by simp only [mem_insert, mem_singleton, true_or, or_true]),
        card_singleton _⟩

/-- Helper rewriting the wedge condition at a single corner `a` of `{a, b, c}`. -/
private theorem wedge_indicator_iff (B : Finset (Finset α)) (S : Finset α)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    (¬ ({a} : Finset α) ⊆ S ∧ ∀ u ∈ ({a, b, c} : Finset α) \ {a}, {a} ∪ {u} ∈ B) ↔
      a ∉ S ∧ {a, b} ∈ B ∧ {a, c} ∈ B := by
  rw [singleton_subset_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun ⟨h1, h2⟩ u hu => ?_⟩
  · have h1 := h b (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self b {c}),
      by simp only [mem_singleton, hab.symm, not_false_eq_true]⟩)
    have h2 := h c (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)),
      by simp only [mem_singleton, hac.symm, not_false_eq_true]⟩)
    simp only [singleton_union] at h1 h2
    exact ⟨h1, h2⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton] at hu
    rcases hu.1 with rfl | rfl | rfl
    · exact (hu.2 rfl).elim
    · simpa only [singleton_union] using h1
    · simpa only [singleton_union] using h2

/-- Three-proposition wedge/unique-edge indicator inequality: `e₁+e₂+e₃ ≤ 2*(w₁+w₂+w₃) + t`. -/
private theorem three_edge_wedge_ind_le (P₁ P₂ P₃ Q : Prop)
    [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable Q]
    (h1 : P₁ → ¬ P₂ → ¬ P₃ → Q) (h2 : ¬ P₁ → P₂ → ¬ P₃ → Q) (h3 : ¬ P₁ → ¬ P₂ → P₃ → Q) :
    (if P₁ then (1 : ℝ) else 0) + (if P₂ then 1 else 0) + (if P₃ then 1 else 0) ≤
      2 * ((if P₁ ∧ P₃ then (1 : ℝ) else 0) + (if P₁ ∧ P₂ then 1 else 0) +
           (if P₂ ∧ P₃ then 1 else 0)) + (if Q then 1 else 0) := by
  have hQ0 : (0 : ℝ) ≤ if Q then 1 else 0 := by split_ifs <;> norm_num
  by_cases c1 : P₁ <;> by_cases c2 : P₂ <;> by_cases c3 : P₃
  · simp only [c1, c2, c3, and_self, ↓reduceIte]
    linarith
  · simp only [c1, c2, c3, and_self, and_false, ↓reduceIte]
    linarith
  · simp only [c1, c2, c3, and_self, and_false, false_and, ↓reduceIte]
    linarith
  · simp only [c1, c2, c3, h1 c1 c2 c3, and_false, ↓reduceIte]
    norm_num
  · simp only [c1, c2, c3, and_self, false_and, ↓reduceIte]
    linarith
  · simp only [c1, c2, c3, h2 c1 c2 c3, and_false, false_and, ↓reduceIte]
    norm_num
  · simp only [c1, c2, c3, h3 c1 c2 c3, and_false, false_and, ↓reduceIte]
    norm_num
  · simp only [c1, c2, c3, and_false, ↓reduceIte]
    linarith

/-- Helper summing over `t.powersetCard 2` for `{x, y, z}`. -/
private theorem triple_sum_powersetCard_two {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : Finset α → ℝ) :
    ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2, f e = f {x, y} + f {y, z} + f {z, x} := by
  have hne1 : ({x, y} : Finset α) ≠ {y, z} := fun h => hxz (by
    have hx : x ∈ ({y, z} : Finset α) := h ▸ mem_insert_self x {y}
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> tauto)
  have hne2 : ({x, y} : Finset α) ≠ {z, x} := fun h => hyz (by
    have hy : y ∈ ({z, x} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> tauto)
  have hne3 : ({y, z} : Finset α) ≠ {z, x} := fun h => hxy.symm (by
    have hy : y ∈ ({z, x} : Finset α) := h ▸ mem_insert_self y {z}
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> tauto)
  rw [triple_powersetCard_two hxy hxz hyz,
    sum_insert (by simp only [mem_insert, mem_singleton, hne1, hne2, or_self, not_false_eq_true]),
    sum_insert (by simp only [mem_singleton, hne3, not_false_eq_true]), sum_singleton]
  ring

/-- Helper deleting a pair from a `3`-element set `{a, b, c}`. -/
private theorem triple_sdiff_pair {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α) \ {a, b} = {c} := by
  ext u
  simp only [mem_sdiff, mem_insert, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · rcases h1 with rfl | rfl | rfl
    · exact (h2 (Or.inl rfl)).elim
    · exact (h2 (Or.inr rfl)).elim
    · rfl
  · subst h
    refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
    rcases h with r | r
    · exact hac r.symm
    · exact hbc r.symm

/-- Helper rewriting the disjoint edge/wedge case inside `triple_sum_B0_core`. -/
private theorem triple_sum_B0_disjoint (B : Finset (Finset α)) (S : Finset α)
    (T0 : Finset (Finset α)) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (h1 : {x, y} ∈ B → {y, z} ∉ B → {z, x} ∉ B → ({x, y, z} : Finset α) ∈ T0)
    (h2 : {x, y} ∉ B → {y, z} ∈ B → {z, x} ∉ B → ({x, y, z} : Finset α) ∈ T0)
    (h3 : {x, y} ∉ B → {y, z} ∉ B → {z, x} ∈ B → ({x, y, z} : Finset α) ∈ T0) :
    (if ({x, y} : Finset α) ∈ B.filter (fun e => (e ∩ S).card = 0) then (1 : ℝ) else 0) +
      (if ({y, z} : Finset α) ∈ B.filter (fun e => (e ∩ S).card = 0) then 1 else 0) +
      (if ({z, x} : Finset α) ∈ B.filter (fun e => (e ∩ S).card = 0) then 1 else 0) ≤
      2 * ((if ¬ ({x} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {x}, {x} ∪ {u} ∈ B
              then (1 : ℝ) else 0) +
           (if ¬ ({y} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {y}, {y} ∪ {u} ∈ B
              then 1 else 0) +
           (if ¬ ({z} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {z}, {z} ∪ {u} ∈ B
              then 1 else 0)) +
      (if ({x, y, z} : Finset α) ∈ T0 then 1 else 0) := by
  set B0 := B.filter (fun e => (e ∩ S).card = 0)
  have hB0 : ∀ a b : α, a ∉ S → b ∉ S → (({a, b} : Finset α) ∈ B0 ↔ {a, b} ∈ B) :=
    fun a b ha hb => by
      simp only [B0, mem_filter, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_insert,
        mem_singleton]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun c ⟨hc, hcs⟩ => by
        rcases hc with rfl | rfl <;> contradiction⟩⟩
  have hy_s : ({y, x, z} : Finset α) = {x, y, z} := by
    ext a
    simp only [mem_insert, mem_singleton]
    exact or_left_comm
  have hz_s : ({z, y, x} : Finset α) = {x, y, z} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  have hxW : (¬ ({x} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {x}, {x} ∪ {u} ∈ B) ↔
      {x, y} ∈ B ∧ {z, x} ∈ B := by
    rw [wedge_indicator_iff B S hxy hxz, pair_comm x z]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hyW : (¬ ({y} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {y}, {y} ∪ {u} ∈ B) ↔
      {x, y} ∈ B ∧ {y, z} ∈ B := by
    rw [← hy_s, wedge_indicator_iff B S hxy.symm hyz, pair_comm y x]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hzW : (¬ ({z} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {z}, {z} ∪ {u} ∈ B) ↔
      {y, z} ∈ B ∧ {z, x} ∈ B := by
    rw [← hz_s, wedge_indicator_iff B S hyz.symm hxz.symm, pair_comm z y]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  rw [if_congr (hB0 x y hx hy) rfl rfl, if_congr (hB0 y z hy hz) rfl rfl,
    if_congr (hB0 z x hz hx) rfl rfl,
    if_congr hxW rfl rfl, if_congr hyW rfl rfl, if_congr hzW rfl rfl]
  exact three_edge_wedge_ind_le ({x, y} ∈ B) ({y, z} ∈ B) ({z, x} ∈ B)
    (({x, y, z} : Finset α) ∈ T0) h1 h2 h3

/-- Pointwise `3`-edge case analysis helper on distinct vertices `x, y, z`. -/
private theorem triple_sum_B0_core (B : Finset (Finset α)) (S : Finset α)
    (T0 : Finset (Finset α)) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : {x, y} ∈ B → {y, z} ∉ B → {z, x} ∉ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0)
    (h2 : {x, y} ∉ B → {y, z} ∈ B → {z, x} ∉ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0)
    (h3 : {x, y} ∉ B → {y, z} ∉ B → {z, x} ∈ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0) :
    ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2,
        (if e ∈ B.filter (fun e => (e ∩ S).card = 0) then (1 : ℝ) else 0) ≤
      ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2,
        (if e ∈ B.filter (fun e => (e ∩ S).card = 0) ∧
            ({x, y, z} : Finset α) \ e ∈ S.image (fun u => ({u} : Finset α))
          then (1 : ℝ) else 0) +
      2 * ∑ s ∈ ({x, y, z} : Finset α).powersetCard 1,
        (if ¬ s ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) +
      (if ({x, y, z} : Finset α) ∈ T0 then (1 : ℝ) else 0) := by
  set B0 := B.filter (fun e => (e ∩ S).card = 0)
  set SA := S.image (fun u => ({u} : Finset α))
  have hsum1 : ∀ f : Finset α → ℝ,
      ∑ s ∈ ({x, y, z} : Finset α).powersetCard 1, f s = f {x} + f {y} + f {z} := fun f => by
    rw [triple_powersetCard_one,
      sum_insert (by simp only [mem_insert, mem_singleton, singleton_inj, hxy, hxz, or_self,
        not_false_eq_true]),
      sum_insert (by simp only [mem_singleton, singleton_inj, hyz, not_false_eq_true]),
      sum_singleton]
    ring
  have hperm_yz : ({x, y, z} : Finset α) = {y, z, x} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  have hperm_zx : ({x, y, z} : Finset α) = {z, x, y} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  have hd_yz : ({x, y, z} : Finset α) \ {y, z} = {x} := by
    rw [hperm_yz]
    exact triple_sdiff_pair hyz hxy.symm hxz.symm
  have hd_zx : ({x, y, z} : Finset α) \ {z, x} = {y} := by
    rw [hperm_zx]
    exact triple_sdiff_pair hxz.symm hyz.symm hxy
  rw [triple_sum_powersetCard_two hxy hxz hyz, triple_sum_powersetCard_two hxy hxz hyz, hsum1,
    triple_sdiff_pair hxy hxz hyz, hd_yz, hd_zx]
  have hnn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by
    split_ifs <;> norm_num
  have hkill : ∀ a b : α, (a ∈ S ∨ b ∈ S) →
      (if ({a, b} : Finset α) ∈ B0 then (1 : ℝ) else 0) = 0 := fun a b hab => by
    have hnot : ({a, b} : Finset α) ∉ B0 := fun hm => by
      have hem := card_eq_zero.mp (mem_filter.mp hm).2
      rcases hab with ha | hb
      · exact (notMem_empty a) (hem ▸ mem_inter.mpr ⟨mem_insert_self a {b}, ha⟩)
      · exact (notMem_empty b) (hem ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hb⟩)
    simp only [hnot, ↓reduceIte]
  have hkeep : ∀ a b c : α, c ∈ S → (if ({a, b} : Finset α) ∈ B0 then (1 : ℝ) else 0) =
      if ({a, b} : Finset α) ∈ B0 ∧ {c} ∈ SA then 1 else 0 := fun a b c hc =>
    if_congr ⟨fun h => ⟨h, mem_image.mpr ⟨c, hc, rfl⟩⟩, fun h => h.1⟩ rfl rfl
  have hWnn : ∀ s : Finset α,
      (0 : ℝ) ≤ if ¬ s ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ s, s ∪ {u} ∈ B then 1 else 0 :=
    fun _ => hnn _
  -- Split by whether any vertex of `{x, y, z}` belongs to the heavy set `S`.
  by_cases hx : x ∈ S
  · rw [hkill x y (Or.inl hx), hkill z x (Or.inr hx), hkeep y z x hx]
    linarith [hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({z, x} ∈ B0 ∧ {y} ∈ SA),
      hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
  · by_cases hy : y ∈ S
    · rw [hkill x y (Or.inr hy), hkill y z (Or.inl hy), hkeep z x y hy]
      linarith [hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({y, z} ∈ B0 ∧ {x} ∈ SA),
        hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
    · by_cases hz : z ∈ S
      · rw [hkill y z (Or.inr hz), hkill z x (Or.inl hz), hkeep x y z hz]
        linarith [hnn ({y, z} ∈ B0 ∧ {x} ∈ SA), hnn ({z, x} ∈ B0 ∧ {y} ∈ SA),
          hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
      · have hcore := triple_sum_B0_disjoint B S T0 hxy hxz hyz hx hy hz
          (fun a b c => h1 a b c hx hy hz) (fun a b c => h2 a b c hx hy hz)
          (fun a b c => h3 a b c hx hy hz)
        linarith [hcore, hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({y, z} ∈ B0 ∧ {x} ∈ SA),
          hnn ({z, x} ∈ B0 ∧ {y} ∈ SA)]

/-- Instantiating `triple_sum_B0_core` on `t ∈ X_v(3)` inside `L = W.link 1 {v} hv`. -/
private theorem triangle_sum_B0_le (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) (θ : ℝ)
    {t : Finset α} (ht : t ∈ W.complex.linkLevel {v} 3) :
    ∑ e ∈ t.powersetCard 2, (if e ∈ W.linkBadEdgesOfCard φ hv θ 0 then (1 : ℝ) else 0) ≤
      ∑ e ∈ t.powersetCard 2,
        (if e ∈ W.linkBadEdgesOfCard φ hv θ 0 ∧
            t \ e ∈ (W.heavyLinkVerts φ hv θ).image (fun u => ({u} : Finset α))
          then (1 : ℝ) else 0) +
      2 * ∑ s ∈ t.powersetCard 1,
        (if ¬ s ⊆ W.heavyLinkVerts φ hv θ ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ W.linkBadEdges φ v
          then (1 : ℝ) else 0) +
      (if t ∈ W.disjointBadLinkTriangles φ hv θ then (1 : ℝ) else 0) := by
  set S := W.heavyLinkVerts φ hv θ
  set B := W.linkBadEdges φ v
  set T0 := W.disjointBadLinkTriangles φ hv θ
  obtain ⟨ht_face, hdisj, hunion, hcard⟩ := PureComplex.mem_linkLevel.mp ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
  have heL : ∀ a b : α, a ≠ b → ({a, b} : Finset α) ⊆ {x, y, z} →
      ({a, b} : Finset α) ∈ W.complex.linkLevel {v} 2 := fun a b hab hsub =>
    PureComplex.mem_linkLevel.mpr ⟨W.complex.down_closed ht_face hsub, hdisj.mono_left hsub,
      W.complex.down_closed hunion (union_subset_union_left hsub), card_pair hab⟩
  have hxyL := heL x y hxy (fun _ ha => by
    simp only [mem_insert, mem_singleton] at ha ⊢
    tauto)
  have hyzL := heL y z hyz (fun _ ha => by
    simp only [mem_insert, mem_singleton] at ha ⊢
    tauto)
  have hzxL := heL z x hxz.symm (fun _ ha => by
    simp only [mem_insert, mem_singleton] at ha ⊢
    tauto)
  have hdisjS : x ∉ S → y ∉ S → z ∉ S → Disjoint ({x, y, z} : Finset α) S := fun hx hy hz =>
    disjoint_left.mpr fun a ha => by
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  have hperm1 : ({y, z, x} : Finset α) = {x, y, z} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  have hperm2 : ({z, x, y} : Finset α) = {x, y, z} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  refine triple_sum_B0_core B S T0 hxy hxz hyz ?_ ?_ ?_
  · intro h1 h2 h3 hx hy hz
    refine (W.mem_disjointBadLinkTriangles φ hv).mpr ⟨ht, ?_, hdisjS hx hy hz⟩
    exact W.bad_tri_of_link_edge φ ht hxy hyz hxz.symm
      ((W.mem_linkBadEdges φ).mp h1).2 (fun hb => h2 ((W.mem_linkBadEdges φ).mpr ⟨hyzL, hb⟩))
      (fun hb => h3 ((W.mem_linkBadEdges φ).mpr ⟨hzxL, hb⟩))
  · intro h1 h2 h3 hx hy hz
    refine (W.mem_disjointBadLinkTriangles φ hv).mpr ⟨ht, ?_, hdisjS hx hy hz⟩
    rw [← hperm1]
    exact W.bad_tri_of_link_edge φ (hperm1.symm ▸ ht) hyz hxz.symm hxy
      ((W.mem_linkBadEdges φ).mp h2).2 (fun hb => h3 ((W.mem_linkBadEdges φ).mpr ⟨hzxL, hb⟩))
      (fun hb => h1 ((W.mem_linkBadEdges φ).mpr ⟨hxyL, hb⟩))
  · intro h1 h2 h3 hx hy hz
    refine (W.mem_disjointBadLinkTriangles φ hv).mpr ⟨ht, ?_, hdisjS hx hy hz⟩
    rw [← hperm2]
    exact W.bad_tri_of_link_edge φ (hperm2.symm ▸ ht) hxz.symm hxy hyz
      ((W.mem_linkBadEdges φ).mp h3).2 (fun hb => h1 ((W.mem_linkBadEdges φ).mpr ⟨hxyL, hb⟩))
      (fun hb => h2 ((W.mem_linkBadEdges φ).mpr ⟨hyzL, hb⟩))

omit [Group Γ] in
/-- Double-counting rewrite for light-vertex wedges inside `L = W.link 1 {v} hv`. -/
private theorem light_vertex_wedge_sum_eq {k : ℕ} (L : WeightedPureComplex α k)
    (S : Finset α) (B : Finset (Finset α)) :
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) =
      3 * ∑ s ∈ L.complex.level 1, L.weight 1 s *
        (if s ⊆ S then (0 : ℝ) else ∑ e ∈ (L.complex.linkLevel s 2).filter
          (fun e => ∀ u ∈ e, s ∪ {u} ∈ B), L.condWeight 1 s 2 e) := by
  rw [mul_sum]
  calc
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)
        = ∑ s ∈ L.complex.level 1, ∑ t ∈ (L.complex.level 3).filter (fun t => s ⊆ t),
            L.weight 3 t * (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun t ht => ?_
          rw [mul_sum, ← L.complex.level_filter_subset_eq_powersetCard ht, sum_filter]
    _ = ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
            L.weight 3 (e ∪ s) * (if ¬ s ⊆ S ∧ ∀ u ∈ e, s ∪ {u} ∈ B then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun s hs => ?_
          rw [← sum_linkLevel_eq_superset L.complex hs (r := 1) (t := 2)
            (fun t => L.weight 3 t * (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0))]
          refine sum_congr rfl fun e he => ?_
          obtain ⟨_, hdisj, _, _⟩ := PureComplex.mem_linkLevel.mp he
          rw [union_sdiff_cancel_right hdisj]
    _ = ∑ s ∈ L.complex.level 1, 3 * (L.weight 1 s *
            (if s ⊆ S then (0 : ℝ) else ∑ e ∈ (L.complex.linkLevel s 2).filter
              (fun e => ∀ u ∈ e, s ∪ {u} ∈ B), L.condWeight 1 s 2 e)) := by
          refine sum_congr rfl fun s hs => ?_
          by_cases hsub : s ⊆ S
          · simp only [hsub, not_true_eq_false, false_and, ↓reduceIte, mul_zero, sum_const_zero]
          · simp only [hsub, not_false_eq_true, true_and, ↓reduceIte, sum_filter, mul_sum]
            refine sum_congr rfl fun e he => ?_
            have hwm := L.weight_mul_condWeight hs he
            have hch : ((1 + 2 : ℕ).choose 2 : ℝ) = 3 := by norm_num
            rw [hch] at hwm
            split_ifs with hall
            · linarith
            · simp only [mul_zero]

/-- Pointwise spectral edge-density bound for the link of a single light vertex `x ∈ X_v(1)`. -/
private theorem light_vertex_wedge_point_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {s : Finset α} (hs : s ∈ (W.link 1 {v} hv).complex.level 1) :
    (if s ⊆ W.heavyLinkVerts φ hv θ then (0 : ℝ) else
        ∑ e ∈ ((W.link 1 {v} hv).complex.linkLevel s 2).filter
          (fun e => ∀ u ∈ e, s ∪ {u} ∈ W.linkBadEdges φ v),
          (W.link 1 {v} hv).condWeight 1 s 2 e) ≤
      (θ + lam) * ∑ w ∈ (W.link 1 {v} hv).complex.linkLevel s 1,
        (W.link 1 {v} hv).condWeight 1 s 1 w *
          (if s ∪ w ∈ W.linkBadEdges φ v then (1 : ℝ) else 0) := by
  set L := W.link 1 {v} hv
  set B := W.linkBadEdges φ v
  set S := W.heavyLinkVerts φ hv θ
  obtain ⟨x, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
  by_cases hxS : ({x} : Finset α) ⊆ S
  · simp only [hxS, ↓reduceIte]
    rw [W.link_deg_eq_edgeDefect φ hv hs]
    exact mul_nonneg (add_nonneg hθ hW.1) (W.edgeDefect_nonneg φ _)
  · simp only [hxS, ↓reduceIte]
    have hx_lt : W.edgeDefect φ {v, x} < θ := by
      by_contra hge
      exact hxS (singleton_subset_iff.mpr ((W.mem_heavyLinkVerts φ hv).mpr
        ⟨L.complex.mem_verts_iff.mpr (PureComplex.mem_level.mp hs).1, not_lt.mp hge⟩))
    set Ls := L.link 1 {x} hs
    set N : Finset α := Ls.complex.verts.filter (fun u => {x, u} ∈ B)
    have hLs1 : ∀ w, Ls.weight 1 w = L.condWeight 1 {x} 1 w :=
      fun _ => L.link_weight_eq hs
    have hLs2 : ∀ e, Ls.weight 2 e = L.condWeight 1 {x} 2 e :=
      fun _ => L.link_weight_eq hs
    -- Identify the vertex mass of `N` in `Ls` with `W.edgeDefect φ {v, x}`.
    have hN_mass : ∑ u ∈ N, Ls.weight 1 {u} = W.edgeDefect φ {v, x} := by
      rw [← W.link_deg_eq_edgeDefect φ hv hs, sum_filter]
      refine (sum_congr rfl fun u _ => ?_).trans (Ls.complex.sum_verts_eq_sum_level_one
        (fun w => L.condWeight 1 {x} 1 w * (if {x} ∪ w ∈ B then (1 : ℝ) else 0)))
      rw [hLs1 {u}, singleton_union]
      by_cases h : ({x, u} : Finset α) ∈ B <;> simp [h]
    have hsub_eq : (L.complex.linkLevel {x} 2).filter (fun e => ∀ u ∈ e, {x} ∪ {u} ∈ B) =
        (Ls.complex.level 2).filter (fun e => e ⊆ N) := by
      ext e
      simp only [mem_filter, subset_iff]
      exact ⟨fun ⟨he, hu⟩ => ⟨he, fun u hue => mem_filter.mpr
        ⟨Ls.complex.mem_verts_iff.mpr (Ls.complex.down_closed (PureComplex.mem_level.mp he).1
          (singleton_subset_iff.mpr hue)), by simpa only [singleton_union] using hu u hue⟩⟩,
        fun ⟨he, hu⟩ => ⟨he, fun u hue => by
          simpa only [singleton_union] using (mem_filter.mp (hu hue)).2⟩⟩
    have he_le := Ls.weight_edges_within_le (by omega) ((hW.link hv).link hs) (S := N)
      (fun u hu => PureComplex.mem_level.mpr
        ⟨Ls.complex.mem_verts_iff.mp (mem_filter.mp hu).1, card_singleton u⟩)
    have hsum_eq : ∑ e ∈ (Ls.complex.level 2).filter (fun e => e ⊆ N), L.condWeight 1 {x} 2 e =
        ∑ e ∈ (Ls.complex.level 2).filter (fun e => e ⊆ N), Ls.weight 2 e :=
      sum_congr rfl fun _ _ => (hLs2 _).symm
    rw [hsub_eq, hsum_eq, W.link_deg_eq_edgeDefect φ hv hs]
    rw [hN_mass] at he_le
    set ρ := W.edgeDefect φ {v, x}
    have hρ0 : 0 ≤ ρ := W.edgeDefect_nonneg φ {v, x}
    calc
      ∑ e ∈ (Ls.complex.level 2).filter (fun e => e ⊆ N), Ls.weight 2 e
          ≤ ρ ^ 2 + lam * ρ * (1 - ρ) := he_le
      _ ≤ (θ + lam) * ρ := by nlinarith [hW.1]

/-- Term (ii) upper bound: light-vertex wedge sum `≤ 3 * (θ + λ) * μ_v`. -/
private theorem light_vertex_wedge_sum_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ t ∈ (W.link 1 {v} hv).complex.level 3, (W.link 1 {v} hv).weight 3 t *
        ∑ s ∈ t.powersetCard 1,
          (if ¬ s ⊆ W.heavyLinkVerts φ hv θ ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ W.linkBadEdges φ v
            then (1 : ℝ) else 0) ≤
      3 * (θ + lam) * W.vertexStarDefect φ v := by
  set L := W.link 1 {v} hv
  set B := W.linkBadEdges φ v
  set S := W.heavyLinkVerts φ hv θ
  have hwt2 : ∀ e, L.weight 2 e = W.condWeight 1 {v} 2 e := fun _ => W.link_weight_eq hv
  rw [light_vertex_wedge_sum_eq L S B]
  have hsum := sum_le_sum fun s (hs : s ∈ L.complex.level 1) =>
    mul_le_mul_of_nonneg_left (W.light_vertex_wedge_point_le hd hW φ hv hθ hs)
      (L.weight_nonneg 1 s)
  have hRHS : ∑ s ∈ L.complex.level 1, L.weight 1 s *
        ((θ + lam) * ∑ w ∈ L.complex.linkLevel s 1,
          L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0)) =
      (θ + lam) * W.vertexStarDefect φ v := by
    have hm : ∑ s ∈ L.complex.level 1, L.weight 1 s * ∑ w ∈ L.complex.linkLevel s 1,
          L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0) =
        W.vertexStarDefect φ v := by
      rw [L.sum_chain_rule_union (r := 1) (t := 1) (fun e => if e ∈ B then (1 : ℝ) else 0)]
      unfold vertexStarDefect
      refine sum_congr rfl fun e he => ?_
      rw [hwt2 e]
      simp only [B, W.mem_linkBadEdges φ, he, true_and]
    rw [← hm, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  linarith [hsum.trans_eq hRHS]

omit [Group Γ] in
/-- Double-counting the sum of edge-indicators over triangles in `L = W.link 1 {v} hv`. -/
private theorem sum_powersetCard_two_mem_eq {k : ℕ} (L : WeightedPureComplex α k) (hk : 3 ≤ k)
    {E : Finset (Finset α)} (hE : E ⊆ L.complex.level 2) :
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ E then (1 : ℝ) else 0) =
      3 * ∑ e ∈ E, L.weight 2 e := by
  calc
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ E then (1 : ℝ) else 0)
        = ∑ t ∈ L.complex.level 3, ∑ e ∈ E, if e ⊆ t then L.weight 3 t else 0 := by
          refine sum_congr rfl fun t _ => ?_
          have hsub : (t.powersetCard 2).filter (fun e => e ∈ E) = E.filter (fun e => e ⊆ t) := by
            ext e
            simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨het, _⟩, he⟩ => ⟨he, het⟩,
              fun ⟨he, het⟩ => ⟨⟨het, (PureComplex.mem_level.mp (hE he)).2⟩, he⟩⟩
          rw [← sum_filter, ← sum_filter, hsub, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
    _ = 3 * ∑ e ∈ E, L.weight 2 e := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun e he => ?_
          rw [← sum_filter]
          have hchoose : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
          simpa only [hchoose] using L.sum_weight_superset (r := 2) (m := 3) (by omega) hk (hE he)

/-- **Step 3 (`T₀` lower bound):** triangle-sum inequality integrating `triangle_sum_B0_le`. -/
protected theorem light_vertex_T0_lower (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v ≤ cosysAlpha) :
    3 * (∑ e ∈ W.linkBadEdgesOfCard φ hv θ 0, (W.link 1 {v} hv).weight 2 e) -
      6 * (θ + lam) * W.vertexStarDefect φ v -
      3 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * W.vertexStarDefect φ v ≤
      ∑ t ∈ W.disjointBadLinkTriangles φ hv θ, (W.link 1 {v} hv).weight 3 t := by
  set L := W.link 1 {v} hv
  set S := W.heavyLinkVerts φ hv θ
  set B := W.linkBadEdges φ v
  set B0 := W.linkBadEdgesOfCard φ hv θ 0
  set T0 := W.disjointBadLinkTriangles φ hv θ
  set SA := S.image (fun u => ({u} : Finset α))
  set μ := W.vertexStarDefect φ v
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hSA_sub : SA ⊆ L.complex.level 1 := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact W.heavyLinkVerts_mem_level_one φ hv θ hu
  have hB0_sub : B0 ⊆ L.complex.level 2 := fun e he =>
    W.linkBadEdges_subset φ v ((W.mem_linkBadEdgesOfCard φ hv).mp he).1
  -- Phase 1: mass bounds for `SA` and `B0`, and swap-walk bound on cross-term `(B0, SA)`.
  have hS_mass : ∑ s ∈ SA, L.weight 1 s ≤ μ / θ :=
    W.sum_weight_image_heavyLinkVerts_le φ hv hθ
  have hB0_le : ∑ e ∈ B0, L.weight 2 e ≤ μ :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => L.weight_nonneg 2 e).trans_eq
      (W.sum_weight_linkBadEdges_eq φ hv)
  have hLHS : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B0 then (1 : ℝ) else 0) =
      3 * ∑ e ∈ B0, L.weight 2 e :=
    sum_powersetCard_two_mem_eq L (by omega) hB0_sub
  have hcr3 : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B0 ∧ t \ e ∈ SA then (1 : ℝ) else 0) ≤
      3 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * μ := by
    rw [← three_mul_wdot_swapWalk_one_two L SA B0]
    have hcr := L.swapWalk_one_s_indicator_le (s := 2) (by omega) (by omega) (hW.link hv)
      hSA_sub hB0_sub hS_mass hB0_le
    have hmul_le : μ / θ * μ ≤ cosysAlpha / θ * μ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight hθ.le) hμ0
    have hre : Real.sqrt 2 * lam * (μ / Real.sqrt θ) = (Real.sqrt 2 * lam / Real.sqrt θ) * μ := by
      ring
    rw [Nat.cast_ofNat, WeightedPureComplex.sqrt_div_mul_self hμ0, hre] at hcr
    linarith [hcr, hmul_le]
  -- Phase 2: integrate `triangle_sum_B0_le` over `t ∈ L.complex.level 3` and combine bounds.
  have hT0_eq : ∑ t ∈ L.complex.level 3, L.weight 3 t * (if t ∈ T0 then (1 : ℝ) else 0) =
      ∑ t ∈ T0, L.weight 3 t := by
    have hT0_sub : T0 ⊆ L.complex.level 3 := fun t ht =>
      ((W.mem_disjointBadLinkTriangles φ hv).mp ht).1
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT0_sub]
  have hpt := sum_le_sum fun t (ht : t ∈ L.complex.level 3) =>
    mul_le_mul_of_nonneg_left (W.triangle_sum_B0_le φ hv θ ht) (L.weight_nonneg 3 t)
  simp only [mul_add, sum_add_distrib] at hpt
  rw [hLHS, hT0_eq] at hpt
  have hw2 : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        (2 * ∑ s ∈ t.powersetCard 1,
          (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)) ≤
      6 * (θ + lam) * μ := by
    have hmul := mul_le_mul_of_nonneg_left (W.light_vertex_wedge_sum_le hd hW φ hv hθ.le)
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_sum] at hmul
    have hswap : ∑ t ∈ L.complex.level 3, L.weight 3 t *
          (2 * ∑ s ∈ t.powersetCard 1,
            (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)) =
        ∑ t ∈ L.complex.level 3, 2 * (L.weight 3 t * ∑ s ∈ t.powersetCard 1,
          (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)) :=
      sum_congr rfl fun _ _ => by ring
    linarith [hswap, hmul]
  linarith [hpt, hcr3, hw2]

end DisjointTriangleCounting

end WeightedPureComplex

end Cslib.HighDimExpander
