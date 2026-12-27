/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.GreedyBianchi
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.LinkCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Light-vertex amplification and local-to-global non-abelian 1-cosystolic expansion

Completes Step 3 (`T₁` heavy-corner bad triangle lower bound and `light_vertex_amplification`)
and Step 4 (heavy-vertex mass suppression via local coboundary expansion and swap-walk mixing)
to establish the full small-defect non-abelian local-to-global `1`-cosystolic and `1`-coboundary
expansion theorems on two-sided local spectral expanders.

## Main definitions

* `Cslib.HighDimExpander.WeightedPureComplex.HasCosystolicExpansion`: global `1`-cocycle
  expansion predicate (`∀ φ, ∃ ψ, ψ.IsCocycle ∧ β * cochainDist φ ψ ≤ defectWeight φ`).

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.light_vertex_amplification`: `ν_v ≥ (11/10) μ_v` for
  every light vertex (`μ_v < cosysAlpha`).
* `Cslib.HighDimExpander.WeightedPureComplex.exists_cocycle_close_of_local_coboundary_expansion`:
  the small-defect non-abelian local-to-global `1`-cosystolic expansion theorem.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_le_of_h1_trivial`: small-defect
  specialization to `1`-coboundary expansion when `Z¹(X; Γ) = B¹(X; Γ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.hasCosystolicExpansion_of_local_coboundary_expansion`:
  unconditional full-range `1`-cosystolic expansion for arbitrary group `Γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.hasCoboundaryExpansion_of_h1_trivial`: unconditional
  full-range `1`-coboundary expansion for arbitrary group `Γ` when `Z¹(X; Γ) = B¹(X; Γ)`.

## Scope

Two differences from the broader cosystolic-expansion literature should be noted explicitly:

1. **Cocycle expansion vs. large cosystoles:** `HasCosystolicExpansion` formalizes the cocycle
   expansion inequality `dist(φ, Z¹) ≤ β⁻¹ wt(δφ)` (matching [DiksteinDinur2024], Section 2.1).
   It does **not** include the large-cosystole lower bound
   `min_{z ∈ Z¹ \ B¹} dist(z, B¹) ≥ μ` studied in [EvraKaufman2016] and [KaufmanMass2022].
2. **Independent two-sided `k = 1` proof:** The theorems here give a self-contained two-sided
   `k = 1` proof with explicit conservative constants (`λ ≤ min(10⁻¹¹, β₀ √α / (80 √3))`,
   `C₀ = 16 × 10⁷ / 3`), rather than the stronger one-sided all-`k` bound
   `h¹ ≥ β₀ β₁ / 24 - eλ` of [DiksteinDinur2024] (Thm. 1.2, Thm. 3.1, Rem. 3.12).

## Implementation notes

`LinkCounting` is imported privately because all link-counting sets and intermediate `T₀`/`S_{1,s}`
bounds are internal proof machinery; only `GreedyBianchi` is re-exported publicly alongside the
final amplification and local-to-global theorems. The Step 4 vertex-level defect helpers
(`faceStarDefect`, `faceLinkDefect`, `heavyVertexFaces`) keep the heavy-vertex suppression
statements free of inline `let` bindings.

## References

* [DiksteinDinur2024]: Y. Dikstein and I. Dinur, *Coboundary and cosystolic expansion without
  dependence on dimension or degree* (arXiv:2304.01608v3), Section 2.1, Thm. 1.2, Thm. 3.1,
  and Rem. 3.12.
* [EvraKaufman2016]: S. Evra and T. Kaufman, *Bounded Degree Cosystolic Expanders of Every
  Dimension* (arXiv:1510.00839v3), classical cosystolic expansion with large cosystoles.
* [KaufmanMass2022]: T. Kaufman and D. Mass, *Unique-Neighbor-Like Expansion and
  Group-Independent Cosystolic Expansion* (arXiv:2211.09482v1), group-independent non-abelian
  cosystolic expansion with large cosystoles.
-/

public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ} {Γ : Type*} [Group Γ]

section Step3LightVertex

open Classical in
/-- Bad link triangles `T₁` in `X_v(3)` meeting `heavyLinkVerts φ hv θ` in exactly one vertex. -/
private noncomputable def singleHeavyBadLinkTriangles (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (θ : ℝ) : Finset (Finset α) :=
  (W.complex.linkLevel {v} 3).filter
    (fun t => t ∈ φ.badTriangles ∧ (t ∩ W.heavyLinkVerts φ hv θ).card = 1)

private theorem mem_singleHeavyBadLinkTriangles (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} {t : Finset α} :
    t ∈ W.singleHeavyBadLinkTriangles φ hv θ ↔
      t ∈ W.complex.linkLevel {v} 3 ∧ t ∈ φ.badTriangles ∧
        (t ∩ W.heavyLinkVerts φ hv θ).card = 1 := by
  unfold singleHeavyBadLinkTriangles
  exact mem_filter

omit [Group Γ] in
/-- Evaluating a weighted inner product against a left indicator `1_A` restricts the sum to `A`. -/
private theorem wdot_indicator_left {k : ℕ} (L : WeightedPureComplex α k) {r : ℕ}
    {A : Finset (Finset α)} (hA : A ⊆ L.complex.level r) (g : Finset α → ℝ) :
    wdot (L.complex.level r) (L.weight r) (fun s => if s ∈ A then 1 else 0) g =
      ∑ s ∈ A, L.weight r s * g s := by
  unfold wdot
  calc
    ∑ s ∈ L.complex.level r, L.weight r s * ((if s ∈ A then (1 : ℝ) else 0) * g s)
        = ∑ s ∈ L.complex.level r, if s ∈ A then L.weight r s * g s else 0 := by
          refine sum_congr rfl fun s _ => ?_
          by_cases h : s ∈ A <;> simp only [h, ↓reduceIte, one_mul, zero_mul, mul_zero]
    _ = ∑ s ∈ A, L.weight r s * g s := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA]

omit [Group Γ] in
/-- An edge `e ∈ L.complex.level 2` intersects any vertex set `S` in `0`, `1`, or `2` elements. -/
private theorem card_inter_eq_zero_or_one_or_two {k : ℕ} {L : WeightedPureComplex α k}
    {e S : Finset α} (he : e ∈ L.complex.level 2) :
    (e ∩ S).card = 0 ∨ (e ∩ S).card = 1 ∨ (e ∩ S).card = 2 := by
  have hc : (e ∩ S).card ≤ 2 :=
    (card_le_card inter_subset_left).trans_eq (PureComplex.mem_level.mp he).2
  omega

omit [Group Γ] in
/-- Partition sum for `B = B⁰ ⊔ B¹ ⊔ B²` indexed by `|e ∩ S|`. -/
private theorem bad_edge_partition_sum {k : ℕ} (L : WeightedPureComplex α k)
    (B : Finset (Finset α)) (hBL : B ⊆ L.complex.level 2) (S : Finset α) :
    (∑ e ∈ B.filter (fun e => (e ∩ S).card = 0), L.weight 2 e) +
      (∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e) +
      (∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e) =
      ∑ e ∈ B, L.weight 2 e := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rcases card_inter_eq_zero_or_one_or_two (hBL he) (S := S) with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

omit [Group Γ] in
/-- Link degree sum over heavy subset `S`: `∑_{u ∈ S} L.weight 1 {u} * deg_B(u) = (1/2) a₁ + a₂`. -/
private theorem heavy_deg_sum_eq {k : ℕ} (L : WeightedPureComplex α k)
    (B : Finset (Finset α)) (hBL : B ⊆ L.complex.level 2) (S : Finset α)
    (hS : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1) :
    ∑ u ∈ S, L.weight 1 {u} * ∑ w ∈ L.complex.linkLevel {u} 1,
        L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e) +
        (∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e) := by
  -- Express each vertex contribution as `(1/2)` times the weight of incident edges in `B`.
  have h1 : ∑ u ∈ S, L.weight 1 {u} * ∑ w ∈ L.complex.linkLevel {u} 1,
        L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ u ∈ S, ∑ e ∈ B, if u ∈ e then L.weight 2 e else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have huL := hS u hu
    rw [mul_sum]
    calc
      ∑ w ∈ L.complex.linkLevel {u} 1,
          L.weight 1 {u} * (L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0))
          = (1 / 2 : ℝ) * ∑ w ∈ L.complex.linkLevel {u} 1,
              if w ∪ {u} ∈ B then L.weight 2 (w ∪ {u}) else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun w hw => ?_
            have hwm := L.weight_mul_condWeight huL hw
            have hch : ((1 + 1 : ℕ).choose 1 : ℝ) = 2 := by norm_num
            rw [hch] at hwm
            rw [union_comm {u} w]
            by_cases hb : w ∪ {u} ∈ B
            · simp only [hb, ↓reduceIte, mul_one]
              linarith
            · simp only [hb, ↓reduceIte, mul_zero]
      _ = (1 / 2 : ℝ) * ∑ e ∈ (L.complex.level 2).filter (fun e => ({u} : Finset α) ⊆ e),
            if e ∈ B then L.weight 2 e else 0 := by
            congr 1
            exact sum_linkLevel_eq_superset L.complex huL (r := 1) (t := 1)
              (fun e => if e ∈ B then L.weight 2 e else 0)
      _ = (1 / 2 : ℝ) * ∑ e ∈ B, if u ∈ e then L.weight 2 e else 0 := by
            congr 1
            rw [← sum_filter, ← sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext e
            simp only [mem_filter, singleton_subset_iff]
            exact ⟨fun ⟨⟨_, hue⟩, heB⟩ => ⟨heB, hue⟩, fun ⟨heB, hue⟩ => ⟨⟨hBL heB, hue⟩, heB⟩⟩
  rw [h1, sum_comm]
  -- Swap the order of summation to count endpoints `|e ∩ S|` of each edge `e ∈ B`.
  have h2 : ∑ e ∈ B, ∑ u ∈ S, (if u ∈ e then L.weight 2 e else 0) =
      ∑ e ∈ B, L.weight 2 e * ((e ∩ S).card : ℝ) := by
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter, inter_comm]
  rw [h2, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rcases card_inter_eq_zero_or_one_or_two (hBL he) (S := S) with h0 | h1' | h2'
  · simp [h0]
  · simp [h1']
  · simp only [h2', Nat.cast_ofNat, ↓reduceIte]
    have hne : (2 : ℕ) ≠ 1 := by omega
    simp only [hne, ↓reduceIte, mul_zero, zero_add]
    ring

/-- Numerical error certificate for Step 3: with `θ = 1/200`, `α = 1/(4×10⁷)`,
and `λ ≤ 10⁻¹¹`, the accumulated error `ε₀ ≤ 1/10`, so `6/5 - ε₀ ≥ 11/10`. -/
private theorem light_vertex_eps_le {lam : ℝ} (h1 : lam ≤ 1 / 100000000000) :
    (36 / 5 : ℝ) * lam + 6 * (1 / 200) + 6 * cosysAlpha / (1 / 200) +
      6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200) +
      9 * cosysAlpha / (1 / 200) ^ 2 + 9 * lam / (1 / 200) ≤ 1 / 10 := by
  have hrt : Real.sqrt 2 / Real.sqrt (1 / 200 : ℝ) = 20 := by
    have hdiv : (2 : ℝ) / (1 / 200) = 20 ^ 2 := by norm_num
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hdiv, Real.sqrt_sq (by norm_num)]
  have h6 : 6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200 : ℝ) = 120 * lam := by
    calc
      6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200 : ℝ)
          = 6 * (Real.sqrt 2 / Real.sqrt (1 / 200 : ℝ)) * lam := by ring
      _ = 6 * 20 * lam := by rw [hrt]
      _ = 120 * lam := by ring
  unfold cosysAlpha
  rw [h6]
  linarith

omit [Group Γ] in
/-- Triangle count with `|t ∩ S| ≥ 2` is bounded by `3 * Pr[e ⊆ S]`. -/
private theorem prob_two_in_S_le_three_edges {k : ℕ} (L : WeightedPureComplex α k)
    (hk : 3 ≤ k) (S : Finset α) :
    ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t ≤
      3 * ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e := by
  have h1 : ∀ t ∈ L.complex.level 3, (if 2 ≤ (t ∩ S).card then (1 : ℝ) else 0) ≤
      ((t.powersetCard 2).filter (fun e => e ⊆ S)).card := fun t _ => by
    split_ifs with h
    · obtain ⟨e, heS, hec⟩ := exists_subset_card_eq h
      have hm : e ∈ (t.powersetCard 2).filter (fun e => e ⊆ S) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heS.trans inter_subset_left, hec⟩,
          heS.trans inter_subset_right⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨e, hm⟩ : 1 ≤ _)
    · exact Nat.cast_nonneg _
  calc
    ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t
        = ∑ t ∈ L.complex.level 3, L.weight 3 t * (if 2 ≤ (t ∩ S).card then 1 else 0) := by
          rw [sum_filter]
          refine sum_congr rfl fun t _ => ?_
          split_ifs <;> simp
    _ ≤ ∑ t ∈ L.complex.level 3, L.weight 3 t *
          (((t.powersetCard 2).filter (fun e => e ⊆ S)).card : ℝ) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h1 t ht) (L.weight_nonneg 3 t)
    _ = ∑ t ∈ L.complex.level 3, ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S),
          if e ⊆ t then L.weight 3 t else 0 := by
        refine sum_congr rfl fun t ht => ?_
        have hsub : (t.powersetCard 2).filter (fun e => e ⊆ S) =
            ((L.complex.level 2).filter (fun e => e ⊆ S)).filter (fun e => e ⊆ t) := by
          ext e
          simp only [mem_filter, mem_powersetCard, PureComplex.mem_level]
          exact ⟨fun ⟨⟨het, hc⟩, heS⟩ => ⟨⟨⟨L.complex.down_closed
            (PureComplex.mem_level.mp ht).1 het, hc⟩, heS⟩, het⟩,
            fun ⟨⟨⟨_, hc⟩, heS⟩, het⟩ => ⟨⟨het, hc⟩, heS⟩⟩
        rw [hsub, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = 3 * ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun e he => ?_
        rw [← sum_filter]
        have hsup := L.sum_weight_superset (r := 2) (m := 3) (by omega) hk (mem_filter.mp he).1
        have hchoose : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
        simpa only [hchoose] using hsup

/-- Cross-term swap-walk bound `∑_{u ∈ S} w(u) Pr_f[{v} ∪ f bad]` inside `L = W.link 1 {v} hv`. -/
private theorem light_vertex_T1_cross_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    ∑ u ∈ W.heavyLinkVerts φ hv θ, (W.link 1 {v} hv).weight 1 {u} *
        ∑ f ∈ W.complex.linkLevel {v, u} 2,
          W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≤
      (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * W.vertexStarDefect φ v := by
  set L := W.link 1 {v} hv
  set S := W.heavyLinkVerts φ hv θ
  set B := W.linkBadEdges φ v
  set SA := S.image (fun u => ({u} : Finset α))
  set μ := W.vertexStarDefect φ v
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 :=
    fun u hu => W.heavyLinkVerts_mem_level_one φ hv θ hu
  have hSA_sub : SA ⊆ L.complex.level 1 := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact hS_lvl u hu
  have hS_mass : ∑ s ∈ SA, L.weight 1 s ≤ μ / θ :=
    W.sum_weight_image_heavyLinkVerts_le φ hv hθ
  have hB_wt : ∑ e ∈ B, L.weight 2 e = μ := W.sum_weight_linkBadEdges_eq φ hv
  -- Identify the cross sum with the `S_{1,2}` inner product `⟨1_SA, S_{1,2} 1_B⟩`.
  have hrel : ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) =
      wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) := by
    rw [L.wdot_indicator_left hSA_sub]
    refine sum_bij (fun u _ => {u}) (fun u hu => mem_image.mpr ⟨u, hu, rfl⟩)
      (fun _ _ _ _ h => singleton_injective h)
      (fun s hs => by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
        exact ⟨u, hu, rfl⟩) fun u hu => ?_
    have huL := hS_lvl u hu
    have hLk : L.complex.linkLevel {u} 2 = W.complex.linkLevel {v, u} 2 :=
      W.link_singleton_linkLevel_eq hv huL 2
    unfold swapWalk
    rw [hLk]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    have hfB : f ∈ W.complex.linkLevel {v} 2 := L.complex.linkLevel_subset_level {u} 2 (hLk ▸ hf)
    rw [W.link_singleton_condWeight_eq hv huL f]
    by_cases hb : {v} ∪ f ∈ φ.badTriangles <;>
      simp only [B, W.mem_linkBadEdges φ, hfB, true_and, hb, ↓reduceIte]
  have hem := L.swapWalk_one_s_indicator_le (s := 2) (by omega) (by omega) (hW.link hv)
    hSA_sub (W.linkBadEdges_subset φ v) hS_mass hB_wt.le
  have h1 : μ / θ * μ ≤ cosysAlpha / θ * μ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight.le hθ.le) hμ0
  have hre : Real.sqrt 2 * lam * (μ / Real.sqrt θ) = (Real.sqrt 2 * lam / Real.sqrt θ) * μ := by
    ring
  rw [hrel]
  rw [Nat.cast_ofNat, WeightedPureComplex.sqrt_div_mul_self hμ0, hre] at hem
  linarith [hem, h1]

/-- Double-counting identity for triangles containing a vertex `u ∈ S`. -/
private theorem light_vertex_T1_double_count (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (S : Finset α) (hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) :
    3 * ∑ u ∈ S, (W.link 1 {v} hv).weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) =
      ∑ t ∈ (W.link 1 {v} hv).complex.level 3, (W.link 1 {v} hv).weight 3 t *
        (if t ∈ φ.badTriangles then ((t ∩ S).card : ℝ) else 0) := by
  set L := W.link 1 {v} hv
  have hm : ∀ u ∈ S, 3 * (L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) =
      ∑ t ∈ (L.complex.level 3).filter (fun t => u ∈ t),
        if t ∈ φ.badTriangles then L.weight 3 t else 0 := fun u hu => by
    have huL := hS_lvl u hu
    have hfilt : (L.complex.level 3).filter (fun t => u ∈ t) =
        (L.complex.level 3).filter (fun t => ({u} : Finset α) ⊆ t) := by
      ext t
      simp only [mem_filter, singleton_subset_iff]
    rw [← W.link_singleton_linkLevel_eq hv huL 2, mul_sum, mul_sum, hfilt,
      ← sum_linkLevel_eq_superset L.complex huL (r := 1) (t := 2)
        (fun t => if t ∈ φ.badTriangles then L.weight 3 t else 0)]
    refine sum_congr rfl fun f hf => ?_
    have hwm := L.weight_mul_condWeight huL hf
    have hch : ((1 + 2 : ℕ).choose 2 : ℝ) = 3 := by norm_num
    rw [hch] at hwm
    rw [← W.link_singleton_condWeight_eq hv huL f, union_comm f {u}]
    by_cases hb : {u} ∪ f ∈ φ.badTriangles
    · simp only [hb, ↓reduceIte, mul_one]
      rw [← union_comm f {u}]
      linarith [hwm]
    · simp only [hb, ↓reduceIte, mul_zero]
  rw [mul_sum, sum_congr rfl hm]
  have hsw : ∑ u ∈ S, ∑ t ∈ (L.complex.level 3).filter (fun t => u ∈ t),
        (if t ∈ φ.badTriangles then L.weight 3 t else 0) =
      ∑ t ∈ L.complex.level 3, ∑ u ∈ S,
        if u ∈ t then (if t ∈ φ.badTriangles then L.weight 3 t else 0) else 0 :=
    (sum_congr rfl fun _ _ => sum_filter _ _).trans sum_comm
  rw [hsw]
  refine sum_congr rfl fun t _ => ?_
  by_cases hb : t ∈ φ.badTriangles
  · simp only [hb, ↓reduceIte]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter, inter_comm]
  · simp only [hb, ↓reduceIte, ite_self, sum_const_zero, mul_zero]

/-- Heavy-vertex edge density bound inside `W.link 1 {v} hv`. -/
private theorem light_vertex_S_edges_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    ∑ e ∈ ((W.link 1 {v} hv).complex.level 2).filter (fun e => e ⊆ W.heavyLinkVerts φ hv θ),
        (W.link 1 {v} hv).weight 2 e ≤
      (cosysAlpha / θ ^ 2 + lam / θ) * W.vertexStarDefect φ v := by
  set L := W.link 1 {v} hv
  set S := W.heavyLinkVerts φ hv θ
  set μ := W.vertexStarDefect φ v
  set p := ∑ u ∈ S, L.weight 1 {u}
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 :=
    fun u hu => W.heavyLinkVerts_mem_level_one φ hv θ hu
  have hp0 : 0 ≤ p := sum_nonneg fun u _ => L.weight_nonneg 1 {u}
  have hp1 : p ≤ μ / θ := W.markov_heavy_link_verts φ hv hθ
  have hwe := L.weight_edges_within_le (by omega) (hW.link hv) hS_lvl
  have hsq : (μ / θ) ^ 2 ≤ (cosysAlpha / θ ^ 2) * μ :=
    (show (μ / θ) ^ 2 = (μ / θ ^ 2) * μ by ring) ▸
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight.le (sq_nonneg θ))
        (W.vertexStarDefect_nonneg φ v)
  have hs : p ^ 2 ≤ (μ / θ) ^ 2 :=
    pow_le_pow_left₀ hp0 hp1 2
  have hlam_p : lam * p ≤ (lam / θ) * μ :=
    (show lam * (μ / θ) = (lam / θ) * μ by ring) ▸ mul_le_mul_of_nonneg_left hp1 hW.1
  have hwe' : ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e ≤
      p ^ 2 + lam * p := by
    have hnn : 0 ≤ lam * p ^ 2 := mul_nonneg hW.1 (sq_nonneg p)
    change _ ≤ p ^ 2 + lam * p * (1 - p) at hwe
    linarith
  calc
    ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e
        ≤ p ^ 2 + lam * p := hwe'
    _ ≤ (μ / θ) ^ 2 + (lam / θ) * μ := add_le_add hs hlam_p
    _ ≤ (cosysAlpha / θ ^ 2) * μ + (lam / θ) * μ := add_le_add hsq le_rfl
    _ = (cosysAlpha / θ ^ 2 + lam / θ) * μ := by ring

/-- **Step 3 (`T₁` lower bound):** integrates Bianchi's inequality over `u ∈ S_v`. -/
private theorem light_vertex_T1_lower (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam1 : lam ≤ 1)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    (6 / 5 : ℝ) * (1 - lam) *
        (∑ e ∈ W.linkBadEdgesOfCard φ hv (1 / 200) 1, (W.link 1 {v} hv).weight 2 e) +
      (12 / 5 : ℝ) * (1 - lam) *
        (∑ e ∈ W.linkBadEdgesOfCard φ hv (1 / 200) 2, (W.link 1 {v} hv).weight 2 e) -
      3 * (cosysAlpha / (1 / 200) + Real.sqrt 2 * lam / Real.sqrt (1 / 200)) *
        W.vertexStarDefect φ v -
      9 * (cosysAlpha / (1 / 200) ^ 2 + lam / (1 / 200)) * W.vertexStarDefect φ v ≤
      ∑ t ∈ W.singleHeavyBadLinkTriangles φ hv (1 / 200), (W.link 1 {v} hv).weight 3 t := by
  set L := W.link 1 {v} hv
  set θ : ℝ := 1 / 200
  set S := W.heavyLinkVerts φ hv θ
  set B := W.linkBadEdges φ v
  set a1 := ∑ e ∈ W.linkBadEdgesOfCard φ hv θ 1, L.weight 2 e
  set a2 := ∑ e ∈ W.linkBadEdgesOfCard φ hv θ 2, L.weight 2 e
  set T1 := W.singleHeavyBadLinkTriangles φ hv θ
  have hθ : (0 : ℝ) < θ := by norm_num [θ]
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 :=
    fun u hu => W.heavyLinkVerts_mem_level_one φ hv θ hu
  have hcross := W.light_vertex_T1_cross_le hd hW φ hv hθ hlight
  -- Phase 1: integrate `bianchi_edge_link_bound` across all heavy link vertices `u ∈ S`.
  have hbi : ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) +
      ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≥
      (4 / 5 : ℝ) * (1 - lam) * ((1 / 2 : ℝ) * a1 + a2) := by
    have hdeg_s : ∑ u ∈ S, L.weight 1 {u} * W.edgeDefect φ {v, u} = (1 / 2 : ℝ) * a1 + a2 := by
      have hpart := L.heavy_deg_sum_eq B (W.linkBadEdges_subset φ v) S hS_lvl
      simp only [a1, a2, W.linkBadEdgesOfCard_eq φ hv]
      exact (sum_congr rfl fun u hu => by
        rw [W.link_deg_eq_edgeDefect φ hv (hS_lvl u hu)]).symm.trans hpart
    rw [ge_iff_le, ← hdeg_s, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have he_vu : ({v, u} : Finset α) ∈ W.complex.level 2 :=
      (singleton_union v {u}) ▸ W.complex.union_mem_level_of_mem_linkLevel hv (hS_lvl u hu)
    rw [← mul_add, ← mul_assoc, mul_comm ((4 / 5 : ℝ) * (1 - lam)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (W.bianchi_edge_link_bound hd hW hlam1 hmin he_vu)
      (L.weight_nonneg 1 {u})
  -- Phase 2: separate `|t ∩ S| = 1` triangles (`T₁`) from `|t ∩ S| ≥ 2` triangles.
  have hup : 3 * ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≤
      (∑ t ∈ T1, L.weight 3 t) +
        3 * ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t := by
    classical
    have hT1_filt : ∑ t ∈ T1, L.weight 3 t = ∑ t ∈ L.complex.level 3,
        if t ∈ φ.badTriangles ∧ (t ∩ S).card = 1 then L.weight 3 t else 0 := sum_filter _ _
    rw [W.light_vertex_T1_double_count φ hv S hS_lvl, mul_sum,
      sum_filter (s := L.complex.level 3) (p := fun t => 2 ≤ (t ∩ S).card),
      hT1_filt, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hc : (t ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans_eq
      (PureComplex.mem_level.mp ht).2
    have hwn := L.weight_nonneg 3 t
    by_cases hb : t ∈ φ.badTriangles
    · by_cases h1 : (t ∩ S).card = 1
      · simp [L, hb, h1]
      · by_cases h2 : 2 ≤ (t ∩ S).card
        · have hcr : ((t ∩ S).card : ℝ) ≤ 3 :=
            (Nat.cast_le (α := ℝ)).mpr hc |>.trans_eq Nat.cast_ofNat
          simp only [hb, h1, h2, and_false, ↓reduceIte, zero_add]
          nlinarith
        · have h0 : (t ∩ S).card = 0 := by omega
          simp [hb, h0]
    · simp only [hb, false_and, ↓reduceIte, zero_add, mul_zero]
      split_ifs <;> linarith
  have hp2 := (prob_two_in_S_le_three_edges L (by omega) S).trans
    (mul_le_mul_of_nonneg_left (W.light_vertex_S_edges_le hd hW φ hv hθ hlight) (by norm_num))
  linarith [hbi, hcross, hup, hp2]

/-- **Step 3 (Light-vertex amplification):** for any light vertex `v` (`μ_v < cosysAlpha`) in a
locally minimal `φ` on a two-sided `λ`-HDX with `d ≥ 4` and `λ ≤ 10⁻¹¹`, `ν_v ≥ (11/10) μ_v`. -/
theorem light_vertex_amplification (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1 / 100000000000)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    (11 / 10 : ℝ) * W.vertexStarDefect φ v ≤ W.vertexLinkDefect φ v := by
  set L := W.link 1 {v} hv
  set θ : ℝ := 1 / 200
  set μ := W.vertexStarDefect φ v
  set S := W.heavyLinkVerts φ hv θ
  set B := W.linkBadEdges φ v
  set T0 := W.disjointBadLinkTriangles φ hv θ
  set T1 := W.singleHeavyBadLinkTriangles φ hv θ
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hB_eq : ∑ e ∈ B, L.weight 2 e = μ := W.sum_weight_linkBadEdges_eq φ hv
  have hT0 := W.light_vertex_T0_lower hd hW φ hv (by norm_num : (0 : ℝ) < θ) hlight.le
  have hT1 := W.light_vertex_T1_lower hd hW (by linarith : lam ≤ 1) hmin hv hlight
  -- Phase 1: `T₀` and `T₁` are disjoint subsets of bad triangles in `L`, so `w(T₀) + w(T₁) ≤ ν_v`.
  have hdisj : Disjoint T0 T1 := disjoint_left.mpr fun t h0 h1 => by
    obtain ⟨_, _, hd0⟩ := (W.mem_disjointBadLinkTriangles φ hv).mp h0
    obtain ⟨_, _, hc1⟩ := (W.mem_singleHeavyBadLinkTriangles φ hv).mp h1
    rw [disjoint_iff_inter_eq_empty.mp hd0, card_empty] at hc1
    omega
  have hν_ge : (∑ t ∈ T0, L.weight 3 t) + (∑ t ∈ T1, L.weight 3 t) ≤ W.vertexLinkDefect φ v := by
    classical
    rw [← sum_union hdisj]
    have hsub : T0 ∪ T1 ⊆ (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles) := by
      intro t ht
      rcases mem_union.mp ht with h0 | h1
      · obtain ⟨htL, htB, _⟩ := (W.mem_disjointBadLinkTriangles φ hv).mp h0
        exact mem_filter.mpr ⟨htL, htB⟩
      · obtain ⟨htL, htB, _⟩ := (W.mem_singleHeavyBadLinkTriangles φ hv).mp h1
        exact mem_filter.mpr ⟨htL, htB⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => L.weight_nonneg 3 _).trans_eq ?_
    rw [sum_filter]
    unfold vertexLinkDefect
    refine sum_congr rfl fun t _ => ?_
    rw [W.link_weight_eq hv]
    split_ifs <;> simp
  -- Phase 2: sum the `T₀` and `T₁` lower bounds over the partition `μ = a₀ + a₁ + a₂`.
  set a0 := ∑ e ∈ W.linkBadEdgesOfCard φ hv θ 0, L.weight 2 e
  set a1 := ∑ e ∈ W.linkBadEdgesOfCard φ hv θ 1, L.weight 2 e
  set a2 := ∑ e ∈ W.linkBadEdgesOfCard φ hv θ 2, L.weight 2 e
  have hpart : a0 + a1 + a2 = μ := by
    simp only [a0, a1, a2, W.linkBadEdgesOfCard_eq φ hv]
    exact (L.bad_edge_partition_sum B (W.linkBadEdges_subset φ v) S).trans hB_eq
  have ha0 : 0 ≤ a0 := sum_nonneg fun e _ => L.weight_nonneg 2 e
  have ha2 : 0 ≤ a2 := sum_nonneg fun e _ => L.weight_nonneg 2 e
  have hcomb : (6 / 5 : ℝ) * (1 - lam) * μ ≤
      3 * a0 + (6 / 5 : ℝ) * (1 - lam) * a1 + (12 / 5 : ℝ) * (1 - lam) * a2 := by
    have h0 : 0 ≤ lam := hW.1
    rw [← hpart]
    nlinarith
  have hcoeff := mul_le_mul_of_nonneg_right (light_vertex_eps_le hlam) hμ0
  have hident : (11 / 10 : ℝ) * μ - (6 / 5 : ℝ) * (1 - lam) * μ +
      (6 * (1 / 200 + lam) * μ +
        3 * (cosysAlpha / (1 / 200) + Real.sqrt 2 * lam / Real.sqrt (1 / 200)) * μ +
        3 * (cosysAlpha / (1 / 200) + Real.sqrt 2 * lam / Real.sqrt (1 / 200)) * μ +
        9 * (cosysAlpha / (1 / 200) ^ 2 + lam / (1 / 200)) * μ) =
      ((36 / 5 : ℝ) * lam + 6 * (1 / 200) + 6 * cosysAlpha / (1 / 200) +
        6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200) +
        9 * cosysAlpha / (1 / 200) ^ 2 + 9 * lam / (1 / 200)) * μ - (1 / 10 : ℝ) * μ := by ring
  dsimp only [θ, T0, T1, L] at hT0 hν_ge
  linarith [hcomb, hcoeff, hident, hT0, hT1, hν_ge]

end Step3LightVertex

section Step4MainTheorem

/-- Vertex-star defect `μ(s)` evaluated on a `1`-face `s ∈ X(1)`. -/
private noncomputable def faceStarDefect (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (s : Finset α) : ℝ :=
  ∑ e ∈ W.complex.linkLevel s 2,
    W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0)

/-- Vertex-link defect `ν(s)` evaluated on a `1`-face `s ∈ X(1)`. -/
private noncomputable def faceLinkDefect (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (s : Finset α) : ℝ :=
  ∑ t ∈ W.complex.linkLevel s 3,
    W.condWeight 1 s 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0)

open Classical in
/-- Heavy vertex faces `H = {s ∈ X(1) : μ(s) ≥ cosysAlpha}`. -/
private noncomputable def heavyVertexFaces (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) : Finset (Finset α) :=
  (W.complex.level 1).filter (fun s => cosysAlpha ≤ W.faceStarDefect φ s)

private theorem mem_heavyVertexFaces (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {s : Finset α} :
    s ∈ W.heavyVertexFaces φ ↔ s ∈ W.complex.level 1 ∧ cosysAlpha ≤ W.faceStarDefect φ s := by
  unfold heavyVertexFaces
  exact mem_filter

private theorem heavyVertexFaces_subset (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) : W.heavyVertexFaces φ ⊆ W.complex.level 1 :=
  fun _ hs => ((W.mem_heavyVertexFaces φ).mp hs).1

/-- Lower bound on `⟨1_H, S_{1,3} 1_bad⟩` using local coboundary expansion. -/
private theorem heavy_vertex_swap_lower (W : WeightedPureComplex α d)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ) :
    (β₀ / 2) * ∑ s ∈ W.heavyVertexFaces φ, W.weight 1 s * W.faceStarDefect φ s ≤
      wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ W.heavyVertexFaces φ then 1 else 0)
        (W.swapWalk 1 3 (fun t => if t ∈ φ.badTriangles then 1 else 0)) := by
  rw [W.wdot_indicator_left (W.heavyVertexFaces_subset φ), mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hsL, hα_s⟩ := (W.mem_heavyVertexFaces φ).mp hs
  obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hsL).2
  have hα : cosysAlpha ≤ W.vertexStarDefect φ v := hα_s
  obtain ⟨g, hg⟩ := (W.link 1 {v} hsL).coboundaryDist_attained (φ.restrictLink hsL)
  have hgt : (1 / 2 : ℝ) * W.vertexStarDefect φ v <
      (W.link 1 {v} hsL).coboundaryDist (φ.restrictLink hsL) :=
    hg ▸ hmin.star_decoding_gt hsL hα g
  have hν := hlocal v hsL (φ.restrictLink hsL)
  rw [← W.vertexLinkDefect_eq_link_defectWeight φ hsL] at hν
  have hmul : (β₀ / 2) * W.vertexStarDefect φ v ≤ W.vertexLinkDefect φ v := by nlinarith
  have hnn := W.weight_nonneg 1 {v}
  change (β₀ / 2) * (W.weight 1 {v} * W.vertexStarDefect φ v) ≤
    W.weight 1 {v} * W.vertexLinkDefect φ v
  nlinarith

/-- **Step 4 (Heavy-vertex mass suppression):** on a locally minimal `φ*` with
`wt(δφ*) ≤ δ₀(β₀)` and `λ ≤ λ_cosys(β₀)`, heavy vertices (`μ_v ≥ α`) contribute at most
`η* / 20` of the total vertex-star defect. -/
private theorem heavy_vertex_mass_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam β₀ : ℝ} (hβ₀ : 0 < β₀) (hW : W.IsTwoSidedHDX lam)
    (hlam_bd : lam ≤ β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3))
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    ∑ s ∈ W.heavyVertexFaces φ, W.weight 1 s * W.faceStarDefect φ s ≤
      (1 / 20 : ℝ) * W.defectWeight φ := by
  classical
  set Hset := W.heavyVertexFaces φ
  set η := W.defectWeight φ
  have hη0 : 0 ≤ η := W.defectWeight_nonneg φ
  have hsum_eq : ∑ s ∈ W.complex.level 1, W.weight 1 s * W.faceStarDefect φ s = η :=
    W.sum_vertexStarDefect_eq φ
  -- Phase 1: Markov bound `w(H) ≤ η / α`.
  have hH_mass : ∑ s ∈ Hset, W.weight 1 s ≤ η / cosysAlpha := by
    refine (le_div_iff₀' cosysAlpha_pos).mpr ?_
    rw [mul_sum, ← hsum_eq]
    calc
      ∑ s ∈ Hset, cosysAlpha * W.weight 1 s
          ≤ ∑ s ∈ Hset, W.weight 1 s * W.faceStarDefect φ s :=
            sum_le_sum fun s hs => (mul_comm cosysAlpha _).symm ▸
              mul_le_mul_of_nonneg_left ((W.mem_heavyVertexFaces φ).mp hs).2 (W.weight_nonneg 1 s)
      _ ≤ ∑ s ∈ W.complex.level 1, W.weight 1 s * W.faceStarDefect φ s :=
          sum_le_sum_of_subset_of_nonneg (W.heavyVertexFaces_subset φ) fun s _ _ =>
            mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun e _ =>
              mul_nonneg (W.condWeight_nonneg 1 s 2 e) (by split_ifs <;> norm_num))
  -- Phase 2: compare the local-coboundary lower bound with the `S_{1,3}` mixing upper bound.
  have hlower := W.heavy_vertex_swap_lower hβ₀ hlocal hmin
  have hT_sub : φ.badTriangles ⊆ W.complex.level 3 := filter_subset _ _
  have hem := W.swapWalk_one_s_indicator_le (s := 3) (by omega) hd hW
    (W.heavyVertexFaces_subset φ) hT_sub hH_mass (le_refl η)
  have hsmall' : η ≤ (β₀ / 80) * cosysAlpha := by
    unfold cosysThreshold at hsmall
    linarith
  have hterm1 : η / cosysAlpha * η ≤ (β₀ / 80) * η :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ cosysAlpha_pos).mpr hsmall') hη0
  have hterm2_coeff : Real.sqrt 3 * lam / Real.sqrt cosysAlpha ≤ β₀ / 80 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr cosysAlpha_pos)]
    linarith [(le_div_iff₀ (show (0 : ℝ) < 80 * Real.sqrt 3 by positivity)).mp hlam_bd]
  have hterm2 : Real.sqrt 3 * lam * (η / Real.sqrt cosysAlpha) ≤ (β₀ / 80) * η :=
    (show Real.sqrt 3 * lam * (η / Real.sqrt cosysAlpha) =
        (Real.sqrt 3 * lam / Real.sqrt cosysAlpha) * η by ring) ▸
      mul_le_mul_of_nonneg_right hterm2_coeff hη0
  rw [Nat.cast_ofNat, WeightedPureComplex.sqrt_div_mul_self hη0] at hem
  exact (mul_le_mul_iff_right₀ hβ₀).mp (by linarith [hlower, hem, hterm1, hterm2])

/-- **Local-to-global non-abelian small-defect `1`-cosystolic expansion:**
On any nonempty finite pure `d`-uniform (`d ≥ 4`) two-sided `λ`-local spectral expander with
vertex-link `1`-coboundary expansion `h¹(X_v; Γ) ≥ β₀ > 0` (for an arbitrary, possibly
non-abelian group `Γ`) and `λ ≤ λ_cosys(β₀)`, every `1`-cochain `φ ∈ C¹(X; Γ)` with
`wt_X(δφ) ≤ δ₀(β₀)` admits a genuine `1`-cocycle `φ* ∈ Z¹(X; Γ)` at distance
`dist_X(φ, φ*) ≤ C₀ * wt_X(δφ)`. -/
theorem exists_cocycle_close_of_local_coboundary_expansion (W : WeightedPureComplex α d)
    (hd : 4 ≤ d) {lam β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    ∃ φs : Cochain1 W.complex Γ, φs.IsCocycle ∧
      W.cochainDist φ φs ≤ cosysDistFactor * W.defectWeight φ := by
  classical
  -- Phase 1: run slack greedy descent to obtain a locally minimal cochain `φs`.
  obtain ⟨φs, hmin, hle, hdist⟩ := W.exists_locallyMinimal (by omega) φ
  have hlam_abs : lam ≤ 1 / 100000000000 := hlam.trans (min_le_left _ _)
  have hlam_rel : lam ≤ β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3) :=
    hlam.trans (min_le_right _ _)
  -- Phase 2: heavy vertices carry at most `η* / 20`, so light vertices carry at least `19η* / 20`.
  have hH_le := W.heavy_vertex_mass_le hd hβ₀ hW hlam_rel hlocal hmin (hle.trans hsmall)
  have htot_μ : ∑ s ∈ W.complex.level 1, W.weight 1 s * W.faceStarDefect φs s =
      W.defectWeight φs := W.sum_vertexStarDefect_eq φs
  have htot_ν : ∑ s ∈ W.complex.level 1, W.weight 1 s * W.faceLinkDefect φs s =
      W.defectWeight φs := W.sum_vertexLinkDefect_eq hd φs
  have hsplit := sum_filter_add_sum_filter_not (W.complex.level 1)
    (fun s => cosysAlpha ≤ W.faceStarDefect φs s) (fun s => W.weight 1 s * W.faceStarDefect φs s)
  have hH_eq : ∑ s ∈ (W.complex.level 1).filter (fun s => cosysAlpha ≤ W.faceStarDefect φs s),
        W.weight 1 s * W.faceStarDefect φs s =
      ∑ s ∈ W.heavyVertexFaces φs, W.weight 1 s * W.faceStarDefect φs s := by
    unfold heavyVertexFaces
    rfl
  have hL_ge : (19 / 20 : ℝ) * W.defectWeight φs ≤
      ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ W.faceStarDefect φs s),
        W.weight 1 s * W.faceStarDefect φs s := by
    linarith [hH_le, hH_eq, hsplit, htot_μ]
  -- Phase 3: light-vertex amplification forces `(11/10)(19/20) η* ≤ η*`, hence `η* = 0`.
  have hamp : (11 / 10 : ℝ) *
        ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ W.faceStarDefect φs s),
          W.weight 1 s * W.faceStarDefect φs s ≤ W.defectWeight φs := by
    rw [mul_sum, ← htot_ν]
    calc
      ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ W.faceStarDefect φs s),
            (11 / 10 : ℝ) * (W.weight 1 s * W.faceStarDefect φs s)
          ≤ ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ W.faceStarDefect φs s),
              W.weight 1 s * W.faceLinkDefect φs s := by
            refine sum_le_sum fun s hs => ?_
            have hsL := (mem_filter.mp hs).1
            obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hsL).2
            have hlt : W.vertexStarDefect φs v < cosysAlpha :=
              lt_of_not_ge (mem_filter.mp hs).2
            have hlv := W.light_vertex_amplification hd hW hlam_abs hmin hsL hlt
            have hwn := W.weight_nonneg 1 {v}
            change (11 / 10 : ℝ) * (W.weight 1 {v} * W.vertexStarDefect φs v) ≤
              W.weight 1 {v} * W.vertexLinkDefect φs v
            nlinarith
      _ ≤ ∑ s ∈ W.complex.level 1, W.weight 1 s * W.faceLinkDefect φs s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
            mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun t _ =>
              mul_nonneg (W.condWeight_nonneg 1 s 3 t) (by split_ifs <;> norm_num))
  have hη0 : W.defectWeight φs = 0 := by linarith [W.defectWeight_nonneg φs, hL_ge, hamp]
  refine ⟨φs, (W.defectWeight_eq_zero_iff φs).mp hη0, ?_⟩
  simpa only [hη0, sub_zero] using hdist

/-- **Corollary (`1`-coboundary expansion under trivial `H¹`):**
if `Z¹(X; Γ) = B¹(X; Γ)` on the complex `W`, then under the hypotheses of
`exists_cocycle_close_of_local_coboundary_expansion`, every `φ` with `wt_X(δφ) ≤ δ₀(β₀)` satisfies
`dist_X(φ, B¹(X; Γ)) ≤ C₀ * wt_X(δφ)`. -/
theorem coboundaryDist_le_of_h1_trivial (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam β₀ : ℝ} (hβ₀ : 0 < β₀) (hW : W.IsTwoSidedHDX lam)
    (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    (hH1 : ∀ ψ : Cochain1 W.complex Γ, ψ.IsCocycle → ψ.IsCoboundary)
    {φ : Cochain1 W.complex Γ} (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    W.coboundaryDist φ ≤ cosysDistFactor * W.defectWeight φ := by
  obtain ⟨φs, hcoc, hdist⟩ :=
    W.exists_cocycle_close_of_local_coboundary_expansion hd hβ₀ hW hlam hlocal hsmall
  obtain ⟨g, hg⟩ := hH1 φs hcoc
  have hzero : W.cochainDist φs (Cochain1.coboundary W.complex g) = 0 :=
    (W.cochainDist_eq_zero_iff φs _).mpr hg
  exact (W.coboundaryDist_le φ g).trans
    ((W.cochainDist_triangle φ φs (Cochain1.coboundary W.complex g)).trans (by linarith))

/-- Non-abelian `1`-cosystolic expansion (in the cocycle-expansion sense of [DiksteinDinur2024],
Section 2.1, without an Evra-Kaufman large-cosystole lower bound): every `1`-cochain
`φ ∈ C¹(X; Γ)` admits a genuine `1`-cocycle `ψ ∈ Z¹(X; Γ)` satisfying
`β * dist_X(φ, ψ) ≤ wt_X(δφ)`.

Note: this predicate captures `1`-cocycle expansion under the discrete 0-1 edge metric and does
not assert a positive lower bound on the weight of nontrivial cosystoles `Z¹(X; Γ) \ B¹(X; Γ)`
(cf. [EvraKaufman2016]). -/
@[expose] def HasCosystolicExpansion (W : WeightedPureComplex α d) (Γ : Type*) [Group Γ]
    (β : ℝ) : Prop :=
  ∀ φ : Cochain1 W.complex Γ,
    ∃ ψ : Cochain1 W.complex Γ, ψ.IsCocycle ∧ β * W.cochainDist φ ψ ≤ W.defectWeight φ

/-- Monotonicity of `HasCosystolicExpansion` in the expansion constant `β`. -/
theorem HasCosystolicExpansion.mono {W : WeightedPureComplex α d} {β₁ β₂ : ℝ}
    (h : W.HasCosystolicExpansion Γ β₂) (hle : β₁ ≤ β₂) :
    W.HasCosystolicExpansion Γ β₁ := fun φ => by
  obtain ⟨ψ, hcoc, hbd⟩ := h φ
  exact ⟨ψ, hcoc, (mul_le_mul_of_nonneg_right hle (W.cochainDist_nonneg φ ψ)).trans hbd⟩

/-- When `Z¹(X; Γ) = B¹(X; Γ)`, `1`-cosystolic expansion collapses to global
`1`-coboundary expansion with the same constant `β`. -/
theorem HasCosystolicExpansion.hasCoboundaryExpansion_of_h1_trivial {W : WeightedPureComplex α d}
    {β : ℝ} (hcosys : W.HasCosystolicExpansion Γ β)
    (hH1 : ∀ ψ : Cochain1 W.complex Γ, ψ.IsCocycle → ψ.IsCoboundary) :
    W.HasCoboundaryExpansion Γ β := fun φ => by
  by_cases hβ : 0 ≤ β
  · obtain ⟨ψ, hcoc, hbd⟩ := hcosys φ
    obtain ⟨g, hg⟩ := hH1 ψ hcoc
    have hzero : W.cochainDist ψ (Cochain1.coboundary W.complex g) = 0 :=
      (W.cochainDist_eq_zero_iff ψ _).mpr hg
    have hcd : W.coboundaryDist φ ≤ W.cochainDist φ ψ :=
      (W.coboundaryDist_le φ g).trans
        ((W.cochainDist_triangle φ ψ (Cochain1.coboundary W.complex g)).trans (by linarith))
    exact (mul_le_mul_of_nonneg_left hcd hβ).trans hbd
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hβ)
      (W.coboundaryDist_nonneg φ)).trans (W.defectWeight_nonneg φ)

/-- **Unconditional local-to-global non-abelian `1`-cosystolic expansion:**
combining `exists_cocycle_close_of_local_coboundary_expansion` with the large-defect fallback
`Cochain1.trivial` yields full-range `HasCosystolicExpansion` (in the cocycle-expansion sense,
without a large-cosystole lower bound) with constant `min cosysDistFactor⁻¹ (cosysThreshold β₀)`
for an arbitrary group `Γ`. -/
theorem hasCosystolicExpansion_of_local_coboundary_expansion (W : WeightedPureComplex α d)
    (hd : 4 ≤ d) {lam β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀) :
    W.HasCosystolicExpansion Γ (min cosysDistFactor⁻¹ (cosysThreshold β₀)) := by
  intro φ
  have hκ : 0 < cosysDistFactor⁻¹ := inv_pos.mpr cosysDistFactor_pos
  have hη₀ : 0 < cosysThreshold β₀ := by unfold cosysThreshold cosysAlpha; linarith
  by_cases hsmall : W.defectWeight φ ≤ cosysThreshold β₀
  · obtain ⟨φs, hcoc, hdist⟩ :=
      W.exists_cocycle_close_of_local_coboundary_expansion hd hβ₀ hW hlam hlocal hsmall
    have hmul : cosysDistFactor⁻¹ * W.cochainDist φ φs ≤ W.defectWeight φ := by
      have h1 := mul_le_mul_of_nonneg_left hdist hκ.le
      rwa [← mul_assoc, inv_mul_cancel₀ cosysDistFactor_pos.ne', one_mul] at h1
    exact ⟨φs, hcoc, (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (W.cochainDist_nonneg φ φs)).trans hmul⟩
  · have hge : cosysThreshold β₀ < W.defectWeight φ := not_le.mp hsmall
    refine ⟨Cochain1.trivial W.complex,
      Cochain1.isCoboundary_isCocycle ⟨fun _ => 1, fun _ => rfl⟩, ?_⟩
    have hle1 : W.cochainDist φ (Cochain1.trivial W.complex) ≤ 1 :=
      W.cochainDist_le_one (by omega) φ _
    calc min cosysDistFactor⁻¹ (cosysThreshold β₀) * W.cochainDist φ (Cochain1.trivial W.complex)
        ≤ cosysThreshold β₀ * W.cochainDist φ (Cochain1.trivial W.complex) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (W.cochainDist_nonneg φ _)
      _ ≤ cosysThreshold β₀ * 1 := mul_le_mul_of_nonneg_left hle1 hη₀.le
      _ ≤ W.defectWeight φ := by linarith

/-- **Unconditional local-to-global non-abelian `1`-coboundary expansion under trivial `H¹`:**
for any group `Γ`, if `Z¹(X; Γ) = B¹(X; Γ)` on a two-sided `λ`-HDX (`d ≥ 4`,
`λ ≤ cosysSpectralBound β₀`) with `β₀`-coboundary-expanding vertex links, then `W` has global
`1`-coboundary expansion `min cosysDistFactor⁻¹ (cosysThreshold β₀)`. -/
theorem hasCoboundaryExpansion_of_h1_trivial (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam β₀ : ℝ} (hβ₀ : 0 < β₀) (hW : W.IsTwoSidedHDX lam)
    (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    (hH1 : ∀ ψ : Cochain1 W.complex Γ, ψ.IsCocycle → ψ.IsCoboundary) :
    W.HasCoboundaryExpansion Γ (min cosysDistFactor⁻¹ (cosysThreshold β₀)) :=
  (W.hasCosystolicExpansion_of_local_coboundary_expansion hd hβ₀ hW hlam
    hlocal).hasCoboundaryExpansion_of_h1_trivial hH1

end Step4MainTheorem

end WeightedPureComplex

end Cslib.HighDimExpander
