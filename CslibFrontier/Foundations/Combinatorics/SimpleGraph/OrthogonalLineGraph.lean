/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Combinatorics/SimpleGraph/LineGraph)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coloring disjoint edges by orthogonality

Suppose the edges of a graph have nonzero representatives in a finite-dimensional space
with an anisotropic bilinear form. When disjoint edges have orthogonal representatives,
one can color them with distinct colors using at most the dimension of the space.
An additional linearly independent family annihilated by every edge representative lowers the bound.
The graph can be infinite and the form need not be symmetric.

The proof projects away one edge direction while coloring a star. If no such projection
is possible, each edge lies in a triangle of parallel representatives. All edges whose
representatives pair nontrivially with that direction meet all three sides. They can
receive a single color. In either case each color uses up one dimension.

## Main results

* `exists_colorable_compl_lineGraph_of_orthogonal` gives the coloring in terms of
  the dimension and the cardinality of the additional independent family.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open Finset Module Submodule

variable {𝕜 E β : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {S : Set β} {G : SimpleGraph β} {B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜}
variable {A : Submodule 𝕜 E} {R : β → β → E}

/-- Adjoining a nonisotropic vector that annihilates the reserved space increases its
dimension. This needs no condition on pairings in the opposite order. -/
private theorem finrank_lt_adjoin [Module.Finite 𝕜 E] {u : E}
    (hu : B u u ≠ 0) (hold : A ≤ (B u).ker) :
    finrank 𝕜 A < finrank 𝕜 (A ⊔ 𝕜 ∙ u : Submodule 𝕜 E) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge le_sup_left fun h => hu ?_
  exact hold ((span_singleton_le_iff_mem _ _).mp (le_sup_right.trans h))

/-- Edge representatives on the remaining vertices, perpendicular to the reserved directions. -/
private structure Rep (G : SimpleGraph β) (S : Set β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (A : Submodule 𝕜 E) (R : β → β → E) : Prop where
  sym : ∀ x y, R x y = R y x
  nz : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → R x y ≠ 0
  old : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → A ≤ (B (R x y)).ker
  far : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∈ S, ∀ w ∈ S, G.Adj z w →
    x ≠ z → x ≠ w → y ≠ z → y ≠ w → B (R x y) (R z w) = 0

private noncomputable def cut (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (u v : E) :=
  v - (B v u / B u u) • u

private theorem cut_self {u v : E} (hu : B u u ≠ 0) :
    B (cut B u v) u = 0 := by
  rw [cut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ hu, sub_self]

private theorem cut_perp {u v w : E} (h : B v w = 0) (hw : B u w = 0) :
    B (cut B u v) w = 0 := by
  rw [cut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw, h, smul_zero, sub_zero]

private theorem cut_perp_right {u v w : E} (h : B w v = 0) (hw : B w u = 0) :
    B w (cut B u v) = 0 := by
  rw [cut, map_sub, map_smul, hw, h, smul_zero, sub_zero]

private theorem transfer {u v : E} (hv : v ≠ 0) (h : cut B u v = 0) (f : E →ₗ[𝕜] 𝕜) :
    f v = 0 ↔ f u = 0 := by
  let t := B v u / B u u
  have he : v = t • u := sub_eq_zero.mp h
  have ht : t ≠ 0 := fun e => hv (he.trans (by rw [e, zero_smul]))
  rw [he, map_smul, smul_eq_mul]
  exact mul_eq_zero.trans (or_iff_right ht)

/-- Removing the star of `i` frees the direction of `ij` whenever the other edges
incident to `j` survive projection. Edges disjoint from `ij` stay unchanged. -/
private theorem project (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (h : Rep G S B A R) {i j : β} (hi : i ∈ S) (hj : j ∈ S) (e : G.Adj i j)
    (good : ∀ k ∈ S, k ≠ i → G.Adj j k → cut B (R i j) (R j k) ≠ 0) :
    Rep G (S \ {i}) B (A ⊔ 𝕜 ∙ R i j) (fun x y => cut B (R i j) (R x y)) := by
  have zero {x y : β} (hx : x ∈ S \ {i}) (hy : y ∈ S \ {i}) (g : G.Adj x y)
      (nx : j ≠ x) (ny : j ≠ y) :
      B (R i j) (R x y) = 0 ∧ B (R x y) (R i j) = 0 :=
    ⟨h.far _ hi _ hj e _ hx.1 _ hy.1 g (Ne.symm hx.2) (Ne.symm hy.2) nx ny,
      h.far _ hx.1 _ hy.1 g _ hi _ hj e hx.2 nx.symm hy.2 ny.symm⟩
  have same {x y : β} (hx : x ∈ S \ {i}) (hy : y ∈ S \ {i}) (g : G.Adj x y)
      (nx : j ≠ x) (ny : j ≠ y) : cut B (R i j) (R x y) = R x y := by
    rw [cut, (zero hx hy g nx ny).2, zero_div, zero_smul, sub_zero]
  constructor
  · intro x y
    rw [h.sym x y]
  · intro x hx y hy g
    rcases eq_or_ne j x with rfl | nx
    · exact good y hy.1 hy.2 g
    rcases eq_or_ne j y with rfl | ny
    · rw [h.sym x]
      exact good x hx.1 hx.2 g.symm
    rw [same hx hy g nx ny]
    exact h.nz x hx.1 y hy.1 g
  · intro x hx y hy g
    refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr (cut_self (hn _ (h.nz _ hi _ hj e))))
    intro w hw
    exact cut_perp (h.old _ hx.1 _ hy.1 g hw) (h.old _ hi _ hj e hw)
  · intro x hx y hy g z hz w hw f xz xw yz yw
    have a := h.far _ hx.1 _ hy.1 g _ hz.1 _ hw.1 f xz xw yz yw
    by_cases he : j ≠ z ∧ j ≠ w
    · rw [same hz hw f he.1 he.2]
      exact cut_perp a (zero hz hw f he.1 he.2).1
    · have nx : j ≠ x := by grind
      have ny : j ≠ y := by grind
      rw [same hx hy g nx ny]
      exact cut_perp_right a (zero hx hy g nx ny).2

private def Stuck (G : SimpleGraph β) (S : Set β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (R : β → β → E) :=
  ∀ i ∈ S, ∀ j ∈ S, G.Adj i j →
    ∃ k ∈ S, k ≠ i ∧ G.Adj j k ∧ cut B (R i j) (R j k) = 0

private def Meeting (C : Set (β × β)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

private def EdgeCover (G : SimpleGraph β) (S : Set β) (Γ : Finset (Set (β × β))) : Prop :=
  (∀ C ∈ Γ, Meeting C) ∧
    (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∃ C ∈ Γ, (i, j) ∈ C)

/-- If neither endpoint can be removed, the parallel edges witnessing this failure form
a triangle with the original edge. An edge nonorthogonal to its representative must hit
all three sides of that triangle, so any two such edges meet. -/
private theorem meeting_of_stuck (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (h : Rep G S B A R) (hs : Stuck G S B R) {x y} (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y)
    (C : Set (β × β)) (hc : ∀ q ∈ C, q.1 ∈ S ∧ q.2 ∈ S ∧ G.Adj q.1 q.2 ∧
      B (R q.1 q.2) (R x y) ≠ 0) : Meeting C := by
  obtain ⟨z, hz, zx, yz, ez⟩ := hs x hx y hy e
  obtain ⟨w, hw, wy, xw, ew⟩ := hs y hy x hx e.symm
  rw [h.sym y x] at ew
  have tr := transfer (h.nz _ hy _ hz yz) ez
  have tr' := transfer (h.nz _ hx _ hw xw) ew
  have wz : w = z := by
    by_contra ne
    have u := h.far _ hy _ hz yz _ hx _ hw xw e.ne.symm wy.symm zx (Ne.symm ne)
    have v : B (R x y) (R x w) = 0 := (tr (B.flip _)).mp u
    exact hn _ (h.nz x hx y hy e) ((tr' (B _)).mp v)
  subst w
  have hits (q : β × β) (hq : q ∈ C) :
      (x = q.1 ∨ x = q.2 ∨ y = q.1 ∨ y = q.2) ∧
      (y = q.1 ∨ y = q.2 ∨ z = q.1 ∨ z = q.2) ∧
      (x = q.1 ∨ x = q.2 ∨ z = q.1 ∨ z = q.2) := by
    obtain ⟨hu, hv, uv, hconf⟩ := hc q hq
    have hit {i j} (hi : i ∈ S) (hj : j ∈ S) (he : G.Adj i j)
        (hne : B (R q.1 q.2) (R i j) ≠ 0) :
        i = q.1 ∨ i = q.2 ∨ j = q.1 ∨ j = q.2 := by
      by_contra! ⟨i₁, i₂, j₁, j₂⟩
      exact hne (h.far _ hu _ hv uv _ hi _ hj he i₁.symm j₁.symm i₂.symm j₂.symm)
    exact ⟨hit hx hy e hconf, hit hy hz yz (fun h => hconf ((tr (B _)).mp h)),
      hit hx hz xw (fun h => hconf ((tr' (B _)).mp h))⟩
  intro q hq r hr
  have u := hits q hq
  have v := hits r hr
  grind only

/-- Color all representatives that pair nontrivially with a chosen vector, then reserve
its direction. Recursing on codimension allows an arbitrary set of edges. -/
private theorem cover_by_clusters [Module.Finite 𝕜 E] {A : Submodule 𝕜 E}
    (U : Set (β × β)) (V : β × β → E) (nz : ∀ p ∈ U, B (V p) (V p) ≠ 0)
    (old : ∀ p ∈ U, A ≤ (B (V p)).ker)
    (meet : ∀ p ∈ U, Meeting {q ∈ U | B (V q) (V p) ≠ 0}) :
    ∃ Γ : Finset (Set (β × β)), (∀ C ∈ Γ, Meeting C) ∧ (∀ q ∈ U, ∃ C ∈ Γ, q ∈ C) ∧
      finrank 𝕜 A + Γ.card ≤ finrank 𝕜 E := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨∅, by simp, by simp, by simpa using A.finrank_le⟩
  let C := {q ∈ U | B (V q) (V p) ≠ 0}
  let T := {q ∈ U | B (V q) (V p) = 0}
  have lt := finrank_lt_adjoin (nz p hp) (old p hp)
  have next (q) (hq : q ∈ T) : A ⊔ 𝕜 ∙ V p ≤ (B (V q)).ker :=
    sup_le (old q hq.1) ((span_singleton_le_iff_mem _ _).mpr hq.2)
  have rest (q) (hq : q ∈ T) : Meeting {r ∈ T | B (V r) (V q) ≠ 0} := by
    rintro x ⟨⟨hx, _⟩, hxq⟩ y ⟨⟨hy, _⟩, hyq⟩
    exact meet q hq.1 x ⟨hx, hxq⟩ y ⟨hy, hyq⟩
  obtain ⟨Γ, hm, hc, bound⟩ :=
    cover_by_clusters T V (fun q hq => nz _ hq.1) next rest
  refine ⟨insert C Γ, ?_, ?_, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact meet p hp
    · exact hm _ hD
  · intro q hq
    by_cases h : B (V q) (V p) = 0
    · obtain ⟨D, hD, hqD⟩ := hc q ⟨hq, h⟩
      exact ⟨D, mem_insert_of_mem hD, hqD⟩
    · exact ⟨C, mem_insert_self .., hq, h⟩
  · have := card_insert_le C Γ
    omega
termination_by finrank 𝕜 E - finrank 𝕜 A
decreasing_by exact Nat.sub_lt_sub_left (lt.trans_le (Submodule.finrank_le _)) lt

private theorem terminal_cover [Module.Finite 𝕜 E] (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (h : Rep G S B A R) (hs : Stuck G S B R) :
    ∃ Γ, EdgeCover G S Γ ∧ finrank 𝕜 A + Γ.card ≤ finrank 𝕜 E := by
  let U : Set (β × β) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}
  let V (p : β × β) := R p.1 p.2
  have old (p) (hp : p ∈ U) : A ≤ (B (V p)).ker := by
    obtain ⟨hx, hy, e⟩ := hp
    exact h.old _ hx _ hy e
  have nz (p) (hp : p ∈ U) : B (V p) (V p) ≠ 0 := by
    obtain ⟨hx, hy, e⟩ := hp
    exact hn _ (h.nz _ hx _ hy e)
  have meet (p) (hp : p ∈ U) : Meeting {q ∈ U | B (V q) (V p) ≠ 0} := by
    obtain ⟨hx, hy, e⟩ := hp
    apply meeting_of_stuck hn h hs hx hy e
    rintro q ⟨⟨hu, hv, f⟩, hq⟩
    exact ⟨hu, hv, f, hq⟩
  obtain ⟨Γ, hm, hc, bound⟩ := cover_by_clusters U V nz old meet
  exact ⟨Γ, ⟨hm, fun x hx y hy e => hc (x, y) ⟨hx, hy, e⟩⟩, bound⟩

private theorem exists_cover [Module.Finite 𝕜 E] {S : Set β} {A : Submodule 𝕜 E}
    {R : β → β → E} (hn : ∀ u, u ≠ 0 → B u u ≠ 0) (h : Rep G S B A R) :
    ∃ Γ, EdgeCover G S Γ ∧ finrank 𝕜 A + Γ.card ≤ finrank 𝕜 E := by
  classical
  by_cases hs : Stuck G S B R
  · exact terminal_cover hn h hs
  · unfold Stuck at hs
    push Not at hs
    obtain ⟨i, hi, j, hj, e, good⟩ := hs
    have lt := finrank_lt_adjoin (hn _ (h.nz _ hi _ hj e)) (h.old _ hi _ hj e)
    obtain ⟨Γ, ⟨meet, cover⟩, bound⟩ := exists_cover hn (project hn h hi hj e good)
    let star := {p : β × β | p.1 = i ∨ p.2 = i}
    refine ⟨insert star Γ, ⟨?_, ?_⟩, ?_⟩
    · intro C hC
      rcases mem_insert.mp hC with rfl | hc
      · intro p hp q hq
        change p.1 = i ∨ p.2 = i at hp
        change q.1 = i ∨ q.2 = i at hq
        grind only
      · exact meet C hc
    · intro x hx y hy f
      by_cases hx' : x = i ∨ y = i
      · exact ⟨star, mem_insert_self .., hx'⟩
      obtain ⟨C, hC, t⟩ := cover x ⟨hx, fun eq => hx' (.inl eq)⟩ y ⟨hy, fun eq => hx' (.inr eq)⟩ f
      exact ⟨C, mem_insert_of_mem hC, t⟩
    · have := card_insert_le star Γ
      omega
termination_by finrank 𝕜 E - finrank 𝕜 A
decreasing_by exact Nat.sub_lt_sub_left (lt.trans_le (Submodule.finrank_le _)) lt

private theorem color_of_cover {Γ : Finset (Set (β × β))}
    (h : EdgeCover G Set.univ Γ) : G.lineGraphᶜ.Colorable Γ.card := by
  have pick (e : G.edgeSet) :
      ∃ C : Γ, ∃ i j : β, s(i, j) = e.val ∧ (i, j) ∈ C.val := by
    obtain ⟨⟨i, j⟩, he⟩ := e
    obtain ⟨C, hC, m⟩ := h.2 i (Set.mem_univ _) j (Set.mem_univ _) he
    exact ⟨⟨C, hC⟩, i, j, rfl, m⟩
  choose col i j he hm using pick
  suffices Nonempty (G.lineGraphᶜ.Coloring Γ) by
    obtain ⟨c⟩ := this
    simpa using c.colorable
  refine ⟨.mk col ?_⟩
  intro e f adj eq
  apply adj.2
  apply _root_.SimpleGraph.lineGraph_adj_iff_exists.mpr
  refine ⟨adj.1, ?_⟩
  rw [← he e, ← he f]
  have hf := hm f
  rw [← eq] at hf
  have t := h.1 _ (col e).property _ (hm e) _ hf
  simp only [Sym2.mem_iff]
  rcases t with h | h | h | h
  · exact ⟨_, .inl rfl, .inl h⟩
  · exact ⟨_, .inl rfl, .inr h⟩
  · exact ⟨_, .inr rfl, .inl h⟩
  · exact ⟨_, .inr rfl, .inr h⟩

/-- For an anisotropic bilinear form, nonzero edge vectors orthogonal on disjoint edges
give a coloring of the complement of the line graph. Each member of a linearly
independent family annihilated by every edge representative saves one color. -/
theorem exists_colorable_compl_lineGraph_of_orthogonal [Module.Finite 𝕜 E]
    {δ : Type*} (G : SimpleGraph β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (w : δ → E) (hw : LinearIndependent 𝕜 w)
    (R : G.edgeSet → E) (nz : ∀ e, R e ≠ 0)
    (old : ∀ e t, B (R e) (w t) = 0)
    (far : ∀ e f, G.lineGraphᶜ.Adj e f → B (R e) (R f) = 0) :
    ∃ n, G.lineGraphᶜ.Colorable n ∧ Nat.card δ + n ≤ Module.finrank 𝕜 E := by
  classical
  let := hw.finite
  let := Fintype.ofFinite δ
  let A := Submodule.span 𝕜 (Set.range w)
  let r (p : Sym2 β) := if h : p ∈ G.edgeSet then R ⟨p, h⟩ else 0
  have hr {i j} (e : G.Adj i j) : r s(i, j) = R ⟨s(i, j), e⟩ := dite_eq_left e
  have rep : Rep G Set.univ B A (fun x y => r s(x, y)) := by
    constructor
    · intro i j
      rw [Sym2.eq_swap]
    · intro i _ j _ e
      rw [hr e]
      exact nz _
    · intro i _ j _ e
      rw [hr e]
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact old _ t
    · intro i _ j _ e k _ l _ f ik il jk jl
      rw [hr e, hr f]
      refine far _ _ ⟨?_, ?_⟩
      · simp [Subtype.ext_iff, ik, il]
      · simp only [_root_.SimpleGraph.lineGraph_adj_iff_exists, Sym2.mem_iff]
        grind only
  obtain ⟨Γ, hΓ, hcard⟩ := exists_cover hn rep
  refine ⟨_, color_of_cover hΓ, ?_⟩
  simpa [A, finrank_span_eq_card hw, Nat.card_eq_fintype_card] using hcard

end Cslib.ForMathlib.SimpleGraph
