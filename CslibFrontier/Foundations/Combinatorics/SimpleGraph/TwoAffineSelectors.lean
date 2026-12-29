/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueOn
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-affine-selector edge-disjoint block packing

For a prime `p` and block size `s ≤ p`, this module formalizes [Anderson2026, Section 3.2]'s
three-part `3 * s * p ^ 2`-vertex, `(h + 2 * s)`-clique edge-disjoint block-packing adaptation of
Thompson's `(h * s + 2) * P ^ 2`-vertex, `(h + 2)`-clique monotone projection
[Thompson2026, Section 2.2, Lemma 6]. It packs `p ^ 4` indexed, pairwise edge-disjoint `s`-vertex
blocks into `Cslib.TwoAffineSelectors.Vertex s p`, together with a fixed selector skeleton
`Cslib.TwoAffineSelectors.selectorGraph s p` that lifts cliques inside any single block while
excluding cross-block phantom cliques.

The construction works directly over `ZMod p` (with `s ≤ p`) rather than an abstract `[Field F]`,
avoiding threading an explicit `Fin s ↪ F` coordinate embedding through every vertex, block, and
selector definition while supplying the prime-field arithmetic needed for finite-domain lower
bounds.

The vertex set consists of three parts of size `s * p ^ 2` each:

* `Vertex.left copy a b`: `s` copies of each affine line `y₁ = a + b · i` over `ZMod p`, forming a
  clique within each `(a, b)`-fiber;
* `Vertex.right copy c d`: `s` copies of each affine line `y₂ = c + d · i` over `ZMod p`, forming a
  clique within each `(c, d)`-fiber, completely joined to all `left` vertices;
* `Vertex.point coord y₁ y₂`: data vertices with no internal edges in `selectorGraph s p`, joined
  to `left copy a b` when `y₁ = a + b · coord` and to `right copy c d` when `y₂ = c + d · coord`.

Each quadruple `B = ⟨a, b, c, d⟩ : Block p` selects the `s`-element block
`blockVertices s B = {point i (a + b · i) (c + d · i) | i : Fin s}`:

* Distinct block indices share at most one vertex (`card_inter_blockVertices_le_one`), because two
  distinct coordinates `i ≠ j` in `ZMod p` uniquely determine both affine lines `(a, b)` and
  `(c, d)`. Hence the `p ^ 4` indexed blocks are pairwise edge-disjoint (including the degenerate
  edge cases `s = 0`, where every block is empty, and `s = 1`, where the two intercepts determine
  the singleton vertex so distinct slopes can index the same singleton set). For `0 < s`, this
  packs `p ^ 4 = Θ(v² / s²)` indexed `s`-vertex clique subproblems into `v = 3 * s * p ^ 2`
  vertices.
* **YES-instance lifting (`exists_isNClique_cliqueOn_sup_selectorGraph`):** any `h`-subset
  `S ⊆ blockVertices s B` extends (`S ⊆ C`) with the `2 * s` selector vertices of `B` to an
  `(h + 2 * s)`-clique in `cliqueOn S ⊔ selectorGraph s p`.
* **NO-instance phantom-clique exclusion (`cliqueFree_sup_selectorGraph`):** if `G` is any union of
  `K_h`-free graphs (`2 ≤ h`), each supported on `blockVertices s B` for some `B ∈ I`, then
  `G ⊔ selectorGraph s p` is `(h + 2 * s)`-clique-free.

In adaptive block-halving stage elimination, `p ^ 4` indexed blocks support `B` global negation
stages whenever `2 ^ B ≤ p ^ 4`: at `s = p` (`v = 3 * p ^ 3`) this yields roughly `(4 / 3) log₂ v`
stages, while in the polylogarithmic `s` regime of [Anderson2026, Section 3.2] it yields
`2 ⌊log₂ v⌋ - O(log₂ log₂ v)` stages for uniform `SO∃-Horn` `k`-Clique lower bounds.

## Main definitions

* `Cslib.TwoAffineSelectors.Vertex`, `Cslib.TwoAffineSelectors.Block`: three-part vertices and
  `(ZMod p)⁴` block indices.
* `Cslib.TwoAffineSelectors.selectorAdj`, `Cslib.TwoAffineSelectors.selectorGraph`: the fixed
  two-affine-selector skeleton graph.
* `Cslib.TwoAffineSelectors.blockPoint`, `Cslib.TwoAffineSelectors.blockVertices`: the `s`-vertex
  affine block indexed by `B : Block p`.
* `Cslib.TwoAffineSelectors.IsBlockUnionCliqueFree`: unions of `K_h`-free block-supported graphs.

## Main results

* `Cslib.TwoAffineSelectors.card_vertex`, `Cslib.TwoAffineSelectors.card_block`,
  `Cslib.TwoAffineSelectors.card_blockVertices`: exact cardinalities `3 * s * p ^ 2`, `p ^ 4`,
  and `s`.
* `Cslib.TwoAffineSelectors.eq_of_mem_blockVertices`,
  `Cslib.TwoAffineSelectors.card_inter_blockVertices_le_one`: distinct blocks share at most one
  vertex.
* `Cslib.TwoAffineSelectors.exists_isNClique_cliqueOn_sup_selectorGraph`: `h`-cliques inside a
  block lift to `(h + 2 * s)`-cliques.
* `Cslib.TwoAffineSelectors.cliqueFree_sup_selectorGraph`: unions of `K_h`-free block graphs
  joined with `selectorGraph s p` remain `(h + 2 * s)`-clique-free.
* `Cslib.TwoAffineSelectors.isBlockUnionCliqueFree_bot`,
  `Cslib.TwoAffineSelectors.isBlockUnionCliqueFree_mono`,
  `Cslib.TwoAffineSelectors.isBlockUnionCliqueFree_single`,
  `Cslib.TwoAffineSelectors.isBlockUnionCliqueFree_sup_of_disjoint`: closure properties of
  `K_h`-free block unions.

## References

* [E. C. Thompson, *Negation Bounds for CLIQUE via Edge Packing*][Thompson2026],
  Section 2.2, Lemma 6.
* [C. K. Anderson, *Mechanized Negation-Limited and Symmetry-Breaking SO-Horn Lower Bounds for
  k-Clique in Lean 4*][Anderson2026], Section 3.2.
-/

public section

namespace Cslib.TwoAffineSelectors

open Finset Cslib.ForMathlib.SimpleGraph

/-! ### Vertices and block indices -/

/-- Three-part vertex space of the Two Affine Selectors construction on `3 * s * p ^ 2` vertices:
`left` selects the first affine line `(a, b)`, `right` selects the second affine line `(c, d)`,
and `point` holds the `s * p ^ 2` data vertices. -/
inductive Vertex (s p : ℕ) where
  /-- Left selector copy `copy` for affine line `y₁ = a + b · i`. -/
  | left (copy : Fin s) (a b : ZMod p)
  /-- Right selector copy `copy` for affine line `y₂ = c + d · i`. -/
  | right (copy : Fin s) (c d : ZMod p)
  /-- Data vertex at coordinate `coord` with affine evaluations `(y₁, y₂)`. -/
  | point (coord : Fin s) (y₁ y₂ : ZMod p)
  deriving DecidableEq

/-- A quadruple `(a, b, c, d) ∈ (ZMod p)⁴` indexing one `s`-vertex affine block. -/
@[ext]
structure Block (p : ℕ) where
  /-- Intercept of the first affine line. -/
  a : ZMod p
  /-- Slope of the first affine line. -/
  b : ZMod p
  /-- Intercept of the second affine line. -/
  c : ZMod p
  /-- Slope of the second affine line. -/
  d : ZMod p
  deriving DecidableEq

instance instFintypeVertex (s p : ℕ) [NeZero p] : Fintype (Vertex s p) :=
  Fintype.ofEquiv (Fin 3 × Fin s × ZMod p × ZMod p)
    { toFun
        | (0, r, a, b) => .left r a b
        | (1, r, c, d) => .right r c d
        | (2, i, y₁, y₂) => .point i y₁ y₂
      invFun
        | .left r a b => (0, r, a, b)
        | .right r c d => (1, r, c, d)
        | .point i y₁ y₂ => (2, i, y₁, y₂)
      left_inv := by rintro ⟨t, r, x, y⟩; fin_cases t <;> rfl
      right_inv
        | .left _ _ _ => rfl
        | .right _ _ _ => rfl
        | .point _ _ _ => rfl }

instance instFintypeBlock (p : ℕ) [NeZero p] : Fintype (Block p) :=
  Fintype.ofEquiv ((ZMod p × ZMod p) × (ZMod p × ZMod p))
    { toFun := fun ((a, b), (c, d)) => ⟨a, b, c, d⟩
      invFun := fun B => ((B.a, B.b), (B.c, B.d))
      left_inv := fun ((_, _), (_, _)) => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- The three-part vertex space has exactly `3 * s * p ^ 2` vertices. -/
@[simp]
theorem card_vertex (s p : ℕ) [NeZero p] : Fintype.card (Vertex s p) = 3 * s * p ^ 2 := by
  rw [instFintypeVertex, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

/-- There are exactly `p ^ 4` indexed affine blocks. -/
@[simp]
theorem card_block (p : ℕ) [NeZero p] : Fintype.card (Block p) = p ^ 4 := by
  rw [instFintypeBlock, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-! ### The selector skeleton graph -/

/-- Adjacency predicate of the fixed two-affine-selector skeleton. -/
@[expose]
def selectorAdj {s p : ℕ} : Vertex s p → Vertex s p → Prop
  | .left r₁ a₁ b₁, .left r₂ a₂ b₂ => r₁ ≠ r₂ ∧ a₁ = a₂ ∧ b₁ = b₂
  | .right r₁ c₁ d₁, .right r₂ c₂ d₂ => r₁ ≠ r₂ ∧ c₁ = c₂ ∧ d₁ = d₂
  | .left _ _ _, .right _ _ _ => True
  | .right _ _ _, .left _ _ _ => True
  | .left _ a b, .point i y₁ _ => y₁ = a + b * (i.val : ZMod p)
  | .point i y₁ _, .left _ a b => y₁ = a + b * (i.val : ZMod p)
  | .right _ c d, .point i _ y₂ => y₂ = c + d * (i.val : ZMod p)
  | .point i _ y₂, .right _ c d => y₂ = c + d * (i.val : ZMod p)
  | .point _ _ _, .point _ _ _ => False

private theorem selectorAdj_symm {s p : ℕ} {u v : Vertex s p} (h : selectorAdj u v) :
    selectorAdj v u := by
  cases u <;> cases v <;> simp only [selectorAdj] at h ⊢
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · exact h
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · exact h
  · exact h
  · exact h

private theorem selectorAdj_loopless {s p : ℕ} (u : Vertex s p) : ¬ selectorAdj u u := by
  cases u <;> simp only [selectorAdj, not_false_eq_true]
  · exact fun h => h.1 rfl
  · exact fun h => h.1 rfl

/-- The fixed two-affine-selector skeleton graph on `Vertex s p`. -/
def selectorGraph (s p : ℕ) : SimpleGraph (Vertex s p) where
  Adj := selectorAdj
  symm := ⟨fun _ _ h => selectorAdj_symm h⟩
  loopless := ⟨selectorAdj_loopless⟩

/-- Adjacency in `selectorGraph s p` is `selectorAdj`. -/
@[simp]
theorem selectorGraph_adj {s p : ℕ} {u v : Vertex s p} :
    (selectorGraph s p).Adj u v ↔ selectorAdj u v :=
  Iff.rfl

/-- The selector skeleton has no edges between two data points. -/
theorem not_selectorGraph_adj_point {s p : ℕ} (i j : Fin s) (y₁ y₂ z₁ z₂ : ZMod p) :
    ¬ (selectorGraph s p).Adj (.point i y₁ y₂) (.point j z₁ z₂) :=
  id

/-! ### Affine blocks and linearity -/

/-- The `i`-th data vertex of the affine block `B = ⟨a, b, c, d⟩`. -/
@[expose]
def blockPoint {s p : ℕ} (B : Block p) (i : Fin s) : Vertex s p :=
  .point i (B.a + B.b * (i.val : ZMod p)) (B.c + B.d * (i.val : ZMod p))

/-- The `s`-element vertex block associated to `B : Block p`. -/
@[expose]
def blockVertices (s : ℕ) {p : ℕ} (B : Block p) : Finset (Vertex s p) :=
  Finset.univ.image (blockPoint B)

/-- Every affine block has exact cardinality `s`. -/
@[simp]
theorem card_blockVertices (s : ℕ) {p : ℕ} (B : Block p) : (blockVertices s B).card = s := by
  rw [blockVertices, card_image_of_injective]
  · simp only [card_univ, Fintype.card_fin]
  · intro i₁ i₂ h
    exact (Vertex.point.inj h).1

/-- Membership characterization for `blockVertices s B`. -/
theorem mem_blockVertices_iff {s p : ℕ} (B : Block p) (v : Vertex s p) :
    v ∈ blockVertices s B ↔ ∃ i : Fin s, v = blockPoint B i := by
  simp only [blockVertices, mem_image, mem_univ, true_and, eq_comm]

/-- A data vertex lies in `blockVertices s B` iff its coordinates satisfy both affine lines
of `B`. -/
@[simp]
theorem point_mem_blockVertices_iff {s p : ℕ} (B : Block p) (i : Fin s) (y₁ y₂ : ZMod p) :
    Vertex.point i y₁ y₂ ∈ blockVertices s B ↔
      y₁ = B.a + B.b * (i.val : ZMod p) ∧ y₂ = B.c + B.d * (i.val : ZMod p) := by
  rw [mem_blockVertices_iff]
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨rfl, hy₁, hy₂⟩ := Vertex.point.inj h
    exact ⟨hy₁, hy₂⟩
  · rintro ⟨hy₁, hy₂⟩
    exact ⟨i, by rw [blockPoint, hy₁, hy₂]⟩

private theorem coord_ne_of_mem_blockVertices {s p : ℕ} {B : Block p}
    {i j : Fin s} {y₁ y₂ z₁ z₂ : ZMod p}
    (hi : Vertex.point i y₁ y₂ ∈ blockVertices s B)
    (hj : Vertex.point j z₁ z₂ ∈ blockVertices s B)
    (hne : Vertex.point i y₁ y₂ ≠ Vertex.point j z₁ z₂) : i ≠ j := by
  intro hij
  subst hij
  obtain ⟨hy₁, hy₂⟩ := (point_mem_blockVertices_iff B i y₁ y₂).mp hi
  obtain ⟨hz₁, hz₂⟩ := (point_mem_blockVertices_iff B i z₁ z₂).mp hj
  exact hne (by rw [hy₁, hy₂, hz₁, hz₂])

private theorem affine_eq_of_eval_eq {p : ℕ} [Fact p.Prime] {a₁ b₁ a₂ b₂ x y : ZMod p}
    (hxy : y - x ≠ 0) (hx : a₁ + b₁ * x = a₂ + b₂ * x) (hy : a₁ + b₁ * y = a₂ + b₂ * y) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    have hmul : (b₁ - b₂) * (y - x) = 0 := by
      calc (b₁ - b₂) * (y - x)
          = (a₁ + b₁ * y - (a₁ + b₁ * x)) - (a₂ + b₂ * y - (a₂ + b₂ * x)) := by ring
        _ = 0 := sub_eq_zero.mpr (congrArg₂ (· - ·) hy hx)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hxy)
  exact ⟨by rw [hb] at hx; exact add_right_cancel hx, hb⟩

/-- **Affine linearity (edge-disjointness).** Over a prime field `ZMod p` with `s ≤ p`, any two
distinct vertices shared by `blockVertices s B₁` and `blockVertices s B₂` force `B₁ = B₂`. -/
theorem eq_of_mem_blockVertices {s p : ℕ} [Fact p.Prime] (hs : s ≤ p)
    {B₁ B₂ : Block p} {u v : Vertex s p} (hne : u ≠ v)
    (hu₁ : u ∈ blockVertices s B₁) (hv₁ : v ∈ blockVertices s B₁)
    (hu₂ : u ∈ blockVertices s B₂) (hv₂ : v ∈ blockVertices s B₂) :
    B₁ = B₂ := by
  obtain ⟨i, rfl⟩ := (mem_blockVertices_iff B₁ u).mp hu₁
  obtain ⟨j, rfl⟩ := (mem_blockVertices_iff B₁ v).mp hv₁
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  have hcast_ne : (i.val : ZMod p) ≠ (j.val : ZMod p) := by
    intro hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hs),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hs)] at hval
    exact hij (Fin.ext hval)
  have hdiff_ne : (j.val : ZMod p) - (i.val : ZMod p) ≠ 0 := sub_ne_zero.mpr hcast_ne.symm
  obtain ⟨hi₁, hi₂⟩ := (point_mem_blockVertices_iff B₂ i _ _).mp hu₂
  obtain ⟨hj₁, hj₂⟩ := (point_mem_blockVertices_iff B₂ j _ _).mp hv₂
  obtain ⟨ha, hb⟩ := affine_eq_of_eval_eq hdiff_ne hi₁ hj₁
  obtain ⟨hc, hd⟩ := affine_eq_of_eval_eq hdiff_ne hi₂ hj₂
  exact Block.ext ha hb hc hd

/-- Distinct affine blocks share at most one vertex (so they are pairwise edge-disjoint). -/
theorem card_inter_blockVertices_le_one {s p : ℕ} [Fact p.Prime] (hs : s ≤ p)
    {B₁ B₂ : Block p} (hne : B₁ ≠ B₂) :
    (blockVertices s B₁ ∩ blockVertices s B₂).card ≤ 1 := by
  refine card_le_one.mpr fun u hu v hv => ?_
  by_contra huv
  exact hne (eq_of_mem_blockVertices hs huv (mem_inter.mp hu).1 (mem_inter.mp hv).1
    (mem_inter.mp hu).2 (mem_inter.mp hv).2)

/-! ### Block-supported graphs, YES-instance lifting, and NO-instance clique exclusion -/

/-- `G` is a union of `h`-clique-free graphs, one supported on `blockVertices s B` for each
`B ∈ I`. -/
@[expose]
def IsBlockUnionCliqueFree (s p h : ℕ) (I : Finset (Block p))
    (G : SimpleGraph (Vertex s p)) : Prop :=
  ∃ F : Block p → SimpleGraph (Vertex s p),
    (∀ B ∈ I, (F B).support ⊆ (blockVertices s B : Set (Vertex s p)) ∧ (F B).CliqueFree h) ∧
    ∀ u v, G.Adj u v ↔ ∃ B ∈ I, (F B).Adj u v

/-- The empty graph is a `K_h`-free block union on any index set `I` (`2 ≤ h`). -/
theorem isBlockUnionCliqueFree_bot {s p h : ℕ} (hh : 2 ≤ h) (I : Finset (Block p)) :
    IsBlockUnionCliqueFree s p h I ⊥ :=
  ⟨fun _ => ⊥, fun _ _ => ⟨by simp [SimpleGraph.support_bot], SimpleGraph.cliqueFree_bot hh⟩,
    fun _ _ => ⟨fun h => False.elim h, fun ⟨_, _, h⟩ => False.elim h⟩⟩

/-- `IsBlockUnionCliqueFree` is monotone in the index set `I`. -/
theorem isBlockUnionCliqueFree_mono {s p h : ℕ} (hh : 2 ≤ h) {I₁ I₂ : Finset (Block p)}
    (hsub : I₁ ⊆ I₂) {G : SimpleGraph (Vertex s p)}
    (hG : IsBlockUnionCliqueFree s p h I₁ G) :
    IsBlockUnionCliqueFree s p h I₂ G := by
  classical
  obtain ⟨F, hF, hadj⟩ := hG
  refine ⟨fun B => if B ∈ I₁ then F B else ⊥, fun B _ => ?_, fun u v => ?_⟩
  · dsimp only
    split_ifs with hmem
    · exact hF B hmem
    · exact ⟨by simp [SimpleGraph.support_bot], SimpleGraph.cliqueFree_bot hh⟩
  · rw [hadj u v]
    constructor
    · rintro ⟨B, hB, h'⟩
      exact ⟨B, hsub hB, by simp only [hB, ↓reduceIte]; exact h'⟩
    · rintro ⟨B, _, h'⟩
      dsimp only at h'
      split_ifs at h' with hmem
      · exact ⟨B, hmem, h'⟩
      · exact False.elim h'

/-- A single `K_h`-free graph supported on `blockVertices s B₀` (`B₀ ∈ I`) is a block union
on `I`. -/
theorem isBlockUnionCliqueFree_single {s p h : ℕ} {I : Finset (Block p)}
    {B₀ : Block p} (hB₀ : B₀ ∈ I) {N : SimpleGraph (Vertex s p)}
    (hsupp : N.support ⊆ (blockVertices s B₀ : Set (Vertex s p))) (hcf : N.CliqueFree h) :
    IsBlockUnionCliqueFree s p h I N := by
  classical
  refine ⟨fun B => if B = B₀ then N else ⊥, fun B _ => ?_, fun u v => ?_⟩
  · dsimp only
    split_ifs with heq
    · subst heq; exact ⟨hsupp, hcf⟩
    · exact ⟨by simp [SimpleGraph.support_bot], hcf.anti bot_le⟩
  · constructor
    · intro h'; exact ⟨B₀, hB₀, by simp only [↓reduceIte]; exact h'⟩
    · rintro ⟨B, _, h'⟩
      dsimp only at h'
      split_ifs at h' with heq
      · exact h'
      · exact False.elim h'

/-- The supremum of two block unions on disjoint index sets is a block union on their union. -/
theorem isBlockUnionCliqueFree_sup_of_disjoint {s p h : ℕ} {I₁ I₂ : Finset (Block p)}
    (hdisj : Disjoint I₁ I₂) {G₁ G₂ : SimpleGraph (Vertex s p)}
    (h₁ : IsBlockUnionCliqueFree s p h I₁ G₁) (h₂ : IsBlockUnionCliqueFree s p h I₂ G₂) :
    IsBlockUnionCliqueFree s p h (I₁ ∪ I₂) (G₁ ⊔ G₂) := by
  classical
  obtain ⟨F₁, hF₁, hadj₁⟩ := h₁
  obtain ⟨F₂, hF₂, hadj₂⟩ := h₂
  refine ⟨fun B => if B ∈ I₁ then F₁ B else F₂ B, fun B hB => ?_, fun u v => ?_⟩
  · rcases mem_union.mp hB with hB₁ | hB₂
    · simp only [hB₁, ↓reduceIte]; exact hF₁ B hB₁
    · have hnot : B ∉ I₁ := disjoint_right.mp hdisj hB₂
      simp only [hnot, ↓reduceIte]; exact hF₂ B hB₂
  · change G₁.Adj u v ∨ G₂.Adj u v ↔ _
    rw [hadj₁ u v, hadj₂ u v]
    constructor
    · rintro (⟨B, hB, h'⟩ | ⟨B, hB, h'⟩)
      · exact ⟨B, mem_union_left _ hB, by simp only [hB, ↓reduceIte]; exact h'⟩
      · have hnot : B ∉ I₁ := disjoint_right.mp hdisj hB
        exact ⟨B, mem_union_right _ hB, by simp only [hnot, ↓reduceIte]; exact h'⟩
    · rintro ⟨B, hB, h'⟩
      rcases mem_union.mp hB with hB₁ | hB₂
      · simp only [hB₁, ↓reduceIte] at h'; exact Or.inl ⟨B, hB₁, h'⟩
      · have hnot : B ∉ I₁ := disjoint_right.mp hdisj hB₂
        simp only [hnot, ↓reduceIte] at h'; exact Or.inr ⟨B, hB₂, h'⟩

/-- **YES-instance lifting.** Any `h`-subset `S ⊆ blockVertices s B` extends (`S ⊆ C`) with the
`2 * s` selector vertices of `B` to an `(h + 2 * s)`-clique in `cliqueOn S ⊔ selectorGraph s p`. -/
theorem exists_isNClique_cliqueOn_sup_selectorGraph {s p h : ℕ} {B : Block p}
    {S : Finset (Vertex s p)} (hSsub : S ⊆ blockVertices s B) (hScard : S.card = h) :
    ∃ C : Finset (Vertex s p),
      S ⊆ C ∧ (cliqueOn S ⊔ selectorGraph s p).IsNClique (h + 2 * s) C := by
  let L₀ : Finset (Vertex s p) := Finset.univ.image fun r : Fin s => Vertex.left r B.a B.b
  let R₀ : Finset (Vertex s p) := Finset.univ.image fun r : Fin s => Vertex.right r B.c B.d
  have hL₀_card : L₀.card = s := by
    rw [card_image_of_injective _ fun _ _ heq => (Vertex.left.inj heq).1]; simp
  have hR₀_card : R₀.card = s := by
    rw [card_image_of_injective _ fun _ _ heq => (Vertex.right.inj heq).1]; simp
  have hdisj : Disjoint S (L₀ ∪ R₀) ∧ Disjoint L₀ R₀ := by
    refine ⟨disjoint_left.mpr fun x hxS hxLR => ?_, disjoint_left.mpr fun x hxL hxR => ?_⟩
    · obtain ⟨_, rfl⟩ := (mem_blockVertices_iff B x).mp (hSsub hxS)
      rcases mem_union.mp hxLR with hx | hx <;>
        (obtain ⟨_, _, h⟩ := mem_image.mp hx; cases h)
    · obtain ⟨_, _, rfl⟩ := mem_image.mp hxL
      obtain ⟨_, _, h⟩ := mem_image.mp hxR; cases h
  have hSLR : ∀ x ∈ S, ∀ y ∈ L₀ ∪ R₀, (cliqueOn S ⊔ selectorGraph s p).Adj x y := by
    intro x hxS y hyLR
    obtain ⟨_, rfl⟩ := (mem_blockVertices_iff B x).mp (hSsub hxS)
    rcases mem_union.mp hyLR with hyL | hyR <;>
      (obtain ⟨_, _, rfl⟩ := mem_image.mp ‹_›; exact Or.inr rfl)
  refine ⟨S ∪ (L₀ ∪ R₀), subset_union_left, fun x hx y hy hne => ?_, ?_⟩
  · rcases mem_union.mp hx with hxS | hxLR <;> rcases mem_union.mp hy with hyS | hyLR
    · exact Or.inl ⟨hxS, hyS, hne⟩
    · exact hSLR x hxS y hyLR
    · exact (hSLR y hyS x hxLR).symm
    · right
      rcases mem_union.mp hxLR with hxL | hxR <;> rcases mem_union.mp hyLR with hyL | hyR
      · obtain ⟨_, _, rfl⟩ := mem_image.mp hxL
        obtain ⟨_, _, rfl⟩ := mem_image.mp hyL
        exact ⟨fun h => hne (by subst h; rfl), rfl, rfl⟩
      · obtain ⟨_, _, rfl⟩ := mem_image.mp hxL
        obtain ⟨_, _, rfl⟩ := mem_image.mp hyR
        trivial
      · obtain ⟨_, _, rfl⟩ := mem_image.mp hxR
        obtain ⟨_, _, rfl⟩ := mem_image.mp hyL
        trivial
      · obtain ⟨_, _, rfl⟩ := mem_image.mp hxR
        obtain ⟨_, _, rfl⟩ := mem_image.mp hyR
        exact ⟨fun h => hne (by subst h; rfl), rfl, rfl⟩
  · rw [card_union_of_disjoint hdisj.1, card_union_of_disjoint hdisj.2, hScard, hL₀_card, hR₀_card]
    ring

private def vertexCoord {s p : ℕ} : Vertex s p → Fin s
  | .left r _ _ => r
  | .right r _ _ => r
  | .point i _ _ => i

private def isLeft {s p : ℕ} : Vertex s p → Bool
  | .left _ _ _ => true
  | _ => false

private def isRight {s p : ℕ} : Vertex s p → Bool
  | .right _ _ _ => true
  | _ => false

private def isPoint {s p : ℕ} : Vertex s p → Bool
  | .point _ _ _ => true
  | _ => false

private theorem isPoint_of_blockUnion_adj {s p h : ℕ} {I : Finset (Block p)}
    {G : SimpleGraph (Vertex s p)} (hG : IsBlockUnionCliqueFree s p h I G)
    {u v : Vertex s p} (hadj : G.Adj u v) : isPoint u = true ∧ isPoint v = true := by
  obtain ⟨F, hF, hGadj⟩ := hG
  obtain ⟨B, hB, hFuv⟩ := (hGadj u v).mp hadj
  obtain ⟨_, hu⟩ := (mem_blockVertices_iff B u).mp ((hF B hB).1 hFuv.left_mem_support)
  obtain ⟨_, hv⟩ := (mem_blockVertices_iff B v).mp ((hF B hB).1 hFuv.right_mem_support)
  rw [hu, hv]
  exact ⟨rfl, rfl⟩

private theorem card_parts_eq {s p : ℕ} (C : Finset (Vertex s p)) :
    (C.filter fun u => isLeft u = true).card + (C.filter fun u => isRight u = true).card +
      (C.filter fun u => isPoint u = true).card = C.card := by
  have h1 := card_filter_add_card_filter_not (s := C) (p := fun u => isLeft u = true)
  have h2 := card_filter_add_card_filter_not
    (s := C.filter fun u => ¬ isLeft u = true) (p := fun u => isRight u = true)
  have heq1 : (C.filter fun u => ¬ isLeft u = true).filter (fun u => isRight u = true) =
      C.filter fun u => isRight u = true := by
    rw [filter_filter]
    exact filter_congr fun u _ => by cases u <;> simp [isLeft, isRight]
  have heq2 : (C.filter fun u => ¬ isLeft u = true).filter (fun u => ¬ isRight u = true) =
      C.filter fun u => isPoint u = true := by
    rw [filter_filter]
    exact filter_congr fun u _ => by cases u <;> simp [isLeft, isRight, isPoint]
  rw [heq1, heq2] at h2
  omega

private theorem card_parts_le_of_clique {s p h : ℕ} {I : Finset (Block p)}
    {G : SimpleGraph (Vertex s p)} (hG : IsBlockUnionCliqueFree s p h I G)
    {C : Finset (Vertex s p)} (hC : (G ⊔ selectorGraph s p).IsClique (C : Set (Vertex s p))) :
    (C.filter fun u => isLeft u = true).card ≤ s ∧
    (C.filter fun u => isRight u = true).card ≤ s ∧
    (C.filter fun u => isPoint u = true).card ≤ s := by
  obtain ⟨F, hF, hGadj⟩ := hG
  have hle (tag : Vertex s p → Bool)
      (htag : ∀ u v, tag u = true → tag v = true → (G ⊔ selectorGraph s p).Adj u v →
        u ≠ v → vertexCoord u ≠ vertexCoord v) : (C.filter fun u => tag u = true).card ≤ s :=
    (Finset.card_le_card_of_injOn vertexCoord (fun _ _ => mem_univ _) fun u hu v hv huv =>
      by_contra fun hne => htag u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
        (hC (mem_filter.mp hu).1 (mem_filter.mp hv).1 hne) hne huv).trans_eq
      (by simp only [card_univ, Fintype.card_fin])
  refine ⟨hle isLeft fun u v hu hv hadj _ => ?_, hle isRight fun u v hu hv hadj _ => ?_,
    hle isPoint fun u v hu hv hadj hne => ?_⟩
  · cases u <;> cases v <;> simp only [isLeft, Bool.false_eq_true] at hu hv
    exact (hadj.resolve_left fun hGuv =>
      Bool.false_ne_true (isPoint_of_blockUnion_adj ⟨F, hF, hGadj⟩ hGuv).1).1
  · cases u <;> cases v <;> simp only [isRight, Bool.false_eq_true] at hu hv
    exact (hadj.resolve_left fun hGuv =>
      Bool.false_ne_true (isPoint_of_blockUnion_adj ⟨F, hF, hGadj⟩ hGuv).1).1
  · cases u <;> cases v <;> simp only [isPoint, Bool.false_eq_true] at hu hv
    obtain ⟨B, hB, hFuv⟩ := (hGadj _ _).mp (hadj.resolve_right id)
    exact coord_ne_of_mem_blockVertices ((hF B hB).1 hFuv.left_mem_support)
      ((hF B hB).1 hFuv.right_mem_support) hne

/-- **NO-instance phantom-clique exclusion.** Over a prime field `ZMod p` with `s ≤ p` and
`2 ≤ h`, any union `G` of `K_h`-free block graphs joined with `selectorGraph s p` is
`(h + 2 * s)`-clique-free. -/
theorem cliqueFree_sup_selectorGraph {s p h : ℕ} [Fact p.Prime] (hs : s ≤ p) (hh : 2 ≤ h)
    {I : Finset (Block p)} {G : SimpleGraph (Vertex s p)}
    (hG : IsBlockUnionCliqueFree s p h I G) :
    (G ⊔ selectorGraph s p).CliqueFree (h + 2 * s) := by
  intro C hC
  let C₀ := C.filter fun u => isLeft u = true
  let C₁ := C.filter fun u => isRight u = true
  let C₂ := C.filter fun u => isPoint u = true
  have hsum : C₀.card + C₁.card + C₂.card = h + 2 * s :=
    (card_parts_eq C).trans hC.card_eq
  obtain ⟨(hC₀_le : C₀.card ≤ s), (hC₁_le : C₁.card ≤ s), (hC₂_le : C₂.card ≤ s)⟩ :=
    card_parts_le_of_clique hG hC.isClique
  obtain ⟨F, hF, hGadj⟩ := hG
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < C₀.card)
  obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < C₁.card)
  obtain ⟨hu₀C, hu₀L⟩ := mem_filter.mp hu₀
  obtain ⟨hu₁C, hu₁R⟩ := mem_filter.mp hu₁
  cases u₀ <;> cases u₁ <;> simp only [isLeft, isRight, Bool.false_eq_true] at hu₀L hu₁R
  rename_i r₀ a₀ b₀ r₁ c₀ d₀
  let B₀ : Block p := ⟨a₀, b₀, c₀, d₀⟩
  have hC₂_sub : ∀ z ∈ C₂, z ∈ blockVertices s B₀ := by
    intro z hz
    obtain ⟨hzC, hzP⟩ := mem_filter.mp hz
    cases z <;> simp only [isPoint, Bool.false_eq_true] at hzP
    refine (point_mem_blockVertices_iff B₀ _ _ _).mpr
      ⟨(hC.isClique hu₀C hzC (by simp)).resolve_left fun hGz =>
          Bool.false_ne_true (isPoint_of_blockUnion_adj ⟨F, hF, hGadj⟩ hGz).1,
       (hC.isClique hu₁C hzC (by simp)).resolve_left fun hGz =>
          Bool.false_ne_true (isPoint_of_blockUnion_adj ⟨F, hF, hGadj⟩ hGz).1⟩
  have hadjF : ∀ u ∈ C₂, ∀ v ∈ C₂, u ≠ v → B₀ ∈ I ∧ (F B₀).Adj u v := by
    intro u hu v hv huv
    obtain ⟨huC, huP⟩ := mem_filter.mp hu
    obtain ⟨hvC, hvP⟩ := mem_filter.mp hv
    rcases hC.isClique huC hvC huv with hGuv | hSuv
    · obtain ⟨B, hB, hFuv⟩ := (hGadj u v).mp hGuv
      exact (eq_of_mem_blockVertices hs huv ((hF B hB).1 hFuv.left_mem_support)
        ((hF B hB).1 hFuv.right_mem_support) (hC₂_sub u hu) (hC₂_sub v hv)) ▸ ⟨hB, hFuv⟩
    · cases u <;> cases v <;> simp only [isPoint, Bool.false_eq_true] at huP hvP
      exact hSuv.elim
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by omega : h ≤ C₂.card)
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨w₀, hw₀, hwx⟩ := exists_mem_ne (by omega : 1 < S.card) x₀
  have hB₀_mem := (hadjF x₀ (hSsub hx₀) w₀ (hSsub hw₀) hwx.symm).1
  exact (hF B₀ hB₀_mem).2 S ⟨fun u hu v hv huv => (hadjF u (hSsub hu) v (hSsub hv) huv).2, hScard⟩

end Cslib.TwoAffineSelectors
