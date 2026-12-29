/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TwoAffineSelectors

/-!
# Tests: two-affine-selector edge-disjoint block packing

Temporary `module`-encapsulation usability client for `#24068` (ordinary `public import`, no
`import all`), to be retired once the follow-up `Logics/SecondOrder/Horn/NegationBounded` PR lands
the in-library caller. Exercises the public `Cslib.TwoAffineSelectors` API on concrete parameters:

* exact vertex (`54`), block (`81`), and per-block (`2`) counts at `p = 3, s = 2`;
* concrete selector skeleton adjacency and non-adjacency between data points;
* sharpness of the pairwise block-intersection bound `≤ 1`: both an overlap of size `1`
  (`⟨0, 0, 0, 0⟩` vs `⟨0, 1, 0, 0⟩` sharing `point 0 0 0`) and two disjoint size-`2` blocks with
  intersection of size `0` (`⟨0, 0, 0, 0⟩` vs `⟨1, 0, 0, 0⟩`);
* YES-instance lifting (`K_2` on a block lifts to a `6`-clique);
* empty NO-instance exclusion (`⊥ ⊔ selectorGraph 2 3` is `6`-clique-free);
* multi-block (`|I| = 3`) cross-block phantom-triangle witness at `p = 3, s = 3, h = 3`: three
  blocks whose union `G` contains a genuine cross-block `K_3` triangle, yet `G ⊔ selectorGraph 3 3`
  remains `9`-clique-free (`h + 2 * s = 9`).
-/

public section

namespace CslibFrontierTests.TwoAffineSelectors

open Cslib.ForMathlib.SimpleGraph Cslib.TwoAffineSelectors

/-- At `p = 3, s = 2`: `3 * 2 * 3^2 = 54` vertices, `3^4 = 81` blocks, each of size `2`. -/
example :
    Fintype.card (Vertex 2 3) = 54 ∧
    Fintype.card (Block 3) = 81 ∧
    (blockVertices 2 (⟨1, 2, 0, 1⟩ : Block 3)).card = 2 :=
  ⟨card_vertex 2 3, card_block 3, card_blockVertices 2 ⟨1, 2, 0, 1⟩⟩

/-- Concrete selector adjacency: `left 0 1 2` connects to `point 1 (1 + 2 * 1) 1 = point 1 0 1`,
while two data points are never adjacent in `selectorGraph 2 3`. -/
example :
    (selectorGraph 2 3).Adj (.left 0 1 2) (.point 1 0 1) ∧
    ¬ (selectorGraph 2 3).Adj (.point 0 1 0) (.point 1 0 1) := by
  refine ⟨?_, not_selectorGraph_adj_point 0 1 1 0 0 1⟩
  rw [selectorGraph_adj]
  simp only [selectorAdj]
  decide

/-- Sharpness of linearity (`card = 1`): blocks `⟨0, 0, 0, 0⟩` and `⟨0, 1, 0, 0⟩` share
`point 0 0 0`, matching the upper bound `card_inter_blockVertices_le_one`. -/
example :
    (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : (⟨0, 0, 0, 0⟩ : Block 3) ≠ ⟨0, 1, 0, 0⟩ := fun h =>
    absurd (congrArg Block.b h) (by decide)
  have hle : (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card ≤ 1 :=
    card_inter_blockVertices_le_one (by decide : 2 ≤ 3) hne
  have hmem : Vertex.point (0 : Fin 2) (0 : ZMod 3) (0 : ZMod 3) ∈
      blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3) := by
    rw [Finset.mem_inter, point_mem_blockVertices_iff, point_mem_blockVertices_iff]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hpos : 0 < (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨0, 1, 0, 0⟩ : Block 3)).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- Disjoint blocks (`card = 0`): parallel blocks `⟨0, 0, 0, 0⟩` and `⟨1, 0, 0, 0⟩` share no
vertex. -/
example :
    (blockVertices 2 (⟨0, 0, 0, 0⟩ : Block 3) ∩
      blockVertices 2 (⟨1, 0, 0, 0⟩ : Block 3)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
  obtain ⟨i, rfl⟩ := (mem_blockVertices_iff _ v).mp hv₁
  have h := ((point_mem_blockVertices_iff _ i _ _).mp hv₂).1
  simp only [zero_add, zero_mul] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

/-- YES-instance witness (`p = 3, s = 2, h = 2`): placing `K_2` on a block extends
`blockVertices 2 B` to a `6`-clique in `cliqueOn S ⊔ selectorGraph 2 3`. -/
example :
    let B : Block 3 := ⟨1, 2, 0, 1⟩
    ∃ C : Finset (Vertex 2 3),
      blockVertices 2 B ⊆ C ∧
      (cliqueOn (blockVertices 2 B) ⊔ selectorGraph 2 3).IsNClique 6 C :=
  exists_isNClique_cliqueOn_sup_selectorGraph Finset.Subset.rfl (card_blockVertices 2 ⟨1, 2, 0, 1⟩)

/-- NO-instance witness (`p = 3, s = 2, h = 2`): with an empty (`K_2`-free) block union across all
`81` blocks, `⊥ ⊔ selectorGraph 2 3` is `6`-clique-free. -/
example :
    ((⊥ : SimpleGraph (Vertex 2 3)) ⊔ selectorGraph 2 3).CliqueFree 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact cliqueFree_sup_selectorGraph (by decide : 2 ≤ 3) (by decide : 2 ≤ 2)
    (isBlockUnionCliqueFree_bot (by decide : 2 ≤ 2) Finset.univ)

/-- Multi-block (`|I| = 3`) cross-block phantom-triangle witness (`p = 3, s = 3, h = 3`):
blocks `B₁ = ⟨0, 0, 0, 0⟩`, `B₂ = ⟨0, 1, 0, 1⟩`, and `B₃ = ⟨1, 2, 1, 2⟩` pairwise meet at
`x = point 0 0 0`, `y = point 1 0 0`, and `z = point 2 2 2`. Placing one edge inside each block
produces a graph `G` that contains the cross-block triangle `{x, y, z}`, yet `G ⊔ selectorGraph 3 3`
is still `9`-clique-free (`h + 2 * s = 9`). -/
example :
    let x : Vertex 3 3 := .point 0 0 0
    let y : Vertex 3 3 := .point 1 0 0
    let z : Vertex 3 3 := .point 2 2 2
    let G : SimpleGraph (Vertex 3 3) := cliqueOn {x, y} ⊔ cliqueOn {x, z} ⊔ cliqueOn {y, z}
    G.IsNClique 3 {x, y, z} ∧ (G ⊔ selectorGraph 3 3).CliqueFree 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro x y z G
  have hxy : x ≠ y := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hxz : x ≠ z := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hyz : y ≠ z := fun h => absurd (Vertex.point.inj h).1 (by decide)
  have hpair_cf : ∀ u v : Vertex 3 3, (cliqueOn ({u, v} : Finset (Vertex 3 3))).CliqueFree 3 :=
    fun u v C hC => by
      have hsub : C ⊆ {u, v} := fun a ha => by
        obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [hC.card_eq]; decide : 1 < C.card) a
        exact (hC.isClique ha hb hba.symm).1
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [hC.card_eq] at hle; omega
  have hpair_supp : ∀ {B : Block 3} {u v : Vertex 3 3}, u ∈ blockVertices 3 B →
      v ∈ blockVertices 3 B →
      (cliqueOn ({u, v} : Finset (Vertex 3 3))).support ⊆ (blockVertices 3 B : Set (Vertex 3 3)) :=
    fun hu hv _ ⟨_, hab⟩ =>
      (Finset.mem_insert.mp hab.1).elim (· ▸ hu) fun h' => Finset.mem_singleton.mp h' ▸ hv
  let B₁ : Block 3 := ⟨0, 0, 0, 0⟩
  let B₂ : Block 3 := ⟨0, 1, 0, 1⟩
  let B₃ : Block 3 := ⟨1, 2, 1, 2⟩
  have h₁ : IsBlockUnionCliqueFree 3 3 3 {B₁} (cliqueOn {x, y}) :=
    isBlockUnionCliqueFree_single (Finset.mem_singleton_self B₁)
      (hpair_supp (by simp [x, B₁]) (by simp [y, B₁])) (hpair_cf x y)
  have h₂ : IsBlockUnionCliqueFree 3 3 3 {B₂} (cliqueOn {x, z}) :=
    isBlockUnionCliqueFree_single (Finset.mem_singleton_self B₂)
      (hpair_supp (by simp [x, B₂]) (by simp [z, B₂])) (hpair_cf x z)
  have h₃ : IsBlockUnionCliqueFree 3 3 3 {B₃} (cliqueOn {y, z}) :=
    isBlockUnionCliqueFree_single (Finset.mem_singleton_self B₃)
      (hpair_supp ((point_mem_blockVertices_iff B₃ 1 0 0).mpr ⟨by decide, by decide⟩)
        ((point_mem_blockVertices_iff B₃ 2 2 2).mpr ⟨by decide, by decide⟩)) (hpair_cf y z)
  have hd12 : Disjoint ({B₁} : Finset (Block 3)) {B₂} :=
    Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.b h) (by decide)
  have hd123 : Disjoint ({B₁} ∪ {B₂} : Finset (Block 3)) {B₃} :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.a h) (by decide),
       Finset.disjoint_singleton.mpr fun h => absurd (congrArg Block.a h) (by decide)⟩
  have hG_union : IsBlockUnionCliqueFree 3 3 3 Finset.univ G :=
    isBlockUnionCliqueFree_mono (by decide : 2 ≤ 3) (Finset.subset_univ _)
      (isBlockUnionCliqueFree_sup_of_disjoint hd123
        (isBlockUnionCliqueFree_sup_of_disjoint hd12 h₁ h₂) h₃)
  have hcard3 : ({x, y, z} : Finset (Vertex 3 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine ⟨⟨?_, hcard3⟩,
    cliqueFree_sup_selectorGraph (by decide : 3 ≤ 3) (by decide : 2 ≤ 3) hG_union⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl (Or.inl ⟨by simp, by simp, hxy⟩)
  · exact Or.inl (Or.inr ⟨by simp, by simp, hxz⟩)
  · exact Or.inl (Or.inl ⟨by simp, by simp, hxy.symm⟩)
  · exact absurd rfl hab
  · exact Or.inr ⟨by simp, by simp, hyz⟩
  · exact Or.inl (Or.inr ⟨by simp, by simp, hxz.symm⟩)
  · exact Or.inr ⟨by simp, by simp, hyz.symm⟩
  · exact absurd rfl hab

end CslibFrontierTests.TwoAffineSelectors
