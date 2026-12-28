/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
public import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Spanning in-arborescences of finite multidigraphs

A multidigraph on the vertices `V` with arcs `E`, parallel arcs and loops allowed, is given here by
the maps `src tgt : E → V` sending each arc to its source and its target. A *spanning
in-arborescence rooted at `r`* chooses, for every vertex `v ≠ r`, an arc `f v` out of `v`, such
that following the chosen arcs leads from every vertex to `r`
(`Cslib.Multidigraph.IsInArborescence`, defined in
`CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic`). On the arc multidigraph
`(arcSrc G, arcTgt G)` of a simple digraph `G : Digraph V`, these correspond bijectively to the
spanning in-arborescence subdigraphs `T ≤ G` (`Cslib.Multidigraph.arborescenceEquivSubdigraph`), and
`arcMatrix` specializes to `Cslib.ForMathlib.Digraph.adjMatrix`
(`Cslib.Multidigraph.arcMatrix_arcSrc_arcTgt`).

For finite vertex and arc types, their number is the determinant of the reduced Laplacian of the
*arc-count matrix*, whose entry `(u, w)` is the number of arcs from `u` to `w`
(`Cslib.Multidigraph.arcMatrix`). The proof groups arborescences by the target vertices
`tgt (f v)` of their chosen arcs and applies the parent-function formula
`Cslib.ForMathlib.Digraph.det_laplacian_submatrix_eq_finsum_reachable`. For background on the
directed matrix-tree theorem and root independence, see [Stanley2013], Theorem 10.4 and
Corollary 10.3.

## Main definitions

* `Cslib.Multidigraph.arcMatrix`: the arc-count matrix of a multidigraph.
* `Cslib.Multidigraph.arborescenceEquivSubdigraph`: bijection between multidigraph arborescences of
  `(arcSrc G, arcTgt G)` and subdigraph arborescences `T ≤ G`.

## Main results

* `Cslib.Multidigraph.arcMatrix_arcSrc_arcTgt`:
  `arcMatrix (arcSrc G) (arcTgt G) R = Cslib.ForMathlib.Digraph.adjMatrix R G`.
* `Cslib.Multidigraph.det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence`: the
  reduced Laplacian determinant counts spanning in-arborescences of finite multidigraphs,
  including disconnected ones.
* `Cslib.Multidigraph.natCard_isInArborescence_eq`: root independence of the spanning
  in-arborescence count on balanced multidigraphs with finitely many arcs.

## References

* [W. T. Tutte, *The dissection of equilateral triangles into equilateral triangles*][Tutte1948]
  (Theorem 3.6, according to [Stanley2013], Chapter 10 notes; the primary source was not
  inspected)
* [R. P. Stanley, *Topics in Algebraic Combinatorics*][Stanley2013], Theorem 10.4 (directed
  matrix-tree theorem for connected digraphs with parallel arcs and loops) and Corollary 10.3
  (root independence)
-/

public section

open Matrix
open Cslib.ForMathlib.Digraph (det_laplacian_submatrix_eq_finsum_reachable)

namespace Cslib.Multidigraph

variable {V E : Type*} (src tgt : E → V)

variable (R : Type*) [NatCast R] [Fintype E] [DecidableEq V] in
/-- The **arc-count matrix** of a multidigraph: the entry `(u, w)` is the number of arcs from `u`
to `w`. -/
def arcMatrix : Matrix V V R :=
  Matrix.of fun u w => ((arcsBetween src tgt u w).card : R)

/-- The entries of the arc-count matrix. -/
@[simp]
theorem arcMatrix_apply {R : Type*} [NatCast R] [Fintype E] [DecidableEq V] (u w : V) :
    arcMatrix src tgt R u w = ((Finset.univ.filter fun e => src e = u ∧ tgt e = w).card : R) := by
  rfl

omit E src tgt in
/-- On the arc multidigraph of `G : Digraph V`, `arcMatrix` equals
`Cslib.ForMathlib.Digraph.adjMatrix R G`. -/
theorem arcMatrix_arcSrc_arcTgt (R : Type*) [AddMonoidWithOne R] [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    arcMatrix (arcSrc G) (arcTgt G) R = Cslib.ForMathlib.Digraph.adjMatrix R G := by
  ext u w
  change ((arcsBetween (arcSrc G) (arcTgt G) u w).card : R) = _
  rw [Cslib.ForMathlib.Digraph.adjMatrix_apply]
  split_ifs with huw
  · have huniq : arcsBetween (arcSrc G) (arcTgt G) u w =
        {⟨(u, w), huw⟩} := by
      ext e
      simp only [arcsBetween, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        arc_ext_iff, arcSrc_mk, arcTgt_mk]
    rw [huniq, Finset.card_singleton, Nat.cast_one]
  · have hempty : arcsBetween (arcSrc G) (arcTgt G) u w = ∅ := by
      ext e
      simp only [arcsBetween, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl, rfl⟩
      exact huw e.property
    rw [hempty, Finset.card_empty, Nat.cast_zero]

omit E src tgt in
/-- Spanning in-arborescences of `(arcSrc G, arcTgt G)` correspond bijectively to spanning
in-arborescence subdigraphs `T ≤ G`. -/
noncomputable def arborescenceEquivSubdigraph (G : Digraph V) (r : V) :
    {f : {v // v ≠ r} → Arc G // IsInArborescence (arcSrc G) (arcTgt G) r f} ≃
      {T : Digraph V // T ≤ G ∧ T.IsInArborescence r} := by
  classical
  let mkSub (f : {v // v ≠ r} → Arc G) (hf : IsInArborescence (arcSrc G) (arcTgt G) r f) :
      {T : Digraph V // T ≤ G ∧ T.IsInArborescence r} :=
    ⟨{ Adj := fun v w => ∃ hv : v ≠ r, arcTgt G (f ⟨v, hv⟩) = w },
      fun v w ⟨hv, hw⟩ => by
        have hs : (f ⟨v, hv⟩).val.1 = v := hf.src_eq ⟨v, hv⟩
        have ht : (f ⟨v, hv⟩).val.2 = w := hw
        exact hs ▸ ht ▸ (f ⟨v, hv⟩).property,
      ⟨fun w ⟨hr, _⟩ => hr rfl,
        fun v hv => ⟨arcTgt G (f ⟨v, hv⟩), ⟨hv, rfl⟩, fun w ⟨_, hw⟩ => hw.symm⟩,
        hf.reachable⟩⟩
  have hrel (T : Digraph V) (hT : T.IsInArborescence r) :
      T.Adj = fun x y => ∃ hx : x ≠ r, (hT.existsUnique_adj x hx).choose = y := by
    ext x y
    exact ⟨fun hxy =>
      let hx : x ≠ r := fun h => hT.not_adj_root y (h ▸ hxy)
      ⟨hx, (hT.existsUnique_adj x hx).unique (hT.existsUnique_adj x hx).choose_spec.1 hxy⟩,
      fun ⟨hx, hy⟩ => hy ▸ (hT.existsUnique_adj x hx).choose_spec.1⟩
  refine
    { toFun := fun ⟨f, hf⟩ => mkSub f hf
      invFun := fun ⟨T, hTG, hT⟩ =>
        ⟨fun v => ⟨(v.val, (hT.existsUnique_adj v.val v.property).choose),
            hTG (hT.existsUnique_adj v.val v.property).choose_spec.1⟩,
          fun _ => rfl, fun v => hrel T hT ▸ hT.reachable v⟩
      left_inv := fun ⟨f, hf⟩ => Subtype.ext <| funext fun v => by
        apply Subtype.ext
        refine Prod.ext (hf.src_eq v).symm ?_
        obtain ⟨_, hw⟩ := ((mkSub f hf).property.2.existsUnique_adj v.val v.property).choose_spec.1
        exact hw.symm
      right_inv := fun ⟨T, _, hT⟩ => Subtype.ext (Digraph.ext (hrel T hT).symm) }

/-- For a multidigraph with finite vertex and arc types, the determinant of the out-degree
Laplacian with the row and column of `r` deleted counts spanning in-arborescences rooted at `r`.
Loops cancel, and the formula also applies to disconnected multidigraphs. For background, see
[Stanley2013], Theorem 10.4. Stanley’s Chapter 10 notes attribute it to [Tutte1948],
Theorem 3.6. -/
theorem det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence (R : Type*) [CommRing R]
    [Fintype V] [DecidableEq V] [Fintype E] (r : V) :
    ((arcMatrix src tgt R).laplacian.submatrix (Subtype.val : {v // v ≠ r} → V)
        Subtype.val).det =
      Nat.card {f : {v // v ≠ r} → E // IsInArborescence src tgt r f} := by
  classical
  rw [det_laplacian_submatrix_eq_finsum_reachable]
  let P : ({v // v ≠ r} → V) → Prop := fun g =>
    ∀ v, Relation.ReflTransGen (fun v w => ∃ h : v ≠ r, g ⟨v, h⟩ = w) v r
  let Arb := {f : {v // v ≠ r} → E // IsInArborescence src tgt r f}
  let φ : Arb → {g // P g} := fun f => ⟨fun v => tgt (f.val v), f.property.reachable⟩
  have hfib : ∀ g : {g // P g}, Nat.card {f // φ f = g} =
      ∏ i : {v // v ≠ r}, (arcsBetween src tgt i (g.val i)).card := by
    intro g
    let ψ : {f // φ f = g} ≃ ((i : {v // v ≠ r}) → {e // src e = i ∧ tgt e = g.val i}) :=
      { toFun := fun f i =>
          ⟨f.val.val i, f.val.property.src_eq i, congrFun (congrArg Subtype.val f.property) i⟩
        invFun := fun h => ⟨⟨fun i => (h i).val, fun i => (h i).property.1, by
            have hg : (fun v => tgt (h v).val) = g.val := funext fun i => (h i).property.2
            have := g.property
            simp only [P, ← hg] at this
            exact this⟩,
          Subtype.ext (funext fun i => (h i).property.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr ψ, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, arcsBetween]
  have hcard : Nat.card Arb = ∑ g : {g // P g},
      ∏ i : {v // v ≠ r}, (arcsBetween src tgt i (g.val i)).card := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma]
    exact Finset.sum_congr rfl fun g _ => hfib g
  change _ = ((Nat.card Arb : ℕ) : R)
  rw [hcard, Nat.cast_sum, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => arcMatrix_apply src tgt _ _

/-- In a balanced multidigraph with finitely many arcs, the spanning in-arborescence count is
independent of the root. This includes disconnected graphs, vertices of degree zero, and infinite
vertex types. In the infinite case both counts are zero. For background, see [Stanley2013],
Corollary 10.3. -/
theorem natCard_isInArborescence_eq [DecidableEq V] [Fintype E]
    (hbal : ∀ v, (Finset.univ.filter fun e => src e = v).card =
      (Finset.univ.filter fun e => tgt e = v).card) (u v : V) :
    Nat.card {f : {x // x ≠ u} → E // IsInArborescence src tgt u f} =
      Nat.card {f : {x // x ≠ v} → E // IsInArborescence src tgt v f} := by
  by_cases hfin : Finite V
  · have := Fintype.ofFinite V
    apply Nat.cast_injective (R := ℤ)
    rw [← det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence src tgt ℤ u,
      ← det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence src tgt ℤ v]
    refine Matrix.det_laplacian_submatrix_eq (arcMatrix src tgt ℤ) (fun x => ?_) u v
    have hrow := sum_arcsBetween_out src tgt (fun _ => (1 : ℤ)) x
    have hcol := sum_arcsBetween_in src tgt (fun _ => (1 : ℤ)) x
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hrow hcol
    change (∑ w : V, ((arcsBetween src tgt x w).card : ℤ)) =
      ∑ z : V, ((arcsBetween src tgt z x).card : ℤ)
    rw [hrow, hcol, hbal x]
  · obtain ⟨w, hw⟩ := @Infinite.exists_notMem_finset V (not_finite_iff_infinite.1 hfin)
      ({u, v} ∪ Finset.univ.image src)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists] at hw
    have hempty : ∀ r : V, r ≠ w →
        IsEmpty {f : {x // x ≠ r} → E // IsInArborescence src tgt r f} := fun r hr =>
      ⟨fun ⟨f, hf⟩ => hw.2 (f ⟨w, hr.symm⟩) (hf.src_eq ⟨w, hr.symm⟩)⟩
    rw [@Nat.card_of_isEmpty _ (hempty u (Ne.symm hw.1.1)),
      @Nat.card_of_isEmpty _ (hempty v (Ne.symm hw.1.2))]

end Cslib.Multidigraph
