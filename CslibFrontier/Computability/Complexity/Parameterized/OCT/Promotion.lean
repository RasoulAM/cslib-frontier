/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.QueryTime
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Foundations.Data.List.Product
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Region promotion on fixed vertex types

The vertex types of a promoted instance normally depend on the chosen region.
A machine processing several regions can instead keep fixed names. Tag the two
kinds of boundary vertex and filter the lists without changing their order.
The clause generator only examines vertices in these lists.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.declare_promote` proves equality of the
  declared SAT instances including clause order, auxiliary indices and padding.
* `Cslib.Complexity.OCT.RegionSearch.readWitness_eq` proves that the fixed-type
  decoder returns exactly the original deletion and color assignment.

## References

The order of promotion and the edge cases follow SiliconRaven's
[OCT/CNF.lean][original]. The decoder adapts [OCT/TapeRecover.lean][recover].

[recover]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeRecover.lean
[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/CNF.lean
-/

public section

namespace Cslib.Complexity.OCT

/-- An injective change of vertex names preserving the ordered lists and
all data on the two images. Vertices outside the images are unrestricted. -/
structure Instance.Renaming {W H W' H' : Type*} (G : Instance W H) (F : Instance W' H') where
  /-- Boundary renaming. -/
  f : W ↪ W'
  /-- Interior renaming. -/
  g : H ↪ H'
  /-- The boundary order and multiplicities are unchanged. -/
  hw : F.w = G.w.map f
  /-- The interior order and multiplicities are unchanged. -/
  hh : F.h = G.h.map g
  /-- Boundary edge tests agree. -/
  hi : ∀ x y, F.inside (f x) (f y) ↔ G.inside x y
  /-- Cross edge tests agree. -/
  hc : ∀ x y, F.cross (f x) (g y) ↔ G.cross x y
  /-- Interior edge tests agree. -/
  ho : ∀ x y, F.outside (g x) (g y) ↔ G.outside x y
  /-- The initial colors agree. -/
  hb : ∀ y, F.base (g y) = G.base y

namespace RegionSearch

open Cslib.Logic
open Cslib.ForMathlib.List (product_map_map idxOf_map_of_injective)

section Reindex
variable {W H W' H' : Type*} (G : Instance W H) (F : Instance W' H')
  [DecidableEq H] [DecidableEq H'] [DecidableRel G.outside] [DecidableRel F.outside]

private theorem ball_image (g : H → H') (hh : F.h = G.h.map g)
    (ho : ∀ x y, F.outside (g x) (g y) ↔ G.outside x y) (v : H) (n : ℕ) :
    CNF.ball F (g v) n = (CNF.ball G v n).image g := by
  induction n with
  | zero => simp [CNF.ball]
  | succ n ih =>
    simp only [CNF.ball, ih, hh, List.toFinset_map, Finset.image_union, Finset.filter_image]
    congr 2
    apply Finset.filter_congr
    intro x _
    simp [ho]

variable (f : W → W') (g : H ↪ H')
  (hw : F.w = G.w.map f) (hh : F.h = G.h.map g)
  (hi : ∀ x y, F.inside (f x) (f y) ↔ G.inside x y)
  (hc : ∀ x y, F.cross (f x) (g y) ↔ G.cross x y)
  (ho : ∀ x y, F.outside (g x) (g y) ↔ G.outside x y)
  (hb : ∀ y, F.base (g y) = G.base y)

include hh ho in
private theorem component_map (v z : H) :
    g z ∈ CNF.component F (g v) ↔ z ∈ CNF.component G v := by
  rw [CNF.component, CNF.component, hh, List.toFinset_map,
    Finset.card_image_of_injective _ g.injective, ball_image G F g hh ho]
  simp

variable [DecidableRel G.cross] [DecidableRel F.cross]

include hw hh hc ho hb in
/-- Component extension commutes with renaming. The boundary map need not be
injective, and boundary edges need not be preserved. -/
theorem extension_map (d c : W' → Bool) (v : H) :
    CNF.extension F d c (g v) = CNF.extension G (d ∘ f) (c ∘ f) v := by
  simp only [CNF.extension, hw, hh, List.any_map, Function.comp_apply, hb]
  apply congrArg (fun b => G.base v ^^ b)
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, hc, hb, component_map G F g hh ho]

variable [DecidableRel G.inside] [DecidableRel F.inside]

include hh hi hc ho hb in
private theorem bad_map :
    CNF.bad F ∘ Prod.map (Prod.map f id) (Prod.map f id) = CNF.bad G := by
  funext ⟨⟨u, i⟩, w, j⟩
  apply Bool.eq_iff_iff.mpr
  simp [CNF.bad, hi, hh, List.any_eq_true, hc, component_map G F g hh ho, hb]

include hw hh hi hc ho hb in
private theorem formula_map : CNF.formula F = (CNF.formula G).relabel (Prod.map f id) := by
  have states : (F.w ×ˢ [false, true]) = (G.w ×ˢ [false, true]).map (Prod.map f id) := by
    rw [hw]
    exact product_map_map G.w [false, true] f id
  simp only [CNF.formula, states, product_map_map, List.filter_map, bad_map G F f g hh hi hc ho hb]
  simp only [PL.CNF.relabel, List.map_append, List.map_map, List.map_flatMap, hw, List.flatMap_map]
  apply congrArg₂ (· ++ ·)
  · refine List.flatMap_congr fun u _ => ?_
    exact PL.Clause.oneEncoding_relabel (Prod.map f id)
      [((u, none), true), ((u, some false), true), ((u, some true), true)]
  · rfl

variable [DecidableEq W] [DecidableEq W']

/-- Injectively renaming both lists preserves the exact declared formula. Extra vertices
outside the images do not affect the generated clauses. -/
theorem declare_map (r : G.Renaming F) (k extra : ℕ) : declare F k extra = declare G k extra := by
  simp only [declare, formula_map G F r.f r.g r.hw r.hh r.hi r.hc r.ho r.hb, r.hw,
    List.length_map, PL.CNF.relabel_comp, List.map_map, Function.comp_def, Prod.map_fst,
    Prod.map_snd, id_eq, idxOf_map_of_injective r.f.injective]

end Reindex

variable {W H : Type*} (G : Instance W H) [DecidableEq H] (J : Finset H)

open CNF (promote)

private def forget : CNF.Region W J ↪ W ⊕ H :=
  (Function.Embedding.refl W).sumMap (Function.Embedding.subtype (· ∈ J))

private theorem promote_w :
    (promote G J).w = (CNF.region G J).w.map (forget J) := by
  simp only [promote, CNF.region, List.map_append, List.map_map]
  exact congrArg (G.w.map Sum.inl ++ ·) (List.attachWith_map_val (f := Sum.inr) _).symm

private theorem promote_h :
    (promote G J).h = (CNF.region G J).h.map (Function.Embedding.subtype (· ∉ J)) :=
  (List.attachWith_map_subtype_val _).symm

/-- Erasing the membership proofs preserves the entire ordered query, even for
incomplete enumerations or repeated vertices. -/
theorem declare_promote [DecidableEq W] [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (k extra : ℕ) :
    declare (promote G J) k extra = declare (CNF.region G J) k extra := by
  refine declare_map _ _ ⟨forget J, Function.Embedding.subtype (· ∉ J), promote_w G J,
    promote_h G J, ?_, ?_, fun _ _ => Iff.rfl, fun _ => rfl⟩ k extra
  · rintro (u | v) (w | z) <;> rfl
  · rintro (u | z) v <;> rfl

variable [DecidableEq W] [DecidableRel G.cross] [DecidableRel G.outside]

/-- Decode the deletion and color slots at the first occurrence of each vertex.
Vertices outside the region keep their place in the interior and receive the
component extension. Missing assignment bits default to false. -/
@[expose] def readWitness (bits : List Bool) : Iterative.Assignment W H :=
  let R := promote G J
  let d := fun u => bits.getD (3 * R.w.idxOf u) false
  let c := fun u => bits.getD (3 * R.w.idxOf u + 2) false
  { deleteBoundary := fun u => d (.inl u)
    colorBoundary := fun u => c (.inl u)
    deleteInterior := fun v => if v ∈ J then d (.inr v) else false
    colorInterior := fun v => if v ∈ J then c (.inr v) else CNF.extension R d c v }

/-- The fixed-type decoder agrees with the original assignment, including
the colors of vertices that stay in the interior. Neither satisfiability nor
a lower bound on the length of the bit string is required. -/
theorem readWitness_eq (hw : ∀ u, u ∈ (CNF.region G J).w) (extra : ℕ) (bits : List Bool) :
    let idx := SatSearch.index _ (CNF.labels_all _ hw) extra
    readWitness G J bits = CNF.recover G J (fun x => bits[(idx x).val]?.getD false) := by
  intro idx
  let R := promote G J
  let d := fun u => bits.getD (3 * R.w.idxOf u) false
  let c := fun u => bits.getD (3 * R.w.idxOf u + 2) false
  let a := fun x => bits[(idx x).val]?.getD false
  have pos (u : CNF.Region W J) (s : Option Bool) :
      a (.inl (u, s)) = bits.getD (3 * R.w.idxOf (forget J u) +
        s.elim 0 (fun b => b.toNat + 1)) false := by
    dsimp only [a, R]
    rw [List.getD_eq_getElem?_getD, promote_w, idxOf_map_of_injective (forget J).injective]
    apply congrArg (fun i : ℕ => bits[i]?.getD false)
    simpa only [idx, SatSearch.index, List.idxOf, Lean.Grind.beq_eq_decide_eq, Fin.castAdd_mk,
      Function.Embedding.coeFn_mk] using idxOf_labels_inl _ (hw u) s
  have hd : CNF.deleted (a ∘ Sum.inl) = d ∘ forget J := funext fun u => pos u none
  have hc : CNF.color (a ∘ Sum.inl) = c ∘ forget J := funext fun u => pos u (some true)
  have ext := extension_map _ _ (forget J) (Function.Embedding.subtype (· ∉ J))
    (promote_w G J) (promote_h G J)
    (by rintro (u | z) v <;> exact Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) d c
  change readWitness G J bits = CNF.recover G J a
  simp only [CNF.recover, hd, hc]
  unfold readWitness
  dsimp only
  congr 1
  funext v
  by_cases h : v ∈ J
  · simp only [CNF.combined, h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [CNF.combined, h, ↓reduceDIte, ↓reduceIte]
    exact ext ⟨v, h⟩

end RegionSearch
end Cslib.Complexity.OCT
