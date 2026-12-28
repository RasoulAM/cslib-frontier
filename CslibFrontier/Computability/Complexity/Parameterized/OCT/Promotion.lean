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

## References

The order of promotion and the edge cases follow SiliconRaven's
[OCT/CNF.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/CNF.lean
-/

public section

namespace Cslib.Complexity.OCT.RegionSearch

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

variable [DecidableRel G.inside] [DecidableRel G.cross]
  [DecidableRel F.inside] [DecidableRel F.cross]
  (f : W ↪ W') (g : H ↪ H')
  (hw : F.w = G.w.map f) (hh : F.h = G.h.map g)
  (hi : ∀ x y, F.inside (f x) (f y) ↔ G.inside x y)
  (hc : ∀ x y, F.cross (f x) (g y) ↔ G.cross x y)
  (ho : ∀ x y, F.outside (g x) (g y) ↔ G.outside x y)
  (hb : ∀ y, F.base (g y) = G.base y)

include hh hi hc ho hb in
private theorem bad_map :
    CNF.bad F ∘ Prod.map (Prod.map f id) (Prod.map f id) = CNF.bad G := by
  have cm (v z : H) : g z ∈ CNF.component F (g v) ↔ z ∈ CNF.component G v := by
    rw [CNF.component, CNF.component, hh, List.toFinset_map,
      Finset.card_image_of_injective _ g.injective, ball_image G F g hh ho]
    simp
  funext ⟨⟨u, i⟩, w, j⟩
  apply Bool.eq_iff_iff.mpr
  simp [CNF.bad, hi, hh, List.any_eq_true, hc, cm, hb]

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

include hw hh hi hc ho hb in
/-- Injectively renaming both lists preserves the exact declared formula. Extra vertices
outside the images do not affect the generated clauses. -/
private theorem declare_map (k extra : ℕ) : declare F k extra = declare G k extra := by
  simp only [declare, formula_map G F f g hw hh hi hc ho hb, hw, List.length_map,
    PL.CNF.relabel_comp, List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd,
    id_eq, idxOf_map_of_injective f.injective]

end Reindex

variable {W H : Type*} (G : Instance W H) [DecidableEq H] (J : Finset H)

open CNF (promote)

/-- Erasing the membership proofs preserves the entire ordered query, even for
incomplete enumerations or repeated vertices. -/
theorem declare_promote [DecidableEq W] [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (k extra : ℕ) :
    declare (promote G J) k extra = declare (CNF.region G J) k extra := by
  let f : CNF.Region W J ↪ W ⊕ H :=
    (Function.Embedding.refl W).sumMap (Function.Embedding.subtype (· ∈ J))
  let g := Function.Embedding.subtype (· ∉ J)
  refine declare_map _ _ f g ?_ ?_ ?_ ?_ (fun _ _ => Iff.rfl) (fun _ => rfl) k extra
  · simp only [promote, CNF.region, List.map_append, List.map_map]
    exact congrArg (G.w.map Sum.inl ++ ·) (List.attachWith_map_val (f := Sum.inr) _).symm
  · exact (List.attachWith_map_subtype_val _).symm
  · rintro (u | v) (w | z) <;> rfl
  · rintro (u | z) v <;> rfl

end Cslib.Complexity.OCT.RegionSearch
