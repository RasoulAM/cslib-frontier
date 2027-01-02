/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ShadowOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Returning OCT regions to the original vertex numbering

Lifting a region from a retained set to the original vertices preserves both the
order of the vertices in each region and the lexicographic order of the regions.
Read the original positions from the same table for every region.

## Main results

* `Cslib.Complexity.OCT.Layers.computableInPolyTime_lift` computes the numbered
  columns of the lifted family by table lookup on a deterministic multitape machine.
-/

namespace Cslib.Complexity.OCT.Layers

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Replace local indices in the ordered columns by the corresponding unary
entries of the retained vertex table. The inclusion preserves the order before
the entries are attached, so even repeated entries need no special treatment. -/
public theorem computableInPolyTime_lift {α : Type} {enc : α ↪ List Bool}
    {H : α → Type*} [∀ x, LinearOrder (H x)] (v : ∀ x, H x → ℕ)
    (Z : ∀ x, Finset (H x)) (F : ∀ x, Finset (Finset ↥(Z x)))
    (hp : ComputableInPolyTime (fun x =>
      (List.ofFn (Fintype.orderIsoFinOfCardEq ↥(Z x) rfl).toEquiv).map (fun a => v x a.val))
      enc (encList encUnary))
    (hf : ComputableInPolyTime (fun x => (columns (F x)).map
      (tag fun a => ((Fintype.orderIsoFinOfCardEq ↥(Z x) rfl).symm a).val)) enc encFamily) :
    ComputableInPolyTime (fun x =>
      (columns ((F x).image fun J => J.map (Function.Embedding.subtype _))).map (tag (v x)))
      enc encFamily := by
  let table (x : α) :=
    (List.ofFn (Fintype.orderIsoFinOfCardEq ↥(Z x) rfl).toEquiv).map (fun a => v x a.val)
  have lookup : ComputableInPolyTime (fun p : α × List ℕ =>
      p.2.map fun i => (table p.1).getD i 0)
      (encProd enc (encList encUnary)) (encList encUnary) :=
    mapWithInput (f := fun p i => (table p.1).getD i 0) (snd _ _)
      (listGetDWithInput (hp.comp' ((fst _ _).comp' (fst _ _))) (snd _ _) 0)
  refine (mapWithInput (f := fun x l => l.map fun i => (table x).getD i 0) hf lookup).of_enc_eq
    fun x => congrArg encFamily ?_
  let e : ↥(Z x) ↪ H x := Function.Embedding.subtype _
  have hs (J : Finset ↥(Z x)) :
      (J.map e).sort (· ≤ ·) = (J.sort (· ≤ ·)).map e :=
    (StrictMonoOn.map_finsetSort e J (fun _ _ _ _ h => h)).symm
  have order : columns ((F x).image (Finset.map e)) = (columns (F x)).map (Finset.map e) := by
    refine List.Pairwise.eq_of_mem_iff
      (r := InvImage (· < ·) (fun Y : Finset (H x) => Y.sort (· ≤ ·)))
      (pairwise_columns _) ((pairwise_columns _).map _ ?_) ?_
    · intro J K h
      change (J.map e).sort (· ≤ ·) < (K.map e).sort (· ≤ ·)
      rw [hs, hs]
      exact List.map_lt (fun _ _ h' => h') h
    · intro Y
      simp only [mem_columns, List.mem_map, Finset.mem_image]
  rw [order, List.map_map, List.map_map]
  apply List.map_congr_left
  intro J _
  simp only [Function.comp_apply, tag, hs, table, List.map_map, List.map_ofFn,
    Function.comp_def, List.getD_ofFn, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply,
    e, Function.Embedding.subtype_apply]

end Cslib.Complexity.OCT.Layers
