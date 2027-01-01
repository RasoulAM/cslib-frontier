/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Layers
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnSize
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.Product
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Computing one layer of the OCT shadow selector

The caller supplies tagged lists of input forms in candidate order. Compute the
coefficient tables and read the row of one candidate in the column of another.
The integer pivot scan never repeats a candidate. Different candidates may
have the same tag.

## Main results

* `Cslib.Complexity.OCT.Layers.exists_computableInPolyTime_succ` gives a
  duplicate-free enumeration of precisely the next layer.
-/

public section

namespace Cslib.Complexity.OCT.Layers

open Coefficients Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

-- On nonempty input the first candidate gives both unary dimensions.
private theorem select_nonempty {α β : Type} {enc : α ↪ List Bool} {tagEnc : β ↪ List Bool}
    {S U : α → Type} [∀ x, DecidableEq (S x)] [∀ x, Fintype (S x)]
    [∀ x, LinearOrder (U x)] [∀ x, Fintype (U x)] {n j d : α → ℕ}
    (e : ∀ x, Fin (n x) ≃ S x) (tag : ∀ x, Finset (U x) → β)
    (a b : ∀ x, U x → S x → List ℤ)
    (hd : ComputableInPolyTime d enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length)
      (fun x => (n x + (j x + 1) - 1).choose (j x + 1))) :
    let xs := fun x => List.ofFn (e x)
    let layer := fun x => Layers.layer (xs x) (xs x) (d x) (a x) (b x)
    let candidates := fun x => Layers.columns (layer x (j x)).upShadow
    (∀ x, candidates x ≠ []) →
    ComputableInPolyTime (fun x => (candidates x).map fun Y =>
      (tag x Y, (Y.sort (· ≤ ·)).map fun u => List.ofFn fun i => (a x u (e x i), b x u (e x i))))
      enc (encList (encProd tagEnc (encList (encList encFormPair)))) →
    ∃ ys : ∀ x, List (Finset (U x)),
      ComputableInPolyTime (fun x => (ys x).map (tag x)) enc (encList tagEnc) ∧
      ∀ x, (ys x).Nodup ∧ (ys x).toFinset = layer x (j x + 1) := by
  intro xs layer candidates nonempty hrows
  have sizes (x : α) (Y : Finset (U x)) (h : Y ∈ candidates x) : Y.card = j x + 1 :=
    (layer_sized (xs x) (xs x) (d x) (a x) (b x) (j x)).upShadow
      (show Y ∈ (layer x (j x)).upShadow by
        simpa only [candidates, (columns_spec _).2] using List.mem_toFinset.mpr h)
  have rows := mapWithInput (f := fun _ p => p.2) hrows (snd enc _).snd'
  have first := listGetDWithInput rows (const 0) []
  have hk : ComputableInPolyTime (fun x => j x + 1) enc encUnary := by
    refine (length_list' first).of_enc_eq fun x => ?_
    have h := List.length_pos_iff.mpr (nonempty x)
    simp only [List.getD_eq_getElem, List.length_map, h, List.getElem_map,
      Finset.length_sort, sizes x _ (List.getElem_mem h)]
  have hn : ComputableInPolyTime n enc encUnary := by
    refine (length_list' (listGetDWithInput first (const 0) [])).of_enc_eq fun x => ?_
    have h := List.length_pos_iff.mpr (nonempty x)
    simp only [List.getD_eq_getElem, List.length_map, h, List.getElem_map,
      Finset.length_sort, sizes x _ (List.getElem_mem h), Nat.succ_pos, List.length_ofFn]
  let table (x : α) (Y : Finset (U x)) :=
    (tag x Y, column (e x) (d x) (a x) (b x) (j x + 1) (Y.sort (· ≤ ·)))
  have ht := computableInPolyTime_columns (j := fun x => j x + 1) e tag
    a b candidates hn hd hc sizes hrows
  let ms (x : α) := monomials (xs x) (j x + 1)
  let rs (x : α) := ms x ×ˢ ms x
  let entry := encProd (encProd tagEnc encColumn) encKey
  let key (x : α) := Prod.map (table x) (rowCode (e x) (j := j x + 1))
  let read (_ : α) (p q : (β × List (Key × List ℤ)) × Key) := (p.1.2.lookup q.2).getD []
  have hm := computableInPolyTime_codes hn hk hc
  have hr : ComputableInPolyTime (fun x => (rs x).map (rowCode (e x))) enc (encList encKey) := by
    have hp : ComputableInPolyTime (fun x => codes (n x) (j x + 1) ×ˢ codes (n x) (j x + 1))
        enc (encList encKey) := by
      simp only [SProd.sprod, List.product]
      polytime
    simp only [codes_eq (e _), ForMathlib.List.product_map_map] at hp
    exact hp
  have hsteps : ComputableInPolyTime (fun x => (rs x).toFinset.card) enc encUnary := by
    have nd (x : α) : (ms x).Nodup := nodup_monomials _ _
    have counts (x : α) : (rs x).toFinset.card = (rs x).length :=
      List.toFinset_card_of_nodup ((nd x).product (nd x))
    simpa only [List.length_map, counts] using length_list' hr
  have hkeys : ComputableInPolyTime (fun x => (candidates x ×ˢ rs x).map (key x))
      enc (encList entry) := by
    change ComputableInPolyTime (fun x => (candidates x).map (table x)) enc
      (encList (encProd tagEnc encColumn)) at ht
    simp only [key, ← ForMathlib.List.product_map_map]
    simp only [SProd.sprod, List.product]
    polytime
  have hread : ComputableInPolyTime
      (fun p => read p.1 p.2.1 p.2.2) (encProd enc (encProd entry entry)) (encList encIntBin) := by
    have h := snd enc (encProd entry entry)
    exact (listLookup_with h.fst'.fst'.snd' h.snd'.snd').optionGetDWithInput (const [])
  obtain ⟨ys, hy, he⟩ := Pivot.exists_computableInPolyTime_run
    (fun x (Y : Finset (U x)) => build (xs x) (xs x) (d x) (a x) (b x) (j x + 1) (Y.sort (· ≤ ·)))
    (fun x => candidates x ×ˢ rs x) key hsteps (unary_mul' hk (unary_add' hd hd)) hkeys
    (read := read) hread (fun _ _ _ _ _ => by
      simp only [key, Prod.map, table, read, column_lookup, Option.getD_some, xs])
  refine ⟨fun x => (ys x).map Prod.fst, ?_, fun x => ⟨(he x).2.1, ?_⟩⟩
  · simpa only [List.map_map, Function.comp_def, key, Prod.map, table] using
      mapWithInput (f := fun _ p => p.1.1) hy (snd enc entry).fst'.fst'
  · unfold layer
    rw [layer_succ]
    exact (he x).2.2

/-- Compute the next layer from tagged input forms in pivot order. Only the
truncation parameter needs its own unary machine. An empty candidate list gives
an empty result. The selected sets are distinct even if their tags coincide. -/
theorem exists_computableInPolyTime_succ {α β : Type} {enc : α ↪ List Bool} {tagEnc : β ↪ List Bool}
    {S U : α → Type} [∀ x, DecidableEq (S x)] [∀ x, Fintype (S x)]
    [∀ x, LinearOrder (U x)] [∀ x, Fintype (U x)] {n j d : α → ℕ}
    (e : ∀ x, Fin (n x) ≃ S x) (tag : ∀ x, Finset (U x) → β)
    (a b : ∀ x, U x → S x → List ℤ)
    (hd : ComputableInPolyTime d enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length)
      (fun x => (n x + (j x + 1) - 1).choose (j x + 1))) :
    let xs := fun x => List.ofFn (e x)
    let layer := fun x => Layers.layer (xs x) (xs x) (d x) (a x) (b x)
    let candidates := fun x => Layers.columns (layer x (j x)).upShadow
    ComputableInPolyTime (fun x => (candidates x).map fun Y =>
      (tag x Y, (Y.sort (· ≤ ·)).map fun u => List.ofFn fun i => (a x u (e x i), b x u (e x i))))
      enc (encList (encProd tagEnc (encList (encList encFormPair)))) →
    ∃ ys : ∀ x, List (Finset (U x)),
      ComputableInPolyTime (fun x => (ys x).map (tag x)) enc (encList tagEnc) ∧
      ∀ x, (ys x).Nodup ∧ (ys x).toFinset = layer x (j x + 1) := by
  intro xs layer candidates hrows
  let X := {x // candidates x ≠ []}
  let sub : X ↪ List Bool := (Function.Embedding.subtype _).trans enc
  have proj : ComputableInPolyTime (fun x : X => x.val) sub enc := of_eq fun _ => rfl
  obtain ⟨ys, hy, hs⟩ := select_nonempty (α := X) (n := fun x => n x) (j := fun x => j x)
    (S := fun x => S x) (U := fun x => U x) (fun x => e x) (fun x => tag x)
    (fun x => a x) (fun x => b x) (hd.comp' proj)
    (hc.comp (g := Subtype.val) proj.polyBounded_length) (fun x => x.property) (hrows.comp' proj)
  let out (x : α) : List (Finset (U x)) := if h : candidates x = [] then [] else ys ⟨x, h⟩
  refine ⟨out, ?_, fun x => ?_⟩
  · have empty : ComputableInPolyTime (fun x => (candidates x).isEmpty) enc encBool := by
      simpa only [List.isEmpty_map] using (listIsEmpty' _).comp' hrows
    let input (x : α) : Option X := if h : candidates x = [] then none else some ⟨x, h⟩
    have hin : ComputableInPolyTime input enc (encSilentOption sub) := by
      have raw : ComputableInPolyTime (fun x => if (candidates x).isEmpty then none else some x)
          enc (encSilentOption enc) := by polytime
      refine raw.of_enc_eq fun x => ?_
      simp only [input, List.isEmpty_iff]
      split <;> rfl
    refine (hin.optionElimWithInput (const []) (body := fun _ y => (ys y).map (tag y))
      (hy.comp' (snd enc sub))).of_enc_eq fun x => ?_
    by_cases h : candidates x = [] <;> simp [input, out, h]
  · unfold out
    split
    next h =>
      have hempty : (layer x (j x)).upShadow = ∅ := by
        rw [← (columns_spec (layer x (j x)).upShadow).2, show columns _ = [] from h]
        rfl
      have hsub : layer x (j x + 1) ⊆ (layer x (j x)).upShadow := layer_succ_subset _ _ _ _ _ _
      rw [hempty] at hsub
      simp [Finset.subset_empty.mp hsub]
    next h => exact hs ⟨x, h⟩

end Cslib.Complexity.OCT.Layers
