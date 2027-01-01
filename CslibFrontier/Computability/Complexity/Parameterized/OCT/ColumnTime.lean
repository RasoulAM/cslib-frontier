/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnSize
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.Product
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Ordered shadow columns on a deterministic multitape machine

A state records the degree and the preceding coefficient table. Processing the
labels backwards reproduces the recursive order of the exact jet calculation.

## Main results

* `Cslib.Complexity.OCT.Coefficients.computableInPolyTime_column` computes the
  whole ordered column from two input forms per label and a polynomial bound
  on the number of monomials at the requested level.
* `Cslib.Complexity.OCT.Coefficients.computableInPolyTime_columns` tabulates
  the columns of a family of equally sized candidates without changing its order.
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Cslib.ForMathlib.Polynomial.CoeffList (sumJet)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {S U : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

private theorem updateEntry_eq (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ)
    (j : ℕ) (u : U) (us : List U) (r : Shadow.Row S S (j + 1)) :
    updateEntry ((j + 1) * (d + d) + 1) d (List.ofFn fun i => a u (e i))
      (List.ofFn fun i => b u (e i)) (column e d a b j us) (rowCode e r) =
      build (List.ofFn e) (List.ofFn e) d a b (j + 1) (u :: us) r := by
  have full (s : S) : s ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective s)
  have nr : List.range n = (List.ofFn e).map fun s => (e.symm s).val := by
    rw [List.ofFn_eq_map, List.map_map, ← List.map_coe_finRange_eq_range]
    simp [Function.comp_def]
  have nd := List.nodup_ofFn.mpr e.injective
  have nm := nodup_monomials (List.ofFn e) j
  rw [build_cons _ _ full full]
  simp only [updateEntry, sumJet, column, List.length_ofFn, nr,
    Cslib.ForMathlib.List.product_map_map, List.map_map]
  apply congrArg (fun f => List.map f _)
  funext k
  rw [(nd.product (nd.product (nm.product nm))).sum_map_eq_sum_of_mem_iff
    (s := Finset.univ) (fun x => iff_of_true (List.mem_product.mpr ⟨full _,
      List.mem_product.mpr ⟨full _, List.mem_product.mpr
        ⟨mem_monomials full _, mem_monomials full _⟩⟩⟩) (Finset.mem_univ _))]
  refine Finset.sum_congr rfl ?_
  rintro ⟨s, t, q⟩ _
  simp only [Function.comp_apply, Prod.map, rowCode, bump_code, Equiv.apply_symm_apply,
    List.getD_ofFn, Prod.mk.injEq, (code_injective full).eq_iff]
  simp only [Prod.ext_iff]
  split <;> simp

private theorem iterate_eq (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ)
    (us : List U) {j : ℕ} (hj : j ≤ us.length) :
    let rows := us.map fun u => List.ofFn fun i => (a u (e i), b u (e i))
    (advance n d rows)^[j] (initial n) = (j, column e d a b j (us.take j).reverse) := by
  induction j with
  | zero =>
    simp [initial, column, monomials, SProd.sprod, List.product, rowCode, build_zero]
  | succ j ih =>
    intro rows
    have idx : j < rows.length := by
      simpa only [rows, List.length_map] using (show j < us.length from hj)
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    simp only [advance, Nat.min_eq_left (show j + 1 ≤ rows.length from idx),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx, Option.getD_some, codes_eq e,
      Cslib.ForMathlib.List.product_map_map,
      List.map_map, List.take_succ_eq_append_getElem (show j < us.length from hj),
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    apply congrArg (Prod.mk (j + 1))
    conv =>
      rhs
      unfold column
    apply congrArg (fun f => List.map f _)
    funext r
    simp only [rows, List.getElem_map, List.map_ofFn, Function.comp_def]
    exact congrArg (Prod.mk (rowCode e r)) (updateEntry_eq e d a b j _ _ r)

/-- Compute an ordered column on a deterministic multitape machine. Only the two
input forms per label are read, in the given variable order. Their encoded lengths
are bounded by the output of the row machine. The empty label list gives the constant column. -/
theorem computableInPolyTime_column {α : Type} {enc : α ↪ List Bool}
    {S U : α → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {n d : α → ℕ} (e : ∀ x, Fin (n x) ≃ S x)
    (a b : ∀ x, U x → S x → List ℤ) (us : ∀ x, List (U x))
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hrows : ComputableInPolyTime (fun x => (us x).map fun u =>
      List.ofFn fun i => (a x u (e x i), b x u (e x i))) enc
      (encList (encList encFormPair)))
    (hc : PolyBounded (fun x => (enc x).length)
      (fun x => (n x + (us x).length - 1).choose (us x).length)) :
    ComputableInPolyTime (fun x => column (e x) (d x) (a x) (b x) (us x).length (us x))
      enc encColumn := by
  have hj : ComputableInPolyTime (fun x => (us x).length) enc encUnary := by
    simpa only [List.length_map] using length_list' hrows
  let rows (x : α) := (us x).reverse.map fun u =>
    List.ofFn fun i => (a x u (e x i), b x u (e x i))
  have hr : ComputableInPolyTime rows enc
      (encList (encList encFormPair)) := by
    simpa only [rows, List.map_reverse] using listReverseWithInput hrows
  let B (x : α) := (encList (encList encFormPair) (rows x)).length +
    ((n x + (us x).length - 1).choose (us x).length + 1)
  have hB : PolyBounded (fun x => (enc x).length) B :=
    hr.polyBounded_length.add (hc.add (.const 1))
  let bound (x : α) := columnSizeBound (n x) (d x) (us x).length (B x)
  have size (x : α) (i : ℕ) (hi : i ≤ (rows x).length) :
      (encProd encUnary encColumn
        ((advance (n x) (d x) (rows x))^[i] (initial (n x)))).length ≤ bound x := by
    simp only [rows, List.length_map] at hi
    unfold rows
    rw [iterate_eq (e x) (d x) (a x) (b x) _ hi]
    rw [List.length_reverse] at hi
    have entry (u : U x) (hu : u ∈ ((us x).reverse.take i).reverse) (s : S x) :
        (encList encIntBin (a x u s)).length ≤ B x ∧
        (encList encIntBin (b x u s)).length ≤ B x := by
      obtain ⟨k, rfl⟩ := (e x).surjective s
      have hm : List.ofFn (fun t => (a x u (e x t), b x u (e x t))) ∈ rows x :=
        List.mem_map_of_mem (List.mem_of_mem_take (List.mem_reverse.mp hu))
      have hl := (length_le_encList_of_mem encFormPair
        (List.mem_ofFn.mpr ⟨k, rfl⟩)).trans (length_le_encList_of_mem (encList encFormPair) hm)
      simp only [encFormPair, Encoding.length_encProd] at hl
      unfold B encFormPair
      omega
    have hcount := length_codes_le (n x) hi
    rw [length_codes] at hcount
    refine (column_size (e x) _ (fun u hu s => (entry u hu s).1)
      (fun u hu s => (entry u hu s).2) (hcount.trans (Nat.le_add_left _ _))).trans ?_
    dsimp only [bound, columnSizeBound]
    gcongr
  have h := computableInPolyTime_iterate hn hd hr (L := bound) (by
    unfold bound columnSizeBound
    growth_poly) size
  have eq (x : α) :
      ((advance (n x) (d x) (rows x))^[(rows x).length] (initial (n x))).2 =
        column (e x) (d x) (a x) (b x) (us x).length (us x) := by
    unfold rows
    rw [List.length_map, iterate_eq (e x) (d x) (a x) (b x) _ le_rfl]
    dsimp only
    rw [List.take_length, List.reverse_reverse, List.length_reverse]
  simpa only [eq] using h

/-- Given the tagged input forms of candidates of a common cardinality, compute
their coefficient tables in polynomial time. Repeated candidates and repeated
tags are preserved. No encoding of the underlying label type is needed. -/
theorem computableInPolyTime_columns {α β : Type}
    {enc : α ↪ List Bool} {tagEnc : β ↪ List Bool}
    {S U : α → Type*} [∀ x, DecidableEq (S x)] [∀ x, Fintype (S x)] [∀ x, LinearOrder (U x)]
    {n j d : α → ℕ} (e : ∀ x, Fin (n x) ≃ S x) (tag : ∀ x, Finset (U x) → β)
    (a b : ∀ x, U x → S x → List ℤ) (candidates : ∀ x, List (Finset (U x)))
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length) (fun x => (n x + j x - 1).choose (j x)))
    (hcard : ∀ x, ∀ Y ∈ candidates x, Y.card = j x)
    (hrows : ComputableInPolyTime (fun x => (candidates x).map fun Y =>
      (tag x Y, (Y.sort (· ≤ ·)).map fun u => List.ofFn fun i => (a x u (e x i), b x u (e x i))))
      enc (encList (encProd tagEnc (encList (encList encFormPair))))) :
    ComputableInPolyTime (fun x => (candidates x).map fun Y =>
      (tag x Y, column (e x) (d x) (a x) (b x) (j x) (Y.sort (· ≤ ·))))
      enc (encList (encProd tagEnc encColumn)) := by
  let rows (x : α) (Y : Finset (U x)) :=
    (Y.sort (· ≤ ·)).map fun u => List.ofFn fun i => (a x u (e x i), b x u (e x i))
  let us (p : α × ℕ) := ((candidates p.1).getD p.2 ∅).sort (· ≤ ·)
  have src := fst enc encUnary
  let input (x : α) := (candidates x).map fun Y => (tag x Y, rows x Y)
  have project : ComputableInPolyTime (fun x => ((input x).map Prod.fst, (input x).map Prod.snd))
      enc (encProd (encList tagEnc) (encList (encList (encList encFormPair)))) := by
    polytime
  simp only [input, List.map_map, Function.comp_def] at project
  have ht := project.fst'
  have hr := project.snd'
  have hread := listGetDWithInput (hr.comp' src) (snd enc encUnary) []
  have hlen (p : α × ℕ) : (us p).length ≤ j p.1 := by
    simp only [us, Finset.length_sort]
    by_cases h : p.2 < (candidates p.1).length
    · rw [List.getD_eq_getElem _ _ h, hcard _ _ (List.getElem_mem h)]
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h), Finset.card_empty]
      exact Nat.zero_le _
  have hcol := computableInPolyTime_column (fun p : α × ℕ => e p.1)
    (fun p => a p.1) (fun p => b p.1) us (hn.comp' src) (hd.comp' src)
    (by
      refine hread.of_enc_eq fun p => ?_
      congr 1
      simpa only [us, rows, Finset.sort_empty, List.map_nil] using
        (List.getD_map (candidates p.1) ∅ (n := p.2) (rows p.1)).symm)
    (((hc.add (.const 1)).comp (g := Prod.fst) src.polyBounded_length).mono fun p => by
      simpa only [length_codes] using length_codes_le (n p.1) (hlen p))
  have hcount : ComputableInPolyTime (fun x => (candidates x).length) enc encUnary := by
    simpa only [List.length_map] using length_list' ht
  let col (x : α) (Y : Finset (U x)) :=
    column (e x) (d x) (a x) (b x) Y.card (Y.sort (· ≤ ·))
  simp only [us, Finset.length_sort] at hcol
  have hall := listTabulate (g := fun x => col x ∘ ((candidates x).getD · ∅)) hcount hcol
  refine ((zip tagEnc encColumn).comp' (ht.prod hall)).of_enc_eq fun x => ?_
  congr 1
  rw [← List.map_map, List.map_getD_range, List.zip_map']
  apply List.map_congr_left
  intro Y hY
  simp only [col, hcard _ _ hY]

end Cslib.Complexity.OCT.Coefficients
