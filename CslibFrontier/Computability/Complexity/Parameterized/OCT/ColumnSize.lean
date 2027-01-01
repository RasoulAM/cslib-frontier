/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MonomialTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Bit length of an ordered shadow column

Each product contributes to one row, and truncating jets cannot increase
the sum of absolute coefficients. Bound that sum across all rows after each
label. The row count enters only when storing the whole column alongside
the unary degree.

## Main results

* `Cslib.Complexity.OCT.Coefficients.column_lookup` recovers a typed row from
  its multiplicity key, even when the stored coefficient list is empty.
* `Cslib.Complexity.OCT.Coefficients.column_size` bounds the encoded length of
  the degree and the entire column, including keys and padded coefficients.
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Shadow Turing.MultiTapeTM

variable {U S : Type*} [DecidableEq S] {n j : ℕ}

/-- A pair of lists of signed binary coefficients, framing the first list before
appending the second. Both lists keep their original padding. -/
abbrev encFormPair : (List ℤ × List ℤ) ↪ List Bool :=
  encProd (encList encIntBin) (encList encIntBin)

/-- A pair in the Cartesian product of the two multiplicity enumerations. -/
abbrev Key := List ℕ × List ℕ

/-- Frame the left list of unary multiplicities, then append the right list. -/
abbrev encKey : Key ↪ List Bool := encProd (encList encUnary) (encList encUnary)

/-- A framed list of entries, each a framed key followed by a list of signed binary integers. -/
abbrev encColumn : List (Key × List ℤ) ↪ List Bool :=
  encList (encProd encKey (encList encIntBin))

/-- The two multiplicity vectors in the given variable order. -/
@[expose] def rowCode (e : Fin n ≃ S) (r : Row S S j) : Key :=
  (code (List.ofFn e) r.1, code (List.ofFn e) r.2)

variable [Fintype S]

/-- Store one coefficient list per monomial pair in the order of the two enumerations.
The key precedes its coefficient list, including all trailing zeros. -/
@[expose] def column (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ) (j : ℕ)
    (us : List U) : List (Key × List ℤ) :=
  let xs := List.ofFn e
  (monomials xs j ×ˢ monomials xs j).map fun r => (rowCode e r, build xs xs d a b j us r)

/-- Reading any row by its multiplicities recovers the entire list, including padding. -/
theorem column_lookup (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ) (us : List U)
    (r : Row S S j) :
    (column e d a b j us).lookup (rowCode e r) =
      some (build (List.ofFn e) (List.ofFn e) d a b j us r) := by
  let xs := List.ofFn e
  let rows := monomials xs j ×ˢ monomials xs j
  have hx (s : S) : s ∈ xs := List.mem_ofFn.mpr (e.surjective s)
  have hr : r ∈ rows := List.mem_product.mpr ⟨mem_monomials hx _, mem_monomials hx _⟩
  have hi : Function.Injective (rowCode e (j := j)) :=
    (code_injective hx).prodMap (code_injective hx)
  simpa only [List.map_map, Function.comp_def, List.lookup_graph (fun q => q) hr, Option.map_some,
    column] using List.lookup_map_of_injective hi (build xs xs d a b j us)
      (rows.map fun q => (q, q)) r

open Cslib.ForMathlib.Polynomial.CoeffList (sumJet mulJet) in
private theorem build_cons_norm {xs : List S} (hx : ∀ s, s ∈ xs)
    (d : ℕ) (a b : U → S → List ℤ) (j : ℕ) (u : U) (us : List U) :
    ∑ r, polyNorm1 (build xs xs d a b (j + 1) (u :: us) r) ≤
      (∑ s, polyNorm1 (a u s)) * (∑ t, polyNorm1 (b u t)) *
        ∑ q, polyNorm1 (build xs xs d a b j us q) := by
  have addition (J : ℕ) (f : S × S × Row S S j → List ℤ) :
      polyNorm1 (sumJet J Finset.univ f) ≤ ∑ i, polyNorm1 (f i) := by
    simp only [polyNorm1, sumJet, List.map_map, Function.comp_def, List.sum_map_range_eq_sum_range]
    refine le_trans (Finset.sum_le_sum fun k _ => Int.natAbs_sum_le _ _) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := (polyNorm1_truncZJet J (f i)).le.trans (polyNorm1_take_le _ _)
    simpa only [polyNorm1, truncZJet, ForMathlib.Polynomial.CoeffList.truncJet,
      List.map_map, Function.comp_def, List.sum_map_range_eq_sum_range] using ht
  have product (J : ℕ) (v w : List ℤ) :
      polyNorm1 (mulJet J v w) ≤ polyNorm1 v * polyNorm1 w :=
    (polyNorm1_mulZJet_le J v w).trans
      (Nat.mul_le_mul (polyNorm1_take_le _ _) (polyNorm1_take_le _ _))
  simp only [build_cons xs xs hx hx]
  refine le_trans (Finset.sum_le_sum fun r _ => addition _ _) ?_
  -- Summing over output rows first counts each input triple exactly once.
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  simp only [apply_ite polyNorm1, polyNorm1_nil, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  gcongr with s t x y
  exact (product _ _ _).trans (Nat.mul_le_mul_right _ (product _ _ _))

private theorem build_norm {B : ℕ} {xs : List S} (hx : ∀ s, s ∈ xs)
    (d : ℕ) {a b : U → S → List ℤ} (j : ℕ) (us : List U)
    (ha : ∀ u ∈ us, ∀ i, (encList encIntBin (a u i)).length ≤ B)
    (hb : ∀ u ∈ us, ∀ i, (encList encIntBin (b u i)).length ≤ B) :
    ∑ r, polyNorm1 (build xs xs d a b j us r) ≤
      (2 ^ (Fintype.card S + 2 * B) * 2 ^ (Fintype.card S + 2 * B)) ^ j := by
  have factor (v : S → List ℤ) (hv : ∀ i, (encList encIntBin (v i)).length ≤ B) :
      ∑ i, polyNorm1 (v i) ≤ 2 ^ (Fintype.card S + 2 * B) := by
    calc
      _ ≤ ∑ _i : S, 2 ^ (2 * B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (polyNorm1_le_two_pow_encList _).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (hv i)))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_add]
        exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  induction j generalizing us with
  | zero =>
    simp [Fintype.sum_prod_type, Sym.eq_nil_of_card_zero, build_zero]
  | succ j ih =>
    cases us with
    | nil => simp [build_nil]
    | cons u us =>
      rw [pow_succ']
      simp only [List.forall_mem_cons] at ha hb
      exact (build_cons_norm hx d a b j u us).trans
        (Nat.mul_le_mul (Nat.mul_le_mul (factor _ ha.1) (factor _ hb.1)) (ih us ha.2 hb.2))

/-- Encoded state size allowance for `n` variables, truncation parameter `d`, and level `j`.
Here `B` bounds both the individual input lengths and the number of monomials. -/
abbrev columnSizeBound (n d j B : ℕ) : ℕ :=
  let L := n * (2 * j + 1)
  let V := (j * (d + d) + 1) * (2 * (2 * (n + 2 * B) * j + 2) + 1)
  2 * j + 1 + B * B * (2 * (2 * (2 * L + 1 + L) + 1 + V) + 1)

/-- A common bound for the input words of the labels in `us` and the number of
monomials controls the size of the state at degree `j`. Truncating products
cannot increase the norm, even if the input degrees exceed `d`. -/
theorem column_size {d B : ℕ} (e : Fin n ≃ S) {a b : U → S → List ℤ} (us : List U)
    (ha : ∀ u ∈ us, ∀ i, (encList encIntBin (a u i)).length ≤ B)
    (hb : ∀ u ∈ us, ∀ i, (encList encIntBin (b u i)).length ≤ B)
    (hB : (n + j - 1).choose j ≤ B) :
    (encProd encUnary encColumn (j, column e d a b j us)).length ≤ columnSizeBound n d j B := by
  unfold columnSizeBound
  let L := n * (2 * j + 1)
  let xs := List.ofFn e
  have hx (x : S) : x ∈ xs := List.mem_ofFn.mpr (e.surjective x)
  have hm : (monomials xs j).length ≤ B := by
    rw [← length_codes, codes_eq e, List.length_map] at hB
    exact hB
  have hcode (r : Sym S j) : (encList encUnary (code xs r)).length ≤ L := by
    simpa only [xs, L, List.length_ofFn] using length_encList_code_le xs r
  simp only [Encoding.length_encProd, encUnary_apply, List.length_replicate]
  apply Nat.add_le_add_left
  apply length_encList_le_mul
  · rw [column, List.length_map, List.length_product]
    exact Nat.mul_le_mul hm hm
  intro entry hentry
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hentry
  simp only [Encoding.length_encProd, encKey, rowCode]
  apply Nat.add_le_add
  · gcongr
    all_goals exact hcode _
  have h := build_norm hx d j us ha hb
  rw [← Fintype.card_congr e, Fintype.card_fin, ← pow_add, ← two_mul, ← pow_mul] at h
  have hr := Finset.single_le_sum (f := fun q => polyNorm1 (build xs xs d a b j us q))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  exact (length_encList_encIntBin_le_of_polyNorm1_le (hr.trans h)).trans
    (Nat.mul_le_mul_right _ (length_build_le xs xs d a b j us r))

end Cslib.Complexity.OCT.Coefficients
