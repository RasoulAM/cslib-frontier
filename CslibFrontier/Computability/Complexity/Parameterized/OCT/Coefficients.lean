/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Shadow
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Jet

/-!
# Computing shadow columns with integer coefficient lists

A row indexes two monomials of the same degree. Enumerate each symmetric power
one level at a time, removing duplicates at every level. For each label, store
one list per row before reading the table for the next label. A product of two
degree-`d` entries raises the degree budget by `d + d`.

## Main results

* `Cslib.Complexity.OCT.Coefficients.build_spec` identifies the entries read from
  the table with the corresponding coefficients of the product of linear forms.
* `Cslib.Complexity.OCT.Coefficients.map_coeff` commutes this calculation with
  a change of coefficient semiring.
* `Cslib.Complexity.OCT.Coefficients.coeff_norm` bounds the sum of the absolute
  coefficients across all rows.

## References

Adapted from SiliconRaven's [OCT/Coefficients.lean][original] and [OCT/TapeMonomials.lean][rows].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Coefficients.lean
[rows]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeMonomials.lean
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Polynomial Shadow

variable {U S T R K : Type*} {j d : ℕ}

/-- Enumerate multisets by adjoining one letter to a multiset from the previous level.
The input alphabet may contain repetitions. -/
@[expose] def monomials [DecidableEq S] (xs : List S) : (j : ℕ) → List (Sym S j)
  | 0 => [Sym.nil]
  | j + 1 =>
    let prev := monomials xs j
    (xs.flatMap fun x => prev.map (Sym.cons x)).dedup

/-- Each level enumerates without repetition, even if the alphabet repeats letters. -/
theorem nodup_monomials [DecidableEq S] (xs : List S) (j : ℕ) : (monomials xs j).Nodup := by
  cases j <;> simp [monomials, List.nodup_dedup]

/-- A complete alphabet generates every monomial, including the constant at level zero. -/
theorem mem_monomials [DecidableEq S] {xs : List S} (hx : ∀ x, x ∈ xs) (a : Sym S j) :
    a ∈ monomials xs j := by
  induction j with
  | zero => simp [monomials, Sym.eq_nil_of_card_zero a]
  | succ j ih =>
    obtain ⟨i, b, rfl⟩ := Sym.exists_eq_cons_of_succ a
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i, hx i, List.mem_map.mpr ⟨b, ih b, rfl⟩⟩)

/-- Choose a variable from each linear form and a row from the preceding level. -/
private abbrev Index (S T : Type*) (j : ℕ) := S × T × Row S T j

/-- The monomial pair receiving the product of the three chosen entries. -/
private def destination (i : Index S T j) : Row S T (j + 1) :=
  let (s, t, left, right) := i
  (Sym.cons s left, Sym.cons t right)

variable [DecidableEq S] [DecidableEq T]

/-- The contribution to a specified row, zero when either monomial differs. -/
private def term [Zero R] [Mul R] (a : S → R) (b : T → R) (prev : Row S T j → R)
    (r : Row S T (j + 1)) (i : Index S T j) : R :=
  if r = destination i then
    let (s, t, row) := i
    a s * b t * prev row
  else 0

variable [Fintype S] [Fintype T]

/-- Expand one coefficient update into contributions indexed by triples. -/
private theorem step_eq [AddCommMonoid R] [Mul R] (a : S → R) (b : T → R) (prev : Row S T j → R)
    (r : Row S T (j + 1)) :
    step a b prev r = ∑ i, term a b prev r i := by
  simp only [step, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type, term, destination]
  rfl

/-- Specializing the entries commutes with extracting a coefficient. -/
theorem map_coeff [Semiring R] [Semiring K] (φ : R →+* K) (a : U → S → R) (b : U → T → R)
    (j : ℕ) (us : List U) (r : Row S T j) :
    φ (Shadow.coeff a b j us r) =
      Shadow.coeff (fun u i => φ (a u i)) (fun u l => φ (b u l)) j us r := by
  induction j generalizing us with
  | zero => simp only [Shadow.coeff, Pi.single_apply]; split <;> simp
  | succ j ih =>
    cases us with
    | nil => simp [Shadow.coeff]
    | cons u us =>
      rw [Shadow.coeff, Shadow.coeff, step_eq, step_eq, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold term
      split <;> simp [ih]

/-- The product of the two linear forms increases the degree bound by at most twice `d`. -/
theorem coeff_degree [Semiring R] {a : U → S → R[X]} {b : U → T → R[X]}
    (ha : ∀ u i, (a u i).natDegree ≤ d) (hb : ∀ u i, (b u i).natDegree ≤ d)
    (j : ℕ) (us : List U) (r : Row S T j) :
    (Shadow.coeff a b j us r).natDegree ≤ j * (d + d) := by
  induction j generalizing us with
  | zero => simp only [Shadow.coeff, Pi.single_apply]; split <;> simp
  | succ j ih =>
    cases us with
    | nil => simp [Shadow.coeff]
    | cons u us =>
      rw [Shadow.coeff, step_eq, Nat.succ_mul, add_comm]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      unfold term
      split
      · exact natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add (ha u _) (hb u _))) (ih us _))
      · simp

private theorem step_norm (a : S → ℤ[X]) (b : T → ℤ[X]) (prev : Row S T j → ℤ[X]) :
    ∑ r, (step a b prev r).coeffNorm1 ≤
      (∑ s, (a s).coeffNorm1) * (∑ t, (b t).coeffNorm1) * ∑ q, (prev q).coeffNorm1 := by
  calc
    _ ≤ ∑ r, ∑ i, (term a b prev r i).coeffNorm1 := by
      simp_rw [step_eq]
      exact Finset.sum_le_sum fun r _ => coeffNorm1_sum_le _ _
    _ = ∑ i : Index S T j, (a i.1 * b i.2.1 * prev i.2.2).coeffNorm1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [term, apply_ite coeffNorm1, coeffNorm1_zero]
    _ ≤ ∑ i : Index S T j, (a i.1).coeffNorm1 * (b i.2.1).coeffNorm1 *
        (prev i.2.2).coeffNorm1 :=
      Finset.sum_le_sum fun _ _ => (coeffNorm1_mul_le _ _).trans
        (Nat.mul_le_mul_right _ (coeffNorm1_mul_le _ _))
    _ = _ := by
      rw [Finset.sum_mul_sum]
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Bound the entire column by multiplying the two input norm budgets once per label.
Each triple contributes to just one row, so the bound contains no row-count factor. -/
theorem coeff_norm {a : U → S → ℤ[X]} {b : U → T → ℤ[X]} {A B : ℕ}
    (ha : ∀ u, ∑ i, (a u i).coeffNorm1 ≤ A) (hb : ∀ u, ∑ i, (b u i).coeffNorm1 ≤ B)
    (j : ℕ) (us : List U) :
    ∑ r, (Shadow.coeff a b j us r).coeffNorm1 ≤ (A * B) ^ j := by
  induction j generalizing us with
  | zero => simp [Shadow.coeff, Pi.single_apply, apply_ite coeffNorm1, coeffNorm1_zero,
      coeffNorm1_one]
  | succ j ih =>
    cases us with
    | nil => simp [Shadow.coeff, coeffNorm1_zero]
    | cons u us =>
      rw [pow_succ']
      simp only [Shadow.coeff]
      exact (step_norm _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul (ha u) (hb u)) (ih us))

variable (xs : List S) (ys : List T)

open Cslib.ForMathlib.Polynomial.CoeffList in
/-- Compute one coefficient column, materializing each intermediate level. A missing
label at positive degree gives the zero column. -/
@[nospecialize] def build [Semiring R] (d : ℕ) (a : U → S → List R) (b : U → T → List R) :
    (j : ℕ) → List U → Row S T j → List R
  | 0, _ => fun r => if r = (Sym.nil, Sym.nil) then [1] else []
  | _ + 1, [] => fun _ => []
  | j + 1, u :: us =>
    let prev := build d a b j us
    let rows := monomials xs j ×ˢ monomials ys j
    let table := rows.map fun r => (r, prev r)
    let width := (j + 1) * (d + d) + 1
    fun r => sumJet width (Finset.univ ×ˢ Finset.univ ×ˢ rows.toFinset) fun i =>
      if r = destination i then
        let (s, t, row) := i
        mulJet width (mulJet (d + d + 1) (a u s) (b u t)) ((table.lookup row).getD [])
      else []

/-- Every level retains at most the prescribed jet width, including when the
label list ends before that level. -/
theorem length_build_le [Semiring R] (d : ℕ) (a : U → S → List R) (b : U → T → List R)
    (j : ℕ) (us : List U) (r : Row S T j) :
    (build xs ys d a b j us r).length ≤ j * (d + d) + 1 := by
  cases j with
  | zero => simp [build, Sym.eq_nil_of_card_zero r.1, Sym.eq_nil_of_card_zero r.2, Prod.ext_iff]
  | succ j => cases us <;> simp [build]

/-- The initial column has one entry and keeps its constant coefficient. -/
theorem build_zero [Semiring R] (d : ℕ) (a : U → S → List R) (b : U → T → List R)
    (us : List U) : build xs ys d a b 0 us (Sym.nil, Sym.nil) = [1] := by
  simp [build]

/-- With no label to process, a positive level has only empty entries. -/
theorem build_nil [Semiring R] (d : ℕ) (a : U → S → List R) (b : U → T → List R)
    (j : ℕ) (r : Row S T (j + 1)) : build xs ys d a b (j + 1) [] r = [] := by
  simp [build]

open Cslib.ForMathlib.Polynomial.CoeffList in
/-- For complete alphabets the next level sums over every preceding row.
The table lookup can be replaced by its entry without trimming either product. -/
theorem build_cons [Semiring R] (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (d : ℕ) (a : U → S → List R) (b : U → T → List R)
    (j : ℕ) (u : U) (us : List U) (r : Row S T (j + 1)) :
    build xs ys d a b (j + 1) (u :: us) r =
      let width := (j + 1) * (d + d) + 1
      sumJet width Finset.univ fun i : S × T × Row S T j =>
        let (s, t, q) := i
        if r = (Sym.cons s q.1, Sym.cons t q.2) then
          mulJet width (mulJet (d + d + 1) (a u s) (b u t)) (build xs ys d a b j us q)
        else [] := by
  have all (q : Row S T j) : q ∈ monomials xs j ×ˢ monomials ys j :=
    List.mem_product.mpr ⟨mem_monomials hx _, mem_monomials hy _⟩
  have full : (monomials xs j ×ˢ monomials ys j).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun q => List.mem_toFinset.mpr (all q)
  simp only [build, full, Finset.univ_product_univ]
  congr 1
  funext ⟨s, t, q⟩
  simp [destination, List.lookup_graph _ (all q)]

open Cslib.ForMathlib.Polynomial.CoeffList in
/-- Reading the table gives the polynomial shadow coefficient. Only the degrees
of the represented entries matter, regardless of input padding. -/
theorem build_spec [Semiring R] (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    {a : U → S → List R} {b : U → T → List R}
    (ha : ∀ u i, (ofCoeffList (a u i)).natDegree ≤ d)
    (hb : ∀ u i, (ofCoeffList (b u i)).natDegree ≤ d)
    (j : ℕ) (us : List U) (r : Row S T j) :
    ofCoeffList (build xs ys d a b j us r) =
      Shadow.coeff (fun u i => ofCoeffList (a u i)) (fun u i => ofCoeffList (b u i)) j us r := by
  induction j generalizing us with
  | zero => simp only [build, Shadow.coeff, Pi.single_apply]; split <;> simp [ofCoeffList_cons]
  | succ j ih =>
    cases us with
    | nil => simp [build_nil, coeff]
    | cons u us =>
      have deg := coeff_degree ha hb (j + 1) (u :: us) r
      rw [Shadow.coeff, step_eq] at deg ⊢
      rw [build_cons xs ys hx hy]
      refine ofCoeffList_sumJet ?_ (Nat.lt_succ_of_le deg)
      rintro ⟨s, t, q⟩ _
      by_cases hrow : r = (Sym.cons s q.1, Sym.cons t q.2) <;>
        simp only [term, destination, hrow, ↓reduceIte]
      · have h := natDegree_mul_le.trans (Nat.add_le_add (ha u s) (hb u t))
        refine ofCoeffList_mulJet (ofCoeffList_mulJet rfl rfl (Nat.lt_succ_of_le h))
          (ih us q) (Nat.lt_succ_of_le ?_)
        rw [Nat.succ_mul, add_comm]
        exact natDegree_mul_le.trans (Nat.add_le_add h (coeff_degree ha hb j us q))
      · simp

end Cslib.Complexity.OCT.Coefficients
