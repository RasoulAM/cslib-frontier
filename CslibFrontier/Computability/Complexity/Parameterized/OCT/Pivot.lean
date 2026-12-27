/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyTransfer
import CslibFrontier.Computability.Complexity.Parameterized.OCT.Determinant
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement

/-!
# Selecting columns by integer polynomial minors

The elimination step at a pivot divides the other entries by a rational function.
Instead, append each candidate to the ordered pivot pairs and compute the resulting
determinant on the original coefficient lists. Each such determinant equals the
residual entry times the same nonzero factor. The first nonzero coefficient determines
the comparison at zero. The traversal can repeat entries and breaks ties by list order.

## Main results

* `Cslib.Complexity.OCT.Pivot.run_eq` identifies the integer computation with
  valued-field selection for any number of steps, including on a zero matrix.

## References

Adapted from SiliconRaven's [minor invariant][minors] and [pivot scan][scan].

[minors]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Minors.lean
[scan]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeSelection.lean
-/

public section

namespace Cslib.Complexity.OCT.Pivot

open Cslib.ForMathlib.Valuation Polynomial

variable {ι ρ R : Type*} {d : ℕ} {l xs : List (ι × ρ)}

-- The column labels index the first axis, so the matrix is transposed.
private def block (a : ι → ρ → R) (xs : List (ι × ρ)) :
    Matrix (Fin xs.length) (Fin xs.length) R :=
  fun i j => a (xs.get i).1 (xs.get j).2

private def minor [CommRing R] (a : ι → ρ → R) (xs : List (ι × ρ)) := (block a xs).det

private theorem singleton [CommRing R] (a : ι → ρ → R) (e : ι × ρ) :
    minor a [e] = a e.1 e.2 :=
  Matrix.det_fin_one _

private def score (A : ι → ρ → List ℤ) (d : ℕ) (xs : List (ι × ρ)) (e : ι × ρ) :
    OrderDual ℕ :=
  let M := block A (xs ++ [e])
  OrderDual.toDual ((Determinant.det (Equiv.refl _) d M).findIdx (· != 0))

private def grow (A : ι → ρ → List ℤ) (d : ℕ) (l xs : List (ι × ρ)) :=
  let w := score A d xs
  let stop := OrderDual.toDual ((xs.length + 1) * d + 1)
  xs ++ ((l.argmax w).filter (fun e => decide (w e ≠ stop))).toList

/-- Select at most `n` labels by appending a pair with earliest nonzero
coefficient in its bordered minor. The list `l` gives the tie order and
`d` bounds the degrees of the input entries. -/
def run [DecidableEq ι] (n d : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) : Finset ι :=
  (((grow A d l)^[n] []).map Prod.fst).toFinset

private theorem first_zero {A : List ℤ} (h : ofCoeffList A = 0) :
    A.findIdx (· != 0) = A.length := by
  apply List.findIdx_eq_length.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have he := congrArg (fun p : Polynomial ℤ => p.coeff i) h
  simpa [coeff_ofCoeffList, List.getD_eq_getElem?_getD, hi] using he

private theorem first_nonzero {A : List ℤ} {p : Polynomial ℤ} (h : ofCoeffList A = p)
    (hp : p ≠ 0) :
    A.findIdx (· != 0) = p.natTrailingDegree ∧ p.natTrailingDegree < A.length := by
  have lt := degree_ofCoeffList_lt A
  rw [h, degree_eq_natDegree hp] at lt
  have hl := (natTrailingDegree_le_natDegree p).trans_lt (WithBot.coe_lt_coe.mp lt)
  have read (i : ℕ) (hi : i < A.length) : A[i] = p.coeff i := by
    simp [← h, coeff_ofCoeffList, List.getD_eq_getElem?_getD, hi]
  refine ⟨(List.findIdx_eq hl).mpr ⟨?_, ?_⟩, hl⟩
  · simp [read _ hl, hp]
  · intro j hj
    simp [read j (hj.trans hl), coeff_eq_zero_of_lt_natTrailingDegree hj]

private theorem compare {A B : List ℤ} {p q : Polynomial ℤ}
    (ha : ofCoeffList A = p) (hb : ofCoeffList B = q) (len : A.length = B.length) :
    B.findIdx (· != 0) < A.findIdx (· != 0) ↔ atZero (toRatFunc p) < atZero (toRatFunc q) := by
  by_cases hp : p = 0
  · subst hp
    rw [first_zero ha, len]
    by_cases hq : q = 0
    · subst hq
      simp [first_zero hb]
    have hn : toRatFunc q ≠ 0 := by simpa using toRatFunc_injective.ne hq
    obtain ⟨he, ht⟩ := first_nonzero hb hq
    simp [he, ht, atZero.pos_iff.mpr hn]
  obtain ⟨he, ht⟩ := first_nonzero ha hp
  by_cases hq : q = 0
  · subst hq
    simp [he, first_zero hb, ← len, not_lt_of_ge ht.le]
  rw [he, (first_nonzero hb hq).1, atZero_compare_lt _ _ hp hq]

private theorem argmax_congr {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (l : List α) (f : α → β) (g : α → γ)
    (ord : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ g x < g y) :
    l.argmax f = l.argmax g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.argmax_cons, List.argmax_cons,
      ih (fun x hx y hy => ord x (by simp [hx]) y (by simp [hy]))]
    cases h : l.argmax g with
    | none => rfl
    | some p =>
      have hp : p ∈ l := List.argmax_mem (by rw [h]; simp)
      simp only [ord a (by simp) p (by simp [hp])]

variable {A : ι → ρ → List ℤ} {a : ι → ρ → Polynomial ℤ}
    {c : ι → ρ → RatFunc ℚ}

private def Tracks (a : ι → ρ → Polynomial ℤ) (l xs : List (ι × ρ))
    (c : ι → ρ → RatFunc ℚ) : Prop :=
  xs ⊆ l ∧ toRatFunc (minor a xs) ≠ 0 ∧
  ∀ ys : List (ι × ρ), ys ⊆ l →
    toRatFunc (minor a (xs ++ ys)) = toRatFunc (minor a xs) * minor c ys

private theorem grow_eq (rect : ∀ x ∈ l, ∀ y ∈ l, (x.1, y.2) ∈ l)
    (hd : ∀ e ∈ l, (a e.1 e.2).natDegree ≤ d)
    (ha : ∀ e ∈ l, ofCoeffList (A e.1 e.2) = a e.1 e.2)
    (h : Tracks a l xs c) :
    grow A d l xs = xs ++ ((l.argmax (fun e => atZero (c e.1 e.2))).filter
      (fun e => decide (atZero (c e.1 e.2) ≠ 0))).toList := by
  let F (e : ι × ρ) := Determinant.det (Equiv.refl _) d (block A (xs ++ [e]))
  have len (e : ι × ρ) : (F e).length = (xs.length + 1) * d + 1 := by
    simp [F, Determinant.length_det]
  have rep (e) (he : e ∈ l) : ofCoeffList (F e) = minor a (xs ++ [e]) := by
    let ys := xs ++ [e]
    have sub : ys ⊆ l := List.append_subset.mpr ⟨h.1, by simpa using he⟩
    have mem (i j : Fin ys.length) : ((ys.get i).1, (ys.get j).2) ∈ l :=
      rect _ (sub (ys.get_mem i)) _ (sub (ys.get_mem j))
    exact Determinant.rep_det (Equiv.refl _) (M := block a ys) (A := block A ys)
      (fun i j => ha _ (mem i j)) (fun i j => hd _ (mem i j))
  have val (e) (he : e ∈ l) :
      atZero (toRatFunc (minor a (xs ++ [e]))) = atZero (toRatFunc (minor a xs)) *
        atZero (c e.1 e.2) := by
    rw [h.2.2 [e] (by simpa using he), singleton, map_mul]
  have pos := atZero.pos_iff.mpr h.2.1
  have eq := argmax_congr l (score A d xs) (fun e => atZero (c e.1 e.2)) fun x hx y hy =>
    (compare (rep x hx) (rep y hy) ((len x).trans (len y).symm)).trans (by
      rw [val x hx, val y hy, mul_lt_mul_iff_right₀ pos])
  simp only [grow, eq]
  cases hm : l.argmax (fun e => atZero (c e.1 e.2)) with
  | none => rfl
  | some p =>
    have hp : p ∈ l := List.argmax_mem (by rw [hm]; simp)
    have hz : score A d xs p = OrderDual.toDual ((xs.length + 1) * d + 1) ↔
        atZero (c p.1 p.2) = 0 := by
      change (F p).findIdx (· != 0) = (xs.length + 1) * d + 1 ↔ _
      rw [← len p, ← mul_eq_zero_iff_left pos.ne', ← val p hp, atZero.zero_iff,
        map_eq_zero_iff toRatFunc toRatFunc_injective]
      by_cases hm : minor a (xs ++ [p]) = 0
      · simp [hm, first_zero ((rep p hp).trans hm)]
      obtain ⟨he, ht⟩ := first_nonzero (rep p hp) hm
      simp [hm, he, ht.ne]
    simp only [Option.filter, ne_eq, hz]

variable [DecidableEq ι] [DecidableEq ρ]

private theorem Tracks.step (rect : ∀ x ∈ l, ∀ y ∈ l, (x.1, y.2) ∈ l)
    (h : Tracks a l xs c) {p : ι × ρ} (hp : p ∈ l) (hn : c p.1 p.2 ≠ 0) :
    let f := fun e : ι × ρ => c e.1 e.2 - c e.1 p.2 / c p.1 p.2 * c p.1 e.2
    Tracks a l (xs ++ [p]) (readTable (l.map fun e => (e, f e))) := by
  intro f
  have he := h.2.2 [p] (by simpa using hp)
  rw [singleton] at he
  refine ⟨List.append_subset.mpr ⟨h.1, by simpa using hp⟩,
    he ▸ mul_ne_zero h.2.1 hn, fun ys sub => ?_⟩
  let M : Matrix (Fin (ys.length + 1)) (Fin (ys.length + 1)) (RatFunc ℚ) := block c (p :: ys)
  rw [List.append_assoc, List.singleton_append, h.2.2 _ (List.cons_subset.mpr ⟨hp, sub⟩),
    he, mul_assoc]
  unfold minor
  rw [ForMathlib.Matrix.det_eq_pivot_mul_schur M hn]
  congr 3
  ext i j
  have hij := rect _ (sub (ys.get_mem i)) _ (sub (ys.get_mem j))
  simp only [Matrix.of_apply, block, readTable, List.lookup_graph f hij, Option.getD_some]
  simp only [f, div_eq_mul_inv]
  rfl

private theorem iterate_eq (rect : ∀ x ∈ l, ∀ y ∈ l, (x.1, y.2) ∈ l)
    (hd : ∀ e ∈ l, (a e.1 e.2).natDegree ≤ d)
    (ha : ∀ e ∈ l, ofCoeffList (A e.1 e.2) = a e.1 e.2)
    (h : Tracks a l xs c) (n : ℕ) :
    (((grow A d l)^[n] xs).map Prod.fst).toFinset =
      (xs.map Prod.fst).toFinset ∪ pivots atZero l n c := by
  induction n generalizing xs c with
  | zero => simp [pivots]
  | succ n ih =>
    have step := grow_eq rect hd ha h
    rw [pivots]
    cases hp : l.argmax (fun e => atZero (c e.1 e.2)) with
    | none =>
      have fixed : grow A d l xs = xs := by simp [step, hp]
      simp [Function.iterate_fixed fixed]
    | some p =>
      have mem : p ∈ l := List.argmax_mem (by rw [hp]; simp)
      by_cases hn : atZero (c p.1 p.2) = 0
      · have fixed : grow A d l xs = xs := by simp [step, hp, hn, Option.filter]
        simp [hn, Function.iterate_fixed fixed]
      have next : grow A d l xs = xs ++ [p] := by simp [step, hp, hn, Option.filter]
      rw [Function.iterate_succ_apply, next, ih (h.step rect mem (atZero.ne_zero_iff.mp hn))]
      simp [hn]

/-- The integer computation gives exactly the labels selected by elimination
at zero, with ties resolved by the same entry list. The list need only be
closed under crossing a column with a row. No coefficient size bound is required. -/
theorem run_eq (n : ℕ) (rect : ∀ x ∈ l, ∀ y ∈ l, (x.1, y.2) ∈ l)
    (hd : ∀ e ∈ l, (a e.1 e.2).natDegree ≤ d)
    (ha : ∀ e ∈ l, ofCoeffList (A e.1 e.2) = a e.1 e.2) :
    run n d l A = pivots atZero l n (fun i j => toRatFunc (a i j)) := by
  have init : Tracks a l [] (fun i j => toRatFunc (a i j)) := by
    have h0 : minor a [] = 1 := Matrix.det_fin_zero
    refine ⟨List.nil_subset _, by rw [h0, map_one]; exact one_ne_zero, fun ys _ => ?_⟩
    rw [List.nil_append, h0, map_one, one_mul]
    exact toRatFunc.map_det _
  simpa [run] using iterate_eq rect hd ha init n

end Cslib.Complexity.OCT.Pivot
