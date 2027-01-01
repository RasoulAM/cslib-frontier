/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyTransfer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Complexity.Parameterized.OCT.MatrixTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement
import CslibFrontier.Foundations.Data.List.ArgMin
import Mathlib.Data.List.GetD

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
* `Cslib.Complexity.OCT.Pivot.exists_computableInPolyTime_run` computes a list
  representing the selected labels when the candidate codes, crossed entries,
  step count and degree bound are available in polynomial time.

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

private def extend {β : Type*} (d : ℕ) (l xs : List β) (w : β → OrderDual ℕ) : List β :=
  let stop := OrderDual.toDual ((xs.length + 1) * d + 1)
  xs ++ ((l.argmax w).filter (fun e => decide (w e ≠ stop))).toList

private def grow (A : ι → ρ → List ℤ) (d : ℕ) (l xs : List (ι × ρ)) :=
  extend d l xs (score A d xs)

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

open Cslib.ForMathlib.Polynomial.CoeffList in
-- The determinant algorithm truncates the entries before evaluating the minor.
-- Two equal first coordinates still give equal rows after this truncation.
private theorem nodup_of_score {A : ι → ρ → List ℤ} {e : ι × ρ}
    (h : score A d xs e ≠ OrderDual.toDual ((xs.length + 1) * d + 1)) :
    ((xs ++ [e]).map Prod.fst).Nodup := by
  let M := block A (xs ++ [e])
  let T := M.map (truncJet (d + 1))
  have rep := Determinant.rep_det (Equiv.refl _) (d := d) (A := T) (M := T.map ofCoeffList)
    (fun _ _ => rfl) (fun i j => by
      simpa only [T, Matrix.map_apply, length_truncJet, Nat.add_sub_cancel] using
        natDegree_ofCoeffList_le (T i j))
  simp only [T, Determinant.det_truncJet] at rep
  apply List.pairwise_iff_getElem.mpr
  simp only [List.length_map, List.getElem_map]
  intro i j hi hj hij he
  have hz : (T.map ofCoeffList).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.ne_of_lt hij)
    funext k
    simp only [T, M, Matrix.map_apply, block, List.get_eq_getElem, he]
  apply h
  change OrderDual.toDual ((Determinant.det (Equiv.refl _) d M).findIdx (· != 0)) = _
  simp only [first_zero (rep.trans hz), Determinant.length_det, List.length_append,
    List.length_singleton]

private theorem grow_spec (n d : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) :
    let ys := (grow A d l)^[n] []
    ys ⊆ l ∧ (ys.map Prod.fst).Nodup := by
  induction n with
  | zero => exact ⟨List.nil_subset _, List.nodup_nil⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (grow A d l)^[n] [] = ys at ih ⊢
    simp only [grow, extend]
    cases h : (l.argmax (score A d ys)).filter
        (fun e => decide (score A d ys e ≠ OrderDual.toDual ((ys.length + 1) * d + 1))) with
    | none => simpa only [Option.toList_none, List.append_nil] using ih
    | some e =>
      obtain ⟨hm, hs⟩ := Option.filter_eq_some_iff.mp h
      exact ⟨List.append_subset.mpr ⟨ih.1, by simpa using List.argmax_mem hm⟩,
        nodup_of_score (of_decide_eq_true hs)⟩

/-- Every selected label comes from the input list, even when the entries
are truncated or the list omits some crossed pairs. -/
theorem run_subset [DecidableEq ι] (n d : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) :
    run n d l A ⊆ (l.map Prod.fst).toFinset :=
  fun _ h => List.mem_toFinset.mpr
    (List.map_subset Prod.fst (grow_spec n d l A).1 (List.mem_toFinset.mp h))

/-- Each step can add at most one label, even with truncated entries or repeated pairs. -/
theorem card_run_le [DecidableEq ι] (n d : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) :
    (run n d l A).card ≤ n := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', grow, extend, List.length_append]
    exact Nat.add_le_add ih Option.length_toList_le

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
  simp only [grow, extend, eq]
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

section Computation

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {code : β ↪ List Bool}

-- The incumbent is either absent or one of the candidates, so its code stays small.
private lemma best_poly {l : α → List β} {w : α → β → ℕ}
    (hl : ComputableInPolyTime l enc (encList code))
    (hw : ComputableInPolyTime (fun p : α × β => w p.1 p.2) (encProd enc code) encUnary) :
    ComputableInPolyTime (fun x => (l x).argmax fun a => OrderDual.toDual (w x a))
      enc (encSilentOption code) := by
  let step (x : α) := List.argAux (fun b c => w x b < w x c)
  have hs : ComputableInPolyTime (fun p : (α × Option β) × β => step p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encSilentOption code)) code) (encSilentOption code) := by
    have he (x : α) (a : Option β) (b : β) : step x a b =
        a.elim (some b) (fun c => if w x b < w x c then some b else some c) := by
      cases a <;> rfl
    simp_rw [he]
    polytime
  refine foldlWith_inv (step := step) id' hl (const none) hs
    (fun x a => ∀ b, a = some b → b ∈ l x) (by simp) ?_
    (size := fun x => (encList code (l x)).length + 1) (by growth_poly) ?_
  · rintro x (_ | c) b hb ha
    · simpa [step, List.argAux] using hb
    · have hc := ha c rfl
      by_cases h : w x b < w x c <;> simp [step, List.argAux, h, hb, hc]
  · exact fun x a ha => length_encOption_le code fun b h => length_le_encList_of_mem code (ha b h)

private def grade (read : β → β → List ℤ) (d : ℕ) (xs : List β) (e : β) : ℕ :=
  let ys := xs ++ [e]
  let minorAt (n : ℕ) := Determinant.det (Equiv.refl (Fin n)) d
    (fun i j => read (ys.getD i e) (ys.getD j e))
  (minorAt ys.length).findIdx (· != 0)

private lemma grade_poly {xs : α → List β} {e : α → β} {read : α → β → β → List ℤ}
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hx : ComputableInPolyTime xs enc (encList code)) (he : ComputableInPolyTime e enc code)
    (hr : ComputableInPolyTime (fun p : α × β × β => read p.1 p.2.1 p.2.2)
      (encProd enc (encProd code code)) (encList encIntBin)) :
    ComputableInPolyTime (fun x => grade (read x) (d x) (xs x) (e x)) enc encUnary := by
  let ys (x : α) := xs x ++ [e x]
  let cell (x : α) (i j : ℕ) := read x ((ys x).getD i (e x)) ((ys x).getD j (e x))
  have hy : ComputableInPolyTime ys enc (encList code) := by unfold ys; polytime
  have hc : ComputableInPolyTime (fun p : TableIndex α => cell p.ctx p.row p.col)
      (encTableIndex enc) (encList encIntBin) := by
    apply hr.comp' (g := fun p : TableIndex α =>
      (p.ctx, (ys p.ctx).getD p.row (e p.ctx), (ys p.ctx).getD p.col (e p.ctx)))
    polytime
  have hm := computableInPolyTime_det
    (fun x => (fun i j => cell x i j : Matrix (Fin (ys x).length) (Fin (ys x).length) (List ℤ)))
    (fun x => Equiv.refl _) (by polytime) hd (cell := cell) hc (fun _ _ _ => rfl)
  apply findIdxWithInput (pred := fun _ z => z != 0) hm
  polytime

omit [DecidableEq ι] [DecidableEq ρ] in
private lemma grade_eq (key : ι × ρ → β) (read : β → β → List ℤ)
    (ha : ∀ i ∈ l, ∀ j ∈ l, read (key i) (key j) = A i.1 j.2)
    (hs : xs ⊆ l) (e : ι × ρ) (he : e ∈ l) :
    OrderDual.toDual (grade read d (xs.map key) (key e)) = score A d xs e := by
  have sub : xs ++ [e] ⊆ l := List.append_subset.mpr ⟨hs, by simpa using he⟩
  unfold grade score
  rw [show xs.map key ++ [key e] = (xs ++ [e]).map key by simp]
  simp only [List.getD_map]
  let M (n : ℕ) : Matrix (Fin n) (Fin n) (List ℤ) :=
    fun i j => read (key ((xs ++ [e]).getD i e)) (key ((xs ++ [e]).getD j e))
  refine congrArg (fun n => OrderDual.toDual
    ((Determinant.det (Equiv.refl _) d (M n)).findIdx (· != 0)))
    (List.length_map (f := key) (as := xs ++ [e])) |>.trans ?_
  congr 3
  funext i j
  dsimp only [M]
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  exact ha _ (sub (List.getElem_mem _)) _ (sub (List.getElem_mem _))

private lemma extend_map {γ : Type*} (l xs : List γ) (key : γ → β) (w : β → OrderDual ℕ)
    (f : γ → OrderDual ℕ) (h : ∀ e ∈ l, w (key e) = f e) :
    extend d (l.map key) (xs.map key) w = (extend d l xs f).map key := by
  have best : (l.map key).argmax w = (l.argmax f).map key := by
    change (l.map key).argmin (OrderDual.ofDual ∘ w) = (l.argmin (OrderDual.ofDual ∘ f)).map key
    rw [← List.argmin_map_equiv]
    exact congrArg (Option.map key) (List.argmin_congr_mem l l (fun _ he => he)
      (fun e he => congrArg OrderDual.ofDual (h e he)))
  simp only [extend, best, List.map_append, List.length_map]
  cases he : l.argmax f with
  | none => rfl
  | some e =>
    have hm : e ∈ l := List.argmax_mem (by rw [he]; simp)
    simp only [Option.filter, Option.map_some, h e hm]
    split <;> rfl

private lemma extend_poly {l xs : α → List β} {w : α → β → ℕ} {d : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList code)) (hd : ComputableInPolyTime d enc encUnary)
    (hx : ComputableInPolyTime xs enc (encList code))
    (hw : ComputableInPolyTime (fun p : α × β => w p.1 p.2) (encProd enc code) encUnary) :
    ComputableInPolyTime
      (fun x => extend (d x) (l x) (xs x) (fun b => OrderDual.toDual (w x b)))
      enc (encList code) := by
  let best (x : α) := (l x).argmax fun a => OrderDual.toDual (w x a)
  have hb : ComputableInPolyTime best enc (encSilentOption code) := best_poly hl hw
  have he (x : α) : extend (d x) (l x) (xs x) (fun b => OrderDual.toDual (w x b)) =
      (best x).elim (xs x) fun a =>
        if w x a = ((xs x).length + 1) * d x + 1 then xs x else xs x ++ [a] := by
    unfold extend
    cases h : best x with
    | none => unfold best at h; simp [h]
    | some a =>
      unfold best at h
      rw [h]
      simp only [Option.filter, Option.elim_some, ne_eq, OrderDual.toDual_inj]
      split <;> simp_all
  simp_rw [he]
  polytime

/-- For a list of coded candidates, compute the sequence of pivot codes with ties
resolved in input order. A code need only support crossed entry lookup for candidates
in the list. Labels may depend on the instance, and need no computable equality test.
The first coordinates enumerate the result of the scan without repetitions. -/
theorem exists_computableInPolyTime_run {I P : α → Type} [∀ x, DecidableEq (I x)]
    (A : (x : α) → I x → P x → List ℤ) (l : (x : α) → List (I x × P x))
    (key : ∀ x, I x × P x → β) {d n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hl : ComputableInPolyTime (fun x => (l x).map (key x)) enc (encList code))
    {read : α → β → β → List ℤ}
    (hr : ComputableInPolyTime (fun p : α × β × β => read p.1 p.2.1 p.2.2)
      (encProd enc (encProd code code)) (encList encIntBin))
    (ha : ∀ x, ∀ i ∈ l x, ∀ j ∈ l x, read x (key x i) (key x j) = A x i.1 j.2) :
    ∃ ys : (x : α) → List (I x × P x),
      ComputableInPolyTime (fun x => (ys x).map (key x)) enc (encList code) ∧
      ∀ x, ys x ⊆ l x ∧ ((ys x).map Prod.fst).Nodup ∧
        ((ys x).map Prod.fst).toFinset = run (n x) (d x) (l x) (A x) := by
  let L (x : α) := (l x).map (key x)
  let step (x : α) (xs : List β) :=
    extend (d x) (L x) xs (fun e => OrderDual.toDual (grade (read x) (d x) xs e))
  have hs : ComputableInPolyTime (fun p : α × List β => step p.1 p.2)
      (encProd enc (encList code)) (encList code) := by
    apply extend_poly (w := fun p : α × List β => grade (read p.1) (d p.1) p.2)
      (hl.comp' (fst _ _)) (hd.comp' (fst _ _)) (snd _ _)
    apply grade_poly (read := fun p : (α × List β) × β => read p.1.1) (by polytime)
      (by polytime) (by polytime)
    exact hr.comp' (g := fun p : ((α × List β) × β) × β × β =>
      (p.1.1.1, p.2)) (by polytime)
  have hlen (x : α) (xs : List β) : (encList code (step x xs)).length ≤
      (encList code xs).length + (2 * (encList code (L x)).length + 1) := by
    unfold step extend
    dsimp only
    cases h : (L x).argmax (fun e => OrderDual.toDual (grade (read x) (d x) xs e)) with
    | none => simp
    | some a =>
      have hm : a ∈ L x := List.argmax_mem (by rw [h]; simp)
      simp only [Option.filter]
      split
      · rw [Option.toList_some, length_encList_append_singleton]
        exact Nat.add_le_add_left (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (length_le_encList_of_mem code hm)) _) _
      · simp
  have hc := iterateWithInput_of_bounded_growth (step := step) hn (const []) hs
    (growth := fun x => 2 * (encList code (L x)).length + 1) ⟨by growth_poly, hlen⟩
  let Y (x : α) (i : ℕ) := (grow (A x) (d x) (l x))^[i] []
  have spec (x : α) (i : ℕ) := grow_spec i (d x) (l x) (A x)
  have inv (x : α) (i : ℕ) : (step x)^[i] [] = (Y x i).map (key x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show Y x (i + 1) = grow (A x) (d x) (l x) (Y x i) from
        Function.iterate_succ_apply' _ _ _, Function.iterate_succ_apply', ih]
      exact extend_map _ _ _ _ _ (grade_eq _ _ (ha x) (spec x i).1)
  refine ⟨fun x => Y x (n x), hc.of_enc_eq (fun x => ?_),
    fun x => ⟨(spec x _).1, (spec x _).2, rfl⟩⟩
  exact congrArg (encList code) (inv x _).symm

end Computation

end Cslib.Complexity.OCT.Pivot
