/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Data.List.GetD

/-!
# Algebraic operations and Lagrange interpolation for represented rings and fields

Pure executable ring and field operations (`Cslib.FieldOps`) on a raw carrier `α`, together with
homomorphism lawfulness (`FieldOps.RingLawful`, `FieldOps.Lawful`) and algebraic correctness of
Horner evaluation, pointwise Lagrange evaluation, and coefficient-list Lagrange interpolation.
Polynomial-time certificates (`FieldOps.IsPolyTime`) and the `ZMod p` instantiation
(`FieldOps.zmodOps`) live in `CslibFrontier/Computability/PolyTime/FieldOps.lean`.

## Main definitions

* `Cslib.FieldOps`, `Cslib.FieldOps.RingLawful`, `Cslib.FieldOps.Lawful`.
* `Cslib.FieldOps.listProd`, `Cslib.FieldOps.lagrangeEval`, `Cslib.FieldOps.padd`,
  `Cslib.FieldOps.paddImpl`, `Cslib.FieldOps.psmul`, `Cslib.FieldOps.pmulLinear`,
  `Cslib.FieldOps.peval`, `Cslib.FieldOps.basisNum`, `Cslib.FieldOps.basisDen`,
  `Cslib.FieldOps.interp`.

## Main results

* `Cslib.FieldOps.padd_eq_paddImpl`: unconditional `@[csimp]` refinement for `Cslib.FieldOps.padd`.
* `Cslib.FieldOps.RingLawful.ofCoeffList_interp`,
  `Cslib.FieldOps.RingLawful.eval_ofCoeffList_interp`,
  `Cslib.FieldOps.RingLawful.isUnit_toRing_basisDen`.
* `Cslib.FieldOps.Lawful.toField_lagrangeEval`,
  `Cslib.FieldOps.Lawful.eval_ofCoeffList_interp`.
-/

public section

namespace Cslib

open Finset Polynomial

/-- Executable arithmetic operations on a raw carrier `α` representing a commutative ring or finite
field, with a canonical normalizer `norm` and an enumeration `node : ℕ → α` of interpolation nodes
and challenge elements. -/
structure FieldOps (α : Type) where
  /-- Representative of the additive identity `0`. -/
  zero : α
  /-- Representative of the multiplicative identity `1`. -/
  one : α
  /-- Canonical normalizer sending equivalent representatives to a common value. -/
  norm : α → α
  /-- Multiplicative inverse on representatives (arbitrary on non-units). -/
  inv : α → α
  /-- Addition on representatives. -/
  add : α → α → α
  /-- Subtraction on representatives. -/
  sub : α → α → α
  /-- Multiplication on representatives. -/
  mul : α → α → α
  /-- Enumeration of interpolation nodes and challenge elements. -/
  node : ℕ → α

namespace FieldOps

section Ops

variable {α : Type}

/-- Product of a list of representatives, left-folded from `ops.one`. -/
@[expose] def listProd (ops : FieldOps α) (ls : List α) : α :=
  ls.foldl ops.mul ops.one

/-- Executable Lagrange interpolation of `(ops.node 0, ys[0]), …, (ops.node D, ys[D])` evaluated
at `z` using `ops`. -/
@[expose] def lagrangeEval (ops : FieldOps α) (D : ℕ) (z : α) (ys : List α) : α :=
  ((List.range (D + 1)).map fun u =>
    ops.mul (ys.getD u ops.zero)
      (ops.listProd ((List.range (D + 1)).map fun v =>
        if v = u then ops.one
        else ops.mul (ops.sub z (ops.node v)) (ops.inv (ops.sub (ops.node u) (ops.node v))))))
    |>.foldl ops.add ops.zero

/-- Coefficientwise sum of two constant-term-first polynomial coefficient lists. -/
@[expose] def padd (ops : FieldOps α) (P Q : List α) : List α :=
  (List.range (max P.length Q.length)).map fun k =>
    ops.add (P.getD k ops.zero) (Q.getD k ops.zero)

private def paddFastLoop (ops : FieldOps α) : List α → List α → List α → List α
  | [], [], acc => acc.reverse
  | a :: ps, [], acc => paddFastLoop ops ps [] (ops.add a ops.zero :: acc)
  | [], b :: qs, acc => paddFastLoop ops [] qs (ops.add ops.zero b :: acc)
  | a :: ps, b :: qs, acc => paddFastLoop ops ps qs (ops.add a b :: acc)

/-- Tail-recursive `@[csimp]` backend for `FieldOps.padd` that traverses each input list once,
performing `max P.length Q.length` `ops.add` calls instead of repeated `List.getD` indexing. -/
def paddImpl (ops : FieldOps α) (P Q : List α) : List α :=
  paddFastLoop ops P Q []

/-- Adding two nonempty polynomial coefficient lists adds their heads and tails. -/
theorem padd_cons_cons (ops : FieldOps α) (a b : α) (ps qs : List α) :
    ops.padd (a :: ps) (b :: qs) = ops.add a b :: ops.padd ps qs := by
  simp [padd, Nat.succ_max_succ, List.range_succ_eq_map, Function.comp_def]

/-- Adding `[]` on the left to a nonempty polynomial coefficient list adds `ops.zero` to each
entry. -/
theorem padd_nil_cons (ops : FieldOps α) (b : α) (qs : List α) :
    ops.padd [] (b :: qs) = ops.add ops.zero b :: ops.padd [] qs := by
  simp [padd, List.range_succ_eq_map, Function.comp_def]

/-- `ops.padd` distributes over `++` when the prefixes have equal length. -/
theorem padd_append_of_length_eq (ops : FieldOps α) {u1 u2 : List α}
    (hlen : u1.length = u2.length) (v1 v2 : List α) :
    ops.padd (u1 ++ v1) (u2 ++ v2) = ops.padd u1 u2 ++ ops.padd v1 v2 := by
  induction u1 generalizing u2 with
  | nil =>
    cases u2 with
    | nil => simp [padd]
    | cons _ _ => exact absurd hlen (by simp)
  | cons a u1 ih =>
    cases u2 with
    | nil => exact absurd hlen (by simp)
    | cons b u2 => simp only [List.cons_append, padd_cons_cons, ih (Nat.succ.inj hlen)]

/-- Adding `[]` on the left distributes over `++`. -/
theorem padd_nil_append (ops : FieldOps α) (u2 v2 : List α) :
    ops.padd [] (u2 ++ v2) = ops.padd [] u2 ++ ops.padd [] v2 := by
  induction u2 with
  | nil => simp [padd]
  | cons b u2 ih => simp only [List.cons_append, padd_nil_cons, ih]

private theorem paddFastLoop_eq (ops : FieldOps α) (P Q acc : List α) :
    paddFastLoop ops P Q acc = acc.reverse ++ ops.padd P Q := by
  induction P generalizing Q acc with
  | nil =>
    induction Q generalizing acc with
    | nil => simp [paddFastLoop, padd]
    | cons b qs ih => simp [paddFastLoop, ih, padd_nil_cons]
  | cons a ps ih =>
    cases Q with
    | nil =>
      rw [paddFastLoop, ih, List.reverse_cons, List.append_assoc]
      simp [padd, List.range_succ_eq_map, Function.comp_def]
    | cons b qs => simp [paddFastLoop, ih, padd_cons_cons]

/-- Unconditional `@[csimp]` refinement replacing `FieldOps.padd` with `FieldOps.paddImpl`. -/
@[csimp]
theorem padd_eq_paddImpl : @padd = @paddImpl := by
  funext α ops P Q
  simp [paddImpl, paddFastLoop_eq]

/-- Scaling a polynomial coefficient list by a ring element. -/
@[expose] def psmul (ops : FieldOps α) (c : α) (P : List α) : List α :=
  P.map fun a => ops.mul c a

/-- Multiplication of a polynomial coefficient list by `X - v`. -/
@[expose] def pmulLinear (ops : FieldOps α) (v : α) (P : List α) : List α :=
  (List.range (P.length + 1)).map fun k =>
    ops.sub ((ops.zero :: P).getD k ops.zero) (ops.mul v (P.getD k ops.zero))

/-- Horner evaluation of a constant-term-first polynomial coefficient list at `z`. -/
@[expose] def peval (ops : FieldOps α) (P : List α) (z : α) : α :=
  P.foldr (fun a acc => ops.add a (ops.mul z acc)) ops.zero

/-- The numerator `∏_{j < v.length, j ≠ i} (X - v_j)` of the `i`-th Lagrange basis polynomial. -/
@[expose] def basisNum (ops : FieldOps α) (v : List α) (i : ℕ) : List α :=
  (List.range v.length).foldl
    (fun P j => if j = i then P else ops.pmulLinear (v.getD j ops.zero) P) [ops.one]

/-- The denominator `∏_{j < v.length, j ≠ i} (v_i - v_j)` of the `i`-th Lagrange basis
polynomial. -/
@[expose] def basisDen (ops : FieldOps α) (v : List α) (i : ℕ) : α :=
  (List.range v.length).foldl
    (fun d j => if j = i then d else ops.mul d (ops.sub (v.getD i ops.zero) (v.getD j ops.zero)))
    ops.one

/-- Constant-term-first coefficient list of the Lagrange interpolant of `y` at explicit nodes
`v`. -/
@[expose] def interp (ops : FieldOps α) (v y : List α) : List α :=
  (List.range v.length).foldl (fun P i =>
    ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
      (ops.basisNum v i))) []

/-- Any predicate satisfied by `init` and every output of `op` holds on `ls.foldl op init`. -/
theorem foldl_closed {P : α → Prop} {op : α → α → α} {init : α}
    (hinit : P init) (hop : ∀ a b, P (op a b)) (ls : List α) :
    P (ls.foldl op init) := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons x ls ih => exact ih (hop init x)

/-- Any predicate satisfied by `ops.zero` and every output of `ops.add` holds on
`ops.lagrangeEval`. -/
theorem lagrangeEval_closed (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hadd : ∀ a b, P (ops.add a b)) (D : ℕ) (z : α) (ys : List α) :
    P (ops.lagrangeEval D z ys) :=
  foldl_closed hzero hadd _

/-- Length of `ops.padd`. -/
@[simp] theorem length_padd (ops : FieldOps α) (P Q : List α) :
    (ops.padd P Q).length = max P.length Q.length := by
  simp [padd]

/-- Length of `ops.psmul`. -/
@[simp] theorem length_psmul (ops : FieldOps α) (c : α) (P : List α) :
    (ops.psmul c P).length = P.length := by
  simp [psmul]

/-- Length of `ops.pmulLinear`. -/
@[simp] theorem length_pmulLinear (ops : FieldOps α) (v : α) (P : List α) :
    (ops.pmulLinear v P).length = P.length + 1 := by
  simp [pmulLinear]

/-- Every coefficient returned by `ops.padd` is an output of `ops.add`. -/
theorem mem_padd_closed (ops : FieldOps α) {P : α → Prop}
    (hadd : ∀ a b, P (ops.add a b)) (p q : List α) {a : α} (ha : a ∈ ops.padd p q) : P a := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  exact hadd _ _

/-- The basis numerator has one more coefficient than its number of linear factors. -/
theorem length_basisNum (ops : FieldOps α) (v : List α) (i : ℕ) :
    (ops.basisNum v i).length = if i < v.length then v.length else v.length + 1 := by
  have h (m : ℕ) : ((List.range m).foldl
      (fun P j => if j = i then P else ops.pmulLinear (v.getD j ops.zero) P) [ops.one]).length =
      if i < m then m else m + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hmi : m = i
      · subst hmi
        simpa using ih
      · simp only [hmi, ↓reduceIte, length_pmulLinear, ih]
        by_cases hm : i < m
        · simp [hm, Nat.lt_succ_of_lt hm]
        · simp [hm, show ¬ i < m + 1 by omega]
  exact h v.length

/-- Interpolation returns one coefficient per node, including any trailing zeros. -/
theorem length_interp (ops : FieldOps α) (v y : List α) : (ops.interp v y).length = v.length := by
  have h (m : ℕ) (hm : m ≤ v.length) : ((List.range m).foldl (fun P i =>
      ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
        (ops.basisNum v i))) []).length = if m = 0 then 0 else v.length := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        length_padd, length_psmul, length_basisNum, ih (by omega)]
      simp only [Nat.succ_ne_zero, show m < v.length by omega, ↓reduceIte]
      split <;> simp
  rw [interp, h _ le_rfl]
  split <;> omega

/-- Every coefficient returned by `ops.interp` is an output of `ops.add`. -/
theorem mem_interp_closed (ops : FieldOps α) {P : α → Prop}
    (hadd : ∀ a b, P (ops.add a b)) (v y : List α) {a : α} (ha : a ∈ ops.interp v y) : P a := by
  have h : ∀ w ∈ ops.interp v y, P w := by
    unfold interp
    refine (List.range v.length).foldlRecOn (motive := fun l : List α => ∀ w ∈ l, P w)
      _ (by simp) fun _ _ _ _ _ hw => ops.mem_padd_closed hadd _ _ hw
  exact h a ha

/-- The degree of the polynomial represented by `ops.interp v y` is strictly below `v.length`. -/
theorem degree_ofCoeffList_interp_lt {R : Type*} [Semiring R] (ops : FieldOps α) (toRing : α → R)
    (v y : List α) :
    (ofCoeffList ((ops.interp v y).map toRing)).degree < v.length :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun _ hk => by
    rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by simp [length_interp, hk])]

end Ops

/-! ### Algebraic correctness: `CommRing` (`RingLawful`) and `Field` (`Lawful`) -/

/-- Ring-homomorphism correctness of `ops : FieldOps α` as a representation of a commutative ring
`R` via `toRing`, without requiring inversion, canonical normalization, or interpolation nodes. -/
structure RingLawful {α : Type} {R : Type*} [CommRing R]
    (ops : FieldOps α) (toRing : α → R) : Prop where
  /-- `ops.zero` represents `0`. -/
  toRing_zero : toRing ops.zero = 0
  /-- `ops.one` represents `1`. -/
  toRing_one : toRing ops.one = 1
  /-- `ops.norm` preserves the represented ring element. -/
  toRing_norm : ∀ a, toRing (ops.norm a) = toRing a
  /-- `ops.add` represents ring addition. -/
  toRing_add : ∀ a b, toRing (ops.add a b) = toRing a + toRing b
  /-- `ops.sub` represents ring subtraction. -/
  toRing_sub : ∀ a b, toRing (ops.sub a b) = toRing a - toRing b
  /-- `ops.mul` represents ring multiplication. -/
  toRing_mul : ∀ a b, toRing (ops.mul a b) = toRing a * toRing b

namespace RingLawful

variable {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α} {toRing : α → R}

/-- `toRing` commutes with `ops.listProd`. -/
theorem map_listProd (h : ops.RingLawful toRing) (ls : List α) :
    toRing (ops.listProd ls) = (ls.map toRing).prod := by
  rw [listProd, List.prod_eq_foldl, ← h.toRing_one,
    List.foldl_map_hom (fun a b => (h.toRing_mul a b).symm)]

private theorem map_foldl_add (h : ops.RingLawful toRing) (ls : List α) :
    toRing (ls.foldl ops.add ops.zero) = (ls.map toRing).sum := by
  rw [List.sum_eq_foldl, ← h.toRing_zero,
    List.foldl_map_hom (fun a b => (h.toRing_add a b).symm)]

/-- Coefficient-list addition represents polynomial addition. -/
theorem ofCoeffList_padd (h : ops.RingLawful toRing) (P Q : List α) :
    ofCoeffList ((ops.padd P Q).map toRing) =
      ofCoeffList (P.map toRing) + ofCoeffList (Q.map toRing) := by
  ext k
  rw [coeff_add, coeff_ofCoeffList, coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < max P.length Q.length
  · rw [List.getD_eq_getElem _ _ (by simp [padd, hk])]
    simp only [padd, List.getElem_map, List.getElem_range, h.toRing_add,
      ← h.toRing_zero, List.getD_map]
  · rw [List.getD_eq_default _ _ (by simp [padd]; omega),
      List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega), add_zero]

/-- Coefficient-list scalar multiplication represents scalar multiplication in `R[X]`. -/
theorem ofCoeffList_psmul (h : ops.RingLawful toRing) (c : α) (P : List α) :
    ofCoeffList ((ops.psmul c P).map toRing) = C (toRing c) * ofCoeffList (P.map toRing) := by
  ext k
  rw [coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < P.length
  · rw [List.getD_eq_getElem _ _ (by simp [psmul, hk]),
      List.getD_eq_getElem _ _ (by simp [hk])]
    simp only [psmul, List.getElem_map, h.toRing_mul]
  · rw [List.getD_eq_default _ _ (by simp [psmul]; omega),
      List.getD_eq_default _ _ (by simp; omega), mul_zero]

/-- `ops.pmulLinear v P` represents `(X - C (toRing v)) * P`. -/
theorem ofCoeffList_pmulLinear (h : ops.RingLawful toRing) (v : α) (P : List α) :
    ofCoeffList ((ops.pmulLinear v P).map toRing) =
      (X - C (toRing v)) * ofCoeffList (P.map toRing) := by
  ext k
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, List.getD_eq_getElem _ _ (by simp [pmulLinear])]
    simp only [pmulLinear, List.getElem_map, List.getElem_range, List.getD_cons_zero,
      h.toRing_sub, h.toRing_zero, h.toRing_mul]
    rw [← h.toRing_zero, List.getD_map]
  | succ k =>
    rw [coeff_X_mul, coeff_ofCoeffList]
    by_cases hk : k < P.length
    · rw [List.getD_eq_getElem _ _ (by simp [pmulLinear, hk])]
      simp only [pmulLinear, List.getElem_map, List.getElem_range, List.getD_cons_succ,
        h.toRing_sub, h.toRing_mul, ← h.toRing_zero, List.getD_map]
    · rw [List.getD_eq_default _ _ (by simp [pmulLinear]; omega),
        List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega), mul_zero, sub_self]

/-- Horner evaluation `ops.peval` agrees with polynomial evaluation in `R`. -/
theorem toRing_peval (h : ops.RingLawful toRing) (P : List α) (z : α) :
    toRing (ops.peval P z) = (ofCoeffList (P.map toRing)).eval (toRing z) := by
  induction P with
  | nil => simp [peval, h.toRing_zero]
  | cons a P ih =>
    rw [peval, List.foldr_cons, ← peval, h.toRing_add, h.toRing_mul, ih,
      List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X]

private theorem map_foldl_range_erase {β M : Type*} [CommMonoid M]
    (f : β → M) (step : β → ℕ → β) (term : ℕ → M) (init : β) (i m : ℕ)
    (hinit : f init = 1)
    (hstep : ∀ acc j, j ≠ i → f (step acc j) = f acc * term j) :
    f ((List.range m).foldl (fun acc j => if j = i then acc else step acc j) init) =
      ∏ j ∈ (range m).erase i, term j := by
  induction m with
  | zero => simp [hinit]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, range_add_one]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      rw [ih, erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
    · simp only [hmi, ↓reduceIte]
      rw [hstep _ _ hmi, ih, erase_insert_of_ne hmi, prod_insert (by simp), mul_comm]

/-- `ops.basisNum v i` represents `∏_{j < v.length, j ≠ i} (X - v_j)`. -/
theorem ofCoeffList_basisNum (h : ops.RingLawful toRing) (v : List α) (i : ℕ) :
    ofCoeffList ((ops.basisNum v i).map toRing) =
      ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) :=
  map_foldl_range_erase (fun P => ofCoeffList (P.map toRing))
    (fun P j => ops.pmulLinear (v.getD j ops.zero) P)
    (fun j => X - C (toRing (v.getD j ops.zero))) [ops.one] i v.length
    (by simp [h.toRing_one, ofCoeffList_cons])
    (fun P j _ => by rw [h.ofCoeffList_pmulLinear, mul_comm])

/-- `ops.basisDen v i` represents `∏_{j < v.length, j ≠ i} (v_i - v_j)`. -/
theorem toRing_basisDen (h : ops.RingLawful toRing) (v : List α) (i : ℕ) :
    toRing (ops.basisDen v i) =
      ∏ j ∈ (range v.length).erase i,
        (toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero)) :=
  map_foldl_range_erase toRing
    (fun d j => ops.mul d (ops.sub (v.getD i ops.zero) (v.getD j ops.zero)))
    (fun j => toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero)) ops.one i v.length
    h.toRing_one (fun d j _ => by rw [h.toRing_mul, h.toRing_sub])

/-- Pairwise unit differences of the decoded nodes make each Lagrange denominator a unit. -/
theorem isUnit_toRing_basisDen (h : ops.RingLawful toRing) {v : List α}
    (hunit : Pairwise fun i j : Fin v.length =>
      IsUnit (toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero))) (i : Fin v.length) :
    IsUnit (toRing (ops.basisDen v i)) := by
  rw [h.toRing_basisDen, IsUnit.prod_iff]
  intro j hj
  obtain ⟨hne, hmem⟩ := mem_erase.mp hj
  exact hunit (i := i) (j := ⟨j, mem_range.mp hmem⟩) fun heq => hne (congrArg Fin.val heq.symm)

/-- **Lagrange formula**: `ops.interp v y` represents the Lagrange sum with the computed inverses
of the denominators. -/
theorem ofCoeffList_interp (h : ops.RingLawful toRing) (v y : List α) :
    ofCoeffList ((ops.interp v y).map toRing) = ∑ i ∈ range v.length,
      C (toRing (y.getD i ops.zero) * toRing (ops.inv (ops.basisDen v i))) *
        ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) := by
  have hfold (m : ℕ) : ofCoeffList (((List.range m).foldl (fun P i =>
      ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
        (ops.basisNum v i))) []).map toRing) = ∑ i ∈ range m,
      C (toRing (y.getD i ops.zero) * toRing (ops.inv (ops.basisDen v i))) *
        ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ,
        h.ofCoeffList_padd, ih, h.ofCoeffList_psmul, h.toRing_mul, h.ofCoeffList_basisNum]
  exact hfold v.length

/-- **Ring interpolation property**: given correct inverses of the Lagrange denominators,
`ops.interp v y` takes the value `y[k]` at each node `v[k]`. -/
theorem eval_ofCoeffList_interp (h : ops.RingLawful toRing) (v y : List α)
    (hinv : ∀ i < v.length,
      toRing (ops.basisDen v i) * toRing (ops.inv (ops.basisDen v i)) = 1)
    {k : ℕ} (hk : k < v.length) :
    (ofCoeffList ((ops.interp v y).map toRing)).eval (toRing (v.getD k ops.zero)) =
      toRing (y.getD k ops.zero) := by
  rw [h.ofCoeffList_interp v y, eval_finsetSum, sum_eq_single k]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← h.toRing_basisDen, mul_assoc, mul_comm (toRing (ops.inv _)), hinv k hk, mul_one]
  · intro i _ hik
    rw [eval_mul, eval_prod, prod_eq_zero (i := k) (mem_erase.mpr ⟨Ne.symm hik, mem_range.mpr hk⟩)
      (by simp), mul_zero]
  · intro hk'
    exact absurd (mem_range.mpr hk) hk'

end RingLawful

/-- Algebraic correctness of `ops : FieldOps α` as a representation of a field `F` via `toField`,
extending `RingLawful` with canonical normalization, multiplicative inversion on nonzero elements,
and `q` distinct nodes `ops.node 0, …, ops.node (q - 1)` mapping `0 ↦ 0` and `1 ↦ 1`. -/
structure Lawful {α : Type} {F : Type*} [Field F]
    (ops : FieldOps α) (toField : α → F) (q : ℕ) : Prop extends ops.RingLawful toField where
  /-- `ops.norm` agrees on two inputs iff they represent the same field element. -/
  norm_eq_iff : ∀ a b, ops.norm a = ops.norm b ↔ toField a = toField b
  /-- `ops.inv` represents multiplicative inversion on nonzero elements. -/
  toField_inv : ∀ {a}, toField a ≠ 0 → toField (ops.inv a) = (toField a)⁻¹
  /-- Node `0` represents `0`. -/
  toField_node_zero : toField (ops.node 0) = 0
  /-- Node `1` represents `1`. -/
  toField_node_one : toField (ops.node 1) = 1
  /-- The first `q` nodes represent distinct elements of `F`. -/
  node_injOn : Set.InjOn (fun v : ℕ => toField (ops.node v)) (Finset.range q : Set ℕ)

namespace Lawful

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- The first `D + 1` nodes represent distinct elements of `F` whenever `D < q`. -/
theorem node_injOn_succ (h : ops.Lawful toField q) {D : ℕ} (hD : D < q) :
    Set.InjOn (fun v : ℕ => toField (ops.node v)) (Finset.range (D + 1) : Set ℕ) :=
  h.node_injOn.mono (Finset.coe_subset.2 (Finset.range_mono (Nat.succ_le_of_lt hD)))

/-- Interpreting `ops.lagrangeEval D z ys` in `F` equals evaluating `Lagrange.interpolate` on the
nodes `ops.node 0, …, ops.node D` whenever `D < q`. -/
theorem toField_lagrangeEval (h : ops.Lawful toField q) {D : ℕ} (hD : D < q)
    (z : α) (ys : List α) :
    toField (ops.lagrangeEval D z ys) =
      (Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => toField (ops.node v))
        (fun u => toField (ys.getD u ops.zero))).eval (toField z) := by
  have hinj := h.node_injOn_succ hD
  rw [lagrangeEval, h.map_foldl_add, List.map_map,
    Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Function.comp_apply, h.toRing_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C]
  refine congrArg (_ * ·) ?_
  rw [h.map_listProd, List.map_map,
    List.prod_map_range, Fin.prod_univ_eq_prod_range, Lagrange.eval_basis,
    ← Finset.mul_prod_erase _ _ hu]
  simp only [Function.comp_apply, ↓reduceIte, h.toRing_one, one_mul]
  refine Finset.prod_congr rfl fun v hv => ?_
  obtain ⟨hne, hvmem⟩ := Finset.mem_erase.1 hv
  have hsubne : toField (ops.sub (ops.node u) (ops.node v)) ≠ 0 := by
    rw [h.toRing_sub]
    exact sub_ne_zero.2 fun heq => hne (hinj hu hvmem heq).symm
  simp only [hne, ↓reduceIte, h.toRing_mul, h.toRing_sub, h.toField_inv hsubne, div_eq_mul_inv]

/-- **Field interpolation property**: at pairwise distinct decoded nodes in `F`, `ops.interp v y`
takes the value `y[k]` at each node `v[k]`. -/
theorem eval_ofCoeffList_interp (h : ops.Lawful toField q) {v y : List α}
    (hinj : Pairwise fun i j : Fin v.length =>
      toField (v.getD i ops.zero) ≠ toField (v.getD j ops.zero))
    {k : ℕ} (hk : k < v.length) :
    (ofCoeffList ((ops.interp v y).map toField)).eval (toField (v.getD k ops.zero)) =
      toField (y.getD k ops.zero) := by
  refine h.toRingLawful.eval_ofCoeffList_interp v y (fun i hi => ?_) hk
  have hne : toField (ops.basisDen v i) ≠ 0 := by
    rw [h.toRing_basisDen, Finset.prod_ne_zero_iff]
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hj
    exact sub_ne_zero.2 <| hinj (i := ⟨i, hi⟩) (j := ⟨j, Finset.mem_range.1 hmem⟩)
      fun heq => hne (congrArg Fin.val heq).symm
  rw [h.toField_inv hne, mul_inv_cancel₀ hne]

end Lawful

end FieldOps

end Cslib
