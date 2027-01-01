/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import Cslib.Algorithms.Lean.Query.FreeM
import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Row-oriented forward substitution

## Main definitions

* `forwardSubstituteRows` overwrites a prefix of the right-hand side, checking each pivot.
* `forwardSubstitute` processes all rows in increasing order.
* `forwardSubstituteArray` uses a flat row-major matrix and an array for the right-hand side.

## Main results

* `forwardSubstituteRows_spec` gives the solved prefix and untouched suffix after each row.
* `forwardSubstitute_spec` characterizes failure and gives uniqueness on success.
* `forwardSubstituteCounted_flops` proves the scalar operation count for a left fold.

## References

[GolubVanLoan2013], §3.1.1, Algorithm 3.1.1, p. 106. We generalize from the reals to
exact fields with decidable equality, extending the algorithm to reject zero pivots.
The finite sum specifies the dot product without fixing a rounding order.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
  (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Perform the first `k` rows of forward substitution. A zero pivot stops the loop
before division. Each step reads only earlier solution entries and the current RHS. -/
def forwardSubstituteRows : (k : ℕ) → k ≤ n → Option (Fin n → F)
  | 0, _ => some b
  | k + 1, hk => do
    let x ← forwardSubstituteRows k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    if L i i = 0 then none
    else return Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)

/-- Solve a lower triangular system by row-oriented forward substitution. -/
def forwardSubstitute : Option (Fin n → F) :=
  forwardSubstituteRows L b n le_rfl

omit [DecidableEq F] in
private theorem solveRow (hL : L.IsLowerTriangular) (i : Fin n) (x : Fin n → F)
    (hi : L i i ≠ 0) :
    (L *ᵥ Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)) i = x i := by
  let y := Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)
  change ∑ j, L i j * y j = x i
  rw [← sum_subset (subset_univ (insert i (Iio i))) (fun j _ hj => by
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [hL (i := i) (j := j) hij, zero_mul]), sum_insert (by simp)]
  have hsum : ∑ j ∈ Iio i, L i j * y j = ∑ j ∈ Iio i, L i j * x j :=
    sum_congr rfl fun j hj => by rw [show y j = x j from Function.update_of_ne
      (ne_of_lt (mem_Iio.mp hj)) _ _]
  rw [hsum, show y i = _ from Function.update_self .., mul_div_cancel₀ _ hi, sub_add_cancel]

/-- A failed prefix contains a zero pivot. Otherwise all processed pivots are nonzero,
the corresponding equations hold and the remaining entries still equal the input. -/
theorem forwardSubstituteRows_spec (hL : L.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) :
    match forwardSubstituteRows L b k hk with
    | none => ∃ i : Fin n, i.val < k ∧ L i i = 0
    | some x => (∀ i : Fin n, i.val < k → L i i ≠ 0 ∧ (L *ᵥ x) i = b i) ∧
        ∀ i : Fin n, k ≤ i.val → x i = b i := by
  induction k with
  | zero => simp [forwardSubstituteRows]
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    rw [forwardSubstituteRows]
    let i : Fin n := ⟨k, hk⟩
    cases hx : forwardSubstituteRows L b k (Nat.le_of_succ_le hk) with
    | none =>
      rw [hx] at ih
      obtain ⟨j, hj, hz⟩ := ih
      exact ⟨j, Nat.lt_succ_of_lt hj, hz⟩
    | some x =>
      rw [hx] at ih
      obtain ⟨hp, hs⟩ := ih
      simp only [Option.bind_eq_bind, Option.bind_some, pure]
      split_ifs with hi
      · exact ⟨i, Nat.lt_succ_self k, hi⟩
      constructor
      · intro j hj
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he | hlt
        · have hji : j = i := Fin.ext he
          subst j
          exact ⟨hi, (solveRow L hL i x hi).trans (hs i le_rfl)⟩
        refine ⟨(hp j hlt).1, Eq.trans ?_ (hp j hlt).2⟩
        unfold mulVec dotProduct
        apply sum_congr rfl
        intro t _
        by_cases ht : t = i
        · subst t
          simp only [hL (i := j) (j := i) hlt, zero_mul]
        rw [Function.update_of_ne ht]
      · intro j hj
        have hij : i < j := hj
        rw [Function.update_of_ne hij.ne', hs j (Nat.le_of_succ_le hj)]

/-- On a lower triangular input, rejection certifies singularity. On success the
matrix is nonsingular and the result uniquely solves the system. -/
theorem forwardSubstitute_spec (hL : L.IsLowerTriangular) :
    match forwardSubstitute L b with
    | none => L.det = 0
    | some x => L.det ≠ 0 ∧ ∀ y, L *ᵥ y = b ↔ y = x := by
  have h := forwardSubstituteRows_spec L b hL n le_rfl
  unfold forwardSubstitute
  cases hx : forwardSubstituteRows L b n le_rfl with
  | none =>
    rw [hx] at h
    obtain ⟨i, _, hi⟩ := h
    exact Classical.byContradiction fun hd => hL.det_ne_zero_iff.mp hd i hi
  | some x =>
    rw [hx] at h
    obtain ⟨hp, _⟩ := h
    have hd := hL.det_ne_zero_iff.mpr fun i => (hp i i.isLt).1
    have hu := L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    have he : L *ᵥ x = b := funext fun i => (hp i i.isLt).2
    exact ⟨hd, fun y => ⟨fun hy => mulVec_injective_of_isUnit hu (hy.trans he.symm),
      fun hy => hy.symm ▸ he⟩⟩

end Cslib.LinearAlgebra

/-! ## Scalar operation counts

Accumulate from the first product, left to right. Tests, indexing and updates
are outside the arithmetic query model. Division is one scalar operation.
-/

namespace Cslib.Query

/-- Extend arithmetic queries by a primitive division. Inverting a pivot and
multiplying would charge two operations instead of one. -/
inductive FlopQuery (F : Type) : Type → Type where
  /-- An addition, subtraction or multiplication. -/
  | arith (q : ArithQuery F F) : FlopQuery F F
  /-- A division of the numerator by the denominator. -/
  | div (x y : F) : FlopQuery F F

namespace FlopQuery

variable {F : Type}

/-- Evaluate queries in the underlying arithmetic. -/
@[expose] def honest [Add F] [Sub F] [Mul F] [Div F] {ι : Type} : FlopQuery F ι → ι
  | .arith q => ArithQuery.honest q
  | .div x y => x / y

/-- Charge independent weights for additive operations, products and divisions. -/
@[expose] def weight (a m d : ℕ) {ι : Type} : FlopQuery F ι → ℕ
  | .arith q => ArithQuery.weight a m q
  | .div _ _ => d

end FlopQuery
end Cslib.Query

namespace Cslib.LinearAlgebra

open Finset Matrix Query FlopQuery

variable {F : Type} {n : ℕ}

private def countedDot (a x : Fin n → F) : (k : ℕ) → k < n → FreeM (FlopQuery F) F
  | 0, h => FreeM.lift (.arith (.mul (a ⟨0, h⟩) (x ⟨0, h⟩)))
  | k + 1, h => do
    let t ← countedDot a x k (Nat.lt_of_succ_lt h)
    let p ← FreeM.lift (FlopQuery.arith (.mul (a ⟨k + 1, h⟩) (x ⟨k + 1, h⟩)))
    FreeM.lift (.arith (.add t p))

private def residual (a x : Fin n → F) (b : F) :
    (k : ℕ) → k < n → FreeM (FlopQuery F) F
  | 0, _ => pure b
  | k + 1, h => do
    let t ← countedDot a x k (Nat.lt_of_succ_lt h)
    FreeM.lift (.arith (.sub b t))

private theorem dot_eq [Field F] (a x : Fin n → F) (k : ℕ) (h : k < n) :
    (countedDot a x k h).eval honest = ∑ j : Fin (k + 1), a (j.castLE h) * x (j.castLE h) := by
  induction k with
  | zero => rw [countedDot, Fin.sum_univ_one, FreeM.eval_lift]; rfl
  | succ k ih =>
    rw [countedDot, Fin.sum_univ_castSucc, FreeM.eval_bind, ih, FreeM.eval_bind,
      FreeM.eval_lift, FreeM.eval_lift]
    rfl

private theorem residual_eq [Field F] (a x : Fin n → F) (b : F) (k : ℕ) (h : k < n) :
    (residual a x b k h).eval honest = b - ∑ j ∈ Iio (⟨k, h⟩ : Fin n), a j * x j := by
  cases k with
  | zero =>
    have he : Iio (⟨0, h⟩ : Fin n) = ∅ := by ext j; simp [Fin.lt_def]
    simp [residual, he]
  | succ k =>
    have le : k + 1 ≤ n := h.le
    have hs : ∑ j : Fin (k + 1), a (j.castLE le) * x (j.castLE le) =
        ∑ j ∈ Iio (⟨k + 1, h⟩ : Fin n), a j * x j := by
      refine sum_bij (fun j _ => j.castLE le) (fun j _ => mem_Iio.mpr j.isLt)
        (fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val n) he)) ?_ (fun _ _ => rfl)
      exact fun j hj => ⟨⟨j.val, (mem_Iio.mp hj : j < (⟨k + 1, h⟩ : Fin n))⟩, mem_univ _, rfl⟩
    rw [residual, FreeM.eval_bind, dot_eq, hs, FreeM.eval_lift]
    rfl

private theorem residual_cost (o : {ι : Type} → FlopQuery F ι → ι) (a m d : ℕ)
    (y x : Fin n → F) (b : F) (k : ℕ) (h : k < n) :
    (residual y x b k h).cost o (weight a m d) = k * (a + m) := by
  have dot (j : ℕ) (hj : j < n) :
      (countedDot y x j hj).cost o (weight a m d) = j * (a + m) + m := by
    induction j with
    | zero => simp [countedDot, weight, ArithQuery.weight]
    | succ j ih =>
      simp only [countedDot, FreeM.cost_bind, ih, FreeM.cost_lift, weight, ArithQuery.weight]
      ring
  cases k with
  | zero => simp [residual]
  | succ k =>
    simp only [residual, FreeM.cost_bind, dot, FreeM.cost_lift, weight, ArithQuery.weight]
    ring

section
variable [Zero F] [DecidableEq F] (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

private def solveBuffer {α : Type} (read : α → Fin n → F)
    (write : α → Fin n → F → α) (buf : α) :
    (k : ℕ) → k ≤ n → FreeM (FlopQuery F) (Option α)
  | 0, _ => pure (some buf)
  | k + 1, h => do
    let some s ← solveBuffer read write buf k (Nat.le_of_succ_le h) | return none
    let i : Fin n := ⟨k, h⟩
    if L i i = 0 then return none
    let x := read s
    let r ← residual (L i) x (x i) k h
    let z ← FreeM.lift (FlopQuery.div r (L i i))
    return some (write s i z)

/-- Checked forward substitution with all scalar arithmetic issued as queries. -/
def forwardSubstituteCounted := solveBuffer L id Function.update b

/-- The same query loop over a flat row-major matrix and a bounded right-hand side. -/
def forwardSubstituteArray (a : Vector F (n * n)) (v : Vector F n) :=
  solveBuffer (Matrix.of fun i j => a.get (finProdFinEquiv (i, j))) Vector.get
    (fun w i z => w.set i.val z i.isLt) v

private theorem buffer_cost {α : Type} (read : α → Fin n → F)
    (write : α → Fin n → F → α) (buf : α) (o : {ι : Type} → FlopQuery F ι → ι)
    (a m d k : ℕ) (h : k ≤ n) (hp : ∀ i : Fin n, i.val < k → L i i ≠ 0) :
    (solveBuffer L read write buf k h).cost o (weight a m d) =
      k.choose 2 * (a + m) + k * d ∧ (solveBuffer L read write buf k h).eval o ≠ none := by
  induction k with
  | zero => simp [solveBuffer]
  | succ k ih =>
    obtain ⟨hc, hs⟩ := ih (Nat.le_of_succ_le h) (fun i hi => hp i (by omega))
    obtain ⟨s, he⟩ := Option.ne_none_iff_exists'.mp hs
    simp only [solveBuffer, FreeM.cost_bind, FreeM.eval_bind, hc, he, hp ⟨k, h⟩ (by simp),
      ite_false, residual_cost, FreeM.cost_lift, weight, FreeM.cost_pure, FreeM.eval_pure,
      ne_eq, reduceCtorEq, not_false_eq_true, and_true, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

end

section
variable [Zero F] [DecidableEq F]

/-- Each successful prefix costs one multiplication and one additive operation
per strictly lower entry, and one division per row, regardless of oracle answers. -/
theorem forwardSubstituteCounted_cost (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (o : {ι : Type} → FlopQuery F ι → ι) (a m d k : ℕ) (h : k ≤ n)
    (hp : ∀ i : Fin n, i.val < k → L i i ≠ 0) :
    (forwardSubstituteCounted L b k h).cost o (weight a m d) =
      k.choose 2 * (a + m) + k * d :=
  (buffer_cost L id Function.update b o a m d k h hp).1

/-- The bounded implementation issues the same number of queries of each kind. -/
theorem forwardSubstituteArray_cost (A : Vector F (n * n)) (v : Vector F n)
    (o : {ι : Type} → FlopQuery F ι → ι) (a m d k : ℕ) (h : k ≤ n)
    (hp : ∀ i : Fin n, i.val < k → A.get (finProdFinEquiv (i, i)) ≠ 0) :
    (forwardSubstituteArray A v k h).cost o (weight a m d) =
      k.choose 2 * (a + m) + k * d :=
  (buffer_cost (Matrix.of fun i j => A.get (finProdFinEquiv (i, j)))
    Vector.get (fun w i z => w.set i.val z i.isLt) v o a m d k h hp).1

end

variable [Field F] [DecidableEq F] (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

private theorem buffer_eval {α : Type} (read : α → Fin n → F)
    (write : α → Fin n → F → α) (buf : α)
    (hw : ∀ s i z, read (write s i z) = Function.update (read s) i z)
    (k : ℕ) (h : k ≤ n) :
    ((solveBuffer L read write buf k h).eval honest).map read =
      forwardSubstituteRows L (read buf) k h := by
  induction k with
  | zero => simp [solveBuffer, forwardSubstituteRows]
  | succ k ih =>
    rw [solveBuffer, FreeM.eval_bind, forwardSubstituteRows, ← ih]
    cases (solveBuffer L read write buf k (Nat.le_of_succ_le h)).eval honest with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      split_ifs
      · rfl
      rw [FreeM.eval_bind, residual_eq, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
        Option.map_some, hw]
      rfl

theorem forwardSubstituteCounted_eq (k : ℕ) (h : k ≤ n) :
    (forwardSubstituteCounted L b k h).eval honest = forwardSubstituteRows L b k h := by
  simpa [forwardSubstituteCounted] using
    buffer_eval L id Function.update b (fun _ _ _ => rfl) k h

theorem forwardSubstituteArray_eq (A : Vector F (n * n)) (v : Vector F n)
    (k : ℕ) (h : k ≤ n) :
    ((forwardSubstituteArray A v k h).eval honest).map Vector.get =
      forwardSubstituteRows (Matrix.of fun i j => A.get (finProdFinEquiv (i, j))) v.get k h := by
  apply buffer_eval _ Vector.get (fun w i z => w.set i.val z i.isLt) v _ k h
  intro s i z
  funext j
  change (s.set i.val z i.isLt)[j.val] = _
  rw [Vector.getElem_set, Function.update_apply]
  simp only [Fin.ext_iff, eq_comm]
  rfl

/-- Under the textbook hypotheses the very same query program returns a
solution and uses exactly n² arithmetic queries at unit weights. -/
theorem forwardSubstituteCounted_flops (hL : L.IsLowerTriangular) (hd : L.det ≠ 0) :
    ∃ x, (forwardSubstituteCounted L b n le_rfl).eval honest = some x ∧ L *ᵥ x = b ∧
      (forwardSubstituteCounted L b n le_rfl).cost honest (weight 1 1 1) = n ^ 2 := by
  have hs := forwardSubstitute_spec L b hL
  rw [forwardSubstituteCounted_eq, forwardSubstituteCounted_cost L b _ _ _ _ _ _
    (fun i _ => hL.det_ne_zero_iff.mp hd i)]
  change ∃ x, forwardSubstitute L b = some x ∧ _
  cases he : forwardSubstitute L b with
  | none => rw [he] at hs; exact (hd hs).elim
  | some x =>
    rw [he] at hs
    refine ⟨x, rfl, (hs.2 x).mpr rfl, ?_⟩
    rw [Nat.mul_one, Nat.mul_comm, Nat.two_mul_choose_two, sq]
    cases n with
    | zero => rfl
    | succ k => exact (Nat.mul_succ _ k).symm

private example :
    (forwardSubstituteArray (#v[2, 0, 3, 4] : Vector ℚ (2 * 2)) #v[6, 5] 2 le_rfl).eval
      honest = some #v[3, -1] := by
  decide +kernel

private example :
    (forwardSubstituteCounted !![(2 : ℚ), 0; 3, 4] ![6, 5] 2 le_rfl).cost
      honest (weight 1 1 1) = 4 := by
  decide +kernel

-- The second pivot fails before any arithmetic in that row.
private example :
    let p := forwardSubstituteArray (#v[2, 0, 3, 0] : Vector ℚ (2 * 2)) #v[6, 5] 2 le_rfl
    p.eval honest = none ∧ p.cost honest (weight 1 1 1) = 1 := by
  decide +kernel

private example : (forwardSubstitute (0 : Matrix (Fin 0) (Fin 0) ℚ) 0).isSome := by
  decide

private example : (forwardSubstitute !![(2 : ℚ)] ![6]).map (· 0) = some 3 := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 4] ![6, 5]).map (fun x => (x 0, x 1)) =
      some (3, -1) := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 0] ![6, 5]).isNone := by
  decide

end Cslib.LinearAlgebra
