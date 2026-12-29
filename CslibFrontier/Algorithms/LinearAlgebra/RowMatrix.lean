/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Data.List.GetD

/-!
# Real matrices of rational rows

Exact certificates give matrices as lists of rational rows, read with
`Mathlib.Tactic.Matrix.ofLists` and cast to `ℝ` (`Cslib.LinearAlgebra.realOfRows`,
`Cslib.LinearAlgebra.realOfList`). This module collects the row computations that the
certificate checkers share and the facts that carry them to the real matrices.

## Main definitions

* `Cslib.LinearAlgebra.realOfRows`, `Cslib.LinearAlgebra.realOfList`: the real matrix of rational
  rows and the real vector of a list of rationals.
* `Cslib.LinearAlgebra.isZeroRows`: whether rows read as a matrix are zero.
* `Cslib.LinearAlgebra.rowsMulVec`: the rows of a matrix-vector product, over any scalars.
* `Cslib.LinearAlgebra.rowsVecMul`, `Cslib.LinearAlgebra.rowsMulRowwise`,
  `Cslib.LinearAlgebra.rowsMulVecNZ`: a combination of rows that skips zero coefficients, and the
  products of a sparse matrix with a matrix and of a matrix with a sparse vector made of it.
* `Cslib.LinearAlgebra.rowComb`: a combination of the rows of a matrix given by its entry
  function, column by column.
* `Cslib.LinearAlgebra.zLin`, `Cslib.LinearAlgebra.ratOfZ`, `Cslib.LinearAlgebra.ratRowsOfZ`,
  `Cslib.LinearAlgebra.realOfZ`, `Cslib.LinearAlgebra.realOfZRows`: integer vectors and rows,
  and the rationals they stand for over a shared denominator.

## Main results

* `Cslib.LinearAlgebra.ofList_rowsMulVec`: `rowsMulVec` computes `ofLists A *ᵥ ofList v`.
* `Cslib.LinearAlgebra.realOfRows_mul`: `rowsMul` computes the product of the real matrices.
* `Cslib.LinearAlgebra.realOfRows_mulVec`: `rowsMulVec` computes the product of the real matrix
  with the real vector.
* `Cslib.LinearAlgebra.rowDot_take`, `Cslib.LinearAlgebra.cast_rowDot_take`: `rowDot` of the first
  `n` entries is the dot product of the vectors read with `ofList`, also after the cast to `ℝ`.
* `Cslib.LinearAlgebra.ofList_rowsVecMul`: `rowsVecMul` computes the product of a row vector with
  a matrix, and
  `Cslib.LinearAlgebra.ofLists_rowsMulRowwise` the matrix product row by row.
* `Cslib.LinearAlgebra.rowComb_eq_sum`: `rowComb` is the sum `Σ_r w_r M_{r j}`.
* `Cslib.LinearAlgebra.isZeroRows_iff`: `isZeroRows` accepts exactly the rows of the zero
  matrix.
* `Cslib.LinearAlgebra.realOfRows_eq_zero`: an accepted `isZeroRows` gives the zero matrix.
* `Cslib.LinearAlgebra.map_quadForm`: a ring homomorphism carries `quadForm` to the quadratic
  form of the mapped matrix (`Cslib.LinearAlgebra.cast_quadForm` over `ℚ`,
  `Cslib.LinearAlgebra.cast_quadForm_int` over `ℤ`).
* `Cslib.LinearAlgebra.realOfList_ratOfZ`, `Cslib.LinearAlgebra.realOfRows_ratRowsOfZ`: the
  scalings by the shared denominator.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- The real `m × n` matrix of rational rows. -/
abbrev realOfRows (m n : ℕ) (rows : List (List ℚ)) : Matrix (Fin m) (Fin n) ℝ :=
  (ofLists m n rows).map ((↑) : ℚ → ℝ)

/-- The real vector of a list of rationals, read with `ofList`. -/
abbrev realOfList (n : ℕ) (l : List ℚ) : Fin n → ℝ := fun i => ((ofList n l i : ℚ) : ℝ)

/-- Entry `(i, j)` of a matrix given by its rows, `0` outside. -/
@[expose] def rowsEntry (M : List (List ℚ)) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

/-- The empty list reads as the zero vector. -/
theorem realOfList_nil (n : ℕ) : realOfList n [] = 0 := by
  funext i
  simp [realOfList, ofList_apply]

/-- Whether `rows`, read as an `m × n` matrix, is zero. -/
@[expose] def isZeroRows (m n : ℕ) (rows : List (List ℚ)) : Bool :=
  (List.range m).all fun i => (List.range n).all fun j => (rows.getD i []).getD j 0 == 0

/-- `isZeroRows` accepts exactly the rows whose `m × n` matrix is zero. -/
theorem isZeroRows_iff {m n : ℕ} {rows : List (List ℚ)} :
    isZeroRows m n rows = true ↔ ofLists m n rows = 0 := by
  simp only [isZeroRows, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun h => ?_, fun h i hi j hj => ?_⟩
  · ext i j
    simpa [ofLists_apply, ofList_apply] using h i i.is_lt j j.is_lt
  · simpa [ofLists_apply, ofList_apply] using congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩

/-- Column `j` of the combination `Σ_{r < n} w_r M_{r j}` of the rows of `M` with the multipliers
`w`. Unlike `rowsMul`, it reads the matrix through its entry function `M`, one column at a time,
so that checks against a matrix given by entry formulas (such as the pencil `s E - F` of a
netlist) neither build its rows nor transpose them. -/
@[expose] def rowComb (n : ℕ) (M : ℕ → ℕ → ℚ) (w : List ℚ) (j : ℕ) : ℚ :=
  ((List.range n).map fun r => w.getD r 0 * M r j).sum

/-- `rowComb` is the sum `Σ_{r < n} w_r M_{r j}`. -/
theorem rowComb_eq_sum (n : ℕ) (M : ℕ → ℕ → ℚ) (w : List ℚ) (j : ℕ) :
    rowComb n M w j = ∑ r : Fin n, w.getD r 0 * M r j := by
  rw [rowComb, Fin.sum_univ_eq_sum_range (fun r => w.getD r 0 * M r j), ← List.sum_toFinset]
  · simp [List.toFinset_range]
  · exact List.nodup_range

/-- The rows of `A *ᵥ v` for `A` read as `m × n` and `v` read as a length-`n` vector. -/
@[expose] def rowsMulVec {α : Type*} [Mul α] [Add α] [Zero α] (m n : ℕ) (A : List (List α))
    (v : List α) : List α :=
  List.ofFn fun i : Fin m => rowDot ((A.getD i []).take n) v

/-- `rowsMulVec` computes the product of `A`, read as `m × n`, with `v`. -/
theorem ofList_rowsMulVec {α : Type*} [NonUnitalNonAssocSemiring α] (m n : ℕ)
    (A : List (List α)) (v : List α) :
    ofList m (rowsMulVec m n A v) = ofLists m n A *ᵥ ofList n v := by
  ext i
  rw [ofList_apply, rowsMulVec]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
    dite_true, Option.getD_some]
  rw [rowDot_eq_sum _ (List.length_take_le _ _)]
  simp only [mulVec, dotProduct, ofLists_apply, ofList_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, k.is_lt]

/-- `rowsMul` computes the product of the real matrices. -/
theorem realOfRows_mul (a b c : ℕ) (X Y : List (List ℚ)) :
    realOfRows a b X * realOfRows b c Y = realOfRows a c (rowsMul a b c X Y) := by
  rw [realOfRows, realOfRows, realOfRows, ofLists_rowsMul, map_mul_ratCast]

/-- `rowsMulVec` computes the product of the real matrix with the real vector. -/
theorem realOfRows_mulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    realOfRows m n A *ᵥ realOfList n v = realOfList m (rowsMulVec m n A v) := by
  ext i
  rw [realOfList, ofList_rowsMulVec]
  exact (RingHom.map_mulVec (Rat.castHom ℝ) (ofLists m n A) (ofList n v) i).symm

/-- `rowDot` of the first `n` entries of `w` with `v` is the dot product of the vectors read with
`ofList`. -/
theorem rowDot_take {α : Type*} [NonUnitalNonAssocSemiring α] (n : ℕ) (w v : List α) :
    rowDot (w.take n) v = ofList n w ⬝ᵥ ofList n v := by
  rw [rowDot_eq_sum _ (List.length_take_le _ _)]
  exact Finset.sum_congr rfl fun k _ => by simp [ofList_apply, List.getD_eq_getElem?_getD, k.is_lt]

/-- `rowDot` of the first `n` entries of `r` with `s`, cast, is the dot product of the real
vectors. -/
theorem cast_rowDot_take (n : ℕ) (r s : List ℚ) :
    ((rowDot (r.take n) s : ℚ) : ℝ) = realOfList n r ⬝ᵥ realOfList n s := by
  rw [rowDot_take]
  simp [dotProduct, realOfList]

/-- `a • r + s`, entry by entry: the result has the length of `s`, and `r` is padded with
zeros. -/
@[expose] def rowAxpy (a : ℚ) : List ℚ → List ℚ → List ℚ
  | x :: r, y :: s => (a * x + y) :: rowAxpy a r s
  | [], s => s
  | _ :: _, [] => []

/-- The combination `Σ_r w_r • rows_r` of rows, as `n` entries. A row with a zero coefficient is
skipped, so for a sparse `w` the cost is that of its nonzero entries; `rowsMul` and `rowsMulNZ`
visit every pair of entries. -/
@[expose] def rowsVecMul (n : ℕ) : List ℚ → List (List ℚ) → List ℚ
  | a :: w, r :: rows =>
    if a = 0 then rowsVecMul n w rows else rowAxpy a r (rowsVecMul n w rows)
  | _, _ => List.replicate n 0

private theorem rowAxpy_spec (a : ℚ) : ∀ r s : List ℚ, (rowAxpy a r s).length = s.length ∧
    ∀ j < s.length, (rowAxpy a r s).getD j 0 = a * r.getD j 0 + s.getD j 0
  | x :: r, y :: s => by
    obtain ⟨hl, hj⟩ := rowAxpy_spec a r s
    refine ⟨by simp [rowAxpy, hl], fun j h => ?_⟩
    cases j with
    | zero => simp [rowAxpy]
    | succ j => simpa [rowAxpy] using hj j (by simpa using h)
  | [], s => by simp [rowAxpy]
  | _ :: _, [] => by simp [rowAxpy]

private theorem rowsVecMul_spec (n : ℕ) : ∀ (w : List ℚ) (rows : List (List ℚ)),
    (rowsVecMul n w rows).length = n ∧ ∀ j < n,
      (rowsVecMul n w rows).getD j 0 = rowDot w (rows.map fun r => r.getD j 0)
  | a :: w, r :: rows => by
    obtain ⟨hl, hj⟩ := rowsVecMul_spec n w rows
    rw [rowsVecMul]
    split_ifs with ha
    · exact ⟨hl, fun j h => by rw [hj j h, List.map_cons, rowDot, ha, zero_mul, zero_add]⟩
    · exact ⟨by rw [(rowAxpy_spec a r _).1, hl], fun j h => by
        rw [(rowAxpy_spec a r _).2 j (h.trans_eq hl.symm), hj j h, List.map_cons, rowDot]⟩
  | [], rows => by simp [rowsVecMul, rowDot, List.getD_eq_getElem?_getD]
  | _ :: _, [] => by simp [rowsVecMul, rowDot, List.getD_eq_getElem?_getD]

/-- `rowsVecMul` gives `n` entries. -/
theorem length_rowsVecMul (n : ℕ) (w : List ℚ) (rows : List (List ℚ)) :
    (rowsVecMul n w rows).length = n :=
  (rowsVecMul_spec n w rows).1

/-- `rowsVecMul` computes the product `w ᵥ* M` of a row vector with `k` entries and the `k × n`
matrix of the rows. -/
theorem ofList_rowsVecMul (n k : ℕ) {w : List ℚ} (hw : w.length ≤ k) (rows : List (List ℚ)) :
    ofList n (rowsVecMul n w rows) = ofList k w ᵥ* ofLists k n rows := by
  funext j
  rw [ofList_apply, (rowsVecMul_spec n w rows).2 j j.is_lt, rowDot_eq_sum _ hw]
  simp only [vecMul, dotProduct, ofList_apply, ofLists_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  exact List.getD_map (l := rows) (d := []) (f := fun r : List ℚ => r.getD j 0)

/-- `rowsVecMul` computes the product of a row vector with the real matrix. -/
theorem realOfList_rowsVecMul (n k : ℕ) {w : List ℚ} (hw : w.length ≤ k) (rows : List (List ℚ)) :
    realOfList n (rowsVecMul n w rows) = realOfList k w ᵥ* realOfRows k n rows := by
  funext j
  simp only [realOfList, ofList_rowsVecMul n k hw]
  exact RingHom.map_vecMul (Rat.castHom ℝ) (ofLists k n rows) (ofList k w) j

/-- The first `n` entries of a list read as the same vector of `n` entries. -/
theorem ofList_take {α : Type*} [Zero α] (n : ℕ) (l : List α) :
    ofList n (l.take n) = ofList n l := by
  funext i
  simp [ofList_apply, List.getD_eq_getElem?_getD, i.is_lt]

/-- The rows of `A * B` for `A` read as `l × m` and `B` as `m × n`, each as a combination of the
rows of `B` (`rowsVecMul`): the cost is that of the nonzero entries of `A`. -/
@[expose] def rowsMulRowwise (l m n : ℕ) (A B : List (List ℚ)) : List (List ℚ) :=
  (List.range l).map fun i => rowsVecMul n ((A.getD i []).take m) B

/-- `rowsMulRowwise` computes the matrix product, with no shape hypothesis on `A` or `B`. -/
theorem ofLists_rowsMulRowwise (l m n : ℕ) (A B : List (List ℚ)) :
    ofLists l n (rowsMulRowwise l m n A B) = ofLists l m A * ofLists m n B := by
  ext i j
  have hi : (rowsMulRowwise l m n A B).getD i [] = rowsVecMul n ((A.getD i []).take m) B := by
    simp [rowsMulRowwise, List.getD_eq_getElem?_getD]
  rw [ofLists_apply, hi, ofList_rowsVecMul n m (List.length_take_le _ _), ofList_take]
  simp only [vecMul, dotProduct, Matrix.mul_apply, ofLists_apply]

/-- The rows of `A *ᵥ v` for `A` read as `m × n`, as a combination of the columns of `A`: the same
product as `rowsMulVec` (`ofList_rowsMulVecNZ`), at the cost of the nonzero entries of `v`. The
kernel computes the transposed rows once for all vectors that meet the same matrix. -/
@[expose] def rowsMulVecNZ (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) : List ℚ :=
  rowsVecMul m (v.take n) (ListMatrix.transpose n A)

/-- `rowsMulVecNZ` computes the product of `A`, read as `m × n`, with `v`. -/
theorem ofList_rowsMulVecNZ (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    ofList m (rowsMulVecNZ m n A v) = ofLists m n A *ᵥ ofList n v := by
  rw [rowsMulVecNZ, ofList_rowsVecMul m n (List.length_take_le _ _), ofList_take,
    ofLists_transpose, vecMul_transpose]

/-- `rowsMulVecNZ` computes the product of the real matrix with the real vector. -/
theorem realOfRows_mulVecNZ (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    realOfRows m n A *ᵥ realOfList n v = realOfList m (rowsMulVecNZ m n A v) := by
  ext i
  rw [realOfList, ofList_rowsMulVecNZ]
  exact (RingHom.map_mulVec (Rat.castHom ℝ) (ofLists m n A) (ofList n v) i).symm

/-- An entry of `rowsMulVec`, read with `List.getD`, is the entry of the real product. -/
theorem cast_getD_rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) (i : Fin m) :
    ((rowsMulVec m n A v).getD i 0 : ℝ) = (realOfRows m n A *ᵥ realOfList n v) i := by
  rw [realOfRows_mulVec]
  simp [realOfList, ofList_apply]

/-- An accepted `isZeroRows` gives the zero real matrix. -/
theorem realOfRows_eq_zero {m n : ℕ} {rows : List (List ℚ)}
    (h : isZeroRows m n rows = true) : realOfRows m n rows = 0 := by
  rw [realOfRows, isZeroRows_iff.1 h, Matrix.map_zero _ Rat.cast_zero]

/-! ### Casts of the row computations -/

/-- A ring homomorphism carries `quadForm` to the quadratic form of the mapped matrix and
vector. -/
theorem map_quadForm {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β)
    (n : ℕ) (P : List (List α)) (x : List α) :
    f (quadForm n P x) = (f ∘ ofList n x) ⬝ᵥ (ofLists n n P).map f *ᵥ (f ∘ ofList n x) := by
  have h : f ∘ (ofLists n n P *ᵥ ofList n x) = (ofLists n n P).map f *ᵥ (f ∘ ofList n x) :=
    funext fun i => f.map_mulVec _ _ i
  rw [quadForm_eq, f.map_dotProduct, h]

/-- `quadForm` computes the real quadratic form `xᵀ P x`. -/
theorem cast_quadForm (n : ℕ) (P : List (List ℚ)) (x : List ℚ) :
    ((quadForm n P x : ℚ) : ℝ) = realOfList n x ⬝ᵥ realOfRows n n P *ᵥ realOfList n x :=
  map_quadForm (Rat.castHom ℝ) n P x

/-! ### Integer rows over shared denominators

Exact checkers can keep their data as integers over one positive denominator per vector or
matrix, so that the kernel multiplies and adds integers instead of normalizing rationals. -/

/-- `a • v + b • w` for integer vectors padded with zeros. -/
@[expose] def zLin (a b : ℤ) (v w : List ℤ) : List ℤ :=
  List.zipWithAll (fun x y => a * x.getD 0 + b * y.getD 0) v w

private theorem getD_map_mul (a : ℤ) (xs : List ℤ) (k : ℕ) :
    (xs.map (a * ·)).getD k 0 = a * xs.getD k 0 := by
  rw [show (0 : ℤ) = a * 0 by simp, List.getD_map, mul_zero]

private theorem getD_zLin (a b : ℤ) (v w : List ℤ) (k : ℕ) :
    (zLin a b v w).getD k 0 = a * v.getD k 0 + b * w.getD k 0 := by
  simp only [zLin, List.getD_eq_getElem?_getD, List.getElem?_zipWithAll]
  cases v[k]? <;> cases w[k]? <;> simp

/-- `zLin` computes `a • v + b • w`. -/
theorem ofList_zLin (n : ℕ) (a b : ℤ) (v w : List ℤ) :
    ofList n (zLin a b v w) = a • ofList n v + b • ofList n w := by
  ext i
  simp only [ofList_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, getD_zLin]

/-- The real vector of a list of integers. -/
abbrev realOfZ (n : ℕ) (l : List ℤ) : Fin n → ℝ := fun i => ((ofList n l i : ℤ) : ℝ)

/-- The real matrix of integer rows. -/
abbrev realOfZRows (n : ℕ) (L : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (ofLists n n L).map ((↑) : ℤ → ℝ)

/-- `rowsMulVec` over `ℤ` computes the real matrix-vector product. -/
theorem realOfZ_rowsMulVec (n : ℕ) (A : List (List ℤ)) (v : List ℤ) :
    realOfZ n (rowsMulVec n n A v) = realOfZRows n A *ᵥ realOfZ n v := by
  funext i
  simp only [realOfZ, ofList_rowsMulVec]
  exact (Int.castRingHom ℝ).map_mulVec _ _ i

/-- Multiplying a list of integers by `a` multiplies its real vector by `a`. -/
theorem realOfZ_map_mul (n : ℕ) (a : ℤ) (v : List ℤ) :
    realOfZ n (v.map (a * ·)) = (a : ℝ) • realOfZ n v := by
  funext i
  simp only [realOfZ, ofList_apply, getD_map_mul, Int.cast_mul, Pi.smul_apply, smul_eq_mul]

/-- `zLin` computes `a • v + b • w` over `ℝ`. -/
theorem realOfZ_zLin (n : ℕ) (a b : ℤ) (v w : List ℤ) :
    realOfZ n (zLin a b v w) = (a : ℝ) • realOfZ n v + (b : ℝ) • realOfZ n w := by
  funext i
  simp only [realOfZ, ofList_apply, getD_zLin, Int.cast_add, Int.cast_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- `quadForm` over `ℤ` computes the real quadratic form `xᵀ P x`. -/
theorem cast_quadForm_int (n : ℕ) (P : List (List ℤ)) (x : List ℤ) :
    ((quadForm n P x : ℤ) : ℝ) = realOfZ n x ⬝ᵥ realOfZRows n P *ᵥ realOfZ n x :=
  map_quadForm (Int.castRingHom ℝ) n P x

/-- A list of rationals over the denominator `D`. -/
@[expose] def ratOfZ (D : ℕ) (l : List ℤ) : List ℚ := l.map fun x : ℤ => (x : ℚ) / D

/-- Rational rows over the denominator `a`. -/
@[expose] def ratRowsOfZ (a : ℕ) (L : List (List ℤ)) : List (List ℚ) := L.map (ratOfZ a)

/-- A list of integers over the denominator `D`, read as a real vector, is `D⁻¹` times the
integer vector. -/
theorem realOfList_ratOfZ (n D : ℕ) (l : List ℤ) :
    realOfList n (ratOfZ D l) = ((D : ℝ)⁻¹) • realOfZ n l := by
  funext i
  simp only [realOfList, realOfZ, ofList_apply, Pi.smul_apply, smul_eq_mul, ratOfZ]
  rw [show (0 : ℚ) = (fun x : ℤ => (x : ℚ) / D) 0 by simp, List.getD_map]
  push_cast
  ring

/-- Integer rows over the denominator `a`, read as a real matrix, are `a⁻¹` times the integer
matrix. -/
theorem realOfRows_ratRowsOfZ (n a : ℕ) (L : List (List ℤ)) :
    realOfRows n n (ratRowsOfZ a L) = ((a : ℝ)⁻¹) • realOfZRows n L := by
  ext i j
  simp only [realOfRows, realOfZRows, ratRowsOfZ, Matrix.map_apply, ofLists_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [show ([] : List ℚ) = ratOfZ a [] from rfl, List.getD_map]
  have := congrFun (realOfList_ratOfZ n a (L.getD i [])) j
  simpa only [realOfList, realOfZ, Pi.smul_apply, smul_eq_mul] using this

/-- A row of a matrix from its list of rows, applied to a vector. -/
theorem sum_rowsEntry {p q : ℕ} (M : List (List ℚ)) (i : Fin p) (x : Fin q → ℝ) :
    ∑ j : Fin q, (rowsEntry M i j : ℝ) * x j = ((ofLists p q M).map ((↑) : ℚ → ℝ) *ᵥ x) i := by
  simp [rowsEntry, mulVec, dotProduct, ofLists_apply, ofList_apply]

/-- A row of a product of matrices from their lists of rows, applied to a vector. -/
theorem sum_rowsEntry_mul {m n q : ℕ} (M N : List (List ℚ)) (k : Fin m) (x : Fin q → ℝ) :
    ∑ j : Fin q, (rowsEntry (rowsMul m n q M N) k j : ℝ) * x j =
      ((ofLists m n M).map ((↑) : ℚ → ℝ) *ᵥ ((ofLists n q N).map ((↑) : ℚ → ℝ) *ᵥ x)) k := by
  rw [sum_rowsEntry, ofLists_rowsMul, Matrix.map_mul_ratCast, mulVec_mulVec]

end Cslib.LinearAlgebra
