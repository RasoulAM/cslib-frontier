/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
public import CslibFrontier.Foundations.Data.Rat.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# Executable Bareiss–Jordan elimination over `ℚ` and coefficient bit-length bounds

This module provides executable list-matrix Bareiss–Jordan elimination over `ℤ` and `ℚ`, proved
equivalent to the minor-scaled Bareiss–Jordan matrix `Matrix.bareissMatrix` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss`.

## References and local adaptations

* Alexander Schrijver, *Theory of Linear and Integer Programming* (Wiley, 1986), Section 3.2,
  Theorem 3.2 (pp. 29–30, determinant encoding-size bound) and Section 3.3, Theorem 3.3
  (pp. 32–33), Corollary 3.3a (pp. 33–34), and the Gauss–Jordan discussion with Equations
  (28)–(30) (p. 35).
* **Local adaptation:** Whereas Schrijver's Section 3.3 analyzes normalized rational Gaussian and
  Gauss–Jordan elimination directly over `ℚ`, this module clears row denominators upfront
  (`clearDenoms`) and runs fraction-free Sylvester–Bareiss minor-scaled Gauss–Jordan updates over
  `ℤ` (`bareissElimCols`), bounding all intermediate integer entries and output numerators and
  denominators via the explicit Hadamard/factorial bound `stageEntryBound`.

## Main definitions

* `IntTable`, `RatTable`, `BareissState`, `RationalElimResult`, `LinearSystemInput`,
  `LinearSolveResult`: explicit row-major matrix and elimination records.
* `clearDenoms`, `clearDenomsImpl`: clears row denominators of a `RatTable` to produce an exact
  `IntTable`, with a linear-pass `@[csimp]` implementation.
* `bareissStep`, `bareissStepImpl`, `bareissElimCols`, `bareissElimColsImpl`, `bareissElim`:
  column-by-column fraction-free Bareiss–Jordan integer elimination, with array-backed `@[csimp]`
  implementations.
* `rationalElim`, `rationalElimImpl`, `ratRref`, `ratRank`, `ratRowBasis`, `ratKernelBasis`,
  `augmentRatTable`, `augmentRatTableImpl`, `ratSolve`, `ratSolveImpl`, `ratMatrixInvViaSolve`:
  rational reduced row echelon form, exact rank, linearly independent row and kernel bases,
  canonical linear system solving with certified inconsistency and array-backed `@[csimp]`
  implementations, and columnwise matrix inversion via `ratSolve`.
* `stageEntryBound`: uniform Hadamard/factorial bound on intermediate integer entries and output
  rational numerators and denominators.

## Main results

* `bareissElimCols_inv`: loop invariant equating executable `Int.ediv` updates with
  `Matrix.bareissMatrix` and certifying exact divisibility, echelon zeroes, and pivot determinants.
* `rationalElim_spec`, `ratRref_isReducedRowEchelon`, `ratRank_eq`: `rationalElim` produces a
  genuine `Matrix.IsPivotedBy` / `Matrix.IsReducedRowEchelon` matrix over `ℚ` preserving row space
  and rank, with linearly independent spanning row and kernel bases.
* `ratSolve_spec`, `ratSolve_ofMatrix_eq_inv_mulVec`, `ratMatrixInvViaSolve_entry`: `ratSolve`
  returns a canonical solution vector iff `A *ᵥ x = b` is consistent, returns
  `some (List.ofFn (M⁻¹ *ᵥ b))` for invertible `M`, and yields exact matrix inverse entries via
  `ratMatrixInvViaSolve`.
* `bareissInv_entry_bound`, `size_stageEntryBound_le`, `rationalElim_entry_bounds`,
  `ratSolve_entry_bounds`: polynomial Hadamard/factorial entry magnitude and `Nat.size`
  bit-length bounds for all intermediate states and rational outputs.
* `clearDenoms_eq_clearDenomsImpl`, `bareissStep_eq_bareissStepImpl`,
  `bareissElimCols_eq_bareissElimColsImpl`, `rationalElim_eq_rationalElimImpl`,
  `augmentRatTable_eq_augmentRatTableImpl`, `ratSolve_eq_ratSolveImpl`: unconditional `@[csimp]`
  equivalences linking the list specifications to their array-backed runtime implementations.
-/

public section

namespace Cslib.LinearAlgebra

open Finset Submodule Matrix
open scoped Matrix BigOperators

/-! ### Explicit table and elimination record types -/

/-- Explicit row-major integer matrix. -/
abbrev IntTable := Cslib.RowTable ℤ

/-- Explicit row-major rational matrix. -/
abbrev RatTable := Cslib.RowTable ℚ

/-- Intermediate state of column-by-column Bareiss–Jordan integer elimination. -/
structure BareissState where
  /-- Current minor-scaled integer table. -/
  table : IntTable
  /-- Current nonzero pivot determinant (`1` initially). -/
  pivotDet : ℤ
  /-- Ordered distinct pivot row indices selected so far. -/
  pivotRows : List ℕ
  /-- Strictly increasing pivot column indices selected so far. -/
  pivotCols : List ℕ
  deriving Repr

/-- Complete output of Bareiss–Jordan elimination on a rational matrix. -/
structure RationalElimResult where
  /-- Reduced row echelon rational matrix of the same shape, pivot rows first. -/
  rref : RatTable
  /-- Exact rank (`= pivotRows.length = pivotCols.length`). -/
  rank : ℕ
  /-- Pivot row indices in the original matrix forming a basis of the row space. -/
  pivotRows : List ℕ
  /-- Strictly increasing pivot column indices. -/
  pivotCols : List ℕ
  /-- Non-pivot column indices in ascending order. -/
  nonPivotCols : List ℕ
  /-- Kernel basis vectors, one per non-pivot column. -/
  kernelBasis : List (List ℚ)
  deriving Repr

/-- Input linear system `A x = b` over `ℚ`. -/
structure LinearSystemInput where
  /-- Coefficient matrix `A`. -/
  matrix : RatTable
  /-- Right-hand side vector `b`. -/
  rhs : List ℚ
  deriving Repr

/-- Output of Bareiss–Jordan linear solving for `A x = b`. -/
structure LinearSolveResult where
  /-- Canonical solution vector supported on pivot columns if consistent, or `none`. -/
  solution : Option (List ℚ)
  /-- Pivot row indices selected during elimination. -/
  pivotRows : List ℕ
  /-- Pivot column indices selected during elimination. -/
  pivotCols : List ℕ
  deriving Repr

deriving instance DecidableEq for BareissState, RationalElimResult, LinearSystemInput,
  LinearSolveResult

/-! ### Row denominator clearing -/

/-- Product of denominators of all entries in a rational row. -/
@[expose] def rowDenomProd (r : List ℚ) : ℕ :=
  r.foldl (fun acc q => acc * q.den) 1

/-- Scale a rational row by `rowDenomProd r`, producing an exact integer row. -/
@[expose] def clearRow (r : List ℚ) : List ℤ :=
  let d := rowDenomProd r
  r.map fun q => q.num * Int.ofNat (d / q.den)

/-- Normalized rational row extracted at row index `i` of length `M.numCols`. -/
@[expose] def normalizedRatRow (M : RatTable) (i : ℕ) : List ℚ :=
  (List.range M.numCols).map fun j => M.entry i j

/-- Normalize and clear row denominators of a `RatTable`, unconditionally producing a well-formed
`IntTable` of identical dimensions. -/
@[expose] def clearDenoms (M : RatTable) : IntTable :=
  ⟨M.numRows, M.numCols, (List.range M.numRows).map fun i => clearRow (normalizedRatRow M i)⟩

/-- Truncate or zero-pad a row list to exact length `n` in one linear pass. -/
private def padRow {α : Type*} [Zero α] (n : ℕ) (r : List α) : List α :=
  let t := r.take n
  t ++ List.replicate (n - t.length) 0

private theorem padRow_eq_map_range {α : Type*} [Zero α] (n : ℕ) (r : List α) :
    padRow n r = (List.range n).map fun j => r.getD j 0 := by
  refine List.ext_getElem (by
    simp only [padRow, List.length_append, List.length_take, List.length_replicate,
      List.length_map, List.length_range]
    omega) fun j _ hj => ?_
  simp only [padRow, List.getElem_map, List.getElem_range]
  by_cases hjt : j < (r.take n).length
  · rw [List.getElem_append_left hjt, List.getElem_take,
      List.getD_eq_getElem _ _ (by simp only [List.length_take] at hjt; omega)]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hjt), List.getElem_replicate,
      List.getD_eq_default _ _ (by
        simp only [List.length_take, List.length_map, List.length_range] at hjt hj; omega)]

private theorem clearRow_replicate_zero (n : ℕ) :
    clearRow (List.replicate n (0 : ℚ)) = List.replicate n 0 := by
  simp only [clearRow, List.map_replicate, Rat.num_zero, zero_mul]

/-- Linear-pass compiled implementation of `clearDenoms`, walking `M.rows` directly without
repeated linked-list indexing. -/
def clearDenomsImpl (M : RatTable) : IntTable :=
  let t := (M.rows.take M.numRows).map fun r => clearRow (padRow M.numCols r)
  ⟨M.numRows, M.numCols, t ++ List.replicate (M.numRows - t.length) (List.replicate M.numCols 0)⟩

/-- Proved compiler replacement of `clearDenoms` by `clearDenomsImpl`. -/
@[csimp] theorem clearDenoms_eq_clearDenomsImpl : @clearDenoms = @clearDenomsImpl := by
  funext M
  simp only [clearDenoms, clearDenomsImpl]
  congr 1
  refine List.ext_getElem (by
    simp only [List.length_map, List.length_range, List.length_append, List.length_take,
      List.length_replicate]
    omega) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range, normalizedRatRow]
  by_cases hit : i < ((M.rows.take M.numRows).map fun r => clearRow (padRow M.numCols r)).length
  · have hi_rows : i < M.rows.length := by
      simp only [List.length_map, List.length_take] at hit; omega
    rw [List.getElem_append_left hit, List.getElem_map, List.getElem_take]
    congr 1
    rw [padRow_eq_map_range]
    refine List.map_congr_left fun j _ => ?_
    simp only [Cslib.RowTable.entry, List.getD_eq_getElem _ _ hi_rows]
  · have hi_ge : M.rows.length ≤ i := by
      simp only [List.length_map, List.length_take, List.length_range] at hit hi; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hit), List.getElem_replicate,
      ← clearRow_replicate_zero M.numCols]
    congr 1
    refine List.ext_getElem (by
      simp only [List.length_map, List.length_range, List.length_replicate]) fun j _ _ => ?_
    simp only [List.getElem_map, List.getElem_replicate,
      Cslib.RowTable.entry, List.getD_eq_default _ _ hi_ge, List.getD_nil]

/-- Per-row positive integer multiplier produced by `clearDenoms M`. -/
def rowMultiplier (M : RatTable) (i : Fin M.numRows) : ℕ :=
  rowDenomProd (normalizedRatRow M i.val)

private theorem rowDenomProd_eq_prod (r : List ℚ) :
    rowDenomProd r = (r.map Rat.den).prod := by
  rw [rowDenomProd, List.prod_eq_foldl, List.foldl_map]

theorem rowDenomProd_pos (r : List ℚ) : 0 < rowDenomProd r := by
  rw [rowDenomProd_eq_prod]
  exact List.prod_pos (by simp [Rat.den_pos])

theorem den_dvd_rowDenomProd {r : List ℚ} {q : ℚ} (hq : q ∈ r) :
    q.den ∣ rowDenomProd r := by
  rw [rowDenomProd_eq_prod]
  exact List.dvd_prod (List.mem_map_of_mem hq)

theorem cast_clearRow_mem {r : List ℚ} {q : ℚ} (hq : q ∈ r) :
    ((q.num * Int.ofNat (rowDenomProd r / q.den) : ℤ) : ℚ) = (rowDenomProd r : ℚ) * q := by
  obtain ⟨e, he⟩ := den_dvd_rowDenomProd hq
  rw [he, Nat.mul_div_cancel_left e q.den_pos]
  push_cast [Int.ofNat_eq_natCast]
  linear_combination -(e : ℚ) * Rat.mul_den_eq_num q

theorem clearDenoms_wellFormed (M : RatTable) : (clearDenoms M).WellFormed := by
  refine ⟨by simp [clearDenoms], fun r hr => ?_⟩
  simp only [clearDenoms, List.mem_map, List.mem_range] at hr
  obtain ⟨i, _, rfl⟩ := hr
  simp [clearRow, normalizedRatRow, clearDenoms]

theorem rowMultiplier_pos (M : RatTable) (i : Fin M.numRows) : 0 < rowMultiplier M i :=
  rowDenomProd_pos _

private theorem clearDenoms_entry_eq (M : RatTable) (i : Fin M.numRows) (j : Fin M.numCols) :
    (clearDenoms M).toMatrix i j =
      (M.toMatrix i j).num * Int.ofNat (rowMultiplier M i / (M.toMatrix i j).den) := by
  simp only [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry, clearDenoms]
  rw [List.getD_map_range _ [] i.isLt]
  simp only [clearRow, normalizedRatRow, List.map_map, Function.comp_def]
  exact List.getD_map_range _ 0 j.isLt

theorem clearDenoms_toMatrix_apply (M : RatTable) (i : Fin M.numRows) (j : Fin M.numCols) :
    ((clearDenoms M).toMatrix i j : ℚ) = (rowMultiplier M i : ℚ) * M.toMatrix i j := by
  rw [clearDenoms_entry_eq M i j]
  exact cast_clearRow_mem (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)

theorem rowDenomProd_le_pow {r : List ℚ} {b : ℕ} (hb : ∀ q ∈ r, q.den ≤ 2 ^ b) :
    rowDenomProd r ≤ 2 ^ (r.length * b) := by
  rw [rowDenomProd_eq_prod]
  refine (List.prod_le_pow_length (r.map Rat.den) (2 ^ b) (by simpa using hb)).trans_eq ?_
  rw [List.length_map, ← pow_mul, Nat.mul_comm]

theorem clearDenoms_abs_le (M : RatTable) {b : ℕ}
    (hb : ∀ i : Fin M.numRows, ∀ j : Fin M.numCols,
      (M.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (M.toMatrix i j).den ≤ 2 ^ b)
    (i : Fin M.numRows) (j : Fin M.numCols) :
    |(clearDenoms M).toMatrix i j| ≤ ((2 ^ ((M.numCols + 1) * b) : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le, clearDenoms_entry_eq M i j, Int.natAbs_mul]
  change (M.toMatrix i j).num.natAbs * (rowMultiplier M i / (M.toMatrix i j).den) ≤ _
  have hprod : rowMultiplier M i ≤ 2 ^ (M.numCols * b) := by
    simpa only [rowMultiplier, normalizedRatRow, List.length_map, List.length_range] using
      rowDenomProd_le_pow (r := normalizedRatRow M i.val) fun q hq => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
        exact (hb i ⟨c, List.mem_range.mp hc⟩).2
  calc _ ≤ 2 ^ b * 2 ^ (M.numCols * b) :=
        Nat.mul_le_mul (hb i j).1 ((Nat.div_le_self _ _).trans hprod)
    _ = 2 ^ ((M.numCols + 1) * b) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, mul_comm]

/-! ### Executable Bareiss–Jordan elimination over `ℤ` -/

/-- Find the first unpivoted row index `< st.table.numRows` with a nonzero entry in column `c`. -/
@[expose] def findPivotRow (st : BareissState) (c : ℕ) : Option ℕ :=
  (List.range st.table.numRows).find? fun r =>
    !st.pivotRows.contains r && decide (st.table.entry r c ≠ 0)

/-- Perform one column step of Bareiss–Jordan elimination on column `c`. -/
@[expose] def bareissStep (st : BareissState) (c : ℕ) : BareissState :=
  match findPivotRow st c with
  | none => st
  | some p =>
    let pivVal := st.table.entry p c
    let prevDet := st.pivotDet
    let m := st.table.numRows
    let n := st.table.numCols
    let nextTable : IntTable :=
      Cslib.RowTable.tabulate m n fun i j =>
        if i = p then st.table.entry p j
        else
          (pivVal * st.table.entry i j - st.table.entry i c * st.table.entry p j) / prevDet
    { table := nextTable
      pivotDet := pivVal
      pivotRows := st.pivotRows ++ [p]
      pivotCols := st.pivotCols ++ [c] }

/-- Entry lookup in a row-major `Array (Array ℤ)`, defaulting to `0` out of bounds. -/
private def matEntry (mat : Array (Array ℤ)) (r c : ℕ) : ℤ :=
  (mat.getD r #[]).getD c 0

/-- Convert the first `T.numRows` rows of an `IntTable` into an `Array (Array ℤ)`. -/
private def tableToMat (T : IntTable) : Array (Array ℤ) :=
  (T.rows.take T.numRows).toArray.map List.toArray

private theorem matEntry_tableToMat (T : IntTable) {r : ℕ} (hr : r < T.numRows) (c : ℕ) :
    matEntry (tableToMat T) r c = T.entry r c := by
  simp only [matEntry, tableToMat, Cslib.RowTable.entry, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, List.getElem?_toArray, List.getElem?_take, ite_eq_left hr]
  cases h : T.rows[r]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, Array.getElem?_empty,
      List.getD_eq_getElem?_getD, h, List.getElem?_nil]
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_toArray,
      List.getD_eq_getElem?_getD, h]

/-- Build a boolean membership array of size `m` marking every index `< m` appearing in `idxs`. -/
private def markRows (m : ℕ) (idxs : List ℕ) : Array Bool :=
  idxs.foldl (fun a r => a.setIfInBounds r true) (Array.replicate m false)

private theorem markRows_foldl_spec (idxs : List ℕ) :
    ∀ a : Array Bool,
      (idxs.foldl (fun acc r => acc.setIfInBounds r true) a).size = a.size ∧
      ∀ r < a.size,
        (idxs.foldl (fun acc r => acc.setIfInBounds r true) a).getD r false =
          (a.getD r false || idxs.contains r) := by
  induction idxs with
  | nil =>
    intro a
    exact ⟨rfl, fun r _ => by simp only [List.foldl_nil, List.contains_nil, Bool.or_false]⟩
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    obtain ⟨hsz, hget⟩ := ih (a.setIfInBounds x true)
    refine ⟨hsz.trans Array.size_setIfInBounds, fun r hr => ?_⟩
    rw [hget r (by rw [Array.size_setIfInBounds]; exact hr)]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, List.contains_cons]
    by_cases hxr : x = r
    · subst hxr
      rw [ite_eq_left rfl, ite_eq_left hr, Option.getD_some, Bool.true_or,
        beq_self_eq_true, Bool.true_or, Bool.or_true]
    · rw [ite_eq_right hxr, ← Array.getD_eq_getD_getElem?, beq_false_of_ne (Ne.symm hxr),
        Bool.false_or]

private theorem getD_markRows (m : ℕ) (idxs : List ℕ) {r : ℕ} (hr : r < m) :
    (markRows m idxs).getD r false = idxs.contains r := by
  have h := (markRows_foldl_spec idxs (Array.replicate m false)).2 r
    (by rw [Array.size_replicate]; exact hr)
  rw [markRows, h, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hr,
    Option.getD_some, Bool.false_or]

/-- Scan rows `r, r + 1, ..., m - 1` for the first unpivoted row with `entry r ≠ 0`. -/
private def findPivotRowByGo (entry : ℕ → ℤ) (usedRow : Array Bool) (m r : ℕ) : Option ℕ :=
  if _ : r < m then
    if !usedRow.getD r false && entry r != 0 then
      some r
    else
      findPivotRowByGo entry usedRow m (r + 1)
  else
    none
termination_by m - r

private theorem findPivotRowByGo_eq_find?_range' (entry : ℕ → ℤ)
    (usedRow : Array Bool) {m : ℕ} (p : ℕ → Bool)
    (hp : ∀ r < m, (!usedRow.getD r false && entry r != 0) = p r) :
    ∀ d r, r + d = m → findPivotRowByGo entry usedRow m r = (List.range' r d).find? p
  | 0, r, hd => by
    unfold findPivotRowByGo
    rw [dite_eq_right (by omega), List.range'_zero, List.find?_nil]
  | d + 1, r, hd => by
    unfold findPivotRowByGo
    have hr : r < m := by omega
    rw [dite_eq_left hr, hp r hr, List.range'_succ, List.find?_cons]
    cases p r
    · exact findPivotRowByGo_eq_find?_range' entry usedRow p hp d (r + 1) (by omega)
    · rfl

private theorem findPivotRowBy_eq (entry : ℕ → ℤ) (usedRow : Array Bool)
    {st : BareissState} {m c : ℕ} (hm : st.table.numRows = m)
    (hused : ∀ r < m, usedRow.getD r false = st.pivotRows.contains r)
    (hentry : ∀ r < m, entry r = st.table.entry r c) :
    findPivotRowByGo entry usedRow m 0 = findPivotRow st c := by
  rw [findPivotRow, hm, List.range_eq_range']
  refine findPivotRowByGo_eq_find?_range' entry usedRow _ (fun r hr => ?_) m 0 (Nat.zero_add m)
  rw [hused r hr, hentry r hr]
  by_cases h0 : st.table.entry r c = 0
  · simp only [h0, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false]
  · have hne : (st.table.entry r c != 0) = true := bne_iff_ne.mpr h0
    simp only [hne, ne_eq, h0, not_false_eq_true, decide_true]

/-- Update one non-pivot row `row` using hoisted pivot row `pivRow` in `O(n)` array reads. -/
private def updateBareissRow (pivRow row : Array ℤ) (n c : ℕ) (pivVal prevDet : ℤ) : Array ℤ :=
  let aic := row.getD c 0
  if aic == 0 then
    Array.ofFn (n := n) fun j =>
      let aij := row.getD j.val 0
      if aij == 0 then 0 else (pivVal * aij) / prevDet
  else
    Array.ofFn (n := n) fun j =>
      let aij := row.getD j.val 0
      let pj := pivRow.getD j.val 0
      if pj == 0 then
        if aij == 0 then 0 else (pivVal * aij) / prevDet
      else
        (pivVal * aij - aic * pj) / prevDet

private theorem size_updateBareissRow (pivRow row : Array ℤ) (n c : ℕ) (pivVal prevDet : ℤ) :
    (updateBareissRow pivRow row n c pivVal prevDet).size = n := by
  unfold updateBareissRow
  dsimp only
  split <;> exact Array.size_ofFn

private theorem getElem_updateBareissRow (pivRow row : Array ℤ) {n c j : ℕ}
    (pivVal prevDet : ℤ) (hj : j < n) :
    (updateBareissRow pivRow row n c pivVal prevDet)[j]'(by
      rw [size_updateBareissRow]; exact hj) =
      (pivVal * row.getD j 0 - row.getD c 0 * pivRow.getD j 0) / prevDet := by
  unfold updateBareissRow
  dsimp only
  split
  · rename_i haic
    have h0 : row.getD c 0 = 0 := beq_iff_eq.mp haic
    rw [Array.getElem_ofFn]
    dsimp only
    split
    · rename_i haij
      have hj0 : row.getD j 0 = 0 := beq_iff_eq.mp haij
      rw [h0, hj0, mul_zero, zero_mul, sub_self, Int.zero_ediv]
    · rw [h0, zero_mul, sub_zero]
  · rw [Array.getElem_ofFn]
    dsimp only
    split
    · rename_i hpj
      have hpj0 : pivRow.getD j 0 = 0 := beq_iff_eq.mp hpj
      split
      · rename_i haij
        have hj0 : row.getD j 0 = 0 := beq_iff_eq.mp haij
        rw [hpj0, hj0, mul_zero, mul_zero, sub_self, Int.zero_ediv]
      · rw [hpj0, mul_zero, sub_zero]
    · rfl

/-- Perform one array-backed Bareiss pivot update on `mat`, producing an exact `m × n` array. -/
private def bareissPivotMat (mat : Array (Array ℤ)) (m n p c : ℕ) (prevDet : ℤ) :
    Array (Array ℤ) :=
  let pivRow := mat.getD p #[]
  let pivVal := pivRow.getD c 0
  let normPivRow :=
    if pivRow.size == n then pivRow else Array.ofFn (n := n) fun j => pivRow.getD j.val 0
  Array.ofFn (n := m) fun i =>
    if i.val == p then normPivRow
    else updateBareissRow pivRow (mat.getD i.val #[]) n c pivVal prevDet

private theorem size_bareissPivotMat (mat : Array (Array ℤ)) (m n p c : ℕ) (prevDet : ℤ) :
    (bareissPivotMat mat m n p c prevDet).size = m :=
  Array.size_ofFn

private theorem size_getElem_bareissPivotMat (mat : Array (Array ℤ)) (m n p c : ℕ) (prevDet : ℤ)
    {i : ℕ} (hi : i < (bareissPivotMat mat m n p c prevDet).size) :
    (bareissPivotMat mat m n p c prevDet)[i].size = n := by
  simp only [bareissPivotMat, Array.getElem_ofFn]
  split
  · split
    · rename_i hsz
      exact beq_iff_eq.mp hsz
    · exact Array.size_ofFn
  · exact size_updateBareissRow _ _ _ _ _ _

private theorem matEntry_bareissPivotMat_of_lt (mat : Array (Array ℤ)) {m n p c i j : ℕ}
    (prevDet : ℤ) (hi : i < m) (hj : j < n) :
    matEntry (bareissPivotMat mat m n p c prevDet) i j =
      if i = p then matEntry mat p j
      else
        (matEntry mat p c * matEntry mat i j - matEntry mat i c * matEntry mat p j) / prevDet := by
  simp only [matEntry, bareissPivotMat, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hi, Option.getD_some]
  by_cases hip : i = p
  · rw [ite_eq_left hip, beq_iff_eq.mpr hip, ite_eq_left rfl]
    split
    · rfl
    · rw [Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  · rw [ite_eq_right hip, beq_false_of_ne hip, ite_eq_right Bool.false_ne_true]
    rw [Array.getElem?_eq_getElem (by rw [size_updateBareissRow]; exact hj), Option.getD_some]
    simpa only [Array.getD_eq_getD_getElem?] using
      getElem_updateBareissRow (mat[p]?.getD #[]) (mat[i]?.getD #[]) (c := c)
        ((mat[p]?.getD #[])[c]?.getD 0) prevDet hj

private theorem matToTable_eq_of_entry {mat : Array (Array ℤ)} {T : IntTable}
    (hT : T.WellFormed) (hm : mat.size = T.numRows)
    (hn : ∀ r (hr : r < mat.size), mat[r].size = T.numCols)
    (hentry : ∀ i < T.numRows, ∀ j < T.numCols, matEntry mat i j = T.entry i j) :
    (⟨T.numRows, T.numCols, mat.toList.map Array.toList⟩ : IntTable) = T := by
  have hwf : (⟨T.numRows, T.numCols, mat.toList.map Array.toList⟩ : IntTable).WellFormed := by
    refine ⟨by simp only [List.length_map, Array.length_toList, hm], fun r hr => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < mat.size := Array.length_toList ▸ hi
    simpa only [Array.length_toList, Array.getElem_toList] using hn i hi'
  refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq hwf hT rfl rfl fun i hi j hj => ?_
  have hi' : i < mat.size := hm.symm ▸ hi
  have hj' : j < mat[i].size := (hn i hi').symm ▸ hj
  have hent : (⟨T.numRows, T.numCols, mat.toList.map Array.toList⟩ : IntTable).entry i j =
      matEntry mat i j := by
    simp only [Cslib.RowTable.entry, matEntry, List.getD_eq_getElem?_getD, List.getElem?_map,
      Array.getElem?_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some, Array.getElem?_eq_getElem hj']
  exact hent.trans (hentry i hi j hj)

/-- Array-backed compiled implementation of `bareissStep`, hoisting row lookups out of the inner
column loop for `O(m * n)` per-step table traversal. -/
def bareissStepImpl (st : BareissState) (c : ℕ) : BareissState :=
  let m := st.table.numRows
  let n := st.table.numCols
  let mat := tableToMat st.table
  let usedRow := markRows m st.pivotRows
  match findPivotRowByGo (fun r => matEntry mat r c) usedRow m 0 with
  | none => st
  | some p =>
    let pivVal := matEntry mat p c
    let nextMat := bareissPivotMat mat m n p c st.pivotDet
    { table := ⟨m, n, nextMat.toList.map Array.toList⟩
      pivotDet := pivVal
      pivotRows := st.pivotRows ++ [p]
      pivotCols := st.pivotCols ++ [c] }

/-- Proved compiler replacement of `bareissStep` by `bareissStepImpl`. -/
@[csimp] theorem bareissStep_eq_bareissStepImpl : @bareissStep = @bareissStepImpl := by
  funext st c
  unfold bareissStep bareissStepImpl
  dsimp only
  have hfind : findPivotRowByGo (fun r => matEntry (tableToMat st.table) r c)
      (markRows st.table.numRows st.pivotRows) st.table.numRows 0 = findPivotRow st c :=
    findPivotRowBy_eq _ _ rfl (fun r hr => getD_markRows _ _ hr)
      (fun r hr => matEntry_tableToMat _ hr c)
  rw [hfind]
  cases h : findPivotRow st c with
  | none => rfl
  | some p =>
    have hp : p < st.table.numRows := List.mem_range.mp (List.mem_of_find?_eq_some h)
    dsimp only
    congr 1
    · refine (matToTable_eq_of_entry (Cslib.RowTable.wellFormed_tabulate _ _ _)
        (size_bareissPivotMat _ _ _ _ _ _)
        (fun r hr => size_getElem_bareissPivotMat _ _ _ _ _ _ hr) fun i hi j hj => ?_).symm
      simp only [Cslib.RowTable.numRows_tabulate, Cslib.RowTable.numCols_tabulate] at hi hj ⊢
      rw [matEntry_bareissPivotMat_of_lt _ _ hi hj, Cslib.RowTable.entry_tabulate_of_lt _ hi hj,
        matEntry_tableToMat _ hp c, matEntry_tableToMat _ hp j, matEntry_tableToMat _ hi j,
        matEntry_tableToMat _ hi c]
    · exact (matEntry_tableToMat st.table hp c).symm

/-- Initial state of Bareiss–Jordan elimination on an integer table. -/
@[expose] def bareissInit (T : IntTable) : BareissState :=
  ⟨T, 1, [], []⟩

/-- Run Bareiss–Jordan elimination across columns `0, …, colLimit - 1`. -/
@[expose] def bareissElimCols (T : IntTable) (colLimit : ℕ) : BareissState :=
  (List.range colLimit).foldl bareissStep (bareissInit T)

/-- Dense row values paired with a sorted list of column indices containing all nonzero entries. -/
private structure BareissRow where
  vals : Array ℤ
  nz : List ℕ

/-- Invariant for a `BareissRow` of exact width `n`. -/
private def BareissRow.OK (n : ℕ) (r : BareissRow) : Prop :=
  r.vals.size = n ∧ r.nz.Pairwise (· < ·) ∧ (∀ j ∈ r.nz, j < n) ∧
    (∀ j < n, j ∉ r.nz → r.vals.getD j 0 = 0)

/-- Strictly increasing merge (deduplicated union) of two sorted column-index lists. -/
private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSorted xs (y :: ys)
    else if y < x then y :: mergeSorted (x :: xs) ys
    else x :: mergeSorted xs ys

private theorem mem_mergeSorted :
    ∀ (xs ys : List ℕ) (z : ℕ), z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, z => by simp only [mergeSorted, List.not_mem_nil, false_or]
  | x :: xs, [], z => by simp only [mergeSorted, List.not_mem_nil, or_false]
  | x :: xs, y :: ys, z => by
    unfold mergeSorted
    split_ifs with hxy hyx
    · rw [List.mem_cons, mem_mergeSorted xs (y :: ys) z]
      simp only [List.mem_cons]
      tauto
    · rw [List.mem_cons, mem_mergeSorted (x :: xs) ys z, List.mem_cons, List.mem_cons]
      tauto
    · have hxeq : x = y := by omega
      subst hxeq
      rw [List.mem_cons, mem_mergeSorted xs ys z, List.mem_cons, List.mem_cons]
      tauto

private theorem pairwise_mergeSorted :
    ∀ {xs ys : List ℕ}, xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      (mergeSorted xs ys).Pairwise (· < ·)
  | [], ys, _, hys => by simpa only [mergeSorted] using hys
  | x :: xs, [], hxs, _ => by simpa only [mergeSorted] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    obtain ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
    obtain ⟨hy_lt, hys'⟩ := List.pairwise_cons.mp hys
    unfold mergeSorted
    split_ifs with hxy hyx
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_mergeSorted hxs' hys⟩
      rcases (mem_mergeSorted xs (y :: ys) z).mp hz with hzx | hzy
      · exact hx_lt z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact hxy
        · exact Nat.lt_trans hxy (hy_lt z hzy')
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_mergeSorted hxs hys'⟩
      rcases (mem_mergeSorted (x :: xs) ys z).mp hz with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzx'
        · exact hyx
        · exact Nat.lt_trans hyx (hx_lt z hzx')
      · exact hy_lt z hzy
    · have hxeq : x = y := by omega
      subst hxeq
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_mergeSorted hxs' hys'⟩
      rcases (mem_mergeSorted xs ys z).mp hz with hzx | hzy
      · exact hx_lt z hzx
      · exact hy_lt z hzy

/-- Collect strictly increasing column indices `< k` where `vals` is nonzero, prepending to
`acc`. -/
private def collectNzGo (vals : Array ℤ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | j + 1, acc => collectNzGo vals j (if vals.getD j 0 == 0 then acc else j :: acc)

private theorem mem_collectNzGo (vals : Array ℤ) :
    ∀ (k : ℕ) (acc : List ℕ) (x : ℕ),
      x ∈ collectNzGo vals k acc ↔ (x < k ∧ vals.getD x 0 ≠ 0) ∨ x ∈ acc
  | 0, acc, x => by simp only [collectNzGo, Nat.not_lt_zero, false_and, false_or]
  | j + 1, acc, x => by
    rw [collectNzGo, mem_collectNzGo vals j]
    split_ifs with h0
    · have hj0 : vals.getD j 0 = 0 := beq_iff_eq.mp h0
      constructor
      · rintro (⟨hx, hne⟩ | hacc)
        · exact Or.inl ⟨Nat.lt_succ_of_lt hx, hne⟩
        · exact Or.inr hacc
      · rintro (⟨hx, hne⟩ | hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · exact Or.inl ⟨hlt, hne⟩
          · exact absurd hj0 hne
        · exact Or.inr hacc
    · have hjne : vals.getD j 0 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      rw [List.mem_cons]
      constructor
      · rintro (⟨hx, hne⟩ | rfl | hacc)
        · exact Or.inl ⟨Nat.lt_succ_of_lt hx, hne⟩
        · exact Or.inl ⟨Nat.lt_succ_self x, hjne⟩
        · exact Or.inr hacc
      · rintro (⟨hx, hne⟩ | hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · exact Or.inl ⟨hlt, hne⟩
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hacc)

private theorem pairwise_collectNzGo (vals : Array ℤ) :
    ∀ (k : ℕ) (acc : List ℕ),
      (∀ x ∈ acc, k ≤ x) → acc.Pairwise (· < ·) → (collectNzGo vals k acc).Pairwise (· < ·)
  | 0, acc, _, hpw => hpw
  | j + 1, acc, hge, hpw => by
    rw [collectNzGo]
    split_ifs
    · exact pairwise_collectNzGo vals j acc (fun x hx => Nat.le_of_succ_le (hge x hx)) hpw
    · refine pairwise_collectNzGo vals j (j :: acc) (fun x hx => ?_)
        (List.pairwise_cons.mpr ⟨fun x hx => hge x hx, hpw⟩)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl x
      · exact Nat.le_of_succ_le (hge x hx')

private theorem bareissRow_ok_collectNz {vals : Array ℤ} {n : ℕ} (hsz : vals.size = n) :
    BareissRow.OK n ⟨vals, collectNzGo vals n []⟩ :=
  ⟨hsz, pairwise_collectNzGo vals n [] (fun _ h => nomatch h) List.Pairwise.nil,
    (fun j hj => by
      rcases (mem_collectNzGo vals n [] j).mp hj with ⟨hjn, _⟩ | hnil
      · exact hjn
      · exact nomatch hnil),
    (fun j hj hnot => Classical.byContradiction fun hne =>
      hnot ((mem_collectNzGo vals n [] j).mpr (Or.inl ⟨hj, hne⟩)))⟩

/-- Tail-recursively update `vals` in place at every column in `cols`, collecting new nonzeros. -/
private def updateRowColsGo (f : ℕ → ℤ → ℤ) (vals : Array ℤ) (acc : Array ℕ) :
    List ℕ → BareissRow
  | [] => ⟨vals, acc.toList⟩
  | j :: js =>
    let v := f j (vals.getD j 0)
    let vals' := vals.setIfInBounds j v
    let acc' := if v == 0 then acc else acc.push j
    updateRowColsGo f vals' acc' js

private theorem updateRowColsGo_spec (f : ℕ → ℤ → ℤ) :
    ∀ (cols : List ℕ) (vals : Array ℤ) (acc : Array ℕ),
      cols.Pairwise (· < ·) → (∀ j ∈ cols, j < vals.size) →
      let res := updateRowColsGo f vals acc cols
      res.vals.size = vals.size ∧
        (∀ k < vals.size, res.vals.getD k 0 =
          if k ∈ cols then f k (vals.getD k 0) else vals.getD k 0) ∧
        res.nz = acc.toList ++ cols.filter (fun j => f j (vals.getD j 0) != 0)
  | [], vals, acc, _, _ =>
    ⟨rfl, fun _ _ => by simp only [updateRowColsGo, List.not_mem_nil, ↓reduceIte],
      by simp only [updateRowColsGo, List.filter_nil, List.append_nil]⟩
  | j :: js, vals, acc, hpw, hlt => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hj_lt : j < vals.size := hlt j List.mem_cons_self
    set v := f j (vals.getD j 0)
    set vals' := vals.setIfInBounds j v
    set acc' := if v == 0 then acc else acc.push j
    have hlt' : ∀ k ∈ js, k < vals'.size := fun k hk => by
      rw [Array.size_setIfInBounds]; exact hlt k (List.mem_cons_of_mem j hk)
    have hne_get : ∀ k ∈ js, vals'.getD k 0 = vals.getD k 0 := fun k hk => by
      have hjk : j ≠ k := Nat.ne_of_lt (hhead k hk)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right hjk,
        ← Array.getD_eq_getD_getElem?]
    obtain ⟨hsz, hval, hnz⟩ := updateRowColsGo_spec f js vals' acc' htail hlt'
    refine ⟨hsz.trans Array.size_setIfInBounds, fun k hk => ?_, ?_⟩
    · rw [updateRowColsGo, hval k (by rw [Array.size_setIfInBounds]; exact hk)]
      by_cases hkj : k = j
      · subst hkj
        have hnot : k ∉ js := fun hm => Nat.lt_irrefl k (hhead k hm)
        rw [ite_eq_right hnot, ite_eq_left List.mem_cons_self, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left hk, Option.getD_some]
      · by_cases hkjs : k ∈ js
        · rw [ite_eq_left hkjs, ite_eq_left (List.mem_cons_of_mem j hkjs), hne_get k hkjs]
        · have hnot : k ∉ j :: js := fun hm =>
            (List.mem_cons.mp hm).elim hkj hkjs
          rw [ite_eq_right hkjs, ite_eq_right hnot, Array.getD_eq_getD_getElem?,
            Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hkj),
            ← Array.getD_eq_getD_getElem?]
    · rw [updateRowColsGo, hnz, List.filter_cons]
      have hflt : js.filter (fun k => f k (vals'.getD k 0) != 0) =
          js.filter (fun k => f k (vals.getD k 0) != 0) :=
        List.filter_congr fun k hk => by rw [hne_get k hk]
      rw [hflt]
      by_cases hv : v = 0
      · have h0 : f j (vals.getD j 0) = 0 := hv
        simp only [acc', hv, h0, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte]
      · have hne : (f j (vals.getD j 0) != 0) = true := bne_iff_ne.mpr hv
        simp only [acc', beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, hne,
          Array.toList_push, List.append_assoc, List.singleton_append]

/-- Update one non-pivot `BareissRow` using hoisted `pivRow`, touching only nonzero columns. -/
private def updateSparseRow (pivRow r : BareissRow) (c : ℕ) (pivVal prevDet : ℤ) : BareissRow :=
  let aic := r.vals.getD c 0
  if aic == 0 then
    updateRowColsGo (fun _ aij => (pivVal * aij) / prevDet) r.vals #[] r.nz
  else
    updateRowColsGo (fun j aij => (pivVal * aij - aic * pivRow.vals.getD j 0) / prevDet)
      r.vals #[] (mergeSorted r.nz pivRow.nz)

private theorem updateRowCols_ok {n : ℕ} {f : ℕ → ℤ → ℤ} {r : BareissRow} {cols : List ℕ}
    (hr : r.OK n) (hcpw : cols.Pairwise (· < ·)) (hclt : ∀ j ∈ cols, j < n)
    (hz : ∀ j < n, j ∉ cols → r.vals.getD j 0 = 0 ∧ f j 0 = 0) :
    let r' := updateRowColsGo f r.vals #[] cols
    r'.OK n ∧ ∀ j < n, r'.vals.getD j 0 = f j (r.vals.getD j 0) := by
  obtain ⟨hrsz, _, _, _⟩ := hr
  obtain ⟨hsz, hval, hnz⟩ :=
    updateRowColsGo_spec f cols r.vals #[] hcpw (fun j hj => hrsz.symm ▸ hclt j hj)
  have hnz' : (updateRowColsGo f r.vals #[] cols).nz =
      cols.filter (fun j => f j (r.vals.getD j 0) != 0) := by
    rw [hnz, Array.toList_empty, List.nil_append]
  refine ⟨⟨hsz.trans hrsz, hnz' ▸ hcpw.filter _,
    fun j hj => hclt j (List.mem_filter.mp (hnz' ▸ hj)).1,
    fun j hj hnot => ?_⟩, fun j hj => ?_⟩
  · rw [hnz', List.mem_filter] at hnot
    rw [hval j (hrsz.symm ▸ hj)]
    split_ifs with hmem
    · exact Classical.byContradiction fun hne => hnot ⟨hmem, bne_iff_ne.mpr hne⟩
    · exact (hz j hj hmem).1
  · rw [hval j (hrsz.symm ▸ hj)]
    split_ifs with hmem
    · rfl
    · obtain ⟨hr0, hf0⟩ := hz j hj hmem
      rw [hr0, hf0]

private theorem updateSparseRow_spec {n c : ℕ} {pivRow r : BareissRow} {pivVal prevDet : ℤ}
    (hpiv : pivRow.OK n) (hr : r.OK n) :
    let r' := updateSparseRow pivRow r c pivVal prevDet
    r'.OK n ∧ ∀ j < n, r'.vals.getD j 0 =
      (pivVal * r.vals.getD j 0 - r.vals.getD c 0 * pivRow.vals.getD j 0) / prevDet := by
  have ⟨_, hppw, hplt, hpz⟩ := hpiv
  have ⟨_, hrpw, hrlt, hrz⟩ := hr
  unfold updateSparseRow
  dsimp only
  split
  · rename_i haic
    have haic0 : r.vals.getD c 0 = 0 := beq_iff_eq.mp haic
    obtain ⟨hok, hval⟩ := updateRowCols_ok (f := fun _ aij => (pivVal * aij) / prevDet)
      hr hrpw hrlt fun j hj hnot => ⟨hrz j hj hnot, by rw [mul_zero, Int.zero_ediv]⟩
    exact ⟨hok, fun j hj => by rw [hval j hj, haic0, zero_mul, sub_zero]⟩
  · refine updateRowCols_ok hr (pairwise_mergeSorted hrpw hppw)
      (fun j hj => ((mem_mergeSorted r.nz pivRow.nz j).mp hj).elim (hrlt j) (hplt j))
      fun j hj hnot => ?_
    have hnr : j ∉ r.nz := fun hm => hnot ((mem_mergeSorted r.nz pivRow.nz j).mpr (Or.inl hm))
    have hnp : j ∉ pivRow.nz := fun hm => hnot ((mem_mergeSorted r.nz pivRow.nz j).mpr (Or.inr hm))
    exact ⟨hrz j hj hnr, by rw [hpz j hj hnp, mul_zero, mul_zero, sub_self, Int.zero_ediv]⟩

/-- Update rows `i, i + 1, ..., m - 1` of `cur` in place using hoisted `pivRow`. -/
private def bareissPivotSparseGo (pivRow : BareissRow) (m p c : ℕ) (pivVal prevDet : ℤ)
    (i : ℕ) (cur : Array BareissRow) : Array BareissRow :=
  if _ : i < m then
    let cur' :=
      if i == p then cur
      else cur.modify i fun r => updateSparseRow pivRow r c pivVal prevDet
    bareissPivotSparseGo pivRow m p c pivVal prevDet (i + 1) cur'
  else
    cur
termination_by m - i

private theorem bareissPivotSparseGo_spec {m n p c : ℕ} {pivRow : BareissRow}
    {pivVal prevDet : ℤ} {orig : Array BareissRow}
    (horig_sz : orig.size = m) (hpiv_ok : pivRow.OK n)
    (horig_ok : ∀ r (hr : r < orig.size), orig[r].OK n) :
    ∀ d i (cur : Array BareissRow), i + d = m → (hsz : cur.size = m) →
      (∀ r (hr : r < m), r < i →
        (cur[r]'(hsz.symm ▸ hr)).OK n ∧
          ∀ j < n, (cur[r]'(hsz.symm ▸ hr)).vals.getD j 0 =
            if r = p then (orig[r]'(horig_sz.symm ▸ hr)).vals.getD j 0
            else (pivVal * (orig[r]'(horig_sz.symm ▸ hr)).vals.getD j 0 -
              (orig[r]'(horig_sz.symm ▸ hr)).vals.getD c 0 * pivRow.vals.getD j 0) / prevDet) →
      (∀ r (hr : r < m), i ≤ r → cur[r]'(hsz.symm ▸ hr) = orig[r]'(horig_sz.symm ▸ hr)) →
      let out := bareissPivotSparseGo pivRow m p c pivVal prevDet i cur
      ∃ hout_sz : out.size = m,
        ∀ r (hr : r < m), (out[r]'(hout_sz.symm ▸ hr)).OK n ∧
          ∀ j < n, (out[r]'(hout_sz.symm ▸ hr)).vals.getD j 0 =
            if r = p then (orig[r]'(horig_sz.symm ▸ hr)).vals.getD j 0
            else (pivVal * (orig[r]'(horig_sz.symm ▸ hr)).vals.getD j 0 -
              (orig[r]'(horig_sz.symm ▸ hr)).vals.getD c 0 * pivRow.vals.getD j 0) / prevDet
  | 0, i, cur, hd, hsz, hlo, _ => by
    unfold bareissPivotSparseGo
    rw [dite_eq_right (by omega)]
    exact ⟨hsz, fun r hr => hlo r hr (by omega)⟩
  | d + 1, i, cur, hd, hsz, hlo, hhi => by
    unfold bareissPivotSparseGo
    have hi : i < m := by omega
    rw [dite_eq_left hi]
    dsimp only
    set cur' := if i == p then cur
      else cur.modify i fun r => updateSparseRow pivRow r c pivVal prevDet
    have hsz' : cur'.size = m := by
      unfold cur'; split_ifs <;> simp only [Array.size_modify, hsz]
    refine bareissPivotSparseGo_spec horig_sz hpiv_ok horig_ok d (i + 1) cur' (by omega) hsz'
      (fun r hr hri => ?_) (fun r hr hri => ?_)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hri with hlt | hreq
      · have heq : cur'[r]'(hsz'.symm ▸ hr) = cur[r]'(hsz.symm ▸ hr) := by
          unfold cur'; split_ifs
          · rfl
          · simp only [Array.getElem_modify, ite_eq_right (Nat.ne_of_lt hlt).symm]
        rw [heq]; exact hlo r hr hlt
      · subst hreq
        by_cases hip : r = p
        · have heq : cur'[r]'(hsz'.symm ▸ hr) = orig[r]'(horig_sz.symm ▸ hr) := by
            simp only [cur', beq_iff_eq.mpr hip, ↓reduceIte]
            exact hhi r hi (Nat.le_refl r)
          rw [heq]
          exact ⟨horig_ok r (horig_sz.symm ▸ hr), fun j _ => by rw [ite_eq_left hip]⟩
        · have hcur_r : cur[r]'(hsz.symm ▸ hr) = orig[r]'(horig_sz.symm ▸ hr) :=
            hhi r hi (Nat.le_refl r)
          have heq : cur'[r]'(hsz'.symm ▸ hr) =
              updateSparseRow pivRow (orig[r]'(horig_sz.symm ▸ hr)) c pivVal prevDet := by
            simp only [cur', beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte,
              Array.getElem_modify_self, hcur_r]
          rw [heq]
          obtain ⟨hok, hval⟩ := updateSparseRow_spec (c := c) (pivVal := pivVal)
            (prevDet := prevDet) hpiv_ok (horig_ok r (horig_sz.symm ▸ hr))
          exact ⟨hok, fun j hj => by rw [ite_eq_right hip]; exact hval j hj⟩
    · have heq : cur'[r]'(hsz'.symm ▸ hr) = cur[r]'(hsz.symm ▸ hr) := by
        unfold cur'; split_ifs
        · rfl
        · simp only [Array.getElem_modify, ite_eq_right (by omega : i ≠ r)]
      rw [heq]; exact hhi r hr (by omega)

/-- Mutable-friendly state maintained across all columns of `bareissElimColsImpl`. -/
private structure BareissArrState where
  rawMat : Array (Array ℤ)
  sparseMat : Array BareissRow
  pivotDet : ℤ
  usedRow : Array Bool
  pivotRows : Array ℕ
  pivotCols : Array ℕ

/-- Entry lookup in a `BareissArrState`, reading `rawMat` before the first pivot and `sparseMat`
thereafter. -/
private def arrStateEntry (ast : BareissArrState) (r c : ℕ) : ℤ :=
  if ast.pivotRows.isEmpty then matEntry ast.rawMat r c
  else (ast.sparseMat.getD r ⟨#[], []⟩).vals.getD c 0

/-- One column step on `BareissArrState`, transitioning to sparse-support rows on the first pivot
and updating nonzero columns in place on every subsequent step. -/
private def bareissArrStep (m n : ℕ) (ast : BareissArrState) (c : ℕ) : BareissArrState :=
  if ast.pivotRows.isEmpty then
    match findPivotRowByGo (fun r => matEntry ast.rawMat r c) ast.usedRow m 0 with
    | none => ast
    | some p =>
      let pivVal := matEntry ast.rawMat p c
      let nextMat := bareissPivotMat ast.rawMat m n p c ast.pivotDet
      let nextSparse := nextMat.map fun row => ⟨row, collectNzGo row n []⟩
      { rawMat := #[]
        sparseMat := nextSparse
        pivotDet := pivVal
        usedRow := ast.usedRow.setIfInBounds p true
        pivotRows := ast.pivotRows.push p
        pivotCols := ast.pivotCols.push c }
  else
    match findPivotRowByGo (fun r => (ast.sparseMat.getD r ⟨#[], []⟩).vals.getD c 0)
        ast.usedRow m 0 with
    | none => ast
    | some p =>
      let pivRow := ast.sparseMat.getD p ⟨#[], []⟩
      let pivVal := pivRow.vals.getD c 0
      let nextSparse := bareissPivotSparseGo pivRow m p c pivVal ast.pivotDet 0 ast.sparseMat
      { rawMat := #[]
        sparseMat := nextSparse
        pivotDet := pivVal
        usedRow := ast.usedRow.setIfInBounds p true
        pivotRows := ast.pivotRows.push p
        pivotCols := ast.pivotCols.push c }

/-- Loop `bareissArrStep` across columns `c, c + 1, ..., colLimit - 1`. -/
private def bareissElimColsGo (m n colLimit c : ℕ) (ast : BareissArrState) : BareissArrState :=
  if _ : c < colLimit then
    bareissElimColsGo m n colLimit (c + 1) (bareissArrStep m n ast c)
  else
    ast
termination_by colLimit - c

/-- Simulation invariant linking `BareissState` to `BareissArrState` across elimination steps. -/
private structure BareissArrRel (T : IntTable) (st : BareissState) (ast : BareissArrState) :
    Prop where
  dims : st.table.numRows = T.numRows ∧ st.table.numCols = T.numCols
  pivotDet : ast.pivotDet = st.pivotDet
  pivotRows : ast.pivotRows.toList = st.pivotRows
  pivotCols : ast.pivotCols.toList = st.pivotCols
  usedRow_size : ast.usedRow.size = T.numRows
  usedRow_eq : ∀ r < T.numRows, ast.usedRow.getD r false = st.pivotRows.contains r
  entry_eq : ∀ r < T.numRows, ∀ j : ℕ, arrStateEntry ast r j = st.table.entry r j
  shaped : st.pivotRows ≠ [] →
    ast.sparseMat.size = T.numRows ∧
      (∀ r (hr : r < ast.sparseMat.size), ast.sparseMat[r].OK T.numCols) ∧
      st.table.WellFormed
  empty_eq : st.pivotRows = [] → st = bareissInit T

private theorem bareissArrRel_init (T : IntTable) :
    BareissArrRel T (bareissInit T)
      ⟨tableToMat T, #[], 1, Array.replicate T.numRows false, #[], #[]⟩ where
  dims := ⟨rfl, rfl⟩
  pivotDet := rfl
  pivotRows := rfl
  pivotCols := rfl
  usedRow_size := Array.size_replicate
  usedRow_eq r hr := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hr, Option.getD_some,
      bareissInit, List.contains_nil]
  entry_eq r hr j := by
    simp only [arrStateEntry, Array.isEmpty_empty, ↓reduceIte]
    exact matEntry_tableToMat T hr j
  shaped h := absurd rfl h
  empty_eq _ := rfl

private theorem usedRow_setIfInBounds_eq {used : Array Bool} {rows : List ℕ} {m p r : ℕ}
    (hsz : used.size = m) (heq : ∀ k < m, used.getD k false = rows.contains k) (hr : r < m) :
    (used.setIfInBounds p true).getD r false = (rows ++ [p]).contains r := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, List.contains_append,
    List.contains_cons, List.contains_nil, Bool.or_false]
  by_cases hpr : p = r
  · subst hpr
    rw [ite_eq_left rfl, ite_eq_left (hsz.symm ▸ hr), Option.getD_some, beq_self_eq_true,
      Bool.or_true]
  · rw [ite_eq_right hpr, ← Array.getD_eq_getD_getElem?, heq r hr,
      beq_false_of_ne (Ne.symm hpr), Bool.or_false]

private theorem bareissArrRel_mk_pivot {T : IntTable} {st : BareissState} {ast : BareissArrState}
    (hrel : BareissArrRel T st ast) {c p : ℕ} (hfind : findPivotRow st c = some p)
    {nextSparse : Array BareissRow} {pivVal : ℤ} (hpiv : pivVal = st.table.entry p c)
    (hsz : nextSparse.size = T.numRows)
    (hok : ∀ r (hr : r < nextSparse.size), nextSparse[r].OK T.numCols)
    (hval : ∀ r (hr : r < T.numRows) (j : ℕ), j < T.numCols →
      (nextSparse[r]'(hsz.symm ▸ hr)).vals.getD j 0 =
        if r = p then st.table.entry p j
        else (st.table.entry p c * st.table.entry r j -
          st.table.entry r c * st.table.entry p j) / st.pivotDet) :
    BareissArrRel T (bareissStep st c)
      ⟨#[], nextSparse, pivVal, ast.usedRow.setIfInBounds p true,
        ast.pivotRows.push p, ast.pivotCols.push c⟩ := by
  have hwf_next : (Cslib.RowTable.tabulate st.table.numRows st.table.numCols fun i j =>
      if i = p then st.table.entry p j
      else (st.table.entry p c * st.table.entry i j -
        st.table.entry i c * st.table.entry p j) / st.pivotDet).WellFormed :=
    Cslib.RowTable.wellFormed_tabulate _ _ _
  have hne_push : (ast.pivotRows.push p).isEmpty = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Array.isEmpty_iff_size_eq_zero, Array.size_push] at h
      exact Nat.succ_ne_zero _ h
  unfold bareissStep
  rw [hfind]
  refine
    { dims := hrel.dims
      pivotDet := hpiv
      pivotRows := by rw [Array.toList_push, hrel.pivotRows]
      pivotCols := by rw [Array.toList_push, hrel.pivotCols]
      usedRow_size := Array.size_setIfInBounds.trans hrel.usedRow_size
      usedRow_eq := fun r hr => usedRow_setIfInBounds_eq hrel.usedRow_size hrel.usedRow_eq hr
      entry_eq := fun r hr j => ?_
      shaped := fun _ => ⟨hsz, hok, hwf_next⟩
      empty_eq := fun hnil =>
        absurd hnil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) }
  have hr_out : r < nextSparse.size := hsz.symm ▸ hr
  have hcell : arrStateEntry ⟨#[], nextSparse, pivVal, ast.usedRow.setIfInBounds p true,
      ast.pivotRows.push p, ast.pivotCols.push c⟩ r j = (nextSparse[r]'hr_out).vals.getD j 0 := by
    simp only [arrStateEntry, hne_push, Bool.false_eq_true, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem? (xs := nextSparse), Array.getElem?_eq_getElem hr_out,
      Option.getD_some]
  rw [hcell]
  by_cases hj : j < T.numCols
  · rw [hval r hr j hj,
      Cslib.RowTable.entry_tabulate_of_lt _ (hrel.dims.1.symm ▸ hr) (hrel.dims.2.symm ▸ hj)]
  · have hrow_sz : (nextSparse[r]'hr_out).vals.size = T.numCols := (hok r hr_out).1
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [hrow_sz]; exact Nat.le_of_not_lt hj), Option.getD_none,
      hwf_next.entry_eq_zero
        (by simp only [Cslib.RowTable.numCols_tabulate, hrel.dims.2]; omega)]

private theorem bareissArrRel_step_first {T : IntTable} {st : BareissState} {ast : BareissArrState}
    (hrel : BareissArrRel T st ast) (hemp : ast.pivotRows.isEmpty = true) (c : ℕ) :
    BareissArrRel T (bareissStep st c) (bareissArrStep T.numRows T.numCols ast c) := by
  have hent : ∀ r < T.numRows, ∀ j, matEntry ast.rawMat r j = st.table.entry r j := fun r hr j => by
    simpa only [arrStateEntry, hemp, ↓reduceIte] using hrel.entry_eq r hr j
  have hfind := findPivotRowBy_eq (fun r => matEntry ast.rawMat r c) ast.usedRow hrel.dims.1
    hrel.usedRow_eq (fun r hr => hent r hr c)
  unfold bareissArrStep
  rw [ite_eq_left hemp, hfind]
  cases h : findPivotRow st c with
  | none => unfold bareissStep; rw [h]; exact hrel
  | some p =>
    have hp : p < T.numRows := hrel.dims.1 ▸ List.mem_range.mp (List.mem_of_find?_eq_some h)
    set nextMat := bareissPivotMat ast.rawMat T.numRows T.numCols p c ast.pivotDet
    refine bareissArrRel_mk_pivot hrel h (hent p hp c)
      (by simp only [Array.size_map, size_bareissPivotMat])
      (fun r hr => by
        have hr' : r < nextMat.size := by simpa only [Array.size_map] using hr
        rw [Array.getElem_map]
        exact bareissRow_ok_collectNz (size_getElem_bareissPivotMat _ _ _ _ _ _ hr'))
      fun r hr j hj => ?_
    have hr' : r < nextMat.size := by rw [size_bareissPivotMat]; exact hr
    rw [Array.getElem_map]
    have hcell : nextMat[r].getD j 0 = matEntry nextMat r j := by
      simp only [matEntry, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr',
        Option.getD_some]
    rw [hcell, matEntry_bareissPivotMat_of_lt _ _ hr hj, hent p hp j, hent p hp c, hent r hr j,
      hent r hr c, hrel.pivotDet]

private theorem bareissArrRel_step_sparse {T : IntTable} {st : BareissState} {ast : BareissArrState}
    (hrel : BareissArrRel T st ast) (hne : ast.pivotRows.isEmpty = false) (c : ℕ) :
    BareissArrRel T (bareissStep st c) (bareissArrStep T.numRows T.numCols ast c) := by
  have hne_list : st.pivotRows ≠ [] := fun hnil => Bool.false_ne_true <| hne.symm.trans <| by
    rw [Array.isEmpty_iff, ← Array.toList_eq_nil_iff, hrel.pivotRows]; exact hnil
  obtain ⟨hsp_sz, hsp_ok, _⟩ := hrel.shaped hne_list
  have hent : ∀ r < T.numRows, ∀ j,
      (ast.sparseMat.getD r ⟨#[], []⟩).vals.getD j 0 = st.table.entry r j := fun r hr j => by
    simpa only [arrStateEntry, hne, Bool.false_eq_true, ↓reduceIte] using hrel.entry_eq r hr j
  have hfind := findPivotRowBy_eq (fun r => (ast.sparseMat.getD r ⟨#[], []⟩).vals.getD c 0)
    ast.usedRow hrel.dims.1 hrel.usedRow_eq (fun r hr => hent r hr c)
  unfold bareissArrStep
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true), hfind]
  cases h : findPivotRow st c with
  | none => unfold bareissStep; rw [h]; exact hrel
  | some p =>
    have hp : p < T.numRows := hrel.dims.1 ▸ List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hp_sp : p < ast.sparseMat.size := hsp_sz.symm ▸ hp
    have hpiv_get : ast.sparseMat.getD p ⟨#[], []⟩ = ast.sparseMat[p] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp_sp, Option.getD_some]
    obtain ⟨hout_sz, hout_spec⟩ := bareissPivotSparseGo_spec hsp_sz
      (hpiv_get ▸ hsp_ok p hp_sp) hsp_ok T.numRows 0 ast.sparseMat (Nat.zero_add T.numRows) hsp_sz
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
    refine bareissArrRel_mk_pivot hrel h (hent p hp c) hout_sz
      (fun r hr => (hout_spec r (hout_sz ▸ hr)).1) fun r hr j hj => ?_
    have hr_sp : r < ast.sparseMat.size := hsp_sz.symm ▸ hr
    have hget_r : ∀ k, (ast.sparseMat[r]'hr_sp).vals.getD k 0 = st.table.entry r k := fun k => by
      have hg : ast.sparseMat.getD r ⟨#[], []⟩ = ast.sparseMat[r]'hr_sp := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr_sp, Option.getD_some]
      rw [← hg]; exact hent r hr k
    rw [(hout_spec r hr).2 j hj, hget_r j, hget_r c, hent p hp j, hent p hp c, hrel.pivotDet]
    by_cases hrp : r = p
    · subst hrp; rw [ite_eq_left rfl]
    · rw [ite_eq_right hrp, ite_eq_right hrp]

private theorem bareissArrRel_step {T : IntTable} {st : BareissState} {ast : BareissArrState}
    (hrel : BareissArrRel T st ast) (c : ℕ) :
    BareissArrRel T (bareissStep st c) (bareissArrStep T.numRows T.numCols ast c) := by
  cases hemp : ast.pivotRows.isEmpty
  · exact bareissArrRel_step_sparse hrel hemp c
  · exact bareissArrRel_step_first hrel hemp c

private theorem bareissArrRel_go {T : IntTable} (colLimit : ℕ) :
    ∀ d c (st : BareissState) (ast : BareissArrState),
      c + d = colLimit → BareissArrRel T st ast →
      BareissArrRel T ((List.range' c d).foldl bareissStep st)
        (bareissElimColsGo T.numRows T.numCols colLimit c ast)
  | 0, c, st, ast, hd, hrel => by
    unfold bareissElimColsGo
    rw [dite_eq_right (by omega), List.range'_zero, List.foldl_nil]
    exact hrel
  | d + 1, c, st, ast, hd, hrel => by
    unfold bareissElimColsGo
    rw [dite_eq_left (by omega), List.range'_succ, List.foldl_cons]
    exact bareissArrRel_go colLimit d (c + 1) _ _ (by omega) (bareissArrRel_step hrel c)

/-- Array-backed compiled implementation of `bareissElimCols`, converting `T` once and updating
only nonzero column supports in place across all `colLimit` steps in `O(m * n * colLimit)` time. -/
def bareissElimColsImpl (T : IntTable) (colLimit : ℕ) : BareissState :=
  let m := T.numRows
  let n := T.numCols
  let initAst : BareissArrState :=
    { rawMat := tableToMat T
      sparseMat := #[]
      pivotDet := 1
      usedRow := Array.replicate m false
      pivotRows := #[]
      pivotCols := #[] }
  let finalAst := bareissElimColsGo m n colLimit 0 initAst
  if finalAst.pivotRows.isEmpty then
    bareissInit T
  else
    { table := ⟨m, n, finalAst.sparseMat.toList.map fun r => r.vals.toList⟩
      pivotDet := finalAst.pivotDet
      pivotRows := finalAst.pivotRows.toList
      pivotCols := finalAst.pivotCols.toList }

/-- Proved compiler replacement of `bareissElimCols` by `bareissElimColsImpl`. -/
@[csimp] theorem bareissElimCols_eq_bareissElimColsImpl :
    @bareissElimCols = @bareissElimColsImpl := by
  funext T colLimit
  set finalAst := bareissElimColsGo T.numRows T.numCols colLimit 0
    ⟨tableToMat T, #[], 1, Array.replicate T.numRows false, #[], #[]⟩
  have hrel : BareissArrRel T (bareissElimCols T colLimit) finalAst := by
    rw [bareissElimCols, List.range_eq_range']
    exact bareissArrRel_go colLimit colLimit 0 _ _ (Nat.zero_add colLimit) (bareissArrRel_init T)
  unfold bareissElimColsImpl
  dsimp only
  cases hemp : finalAst.pivotRows.isEmpty
  · rw [ite_eq_right Bool.false_ne_true]
    have hne_list : (bareissElimCols T colLimit).pivotRows ≠ [] := fun hnil => by
      have : finalAst.pivotRows.isEmpty = true := by
        rw [Array.isEmpty_iff, ← Array.toList_eq_nil_iff, hrel.pivotRows]; exact hnil
      exact Bool.false_ne_true (hemp.symm.trans this)
    obtain ⟨hsz, hrow_ok, hwf⟩ := hrel.shaped hne_list
    have htbl : (⟨T.numRows, T.numCols, finalAst.sparseMat.toList.map fun r => r.vals.toList⟩ :
        IntTable) = (bareissElimCols T colLimit).table := by
      have hdims := hrel.dims
      have htab := matToTable_eq_of_entry (mat := finalAst.sparseMat.map BareissRow.vals) hwf
        (by rw [Array.size_map]; exact hsz.trans hdims.1.symm)
        (fun r hr => by
          have hr' : r < finalAst.sparseMat.size := by simpa only [Array.size_map] using hr
          rw [Array.getElem_map]
          exact (hrow_ok r hr').1.trans hdims.2.symm)
        (fun i hi j _ => by
          have hi_m : i < T.numRows := hdims.1 ▸ hi
          have hi_sp : i < finalAst.sparseMat.size := hsz.symm ▸ hi_m
          have hent := hrel.entry_eq i hi_m j
          simp only [arrStateEntry, hemp, Bool.false_eq_true, ↓reduceIte,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_sp, Option.getD_some] at hent
          simpa only [matEntry, Array.getD_eq_getD_getElem?, Array.getElem?_map,
            Array.getElem?_eq_getElem hi_sp, Option.map_some, Option.getD_some] using hent)
      simpa only [hdims.1, hdims.2, Array.toList_map, List.map_map, Function.comp_def] using htab
    cases hst : bareissElimCols T colLimit
    have hdet := hrel.pivotDet
    have hpr := hrel.pivotRows
    have hpc := hrel.pivotCols
    rw [hst] at htbl hdet hpr hpc
    dsimp only at hdet hpr hpc
    rw [htbl, hdet, hpr, hpc]
  · rw [ite_eq_left rfl]
    exact hrel.empty_eq (by
      rw [← hrel.pivotRows, Array.toList_eq_nil_iff, ← Array.isEmpty_iff]; exact hemp)

/-- Run full Bareiss–Jordan elimination across all columns of `T`. -/
@[expose] def bareissElim (T : IntTable) : BareissState :=
  bareissElimCols T T.numCols

/-- Map a bounded list of row or column indices to `Fin k → Fin m`. -/
def finSel {m k : ℕ} (idxs : List ℕ) (hk : k = idxs.length) (hidxs : ∀ i ∈ idxs, i < m) :
    Fin k → Fin m :=
  fun a => ⟨idxs[a.val]'(hk ▸ a.isLt), hidxs _ (List.getElem_mem _)⟩

private theorem finSel_snoc {m k : ℕ} (idxs : List ℕ) (hk : k = idxs.length) (x : ℕ)
    (hx : x < m) (hidxs : ∀ i ∈ idxs, i < m) (hx' : ∀ i ∈ idxs ++ [x], i < m)
    {hk' : k + 1 = (idxs ++ [x]).length} :
    finSel (idxs ++ [x]) hk' hx' = Fin.snoc (finSel idxs hk hidxs) (⟨x, hx⟩ : Fin m) := by
  subst hk
  ext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [Fin.snoc_last, finSel, Fin.val_last,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  · simp only [Fin.snoc_castSucc, finSel, Fin.val_castSucc, List.getElem_append_left i.isLt]

private theorem pairwise_lt_strictMono {n k : ℕ} {cols : List ℕ} (hk : k = cols.length)
    (hpw : cols.Pairwise (· < ·)) (hcols : ∀ c ∈ cols, c < n) :
    StrictMono (finSel cols hk hcols) := fun a b hab =>
  (List.pairwise_iff_getElem.mp hpw) a.val b.val (hk ▸ a.isLt) (hk ▸ b.isLt) hab

/-- A value is missed by `finSel idxs` exactly when it does not occur in the list `idxs`. -/
private theorem forall_finSel_ne_iff {m k : ℕ} {idxs : List ℕ} {hk : k = idxs.length}
    {hidxs : ∀ i ∈ idxs, i < m} {i : Fin m} :
    (∀ a, finSel idxs hk hidxs a ≠ i) ↔ i.val ∉ idxs := by
  subst hk
  simp [finSel, Fin.ext_iff, List.mem_iff_getElem, Fin.forall_iff]

/-- Loop invariant linking `BareissState` to `Matrix.bareissMatrix`. -/
structure BareissInv (T : IntTable) (stepCols : ℕ) (st : BareissState) : Prop where
  wellFormed : st.table.WellFormed
  dims : st.table.numRows = T.numRows ∧ st.table.numCols = T.numCols
  len_eq : st.pivotRows.length = st.pivotCols.length
  row_lt : ∀ r ∈ st.pivotRows, r < T.numRows
  col_lt : ∀ c ∈ st.pivotCols, c < stepCols
  col_dim : ∀ c ∈ st.pivotCols, c < T.numCols
  row_nodup : st.pivotRows.Nodup
  col_strict : st.pivotCols.Pairwise (· < ·)
  pivotDet_ne_zero : st.pivotDet ≠ 0
  pivotDet_eq :
    st.pivotDet = Matrix.pivotDet T.toMatrix
      (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim)
  table_eq :
    ∀ (i : Fin T.numRows) (j : Fin T.numCols),
      st.table.entry i.val j.val =
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim) i j
  term_cols :
    ∀ (i : Fin T.numRows), (∀ a, finSel st.pivotRows rfl row_lt a ≠ i) →
      ∀ (j : Fin T.numCols), j.val < stepCols →
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim) i j = 0
  echelon_zero :
    ∀ (a : Fin st.pivotRows.length) (j : Fin T.numCols),
      j.val < st.pivotCols[a.val]'(len_eq ▸ a.isLt) →
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim)
          (finSel st.pivotRows rfl row_lt a) j = 0

private theorem findPivotRow_none {st : BareissState} {c : ℕ}
    (hnone : findPivotRow st c = none) :
    ∀ r < st.table.numRows, r ∉ st.pivotRows → st.table.entry r c = 0 := fun r hr hnr => by
  simpa [hnr] using List.find?_eq_none.mp hnone r (List.mem_range.mpr hr)

private theorem findPivotRow_some {st : BareissState} {c p : ℕ}
    (hsome : findPivotRow st c = some p) :
    p < st.table.numRows ∧ p ∉ st.pivotRows ∧ st.table.entry p c ≠ 0 :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some hsome), by simpa using List.find?_some hsome⟩

theorem bareissInv_init {T : IntTable} (hT : T.WellFormed) :
    BareissInv T 0 (bareissInit T) :=
  { wellFormed := hT
    dims := ⟨rfl, rfl⟩
    len_eq := rfl
    row_lt := fun _ h => nomatch h
    col_lt := fun _ h => nomatch h
    col_dim := fun _ h => nomatch h
    row_nodup := List.nodup_nil
    col_strict := List.Pairwise.nil
    pivotDet_ne_zero := one_ne_zero
    pivotDet_eq := (Matrix.pivotDet_zero T.toMatrix _ _).symm
    table_eq := fun i j => (congrFun₂ (Matrix.bareissMatrix_zero T.toMatrix _ _) i j).symm
    term_cols := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
    echelon_zero := fun a _ _ => a.elim0 }

/-- Assemble `BareissInv` from pivot selections `S`, `C` indexed by any `k = st.pivotRows.length`.
After a pivot is appended, `k = _ + 1` and the selections are `Fin.snoc`s (`finSel_snoc`). -/
private theorem BareissInv.of_sel {T : IntTable} {stepCols k : ℕ} {st : BareissState}
    (hk : k = st.pivotRows.length) (wellFormed : st.table.WellFormed)
    (dims : st.table.numRows = T.numRows ∧ st.table.numCols = T.numCols)
    (len_eq : st.pivotRows.length = st.pivotCols.length)
    (row_lt : ∀ r ∈ st.pivotRows, r < T.numRows) (col_lt : ∀ c ∈ st.pivotCols, c < stepCols)
    (col_dim : ∀ c ∈ st.pivotCols, c < T.numCols) (row_nodup : st.pivotRows.Nodup)
    (col_strict : st.pivotCols.Pairwise (· < ·)) (pivotDet_ne_zero : st.pivotDet ≠ 0)
    {S : Fin k → Fin T.numRows} {C : Fin k → Fin T.numCols}
    (hS : finSel st.pivotRows hk row_lt = S)
    (hC : finSel st.pivotCols (hk.trans len_eq) col_dim = C)
    (pivotDet_eq : st.pivotDet = Matrix.pivotDet T.toMatrix S C)
    (table_eq : ∀ (i : Fin T.numRows) (j : Fin T.numCols),
      st.table.entry i.val j.val = Matrix.bareissMatrix T.toMatrix S C i j)
    (term_cols : ∀ i : Fin T.numRows, (∀ a, S a ≠ i) → ∀ j : Fin T.numCols, j.val < stepCols →
      Matrix.bareissMatrix T.toMatrix S C i j = 0)
    (echelon_zero : ∀ (a : Fin k) (j : Fin T.numCols), j < C a →
      Matrix.bareissMatrix T.toMatrix S C (S a) j = 0) :
    BareissInv T stepCols st := by
  subst hk hS hC
  exact ⟨wellFormed, dims, len_eq, row_lt, col_lt, col_dim, row_nodup, col_strict,
    pivotDet_ne_zero, pivotDet_eq, table_eq, term_cols, echelon_zero⟩

/-- Integer version of `Matrix.bareissMatrix_snoc_zero_of_forall`: a column that vanishes on a set
`Q` of rows containing the new pivot row keeps vanishing on `Q` after the pivot step. -/
private theorem bareissMatrix_snoc_zero_of_forall_int {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {S : Fin k → Fin m} {C : Fin k → Fin n} (hΔ : Matrix.pivotDet A S C ≠ 0)
    {p : Fin m} (hp : ∀ a : Fin k, S a ≠ p) (q : Fin n)
    (hΔ' : Matrix.bareissMatrix A S C p q ≠ 0) (j : Fin n) (Q : Fin m → Prop) (hQp : Q p)
    (hQzero : ∀ i : Fin m, Q i → Matrix.bareissMatrix A S C i j = 0) (i : Fin m) (hQi : Q i) :
    Matrix.bareissMatrix A (Fin.snoc S p) (Fin.snoc C q) i j = 0 := by
  obtain ⟨h₁, h₂⟩ := Matrix.pivotDet_mul_bareissMatrix_snoc_int A hΔ hp q hΔ' i j
  by_cases hip : i = p
  · rw [h₁ hip, hQzero p hQp]
  · simpa [hQzero i hQi, hQzero p hQp, hΔ] using h₂ hip

/-- Column step of the invariant when column `c` has no pivot: the state is unchanged and column
`c` vanishes on every unpivoted row. -/
private theorem bareissInv_step_none {T : IntTable} {c : ℕ} (hc : c < T.numCols)
    {st : BareissState} (hinv : BareissInv T c st) (hfind : findPivotRow st c = none) :
    BareissInv T (c + 1) st :=
  { hinv with
    col_lt := fun x hx => (hinv.col_lt x hx).trans (Nat.lt_succ_self c)
    term_cols := fun i hi j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact hinv.term_cols i hi j hjlt
      · obtain rfl : j = ⟨c, hc⟩ := Fin.ext hjeq
        rw [← hinv.table_eq i ⟨c, hc⟩]
        exact findPivotRow_none hfind i.val (hinv.dims.1.symm ▸ i.isLt)
          (forall_finSel_ne_iff.1 hi) }

/-- Column step of the invariant when row `p` is the pivot found in column `c`: the new table is
the Bareiss–Jordan matrix of the pivot selections extended by `(p, c)`. -/
private theorem bareissInv_step_some {T : IntTable} {c p : ℕ} (hc : c < T.numCols)
    {st : BareissState} (hinv : BareissInv T c st) (hfind : findPivotRow st c = some p) :
    BareissInv T (c + 1) (bareissStep st c) := by
  obtain ⟨hp_lt, hp_notMem, hp_nz⟩ := findPivotRow_some hfind
  have hp_m : p < T.numRows := hinv.dims.1 ▸ hp_lt
  let S := finSel st.pivotRows rfl hinv.row_lt
  let C := finSel st.pivotCols hinv.len_eq hinv.col_dim
  have hp_fin : ∀ a, S a ≠ ⟨p, hp_m⟩ := forall_finSel_ne_iff.2 hp_notMem
  have hΔ : Matrix.pivotDet T.toMatrix S C ≠ 0 := hinv.pivotDet_eq ▸ hinv.pivotDet_ne_zero
  have hΔ' : Matrix.bareissMatrix T.toMatrix S C ⟨p, hp_m⟩ ⟨c, hc⟩ ≠ 0 :=
    hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩ ▸ hp_nz
  -- Columns left of the new pivot column vanish in the extended elimination matrix at every
  -- row that is not a pivot row, or is the pivot row of a later column.
  have hzero : ∀ j : Fin T.numCols, j.val < c → ∀ r : Fin T.numRows,
      ((∀ a, S a ≠ r) ∨ ∃ a, S a = r ∧ j < C a) →
      Matrix.bareissMatrix T.toMatrix (Fin.snoc S ⟨p, hp_m⟩) (Fin.snoc C ⟨c, hc⟩) r j = 0 :=
    fun j hjlt => bareissMatrix_snoc_zero_of_forall_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ' j _
      (Or.inl hp_fin) fun r hr => hr.elim (hinv.term_cols r · j hjlt)
        fun ⟨a, ha, hja⟩ => ha ▸ hinv.echelon_zero a j hja
  simp only [bareissStep, hfind]
  refine BareissInv.of_sel (k := st.pivotRows.length + 1) (hk := by simp)
    (wellFormed := Cslib.RowTable.wellFormed_tabulate _ _ _) (dims := hinv.dims)
    (len_eq := by simp [hinv.len_eq])
    (row_lt := List.forall_mem_append.2 ⟨hinv.row_lt, by simpa using hp_m⟩)
    (col_lt := List.forall_mem_append.2
      ⟨fun x hx => (hinv.col_lt x hx).trans c.lt_succ_self, by simp⟩)
    (col_dim := List.forall_mem_append.2 ⟨hinv.col_dim, by simpa using hc⟩)
    (row_nodup := hinv.row_nodup.append (List.nodup_singleton p) (by simpa using hp_notMem))
    (col_strict := List.pairwise_append.2
      ⟨hinv.col_strict, List.pairwise_singleton _ _, by simpa using hinv.col_lt⟩)
    (pivotDet_ne_zero := hp_nz) (hS := finSel_snoc st.pivotRows rfl p hp_m hinv.row_lt _)
    (hC := finSel_snoc st.pivotCols hinv.len_eq c hc hinv.col_dim _)
    (pivotDet_eq := (hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩).trans
      (Matrix.bareissMatrix_nonPivot T.toMatrix C hp_fin ⟨c, hc⟩))
    (table_eq := fun i j => ?_) (term_cols := fun i hi j hj => ?_)
    (echelon_zero := fun a j => ?_)
  · -- the new table: row `p` is kept, the other rows are the exact Bareiss quotients
    rw [Cslib.RowTable.entry_tabulate_of_lt _ (hinv.dims.1.symm ▸ i.isLt)
      (hinv.dims.2.symm ▸ j.isLt)]
    by_cases hip : i.val = p
    · obtain rfl : i = ⟨p, hp_m⟩ := Fin.ext hip
      rw [ite_eq_left rfl, hinv.table_eq ⟨p, hp_m⟩ j]
      exact ((Matrix.pivotDet_mul_bareissMatrix_snoc_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ'
        ⟨p, hp_m⟩ j).1 rfl).symm
    · rw [ite_eq_right hip, hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩, hinv.table_eq i j,
        hinv.table_eq i ⟨c, hc⟩, hinv.table_eq ⟨p, hp_m⟩ j, hinv.pivotDet_eq]
      exact Matrix.bareissStep_ediv_eq_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ'
        (fun h => hip (congrArg Fin.val h)) j
  · -- unpivoted rows vanish in the columns `< c` and in the new pivot column `c`
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · exact hzero j hjlt i (Or.inl fun a => by simpa using hi a.castSucc)
    · obtain rfl : j = ⟨c, hc⟩ := Fin.ext hjeq
      simpa using Matrix.bareissMatrix_nonPivot_col T.toMatrix (Fin.snoc C ⟨c, hc⟩) hi
        (Fin.last _)
  · -- every pivot row, new or old, vanishes left of its pivot column
    refine Fin.lastCases (fun hj => ?_) (fun a hj => ?_) a
    · rw [Fin.snoc_last] at hj ⊢
      exact hzero j hj _ (Or.inl hp_fin)
    · rw [Fin.snoc_castSucc] at hj ⊢
      exact hzero j (Nat.lt_trans hj (hinv.col_lt _ (List.getElem_mem _))) _
        (Or.inr ⟨a, rfl, hj⟩)

theorem bareissInv_step {T : IntTable} {c : ℕ} (hc : c < T.numCols) {st : BareissState}
    (hinv : BareissInv T c st) : BareissInv T (c + 1) (bareissStep st c) := by
  cases hfind : findPivotRow st c with
  | none =>
    rw [show bareissStep st c = st by simp only [bareissStep, hfind]]
    exact bareissInv_step_none hc hinv hfind
  | some p => exact bareissInv_step_some hc hinv hfind

private theorem bareissElimCols_inv_aux {T : IntTable} (hT : T.WellFormed) :
    ∀ k ≤ T.numCols, BareissInv T k ((List.range k).foldl bareissStep (bareissInit T))
  | 0, _ => bareissInv_init hT
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact bareissInv_step hk (bareissElimCols_inv_aux hT k (Nat.le_of_succ_le hk))

/-- Correctness invariant for `bareissElimCols` across columns `< colLimit ≤ T.numCols`. -/
theorem bareissElimCols_inv {T : IntTable} (hT : T.WellFormed) {colLimit : ℕ}
    (hlim : colLimit ≤ T.numCols) :
    BareissInv T colLimit (bareissElimCols T colLimit) :=
  bareissElimCols_inv_aux hT colLimit hlim

/-- Correctness invariant for full `bareissElim`. -/
theorem bareissElim_inv {T : IntTable} (hT : T.WellFormed) :
    BareissInv T T.numCols (bareissElim T) :=
  bareissElimCols_inv hT (le_refl _)

/-! ### Executable rational RREF, rank, row basis, kernel basis, and linear solver -/

/-- Build a rational row from an `IntTable` row divided by `Δ`. -/
@[expose] def scaledIntRow (T : IntTable) (Δ : ℤ) (r : ℕ) : List ℚ :=
  (List.range T.numCols).map fun j => Rat.divInt (T.entry r j) Δ

/-- Extract normalized original rows of `M` at row indices `idxs`. -/
@[expose] def selectRatRows (M : RatTable) (idxs : List ℕ) : List (List ℚ) :=
  idxs.map fun r => normalizedRatRow M r

/-- Non-pivot column indices `< n` in ascending order. -/
@[expose] def computeNonPivotCols (n : ℕ) (pivotCols : List ℕ) : List ℕ :=
  (List.range n).filter fun c => !pivotCols.contains c

/-- Kernel basis vector associated with non-pivot column `j`. -/
@[expose] def buildKernelVec (st : BareissState) (j : ℕ) : List ℚ :=
  let pairs := st.pivotRows.zip st.pivotCols
  (List.range st.table.numCols).map fun c =>
    match pairs.find? (fun pc => pc.2 == c) with
    | some (p, _) => Rat.divInt (-st.table.entry p j) st.pivotDet
    | none => if c = j then 1 else 0

/-- Complete Bareiss–Jordan elimination on a rational matrix `M`: RREF, rank, row basis indices,
pivot/non-pivot columns, and kernel basis. -/
@[expose] def rationalElim (M : RatTable) : RationalElimResult :=
  let T := clearDenoms M
  let st := bareissElim T
  let k := st.pivotRows.length
  let pivRows := st.pivotRows.map (scaledIntRow st.table st.pivotDet)
  let zeroRows := List.replicate (M.numRows - k) (List.replicate M.numCols (0 : ℚ))
  let nonPiv := computeNonPivotCols M.numCols st.pivotCols
  { rref := ⟨M.numRows, M.numCols, pivRows ++ zeroRows⟩
    rank := k
    pivotRows := st.pivotRows
    pivotCols := st.pivotCols
    nonPivotCols := nonPiv
    kernelBasis := nonPiv.map (buildKernelVec st) }

/-- Build a column-to-pivot-row array of size `n` matching the first match in
`pivotRows.zip pivotCols`. -/
private def buildPivotColMap (n : ℕ) (pivotRows pivotCols : List ℕ) : Array (Option ℕ) :=
  (pivotRows.zip pivotCols).reverse.foldl
    (fun acc pc => acc.setIfInBounds pc.2 (some pc.1)) (Array.replicate n none)

private theorem buildPivotColMap_foldr_spec (pairs : List (ℕ × ℕ)) (n : ℕ) :
    (pairs.foldr (fun pc acc => acc.setIfInBounds pc.2 (some pc.1))
        (Array.replicate n none)).size = n ∧
      ∀ c < n,
        (pairs.foldr (fun pc acc => acc.setIfInBounds pc.2 (some pc.1))
          (Array.replicate n none)).getD c none =
          (pairs.find? (fun pc => pc.2 == c)).map Prod.fst := by
  induction pairs with
  | nil =>
    refine ⟨Array.size_replicate, fun c hc => ?_⟩
    simp only [List.foldr_nil, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
      ite_eq_left hc, Option.getD_some, List.find?_nil, Option.map_none]
  | cons pc rest ih =>
    obtain ⟨hsz, hget⟩ := ih
    refine ⟨Array.size_setIfInBounds.trans hsz, fun c hc => ?_⟩
    simp only [List.foldr_cons, List.find?_cons]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases hpc : pc.2 = c
    · rw [ite_eq_left hpc, beq_iff_eq.mpr hpc, Option.map_some,
        ite_eq_left (by rw [hpc, hsz]; exact hc), Option.getD_some]
    · rw [ite_eq_right hpc, beq_false_of_ne hpc, ← Array.getD_eq_getD_getElem?, hget c hc]

private theorem getD_buildPivotColMap (n : ℕ) (pivotRows pivotCols : List ℕ) {c : ℕ}
    (hc : c < n) :
    (buildPivotColMap n pivotRows pivotCols).getD c none =
      ((pivotRows.zip pivotCols).find? (fun pc => pc.2 == c)).map Prod.fst := by
  unfold buildPivotColMap
  rw [List.foldl_reverse]
  exact (buildPivotColMap_foldr_spec (pivotRows.zip pivotCols) n).2 c hc

/-- Array-backed compiled implementation of `rationalElim`, materializing the eliminated table
once for `O(1)` RREF and kernel-basis extraction. -/
def rationalElimImpl (M : RatTable) : RationalElimResult :=
  let T := clearDenoms M
  let st := bareissElim T
  let k := st.pivotRows.length
  let mat := tableToMat st.table
  let pivRows := st.pivotRows.map fun r =>
    let row := mat.getD r #[]
    (List.range st.table.numCols).map fun j => Rat.divInt (row.getD j 0) st.pivotDet
  let zeroRows := List.replicate (M.numRows - k) (List.replicate M.numCols (0 : ℚ))
  let pivColFlag := markRows M.numCols st.pivotCols
  let nonPiv := (List.range M.numCols).filter fun c => !pivColFlag.getD c false
  let pivMap := buildPivotColMap st.table.numCols st.pivotRows st.pivotCols
  let kernelBasis := nonPiv.map fun j =>
    (List.range st.table.numCols).map fun c =>
      match pivMap.getD c none with
      | some p => Rat.divInt (-matEntry mat p j) st.pivotDet
      | none => if c = j then 1 else 0
  { rref := ⟨M.numRows, M.numCols, pivRows ++ zeroRows⟩
    rank := k
    pivotRows := st.pivotRows
    pivotCols := st.pivotCols
    nonPivotCols := nonPiv
    kernelBasis := kernelBasis }

private theorem match_buildPivotColMap_eq {st : BareissState} {n c j : ℕ} {onNone : ℚ}
    (hc : c < n) (hrow : ∀ p ∈ st.pivotRows, p < st.table.numRows) (sgn : ℤ) :
    (match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
      | some (p, _) => Rat.divInt (sgn * st.table.entry p j) st.pivotDet
      | none => onNone) =
    (match (buildPivotColMap n st.pivotRows st.pivotCols).getD c none with
      | some p => Rat.divInt (sgn * matEntry (tableToMat st.table) p j) st.pivotDet
      | none => onNone) := by
  rw [getD_buildPivotColMap n st.pivotRows st.pivotCols hc]
  cases hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
  | none => rfl
  | some pc =>
    have hp : pc.1 < st.table.numRows :=
      hrow pc.1 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).1
    simp only [Option.map_some, matEntry_tableToMat st.table hp j]

/-- Proved compiler replacement of `rationalElim` by `rationalElimImpl`. -/
@[csimp] theorem rationalElim_eq_rationalElimImpl : @rationalElim = @rationalElimImpl := by
  funext M
  set st := bareissElim (clearDenoms M)
  have hinv : BareissInv (clearDenoms M) M.numCols st :=
    bareissElim_inv (clearDenoms_wellFormed M)
  have hnonPiv : computeNonPivotCols M.numCols st.pivotCols =
      (List.range M.numCols).filter fun c => !(markRows M.numCols st.pivotCols).getD c false := by
    unfold computeNonPivotCols
    refine List.filter_congr fun c hc => ?_
    rw [getD_markRows _ _ (List.mem_range.mp hc)]
  have hpivRows : st.pivotRows.map (scaledIntRow st.table st.pivotDet) =
      st.pivotRows.map fun r =>
        let row := (tableToMat st.table).getD r #[]
        (List.range st.table.numCols).map fun j => Rat.divInt (row.getD j 0) st.pivotDet := by
    refine List.map_congr_left fun r hr => List.map_congr_left fun j _ => ?_
    have hr' : r < st.table.numRows := hinv.dims.1.symm ▸ hinv.row_lt r hr
    exact congrArg (Rat.divInt · st.pivotDet) (matEntry_tableToMat st.table hr' j).symm
  have hker : ∀ j, buildKernelVec st j =
      (List.range st.table.numCols).map fun c =>
        match (buildPivotColMap st.table.numCols st.pivotRows st.pivotCols).getD c none with
        | some p => Rat.divInt (-matEntry (tableToMat st.table) p j) st.pivotDet
        | none => if c = j then 1 else 0 := fun j =>
    List.map_congr_left fun c hc => by
      simpa only [neg_one_mul] using match_buildPivotColMap_eq (st := st) (j := j)
        (onNone := if c = j then 1 else 0) (List.mem_range.mp hc)
        (fun p hp => hinv.dims.1.symm ▸ hinv.row_lt p hp) (-1)
  unfold rationalElim rationalElimImpl
  dsimp only
  rw [hpivRows, hnonPiv]
  congr 1
  exact List.map_congr_left fun j _ => hker j

/-- Executable rational reduced row echelon form. -/
@[expose] def ratRref (M : RatTable) : RatTable :=
  (rationalElim M).rref

/-- Exact rational matrix rank via Bareiss–Jordan elimination. -/
@[expose] def ratRank (M : RatTable) : ℕ :=
  (rationalElim M).rank

/-- Linearly independent spanning subset of rows of `M`. -/
@[expose] def ratRowBasis (M : RatTable) : List (List ℚ) :=
  selectRatRows M (rationalElim M).pivotRows

/-- Linearly independent spanning basis of `ker M.toMatrix.mulVecLin`. -/
@[expose] def ratKernelBasis (M : RatTable) : List (List ℚ) :=
  (rationalElim M).kernelBasis

/-- Augmented matrix `[A | b]` of shape `A.numRows × (A.numCols + 1)`. -/
@[expose] def augmentRatTable (A : RatTable) (b : List ℚ) : RatTable :=
  ⟨A.numRows, A.numCols + 1,
    (List.range A.numRows).map fun i => normalizedRatRow A i ++ [b.getD i 0]⟩

/-- Linear-pass compiled implementation of `augmentRatTable` avoiding repeated row lookups. -/
def augmentRatTableImpl (A : RatTable) (b : List ℚ) : RatTable :=
  let rowsArr := A.rows.toArray
  let bArr := b.toArray
  ⟨A.numRows, A.numCols + 1,
    (List.range A.numRows).map fun i => padRow A.numCols (rowsArr.getD i []) ++ [bArr.getD i 0]⟩

/-- Proved compiler replacement of `augmentRatTable` by `augmentRatTableImpl`. -/
@[csimp] theorem augmentRatTable_eq_augmentRatTableImpl :
    @augmentRatTable = @augmentRatTableImpl := by
  funext A b
  unfold augmentRatTable augmentRatTableImpl
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [padRow_eq_map_range, normalizedRatRow]
  have hrow : A.rows.toArray.getD i [] = A.rows.getD i [] := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  have hb : b.toArray.getD i 0 = b.getD i 0 := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  rw [hrow, hb]
  rfl

/-- Solve `A x = b` canonically via augmented Bareiss–Jordan elimination. -/
@[expose] def ratSolve (sys : LinearSystemInput) : LinearSolveResult :=
  let A := sys.matrix
  let aug := clearDenoms (augmentRatTable A sys.rhs)
  let st := bareissElimCols aug A.numCols
  let consistent :=
    (List.range A.numRows).all fun r =>
      st.pivotRows.contains r || decide (st.table.entry r A.numCols = 0)
  if consistent then
    let pairs := st.pivotRows.zip st.pivotCols
    let x :=
      (List.range A.numCols).map fun c =>
        match pairs.find? (fun pc => pc.2 == c) with
        | some (p, _) => Rat.divInt (st.table.entry p A.numCols) st.pivotDet
        | none => 0
    ⟨some x, st.pivotRows, st.pivotCols⟩
  else
    ⟨none, st.pivotRows, st.pivotCols⟩

/-- Array-backed compiled implementation of `ratSolve`, materializing the eliminated augmented
table and pivot lookups once for `O(m + n)` consistency checking and solution extraction. -/
def ratSolveImpl (sys : LinearSystemInput) : LinearSolveResult :=
  let A := sys.matrix
  let aug := clearDenoms (augmentRatTable A sys.rhs)
  let st := bareissElimCols aug A.numCols
  let mat := tableToMat st.table
  let usedRow := markRows A.numRows st.pivotRows
  let consistent :=
    (List.range A.numRows).all fun r =>
      usedRow.getD r false || decide (matEntry mat r A.numCols = 0)
  if consistent then
    let pivMap := buildPivotColMap A.numCols st.pivotRows st.pivotCols
    let x :=
      (List.range A.numCols).map fun c =>
        match pivMap.getD c none with
        | some p => Rat.divInt (matEntry mat p A.numCols) st.pivotDet
        | none => 0
    ⟨some x, st.pivotRows, st.pivotCols⟩
  else
    ⟨none, st.pivotRows, st.pivotCols⟩

/-- Proved compiler replacement of `ratSolve` by `ratSolveImpl`. -/
@[csimp] theorem ratSolve_eq_ratSolveImpl : @ratSolve = @ratSolveImpl := by
  funext sys
  set A := sys.matrix
  set st := bareissElimCols (clearDenoms (augmentRatTable A sys.rhs)) A.numCols
  have hinv : BareissInv (clearDenoms (augmentRatTable A sys.rhs)) A.numCols st :=
    bareissElimCols_inv (clearDenoms_wellFormed _) (Nat.le_succ _)
  have hcons :
      ((List.range A.numRows).all fun r =>
        st.pivotRows.contains r || decide (st.table.entry r A.numCols = 0)) =
      ((List.range A.numRows).all fun r =>
        (markRows A.numRows st.pivotRows).getD r false ||
          decide (matEntry (tableToMat st.table) r A.numCols = 0)) := Bool.eq_iff_iff.2 <| by
    simp only [List.all_eq_true, List.mem_range]
    refine forall_congr' fun r => imp_congr_right fun hr_lt => ?_
    have hr_st : r < st.table.numRows := hinv.dims.1.symm ▸ hr_lt
    rw [getD_markRows _ _ hr_lt, matEntry_tableToMat st.table hr_st A.numCols]
  have hx :
      ((List.range A.numCols).map fun c =>
        match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
        | some (p, _) => Rat.divInt (st.table.entry p A.numCols) st.pivotDet
        | none => 0) =
      ((List.range A.numCols).map fun c =>
        match (buildPivotColMap A.numCols st.pivotRows st.pivotCols).getD c none with
        | some p => Rat.divInt (matEntry (tableToMat st.table) p A.numCols) st.pivotDet
        | none => 0) :=
    List.map_congr_left fun c hc => by
      simpa only [one_mul] using match_buildPivotColMap_eq (st := st) (j := A.numCols)
        (onNone := 0) (List.mem_range.mp hc)
        (fun p hp => hinv.dims.1.symm ▸ hinv.row_lt p hp) 1
  unfold ratSolve ratSolveImpl
  dsimp only
  rw [hcons, hx]

/-! ### Row-scaling invariance and correctness of `rationalElim` / `ratSolve` -/

section ScaleAndCorrectness

private def rowScaled {m n : ℕ} (d : Fin m → ℚ) (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => d i * A i j

private theorem span_rowSel_rowScaled {m n k : ℕ} {d : Fin m → ℚ} (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℚ) (S : Fin k → Fin m) :
    Submodule.span ℚ (Set.range fun a => rowScaled d A (S a)) =
      Submodule.span ℚ (Set.range fun a => A (S a)) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;> rintro _ ⟨a, rfl⟩
  · exact smul_mem _ (d (S a)) (subset_span ⟨a, rfl⟩)
  · exact (smul_mem_iff _ (hd (S a))).1 (subset_span ⟨a, rfl⟩)

private theorem span_row_rowScaled {m n : ℕ} {d : Fin m → ℚ} (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    Submodule.span ℚ (Set.range (rowScaled d A)) = Submodule.span ℚ (Set.range A) :=
  span_rowSel_rowScaled hd A id

private theorem rank_rowScaled {m n : ℕ} {d : Fin m → ℚ} (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    (rowScaled d A).rank = A.rank := by
  rw [← finrank_span_range_row, ← finrank_span_range_row]
  change Module.finrank ℚ (Submodule.span ℚ (Set.range (rowScaled d A))) =
    Module.finrank ℚ (Submodule.span ℚ (Set.range A))
  rw [span_row_rowScaled hd A]

/-- Scaling the rows of `A` and of the right-hand side by nonzero factors does not change the
solutions of `A *ᵥ x = b`. -/
private theorem rowScaled_mulVec_eq_iff {m n : ℕ} {d : Fin m → ℚ} (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) (b : Fin m → ℚ) :
    rowScaled d A *ᵥ x = (fun i => d i * b i) ↔ A *ᵥ x = b := by
  simp only [funext_iff, mulVec]
  refine forall_congr' fun i => ?_
  rw [show rowScaled d A i = d i • A i from rfl, smul_dotProduct, smul_eq_mul,
    mul_right_inj' (hd i)]

private theorem ker_mulVecLin_rowScaled {m n : ℕ} {d : Fin m → ℚ} (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    LinearMap.ker (rowScaled d A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simpa only [LinearMap.mem_ker, mulVecLin_apply, Pi.zero_apply, mul_zero, ← Pi.zero_def] using
    rowScaled_mulVec_eq_iff hd A v 0

private theorem bareissInv_rat_bridge {T : IntTable} {colLimit m n : ℕ} {st : BareissState}
    (hinv : BareissInv T colLimit st) (M' : Matrix (Fin m) (Fin n) ℚ)
    (S : Fin st.pivotRows.length → Fin m) (C : Fin st.pivotRows.length → Fin n)
    (hm : m = T.numRows := by rfl) (hn : n = T.numCols := by rfl)
    (hS : ∀ a, (S a).val = st.pivotRows[a.val] := by intro _; rfl)
    (hC : ∀ a, (C a).val = st.pivotCols[a.val]'(hinv.len_eq ▸ a.isLt) := by intro _; rfl)
    (hM' : ∀ (i : Fin m) (j : Fin n),
      M' i j = (T.toMatrix ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩ : ℚ)) :
    Matrix.pivotDet M' S C = (st.pivotDet : ℚ) ∧
      (∀ i j, Matrix.bareissMatrix M' S C i j = (st.table.entry i.val j.val : ℚ)) ∧
      (∀ i, (∀ a, S a ≠ i) → ∀ j : Fin n, j.val < colLimit →
        Matrix.bareissMatrix M' S C i j = 0) ∧
      (∀ (a : Fin st.pivotRows.length) (j : Fin n),
        j < C a → Matrix.bareissMatrix M' S C (S a) j = 0) := by
  subst hm hn
  obtain rfl : S = finSel st.pivotRows rfl hinv.row_lt := funext fun a => Fin.ext (hS a)
  obtain rfl : C = finSel st.pivotCols hinv.len_eq hinv.col_dim := funext fun a => Fin.ext (hC a)
  obtain rfl : M' = T.toMatrix.map (Int.castRingHom ℚ) := Matrix.ext hM'
  have hB : ∀ i j, Matrix.bareissMatrix (T.toMatrix.map (Int.castRingHom ℚ)) _ _ i j =
      (st.table.entry i.val j.val : ℚ) := fun i j => by
    rw [← Matrix.map_bareissMatrix, Matrix.map_apply, ← hinv.table_eq i j, eq_intCast]
  refine ⟨?_, hB, fun i hi j hj => ?_, fun a j hj => ?_⟩
  · rw [← Matrix.map_pivotDet (Int.castRingHom ℚ), ← hinv.pivotDet_eq, eq_intCast]
  · rw [hB, hinv.table_eq, hinv.term_cols i hi j hj, Int.cast_zero]
  · rw [hB, hinv.table_eq, hinv.echelon_zero a j hj, Int.cast_zero]

private theorem bareissInv_divInt_eq_rrefOfBareiss {m n : ℕ} {st : BareissState}
    {M' : Matrix (Fin m) (Fin n) ℚ} {S : Fin st.pivotRows.length → Fin m}
    {C : Fin st.pivotRows.length → Fin n}
    (hΔ : Matrix.pivotDet M' S C = (st.pivotDet : ℚ))
    (hBM : ∀ i j, Matrix.bareissMatrix M' S C i j = (st.table.entry i.val j.val : ℚ))
    (hS : ∀ a, (S a).val = st.pivotRows[a.val])
    (a : Fin st.pivotRows.length) (j : Fin n) :
    Rat.divInt (st.table.entry (st.pivotRows[a.val]) j.val) st.pivotDet =
      Matrix.rrefOfBareiss M' S C (S a) j := by
  rw [Rat.divInt_eq_div, div_eq_mul_inv, mul_comm]
  change (st.pivotDet : ℚ)⁻¹ * (st.table.entry (st.pivotRows[a.val]) j.val : ℚ) =
    (Matrix.pivotDet M' S C)⁻¹ * Matrix.bareissMatrix M' S C (S a) j
  rw [hΔ, hBM (S a) j, hS a]

/-- Looking up the `a`-th key of a duplicate-free key list `ys` in `xs.zip ys` returns the `a`-th
pair. -/
private theorem find?_zip_getElem {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hy_nodup : ys.Nodup) {a : Fin xs.length} :
    (xs.zip ys).find? (fun pc => pc.2 == ys[a.val]'(hlen ▸ a.isLt)) =
      some (xs[a.val], ys[a.val]'(hlen ▸ a.isLt)) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, a, by simpa [hlen] using a.isLt, by simp, fun j hj => ?_⟩
  simpa [hy_nodup.getElem_inj_iff] using hj.ne

/-- Looking up a key that is not in `ys` in `xs.zip ys` fails. -/
private theorem find?_zip_eq_none {xs ys : List ℕ} {c : ℕ} (hc : c ∉ ys) :
    (xs.zip ys).find? (fun pc => pc.2 == c) = none :=
  List.find?_eq_none.2 fun ⟨_, y⟩ hmem => by
    simpa using fun h : y = c => hc (h ▸ (List.of_mem_zip hmem).2)

private theorem bareissInv_find?_pivot_eq {T : IntTable} {colLimit m n n' : ℕ}
    {st : BareissState} (hinv : BareissInv T colLimit st)
    {M' : Matrix (Fin m) (Fin n) ℚ} {S : Fin st.pivotRows.length → Fin m}
    {C : Fin st.pivotRows.length → Fin n} {C' : Fin st.pivotRows.length → Fin n'}
    (hΔ : Matrix.pivotDet M' S C = (st.pivotDet : ℚ))
    (hBM : ∀ i j, Matrix.bareissMatrix M' S C i j = (st.table.entry i.val j.val : ℚ))
    (j : Fin n) (c : Fin n') {onNonPivot target : ℚ} (sgn : ℤ)
    (hPiv : ∀ a, C' a = c → (sgn : ℚ) * Matrix.rrefOfBareiss M' S C (S a) j = target)
    (hNonPiv : (∀ a, C' a ≠ c) → onNonPivot = target)
    (hS : ∀ a, (S a).val = st.pivotRows[a.val] := by intro _; rfl)
    (hC' : ∀ a, (C' a).val = st.pivotCols[a.val]'(hinv.len_eq ▸ a.isLt) := by intro _; rfl) :
    (match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c.val) with
      | some (p, _) => Rat.divInt (sgn * st.table.entry p j.val) st.pivotDet
      | none => onNonPivot) = target := by
  have hC_nodup : st.pivotCols.Nodup := hinv.col_strict.imp Nat.ne_of_lt
  by_cases hc : ∃ a, C' a = c
  · obtain ⟨a, rfl⟩ := hc
    rw [hC' a, find?_zip_getElem hinv.len_eq hC_nodup]
    dsimp only
    rw [Rat.divInt_eq_div, Int.cast_mul, mul_div_assoc, ← Rat.divInt_eq_div,
      bareissInv_divInt_eq_rrefOfBareiss hΔ hBM hS a j]
    exact hPiv a rfl
  · rw [find?_zip_eq_none fun hmem => ?_]
    · exact hNonPiv (not_exists.1 hc)
    · obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
      exact hc ⟨⟨i, hinv.len_eq ▸ hi⟩, Fin.ext ((hC' _).trans hval)⟩

private theorem nodup_length_le_of_lt {l : List ℕ} {m : ℕ} (hnodup : l.Nodup)
    (hlt : ∀ x ∈ l, x < m) : l.length ≤ m :=
  (hnodup.subperm fun x hx => List.mem_range.mpr (hlt x hx)).length_le.trans_eq List.length_range

theorem rationalElim_wellFormed (M : RatTable) : (rationalElim M).rref.WellFormed := by
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  refine ⟨?_, fun r hr => ?_⟩
  · have hlen : _ ≤ M.numRows := nodup_length_le_of_lt hinv.row_nodup hinv.row_lt
    simp only [rationalElim, List.length_append, List.length_map, List.length_replicate]
    omega
  · simp only [rationalElim, List.mem_append, List.mem_map, List.mem_replicate] at hr
    rcases hr with ⟨p, _, rfl⟩ | ⟨_, rfl⟩
    · simpa [scaledIntRow, rationalElim, clearDenoms] using hinv.dims.2
    · simp [rationalElim]

/-- Entry `(i, j)` of the table `(rationalElim M).rref`: the pivot rows come first, divided by the
pivot determinant, followed by zero rows. -/
private theorem rationalElim_rref_entry (M : RatTable) {i j : ℕ} (hi : i < M.numRows)
    (hj : j < M.numCols) :
    (rationalElim M).rref.entry i j =
      if h : i < (bareissElim (clearDenoms M)).pivotRows.length then
        Rat.divInt ((bareissElim (clearDenoms M)).table.entry
          ((bareissElim (clearDenoms M)).pivotRows[i]) j) (bareissElim (clearDenoms M)).pivotDet
      else 0 := by
  have hn : (bareissElim (clearDenoms M)).table.numCols = M.numCols :=
    (bareissElim_inv (clearDenoms_wellFormed M)).dims.2
  simp only [Cslib.RowTable.entry, rationalElim]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ [] (by simpa using h),
      List.getElem_map]
    exact List.getD_map_range _ 0 (hn ▸ hj)
  · rw [List.getD_append_right _ _ _ _ (by simpa using h), List.getD_replicate _ (by simp; omega),
      List.getD_replicate _ hj]

/-- The non-pivot columns are the columns below `n` that are not pivot columns. -/
private theorem mem_computeNonPivotCols {n c : ℕ} {cols : List ℕ} :
    c ∈ computeNonPivotCols n cols ↔ c < n ∧ c ∉ cols := by
  simp [computeNonPivotCols]

/-- A duplicate-free list of `cols.length` pivot columns below `n` leaves `n - cols.length`
non-pivot columns. -/
private theorem length_computeNonPivotCols {n : ℕ} {cols : List ℕ} (hnodup : cols.Nodup)
    (hlt : ∀ c ∈ cols, c < n) : (computeNonPivotCols n cols).length = n - cols.length := by
  have h := List.length_eq_length_filter_add (l := List.range n) fun c => cols.contains c
  have hperm : ((List.range n).filter fun c => cols.contains c).Perm cols :=
    (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnodup).2 fun c => by
      simpa using hlt c
  rw [List.length_range, hperm.length_eq] at h
  rw [computeNonPivotCols]
  omega

/-- Complete algebraic and reduced-echelon characterization of `rationalElim M` for any `M`. -/
theorem rationalElim_spec (M : RatTable) :
    let res := rationalElim M
    res.rref.WellFormed ∧
      res.rref.toMatrix.IsReducedRowEchelon ∧
      (∃ l, res.rref.toMatrix.IsPivotedBy l) ∧
      Submodule.span ℚ (Set.range res.rref.toMatrix) =
        Submodule.span ℚ (Set.range M.toMatrix) ∧
      res.rank = M.toMatrix.rank ∧
      res.pivotRows.length = res.rank ∧
      res.pivotCols.length = res.rank ∧
      res.nonPivotCols.length = M.numCols - res.rank ∧
      LinearIndependent ℚ (fun a : Fin res.pivotRows.length =>
        M.toMatrix ⟨res.pivotRows[a.val],
          (bareissElim_inv (clearDenoms_wellFormed M)).row_lt _ (List.getElem_mem _)⟩) ∧
      Submodule.span ℚ (Set.range fun a : Fin res.pivotRows.length =>
        M.toMatrix ⟨res.pivotRows[a.val],
          (bareissElim_inv (clearDenoms_wellFormed M)).row_lt _ (List.getElem_mem _)⟩) =
        Submodule.span ℚ (Set.range M.toMatrix) ∧
      res.kernelBasis.length = M.numCols - res.rank ∧
      LinearIndependent ℚ (fun idx : Fin res.kernelBasis.length =>
        (fun j : Fin M.numCols => res.kernelBasis[idx.val].getD j.val 0)) ∧
      Submodule.span ℚ (Set.range fun idx : Fin res.kernelBasis.length =>
        (fun j : Fin M.numCols => res.kernelBasis[idx.val].getD j.val 0)) =
        LinearMap.ker M.toMatrix.mulVecLin := by
  intro res
  set st := bareissElim (clearDenoms M)
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  have hd : ∀ i : Fin M.numRows, (rowMultiplier M i : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (rowMultiplier_pos M i).ne'
  let M' := rowScaled (fun i => (rowMultiplier M i : ℚ)) M.toMatrix
  let S : Fin st.pivotRows.length → Fin M.numRows := finSel st.pivotRows rfl hinv.row_lt
  let C : Fin st.pivotRows.length → Fin M.numCols := finSel st.pivotCols hinv.len_eq hinv.col_dim
  have ⟨hΔ_eq, hBM_eq, hterm_rat, hzero⟩ := bareissInv_rat_bridge hinv M' S C
    (hM' := fun i j => (clearDenoms_toMatrix_apply M i j).symm)
  have hΔ : Matrix.pivotDet M' S C ≠ 0 :=
    hΔ_eq.symm ▸ Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero
  have hterm : ∀ i : Fin M.numRows, (∀ a, S a ≠ i) →
      ∀ j : Fin M.numCols, Matrix.bareissMatrix M' S C i j = 0 :=
    fun i hi j => hterm_rat i hi j j.isLt
  have ⟨hSinj, _⟩ := Matrix.injective_of_pivotDet_ne_zero hΔ
  have hkm : st.pivotRows.length ≤ M.numRows :=
    nodup_length_le_of_lt hinv.row_nodup hinv.row_lt
  -- the reduced matrix: `rrefOfBareiss M' S C` with the pivot rows moved to the top
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Fin st.pivotRows.length => (⟨a.val, a.isLt.trans_le hkm⟩ : Fin M.numRows)) S
    (fun a b hab => Fin.ext (congrArg (Fin.val : Fin M.numRows → ℕ) hab)) hSinj
  have ⟨hUpiv, hUrref⟩ := Matrix.isReducedRowEchelon_rrefOfBareiss hΔ
    (pairwise_lt_strictMono hinv.len_eq hinv.col_strict hinv.col_dim) hterm hzero σ hσ
  have hrref_eq : res.rref.toMatrix = (Matrix.rrefOfBareiss M' S C).submatrix σ id := by
    ext (i : Fin M.numRows) (j : Fin M.numCols)
    change res.rref.entry i.val j.val = Matrix.rrefOfBareiss M' S C (σ i) j
    rw [rationalElim_rref_entry M i.isLt j.isLt]
    split_ifs with hi
    · rw [← show S ⟨i.val, hi⟩ = σ i from (hσ ⟨i.val, hi⟩).symm]
      exact bareissInv_divInt_eq_rrefOfBareiss hΔ_eq hBM_eq (fun _ => rfl) ⟨i.val, hi⟩ j
    · have hnot : ∀ a, S a ≠ σ i := fun a ha => hi (by
        rw [← hσ a] at ha
        exact σ.injective ha ▸ a.isLt)
      change 0 = (Matrix.pivotDet M' S C)⁻¹ * Matrix.bareissMatrix M' S C (σ i) j
      rw [hterm (σ i) hnot j, mul_zero]
  have hspan_rref : span ℚ (Set.range res.rref.toMatrix) = span ℚ (Set.range M.toMatrix) := by
    rw [hrref_eq, ← span_row_rowScaled hd M.toMatrix, ← Matrix.span_row_rrefOfBareiss hΔ]
    exact congrArg (span ℚ) (σ.surjective.range_comp (Matrix.rrefOfBareiss M' S C))
  have hrank : res.rank = M.toMatrix.rank := by
    rw [← rank_rowScaled hd M.toMatrix]
    exact (Matrix.rank_eq_of_bareiss_terminal hΔ hterm).symm
  have hrow_li : LinearIndependent ℚ (fun a : Fin st.pivotRows.length => M.toMatrix (S a)) :=
    (LinearIndependent.units_smul_iff (R := ℚ)
      (fun a : Fin st.pivotRows.length => M.toMatrix (S a))
      (fun a => Units.mk0 (rowMultiplier M (S a) : ℚ) (hd (S a)))).mp
      (Matrix.linearIndependent_row_of_pivotDet_ne_zero hΔ)
  have hrow_span : span ℚ (Set.range fun a : Fin st.pivotRows.length => M.toMatrix (S a)) =
      span ℚ (Set.range M.toMatrix) := by
    rw [← span_rowSel_rowScaled hd M.toMatrix S, ← span_row_rowScaled hd M.toMatrix]
    exact Matrix.span_rowBasis_eq_of_bareiss_terminal hΔ hterm
  -- the kernel basis: one vector `kernelBasisVec M' S C j` per non-pivot column `j`
  have hnonPiv_len : res.nonPivotCols.length = M.numCols - res.rank :=
    (length_computeNonPivotCols (hinv.col_strict.imp Nat.ne_of_lt) hinv.col_dim).trans
      (congrArg _ hinv.len_eq.symm)
  have hker_len_np : res.kernelBasis.length = res.nonPivotCols.length := List.length_map _
  let kerEquiv : Fin res.kernelBasis.length ≃ { j : Fin M.numCols // ∀ a, C a ≠ j } :=
    ((finCongr hker_len_np).trans (List.Nodup.getEquiv res.nonPivotCols
      (List.nodup_range.filter _))).trans
      { toFun := fun c => ⟨⟨c.val, (mem_computeNonPivotCols.1 c.property).1⟩,
          forall_finSel_ne_iff.2 (mem_computeNonPivotCols.1 c.property).2⟩
        invFun := fun j =>
          ⟨j.val.val, mem_computeNonPivotCols.2 ⟨j.val.isLt, forall_finSel_ne_iff.1 j.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hker_vec : (fun idx : Fin res.kernelBasis.length =>
      (fun j : Fin M.numCols => res.kernelBasis[idx.val].getD j.val 0)) =
      (fun j : { j : Fin M.numCols // ∀ a, C a ≠ j } => Matrix.kernelBasisVec M' S C j.val) ∘
        kerEquiv := by
    ext idx c
    simp only [Function.comp_apply]
    have hidx : idx.val < res.nonPivotCols.length := hker_len_np ▸ idx.isLt
    have hker_val : (kerEquiv idx).val.val = res.nonPivotCols[idx.val]'hidx := List.get_eq_getElem
    rw [show res.kernelBasis[idx.val] = buildKernelVec st (res.nonPivotCols[idx.val]'hidx) from
      List.getElem_map _, buildKernelVec, List.getD_map_range _ 0 (hinv.dims.2.symm ▸ c.isLt),
      ← hker_val]
    simpa only [neg_one_mul] using
      bareissInv_find?_pivot_eq hinv hΔ_eq hBM_eq (C' := C) (j := (kerEquiv idx).val) c (-1)
        (fun a ha => by
          subst ha
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
          exact (Matrix.kernelBasisVec_pivot hΔ _ a).symm)
        (fun hnc => by
          rw [Matrix.kernelBasisVec_nonPivot S C _ c hnc]
          simp only [Fin.ext_iff])
  refine ⟨rationalElim_wellFormed M, by rw [hrref_eq]; exact hUrref,
    ⟨_, by rw [hrref_eq]; exact hUpiv⟩, hspan_rref, hrank, rfl, hinv.len_eq.symm, hnonPiv_len,
    hrow_li, hrow_span, hker_len_np.trans hnonPiv_len, ?_, ?_⟩
  · rw [hker_vec]
    exact (Matrix.linearIndependent_kernelBasisVec M' S C).comp kerEquiv kerEquiv.injective
  · rw [hker_vec, kerEquiv.surjective.range_comp, Matrix.span_kernelBasisVec hΔ hterm,
      ker_mulVecLin_rowScaled hd]

/-- Convenience projection: `ratRref M` is in Mathlib's `Matrix.IsReducedRowEchelon`. -/
theorem ratRref_isReducedRowEchelon (M : RatTable) :
    (ratRref M).toMatrix.IsReducedRowEchelon :=
  (rationalElim_spec M).2.1

/-- Convenience projection: `ratRank M = M.toMatrix.rank`. -/
theorem ratRank_eq (M : RatTable) : ratRank M = M.toMatrix.rank :=
  (rationalElim_spec M).2.2.2.2.1

theorem augmentRatTable_toMatrix_apply (A : RatTable) (b : List ℚ)
    (i : Fin (augmentRatTable A b).numRows) (j : Fin (augmentRatTable A b).numCols) :
    (augmentRatTable A b).toMatrix i j =
      if hj : j.val < A.numCols then A.toMatrix ⟨i.val, i.isLt⟩ ⟨j.val, hj⟩
      else b.getD i.val 0 := by
  rw [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
  dsimp only [augmentRatTable]
  rw [List.getD_map_range (n := A.numRows) _ [] i.isLt]
  have hlen : (normalizedRatRow A i.val).length = A.numCols := by simp [normalizedRatRow]
  split_ifs with hj
  · rw [List.getD_append _ _ _ _ (hlen.symm ▸ hj)]
    exact List.getD_map_range _ 0 hj
  · have hjlt : j.val < A.numCols + 1 := j.isLt
    rw [show j.val = (normalizedRatRow A i.val).length by omega, List.getD_append_cons_length]

/-- Selecting only original columns of `[A | b]` gives the corresponding submatrix of `A`. -/
private theorem augmentCol_submatrix_castSucc {m n k₁ k₂ : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (R : Fin k₁ → Fin m) (C : Fin k₂ → Fin n) :
    (Matrix.augmentCol A b).submatrix R (Fin.castSucc ∘ C) = A.submatrix R C := by
  ext u v
  simp [Matrix.augmentCol]

/-- Soundness and completeness of `ratSolve sys` with respect to `sys.matrix.toMatrix *ᵥ x = b`. -/
theorem ratSolve_spec (sys : LinearSystemInput) :
    let A := sys.matrix
    let b : Fin A.numRows → ℚ := fun i => sys.rhs.getD i.val 0
    let res := ratSolve sys
    (∀ x, res.solution = some x →
      x.length = A.numCols ∧ A.toMatrix *ᵥ (fun j : Fin A.numCols => x.getD j.val 0) = b) ∧
    (res.solution = none ↔ ¬ ∃ x : Fin A.numCols → ℚ, A.toMatrix *ᵥ x = b) := by
  intro A b res
  set augRat := augmentRatTable A sys.rhs
  set st := bareissElimCols (clearDenoms augRat) A.numCols
  have hinv := bareissElimCols_inv (clearDenoms_wellFormed augRat) (colLimit := A.numCols)
    (Nat.le_succ _)
  have hd : ∀ i : Fin A.numRows, (rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (rowMultiplier_pos augRat ⟨i.val, i.isLt⟩).ne'
  -- the scaled system `A' x = b'`, its augmented matrix `M'`, and the pivot selections
  let A' : Matrix (Fin A.numRows) (Fin A.numCols) ℚ :=
    rowScaled (fun i => (rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ)) A.toMatrix
  let b' : Fin A.numRows → ℚ := fun i => (rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) * b i
  let M' : Matrix (Fin A.numRows) (Fin (A.numCols + 1)) ℚ := Matrix.augmentCol A' b'
  let S : Fin st.pivotRows.length → Fin A.numRows := finSel st.pivotRows rfl hinv.row_lt
  let Caug : Fin st.pivotRows.length → Fin (A.numCols + 1) :=
    finSel st.pivotCols hinv.len_eq hinv.col_dim
  let C_A : Fin st.pivotRows.length → Fin A.numCols :=
    finSel st.pivotCols hinv.len_eq hinv.col_lt
  have hCaug_eq : Caug = Fin.castSucc ∘ C_A := rfl
  have ⟨hΔ_eq, hBM_eq, hterm_rat, _⟩ := bareissInv_rat_bridge hinv M' S Caug
    (hM' := fun i j => by
      refine Eq.trans ?_ (clearDenoms_toMatrix_apply augRat ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩).symm
      rw [augmentRatTable_toMatrix_apply]
      refine Fin.lastCases ?_ (fun k => ?_) j <;>
        simp [M', A', b', b, Matrix.augmentCol, rowScaled])
  have hΔ_A : Matrix.pivotDet A' S C_A ≠ 0 := by
    have h : Matrix.pivotDet M' S Caug ≠ 0 :=
      hΔ_eq.symm ▸ Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero
    rwa [Matrix.pivotDet, hCaug_eq, augmentCol_submatrix_castSucc] at h
  have hterm_A : ∀ i : Fin A.numRows, (∀ a, S a ≠ i) →
      ∀ j : Fin A.numCols, Matrix.bareissMatrix A' S C_A i j = 0 := fun i hi j => by
    rw [Matrix.bareissMatrix_nonPivot A' C_A hi j, ← augmentCol_submatrix_castSucc A' b',
      Fin.comp_snoc]
    exact (Matrix.bareissMatrix_nonPivot M' Caug hi j.castSucc).symm.trans
      (hterm_rat i hi j.castSucc j.isLt)
  have haug_res := Matrix.rrefOfBareiss_augmentCol hΔ_A b'
  have hsolve_iff : ∀ x, A' *ᵥ x = b' ↔ A.toMatrix *ᵥ x = b := fun x =>
    rowScaled_mulVec_eq_iff hd A.toMatrix x b
  -- the consistency test reads the last column on the unpivoted rows
  let consistent := (List.range A.numRows).all fun r =>
    st.pivotRows.contains r || decide (st.table.entry r A.numCols = 0)
  have hcons_iff : consistent = true ↔
      ∀ i : Fin A.numRows, (∀ a, S a ≠ i) →
        Matrix.bareissMatrix M' S Caug i (Fin.last A.numCols) = 0 := by
    simp only [consistent, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      List.contains_eq_mem, decide_eq_true_eq, hBM_eq, Fin.val_last, Int.cast_eq_zero,
      show ∀ i, (∀ a, S a ≠ i) ↔ i.val ∉ st.pivotRows from fun i => forall_finSel_ne_iff,
      Fin.forall_iff, or_iff_not_imp_left, st]
  have hsolved : consistent = true → A.toMatrix *ᵥ Matrix.solveVec A' S C_A b' = b := fun h =>
    (hsolve_iff _).mp (haug_res.2.mpr (hcons_iff.mp h))
  have hcons_of : (∃ x, A.toMatrix *ᵥ x = b) → consistent = true := fun ⟨x, hx⟩ =>
    hcons_iff.mpr (haug_res.2.mp ((Matrix.mulVec_solveVec_eq_iff_exists_mulVec_eq hΔ_A hterm_A
      b').mpr ⟨x, (hsolve_iff x).mpr hx⟩))
  -- the returned list is the canonical solution vector
  let x₀ : List ℚ := (List.range A.numCols).map fun c =>
    match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
    | some (p, _) => Rat.divInt (st.table.entry p A.numCols) st.pivotDet
    | none => 0
  have hvec : (fun j : Fin A.numCols => x₀.getD j.val 0) = Matrix.solveVec A' S C_A b' := by
    ext c
    rw [List.getD_map_range _ 0 c.isLt]
    simpa only [one_mul, Fin.val_last] using
      bareissInv_find?_pivot_eq hinv hΔ_eq hBM_eq (C' := C_A) (j := Fin.last A.numCols) c 1
        (fun a ha => by
          subst ha
          simp only [Int.cast_one, one_mul, M']
          rw [hCaug_eq]
          exact haug_res.1 a)
        (fun hnc => (Matrix.solveVec_nonPivot A' S C_A b' hnc).symm)
  have hres : res.solution = if consistent = true then some x₀ else none :=
    apply_ite LinearSolveResult.solution _ _ _
  rw [hres]
  refine ⟨fun x hx => ?_, ?_⟩
  · split_ifs at hx with hcons
    obtain rfl := Option.some.inj hx
    exact ⟨by simp [x₀], by rw [hvec]; exact hsolved hcons⟩
  · split_ifs with hcons
    · exact ⟨False.elim, fun h => h ⟨_, hsolved hcons⟩⟩
    · exact ⟨fun _ hex => hcons (hcons_of hex), fun _ => rfl⟩

/-- For an invertible rational square matrix `M`, `ratSolve` on `(RowTable.ofMatrix M, rhs)`
returns `some (List.ofFn (M⁻¹ *ᵥ fun r => rhs.getD r.val 0))`. -/
theorem ratSolve_ofMatrix_eq_inv_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.det ≠ 0) (rhs : List ℚ) :
    (ratSolve ⟨RowTable.ofMatrix M, rhs⟩).solution =
      some (List.ofFn (M⁻¹ *ᵥ fun r : Fin n => rhs.getD r.val 0)) := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hto : (RowTable.ofMatrix M).toMatrix = M := RowTable.toMatrix_ofMatrix M
  have hspec := ratSolve_spec ⟨RowTable.ofMatrix M, rhs⟩
  dsimp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at hspec
  have hcons : ∃ x : Fin n → ℚ, M *ᵥ x = fun r : Fin n => rhs.getD r.val 0 :=
    ⟨M⁻¹ *ᵥ _, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]⟩
  obtain ⟨sol, hsol⟩ := Option.ne_none_iff_exists'.mp fun hnone =>
    (hspec.2.mp hnone) (by rwa [hto])
  have hlen : sol.length = n := (hspec.1 sol hsol).1
  have hmul : M *ᵥ (fun j : Fin n => sol.getD j.val 0) = fun i : Fin n => rhs.getD i.val 0 :=
    hto ▸ (hspec.1 sol hsol).2
  have h : (fun j : Fin n => sol.getD j.val 0) = M⁻¹ *ᵥ fun i : Fin n => rhs.getD i.val 0 := by
    have := congrArg (M⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at this
  rw [hsol]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
  simpa only [List.getElem_ofFn, List.getD_eq_getElem sol 0 hj] using congrFun h ⟨j, hlen ▸ hj⟩

end ScaleAndCorrectness

/-! ### Bit-length and magnitude bounds -/

/-- Uniform Hadamard/factorial upper bound `(min m n + 1)! * (B + 1) ^ (min m n + 1)`. -/
@[expose] def stageEntryBound (m n B : ℕ) : ℕ :=
  (min m n + 1).factorial * (B + 1) ^ (min m n + 1)

theorem one_le_stageEntryBound (m n B : ℕ) : 1 ≤ stageEntryBound m n B :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos B))

theorem stageEntryBound_mono_left {m n₁ n₂ B : ℕ} (h : n₁ ≤ n₂) :
    stageEntryBound m n₁ B ≤ stageEntryBound m n₂ B := by
  unfold stageEntryBound
  gcongr

theorem size_stageEntryBound_le (m n B : ℕ) :
    (stageEntryBound m n B).size ≤
      (min m n + 1) * ((min m n + 1).size + (B + 1).size) + 2 := by
  unfold stageEntryBound
  have h1 := Nat.size_mul_le ((min m n + 1).factorial) ((B + 1) ^ (min m n + 1))
  have h2 := Nat.size_factorial_le (min m n + 1)
  have h3 := Nat.size_pow_le (B + 1) (min m n + 1)
  rw [Nat.mul_add]
  omega

theorem bareissInv_pivotRows_length_le {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) : st.pivotRows.length ≤ min T.numRows T.numCols :=
  Nat.le_min.mpr
    ⟨nodup_length_le_of_lt hinv.row_nodup hinv.row_lt,
      hinv.len_eq ▸ nodup_length_le_of_lt
        (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hinv.col_strict) hinv.col_dim⟩

/-- Every entry and pivot determinant in any state satisfying `BareissInv T c st` is bounded in
magnitude by `stageEntryBound T.numRows T.numCols B`. -/
theorem bareissInv_entry_bound {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) {B : ℕ} (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
      |T.toMatrix i j| ≤ B) :
    (∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
      |st.table.entry i.val j.val| ≤ (stageEntryBound T.numRows T.numCols B : ℤ)) ∧
      |st.pivotDet| ≤ (stageEntryBound T.numRows T.numCols B : ℤ) := by
  have hk_le := bareissInv_pivotRows_length_le hinv
  have hS_inj : Function.Injective (finSel st.pivotRows rfl hinv.row_lt) := fun _ _ ha =>
    List.nodup_iff_injective_getElem.mp hinv.row_nodup (congrArg Fin.val ha)
  have hmono : ((st.pivotRows.length + 1).factorial * (B + 1) ^ (st.pivotRows.length + 1) : ℕ) ≤
      stageEntryBound T.numRows T.numCols B := by
    unfold stageEntryBound
    gcongr
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hinv.table_eq i j]
    exact (Matrix.abs_bareissMatrix_le T.toMatrix hB hS_inj _ i j).trans (Int.ofNat_le.mpr hmono)
  · rw [hinv.pivotDet_eq]
    refine (Matrix.abs_pivotDet_le T.toMatrix hB _ _).trans (Int.ofNat_le.mpr (le_trans ?_ hmono))
    gcongr <;> omega

private theorem divInt_bounds_of_le {a Δ : ℤ} {M : ℕ} (hΔ : Δ ≠ 0)
    (ha : |a| ≤ (M : ℤ)) (hΔle : |Δ| ≤ (M : ℤ)) :
    (Rat.divInt a Δ).num.natAbs ≤ M ∧ (Rat.divInt a Δ).den ≤ M := by
  have ha' : a.natAbs ≤ M := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using ha)
  have hΔ' : Δ.natAbs ≤ M := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hΔle)
  exact ⟨(Rat.natAbs_num_divInt_le a Δ hΔ).trans ha', (Rat.den_divInt_le a Δ hΔ).trans hΔ'⟩

private theorem find?_zip_divInt_bounds {T : IntTable} {colLimit : ℕ} {st : BareissState}
    (hinv : BareissInv T colLimit st) {M : ℕ}
    (hbd : (∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |st.table.entry i.val j.val| ≤ (M : ℤ)) ∧
      |st.pivotDet| ≤ (M : ℤ))
    {c : ℕ} {j : Fin T.numCols} (sgn : ℤ) (hsgn : |sgn| = 1) {d : ℚ}
    (hd : d.num.natAbs ≤ M ∧ d.den ≤ M) :
    let q : ℚ := match (st.pivotRows.zip st.pivotCols).find? (fun pc : ℕ × ℕ => pc.2 == c) with
      | some (p, _) => Rat.divInt (sgn * st.table.entry p j.val) st.pivotDet
      | none => d
    q.num.natAbs ≤ M ∧ q.den ≤ M := by
  dsimp only
  rcases hmatch : (st.pivotRows.zip st.pivotCols).find? (fun pc : ℕ × ℕ => pc.2 == c) with
    _ | ⟨p, y⟩
  · exact hd
  · refine divInt_bounds_of_le hinv.pivotDet_ne_zero ?_ hbd.2
    rw [abs_mul, hsgn, one_mul]
    exact hbd.1 ⟨p, hinv.row_lt p (List.of_mem_zip (List.mem_of_find?_eq_some hmatch)).1⟩ j

/-- Every rational entry produced in `(rationalElim M).rref` and `(rationalElim M).kernelBasis` has
magnitude and denominator bounded by `stageEntryBound M.numRows M.numCols (2^((n+1)*b))`. -/
theorem rationalElim_entry_bounds (M : RatTable) {b : ℕ}
    (hb : ∀ i : Fin M.numRows, ∀ j : Fin M.numCols,
      (M.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (M.toMatrix i j).den ≤ 2 ^ b) :
    let B := stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))
    (∀ r ∈ (rationalElim M).rref.rows, ∀ q ∈ r, q.num.natAbs ≤ B ∧ q.den ≤ B) ∧
      (∀ v ∈ (rationalElim M).kernelBasis, ∀ q ∈ v, q.num.natAbs ≤ B ∧ q.den ≤ B) := by
  intro B
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  have hbd := bareissInv_entry_bound hinv (clearDenoms_abs_le M hb)
  have h1B : 1 ≤ B := one_le_stageEntryBound _ _ _
  constructor
  · intro r hr q hq
    simp only [rationalElim, List.mem_append, List.mem_map, List.mem_replicate] at hr
    rcases hr with ⟨p, hp, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact divInt_bounds_of_le hinv.pivotDet_ne_zero
        (hbd.1 ⟨p, hinv.row_lt p hp⟩ ⟨j, hinv.dims.2 ▸ List.mem_range.mp hj⟩) hbd.2
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hq
      simpa using h1B
  · intro v hv q hq
    simp only [rationalElim, List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    simpa only [neg_one_mul] using find?_zip_divInt_bounds hinv (M := B) hbd (c := c)
      (j := ⟨j, (mem_computeNonPivotCols.1 hj).1⟩) (-1) (by decide)
      (d := if c = j then 1 else 0) (by split_ifs <;> simpa using h1B)

/-- Every entry of the canonical solution returned by `ratSolve sys` has numerator magnitude and
denominator bounded by `stageEntryBound m (n + 1) (2 ^ ((n + 2) * b))`. -/
theorem ratSolve_entry_bounds (sys : LinearSystemInput) {b : ℕ}
    (hbA : ∀ i : Fin sys.matrix.numRows, ∀ j : Fin sys.matrix.numCols,
      (sys.matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧
      (sys.matrix.toMatrix i j).den ≤ 2 ^ b)
    (hb_rhs : ∀ i : Fin sys.matrix.numRows,
      (sys.rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ (sys.rhs.getD i.val 0).den ≤ 2 ^ b) :
    let B := stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
      (2 ^ ((sys.matrix.numCols + 2) * b))
    ∀ x, (ratSolve sys).solution = some x → ∀ q ∈ x, q.num.natAbs ≤ B ∧ q.den ≤ B := by
  intro B x hx q hq
  set augRat := augmentRatTable sys.matrix sys.rhs
  have hinv := bareissElimCols_inv (clearDenoms_wellFormed augRat)
    (colLimit := sys.matrix.numCols) (Nat.le_succ _)
  have hB_aug : ∀ i : Fin augRat.numRows, ∀ j : Fin augRat.numCols,
      (augRat.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (augRat.toMatrix i j).den ≤ 2 ^ b := fun i j => by
    rw [augmentRatTable_toMatrix_apply]
    split_ifs with hj
    exacts [hbA ⟨i.val, i.isLt⟩ ⟨j.val, hj⟩, hb_rhs ⟨i.val, i.isLt⟩]
  have hbd := bareissInv_entry_bound hinv (clearDenoms_abs_le augRat hB_aug)
  have h1B : 1 ≤ B := one_le_stageEntryBound _ _ _
  simp only [ratSolve] at hx
  split_ifs at hx with hcons
  cases hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
  simpa only [one_mul] using find?_zip_divInt_bounds hinv (M := B) hbd (c := c)
    (j := ⟨sys.matrix.numCols, Nat.lt_succ_self _⟩) 1 (by decide) (d := 0) (by simpa using h1B)

/-- Invert a rational square matrix `M : RatTable` via column-by-column `ratSolve`. -/
@[expose] def ratMatrixInvViaSolve (M : RatTable) : RatTable :=
  let m := M.numRows
  let cols : List (List ℚ) := (List.range m).map fun j =>
    let rhs : List ℚ := (List.range m).map fun i => if i = j then 1 else 0
    (ratSolve ⟨M, rhs⟩).solution.getD []
  RowTable.tabulate m m fun i j => (cols.getD j []).getD i 0

/-- Every `(i, j)` entry of `ratMatrixInvViaSolve T` equals `M⁻¹ i j` whenever `T` is a
well-formed `m × m` `RatTable` representing a nonsingular matrix `M`. -/
theorem ratMatrixInvViaSolve_entry {m : ℕ} (M : _root_.Matrix (Fin m) (Fin m) ℚ)
    (hM : M.det ≠ 0) (T : RatTable) (hTr : T.numRows = m) (hTc : T.numCols = m)
    (hTwf : T.WellFormed) (hT : ∀ i j : Fin m, T.entry i.val j.val = M i j)
    (i j : Fin m) :
    (ratMatrixInvViaSolve T).entry i.val j.val = M⁻¹ i j := by
  have hTeq : T = RowTable.ofMatrix M :=
    RowTable.eq_of_wellFormed_of_entry_eq hTwf (RowTable.wellFormed_ofMatrix M) hTr hTc
      fun r hr c hc => by
        rw [RowTable.entry_ofMatrix_of_lt M (hTr ▸ hr) (hTc ▸ hc)]
        exact hT ⟨r, hTr ▸ hr⟩ ⟨c, hTc ▸ hc⟩
  subst hTeq
  simp only [ratMatrixInvViaSolve, RowTable.numRows_ofMatrix,
    RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  rw [ratSolve_ofMatrix_eq_inv_mulVec M hM]
  simp only [Option.getD_some, List.getElem?_ofFn, i.isLt, ↓reduceDIte, _root_.Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_eq_single j
    (fun r _ hne => by
      simp [List.getD_eq_getElem?_getD, r.isLt, Fin.val_ne_of_ne hne])
    (fun hm => (hm (Finset.mem_univ j)).elim)]
  simp [List.getD_eq_getElem?_getD, j.isLt]

end Cslib.LinearAlgebra
