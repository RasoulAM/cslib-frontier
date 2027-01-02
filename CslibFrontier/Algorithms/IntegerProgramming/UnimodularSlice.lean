/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.Int.Bezout
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Matrix.OfLists

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial-time unimodular basis completion and 0D/1D integer solvers

Constructive polynomial-time unimodular basis completion and low-dimensional base-case integer
solvers (H. W. Lenstra Jr. 1983; [Schrijver1986], Section 18.4): unimodular completion `(U, U⁻¹)`
with exponential-in-`d` entry bounds aligning a primitive normal vector to the last coordinate, and
exact polynomial-time 0D and 1D integer linear inequality solvers.

## Main definitions

* `UnimodularCompletion`, `unimodularComplete`: constructive polynomial-time unimodular completion
  `(U, U⁻¹)` built from `Cslib.intBezout`.
* `solveDimZero`, `solveDimOne`: exact polynomial-time 0D and 1D integer linear inequality solvers.

## Main results

* `unimodularComplete_wellFormed`, `unimodularComplete_mul_inv`, `unimodularComplete_inv_mul`,
  `abs_det_unimodularComplete`, `unimodularComplete_vecMul`, `unimodularComplete_inv_lastRow`,
  `abs_entry_unimodularComplete_le`, `computableInPolyTime_unimodularComplete`: unimodular
  completion shape, inverse, determinant, alignment, entry bound, and polynomial-time certificate.
* `solveDimZero_eq_true_iff`, `computableInPolyTime_solveDimZero`, `solveDimOne_sound`,
  `solveDimOne_complete`, `solveDimOne_isSome_iff`, `abs_solveDimOne_le`,
  `computableInPolyTime_solveDimOne`: exact 0D/1D integer feasibility, witness magnitude bound, and
  polynomial-time certificates.

## References

* Extends the classical unimodular completion proof `exists_unimodular_with_first_col` by Edward
  Lockhart in `CslibFrontier/Foundations/Geometry/Flatness.lean`
  (`https://github.com/cslib-community/cslib-frontier`, commit
  `35ee00efc6e17e57b32e117a8d82a95febf53a48`, Apache-2.0) to a polynomial-time constructive
  algorithm computing `(U, U⁻¹)` with bounded entries.
* Reuses `Cslib.intBezout` and `Cslib.vecGcd` (Samuel Schlesinger,
  `CslibFrontier/Computability/PolyTime/Int/Bezout.lean`), `Cslib.RowTable` / `Cslib.tabulateTable`
  (OpenAI, Samuel Schlesinger, Karn Seth, Anton Kovsharov,
  `CslibFrontier/Foundations/Data/Matrix/RowTable.lean`,
  `CslibFrontier/Computability/PolyTime/Int/Table.lean`), signed Euclidean division (Anton
  Kovsharov, `CslibFrontier/Computability/PolyTime/Int/ExactDiv.lean`), signed-binary length bounds
  (Brandon Weeks,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/IntBinary/Length.lean`),
  polynomial growth automation (Samuel Schlesinger, Erik Demaine,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`),
  fold bounds (Samuel Schlesinger,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds`),
  list maximum fold bounds (Samuel Schlesinger, Christian Reitwiessner,
  `CslibFrontier/Foundations/Data/List/FoldMax.lean`),
  and `enc_len` (Christian Reitwiessner, Samuel Schlesinger, `CslibFrontier/Tactic/EncLen.lean`).
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 18.4.
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Cslib Cslib.Complexity Cslib.LinearAlgebra Matrix Mathlib.Tactic.Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BezoutResult Cslib.LinearAlgebra.IntTable Matrix

attribute [local irreducible] encIntBin encNat encUnary IntTable.enc encLinearInequality
  BezoutResult.enc

/-! ### Part 1: Constructive unimodular basis completion -/

/-- Output of constructive unimodular basis completion: unimodular `mat` and its inverse `inv`. -/
@[ext] structure UnimodularCompletion where
  /-- Unimodular integer matrix `U ∈ GL_d(ℤ)`. -/
  mat : IntTable
  /-- Exact integer inverse `U⁻¹ ∈ GL_d(ℤ)`. -/
  inv : IntTable
  deriving DecidableEq, Repr

namespace UnimodularCompletion
/-- Multi-tape binary encoding of `UnimodularCompletion`. -/
enc_structure enc : UnimodularCompletion where mat : IntTable.enc, inv : IntTable.enc
end UnimodularCompletion

open scoped UnimodularCompletion
attribute [local irreducible] UnimodularCompletion.enc

private structure UnimodularState where
  step : ℕ
  vec : List ℤ
  mat : IntTable
  inv : IntTable
  deriving DecidableEq, Repr

private enc_structure encUnimodularState : UnimodularState where
  step : encUnary, vec : (encList encIntBin), mat : IntTable.enc, inv : IntTable.enc

private def updateVecPair (vec : List ℤ) (t : ℕ) (g : ℤ) : List ℤ :=
  (List.range vec.length).map fun j =>
    if j = t then 0 else if j = t + 1 then g else vec.getD j 0

private def updateMatCols (mat : IntTable) (t : ℕ) (p q u v : ℤ) : IntTable :=
  RowTable.tabulate mat.numRows mat.numCols fun i j =>
    if j = t then q * mat.entry i t - p * mat.entry i (t + 1)
    else if j = t + 1 then u * mat.entry i t + v * mat.entry i (t + 1)
    else mat.entry i j

private def updateMatRows (inv : IntTable) (t : ℕ) (p q u v : ℤ) : IntTable :=
  RowTable.tabulate inv.numRows inv.numCols fun i j =>
    if i = t then v * inv.entry t j - u * inv.entry (t + 1) j
    else if i = t + 1 then p * inv.entry t j + q * inv.entry (t + 1) j
    else inv.entry i j

private def unimodularInit (w : List ℤ) : UnimodularState :=
  let eye := RowTable.tabulate w.length w.length fun i j => if i = j then (1 : ℤ) else 0
  ⟨0, w, eye, eye⟩

private def unimodularStep (s : UnimodularState) : UnimodularState :=
  if (intBezout (s.vec.getD s.step 0) (s.vec.getD (s.step + 1) 0)).gcd = 0 then
    ⟨s.step + 1, s.vec, s.mat, s.inv⟩
  else
    let bz := intBezout (s.vec.getD s.step 0) (s.vec.getD (s.step + 1) 0)
    let g : ℤ := bz.gcd
    ⟨s.step + 1, updateVecPair s.vec s.step g,
      updateMatCols s.mat s.step (s.vec.getD s.step 0 / g)
        (s.vec.getD (s.step + 1) 0 / g) bz.coeffA bz.coeffB,
      updateMatRows s.inv s.step (s.vec.getD s.step 0 / g)
        (s.vec.getD (s.step + 1) 0 / g) bz.coeffA bz.coeffB⟩

/-- Constructive polynomial-time unimodular basis completion returning `d × d` tables `(U, Uinv)`
with `U * Uinv = 1`, `Uinv * U = 1`, `|U.det| = 1`, entry bound `(2 * max 1 ‖w‖_∞) ^ (d - 1)`, and
(when `d ≥ 1` and `vecGcd w = 1`) `w ᵥ* U = Pi.single (Fin.last (d - 1)) 1`. -/
def unimodularComplete (w : List ℤ) : UnimodularCompletion :=
  if w.length = 1 ∧ w.getD 0 0 < 0 then
    let negEye := RowTable.tabulate 1 1 fun _ _ => (-1 : ℤ)
    ⟨negEye, negEye⟩
  else
    let s := unimodularStep^[w.length - 1] (unimodularInit w)
    ⟨s.mat, s.inv⟩

private structure UnimodularShape (d i : ℕ) (s : UnimodularState) : Prop where
  step_eq : s.step = i
  vec_len : s.vec.length = d
  mat_rows : s.mat.numRows = d
  mat_cols : s.mat.numCols = d
  mat_wf : s.mat.WellFormed
  inv_rows : s.inv.numRows = d
  inv_cols : s.inv.numCols = d
  inv_wf : s.inv.WellFormed

private theorem unimodularShape_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ) :
    UnimodularShape d i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero => exact ⟨rfl, hd, hd, hd, RowTable.wellFormed_tabulate _ _ _, hd, hd,
      RowTable.wellFormed_tabulate _ _ _⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply', unimodularStep]
    split_ifs
    · exact ⟨congrArg (· + 1) ih.step_eq, ih.vec_len, ih.mat_rows, ih.mat_cols, ih.mat_wf,
        ih.inv_rows, ih.inv_cols, ih.inv_wf⟩
    · exact ⟨congrArg (· + 1) ih.step_eq, by simp [updateVecPair, ih.vec_len], ih.mat_rows,
        ih.mat_cols, RowTable.wellFormed_tabulate _ _ _, ih.inv_rows, ih.inv_cols,
        RowTable.wellFormed_tabulate _ _ _⟩

private theorem ofLists_rows_apply (T : IntTable) (m n : ℕ) (i : Fin m) (j : Fin n) :
    ofLists m n T.rows i j = T.entry i.val j.val := by
  simp [RowTable.entry, ofLists_apply, ofList_apply]

private theorem ofLists_tabulate_eye (d : ℕ) :
    ofLists d d (RowTable.tabulate d d fun i j => if i = j then (1 : ℤ) else 0).rows = 1 :=
  Matrix.ext fun r c => by
    simp only [ofLists_rows_apply, RowTable.entry_tabulate_of_lt _ r.isLt c.isLt,
      Matrix.one_apply, Fin.ext_iff]

private theorem bezout_step_spec {a b : ℤ} (h0 : (intBezout a b).gcd ≠ 0) :
    let g : ℤ := (intBezout a b).gcd
    g * (a / g) = a ∧ g * (b / g) = b ∧
      (intBezout a b).coeffA * (a / g) + (intBezout a b).coeffB * (b / g) = 1 := by
  have hgp : ((intBezout a b).gcd : ℤ) * (a / (intBezout a b).gcd) = a :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (intBezout_gcd a b ▸ Nat.gcd_dvd_left _ _))
  have hgq : ((intBezout a b).gcd : ℤ) * (b / (intBezout a b).gcd) = b :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (intBezout_gcd a b ▸ Nat.gcd_dvd_right _ _))
  refine ⟨hgp, hgq, mul_left_cancel₀ (Int.natCast_pos.mpr (Nat.pos_of_ne_zero h0)).ne' ?_⟩
  linear_combination (intBezout a b).coeffA * hgp + (intBezout a b).coeffB * hgq + intBezout_eq a b

private theorem ofLists_updateMat_mul {d t : ℕ} (ht : t + 1 < d)
    {M N : IntTable} (hMr : M.numRows = d) (hMc : M.numCols = d)
    (hNr : N.numRows = d) (hNc : N.numCols = d) {p q u v : ℤ} (hdet : u * p + v * q = 1) :
    ofLists d d (updateMatCols M t p q u v).rows *
      ofLists d d (updateMatRows N t p q u v).rows =
      ofLists d d M.rows * ofLists d d N.rows := by
  let a : Fin d := ⟨t, by omega⟩
  let b : Fin d := ⟨t + 1, ht⟩
  have hsplit (f : Fin d → ℤ) :
      ∑ k : Fin d, f k = f a + (f b + ∑ k ∈ (Finset.univ.erase a).erase b, f k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by simp [a, b, Fin.ext_iff], Finset.mem_univ b⟩)]
  ext i j
  simp only [Matrix.mul_apply, ofLists_rows_apply, updateMatCols, updateMatRows]
  rw [hsplit, hsplit, Finset.sum_congr rfl fun k hk => by
    simp only [Finset.mem_erase, a, b] at hk
    rw [RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ k.isLt),
      RowTable.entry_tabulate_of_lt _ (hNr ▸ k.isLt) (hNc ▸ j.isLt),
      ite_eq_right (fun h => hk.2.1 (Fin.ext h)), ite_eq_right (fun h => hk.1 (Fin.ext h)),
      ite_eq_right (fun h => hk.2.1 (Fin.ext h)), ite_eq_right (fun h => hk.1 (Fin.ext h))],
    RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ a.isLt),
    RowTable.entry_tabulate_of_lt _ (hNr ▸ a.isLt) (hNc ▸ j.isLt),
    RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ b.isLt),
    RowTable.entry_tabulate_of_lt _ (hNr ▸ b.isLt) (hNc ▸ j.isLt)]
  simp only [a, b, ↓reduceIte, show ¬ (t + 1 = t) by omega]
  linear_combination (M.entry i.val t * N.entry t j.val +
    M.entry i.val (t + 1) * N.entry (t + 1) j.val) * hdet

private theorem unimodularMulInv_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ)
    (hi : i ≤ d - 1) :
    ofLists d d (unimodularStep^[i] (unimodularInit w)).mat.rows *
      ofLists d d (unimodularStep^[i] (unimodularInit w)).inv.rows = 1 := by
  induction i with
  | zero => exact hd ▸ by simp [unimodularInit, ofLists_tabulate_eye]
  | succ i ih =>
    have hsh := unimodularShape_iterate hd i
    simp only [Function.iterate_succ_apply', unimodularStep, hsh.step_eq]
    split_ifs with h0
    · exact ih (by omega)
    · exact (ofLists_updateMat_mul (by omega) hsh.mat_rows hsh.mat_cols
        hsh.inv_rows hsh.inv_cols (bezout_step_spec h0).2.2).trans (ih (by omega))

private theorem vecMul_updateMatCols {d t : ℕ} (ht : t + 1 < d) {M : IntTable}
    (hMr : M.numRows = d) (hMc : M.numCols = d) (w r : Fin d → ℤ)
    (hvm : w ᵥ* ofLists d d M.rows = r) {g p q u v : ℤ} (ha : r ⟨t, by omega⟩ = g * p)
    (hb : r ⟨t + 1, ht⟩ = g * q) (hdet : u * p + v * q = 1) (j : Fin d) :
    (w ᵥ* ofLists d d (updateMatCols M t p q u v).rows) j =
      if j.val = t then 0 else if j.val = t + 1 then g else r j := by
  have hcol (k : Fin d) : ∑ i : Fin d, w i * M.entry i.val k.val = r k := by
    simpa only [Matrix.vecMul, dotProduct, ofLists_rows_apply] using congrFun hvm k
  simp only [Matrix.vecMul, dotProduct, ofLists_rows_apply, updateMatCols]
  rw [Finset.sum_congr rfl fun i _ =>
    congrArg (w i * ·) (RowTable.entry_tabulate_of_lt _ (hMr ▸ i.isLt) (hMc ▸ j.isLt))]
  split_ifs
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm, ← Finset.mul_sum,
      hcol ⟨t, by omega⟩, hcol ⟨t + 1, ht⟩, ha, hb]
    ring
  · simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum,
      hcol ⟨t, by omega⟩, hcol ⟨t + 1, ht⟩, ha, hb]
    linear_combination g * hdet
  · exact hcol j

private structure UnimodularVecInv (w : List ℤ) (d i : ℕ) (s : UnimodularState) : Prop where
  vecMul_eq : (fun k : Fin d => w.getD k.val 0) ᵥ* ofLists d d s.mat.rows = (s.vec.getD ·.val 0)
  zero_lt : ∀ j < i, s.vec.getD j 0 = 0
  gcd_at : i < d → (s.vec.getD i 0).natAbs = vecGcd (w.take (i + 1))
  nonneg_at : i < d → 0 < i → 0 ≤ s.vec.getD i 0
  tail_eq : ∀ j, i < j → j < d → s.vec.getD j 0 = w.getD j 0

private theorem unimodularVecInv_step {w : List ℤ} {d i : ℕ} {s : UnimodularState}
    (hd : w.length = d) (hi : i + 1 < d) (hsh : UnimodularShape d i s)
    (hinv : UnimodularVecInv w d i s) : UnimodularVecInv w d (i + 1) (unimodularStep s) := by
  simp only [unimodularStep, hsh.step_eq]
  set a := s.vec.getD i 0
  set b := s.vec.getD (i + 1) 0
  have htake : vecGcd (w.take (i + 2)) = Nat.gcd a.natAbs b.natAbs := by
    rw [List.take_succ_eq_append_getElem (by omega), vecGcd_append, vecGcd_cons, vecGcd_nil,
      Nat.gcd_zero_right, ← hinv.gcd_at (by omega),
      ← (hinv.tail_eq (i + 1) (Nat.lt_succ_self i) hi).trans (List.getD_eq_getElem w 0 (by omega))]
  split_ifs with h0
  · obtain ⟨ha0, hb0⟩ := Nat.gcd_eq_zero_iff.mp (intBezout_gcd a b ▸ h0)
    exact ⟨hinv.vecMul_eq,
      fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hinv.zero_lt j)
        fun h => (congrArg (s.vec.getD · 0) h).trans (Int.natAbs_eq_zero.mp ha0),
      fun _ => by rw [htake, ha0, hb0, Nat.gcd_zero_left],
      fun _ _ => by rw [show s.vec.getD (i + 1) 0 = 0 from Int.natAbs_eq_zero.mp hb0],
      fun j _ hj2 => hinv.tail_eq j (by omega) hj2⟩
  · obtain ⟨hgp, hgq, hdet⟩ := bezout_step_spec h0
    set g : ℤ := ((intBezout a b).gcd : ℤ)
    have hvg (j : ℕ) (hj : j < d) : (updateVecPair s.vec i g).getD j 0 =
        if j = i then 0 else if j = i + 1 then g else s.vec.getD j 0 := by
      simp [updateVecPair, List.getD_eq_getElem?_getD, hsh.vec_len, hj]
    have hvg1 : (updateVecPair s.vec i g).getD (i + 1) 0 = g := (hvg (i + 1) hi).trans (by simp)
    refine ⟨funext fun k => (vecMul_updateMatCols hi hsh.mat_rows hsh.mat_cols _ _ hinv.vecMul_eq
        hgp.symm hgq.symm hdet k).trans (hvg k.val k.isLt).symm,
      fun j hj => by
        rw [hvg j (by omega)]
        split_ifs <;> first | rfl | omega | exact hinv.zero_lt j (by omega),
      fun _ => by rw [hvg1, Int.natAbs_natCast, intBezout_gcd, htake],
      fun _ _ => hvg1.symm ▸ Nat.cast_nonneg _,
      fun j _ hj2 => (hvg j hj2).trans (by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.tail_eq j (by omega) hj2)⟩

private theorem unimodularVecInv_iterate {w : List ℤ} {d : ℕ} (hd : w.length = d) (i : ℕ)
    (hi : i ≤ d - 1) : UnimodularVecInv w d i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero =>
    subst hd
    refine ⟨by simp [unimodularInit, ofLists_tabulate_eye], fun _ hj => by omega, fun h0 => by
      simp only [Function.iterate_zero, id_eq, unimodularInit, Nat.zero_add, List.take_one,
        List.head?_eq_getElem?, List.getElem?_eq_getElem h0, List.getD_eq_getElem _ _ h0,
        Option.toList_some, vecGcd_cons, vecGcd_nil, Nat.gcd_zero_right],
      fun _ hpos => by omega, fun _ _ _ => rfl⟩
  | succ i ih => exact Function.iterate_succ_apply' _ _ _ ▸
      unimodularVecInv_step hd (by omega) (unimodularShape_iterate hd i) (ih (by omega))

private def vecMaxAbs (w : List ℤ) : ℤ := (w.map abs).foldl max 1

private theorem vecMaxAbs_spec (w : List ℤ) :
    1 ≤ vecMaxAbs w ∧ (∀ z ∈ w, |z| ≤ vecMaxAbs w) ∧
      (∀ M : ℤ, 1 ≤ M → (∀ z ∈ w, |z| ≤ M) → vecMaxAbs w ≤ M) :=
  ⟨List.le_foldl_max_self (w.map abs) 1,
   fun _ hz => List.mem_le_foldl_max (List.mem_map_of_mem hz),
   fun _ hM hw => List.foldl_max_le hM (List.forall_mem_map.mpr hw)⟩

private structure UnimodularBoundInv (w : List ℤ) (i : ℕ) (s : UnimodularState) : Prop where
  vec_bound : ∀ j < w.length, |s.vec.getD j 0| ≤ vecMaxAbs w
  mat_bound : ∀ r < w.length, ∀ c < w.length, |s.mat.entry r c| ≤ (2 * vecMaxAbs w) ^ i
  inv_bound : ∀ r < w.length, ∀ c < w.length, |s.inv.entry r c| ≤ (2 * vecMaxAbs w) ^ i

private theorem unimodularBoundInv_step {w : List ℤ} {i : ℕ} {s : UnimodularState}
    (hi : i + 1 < w.length) (hsh : UnimodularShape w.length i s)
    (hbnd : UnimodularBoundInv w i s) :
    UnimodularBoundInv w (i + 1) (unimodularStep s) := by
  simp only [unimodularStep, hsh.step_eq]
  set a := s.vec.getD i 0
  set b := s.vec.getD (i + 1) 0
  have hM1 : 1 ≤ vecMaxAbs w := (vecMaxAbs_spec w).1
  have hpow : (2 * vecMaxAbs w) ^ i ≤ (2 * vecMaxAbs w) ^ (i + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ i)
  have hlc {c₁ c₂ x y : ℤ} (hc₁ : |c₁| ≤ vecMaxAbs w) (hc₂ : |c₂| ≤ vecMaxAbs w)
      (hx : |x| ≤ (2 * vecMaxAbs w) ^ i) (hy : |y| ≤ (2 * vecMaxAbs w) ^ i) :
      |c₁ * x + c₂ * y| ≤ (2 * vecMaxAbs w) ^ (i + 1) ∧
        |c₁ * x - c₂ * y| ≤ (2 * vecMaxAbs w) ^ (i + 1) := by
    have h1 := abs_mul c₁ x ▸ mul_le_mul hc₁ hx (abs_nonneg _) ((abs_nonneg _).trans hc₁)
    have h2 := abs_mul c₂ y ▸ mul_le_mul hc₂ hy (abs_nonneg _) ((abs_nonneg _).trans hc₂)
    rw [pow_succ']
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  split_ifs with h0
  · exact ⟨hbnd.vec_bound, fun r hr c hc => (hbnd.mat_bound r hr c hc).trans hpow,
      fun r hr c hc => (hbnd.inv_bound r hr c hc).trans hpow⟩
  · have haM := hbnd.vec_bound i (by omega)
    have hbM := hbnd.vec_bound (i + 1) hi
    have hdiv {z : ℤ} (hz : |z| ≤ vecMaxAbs w) : |z / ((intBezout a b).gcd : ℤ)| ≤ vecMaxAbs w :=
      Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs z _)).trans
        (Int.abs_eq_natAbs z ▸ hz)
    have huM := (abs_intBezout_coeffA_le a b).trans (max_le hM1 hbM)
    have hvM := (abs_intBezout_coeffB_le a b).trans (max_le hM1 haM)
    refine ⟨fun j hj => ?_, fun r hr c hc => ?_, fun r hr c hc => ?_⟩
    · simp only [updateVecPair, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (hsh.vec_len.symm ▸ hj), Option.map_some, Option.getD_some]
      split_ifs
      · linarith [abs_zero (α := ℤ)]
      · rw [abs_of_nonneg (Nat.cast_nonneg _), intBezout_gcd]
        rcases Nat.eq_zero_or_pos b.natAbs with hb0 | hbp
        · rwa [hb0, Nat.gcd_zero_right, ← Int.abs_eq_natAbs]
        · exact (Int.ofNat_le.mpr (Nat.gcd_le_right _ hbp)).trans (Int.abs_eq_natAbs b ▸ hbM)
      · exact hbnd.vec_bound j hj
    · rw [updateMatCols, RowTable.entry_tabulate_of_lt _ (hsh.mat_rows ▸ hr) (hsh.mat_cols ▸ hc)]
      split_ifs
      · exact (hlc (hdiv hbM) (hdiv haM) (hbnd.mat_bound r hr i (by omega))
          (hbnd.mat_bound r hr (i + 1) hi)).2
      · exact (hlc huM hvM (hbnd.mat_bound r hr i (by omega)) (hbnd.mat_bound r hr (i + 1) hi)).1
      · exact (hbnd.mat_bound r hr c hc).trans hpow
    · rw [updateMatRows, RowTable.entry_tabulate_of_lt _ (hsh.inv_rows ▸ hr) (hsh.inv_cols ▸ hc)]
      split_ifs
      · exact (hlc hvM huM (hbnd.inv_bound i (by omega) c hc) (hbnd.inv_bound (i + 1) hi c hc)).2
      · exact (hlc (hdiv haM) (hdiv hbM) (hbnd.inv_bound i (by omega) c hc)
          (hbnd.inv_bound (i + 1) hi c hc)).1
      · exact (hbnd.inv_bound r hr c hc).trans hpow

private theorem unimodularBoundInv_iterate (w : List ℤ) (i : ℕ) (hi : i ≤ w.length - 1) :
    UnimodularBoundInv w i (unimodularStep^[i] (unimodularInit w)) := by
  induction i with
  | zero =>
    have heye : ∀ r < w.length, ∀ c < w.length,
        |(unimodularInit w).mat.entry r c| ≤ (2 * vecMaxAbs w) ^ 0 := fun r hr c hc => by
      rw [unimodularInit, RowTable.entry_tabulate_of_lt _ hr hc, pow_zero]
      split_ifs <;> norm_num
    refine ⟨fun j _ => (List.getD_mem_or w j 0).elim ((vecMaxAbs_spec w).2.1 _)
      fun hz => by
        rw [Function.iterate_zero, id_eq, unimodularInit, hz, abs_zero]
        exact zero_le_one.trans (vecMaxAbs_spec w).1, heye, heye⟩
  | succ i ih =>
    exact Function.iterate_succ_apply' _ _ _ ▸
      unimodularBoundInv_step (by omega) (unimodularShape_iterate rfl i) (ih (by omega))

private theorem unimodularComplete_shape (w : List ℤ) :
    (unimodularComplete w).mat.numRows = w.length ∧ (unimodularComplete w).mat.numCols = w.length ∧
    (unimodularComplete w).mat.WellFormed ∧ (unimodularComplete w).inv.numRows = w.length ∧
    (unimodularComplete w).inv.numCols = w.length ∧ (unimodularComplete w).inv.WellFormed := by
  have h := unimodularShape_iterate (w := w) rfl (w.length - 1)
  unfold unimodularComplete
  split_ifs with h1
  · exact ⟨h1.1.symm, h1.1.symm, RowTable.wellFormed_tabulate _ _ _,
      h1.1.symm, h1.1.symm, RowTable.wellFormed_tabulate _ _ _⟩
  · exact ⟨h.mat_rows, h.mat_cols, h.mat_wf, h.inv_rows, h.inv_cols, h.inv_wf⟩

/-- Declared row count of `(unimodularComplete w).mat`. -/
@[simp, scoped grind =] theorem unimodularComplete_mat_numRows (w : List ℤ) :
    (unimodularComplete w).mat.numRows = w.length := (unimodularComplete_shape w).1

/-- Declared column count of `(unimodularComplete w).mat`. -/
@[simp, scoped grind =] theorem unimodularComplete_mat_numCols (w : List ℤ) :
    (unimodularComplete w).mat.numCols = w.length := (unimodularComplete_shape w).2.1

/-- Declared row count of `(unimodularComplete w).inv`. -/
@[simp, scoped grind =] theorem unimodularComplete_inv_numRows (w : List ℤ) :
    (unimodularComplete w).inv.numRows = w.length := (unimodularComplete_shape w).2.2.2.1

/-- Declared column count of `(unimodularComplete w).inv`. -/
@[simp, scoped grind =] theorem unimodularComplete_inv_numCols (w : List ℤ) :
    (unimodularComplete w).inv.numCols = w.length := (unimodularComplete_shape w).2.2.2.2.1

/-- Both output tables of `unimodularComplete w` are rectangular and well-formed. -/
theorem unimodularComplete_wellFormed (w : List ℤ) :
    (unimodularComplete w).mat.WellFormed ∧ (unimodularComplete w).inv.WellFormed :=
  ⟨(unimodularComplete_shape w).2.2.1, (unimodularComplete_shape w).2.2.2.2.2⟩

private theorem unimodularComplete_mul_inv_of_length {d : ℕ} {w : List ℤ} (hd : w.length = d) :
    ofLists d d (unimodularComplete w).mat.rows *
      ofLists d d (unimodularComplete w).inv.rows = 1 := by
  unfold unimodularComplete
  split_ifs with h1
  · obtain rfl : d = 1 := hd.symm.trans h1.1
    exact Matrix.ext fun i j => by
      simp [Matrix.mul_apply, Matrix.one_apply, ofLists_rows_apply,
        Fin.eq_zero i, Fin.eq_zero j]
  · exact hd ▸ unimodularMulInv_iterate (w := w) rfl (w.length - 1) le_rfl

/-- **Right-inverse identity:** `U * Uinv = 1` for every `w : List ℤ`. -/
theorem unimodularComplete_mul_inv (w : List ℤ) :
    ofLists w.length w.length (unimodularComplete w).mat.rows *
      ofLists w.length w.length (unimodularComplete w).inv.rows = 1 :=
  unimodularComplete_mul_inv_of_length rfl

/-- **Left-inverse identity:** `Uinv * U = 1` for every `w : List ℤ`. -/
theorem unimodularComplete_inv_mul (w : List ℤ) :
    ofLists w.length w.length (unimodularComplete w).inv.rows *
      ofLists w.length w.length (unimodularComplete w).mat.rows = 1 :=
  mul_eq_one_comm.mp (unimodularComplete_mul_inv w)

/-- **Unimodularity:** `|U.det| = 1` for every `w : List ℤ`. -/
theorem abs_det_unimodularComplete (w : List ℤ) :
    |(ofLists w.length w.length (unimodularComplete w).mat.rows).det| = 1 := by
  have hmul : (ofLists w.length w.length (unimodularComplete w).mat.rows).det *
      (ofLists w.length w.length (unimodularComplete w).inv.rows).det = 1 :=
    (Matrix.det_mul _ _).symm.trans (by rw [unimodularComplete_mul_inv, Matrix.det_one])
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]

/-- **Primitive-vector alignment:** for every primitive `w` of length `d + 1`,
`w ᵥ* U = Pi.single (Fin.last d) 1`. -/
theorem unimodularComplete_vecMul {d : ℕ} {w : List ℤ} (hlen : w.length = d + 1)
    (hprim : vecGcd w = 1) :
    (fun i : Fin (d + 1) => w.getD i.val 0) ᵥ*
      ofLists (d + 1) (d + 1) (unimodularComplete w).mat.rows = Pi.single (Fin.last d) 1 := by
  have halg := unimodularVecInv_iterate hlen d (by simp)
  have habs := halg.gcd_at (Nat.lt_succ_self d)
  rw [← hlen, List.take_length, hprim] at habs
  unfold unimodularComplete
  split_ifs with h1
  · obtain rfl : d = 0 := by omega
    have ha : w.getD 0 0 = -1 := by
      have : (w.getD 0 0).natAbs = 1 := habs
      omega
    ext j
    simp [Fin.eq_zero j, Matrix.vecMul, dotProduct, ofLists_rows_apply,
      -List.getD_eq_getElem?_getD, ha]
  · have hlast : (unimodularStep^[d] (unimodularInit w)).vec.getD d 0 = 1 := by
      have hnn : 0 ≤ (unimodularStep^[d] (unimodularInit w)).vec.getD d 0 := by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · exact show 0 ≤ w.getD 0 0 by omega
        · exact halg.nonneg_at (Nat.lt_succ_self d) hdpos
      omega
    ext j
    rw [hlen, Nat.add_sub_cancel, congrFun halg.vecMul_eq j]
    by_cases hj : j = Fin.last d
    · rw [hj, Fin.val_last, hlast, Pi.single_eq_same]
    · rw [halg.zero_lt j.val (Fin.val_lt_last hj), Pi.single_eq_of_ne hj]

private theorem inv_lastRow_of_vecMul {d : ℕ} {U Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    {w : Fin (d + 1) → ℤ} (hUinv : U * Uinv = 1) (hw : w ᵥ* U = Pi.single (Fin.last d) 1) :
    Uinv (Fin.last d) = w :=
  funext fun j => by
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun
      (show (Pi.single (Fin.last d) (1 : ℤ)) ᵥ* Uinv = w by
        rw [← hw, Matrix.vecMul_vecMul, hUinv, Matrix.vecMul_one]) j

/-- **Last row of `Uinv`:** for primitive `w` of length `d + 1`, the last row of `Uinv` is `w`. -/
theorem unimodularComplete_inv_lastRow {d : ℕ} {w : List ℤ} (hlen : w.length = d + 1)
    (hprim : vecGcd w = 1) (j : Fin (d + 1)) :
    ofLists (d + 1) (d + 1) (unimodularComplete w).inv.rows (Fin.last d) j = w.getD j.val 0 :=
  congrFun (inv_lastRow_of_vecMul (unimodularComplete_mul_inv_of_length hlen)
    (unimodularComplete_vecMul hlen hprim)) j

/-- **Explicit entry bound:** every entry of `U` and `Uinv` has absolute value at most
`(2 * M) ^ (w.length - 1)` for every uniform entry bound `M ≥ 1` on `w`. -/
theorem abs_entry_unimodularComplete_le {w : List ℤ} {M : ℤ} (hM1 : 1 ≤ M)
    (hw : ∀ z ∈ w, |z| ≤ M) (r c : ℕ) :
    |(unimodularComplete w).mat.entry r c| ≤ (2 * M) ^ (w.length - 1) ∧
      |(unimodularComplete w).inv.entry r c| ≤ (2 * M) ^ (w.length - 1) := by
  by_cases hrc : r < w.length ∧ c < w.length
  · unfold unimodularComplete
    split_ifs with h1
    · rw [h1.1, Nat.sub_self, pow_zero,
        RowTable.entry_tabulate_of_lt _ (h1.1 ▸ hrc.1) (h1.1 ▸ hrc.2)]
      norm_num
    · have hbnd := unimodularBoundInv_iterate w (w.length - 1) le_rfl
      have hpow : (2 * vecMaxAbs w) ^ (w.length - 1) ≤ (2 * M) ^ (w.length - 1) :=
        pow_le_pow_left₀ (by linarith [(vecMaxAbs_spec w).1])
          (by linarith [(vecMaxAbs_spec w).2.2 M hM1 hw]) _
      exact ⟨(hbnd.mat_bound r hrc.1 c hrc.2).trans hpow,
        (hbnd.inv_bound r hrc.1 c hrc.2).trans hpow⟩
  · have hwf := unimodularComplete_wellFormed w
    rw [hwf.1.entry_eq_zero (by simpa using hrc), hwf.2.entry_eq_zero (by simpa using hrc),
      abs_zero]
    exact ⟨pow_nonneg (by linarith) _, pow_nonneg (by linarith) _⟩

private theorem polyTime_tabulate {α : Type} {encIn : α ↪ List Bool}
    {r c : α → ℕ} {g : α → ℕ → ℕ → ℤ} (hr : ComputableInPolyTime r encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hg : ComputableInPolyTime (fun p : TableIndex α => g p.ctx p.row p.col)
      (encTableIndex encIn) encIntBin) :
    ComputableInPolyTime (fun x => RowTable.tabulate (r x) (c x) (g x)) encIn IntTable.enc :=
  IntTable.enc_mk_polyTime hr hc (computableInPolyTime_tabulateTable hr hc hg)

private theorem computableInPolyTime_unimodularStep :
    ComputableInPolyTime unimodularStep encUnimodularState encUnimodularState := by
  unfold unimodularStep updateVecPair updateMatCols updateMatRows
  exact ite_decide (by polytime) (by polytime) (encUnimodularState_mk_polyTime (by polytime)
    (by polytime)
    (polyTime_tabulate (by fun_prop) (by fun_prop) (by polytime [RowTable.entry]))
    (polyTime_tabulate (by fun_prop) (by fun_prop) (by polytime [RowTable.entry])))

private theorem length_encUnimodularState_le (w : List ℤ) (i : ℕ) (hi : i ≤ w.length - 1) :
    (encUnimodularState (unimodularStep^[i] (unimodularInit w))).length ≤
      64 * ((encList encIntBin w).length + 2) ^ 5 := by
  set L := (encList encIntBin w).length
  have hsh := unimodularShape_iterate (w := w) rfl i
  have hbnd := unimodularBoundInv_iterate w i hi
  have hd : w.length ≤ L := length_le_length_encList encIntBin w
  have hM : vecMaxAbs w ≤ (2 ^ L : ℕ) :=
    (vecMaxAbs_spec w).2.2 _ (by exact_mod_cast Nat.one_le_two_pow) fun z hz => by
      have hl := length_encIntBin z ▸ length_le_encList_of_mem encIntBin hz
      exact Int.abs_eq_natAbs z ▸ Nat.cast_le.mpr
        ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le
  have hvec_len : (encList encIntBin (unimodularStep^[i] (unimodularInit w)).vec).length ≤
      L * (2 * (L + 2) + 1) :=
    length_encList_le_mul encIntBin (hsh.vec_len.trans_le hd) fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjb := List.getD_eq_getElem _ 0 hj ▸ (hbnd.vec_bound j (hsh.vec_len ▸ hj)).trans hM
      exact length_encIntBin_le_of_natAbs_le (Nat.cast_le.mp (Int.abs_eq_natAbs _ ▸ hjb))
  have hpow_le : (2 * vecMaxAbs w) ^ i ≤ (2 ^ (L * (L + 1)) : ℕ) :=
    (pow_le_pow_left₀ (by linarith [(vecMaxAbs_spec w).1])
      (show 2 * vecMaxAbs w ≤ (2 ^ (L + 1) : ℕ) by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        linarith) i).trans <| by
      exact_mod_cast (pow_mul 2 (L + 1) i).symm ▸ Nat.pow_le_pow_right (by norm_num)
        ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (by omega)))
  have h15 : 1 ≤ (L + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hL5 : L ≤ (L + 2) ^ 5 := (by omega : L ≤ L + 2).trans (Nat.le_self_pow (by omega) (L + 2))
  have h45 : (L + 2) ^ 4 ≤ (L + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have htab {T : IntTable} (hwf : T.WellFormed) (hr : T.numRows = w.length)
      (hc : T.numCols = w.length)
      (hb : ∀ r < w.length, ∀ c < w.length, |T.entry r c| ≤ (2 * vecMaxAbs w) ^ i) :
      (IntTable.enc T).length ≤ 14 * (L + 2) ^ 5 := by
    have h1 := IntTable.length_enc_le hwf (b := L * (L + 1) + 2) fun r hrr c hcc =>
      length_encIntBin_le_of_natAbs_le <| Nat.cast_le.mp <|
        Int.abs_eq_natAbs _ ▸ (hb r (by omega) c (by omega)).trans hpow_le
    rw [hr, hc] at h1
    have hq : 2 * (L * (L + 1) + 2) + 1 ≤ 2 * (L + 2) ^ 2 := by nlinarith
    have h2 : w.length * (2 * (w.length * (2 * (L * (L + 1) + 2) + 1)) + 1) ≤
        L * (2 * (L * (2 * (L + 2) ^ 2)) + 1) := by gcongr
    nlinarith [show (L + 2) ^ 4 = (L + 2) ^ 2 * (L + 2) ^ 2 by ring]
  have hmat := htab hsh.mat_wf hsh.mat_rows hsh.mat_cols hbnd.mat_bound
  have hinv := htab hsh.inv_wf hsh.inv_rows hsh.inv_cols hbnd.inv_bound
  have hvec5 : L * (2 * (L + 2) + 1) ≤ 3 * (L + 2) ^ 5 := by
    nlinarith [Nat.pow_le_pow_right (show 1 ≤ L + 2 by omega) (show 2 ≤ 5 by omega)]
  enc_len [encUnimodularState_apply, hsh.step_eq]

/-- Constructive unimodular basis completion is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_unimodularComplete :
    ComputableInPolyTime unimodularComplete (encList encIntBin) UnimodularCompletion.enc := by
  unfold unimodularComplete
  have heye := polyTime_tabulate (encIn := encList encIntBin) (r := List.length) (c := List.length)
    (g := fun _ i j => if i = j then (1 : ℤ) else 0) (by fun_prop) (by fun_prop) (by polytime)
  have hiter : ComputableInPolyTime
      (fun w : List ℤ => unimodularStep^[w.length - 1] (unimodularInit w))
      (encList encIntBin) encUnimodularState :=
    iterate (by fun_prop) (encUnimodularState_mk_polyTime (const 0) id' heye heye)
      computableInPolyTime_unimodularStep
      (bound := fun w => 64 * ((encList encIntBin w).length + 2) ^ 5)
      (by growth_poly) length_encUnimodularState_le
  exact ite_decide (by polytime) (const _) (UnimodularCompletion.enc_mk_polyTime
    (encUnimodularState_mat_polyTime hiter) (encUnimodularState_inv_polyTime hiter))

/-! ### Part 2: Direct polynomial-time 0D and 1D integer solvers -/

private theorem mulVec_le_iff_forall_mem {rows : List LinearInequality} {n : ℕ} (x : Fin n → ℤ) :
    LPFeasibility.matrix rows n *ᵥ x ≤ LPFeasibility.rhs rows ↔
      ∀ c ∈ rows, ∑ j : Fin n, c.coeffs.getD j.val 0 * x j ≤ c.bound := by
  simp only [Pi.le_def, Matrix.mulVec, dotProduct, LPFeasibility.matrix, Matrix.of_apply,
    LPFeasibility.rhs, List.forall_mem_iff_getElem]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

/-- Exact 0-variable integer linear inequality solver: `true` iff every row has `0 ≤ bound`. -/
def solveDimZero (rows : List LinearInequality) : Bool := rows.all fun c => decide (0 ≤ c.bound)

/-- Defining equation for `solveDimZero`. -/
theorem solveDimZero_eq (rows : List LinearInequality) :
    solveDimZero rows = rows.all fun c => decide (0 ≤ c.bound) := by rfl

/-- The empty 0-variable system is feasible. -/
@[simp, scoped grind =] theorem solveDimZero_nil : solveDimZero [] = true := by rfl

/-- **Exact 0D feasibility:** `solveDimZero rows = true` iff `rows` has a 0D integer solution. -/
theorem solveDimZero_eq_true_iff (rows : List LinearInequality) :
    solveDimZero rows = true ↔
      ∃ x : Fin 0 → ℤ, LPFeasibility.matrix rows 0 *ᵥ x ≤ LPFeasibility.rhs rows := by
  simp only [solveDimZero, mulVec_le_iff_forall_mem, List.all_eq_true, decide_eq_true_eq,
    Finset.univ_eq_empty, Finset.sum_empty]
  exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩

/-- `solveDimZero` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_solveDimZero :
    ComputableInPolyTime solveDimZero LPFeasibility.encSystem encBool := by polytime [solveDimZero]

/-- Exact 1-variable integer linear inequality solver testing `0` and all Euclidean floor/ceiling
interval endpoints `b_i / a_i` (for `a_i > 0`) and `-(b_i / -a_i)` (for `a_i < 0`). -/
def solveDimOne (rows : List LinearInequality) : Option ℤ :=
  (0 :: rows.map fun c =>
    if 0 < c.coeffs.getD 0 0 then c.bound / c.coeffs.getD 0 0
    else if c.coeffs.getD 0 0 < 0 then -(c.bound / -c.coeffs.getD 0 0)
    else 0).find? fun x => rows.all fun c => decide (c.coeffs.getD 0 0 * x ≤ c.bound)

/-- The empty 1-variable system returns `some 0`. -/
@[simp, scoped grind =] theorem solveDimOne_nil : solveDimOne [] = some 0 := by rfl

private theorem mul_le_iff_neg_ediv_le_of_neg {a b x : ℤ} (ha : a < 0) :
    a * x ≤ b ↔ -(b / -a) ≤ x := by
  have h := Int.le_ediv_iff_mul_le (a := -x) (b := b) (c := -a) (by omega)
  rw [neg_mul_neg, mul_comm] at h
  omega

/-- **1D soundness:** any integer returned by `solveDimOne rows` satisfies every inequality row. -/
theorem solveDimOne_sound {rows : List LinearInequality} {x : ℤ} (h : solveDimOne rows = some x) :
    LPFeasibility.matrix rows 1 *ᵥ (fun _ : Fin 1 => x) ≤ LPFeasibility.rhs rows :=
  (mulVec_le_iff_forall_mem _).mpr fun c hc => by
    have hsat := List.find?_some h
    simp only [List.all_eq_true, decide_eq_true_eq] at hsat
    simpa [Fin.sum_univ_one] using hsat c hc

/-- **1D completeness:** if `rows` has a 1D integer solution, `solveDimOne rows` returns `some`. -/
theorem solveDimOne_complete {rows : List LinearInequality} :
    (∃ x : Fin 1 → ℤ, LPFeasibility.matrix rows 1 *ᵥ x ≤ LPFeasibility.rhs rows) →
      ∃ x₀ : ℤ, solveDimOne rows = some x₀ := by
  rintro ⟨x, hx⟩
  let a0 (c : LinearInequality) : ℤ := c.coeffs.getD 0 0
  have hx₀ : ∀ c ∈ rows, a0 c * x 0 ≤ c.bound := fun c hc => by
    simpa [a0, Fin.sum_univ_one] using (mulVec_le_iff_forall_mem x).mp hx c hc
  have hsat_of {y : ℤ} (hL : ∀ c ∈ rows, a0 c < 0 → -(c.bound / -a0 c) ≤ y)
      (hU : ∀ c ∈ rows, 0 < a0 c → y ≤ c.bound / a0 c) (c : LinearInequality) (hc : c ∈ rows) :
      a0 c * y ≤ c.bound := by
    rcases lt_trichotomy (a0 c) 0 with hlt | heq | hgt
    · exact (mul_le_iff_neg_ediv_le_of_neg hlt).mpr (hL c hc hlt)
    · rw [heq, zero_mul]
      exact zero_mul (x 0) ▸ heq ▸ hx₀ c hc
    · exact mul_comm y (a0 c) ▸ (Int.le_ediv_iff_mul_le hgt).mp (hU c hc hgt)
  set lbs := ((rows.filter fun c => decide (a0 c < 0)).map fun c => -(c.bound / -a0 c)).toFinset
  set ubs := ((rows.filter fun c => decide (0 < a0 c)).map fun c => c.bound / a0 c).toFinset
  have hmemL {c} (hc : c ∈ rows) (hlt : a0 c < 0) : -(c.bound / -a0 c) ∈ lbs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hlt⟩, rfl⟩)
  have hmemU {c} (hc : c ∈ rows) (hgt : 0 < a0 c) : c.bound / a0 c ∈ ubs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩, rfl⟩)
  have hfin {y : ℤ} (hy : y ∈ 0 :: rows.map fun c =>
      if 0 < a0 c then c.bound / a0 c else if a0 c < 0 then -(c.bound / -a0 c) else 0)
      (hs : ∀ c ∈ rows, a0 c * y ≤ c.bound) : ∃ x₀ : ℤ, solveDimOne rows = some x₀ :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨y, hy, List.all_eq_true.mpr fun c hc => decide_eq_true (hs c hc)⟩)
  by_cases hlb : lbs.Nonempty
  · obtain ⟨c₀, hc₀, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem lbs hlb))
    simp only [List.mem_filter, decide_eq_true_eq] at hc₀
    exact hfin (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨c₀, hc₀.1, by rw [ite_eq_right (by omega), ite_eq_left hc₀.2]⟩))
      (hsat_of (fun _ hc hlt => hval ▸ Finset.le_max' _ _ (hmemL hc hlt))
        fun _ hc hgt => ((mul_le_iff_neg_ediv_le_of_neg hc₀.2).mp (hx₀ c₀ hc₀.1)).trans
          ((Int.le_ediv_iff_mul_le hgt).mpr (mul_comm (a0 _) (x 0) ▸ hx₀ _ hc)))
  · by_cases hub : ubs.Nonempty
    · obtain ⟨c₀, hc₀, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.min'_mem ubs hub))
      simp only [List.mem_filter, decide_eq_true_eq] at hc₀
      exact hfin (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c₀, hc₀.1, by rw [ite_eq_left hc₀.2]⟩))
        (hsat_of (fun _ hc hlt => (hlb ⟨_, hmemL hc hlt⟩).elim)
          fun _ hc hgt => hval ▸ Finset.min'_le _ _ (hmemU hc hgt))
    · exact hfin List.mem_cons_self (hsat_of (fun _ hc hlt => (hlb ⟨_, hmemL hc hlt⟩).elim)
        fun _ hc hgt => (hub ⟨_, hmemU hc hgt⟩).elim)

/-- **Exact 1D feasibility:** `(solveDimOne rows).isSome` iff `rows` has a 1D integer solution. -/
theorem solveDimOne_isSome_iff (rows : List LinearInequality) :
    (solveDimOne rows).isSome ↔
      ∃ x : Fin 1 → ℤ, LPFeasibility.matrix rows 1 *ᵥ x ≤ LPFeasibility.rhs rows :=
  ⟨fun h => (Option.isSome_iff_exists.mp h).elim fun x hx => ⟨fun _ => x, solveDimOne_sound hx⟩,
   fun h => (solveDimOne_complete h).elim fun _ hx => by simp [hx]⟩

/-- **1D witness magnitude bound:** any solution returned by `solveDimOne rows` satisfies
`|x| ≤ B` whenever `0 ≤ B` and every row has `|c.bound| ≤ B`. -/
theorem abs_solveDimOne_le {rows : List LinearInequality} {x B : ℤ}
    (h : solveDimOne rows = some x) (hB0 : 0 ≤ B) (hB : ∀ c ∈ rows, |c.bound| ≤ B) :
    |x| ≤ B := by
  have hdiv {a b : ℤ} (hb : |b| ≤ B) : |b / a| ≤ B :=
    Int.abs_eq_natAbs _ ▸ (Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs b a)).trans
      (Int.abs_eq_natAbs b ▸ hb)
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some h) with rfl | hmap
  · simpa using hB0
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmap
    split_ifs
    · exact hdiv (hB c hc)
    · rw [abs_neg]
      exact hdiv (hB c hc)
    · simpa using hB0

/-- `solveDimOne` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_solveDimOne :
    ComputableInPolyTime solveDimOne LPFeasibility.encSystem (encSilentOption encIntBin) :=
  findWithInput (by polytime) (by polytime)

/-! ### Non-vacuity and boundary witnesses -/

/-- Concrete `d = 0` and `d = 1` unimodular completion boundary witnesses. -/
private example :
    let res0 := unimodularComplete []
    let res1 := unimodularComplete [-1]
    ofLists 0 0 res0.mat.rows * ofLists 0 0 res0.inv.rows = 1 ∧
      |(ofLists 0 0 res0.mat.rows).det| = 1 ∧
      (fun i : Fin 1 => ([-1] : List ℤ).getD i.val 0) ᵥ*
        ofLists 1 1 res1.mat.rows = Pi.single (Fin.last 0) 1 ∧
      ofLists 1 1 res1.inv.rows (Fin.last 0) 0 = -1 :=
  ⟨unimodularComplete_mul_inv [], abs_det_unimodularComplete [],
   unimodularComplete_vecMul rfl (by simp),
   unimodularComplete_inv_lastRow (w := [-1]) rfl (by simp) 0⟩

/-- Concrete 2D unimodular completion witness on primitive normal `w = [3, 5]`. -/
private example :
    let res := unimodularComplete [3, 5]
    ofLists 2 2 res.mat.rows * ofLists 2 2 res.inv.rows = 1 ∧
      |(ofLists 2 2 res.mat.rows).det| = 1 ∧
      (fun i : Fin 2 => ([3, 5] : List ℤ).getD i.val 0) ᵥ*
        ofLists 2 2 res.mat.rows = Pi.single (Fin.last 1) 1 ∧
      (∀ i j : Fin 2, |res.inv.entry i.val j.val| ≤ 10) :=
  ⟨unimodularComplete_mul_inv [3, 5], abs_det_unimodularComplete [3, 5],
   unimodularComplete_vecMul rfl (by simp), fun i j =>
     (abs_entry_unimodularComplete_le (w := [3, 5]) (M := 5) (by norm_num) (by decide)
       i.val j.val).2⟩

/-- Concrete 0D and 1D feasible, infeasible, and rational-feasible/integer-infeasible witnesses. -/
private example :
    let rows1 : List LinearInequality := [⟨[2], 5⟩, ⟨[-3], -4⟩]
    solveDimZero [⟨[], 0⟩, ⟨[], 3⟩] = true ∧ solveDimZero [⟨[], 2⟩, ⟨[], -1⟩] = false ∧
      solveDimOne rows1 = some 2 ∧
      LPFeasibility.matrix rows1 1 *ᵥ (fun _ : Fin 1 => (2 : ℤ)) ≤ LPFeasibility.rhs rows1 ∧
      solveDimOne [⟨[2], 3⟩, ⟨[-2], -4⟩] = none ∧
      solveDimOne [⟨[2], 3⟩, ⟨[-2], -3⟩] = none :=
  ⟨by decide, by decide, by decide, solveDimOne_sound (by decide), by decide, by decide⟩

end Cslib.Algorithms.IntegerProgramming
