/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ABP.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitUpperTriangular
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.WeightedDegrees
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Ishai-Kushilevitz Randomized Encodings: Algebra, Perfect Privacy, and Degree Bounds

Given an arithmetic branching program `P : MatrixABP R n (k + 1)` over a commutative ring `R`,
its `(k + 1) x (k + 1)` matrix `M(x) = P.ikMatrix x` has `-1` on the subdiagonal, `0` strictly
below the subdiagonal, and determinant `P.eval x` (`MatrixABP.eval_eq_det_ikMatrix`). The
Ishai-Kushilevitz randomized encoding blinds `M(x)` on both sides by uniform unit upper-triangular
matrices `L` and `R`:

`ikEncodeWith P x rL rR = unitUpperMatrix rL * P.ikMatrix x * unitUpperMatrix rR`.

Using the closed-form Neumann-series inverse `Cslib.ForMathlib.Matrix.unitUpperInv` for
`-M(x).submatrix Fin.succ Fin.castSucc` over every commutative ring `R`, we establish the exact
block factorization

`leftFactor M * canonicalMatrix k M.det * rightFactor M = M`

with unit upper-triangular `leftFactor M` (nonzero off-diagonal only in row `0`) and
`rightFactor M`. This simultaneously delivers:

1. **Exact correctness and linear-in-row-0 decoding**: `E.det = P.eval x` and
   `linearReconstruct E = E 0 ⬝ᵥ schurWeight E = P.eval x`, where `schurWeight E` depends only on
   rows `1 .. k` of `E` and satisfies the division-free back-substitution recurrence
   `schurWeight_recurrence`.
2. **Exact perfect simulation (0 statistical distance)**: over any finite commutative ring `R`
   (including `ZMod p` for every positive modulus `p`), `ikEncodeDist P x = ikSimDist k (P.eval x)`,
   and likewise for the compact row-0 left-factor variant `ikRow0EncodeDist`.
3. **Public-`x` linear-in-`(y, rL)` encoding**: when `x` is public and `y` is private (as in
   partially hiding functional encryption), `ikPublicXEncode P x y rL` has weighted degree `<= 1`
   in `x` (`degreeX_ikPublicXPoly_le_one`), weighted degree `<= 1` in `(y, rL)`
   (`degreeYR_ikPublicXPoly_le_one`), and total degree `<= 2` (`totalDegree_ikPublicXPoly_le_two`),
   decodes linearly via `schurWeight (P.ikMatrix x)` to `y * P.eval x`, and simulates with 0
   statistical distance from `(P, x, y * P.eval x)`.
4. **Degree-3 formal polynomial representation**: every entry of `ikEncPolyMatrix P` has weighted
   degree `<= 1` in `x`, `<= 1` in `rL`, `<= 1` in `rR`, `<= 2` in `(rL, rR)`, and total degree
   `<= 3` (`MvPolynomial.weightedTotalDegree`).

For the existing `ZMod 2` Connected Matrix Determinant (`CMD`) Hessenberg randomization
specialization used in Boolean hardness amplification, see
`CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/ApproxSum/DetRandomization.lean`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ABP.IsIKHessenberg`, `canonicalMatrix`, `schurWeight`,
  `linearReconstruct`, `leftFactor`, `rightFactor`: IK Hessenberg normal form and Schur decoder.
* `Cslib.Circuits.Arithmetic.ABP.ikEncodeWith`, `ikEncodeDist`, `ikSimDist`,
  `ikRow0EncodeDist`, `ikRow0SimDist`: full and row-0 IK randomized encodings and simulators.
* `Cslib.Circuits.Arithmetic.ABP.ikPublicXEncode`, `ikPublicXSim`, `ikPublicXEncodeDist`,
  `ikPublicXSimDist`: public-`x`, degree-2 linear-in-`(y, rL)` encoding and simulator.
* `Cslib.Circuits.Arithmetic.ABP.ikEncPolyMatrix`, `ikPublicXPoly`: formal polynomial encodings.

## Main results

* `Cslib.Circuits.Arithmetic.ABP.schurWeight_recurrence`,
  `Cslib.Circuits.Arithmetic.ABP.linearReconstruct_eq_det`: back-substitution recurrence and Schur
  linear reconstruction equal to determinant for every IK Hessenberg matrix.
* `Cslib.Circuits.Arithmetic.ABP.factorization_eq`: exact unit upper-triangular block
  factorization into `canonicalMatrix k M.det`.
* `Cslib.Circuits.Arithmetic.ABP.ikEncodeDist_eq_ikSimDist`,
  `Cslib.Circuits.Arithmetic.ABP.ikRow0EncodeDist_eq_ikRow0SimDist`,
  `Cslib.Circuits.Arithmetic.ABP.ikPublicXEncodeDist_eq_ikPublicXSimDist`: exact 0-distance
  simulation over every finite commutative ring.
* `Cslib.Circuits.Arithmetic.ABP.weightedTotalDegree_ikEncPolyMatrix_le`,
  `Cslib.Circuits.Arithmetic.ABP.totalDegree_ikEncPolyMatrix_le_three`,
  `Cslib.Circuits.Arithmetic.ABP.degreeX_ikEncPolyMatrix_le_one`,
  `Cslib.Circuits.Arithmetic.ABP.degreeRand_ikEncPolyMatrix_le_two`,
  `Cslib.Circuits.Arithmetic.ABP.weightedTotalDegree_ikPublicXPoly_le`,
  `Cslib.Circuits.Arithmetic.ABP.degreeX_ikPublicXPoly_le_one`,
  `Cslib.Circuits.Arithmetic.ABP.degreeYR_ikPublicXPoly_le_one`,
  `Cslib.Circuits.Arithmetic.ABP.totalDegree_ikPublicXPoly_le_two`: exact weighted and total degree
  bounds.

## References

* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*][IshaiKushilevitz2002], ICALP 2002 (and FOCS 2000 *Randomizing Polynomials*).
* Reuses `Cslib.ForMathlib.Matrix.IsUnitUpperTriangular` / `unitUpperInv`
  (`CslibFrontier/Foundations/LinearAlgebra/Matrix/UnitUpperTriangular.lean`),
  `Matrix.IsStrictUpperTriangular` (Christian Reitwiessner), and `relabel_uniform`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.ABP

open Cslib Cslib.Circuits.Arithmetic.Hierarchy Cslib.ForMathlib.Matrix
  Cslib.ForMathlib.MvPolynomial Cslib.Probability MvPolynomial
open scoped BigOperators Matrix

universe u

/-! ### IK upper-Hessenberg matrices, Schur linear decoding, and exact block factorization -/

section Hessenberg

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- A `(k + 1) x (k + 1)` matrix `M` has the Ishai-Kushilevitz upper-Hessenberg shape when its
lower-left `k x k` submatrix is the negation of a unit upper-triangular matrix (`-1` on the
subdiagonal `(i.succ, i.castSucc)` and `0` strictly below). -/
@[expose] def IsIKHessenberg (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) : Prop :=
  IsUnitUpperTriangular (-M.submatrix Fin.succ Fin.castSucc)

/-- Every `MatrixABP` evaluates to an IK upper-Hessenberg matrix. -/
theorem isIKHessenberg_ikMatrix (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    IsIKHessenberg (P.ikMatrix x) := fun i j hij => by
  by_cases heq : i = j
  · subst heq
    have hsub : i.succ.castSucc = i.castSucc.succ := by
      ext
      simp
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.submatrix_apply, Matrix.one_apply_eq,
      P.ikMatrix_apply_subdiag x hsub, neg_neg, sub_self]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
    have hbelow : j.castSucc.succ < i.succ.castSucc := by
      change j.val + 1 < i.val + 1
      exact Nat.succ_lt_succ hji
    simp [P.ikMatrix_apply_below_subdiag x hbelow, heq]

/-- Two-sided multiplication by unit upper-triangular matrices preserves `IsIKHessenberg`. -/
theorem isIKHessenberg_mul_left_right {L M R' : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (hL : IsUnitUpperTriangular L) (hM : IsIKHessenberg M) (hR : IsUnitUpperTriangular R') :
    IsIKHessenberg (L * M * R') := by
  have hLM : (L * M).submatrix Fin.succ Fin.castSucc =
      L.submatrix Fin.succ Fin.succ * M.submatrix Fin.succ Fin.castSucc := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      hL.apply_of_lt (Fin.succ_pos i), zero_mul, zero_add, Matrix.mul_apply]
    rfl
  have hLMR : (L * M * R').submatrix Fin.succ Fin.castSucc =
      (L * M).submatrix Fin.succ Fin.castSucc * R'.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
      hR.apply_of_lt (Fin.castSucc_lt_last j), mul_zero, add_zero, Matrix.mul_apply]
    rfl
  have hLsub : IsUnitUpperTriangular (L.submatrix Fin.succ Fin.succ) := fun i j hij => by
    have h := hL (show ¬ i.succ < j.succ from fun hlt => hij (Fin.succ_lt_succ_iff.mp hlt))
    simpa [Matrix.one_apply] using h
  have hRsub : IsUnitUpperTriangular (R'.submatrix Fin.castSucc Fin.castSucc) := fun i j hij => by
    have h := hR (show ¬ i.castSucc < j.castSucc from
      fun hlt => hij (Fin.castSucc_lt_castSucc_iff.mp hlt))
    simpa [Matrix.one_apply] using h
  unfold IsIKHessenberg
  rw [hLMR, hLM]
  have hneg : -(L.submatrix Fin.succ Fin.succ * M.submatrix Fin.succ Fin.castSucc *
      R'.submatrix Fin.castSucc Fin.castSucc) =
      L.submatrix Fin.succ Fin.succ * (-M.submatrix Fin.succ Fin.castSucc) *
      R'.submatrix Fin.castSucc Fin.castSucc := by
    simp
  rw [hneg]
  exact (hLsub.mul hM).mul hRsub

/-- Canonical `(k + 1) x (k + 1)` IK Hessenberg normal-form matrix for scalar `s`: entry
`(0, Fin.last k) = s`, subdiagonal `(i.succ, i.castSucc) = -1`, and all other entries `0`. -/
@[expose] def canonicalMatrix (k : ℕ) (s : R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  fun i j =>
    if i = 0 ∧ j = Fin.last k then s
    else if i.val = j.val + 1 then -1
    else 0

theorem isIKHessenberg_canonicalMatrix (k : ℕ) (s : R) :
    IsIKHessenberg (canonicalMatrix k s) := fun i j _ => by
  by_cases heq : i = j
  · subst heq
    simp [canonicalMatrix]
  · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
    simp [canonicalMatrix, heq, hval]

/-- The canonical matrix `canonicalMatrix k s` has determinant `s` for every `k` and ring `R`. -/
@[simp, scoped grind =] theorem det_canonicalMatrix (k : ℕ) (s : R) :
    (canonicalMatrix k s).det = s := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
  · have hsub : (canonicalMatrix k s).submatrix Fin.succ (Fin.last k).succAbove =
        -(1 : Matrix (Fin k) (Fin k) R) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, canonicalMatrix,
        Fin.succ_ne_zero, false_and, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
        Nat.succ.injEq, Matrix.neg_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hval]
    rw [hsub, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
    have h0 : canonicalMatrix k s 0 (Fin.last k) = s := by simp [canonicalMatrix]
    rw [h0, Fin.val_last, mul_assoc, mul_comm s, ← mul_assoc, ← mul_pow]
    simp
  · intro j _ hj
    simp [canonicalMatrix, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Schur-complement linear reconstruction vector `w : Fin (k + 1) → R` determined solely by
rows `1 .. k` of `E`, with `w (Fin.last k) = 1`. -/
@[expose] def schurWeight (E : Matrix (Fin (k + 1)) (Fin (k + 1)) R) : Fin (k + 1) → R :=
  Fin.snoc (unitUpperInv (-E.submatrix Fin.succ Fin.castSucc) *ᵥ fun i => E i.succ (Fin.last k)) 1

/-- Linear-in-row-0 reconstruction of `E.det` from an IK Hessenberg matrix `E`. -/
@[expose] def linearReconstruct (E : Matrix (Fin (k + 1)) (Fin (k + 1)) R) : R :=
  E 0 ⬝ᵥ schurWeight E

/-- Rows `1 .. k` of an IK Hessenberg matrix `E` are orthogonal to `schurWeight E`. -/
@[simp] theorem dotProduct_schurWeight_succ
    {E : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hE : IsIKHessenberg E) (i : Fin k) :
    E i.succ ⬝ᵥ schurWeight E = 0 := by
  set U : Matrix (Fin k) (Fin k) R := -E.submatrix Fin.succ Fin.castSucc
  set v : Fin k → R := fun t => E t.succ (Fin.last k)
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [schurWeight, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  have hU : (U *ᵥ (unitUpperInv U *ᵥ v)) i = v i := by
    rw [Matrix.mulVec_mulVec, mul_unitUpperInv hE, Matrix.one_mulVec]
  have hsum : ∑ j : Fin k, E i.succ j.castSucc * (unitUpperInv U *ᵥ v) j =
      -(U *ᵥ (unitUpperInv U *ᵥ v)) i := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [U]
  rw [hsum, hU]
  exact neg_add_cancel (v i)

/-- **Division-free, subtraction-free back-substitution recurrence** for `schurWeight E`: for every
IK Hessenberg matrix `E` over a commutative ring `R`, entry `i` equals
`∑_{j > i} E_{i+1, j} * w_j`. -/
theorem schurWeight_recurrence {E : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (hE : IsIKHessenberg E) (i : Fin k) :
    schurWeight E i.castSucc =
      ∑ t : Fin (k - i.val), E i.succ ⟨i.val + 1 + t.val, by omega⟩ *
        schurWeight E ⟨i.val + 1 + t.val, by omega⟩ := by
  have hdot := dotProduct_schurWeight_succ hE i
  rw [dotProduct] at hdot
  let e : Fin (i.val + 1) ⊕ Fin (k - i.val) ≃ Fin (k + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.sum_comp, Fintype.sum_sum_type] at hdot
  have hleft : ∑ a : Fin (i.val + 1), E i.succ (e (Sum.inl a)) * schurWeight E (e (Sum.inl a)) =
      -schurWeight E i.castSucc := by
    rw [Finset.sum_eq_single (Fin.last i.val)]
    · have he : e (Sum.inl (Fin.last i.val)) = i.castSucc := by
        ext
        simp [e, finSumFinEquiv]
      have hdiag : E i.succ i.castSucc = -1 := by
        simpa [Matrix.submatrix_apply] using neg_eq_iff_eq_neg.mp (hE.apply_diag i)
      rw [he, hdiag, neg_one_mul]
    · intro a _ ha
      have hlt : a.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt)
        (fun h => ha (Fin.ext (by simpa using h)))
      have he : e (Sum.inl a) = (⟨a.val, by omega⟩ : Fin k).castSucc := by
        ext
        simp [e, finSumFinEquiv]
      have hzero : E i.succ (⟨a.val, by omega⟩ : Fin k).castSucc = 0 :=
        neg_eq_zero.mp (hE.apply_of_lt (i := i) (j := ⟨a.val, by omega⟩) hlt)
      rw [he, hzero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hright : ∀ t : Fin (k - i.val), e (Sum.inr t) = ⟨i.val + 1 + t.val, by omega⟩ := fun t => by
    ext
    simp [e, finSumFinEquiv]
  simp only [hleft, hright] at hdot
  exact neg_add_eq_zero.mp hdot

/-- **Exact linear-in-row-0 decoding**: for every IK Hessenberg matrix `E` over any commutative
ring `R`, `E 0 ⬝ᵥ schurWeight E = E.det`. -/
theorem linearReconstruct_eq_det {E : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (hE : IsIKHessenberg E) : linearReconstruct E = E.det := by
  set U : Matrix (Fin k) (Fin k) R := -E.submatrix Fin.succ Fin.castSucc
  set w0 : Fin k → R := unitUpperInv U *ᵥ fun i => E i.succ (Fin.last k)
  let Relim : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j => if i = j then 1 else if j = Fin.last k then Fin.lastCases 0 w0 i else 0
  have hRelim : IsUnitUpperTriangular Relim := fun i j hij => by
    by_cases heq : i = j
    · subst heq
      simp [Relim]
    · have hj : j ≠ Fin.last k := fun h => by
        subst h
        exact hij (lt_of_le_of_ne (Fin.le_last i) heq)
      simp [Relim, heq, hj]
  have hlast : ∀ r : Fin (k + 1), (E * Relim) r (Fin.last k) = E r ⬝ᵥ schurWeight E := fun r => by
    rw [Matrix.mul_apply, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Relim, Matrix.of_apply, schurWeight, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.castSucc_ne_last, ↓reduceIte, Fin.lastCases_castSucc]
    rfl
  have hcast : ∀ (r : Fin (k + 1)) (j : Fin k), (E * Relim) r j.castSucc = E r j.castSucc :=
    fun r j => by
      rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
      · simp [Relim]
      · intro t _ ht
        simp [Relim, ht, Fin.castSucc_ne_last]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hdet : (E * Relim).det = linearReconstruct E := by
    rw [Matrix.det_succ_column (E * Relim) (Fin.last k), Finset.sum_eq_single 0]
    · have hsub :
          (E * Relim).submatrix (0 : Fin (k + 1)).succAbove (Fin.last k).succAbove = -U := by
        ext i j
        simp [U, Fin.succAbove_zero, Fin.succAbove_last, hcast]
      rw [hsub, Matrix.det_neg, hE.det, mul_one, Fintype.card_fin, hlast 0,
        Fin.val_zero, zero_add, Fin.val_last]
      change (-1 : R) ^ k * linearReconstruct E * (-1 : R) ^ k = linearReconstruct E
      rw [mul_assoc, mul_comm (linearReconstruct E), ← mul_assoc, ← mul_pow]
      simp
    · intro i _ hi
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      rw [hlast i'.succ, dotProduct_schurWeight_succ hE i']
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← hdet, Matrix.det_mul, hRelim.det, mul_one]

/-- Left row-0 unit upper-triangular factor `L_M` in `L_M * canonicalMatrix k M.det * R_M = M`. -/
@[expose] def leftFactor (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  row0UnitUpper (-(fun j : Fin k => M 0 j.castSucc) ᵥ*
    unitUpperInv (-M.submatrix Fin.succ Fin.castSucc))

/-- Right unit upper-triangular factor `R_M` in `L_M * canonicalMatrix k M.det * R_M = M`. -/
@[expose] def rightFactor (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  fun i j =>
    Fin.lastCases
      (if j = Fin.last k then 1 else 0)
      (fun i' => Fin.lastCases (-M i'.succ (Fin.last k)) (fun j' => -M i'.succ j'.castSucc) j)
      i

theorem isUnitUpperTriangular_leftFactor (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    IsUnitUpperTriangular (leftFactor M) :=
  isUnitUpperTriangular_row0UnitUpper _

theorem isUnitUpperTriangular_rightFactor {M : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (hM : IsIKHessenberg M) : IsUnitUpperTriangular (rightFactor M) := by
  intro i j
  refine Fin.lastCases (fun _ => ?_) (fun i' => ?_) i
  · by_cases hj : j = Fin.last k
    · subst hj
      simp [rightFactor]
    · simp [rightFactor, hj, Ne.symm hj]
  · refine Fin.lastCases (fun hij => absurd (Fin.castSucc_lt_last i') hij) (fun j' hij => ?_) j
    have hij' : ¬ i' < j' := fun h => hij (Fin.castSucc_lt_castSucc_iff.mpr h)
    have h := hM hij'
    simpa [rightFactor, Matrix.one_apply] using h

private theorem canonicalMatrix_mul_rightFactor (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    (canonicalMatrix k M.det * rightFactor M) 0 =
      (fun j => if j = Fin.last k then M.det else 0) ∧
    ∀ i : Fin k, (canonicalMatrix k M.det * rightFactor M) i.succ = M i.succ := by
  constructor
  · funext j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
    · simp [canonicalMatrix, rightFactor]
    · intro t _ ht
      simp [canonicalMatrix, ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i
    funext j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
    · refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [canonicalMatrix, rightFactor]
    · intro t _ ht
      have hval : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp [canonicalMatrix, hval]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Exact Ishai-Kushilevitz block factorization**: every IK Hessenberg matrix `M` over any
commutative ring `R` factors as `leftFactor M * canonicalMatrix k M.det * rightFactor M = M`. -/
theorem factorization_eq {M : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hM : IsIKHessenberg M) :
    leftFactor M * canonicalMatrix k M.det * rightFactor M = M := by
  let U : Matrix (Fin k) (Fin k) R := -M.submatrix Fin.succ Fin.castSucc
  let u : Fin k → R := fun j => M 0 j.castSucc
  let v : Fin k → R := fun i => M i.succ (Fin.last k)
  let c : Fin k → R := -(u ᵥ* unitUpperInv U)
  obtain ⟨hCR0, hCRs⟩ := canonicalMatrix_mul_rightFactor M
  rw [Matrix.mul_assoc]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [leftFactor, row0UnitUpper_mul_apply_zero, hCR0]
    have hceq : (-(fun j : Fin k => M 0 j.castSucc)) ᵥ* unitUpperInv U = c :=
      Matrix.neg_vecMul u (unitUpperInv U)
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [↓reduceIte, hCRs]
      have hdet : M.det = u ⬝ᵥ (unitUpperInv U *ᵥ v) + M 0 (Fin.last k) := by
        rw [← linearReconstruct_eq_det hM, linearReconstruct, dotProduct, Fin.sum_univ_castSucc]
        simp [schurWeight, u, U, v, dotProduct]
      have hdot : ∑ t : Fin k, c t * M t.succ (Fin.last k) = -(u ⬝ᵥ (unitUpperInv U *ᵥ v)) := by
        change c ⬝ᵥ v = -(u ⬝ᵥ (unitUpperInv U *ᵥ v))
        rw [show c = -(u ᵥ* unitUpperInv U) from rfl, neg_dotProduct, Matrix.dotProduct_mulVec]
      change M.det + ∑ t : Fin k,
          ((-(fun j : Fin k => M 0 j.castSucc) ᵥ* unitUpperInv U) t) * M t.succ (Fin.last k) =
        M 0 (Fin.last k)
      rw [hceq, hdet, hdot]
      ring
    · simp only [Fin.castSucc_ne_last, ↓reduceIte, zero_add, hCRs]
      change ∑ t : Fin k,
          ((-(fun j : Fin k => M 0 j.castSucc) ᵥ* unitUpperInv U) t) * M t.succ j'.castSucc =
        M 0 j'.castSucc
      rw [hceq]
      have hsum : ∑ t : Fin k, c t * M t.succ j'.castSucc = -(c ᵥ* U) j' := by
        rw [Matrix.vecMul, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [U]
      rw [hsum, show c = -(u ᵥ* unitUpperInv U) from rfl, Matrix.neg_vecMul, Pi.neg_apply, neg_neg,
        Matrix.vecMul_vecMul, unitUpperInv_mul hM, Matrix.vecMul_one]
  · rw [leftFactor, row0UnitUpper_mul_apply_succ, hCRs]

end Hessenberg

/-! ### IK00/IK02 randomized encodings, perfect simulation, and public-`x` PHFE specialization -/

section Distributions

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- Deterministic Ishai-Kushilevitz randomized encoding with explicit left and right unit
upper-triangular randomness `rL, rR : StrictUpperIdx (k + 1) → R`. -/
@[expose] def ikEncodeWith (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL rR : StrictUpperIdx (k + 1) → R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  unitUpperMatrix rL * P.ikMatrix x * unitUpperMatrix rR

@[simp, scoped grind =] theorem det_ikEncodeWith (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL rR : StrictUpperIdx (k + 1) → R) :
    (ikEncodeWith P x rL rR).det = P.eval x := by
  simp [ikEncodeWith, Matrix.det_mul, P.eval_eq_det_ikMatrix x]

theorem isIKHessenberg_ikEncodeWith (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL rR : StrictUpperIdx (k + 1) → R) :
    IsIKHessenberg (ikEncodeWith P x rL rR) :=
  isIKHessenberg_mul_left_right (isUnitUpperTriangular_unitUpperMatrix rL)
    (isIKHessenberg_ikMatrix P x) (isUnitUpperTriangular_unitUpperMatrix rR)

@[simp, scoped grind =] theorem linearReconstruct_ikEncodeWith (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (rL rR : StrictUpperIdx (k + 1) → R) :
    linearReconstruct (ikEncodeWith P x rL rR) = P.eval x := by
  rw [linearReconstruct_eq_det (isIKHessenberg_ikEncodeWith P x rL rR), det_ikEncodeWith]

/-- Exact Ishai-Kushilevitz randomized encoding distribution over a finite commutative ring `R`. -/
@[expose] noncomputable def ikEncodeDist [Fintype R] (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    PMF (Matrix (Fin (k + 1)) (Fin (k + 1)) R) :=
  (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).bind fun rL =>
    (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).map fun rR =>
      ikEncodeWith P x rL rR

/-- Exact Ishai-Kushilevitz simulator distribution depending only on dimension `k` and output
scalar `s = P.eval x`. -/
@[expose] noncomputable def ikSimDist [Fintype R] (k : ℕ) (s : R) :
    PMF (Matrix (Fin (k + 1)) (Fin (k + 1)) R) :=
  (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).bind fun rL =>
    (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).map fun rR =>
      unitUpperMatrix rL * canonicalMatrix k s * unitUpperMatrix rR

/-- **Exact determinant decoding correctness** on the IK encoding distribution. -/
theorem map_det_ikEncodeDist [Fintype R] (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    (ikEncodeDist P x).map Matrix.det = PMF.pure (P.eval x) := by
  simp [ikEncodeDist, Function.comp_def, PMF.map, PMF.bind_const]

/-- **Exact linear-in-row-0 decoding correctness** on the IK encoding distribution. -/
theorem map_linearReconstruct_ikEncodeDist [Fintype R] (P : MatrixABP R n (k + 1))
    (x : Fin n → R) :
    (ikEncodeDist P x).map linearReconstruct = PMF.pure (P.eval x) := by
  simp [ikEncodeDist, Function.comp_def, PMF.map, PMF.bind_const]

/-- **Perfect privacy (exact 0-distance simulation)** of the Ishai-Kushilevitz randomized
encoding over every finite commutative ring `R` (including `ZMod p` for every `p >= 1`). -/
theorem ikEncodeDist_eq_ikSimDist [Fintype R] (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    ikEncodeDist P x = ikSimDist k (P.eval x) := by
  let M := P.ikMatrix x
  have hM : IsIKHessenberg M := isIKHessenberg_ikMatrix P x
  let e := (unitUpperMulRightEquiv (leftFactor M) (isUnitUpperTriangular_leftFactor M)).prodCongr
    (unitUpperMulLeftEquiv (rightFactor M) (isUnitUpperTriangular_rightFactor hM))
  unfold ikEncodeDist ikSimDist
  relabel_uniform e with r
  rcases r with ⟨rL, rR⟩
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply, ikEncodeWith,
    unitUpperMatrix_unitUpperMulRightEquiv, unitUpperMatrix_unitUpperMulLeftEquiv,
    P.eval_eq_det_ikMatrix x]
  calc
    unitUpperMatrix rL * M * unitUpperMatrix rR
      = unitUpperMatrix rL * (leftFactor M * canonicalMatrix k M.det * rightFactor M) *
          unitUpperMatrix rR := by rw [factorization_eq hM]
    _ = (unitUpperMatrix rL * leftFactor M) * canonicalMatrix k M.det *
          (rightFactor M * unitUpperMatrix rR) := by simp [Matrix.mul_assoc]

/-- Compact row-0 IK encoding using only `k` left-randomness scalars `rL : Fin k → R` alongside
`rR : StrictUpperIdx (k + 1) → R`. -/
@[expose] def ikRow0EncodeWith (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL : Fin k → R) (rR : StrictUpperIdx (k + 1) → R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  row0UnitUpper rL * P.ikMatrix x * unitUpperMatrix rR

@[simp, scoped grind =] theorem det_ikRow0EncodeWith (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL : Fin k → R) (rR : StrictUpperIdx (k + 1) → R) :
    (ikRow0EncodeWith P x rL rR).det = P.eval x := by
  simp [ikRow0EncodeWith, Matrix.det_mul, P.eval_eq_det_ikMatrix x]

@[simp, scoped grind =] theorem linearReconstruct_ikRow0EncodeWith (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (rL : Fin k → R) (rR : StrictUpperIdx (k + 1) → R) :
    linearReconstruct (ikRow0EncodeWith P x rL rR) = P.eval x := by
  have hH : IsIKHessenberg (ikRow0EncodeWith P x rL rR) :=
    isIKHessenberg_mul_left_right (isUnitUpperTriangular_row0UnitUpper rL)
      (isIKHessenberg_ikMatrix P x) (isUnitUpperTriangular_unitUpperMatrix rR)
  rw [linearReconstruct_eq_det hH, det_ikRow0EncodeWith]

/-- Row-0 IK randomized encoding distribution over a finite commutative ring `R`. -/
@[expose] noncomputable def ikRow0EncodeDist [Fintype R] (P : MatrixABP R n (k + 1))
    (x : Fin n → R) : PMF (Matrix (Fin (k + 1)) (Fin (k + 1)) R) :=
  (PMF.uniformOfFintype (Fin k → R)).bind fun rL =>
    (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).map fun rR =>
      ikRow0EncodeWith P x rL rR

/-- Row-0 IK simulator distribution depending only on `k` and `s = P.eval x`. -/
@[expose] noncomputable def ikRow0SimDist [Fintype R] (k : ℕ) (s : R) :
    PMF (Matrix (Fin (k + 1)) (Fin (k + 1)) R) :=
  (PMF.uniformOfFintype (Fin k → R)).bind fun rL =>
    (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → R)).map fun rR =>
      row0UnitUpper rL * canonicalMatrix k s * unitUpperMatrix rR

/-- **Perfect privacy** of the compact row-0 IK randomized encoding over every finite commutative
ring `R`. -/
theorem ikRow0EncodeDist_eq_ikRow0SimDist [Fintype R] (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    ikRow0EncodeDist P x = ikRow0SimDist k (P.eval x) := by
  let M := P.ikMatrix x
  have hM : IsIKHessenberg M := isIKHessenberg_ikMatrix P x
  let c : Fin k → R := -(fun j : Fin k => M 0 j.castSucc) ᵥ*
    unitUpperInv (-M.submatrix Fin.succ Fin.castSucc)
  let e := (Equiv.addRight c).prodCongr
    (unitUpperMulLeftEquiv (rightFactor M) (isUnitUpperTriangular_rightFactor hM))
  unfold ikRow0EncodeDist ikRow0SimDist
  relabel_uniform e with r
  rcases r with ⟨rL, rR⟩
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight, ikRow0EncodeWith,
    unitUpperMatrix_unitUpperMulLeftEquiv, P.eval_eq_det_ikMatrix x]
  rw [← row0UnitUpper_mul]
  change row0UnitUpper rL * M * unitUpperMatrix rR =
    row0UnitUpper rL * leftFactor M * canonicalMatrix k M.det *
      (rightFactor M * unitUpperMatrix rR)
  calc
    row0UnitUpper rL * M * unitUpperMatrix rR
      = row0UnitUpper rL * (leftFactor M * canonicalMatrix k M.det * rightFactor M) *
          unitUpperMatrix rR := by rw [factorization_eq hM]
    _ = row0UnitUpper rL * leftFactor M * canonicalMatrix k M.det *
          (rightFactor M * unitUpperMatrix rR) := by simp [Matrix.mul_assoc]

/-- **Public-`x` linear-in-`(y, rL)` IK encoding** (tailored to partially hiding functional
encryption): encodes `(y, x)` as the single row vector
`y • (P.ikMatrix x 0) + ∑ t, rL t • (P.ikMatrix x t.succ)` in `Fin (k + 1) → R`.
It is affine in `x` and linear in `(y, rL)` (total degree `<= 2`). -/
@[expose] def ikPublicXEncode (P : MatrixABP R n (k + 1)) (x : Fin n → R) (y : R)
    (rL : Fin k → R) : Fin (k + 1) → R :=
  fun j => y * P.ikMatrix x 0 j + ∑ t : Fin k, rL t * P.ikMatrix x t.succ j

/-- **Exact linear decoding** of `ikPublicXEncode` using only `schurWeight (P.ikMatrix x)`. -/
@[simp, scoped grind =] theorem ikPublicXEncode_dot_schurWeight (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (y : R) (rL : Fin k → R) :
    ikPublicXEncode P x y rL ⬝ᵥ schurWeight (P.ikMatrix x) = y * P.eval x := by
  have hM := isIKHessenberg_ikMatrix P x
  simp only [ikPublicXEncode, dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hzero : ∑ t : Fin k, ∑ j : Fin (k + 1),
      rL t * (P.ikMatrix x t.succ j * schurWeight (P.ikMatrix x) j) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [← Finset.mul_sum]
      change rL t * (P.ikMatrix x t.succ ⬝ᵥ schurWeight (P.ikMatrix x)) = 0
      rw [dotProduct_schurWeight_succ hM t, mul_zero]
  rw [hzero, add_zero]
  change y * linearReconstruct (P.ikMatrix x) = y * P.eval x
  rw [linearReconstruct_eq_det hM, P.eval_eq_det_ikMatrix x]

/-- Simulator map for `ikPublicXEncode`, taking only public `(P, x)`, target value `out`, and
uniform vector `z : Fin k → R`. -/
@[expose] def ikPublicXSim (P : MatrixABP R n (k + 1)) (x : Fin n → R) (out : R)
    (z : Fin k → R) : Fin (k + 1) → R :=
  Fin.snoc z (out - ∑ j : Fin k, z j * schurWeight (P.ikMatrix x) j.castSucc)

/-- Distribution of `ikPublicXEncode P x y` for uniform `rL : Fin k → R`. -/
@[expose] noncomputable def ikPublicXEncodeDist [Fintype R] (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (y : R) : PMF (Fin (k + 1) → R) :=
  (PMF.uniformOfFintype (Fin k → R)).map (ikPublicXEncode P x y)

/-- Simulator distribution of `ikPublicXSim P x out` for uniform `z : Fin k → R`. -/
@[expose] noncomputable def ikPublicXSimDist [Fintype R] (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (out : R) : PMF (Fin (k + 1) → R) :=
  (PMF.uniformOfFintype (Fin k → R)).map (ikPublicXSim P x out)

/-- **Perfect privacy** of the public-`x` linear-in-`(y, rL)` IK encoding over every finite
commutative ring `R`: its distribution depends only on `(P, x, y * P.eval x)`. -/
theorem ikPublicXEncodeDist_eq_ikPublicXSimDist [Fintype R] (P : MatrixABP R n (k + 1))
    (x : Fin n → R) (y : R) :
    ikPublicXEncodeDist P x y = ikPublicXSimDist P x (y * P.eval x) := by
  let M := P.ikMatrix x
  let U : Matrix (Fin k) (Fin k) R := -M.submatrix Fin.succ Fin.castSucc
  have hU : IsUnitUpperTriangular U := isIKHessenberg_ikMatrix P x
  let u : Fin k → R := fun j => y * M 0 j.castSucc
  let e : (Fin k → R) ≃ (Fin k → R) :=
    { toFun := fun rL => u - rL ᵥ* U
      invFun := fun z => (u - z) ᵥ* unitUpperInv U
      left_inv := fun rL => by
        dsimp only
        rw [sub_sub_cancel, Matrix.vecMul_vecMul, mul_unitUpperInv hU, Matrix.vecMul_one]
      right_inv := fun z => by
        dsimp only
        rw [Matrix.vecMul_vecMul, unitUpperInv_mul hU, Matrix.vecMul_one, sub_sub_cancel] }
  unfold ikPublicXEncodeDist ikPublicXSimDist
  relabel_uniform e with rL
  have hcast : ∀ j : Fin k, ikPublicXEncode P x y rL j.castSucc = e rL j := fun j => by
    change y * M 0 j.castSucc + ∑ t : Fin k, rL t * M t.succ j.castSucc = u j - (rL ᵥ* U) j
    rw [sub_eq_add_neg]
    congr 1
    rw [Matrix.vecMul, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [U]
  have hdot := ikPublicXEncode_dot_schurWeight P x y rL
  rw [dotProduct, Fin.sum_univ_castSucc] at hdot
  have hlastW : schurWeight M (Fin.last k) = 1 := by simp [schurWeight]
  have hlast : ikPublicXEncode P x y rL (Fin.last k) =
      y * P.eval x - ∑ j : Fin k, e rL j * schurWeight M j.castSucc := by
    change ∑ j : Fin k, ikPublicXEncode P x y rL j.castSucc * schurWeight M j.castSucc +
        ikPublicXEncode P x y rL (Fin.last k) * schurWeight M (Fin.last k) = y * P.eval x at hdot
    rw [hlastW, mul_one] at hdot
    have hsum : ∑ j : Fin k, ikPublicXEncode P x y rL j.castSucc * schurWeight M j.castSucc =
        ∑ j : Fin k, e rL j * schurWeight M j.castSucc :=
      Finset.sum_congr rfl fun j _ => by rw [hcast j]
    rw [hsum] at hdot
    exact eq_sub_of_add_eq' hdot
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simpa [ikPublicXSim, M] using hlast
  · simpa [ikPublicXSim] using hcast j'

end Distributions

/-! ### Formal polynomial representation and exact degree bounds -/

section PolynomialDegrees

variable {R : Type u} [CommRing R] {n m k : ℕ}

/-- Combined variable type for the Ishai-Kushilevitz randomized encoding:
`Sum.inl i` is input variable `x_i`, `Sum.inr (Sum.inl p)` is left randomness `rL_p`, and
`Sum.inr (Sum.inr p)` is right randomness `rR_p`. -/
abbrev IKVar (n m : ℕ) : Type := Fin n ⊕ StrictUpperIdx m ⊕ StrictUpperIdx m

/-- Formal multivariate polynomial matrix `L(rL) * M(x) * R(rR)` of the IK randomized encoding. -/
@[expose] noncomputable def ikEncPolyMatrix (P : MatrixABP R n m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (IKVar n m) R) :=
  unitUpperMatrix (fun p => X (Sum.inr (Sum.inl p))) *
    (P.ikPolyMatrix.map (MvPolynomial.rename Sum.inl)) *
    unitUpperMatrix (fun p => X (Sum.inr (Sum.inr p)))

/-- Evaluating `ikEncPolyMatrix P` at `(x, rL, rR)` recovers `ikEncodeWith P x rL rR`. -/
@[simp, scoped grind =] theorem eval_ikEncPolyMatrix (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (rL rR : StrictUpperIdx (k + 1) → R) :
    (ikEncPolyMatrix P).map (MvPolynomial.eval (Sum.elim x (Sum.elim rL rR))) =
      ikEncodeWith P x rL rR := by
  let ev := MvPolynomial.eval (Sum.elim x (Sum.elim rL rR))
  have hL : (unitUpperMatrix (R := MvPolynomial (IKVar n (k + 1)) R)
      (fun p => X (Sum.inr (Sum.inl p)))).map ev = unitUpperMatrix rL := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [ev, hij]
    · simp [ev]
    · simp [ev, hji]
  have hR : (unitUpperMatrix (R := MvPolynomial (IKVar n (k + 1)) R)
      (fun p => X (Sum.inr (Sum.inr p)))).map ev = unitUpperMatrix rR := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [ev, hij]
    · simp [ev]
    · simp [ev, hji]
  have hM : (P.ikPolyMatrix.map (MvPolynomial.rename Sum.inl)).map ev = P.ikMatrix x := by
    ext i j
    have h := congrFun (congrFun (P.map_eval_ikPolyMatrix x) i) j
    simpa [ev, MvPolynomial.eval_rename, Function.comp_def] using h
  rw [ikEncPolyMatrix, Matrix.map_mul, Matrix.map_mul, hL, hM, hR, ikEncodeWith]

private theorem weightedTotalDegree_unitUpperMatrix_X_le {σ : Type*} (w : σ → ℕ)
    (f : StrictUpperIdx m → σ) {b : ℕ} (hf : ∀ p, w (f p) ≤ b) (i j : Fin m) :
    (unitUpperMatrix (R := MvPolynomial σ R) (fun p => X (f p)) i j).weightedTotalDegree w ≤ b := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [hij] using weightedTotalDegree_X_le (R := R) w (f ⟨i, j, hij⟩) (hf ⟨i, j, hij⟩)
  · simpa using le_of_eq_of_le (weightedTotalDegree_C (R := R) w (1 : R)) (Nat.zero_le b)
  · simp [hji, MvPolynomial.weightedTotalDegree_zero]

private theorem weightedTotalDegree_rename_ikPolyMatrix_le {σ : Type*} (P : MatrixABP R n m)
    (e : Fin n → σ) (he : Function.Injective e) (w : σ → ℕ) {bx : ℕ}
    (hx : ∀ v, w (e v) ≤ bx) (i j : Fin m) :
    (MvPolynomial.rename e (P.ikPolyMatrix i j)).weightedTotalDegree w ≤ bx := by
  rw [MvPolynomial.weightedTotalDegree_rename_of_injective he]
  calc
    (P.ikPolyMatrix i j).weightedTotalDegree (w ∘ e)
      ≤ (P.ikPolyMatrix i j).totalDegree * bx :=
        weightedTotalDegree_le_totalDegree_mul (w ∘ e) hx (P.ikPolyMatrix i j)
    _ ≤ 1 * bx := Nat.mul_le_mul_right bx (P.totalDegree_ikPolyMatrix_le_one i j)
    _ = bx := one_mul bx

/-- General weighted total-degree bound for `ikEncPolyMatrix`: if `w` assigns weight at most
`bx`, `bl`, `br` to input variables `x`, left mask `rL`, and right mask `rR` respectively, then
every entry has `MvPolynomial.weightedTotalDegree` at most `bl + bx + br`. -/
theorem weightedTotalDegree_ikEncPolyMatrix_le (P : MatrixABP R n m) (w : IKVar n m → ℕ)
    {bx bl br : ℕ} (hx : ∀ v, w (Sum.inl v) ≤ bx) (hl : ∀ p, w (Sum.inr (Sum.inl p)) ≤ bl)
    (hr : ∀ p, w (Sum.inr (Sum.inr p)) ≤ br) (i j : Fin m) :
    (ikEncPolyMatrix P i j).weightedTotalDegree w ≤ bl + bx + br := by
  rw [ikEncPolyMatrix, Matrix.mul_apply]
  refine weightedTotalDegree_sum_le w fun b _ => ?_
  refine weightedTotalDegree_mul_le w ?_
    (weightedTotalDegree_unitUpperMatrix_X_le (R := R) w (fun p => Sum.inr (Sum.inr p)) hr b j)
  rw [Matrix.mul_apply]
  exact weightedTotalDegree_sum_le w fun a _ =>
    weightedTotalDegree_mul_le w
      (weightedTotalDegree_unitUpperMatrix_X_le (R := R) w (fun p => Sum.inr (Sum.inl p)) hl i a)
      (weightedTotalDegree_rename_ikPolyMatrix_le P Sum.inl Sum.inl_injective w hx a b)

/-- Every entry of `ikEncPolyMatrix P` has weighted degree at most `1` (is affine-linear) in the
input variables `x`. -/
theorem degreeX_ikEncPolyMatrix_le_one (P : MatrixABP R n m) (i j : Fin m) :
    (ikEncPolyMatrix P i j).weightedTotalDegree
      (Sum.elim (fun _ => 1) (fun _ => 0) : IKVar n m → ℕ) ≤ 1 :=
  weightedTotalDegree_ikEncPolyMatrix_le P _ (bx := 1) (bl := 0) (br := 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i j

/-- Every entry of `ikEncPolyMatrix P` has weighted degree at most `1` in the left randomness
`rL`. -/
theorem degreeRandL_ikEncPolyMatrix_le_one (P : MatrixABP R n m) (i j : Fin m) :
    (ikEncPolyMatrix P i j).weightedTotalDegree
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)) : IKVar n m → ℕ) ≤ 1 :=
  weightedTotalDegree_ikEncPolyMatrix_le P _ (bx := 0) (bl := 1) (br := 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i j

/-- Every entry of `ikEncPolyMatrix P` has weighted degree at most `1` in the right randomness
`rR`. -/
theorem degreeRandR_ikEncPolyMatrix_le_one (P : MatrixABP R n m) (i j : Fin m) :
    (ikEncPolyMatrix P i j).weightedTotalDegree
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)) : IKVar n m → ℕ) ≤ 1 :=
  weightedTotalDegree_ikEncPolyMatrix_le P _ (bx := 0) (bl := 0) (br := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i j

/-- Every entry of `ikEncPolyMatrix P` has weighted degree at most `2` jointly in the randomness
`(rL, rR)`. -/
theorem degreeRand_ikEncPolyMatrix_le_two (P : MatrixABP R n m) (i j : Fin m) :
    (ikEncPolyMatrix P i j).weightedTotalDegree
      (Sum.elim (fun _ => 0) (fun _ => 1) : IKVar n m → ℕ) ≤ 2 :=
  weightedTotalDegree_ikEncPolyMatrix_le P _ (bx := 0) (bl := 1) (br := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i j

/-- **Total degree `<= 3`** for every entry of the Ishai-Kushilevitz randomized encoding
polynomial matrix `ikEncPolyMatrix P`. -/
theorem totalDegree_ikEncPolyMatrix_le_three (P : MatrixABP R n m) (i j : Fin m) :
    (ikEncPolyMatrix P i j).totalDegree ≤ 3 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  exact weightedTotalDegree_ikEncPolyMatrix_le P 1 (bx := 1) (bl := 1) (br := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i j

scoped grind_pattern totalDegree_ikEncPolyMatrix_le_three => ikEncPolyMatrix P i j

/-- Combined variable type for the public-`x` linear-in-`(y, rL)` IK encoding:
`Sum.inl i` is `x_i`, `Sum.inr none` is `y`, `Sum.inr (some t)` is `rL_t`. -/
abbrev IKPublicXVar (n k : ℕ) : Type := Fin n ⊕ Option (Fin k)

/-- Formal multivariate polynomial vector for `ikPublicXEncode`. -/
@[expose] noncomputable def ikPublicXPoly (P : MatrixABP R n (k + 1)) (j : Fin (k + 1)) :
    MvPolynomial (IKPublicXVar n k) R :=
  X (Sum.inr none) * MvPolynomial.rename Sum.inl (P.ikPolyMatrix 0 j) +
    ∑ t : Fin k, X (Sum.inr (some t)) * MvPolynomial.rename Sum.inl (P.ikPolyMatrix t.succ j)

/-- Evaluating `ikPublicXPoly P j` at `(x, y, rL)` recovers `ikPublicXEncode P x y rL j`. -/
@[simp, scoped grind =] theorem eval_ikPublicXPoly (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (y : R) (rL : Fin k → R) (j : Fin (k + 1)) :
    MvPolynomial.eval (Sum.elim x (Option.elim' y rL)) (ikPublicXPoly P j) =
      ikPublicXEncode P x y rL j := by
  have hev : ∀ r : Fin (k + 1),
      MvPolynomial.eval (Sum.elim x (Option.elim' y rL))
        (MvPolynomial.rename Sum.inl (P.ikPolyMatrix r j)) = P.ikMatrix x r j := fun r => by
    have h := congrFun (congrFun (P.map_eval_ikPolyMatrix x) r) j
    simpa [MvPolynomial.eval_rename, Function.comp_def] using h
  simp [ikPublicXPoly, ikPublicXEncode, map_add, map_mul, map_sum, hev]

/-- General weighted total-degree bound for `ikPublicXPoly`: if `w` assigns weight at most `bx`
to the public input `x` and at most `byr` to the private input `(y, rL)`, then every coordinate
has `MvPolynomial.weightedTotalDegree` at most `byr + bx`. -/
theorem weightedTotalDegree_ikPublicXPoly_le (P : MatrixABP R n (k + 1))
    (w : IKPublicXVar n k → ℕ) {bx byr : ℕ}
    (hx : ∀ v, w (Sum.inl v) ≤ bx) (hyr : ∀ u, w (Sum.inr u) ≤ byr) (j : Fin (k + 1)) :
    (ikPublicXPoly P j).weightedTotalDegree w ≤ byr + bx := by
  rw [ikPublicXPoly]
  refine weightedTotalDegree_add_le w
    (weightedTotalDegree_mul_le w (weightedTotalDegree_X_le w _ (hyr none))
      (weightedTotalDegree_rename_ikPolyMatrix_le P Sum.inl Sum.inl_injective w hx 0 j)) ?_
  exact weightedTotalDegree_sum_le w fun t _ =>
    weightedTotalDegree_mul_le w (weightedTotalDegree_X_le w _ (hyr (some t)))
      (weightedTotalDegree_rename_ikPolyMatrix_le P Sum.inl Sum.inl_injective w hx t.succ j)

/-- Every coordinate of `ikPublicXPoly P` has weighted degree at most `1` (is affine-linear) in
the public input `x`. -/
theorem degreeX_ikPublicXPoly_le_one (P : MatrixABP R n (k + 1)) (j : Fin (k + 1)) :
    (ikPublicXPoly P j).weightedTotalDegree
      (Sum.elim (fun _ => 1) (fun _ => 0) : IKPublicXVar n k → ℕ) ≤ 1 :=
  weightedTotalDegree_ikPublicXPoly_le P _ (bx := 1) (byr := 0)
    (fun _ => le_rfl) (fun _ => le_rfl) j

/-- Every coordinate of `ikPublicXPoly P` has weighted degree at most `1` (is linear) in the
private inputs `(y, rL)`. -/
theorem degreeYR_ikPublicXPoly_le_one (P : MatrixABP R n (k + 1)) (j : Fin (k + 1)) :
    (ikPublicXPoly P j).weightedTotalDegree
      (Sum.elim (fun _ => 0) (fun _ => 1) : IKPublicXVar n k → ℕ) ≤ 1 :=
  weightedTotalDegree_ikPublicXPoly_le P _ (bx := 0) (byr := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) j

/-- **Total degree `<= 2`** for every coordinate of `ikPublicXPoly P` (see
`degreeX_ikPublicXPoly_le_one` and `degreeYR_ikPublicXPoly_le_one` for the separate degree-1
bounds in `x` and `(y, rL)`). -/
theorem totalDegree_ikPublicXPoly_le_two (P : MatrixABP R n (k + 1)) (j : Fin (k + 1)) :
    (ikPublicXPoly P j).totalDegree ≤ 2 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  exact weightedTotalDegree_ikPublicXPoly_le P 1 (bx := 1) (byr := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) j

scoped grind_pattern totalDegree_ikPublicXPoly_le_two => ikPublicXPoly P j

end PolynomialDegrees

end Cslib.Circuits.Arithmetic.ABP
