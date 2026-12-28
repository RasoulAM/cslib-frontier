/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Hierarchy.Classes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitUpperTriangular
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.MvPolynomial.WeightedDegrees
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GrenetPermanent
import CslibFrontier.Tactic.TotalDegree

/-!
# Arithmetic branching programs in DAG matrix form

An arithmetic branching program (ABP) over a commutative ring `R` on `n` variables with matrix
dimension `m` is a directed acyclic graph on `m + 1` vertices `0, ..., m` in topological order
(source `0`, sink `Fin.last m`), where each directed edge `(i, j)` with `i < j` carries an
affine-linear edge label (`Cslib.Circuits.Arithmetic.Hierarchy.AffineLabel R n`).

Evaluating `P` at `x : Fin n -> R` yields the strictly upper-triangular adjacency matrix
`P.adjMatrix x` and the `m x m` Ishai-Kushilevitz matrix
`P.ikMatrix x = (P.adjMatrix x - 1).submatrix Fin.castSucc Fin.succ`, whose subdiagonal is `-1`
and whose entries below the subdiagonal vanish. By
`Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul`, the source-to-sink
path sum `P.eval x` equals `(P.ikMatrix x).det` and `((1 - P.adjMatrix x).adjugate) 0 (Fin.last m)`
over every commutative ring `R`.

We provide constructive algebraic combinators (`ofAffine`, `ofConst`, `ofVar`, `mul`, `add`,
`ofMonomial`, `ofTerms`), explicit compact compilers for quadratic (`compileQuadratic`, dimension
`n + 1`) and cubic (`compileCubic`, dimension `n + 2 * (n * n) + 1`) multivariate polynomials,
formula compilation (`compileFormula`, dimension `<= F.size + 1`), and general compilation of any
`MvPolynomial (Fin n) R` of degree `<= d` into a `MatrixABP` of polynomial dimension
`<= (n + 1) ^ d * d + 1` (and constant dimension `<= (c + 1) ^ d * d + 1` for `arith-NC^0`
polynomials of locality `<= c`). Wire-level encoding for `ZMod p` ABPs is provided via `ABPCode`
and `encABPCode` (`enc_structure`).

## Relationship to other ABP representations

`MatrixABP` complements the existing arithmetic branching program models in `CslibFrontier`:

* `Cslib.Circuits.Arithmetic.Hierarchy.AffineABP`
  (`CslibFrontier/Computability/Circuit/Arithmetic/Hierarchy/Classes.lean`) builds on
  `LabelledBP` with adjacency lists for Valiant's `VF ⊆ VBP ⊆ VP` hierarchy, where parallel edges
  are uncollapsed and no fixed `m x m` matrix presentation is carried.
* `Cslib.Circuits.Arithmetic.IsSubstABP`
  (`CslibFrontier/Computability/Circuit/Arithmetic/Determinant/Projection.lean`) is an existential
  `Prop`-level witness tailored to Valiant's determinant projection universality.
* `Cslib.BranchingPrograms.ABP`
  (`CslibFrontier/Computability/BranchingProgram/Algebraic.lean`) models layered/read-once
  branching programs with different edge-label conventions.

`MatrixABP` uses a dense topological function `Cslib.ForMathlib.Matrix.StrictUpperIdx (m + 1) →
AffineLabel R n` so that every program has an exact `m x m` Ishai-Kushilevitz matrix `ikMatrix`
without parallel-edge collapsing, direct compact compilers (`compileQuadratic`, `compileCubic`,
`compileFormula`), and canonical wire-level `ZMod p` serialization (`ABPCode`) for uniform PPT
randomized encodings.

## Main definitions

* `Cslib.Circuits.Arithmetic.ABP.MatrixABP`: topological DAG ABP with `AffineLabel` edge weights.
* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.adjMatrix`, `MatrixABP.ikMatrix`,
  `MatrixABP.ikPolyMatrix`: adjacency and Ishai-Kushilevitz matrices.
* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.pathSums`, `MatrixABP.eval`, `MatrixABP.poly`:
  path-sum evaluation and formal polynomial computed by a `MatrixABP`.
* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.ofAffine`, `MatrixABP.mul`, `MatrixABP.add`,
  `MatrixABP.ofTerms`, `MatrixABP.compileQuadratic`, `MatrixABP.compileCubic`,
  `MatrixABP.compileFormula`: explicit ABP compilers.
* `Cslib.Circuits.Arithmetic.ABP.ABPCode`, `Cslib.Circuits.Arithmetic.ABP.encABPCode`:
  wire-level binary/unary encoding of `ZMod p` ABPs.

## Main results

* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.eval_eq_det_ikMatrix`:
  `P.eval x = (P.ikMatrix x).det` over every commutative ring.
* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.eval_eq_adjugate_one_sub_adjMatrix`:
  `P.eval x = (1 - P.adjMatrix x).adjugate 0 (Fin.last m)`.
* `Cslib.Circuits.Arithmetic.ABP.MatrixABP.eval_mul`, `MatrixABP.eval_add`,
  `MatrixABP.eval_compileQuadratic`, `MatrixABP.eval_compileCubic`,
  `MatrixABP.eval_compileFormula`: exact evaluation preservation for all compilers.
* `Cslib.Circuits.Arithmetic.ABP.exists_matrixABP_of_totalDegree_le`,
  `Cslib.Circuits.Arithmetic.ABP.exists_matrixABP_of_vars_subset`: polynomial-size compilation for
  constant-degree polynomials and constant-size compilation for `arith-NC^0` polynomials.
* `Cslib.Circuits.Arithmetic.ABP.ABPCode.toMatrixABP_toABPCode`: exact encoding round-trip.

## References

* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*][IshaiKushilevitz2002], ICALP 2002 (and FOCS 2000 *Randomizing Polynomials*).
* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra], STOC 1979.
* Reuses `Cslib.Circuits.Arithmetic.Hierarchy.AffineLabel` (OpenAI, Samuel Schlesinger),
  `Matrix.IsStrictUpperTriangular` (Christian Reitwiessner), and
  `Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul` (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.ABP

open Cslib.Circuits Cslib.Circuits.Arithmetic.Hierarchy Cslib.ForMathlib.Matrix
  MvPolynomial Turing.MultiTapeTM
open scoped BigOperators Matrix

universe u

/-! ### Affine label combinators -/

/-- Sum of two affine edge labels. -/
@[expose] def addLabel {R : Type u} [Add R] {n : ℕ} (a b : AffineLabel R n) : AffineLabel R n :=
  ⟨a.const + b.const, fun i => a.coeff i + b.coeff i⟩

/-- Affine label `c * X j`. -/
@[expose] def scaleVarLabel {R : Type u} [Zero R] {n : ℕ} (c : R) (j : Fin n) :
    AffineLabel R n :=
  ⟨0, fun i => if i = j then c else 0⟩

/-- Evaluating `addLabel` adds the evaluations. -/
@[simp, scoped grind =] theorem eval_addLabel {R : Type u} [CommSemiring R] {n : ℕ}
    (a b : AffineLabel R n) (x : Fin n → R) :
    (addLabel a b).eval x = a.eval x + b.eval x := by
  simp only [addLabel, AffineLabel.eval, Algebra.algebraMap_self, RingHom.id_apply, add_mul,
    Finset.sum_add_distrib]
  ac_rfl

/-- Evaluating `scaleVarLabel c j` gives `c * x j`. -/
@[simp, scoped grind =] theorem eval_scaleVarLabel {R : Type u} [CommSemiring R] {n : ℕ}
    (c : R) (j : Fin n) (x : Fin n → R) :
    (scaleVarLabel c j).eval x = c * x j := by
  simp [scaleVarLabel, AffineLabel.eval, ite_mul]

/-- Every `AffineLabel` has formal polynomial total degree at most `1`. -/
theorem totalDegree_affineLabel_le_one {R : Type u} [CommSemiring R] {n : ℕ}
    (l : AffineLabel R n) : l.polynomial.totalDegree ≤ 1 := by
  total_degree [AffineLabel.polynomial]

/-! ### Topological DAG arithmetic branching programs -/

/-- An arithmetic branching program (ABP) over `R` on `n` variables with matrix dimension `m`
(`m + 1` DAG vertices in topological order: source `0`, sink `Fin.last m`) and affine-linear
edge weights on every forward edge `(i, j)` with `i < j`. Unlike `Hierarchy.AffineABP` (adjacency
lists with uncollapsed parallel edges) and `IsSubstABP` (an existential `Prop` witness), this dense
matrix form directly yields the `m x m` Ishai-Kushilevitz matrix `ikMatrix` and wire-level
`ABPCode` serialization. -/
structure MatrixABP (R : Type u) (n m : ℕ) where
  /-- Affine edge weight for each strictly forward pair `(i, j)` with `i < j`. -/
  edge : StrictUpperIdx (m + 1) → AffineLabel R n

namespace MatrixABP

variable {R : Type u} {n m m₁ m₂ : ℕ}

/-- Strictly upper-triangular `(m + 1) x (m + 1)` weighted adjacency matrix evaluated at `x`. -/
@[expose] def adjMatrix [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j => if h : i < j then (P.edge ⟨i, j, h⟩).eval x else 0

/-- `adjMatrix` is strictly upper triangular. -/
theorem isStrictUpperTriangular_adjMatrix [CommSemiring R] (P : MatrixABP R n m)
    (x : Fin n → R) : (P.adjMatrix x).IsStrictUpperTriangular := fun _ _ h => by
  simp [adjMatrix, h]

/-- Entries of `adjMatrix` vanish whenever `j ≤ i`. -/
@[simp, scoped grind =] theorem adjMatrix_apply_of_le [CommSemiring R] (P : MatrixABP R n m)
    (x : Fin n → R) {i j : Fin (m + 1)} (h : j ≤ i) : P.adjMatrix x i j = 0 := by
  simp [adjMatrix, not_lt.mpr h]

/-- Forward entries of `adjMatrix` evaluate the edge label. -/
@[simp, scoped grind =] theorem adjMatrix_apply_of_lt [CommSemiring R] (P : MatrixABP R n m)
    (x : Fin n → R) {i j : Fin (m + 1)} (h : i < j) :
    P.adjMatrix x i j = (P.edge ⟨i, j, h⟩).eval x := by
  simp [adjMatrix, h]

/-- The `m x m` Ishai-Kushilevitz matrix `(adjMatrix x - 1).submatrix castSucc succ`, obtained by
deleting the sink row and source column from `adjMatrix x - 1`. -/
@[expose] def ikMatrix [CommRing R] (P : MatrixABP R n m) (x : Fin n → R) :
    Matrix (Fin m) (Fin m) R :=
  (P.adjMatrix x - 1).submatrix Fin.castSucc Fin.succ

/-- Entries of `ikMatrix` on or above the diagonal (`a ≤ b`) evaluate forward edge labels. -/
@[simp, scoped grind =] theorem ikMatrix_apply_of_le [CommRing R] (P : MatrixABP R n m)
    (x : Fin n → R) {a b : Fin m} (h : a ≤ b) :
    P.ikMatrix x a b = (P.edge ⟨a.castSucc, b.succ, Fin.castSucc_lt_succ_iff.mpr h⟩).eval x := by
  have hlt : a.castSucc < b.succ := Fin.castSucc_lt_succ_iff.mpr h
  simp [ikMatrix, adjMatrix, hlt, ne_of_lt hlt]

/-- Entries of `ikMatrix` on the subdiagonal (`a.castSucc = b.succ`) equal `-1`. -/
@[simp, scoped grind =] theorem ikMatrix_apply_subdiag [CommRing R] (P : MatrixABP R n m)
    (x : Fin n → R) {a b : Fin m} (h : a.castSucc = b.succ) :
    P.ikMatrix x a b = -1 := by
  simp [ikMatrix, adjMatrix, h]

/-- Entries of `ikMatrix` strictly below the subdiagonal (`b.succ < a.castSucc`) equal `0`. -/
@[simp, scoped grind =] theorem ikMatrix_apply_below_subdiag [CommRing R] (P : MatrixABP R n m)
    (x : Fin n → R) {a b : Fin m} (h : b.succ < a.castSucc) :
    P.ikMatrix x a b = 0 := by
  simp [ikMatrix, adjMatrix, not_lt.mpr (le_of_lt h), ne_of_gt h]

/-- Formal polynomial adjacency matrix in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def adjPolyMatrix [CommSemiring R] (P : MatrixABP R n m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) R) :=
  fun i j => if h : i < j then (P.edge ⟨i, j, h⟩).polynomial else 0

/-- Formal polynomial `m x m` Ishai-Kushilevitz matrix in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def ikPolyMatrix [CommRing R] (P : MatrixABP R n m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
  (P.adjPolyMatrix - 1).submatrix Fin.castSucc Fin.succ

/-- Every entry of `P.ikPolyMatrix` has total degree at most `1` (is affine-linear in `x`). -/
theorem totalDegree_ikPolyMatrix_le_one [CommRing R] (P : MatrixABP R n m) (a b : Fin m) :
    (P.ikPolyMatrix a b).totalDegree ≤ 1 := by
  simp only [ikPolyMatrix, adjPolyMatrix, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.one_apply]
  split_ifs with hlt heq
  · exact absurd heq (ne_of_lt hlt)
  · simpa using totalDegree_affineLabel_le_one (P.edge ⟨a.castSucc, b.succ, hlt⟩)
  · simp
  · simp

scoped grind_pattern totalDegree_ikPolyMatrix_le_one => P.ikPolyMatrix a b

/-- Evaluating `P.ikPolyMatrix` entrywise at `x` yields `P.ikMatrix x`. -/
@[simp, scoped grind =] theorem map_eval_ikPolyMatrix [CommRing R] (P : MatrixABP R n m)
    (x : Fin n → R) : P.ikPolyMatrix.map (MvPolynomial.eval x) = P.ikMatrix x := by
  ext a b
  simp only [ikPolyMatrix, adjPolyMatrix, ikMatrix, adjMatrix, Matrix.map_apply,
    Matrix.submatrix_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
  split_ifs with hlt heq
  · exact absurd heq (ne_of_lt hlt)
  · simp only [map_zero, sub_zero]
    have h := (P.edge ⟨a.castSucc, b.succ, hlt⟩).aeval_polynomial (R := R) x
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_id] using h
  · simp
  · simp

/-! ### Path-sum evaluation and determinant identity -/

private noncomputable def pathSumsAt [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R) :
    (k : ℕ) → k < m + 1 → R
  | 0, _ => 1
  | k + 1, hk =>
    ∑ j : Fin (k + 1),
      pathSumsAt P x j.val (Nat.lt_trans j.isLt hk) *
        (P.edge ⟨⟨j.val, Nat.lt_trans j.isLt hk⟩, ⟨k + 1, hk⟩, j.isLt⟩).eval x

/-- Total path weight from source `0` to vertex `v` in `P` at input `x`. -/
noncomputable def pathSums [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R)
    (v : Fin (m + 1)) : R :=
  P.pathSumsAt x v.val v.isLt

/-- The source vertex `0` has path sum `1` (the empty path). -/
@[simp, scoped grind =] theorem pathSums_zero [CommSemiring R] (P : MatrixABP R n m)
    (x : Fin n → R) : P.pathSums x 0 = 1 := by
  simp [pathSums, pathSumsAt]

private theorem pathSums_mk_zero [CommSemiring R] (P : MatrixABP R n m)
    (x : Fin n → R) (h : 0 < m + 1) : P.pathSums x ⟨0, h⟩ = 1 :=
  P.pathSums_zero x

/-- Path sum recurrence at a non-source vertex `⟨k + 1, hk⟩`. -/
theorem pathSums_mk_succ [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R)
    (k : ℕ) (hk : k + 1 < m + 1) :
    P.pathSums x ⟨k + 1, hk⟩ =
      ∑ j : Fin (k + 1),
        P.pathSums x ⟨j.val, Nat.lt_trans j.isLt hk⟩ *
          (P.edge ⟨⟨j.val, Nat.lt_trans j.isLt hk⟩, ⟨k + 1, hk⟩, j.isLt⟩).eval x := by
  rw [pathSums, pathSumsAt]
  rfl

/-- Path sum recurrence at `v.succ`. -/
theorem pathSums_succ [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R) (v : Fin m) :
    P.pathSums x v.succ =
      ∑ j : Fin (v.val + 1),
        P.pathSums x ⟨j.val, Nat.lt_trans j.isLt v.succ.isLt⟩ *
          (P.edge ⟨⟨j.val, Nat.lt_trans j.isLt v.succ.isLt⟩, v.succ, j.isLt⟩).eval x :=
  P.pathSums_mk_succ x v.val v.succ.isLt

/-- The path-sum vector `q = P.pathSums x` satisfies `q = Pi.single 0 1 + q ᵥ* P.adjMatrix x`. -/
theorem pathSums_eq_single_add_vecMul [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R) :
    P.pathSums x = Pi.single 0 1 + P.pathSums x ᵥ* P.adjMatrix x := by
  ext v
  cases v using Fin.cases with
  | zero =>
    have h0 : (P.pathSums x ᵥ* P.adjMatrix x) 0 = 0 := by
      rw [Matrix.vecMul, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by simp [adjMatrix_apply_of_le]
    simp [h0]
  | succ v =>
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero v), zero_add, pathSums_succ,
      Matrix.vecMul, dotProduct]
    symm
    have hsplit : ∑ i : Fin (m + 1), P.pathSums x i * P.adjMatrix x i v.succ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < v.succ),
          P.pathSums x i * P.adjMatrix x i v.succ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < v.succ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ i < v.succ),
          P.pathSums x i * P.adjMatrix x i v.succ = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [P.adjMatrix_apply_of_le x (not_lt.mp (Finset.mem_filter.mp hi).2), mul_zero]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin (m + 1)) hi =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (v.val + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := v.val + 1)) h))
      (fun j _ => ⟨⟨j.val, Nat.lt_trans j.isLt v.succ.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      fun i hi => by
        have hilt : i < v.succ := (Finset.mem_filter.mp hi).2
        simp [P.adjMatrix_apply_of_lt x hilt]

/-- Evaluation of a `MatrixABP` at `x`: the source-to-sink path sum `P.pathSums x (Fin.last m)`. -/
@[expose] noncomputable def eval [CommSemiring R] (P : MatrixABP R n m) (x : Fin n → R) : R :=
  P.pathSums x (Fin.last m)

/-- **Determinant evaluation identity**: over every commutative ring `R`, the source-to-sink path
sum `P.eval x` equals the determinant of the `m x m` Ishai-Kushilevitz matrix `P.ikMatrix x`. -/
theorem eval_eq_det_ikMatrix [CommRing R] (P : MatrixABP R n m) (x : Fin n → R) :
    P.eval x = (P.ikMatrix x).det :=
  Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul
    (P.adjMatrix x) (fun _ _ hji => P.adjMatrix_apply_of_le x hji)
    (P.pathSums_eq_single_add_vecMul x)

/-- The `(0, last m)` entry of `(1 - P.adjMatrix x).adjugate` equals `P.eval x`. -/
theorem eval_eq_adjugate_one_sub_adjMatrix [CommRing R] (P : MatrixABP R n m) (x : Fin n → R) :
    P.eval x = (1 - P.adjMatrix x).adjugate 0 (Fin.last m) := by
  have hdet : (1 - P.adjMatrix x).det = 1 := by
    rw [sub_eq_add_neg]
    exact (P.isStrictUpperTriangular_adjMatrix x).neg.det_one_add
  have hlin : P.pathSums x ᵥ* (1 - P.adjMatrix x) = Pi.single 0 1 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    nth_rw 1 [P.pathSums_eq_single_add_vecMul x]
    abel
  have hq : P.pathSums x = Pi.single 0 1 ᵥ* (1 - P.adjMatrix x).adjugate := by
    have := congrArg (· ᵥ* (1 - P.adjMatrix x).adjugate) hlin
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, hdet] using this
  simpa [eval, Matrix.single_one_vecMul] using congrFun hq (Fin.last m)

/-- Formal multivariate polynomial computed by `P`: the determinant of `P.ikPolyMatrix`. -/
@[expose] noncomputable def poly [CommRing R] (P : MatrixABP R n m) : MvPolynomial (Fin n) R :=
  P.ikPolyMatrix.det

/-- Evaluating `P.poly` at `x` agrees with `P.eval x`. -/
@[simp, scoped grind =] theorem eval_poly [CommRing R] (P : MatrixABP R n m) (x : Fin n → R) :
    MvPolynomial.eval x P.poly = P.eval x := by
  rw [poly, eval_eq_det_ikMatrix, ← map_eval_ikPolyMatrix]
  exact RingHom.map_det (MvPolynomial.eval x) P.ikPolyMatrix

/-! ### Constructive ABP combinators -/

/-- Single-edge `1 x 1` ABP computing an affine-linear form `l`. -/
@[expose] def ofAffine (l : AffineLabel R n) : MatrixABP R n 1 where
  edge _ := l

/-- Single-edge `1 x 1` ABP computing a constant `c`. -/
@[expose] def ofConst [CommSemiring R] (c : R) : MatrixABP R n 1 :=
  ofAffine (AffineLabel.ofScalar c)

/-- Single-edge `1 x 1` ABP computing a variable `x_i`. -/
@[expose] def ofVar [CommSemiring R] (i : Fin n) : MatrixABP R n 1 :=
  ofAffine (AffineLabel.ofVar i)

/-- `ofAffine l` evaluates to `l.eval x`. -/
@[simp, scoped grind =] theorem eval_ofAffine [CommSemiring R] (l : AffineLabel R n)
    (x : Fin n → R) : (ofAffine l).eval x = l.eval x := by
  simp [eval, pathSums, pathSumsAt, ofAffine]

/-- `ofConst c` evaluates to `c`. -/
@[simp, scoped grind =] theorem eval_ofConst [CommSemiring R] (c : R) (x : Fin n → R) :
    (ofConst (n := n) c).eval x = c := by
  simp [ofConst, AffineLabel.eval, AffineLabel.ofScalar]

/-- `ofVar i` evaluates to `x i`. -/
@[simp, scoped grind =] theorem eval_ofVar [CommSemiring R] (i : Fin n) (x : Fin n → R) :
    (ofVar (R := R) i).eval x = x i := by
  simp [ofVar, AffineLabel.eval, AffineLabel.ofVar, ite_mul]

/-- Series composition of `P` and `Q`, identifying the sink of `P` with the source of `Q`,
computing `P.eval x * Q.eval x` with exact matrix dimension `m₁ + m₂`. -/
@[expose] def mul [CommSemiring R] (P : MatrixABP R n m₁) (Q : MatrixABP R n m₂) :
    MatrixABP R n (m₁ + m₂) where
  edge p :=
    if hj : p.col.val ≤ m₁ then
      P.edge ⟨⟨p.row.val, lt_of_lt_of_le p.lt (Nat.le_succ_of_le hj)⟩,
        ⟨p.col.val, Nat.lt_succ_of_le hj⟩, p.lt⟩
    else if hi : m₁ ≤ p.row.val then
      Q.edge ⟨⟨p.row.val - m₁, by have := Fin.lt_def.mp p.lt; have := p.col.isLt; omega⟩,
        ⟨p.col.val - m₁, by have := p.col.isLt; omega⟩,
        Nat.sub_lt_sub_right hi p.lt⟩
    else
      AffineLabel.ofScalar 0

private theorem pathSums_mul_left [CommSemiring R] (P : MatrixABP R n m₁) (Q : MatrixABP R n m₂)
    (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k < m₁ + 1),
      (P.mul Q).pathSums x ⟨k, by omega⟩ = P.pathSums x ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pathSums_mk_succ, pathSums_mk_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pathSums_mul_left P Q x j.val (by omega)]
    simp [mul, show k + 1 ≤ m₁ by omega]

private theorem pathSums_mul_right [CommSemiring R] (P : MatrixABP R n m₁) (Q : MatrixABP R n m₂)
    (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k < m₂ + 1),
      (P.mul Q).pathSums x ⟨m₁ + k, by omega⟩ = P.eval x * Q.pathSums x ⟨k, hk⟩
  | 0, _ => by
    simpa [eval, Fin.last] using pathSums_mul_left P Q x m₁ (Nat.lt_succ_self m₁)
  | k + 1, hk => by
    have ih := fun (j : Fin (k + 1)) => pathSums_mul_right P Q x j.val (by omega)
    have hidx : (⟨m₁ + (k + 1), by omega⟩ : Fin (m₁ + m₂ + 1)) =
        ⟨(m₁ + k) + 1, by omega⟩ := Fin.ext (Nat.add_assoc m₁ k 1).symm
    rw [hidx, pathSums_mk_succ, pathSums_mk_succ, Finset.mul_sum]
    let e := (finSumFinEquiv (m := m₁) (n := k + 1)).trans
      (finCongr (show m₁ + (k + 1) = m₁ + k + 1 by omega))
    conv_lhs =>
      rw [← e.sum_comp, Fintype.sum_sum_type]
    have hleft : ∑ a : Fin m₁, (P.mul Q).pathSums x ⟨(e (.inl a)).val, by
          have := (e (.inl a)).isLt; omega⟩ *
        ((P.mul Q).edge ⟨⟨(e (.inl a)).val, by
          have := (e (.inl a)).isLt; omega⟩,
          ⟨m₁ + k + 1, by omega⟩, (e (.inl a)).isLt⟩).eval x = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have ha : a.val < m₁ := a.isLt
        simp [e, mul, AffineLabel.eval, AffineLabel.ofScalar,
          show ¬ (m₁ + k + 1 ≤ m₁) by omega, show ¬ (m₁ ≤ a.val) by omega]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
    rw [ih j, mul_assoc]
    simp [mul, show ¬ (m₁ + k + 1 ≤ m₁) by omega, show m₁ ≤ m₁ + j.val by omega,
      show m₁ + k + 1 - m₁ = k + 1 by omega]

/-- Series composition multiplies ABP evaluations. -/
@[simp, scoped grind =] theorem eval_mul [CommSemiring R] (P : MatrixABP R n m₁)
    (Q : MatrixABP R n m₂) (x : Fin n → R) :
    (P.mul Q).eval x = P.eval x * Q.eval x :=
  pathSums_mul_right P Q x m₂ (Nat.lt_succ_self m₂)

/-- Parallel composition of non-degenerate ABPs `P` (dim `m₁ + 1`) and `Q` (dim `m₂ + 1`),
sharing source `0` and sink `m₁ + m₂ + 1` while keeping interior vertices disjoint. -/
@[expose] def add [CommSemiring R] (P : MatrixABP R n (m₁ + 1)) (Q : MatrixABP R n (m₂ + 1)) :
    MatrixABP R n (m₁ + m₂ + 1) where
  edge p :=
    if h0 : p.row.val = 0 ∧ p.col.val = m₁ + m₂ + 1 then
      addLabel
        (P.edge ⟨0, Fin.last (m₁ + 1), Nat.succ_pos m₁⟩)
        (Q.edge ⟨0, Fin.last (m₂ + 1), Nat.succ_pos m₂⟩)
    else if hp : p.col.val ≤ m₁ then
      P.edge ⟨⟨p.row.val, by have := Fin.lt_def.mp p.lt; omega⟩, ⟨p.col.val, by omega⟩, p.lt⟩
    else if hps : p.row.val ≤ m₁ ∧ p.col.val = m₁ + m₂ + 1 then
      P.edge ⟨⟨p.row.val, by omega⟩, Fin.last (m₁ + 1), Nat.lt_succ_of_le hps.1⟩
    else if hq0 : p.row.val = 0 ∧ m₁ < p.col.val ∧ p.col.val ≤ m₁ + m₂ then
      Q.edge ⟨0, ⟨p.col.val - m₁, by omega⟩, Nat.sub_pos_of_lt hq0.2.1⟩
    else if hq : m₁ < p.row.val ∧ p.col.val ≤ m₁ + m₂ then
      Q.edge ⟨⟨p.row.val - m₁, by have := Fin.lt_def.mp p.lt; omega⟩, ⟨p.col.val - m₁, by omega⟩,
        Nat.sub_lt_sub_right (le_of_lt hq.1) p.lt⟩
    else if hqs : m₁ < p.row.val ∧ p.col.val = m₁ + m₂ + 1 then
      Q.edge ⟨⟨p.row.val - m₁, by have := Fin.lt_def.mp p.lt; omega⟩, Fin.last (m₂ + 1),
        Fin.lt_def.mpr (by simp only [Fin.val_last]; have := Fin.lt_def.mp p.lt; omega)⟩
    else
      AffineLabel.ofScalar 0

private theorem pathSums_add_left [CommSemiring R] (P : MatrixABP R n (m₁ + 1))
    (Q : MatrixABP R n (m₂ + 1)) (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k ≤ m₁),
      (P.add Q).pathSums x ⟨k, by omega⟩ = P.pathSums x ⟨k, by omega⟩
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pathSums_mk_succ, pathSums_mk_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pathSums_add_left P Q x j.val (by omega)]
    simp [add, show k ≠ m₁ + m₂ by omega, hk]

private theorem pathSums_add_right [CommSemiring R] (P : MatrixABP R n (m₁ + 1))
    (Q : MatrixABP R n (m₂ + 1)) (x : Fin n → R) :
    ∀ (k : ℕ), 0 < k → (hk : k ≤ m₂) →
      (P.add Q).pathSums x ⟨m₁ + k, by omega⟩ = Q.pathSums x ⟨k, by omega⟩
  | 0, hk0, _ => absurd hk0 (lt_irrefl 0)
  | k + 1, _, hk => by
    have hidx : (⟨m₁ + (k + 1), by omega⟩ : Fin (m₁ + m₂ + 2)) =
        ⟨(m₁ + k) + 1, by omega⟩ := Fin.ext (Nat.add_assoc m₁ k 1).symm
    rw [hidx, pathSums_mk_succ, Fin.sum_univ_succ, pathSums_mk_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pathSums_mk_zero, one_mul]
    conv_lhs =>
      arg 2
      rw [← (finSumFinEquiv (m := m₁) (n := k)).sum_comp, Fintype.sum_sum_type]
    have h0 : ((P.add Q).edge ⟨⟨0, by omega⟩, ⟨m₁ + k + 1, by omega⟩, Nat.succ_pos _⟩).eval x =
        (Q.edge ⟨⟨0, by omega⟩, ⟨k + 1, by omega⟩, Nat.succ_pos k⟩).eval x := by
      simp [add, show k ≠ m₂ by omega, show ¬ (m₁ + k + 1 ≤ m₁) by omega,
        show m₁ < m₁ + k + 1 by omega, show m₁ + k + 1 ≤ m₁ + m₂ by omega,
        show m₁ + k + 1 - m₁ = k + 1 by omega]
    have hzero : ∑ a : Fin m₁, (P.add Q).pathSums x ⟨a.val + 1, by omega⟩ *
        ((P.add Q).edge ⟨⟨a.val + 1, by omega⟩, ⟨m₁ + k + 1, by omega⟩,
          Nat.succ_lt_succ (by have := a.isLt; omega)⟩).eval x = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp [add, AffineLabel.eval, AffineLabel.ofScalar, show k ≠ m₂ by omega,
          show ¬ (m₁ + k + 1 ≤ m₁) by omega, show ¬ (m₁ < a.val + 1) by have := a.isLt; omega]
    have hrest : ∑ b : Fin k, (P.add Q).pathSums x ⟨m₁ + b.val + 1, by omega⟩ *
        ((P.add Q).edge ⟨⟨m₁ + b.val + 1, by omega⟩, ⟨m₁ + k + 1, by omega⟩,
          Nat.succ_lt_succ (by have := b.isLt; omega)⟩).eval x =
        ∑ b : Fin k, Q.pathSums x ⟨b.val + 1, by omega⟩ *
          (Q.edge ⟨⟨b.val + 1, by omega⟩, ⟨k + 1, by omega⟩,
            Nat.succ_lt_succ b.isLt⟩).eval x := by
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      · have hb : (⟨m₁ + b.val + 1, by have := b.isLt; omega⟩ : Fin (m₁ + m₂ + 2)) =
            ⟨m₁ + (b.val + 1), by have := b.isLt; omega⟩ := Fin.ext (Nat.add_assoc m₁ b.val 1)
        rw [hb, pathSums_add_right P Q x (b.val + 1) (Nat.succ_pos _) (by have := b.isLt; omega)]
      · simp [add, show k ≠ m₂ by omega, show ¬ (m₁ + k + 1 ≤ m₁) by omega,
          show m₁ < m₁ + b.val + 1 by omega, show m₁ + k + 1 ≤ m₁ + m₂ by omega,
          show m₁ + b.val + 1 - m₁ = b.val + 1 by omega, show m₁ + k + 1 - m₁ = k + 1 by omega]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_succ,
      Fin.val_castAdd, Fin.val_natAdd, h0, hzero, zero_add, hrest]

private theorem eval_split_zero [CommSemiring R] (P : MatrixABP R n (m + 1)) (x : Fin n → R) :
    P.eval x =
      (P.edge ⟨0, Fin.last (m + 1), Nat.succ_pos _⟩).eval x +
      ∑ j : Fin m, P.pathSums x ⟨j.val + 1, by omega⟩ *
        (P.edge ⟨⟨j.val + 1, by omega⟩, Fin.last (m + 1), Nat.succ_lt_succ j.isLt⟩).eval x := by
  simpa [eval, Fin.sum_univ_succ] using P.pathSums_succ x (Fin.last m)

private theorem pathSums_add_right_succ [CommSemiring R] (P : MatrixABP R n (m₁ + 1))
    (Q : MatrixABP R n (m₂ + 1)) (x : Fin n → R) {b : ℕ} (hb : b < m₂) :
    (P.add Q).pathSums x ⟨m₁ + b + 1, by omega⟩ = Q.pathSums x ⟨b + 1, by omega⟩ := by
  have heq : (⟨m₁ + b + 1, by omega⟩ : Fin (m₁ + m₂ + 2)) = ⟨m₁ + (b + 1), by omega⟩ :=
    Fin.ext (Nat.add_assoc m₁ b 1)
  rw [heq]
  exact pathSums_add_right P Q x (b + 1) (Nat.succ_pos b) hb

/-- Parallel composition adds ABP evaluations. -/
@[simp, scoped grind =] theorem eval_add [CommSemiring R] (P : MatrixABP R n (m₁ + 1))
    (Q : MatrixABP R n (m₂ + 1)) (x : Fin n → R) :
    (P.add Q).eval x = P.eval x + Q.eval x := by
  rw [eval_split_zero (P.add Q) x]
  conv_lhs =>
    arg 2
    rw [← (finSumFinEquiv (m := m₁) (n := m₂)).sum_comp, Fintype.sum_sum_type]
  have h0 : ((P.add Q).edge ⟨0, Fin.last (m₁ + m₂ + 1), Nat.succ_pos _⟩).eval x =
      (P.edge ⟨0, Fin.last (m₁ + 1), Nat.succ_pos _⟩).eval x +
      (Q.edge ⟨0, Fin.last (m₂ + 1), Nat.succ_pos _⟩).eval x := by
    simp [add]
  have hP : ∑ a : Fin m₁, (P.add Q).pathSums x ⟨a.val + 1, by omega⟩ *
      ((P.add Q).edge ⟨⟨a.val + 1, by omega⟩, Fin.last (m₁ + m₂ + 1),
        Nat.succ_lt_succ (by have := a.isLt; omega)⟩).eval x =
      ∑ a : Fin m₁, P.pathSums x ⟨a.val + 1, by omega⟩ *
        (P.edge ⟨⟨a.val + 1, by omega⟩, Fin.last (m₁ + 1), Nat.succ_lt_succ a.isLt⟩).eval x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pathSums_add_left P Q x (a.val + 1) (by omega)]
    simp [add, show ¬ (m₁ + m₂ + 1 ≤ m₁) by omega, show a.val + 1 ≤ m₁ by omega]
  have hQ : ∑ b : Fin m₂, (P.add Q).pathSums x ⟨m₁ + b.val + 1, by omega⟩ *
      ((P.add Q).edge ⟨⟨m₁ + b.val + 1, by omega⟩, Fin.last (m₁ + m₂ + 1),
        Nat.succ_lt_succ (by have := b.isLt; omega)⟩).eval x =
      ∑ b : Fin m₂, Q.pathSums x ⟨b.val + 1, by omega⟩ *
        (Q.edge ⟨⟨b.val + 1, by omega⟩, Fin.last (m₂ + 1), Nat.succ_lt_succ b.isLt⟩).eval x := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pathSums_add_right_succ P Q x b.isLt]
    simp [add, show ¬ (m₁ + m₂ + 1 ≤ m₁) by omega, show ¬ (m₁ + b.val + 1 ≤ m₁) by omega,
      show m₁ < m₁ + b.val + 1 by omega, show m₁ + b.val + 1 - m₁ = b.val + 1 by omega]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd, h0, hP, hQ, eval_split_zero P x, eval_split_zero Q x]
  ac_rfl

/-! ### Explicit compilers for monomials, sparse polynomials, quadratics, cubics, and formulas -/

/-- Matrix dimension of the monomial ABP for variable list `vs`: `max 1 vs.length`. -/
@[expose] def monomialDim (vs : List (Fin n)) : ℕ :=
  match vs with
  | [] => 1
  | _ :: rest => rest.length + 1

/-- `monomialDim vs` is always positive (`≥ 1`). -/
theorem one_le_monomialDim (vs : List (Fin n)) : 1 ≤ monomialDim vs := by
  cases vs <;> simp [monomialDim]

scoped grind_pattern one_le_monomialDim => monomialDim vs

/-- Monomial ABP computing `c * (vs.map x).prod` with matrix dimension `monomialDim vs`. -/
@[expose] def ofMonomial [CommSemiring R] (c : R) :
    (vs : List (Fin n)) → MatrixABP R n (monomialDim vs)
  | [] => ofConst c
  | [i] => ofAffine (scaleVarLabel c i)
  | i :: j :: rest =>
    (show 1 + monomialDim (j :: rest) = monomialDim (i :: j :: rest) by
      simp only [monomialDim, List.length_cons, Nat.add_comm]) ▸
      (ofAffine (scaleVarLabel c i)).mul (ofMonomial (1 : R) (j :: rest))

private theorem eval_cast_dim [CommSemiring R] {a b : ℕ} (h : a = b) (P : MatrixABP R n a)
    (x : Fin n → R) : (h ▸ P : MatrixABP R n b).eval x = P.eval x := by
  subst h
  rfl

/-- `ofMonomial c vs` evaluates to `c * (vs.map x).prod`. -/
@[simp, scoped grind =] theorem eval_ofMonomial [CommSemiring R] (c : R) (vs : List (Fin n))
    (x : Fin n → R) : (ofMonomial c vs).eval x = c * (vs.map x).prod := by
  induction vs generalizing c with
  | nil => simp [ofMonomial, monomialDim]
  | cons i rest ih =>
    cases rest with
    | nil => simp [ofMonomial, monomialDim]
    | cons j tail =>
      simp only [ofMonomial, eval_cast_dim, eval_mul, eval_ofAffine, eval_scaleVarLabel,
        ih 1, one_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- Extra interior vertices (`dim - 1`) added by a list of monomial terms. -/
@[expose] def termsExtra (terms : List (R × List (Fin n))) : ℕ :=
  match terms with
  | [] => 0
  | (_, vs) :: rest => (monomialDim vs - 1) + termsExtra rest

/-- Constructive ABP computing a sparse polynomial `∑ (c, vs) ∈ terms, c * ∏ i ∈ vs, x_i`,
with exact matrix dimension `termsExtra terms + 1`. -/
@[expose] def ofTerms [CommSemiring R] :
    (terms : List (R × List (Fin n))) → MatrixABP R n (termsExtra terms + 1)
  | [] => ofConst 0
  | (c, vs) :: rest =>
    let P : MatrixABP R n ((monomialDim vs - 1) + 1) :=
      (Nat.sub_add_cancel (one_le_monomialDim vs)).symm ▸ ofMonomial c vs
    P.add (ofTerms rest)

/-- `ofTerms` evaluates to the sum of its monomial terms. -/
@[simp, scoped grind =] theorem eval_ofTerms [CommSemiring R]
    (terms : List (R × List (Fin n))) (x : Fin n → R) :
    (ofTerms terms).eval x = (terms.map fun t => t.1 * (t.2.map x).prod).sum := by
  induction terms with
  | nil => simp [ofTerms, termsExtra]
  | cons head rest ih =>
    rcases head with ⟨c, vs⟩
    simp [ofTerms, termsExtra, eval_cast_dim, eval_add, eval_ofMonomial, ih]

/-- Upper bound on `termsExtra` when every term has degree at most `d`. -/
theorem termsExtra_le_of_length_le {d : ℕ} (terms : List (R × List (Fin n)))
    (hd : ∀ t ∈ terms, t.2.length ≤ d) :
    termsExtra terms ≤ terms.length * d := by
  induction terms with
  | nil => simp [termsExtra]
  | cons head rest ih =>
    rcases head with ⟨c, vs⟩
    have hhead : monomialDim vs - 1 ≤ d := by
      have hvs := hd (c, vs) List.mem_cons_self
      cases vs with
      | nil => simp [monomialDim]
      | cons _ tl => simp only [monomialDim, List.length_cons] at hvs ⊢; omega
    have hrest := ih fun t ht => hd t (List.mem_cons_of_mem _ ht)
    simp only [termsExtra, List.length_cons, Nat.succ_mul]
    omega

/-- Parallel sum of a list of fixed-dimension ABPs `P_k : MatrixABP R n (d + 1)`, producing a
`MatrixABP R n (Ps.length * d + 1)`. -/
@[expose] def sumUniform [CommSemiring R] {d : ℕ} :
    (Ps : List (MatrixABP R n (d + 1))) → MatrixABP R n (Ps.length * d + 1)
  | [] => (show 1 = ([] : List (MatrixABP R n (d + 1))).length * d + 1 by simp) ▸
      ofConst (n := n) (0 : R)
  | P :: rest =>
    (show d + rest.length * d + 1 = (P :: rest).length * d + 1 by
      simp [List.length_cons, Nat.add_mul, Nat.add_comm]) ▸ P.add (sumUniform rest)

/-- `sumUniform` evaluates to the sum of its summands' evaluations. -/
@[simp, scoped grind =] theorem eval_sumUniform [CommSemiring R] {d : ℕ}
    (Ps : List (MatrixABP R n (d + 1))) (x : Fin n → R) :
    (sumUniform Ps).eval x = (Ps.map (·.eval x)).sum := by
  induction Ps with
  | nil => simp [sumUniform, eval_cast_dim]
  | cons P rest ih => simp [sumUniform, eval_cast_dim, eval_add, ih]

/-- Compact ABP compiler for an arbitrary quadratic polynomial
`const + ∑ i, lin i * x i + ∑ i, ∑ j, quad i j * x i * x j` with linear matrix dimension
`n + 1`. -/
@[expose] def compileQuadratic [CommSemiring R] (const : R) (lin : Fin n → R)
    (quad : Fin n → Fin n → R) : MatrixABP R n (n + 1) :=
  let terms : List (MatrixABP R n 2) :=
    List.ofFn fun i : Fin n => (ofVar i).mul (ofAffine ⟨0, quad i⟩)
  (show 0 + terms.length * 1 + 1 = n + 1 by simp [terms]) ▸
    (ofAffine ⟨const, lin⟩).add (sumUniform terms)

/-- `compileQuadratic` evaluates exactly to the target quadratic polynomial. -/
@[simp, scoped grind =] theorem eval_compileQuadratic [CommSemiring R] (const : R)
    (lin : Fin n → R) (quad : Fin n → Fin n → R) (x : Fin n → R) :
    (compileQuadratic const lin quad).eval x =
      const + ∑ i, lin i * x i + ∑ i, ∑ j, quad i j * x i * x j := by
  simp only [compileQuadratic, eval_cast_dim, eval_add, eval_ofAffine, eval_sumUniform,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, eval_mul, eval_ofVar, AffineLabel.eval,
    Algebra.algebraMap_self, RingHom.id_apply, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Compact ABP compiler for an arbitrary cubic polynomial
`const + ∑ i, lin i * x i + ∑ i, ∑ j, quad i j * x i * x j +
 ∑ i, ∑ j, ∑ k, cubic i j k * x i * x j * x k`
with matrix dimension `n + 2 * (n * n) + 1`. -/
@[expose] def compileCubic [CommSemiring R] (const : R) (lin : Fin n → R)
    (quad : Fin n → Fin n → R) (cubic : Fin n → Fin n → Fin n → R) :
    MatrixABP R n (n + 2 * (n * n) + 1) :=
  let terms : List (MatrixABP R n 3) :=
    List.ofFn fun p : Fin (n * n) =>
      let ij := finProdFinEquiv.symm p
      ((ofVar ij.1).mul (ofVar ij.2)).mul (ofAffine ⟨0, cubic ij.1 ij.2⟩)
  (show n + terms.length * 2 + 1 = n + 2 * (n * n) + 1 by simp [terms, Nat.mul_comm]) ▸
    (compileQuadratic const lin quad).add (sumUniform terms)

/-- `compileCubic` evaluates exactly to the target cubic polynomial. -/
@[simp, scoped grind =] theorem eval_compileCubic [CommSemiring R] (const : R)
    (lin : Fin n → R) (quad : Fin n → Fin n → R) (cubic : Fin n → Fin n → Fin n → R)
    (x : Fin n → R) :
    (compileCubic const lin quad cubic).eval x =
      const + ∑ i, lin i * x i + ∑ i, ∑ j, quad i j * x i * x j +
        ∑ i, ∑ j, ∑ k, cubic i j k * x i * x j * x k := by
  simp only [compileCubic, eval_cast_dim, eval_add, eval_compileQuadratic, eval_sumUniform,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, eval_mul, eval_ofVar, eval_ofAffine,
    AffineLabel.eval, Algebra.algebraMap_self, RingHom.id_apply, zero_add]
  congr 1
  rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Matrix dimension (`≥ 1`) of the ABP compiled from an arithmetic formula `F`. -/
@[expose] def formulaDim : Formula (arithSignature R) n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 1
  | .gate .add args => (formulaDim (args 0) - 1) + (formulaDim (args 1) - 1) + 1
  | .gate .mul args => formulaDim (args 0) + formulaDim (args 1)

/-- `formulaDim F` is always at least `1`. -/
theorem one_le_formulaDim (F : Formula (arithSignature R) n) : 1 ≤ formulaDim F := by
  induction F with
  | input _ => simp [formulaDim]
  | gate op args ih =>
    cases op with
    | const _ => simp [formulaDim]
    | add => simp [formulaDim]
    | mul =>
      have h0 := ih 0
      simp only [formulaDim]
      omega

scoped grind_pattern one_le_formulaDim => formulaDim F

/-- `formulaDim F` is at most `F.size + 1`. -/
theorem formulaDim_le (F : Formula (arithSignature R) n) : formulaDim F ≤ F.size + 1 := by
  induction F with
  | input _ => simp [formulaDim]
  | gate op args ih =>
    cases op with
    | const _ => simp [formulaDim]
    | add =>
      have h0 := ih 0; have h1 := ih 1
      have hp0 := one_le_formulaDim (args 0); have hp1 := one_le_formulaDim (args 1)
      simp only [formulaDim, Formula.size_gate, arithSignature, Fin.sum_univ_two]
      omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [formulaDim, Formula.size_gate, arithSignature, Fin.sum_univ_two]
      omega

scoped grind_pattern formulaDim_le => formulaDim F

/-- Constructive compilation of an arithmetic formula `F` to a `MatrixABP` of dimension
`formulaDim F ≤ F.size + 1`. -/
@[expose] def compileFormula [CommSemiring R] :
    (F : Formula (arithSignature R) n) → MatrixABP R n (formulaDim F)
  | .input i => ofVar i
  | .gate (.const c) _ => ofConst c
  | .gate .add args =>
    let P0 : MatrixABP R n ((formulaDim (args 0) - 1) + 1) :=
      (Nat.sub_add_cancel (one_le_formulaDim (args 0))).symm ▸ compileFormula (args 0)
    let P1 : MatrixABP R n ((formulaDim (args 1) - 1) + 1) :=
      (Nat.sub_add_cancel (one_le_formulaDim (args 1))).symm ▸ compileFormula (args 1)
    P0.add P1
  | .gate .mul args => (compileFormula (args 0)).mul (compileFormula (args 1))

/-- `compileFormula F` preserves exact evaluation of `F`. -/
@[simp, scoped grind =] theorem eval_compileFormula [CommSemiring R]
    (F : Formula (arithSignature R) n) (x : Fin n → R) :
    (compileFormula F).eval x = F.eval (arithInterpretationWith R id) x := by
  induction F with
  | input i => simp [compileFormula, formulaDim]
  | gate op args ih =>
    cases op with
    | const c => simp [compileFormula, formulaDim, arithInterpretationWith_const]
    | add =>
      simp [compileFormula, formulaDim, eval_cast_dim, eval_add, ih 0, ih 1,
        arithInterpretationWith_add]
    | mul =>
      simp [compileFormula, formulaDim, eval_mul, ih 0, ih 1, arithInterpretationWith_mul]

end MatrixABP

/-! ### Polynomial-size compilation for constant-degree and `arith-NC^0` polynomials -/

private noncomputable def monomialToList {n : ℕ} (μ : Fin n →₀ ℕ) : List (Fin n) :=
  μ.support.toList.flatMap fun i => List.replicate (μ i) i

private theorem prod_map_monomialToList {R : Type u} [CommSemiring R] {n : ℕ}
    (μ : Fin n →₀ ℕ) (x : Fin n → R) :
    ((monomialToList μ).map x).prod = μ.prod fun i k => x i ^ k := by
  have hflat : ∀ (L : List (Fin n)),
      ((L.flatMap fun i => List.replicate (μ i) i).map x).prod =
        (L.map fun i => x i ^ μ i).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih => simp [List.prod_append, ih]
  rw [monomialToList, hflat, Finsupp.prod]
  exact Finset.prod_map_toList μ.support (fun i => x i ^ μ i)

private theorem length_monomialToList {n : ℕ} (μ : Fin n →₀ ℕ) :
    (monomialToList μ).length = μ.sum fun _ k => k := by
  simp only [monomialToList, List.length_flatMap, List.length_replicate, Finsupp.sum]
  exact Finset.sum_map_toList μ.support (fun i => μ i)

/-- **Compilation of `arith-NC^0` / bounded-locality constant-degree polynomials to ABPs**:
every `f : MvPolynomial (Fin n) R` of total degree `≤ d` depending only on variables in `S`
compiles to a `MatrixABP R n (m + 1)` with exact evaluation preservation and matrix dimension
`m + 1 ≤ (S.card + 1) ^ d * d + 1` (constant in `n` whenever `S.card` and `d` are constant). -/
theorem exists_matrixABP_of_vars_subset {R : Type u} [CommSemiring R] {n d : ℕ}
    (f : MvPolynomial (Fin n) R) {S : Finset (Fin n)}
    (hdeg : f.totalDegree ≤ d) (hvars : MvPolynomial.vars f ⊆ S) :
    ∃ (m : ℕ) (P : MatrixABP R n (m + 1)),
      m + 1 ≤ (S.card + 1) ^ d * d + 1 ∧ ∀ x, P.eval x = MvPolynomial.eval x f := by
  let terms : List (R × List (Fin n)) :=
    f.support.toList.map fun μ => (f.coeff μ, monomialToList μ)
  refine ⟨MatrixABP.termsExtra terms, MatrixABP.ofTerms terms, ?_, fun x => ?_⟩
  · have hlen : ∀ t ∈ terms, t.2.length ≤ d := by
      intro t ht
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp ht
      rw [length_monomialToList]
      exact (MvPolynomial.le_totalDegree (Finset.mem_toList.mp hμ)).trans hdeg
    have hcard : terms.length ≤ (S.card + 1) ^ d := by
      simpa [terms, Finset.length_toList] using
        Cslib.ForMathlib.MvPolynomial.card_support_le_of_vars_subset hdeg hvars
    exact Nat.add_le_add_right
      ((MatrixABP.termsExtra_le_of_length_le terms hlen).trans (Nat.mul_le_mul_right d hcard)) 1
  · rw [MatrixABP.eval_ofTerms, MvPolynomial.eval_eq']
    simp only [terms, List.map_map, Function.comp_def, prod_map_monomialToList]
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    exact Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)

/-- **Polynomial-size compilation of constant-degree polynomials to ABPs**: every
`f : MvPolynomial (Fin n) R` of total degree `≤ d` compiles to a `MatrixABP R n (m + 1)` with
matrix dimension `m + 1 ≤ (n + 1) ^ d * d + 1` and exact evaluation preservation. -/
theorem exists_matrixABP_of_totalDegree_le {R : Type u} [CommSemiring R] {n d : ℕ}
    (f : MvPolynomial (Fin n) R) (hdeg : f.totalDegree ≤ d) :
    ∃ (m : ℕ) (P : MatrixABP R n (m + 1)),
      m + 1 ≤ (n + 1) ^ d * d + 1 ∧ ∀ x, P.eval x = MvPolynomial.eval x f := by
  simpa using exists_matrixABP_of_vars_subset f (S := Finset.univ) hdeg (Finset.subset_univ _)

/-! ### Wire-level `ZMod p` ABP encoding (`enc_structure`) -/

/-- Executable wire-level description of a `MatrixABP` over `ZMod modulus` with `numVars` inputs
and matrix dimension `matrixDim` (`matrixDim + 1` vertices). Entry `edges[i][j]` holds
`const :: coeffs` as canonical binary natural residues. -/
structure ABPCode where
  /-- Ring/field modulus `p` (binary `encNat`). -/
  modulus : ℕ
  /-- Number of input variables `n` (unary `encUnary`). -/
  numVars : ℕ
  /-- IK matrix dimension `m`, giving `m + 1` DAG vertices (unary `encUnary`). -/
  matrixDim : ℕ
  /-- Table of affine edge labels `edges[i][j] = const :: [coeff_0, ..., coeff_{n-1}]`. -/
  edges : List (List (List ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ABPCode`: binary `modulus`, unary `numVars`, unary `matrixDim`, and
framed nested binary natural table `edges`. -/
enc_structure encABPCode : ABPCode where
  modulus : encNat,
  numVars : encUnary,
  matrixDim : encUnary,
  edges : (encList (encList (encList encNat)))

namespace ABPCode

/-- Interpret an `ABPCode` record as a `MatrixABP (ZMod c.modulus) c.numVars c.matrixDim`. -/
@[expose] def toMatrixABP (c : ABPCode) : MatrixABP (ZMod c.modulus) c.numVars c.matrixDim where
  edge p :=
    let row := (c.edges.getD p.row.val []).getD p.col.val []
    ⟨(row.getD 0 0 : ZMod c.modulus), fun k => (row.getD (k.val + 1) 0 : ZMod c.modulus)⟩

end ABPCode

/-- Serialize a `MatrixABP (ZMod p) n m` into its canonical wire-level `ABPCode`. -/
@[expose] def MatrixABP.toABPCode {p n m : ℕ} (P : MatrixABP (ZMod p) n m) : ABPCode where
  modulus := p
  numVars := n
  matrixDim := m
  edges := List.ofFn fun i : Fin (m + 1) =>
    List.ofFn fun j : Fin (m + 1) =>
      if h : i < j then
        let l := P.edge ⟨i, j, h⟩
        l.const.val :: List.ofFn fun k : Fin n => (l.coeff k).val
      else
        []

private theorem getD_toABPCode_edges {p n m : ℕ} (P : MatrixABP (ZMod p) n m)
    {i j : Fin (m + 1)} (hij : i < j) :
    (P.toABPCode.edges.getD i.val []).getD j.val [] =
      (P.edge ⟨i, j, hij⟩).const.val ::
        List.ofFn fun k : Fin n => ((P.edge ⟨i, j, hij⟩).coeff k).val := by
  dsimp only [MatrixABP.toABPCode]
  rw [List.getD_ofFn_of_lt _ i.isLt, List.getD_ofFn_of_lt _ j.isLt]
  simp [hij]

/-- Round-trip: decoding `P.toABPCode` recovers `P` exactly for every nonzero modulus `p`. -/
@[simp, scoped grind =] theorem ABPCode.toMatrixABP_toABPCode {p n m : ℕ} [NeZero p]
    (P : MatrixABP (ZMod p) n m) : P.toABPCode.toMatrixABP = P := by
  cases P with
  | mk edge =>
    apply congrArg MatrixABP.mk
    funext ⟨i, j, hij⟩
    have hrow := getD_toABPCode_edges (MatrixABP.mk edge) hij
    change AffineLabel.mk
      ((((MatrixABP.mk edge).toABPCode.edges.getD i.val []).getD j.val []).getD 0 0 : ZMod p)
      (fun k =>
        ((((MatrixABP.mk edge).toABPCode.edges.getD i.val []).getD j.val []).getD (k.val + 1) 0 :
          ZMod p)) = edge ⟨i, j, hij⟩
    rw [hrow]
    cases h : edge ⟨i, j, hij⟩ with
    | mk c coeff =>
      simp only [h, List.getD_cons_zero, ZMod.natCast_zmod_val, List.getD_cons_succ]
      congr 1
      funext k
      rw [List.getD_ofFn_of_lt _ k.isLt, ZMod.natCast_zmod_val]

end Cslib.Circuits.Arithmetic.ABP
