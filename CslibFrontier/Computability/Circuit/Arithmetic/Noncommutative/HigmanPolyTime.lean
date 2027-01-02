/-
Copyright (c) 2026 Swarat Chaudhuri, Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.HigmanTrick
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Polynomial-Time Higman Linearization and Matrix-Evaluation Corank Invariance

Extends `CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.HigmanTrick` with
matrix-evaluation corank/invertibility invariance, homogenization equivalence over infinite fields
(Derksen-Makam, arXiv:1512.03393v1, Lemma 4.2, p. 8), binary encodings `IntFormulaMatrix` and
`IntMatrixTuple`, and the single-pass RPN Schur-complement polynomial-time compiler
`higmanLinearize` with zero coefficient growth.

## Main definitions
* `evalFormulaMatrix`, `evalLinearBlock`, `evalHigmanLinearize`: block-matrix evaluation.
* `IntFormulaMatrix`, `encIntFormulaMatrix`, `IntMatrixTuple`, `encIntMatrixTuple`: structured
  binary encodings for RPN integer formula matrices and integer matrix tuples.
* `formulaDagSize`, `matrixBlockDim`, `matrixAuxDim`, `higmanLinearize`: single-pass RPN compiler.

## Main results
* `rank_evalLinearBlock_of_higman_equiv`, `exists_higman_linearization_corank_eq`,
  `exists_higman_linearization_det_ne_zero_iff`,
  `exists_det_evalLinearBlock_ne_zero_iff_homogeneous`: rank shift `+ k * d`, corank and
  invertibility invariance, and homogenization equivalence (Derksen-Makam, Lemma 4.2).
* `formulaDagSize_le`, `matrixAuxDim_le`, `higmanLinearize_dim_ofMatrix_le`,
  `higmanLinearize_zero_coeff_growth`, `higmanLinearize_entry_abs_le_ofMatrix`,
  `higmanLinearize_wellFormed`, `higmanLinearize_block_unitUpperTri`, `schurComplement_higmanPad`,
  `higmanLinearize_eval_fromBlocks`, `higmanLinearize_schurComplement_equiv`,
  `corank_higmanLinearize_ofMatrix`, `exists_det_higmanLinearize_toMatrices_ne_zero_iff`,
  `higmanLinearize_computableInPolyTime`: polynomial dimension bounds, zero coefficient growth,
  `[[0, U], [V, A]]` structure, Schur-complement equivalence, corank invariance, blow-up bridge,
  and polynomial-time computability ([GargGurvitsOliveiraWigderson2020], Appendix A.1,
  Proposition A.2, pp. 57-59).

## References
* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], FoCM 20(2), 2020, pp. 223-290
  (arXiv:1511.03730v4, Appendix A.1, Prop. A.2, pp. 57-59; `2 × 2` example p. 58).
* H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*,
  arXiv:1512.03393v1, Lemma 4.2, p. 8.
* [G. Higman, *The units of group-rings*][Higman1940], Proc. LMS s2-46(1), 1940, pp. 231-248.
* Builds read-only on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  commit `e4b1e4393aa2c68ced64caf7c6130cd5f0676645`, Apache-2.0):
  `CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/HigmanTrick.lean` (Swarat
  Chaudhuri),
  `CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/RazShpilkaPIT/Formula.lean`
  (Karn Seth, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/FoldBounds.lean`
  (Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Max.lean`
  (Anton Kovsharov, Samuel Schlesinger),
  `CslibFrontier/Computability/PolyTime/LinearAlgebra/RationalElimination.lean` (Samuel
  Schlesinger), `CslibFrontier/Computability/PolyTime/Int/Table.lean` (OpenAI, Samuel
  Schlesinger, Karn Seth, Anton Kovsharov),
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Kronecker.lean` (Karn Seth, Samuel Schlesinger),
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean` (Samuel Schlesinger, Karn Seth, Sam
  McGuire), and `CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`
  (Christian Reitwiessner).
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.Higman

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.LinearAlgebra
open Finset Matrix Turing.MultiTapeTM
open scoped BigOperators Kronecker

/-! ### Block evaluation, corank invariance, and homogenization -/

section MatrixEvaluation
private def flattenBlock {ι κ α β R : Type*} (M : Matrix ι κ (Matrix α β R)) :
    Matrix (ι × α) (κ × β) R := Matrix.of fun p q => M p.1 q.1 p.2 q.2
private theorem flattenBlock_mul {ι κ μ α R : Type*} [Fintype κ] [Fintype α] [Semiring R]
    (M : Matrix ι κ (Matrix α α R)) (N : Matrix κ μ (Matrix α α R)) :
    flattenBlock (M * N) = flattenBlock M * flattenBlock N :=
  Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => by simp [flattenBlock, Matrix.mul_apply, Fintype.sum_prod_type]
private theorem isUnit_flattenBlock {ι α R : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] [Semiring R] {P : Matrix ι ι (Matrix α α R)}
    (hP : IsUnit P) : IsUnit (flattenBlock P) := by
  have hone : flattenBlock (1 : Matrix ι ι (Matrix α α R)) = 1 :=
    Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
      by_cases hi : i = j <;> by_cases ha : a = b <;> simp [flattenBlock, Matrix.one_apply, hi, ha]
  obtain ⟨u, rfl⟩ := hP
  exact ⟨⟨flattenBlock u.val, flattenBlock u.inv,
    by rw [← flattenBlock_mul, u.val_inv, hone], by rw [← flattenBlock_mul, u.inv_val, hone]⟩, rfl⟩

/-- Block-matrix evaluation `Φ(X)` of an `r × c` formula matrix at `d × d` matrices `X`. -/
def evalFormulaMatrix {R : Type*} [Ring R] {r c m d : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) R) : Matrix (Fin r × Fin d) (Fin c × Fin d) R :=
  flattenBlock (Φ.map (evalZ X))
/-- Entrywise formula for `evalFormulaMatrix`. -/
@[simp, scoped grind =] theorem evalFormulaMatrix_apply {R : Type*} [Ring R] {r c m d : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) R) (p : Fin r × Fin d) (q : Fin c × Fin d) :
    evalFormulaMatrix Φ X p q = evalZ X (Φ p.1 q.1) p.2 q.2 := by rfl

/-- Affine-linear block evaluation `A₀ ⊗ I_d + ∑ i, A_i ⊗ X_i` over any ring `R`. -/
def evalLinearBlock {R : Type*} [Ring R] {r c m d : ℕ}
    (A₀ : Matrix (Fin r) (Fin c) ℤ) (A : Fin m → Matrix (Fin r) (Fin c) ℤ)
    (X : Fin m → Matrix (Fin d) (Fin d) R) : Matrix (Fin r × Fin d) (Fin c × Fin d) R :=
  A₀.map (algebraMap ℤ R) ⊗ₖ (1 : Matrix (Fin d) (Fin d) R) +
    ∑ i : Fin m, (A i).map (algebraMap ℤ R) ⊗ₖ X i
/-- Explicit Kronecker expansion of `evalLinearBlock`. -/
theorem evalLinearBlock_eq {R : Type*} [Ring R] {r c m d : ℕ}
    (A₀ : Matrix (Fin r) (Fin c) ℤ) (A : Fin m → Matrix (Fin r) (Fin c) ℤ)
    (X : Fin m → Matrix (Fin d) (Fin d) R) :
    evalLinearBlock A₀ A X = A₀.map (algebraMap ℤ R) ⊗ₖ (1 : Matrix (Fin d) (Fin d) R) +
      ∑ i : Fin m, (A i).map (algebraMap ℤ R) ⊗ₖ X i := by rfl
/-- Entrywise formula for `evalLinearBlock`. -/
@[simp, scoped grind =] theorem evalLinearBlock_apply {R : Type*} [Ring R] {r c m d : ℕ}
    (A₀ : Matrix (Fin r) (Fin c) ℤ) (A : Fin m → Matrix (Fin r) (Fin c) ℤ)
    (X : Fin m → Matrix (Fin d) (Fin d) R) (p : Fin r × Fin d) (q : Fin c × Fin d) :
    evalLinearBlock A₀ A X p q =
      algebraMap ℤ R (A₀ p.1 q.1) * (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 +
        ∑ i : Fin m, algebraMap ℤ R (A i p.1 q.1) * X i p.2 q.2 := by
  simp [evalLinearBlock, Matrix.kroneckerMap_apply]

private theorem flattenBlock_higmanPad_rank {K : Type*} [Field K] {r c k d : ℕ}
    (M : Matrix (Fin r) (Fin c) (Matrix (Fin d) (Fin d) K)) :
    (flattenBlock (higmanPad M k)).rank = (flattenBlock M).rank + k * d := by
  let eL := (Equiv.sumProdDistrib (Fin r) (Fin k) (Fin d)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d)))
  let eR := (Equiv.sumProdDistrib (Fin c) (Fin k) (Fin d)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d)))
  have hsub : (flattenBlock (higmanPad M k)).submatrix eL eR =
      fromBlocks (flattenBlock M) 0 0 (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) K) :=
    Matrix.ext fun p q => by
      rcases p with ⟨i, a⟩ | ⟨t, a⟩ <;> rcases q with ⟨j, b⟩ | ⟨s, b⟩ <;>
        solve
        | simp [eL, eR, flattenBlock, higmanPad]
        | (by_cases hts : t = s <;> by_cases hab : a = b <;>
            simp [eL, eR, flattenBlock, higmanPad, hts, hab])
  rw [← Matrix.rank_submatrix (flattenBlock (higmanPad M k)) eL eR, hsub,
    Matrix.rank_fromBlocks_zero_zero, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

section HigmanEquiv
variable {K : Type*} [Field K] {r c m k d : ℕ}
  {Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)}
  {A₀ : Matrix (Fin (r + k)) (Fin (c + k)) ℤ} {A : Fin m → Matrix (Fin (r + k)) (Fin (c + k)) ℤ}
  {X : Fin m → Matrix (Fin d) (Fin d) K}
  {P : Matrix (Fin (r + k)) (Fin (r + k)) (Matrix (Fin d) (Fin d) K)}
  {Q : Matrix (Fin (c + k)) (Fin (c + k)) (Matrix (Fin d) (Fin d) K)}

/-- **Exact rank-shift invariance for any Higman linearization**: `P * (Φ(X) ⊕ I_k) * Q = L(X)`
gives `(evalLinearBlock A₀ A X).rank = (evalFormulaMatrix Φ X).rank + k * d`. -/
theorem rank_evalLinearBlock_of_higman_equiv (hP : IsUnit P) (hQ : IsUnit Q)
    (hEq : ∀ e f, (P * higmanPad (Φ.map (evalZ X)) k * Q) e f =
      algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A₀ e f) +
        ∑ i, algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A i e f) * X i) :
    (evalLinearBlock A₀ A X).rank = (evalFormulaMatrix Φ X).rank + k * d := by
  have hflat : flattenBlock P * flattenBlock (higmanPad (Φ.map (evalZ X)) k) * flattenBlock Q =
      evalLinearBlock A₀ A X := by
    rw [← flattenBlock_mul, ← flattenBlock_mul]
    ext ⟨e, a⟩ ⟨f, b⟩
    have hm : ∀ (z : ℤ) (Y : Matrix (Fin d) (Fin d) K),
        (algebraMap ℤ (Matrix (Fin d) (Fin d) K) z * Y) a b = algebraMap ℤ K z * Y a b :=
      fun z Y => by
        rw [eq_intCast, Matrix.mul_apply, Finset.sum_eq_single a] <;>
          simp +contextual [Matrix.intCast_apply, Ne.symm]
    have hz : ∀ z : ℤ, (algebraMap ℤ (Matrix (Fin d) (Fin d) K) z) a b =
        algebraMap ℤ K z * (1 : Matrix (Fin d) (Fin d) K) a b := fun z => by
      by_cases h : a = b <;> simp [eq_intCast, Matrix.intCast_apply, Matrix.one_apply, h]
    simp only [flattenBlock, Matrix.of_apply, hEq e f, Matrix.add_apply, Matrix.sum_apply,
      hz, hm, evalLinearBlock_apply]
  rw [← hflat,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_flattenBlock hQ)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_flattenBlock hP)),
    flattenBlock_higmanPad_rank]
  rfl
/-- Row and column corank invariance deduced from `rank_evalLinearBlock_of_higman_equiv`. -/
theorem corank_evalLinearBlock_of_higman_equiv (hP : IsUnit P) (hQ : IsUnit Q)
    (hEq : ∀ e f, (P * higmanPad (Φ.map (evalZ X)) k * Q) e f =
      algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A₀ e f) +
        ∑ i, algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A i e f) * X i) :
    (r + k) * d - (evalLinearBlock A₀ A X).rank = r * d - (evalFormulaMatrix Φ X).rank ∧
      (c + k) * d - (evalLinearBlock A₀ A X).rank = c * d - (evalFormulaMatrix Φ X).rank := by
  have hr := rank_evalLinearBlock_of_higman_equiv hP hQ hEq
  rw [hr, Nat.add_mul, Nat.add_mul]
  exact ⟨by omega, by omega⟩
/-- Square invertibility equivalence deduced from `rank_evalLinearBlock_of_higman_equiv`. -/
theorem det_evalLinearBlock_ne_zero_iff_of_higman_equiv {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) (Formula (arithSignature ℤ) m)}
    {A₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℤ} {A : Fin m → Matrix (Fin (n + k)) (Fin (n + k)) ℤ}
    {P Q : Matrix (Fin (n + k)) (Fin (n + k)) (Matrix (Fin d) (Fin d) K)}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hEq : ∀ e f, (P * higmanPad (Φ.map (evalZ X)) k * Q) e f =
      algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A₀ e f) +
        ∑ i, algebraMap ℤ (Matrix (Fin d) (Fin d) K) (A i e f) * X i) :
    (evalLinearBlock A₀ A X).det ≠ 0 ↔ (evalFormulaMatrix Φ X).det ≠ 0 := by
  rw [Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card,
    Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    rank_evalLinearBlock_of_higman_equiv hP hQ hEq, Nat.add_mul]
  omega
end HigmanEquiv
universe u

/-- **Matrix-evaluation corank invariance for `exists_higman_linearization`**
([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2, pp. 57-59). -/
theorem exists_higman_linearization_corank_eq {r c m : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s) (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    ∃ (A₀ : Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ)
      (A : Fin m → Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ (s * max M 1 : ℕ)) ∧ (∀ i e f, |A i e f| ≤ (s * max M 1 : ℕ)) ∧
      ∀ {K : Type u} [Field K] {d : ℕ} (X : Fin m → Matrix (Fin d) (Fin d) K),
        (evalLinearBlock A₀ A X).rank = (evalFormulaMatrix Φ X).rank + mulCount Φ * d ∧
        (r + mulCount Φ) * d - (evalLinearBlock A₀ A X).rank =
          r * d - (evalFormulaMatrix Φ X).rank ∧
        (c + mulCount Φ) * d - (evalLinearBlock A₀ A X).rank =
          c * d - (evalFormulaMatrix Φ X).rank := by
  obtain ⟨A₀, A, hA₀, hA, hPQ⟩ := exists_higman_linearization.{u} Φ hs hM
  exact ⟨A₀, A, hA₀, hA, fun {K} _ {d} X =>
    let ⟨_, _, hP, hQ, hEq⟩ := hPQ (R := Matrix (Fin d) (Fin d) K) X
    ⟨rank_evalLinearBlock_of_higman_equiv hP hQ hEq,
      corank_evalLinearBlock_of_higman_equiv hP hQ hEq⟩⟩

/-- **Matrix-evaluation invertibility invariance for `exists_higman_linearization`**. -/
theorem exists_higman_linearization_det_ne_zero_iff {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s) (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    ∃ (A₀ : Matrix (Fin (n + mulCount Φ)) (Fin (n + mulCount Φ)) ℤ)
      (A : Fin m → Matrix (Fin (n + mulCount Φ)) (Fin (n + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ (s * max M 1 : ℕ)) ∧ (∀ i e f, |A i e f| ≤ (s * max M 1 : ℕ)) ∧
      ∀ {K : Type u} [Field K] {d : ℕ} (X : Fin m → Matrix (Fin d) (Fin d) K),
        (evalLinearBlock A₀ A X).det ≠ 0 ↔ (evalFormulaMatrix Φ X).det ≠ 0 := by
  obtain ⟨A₀, A, hA₀, hA, hPQ⟩ := exists_higman_linearization.{u} Φ hs hM
  exact ⟨A₀, A, hA₀, hA, fun {K} _ {d} X =>
    let ⟨_, _, hP, hQ, hEq⟩ := hPQ (R := Matrix (Fin d) (Fin d) K) X
    det_evalLinearBlock_ne_zero_iff_of_higman_equiv hP hQ hEq⟩

/-- **Homogenization equivalence over infinite fields** (Derksen-Makam, arXiv:1512.03393v1,
Lemma 4.2, p. 8): `A₀ ⊗ I_d + ∑ A_i ⊗ X_i` has an invertible evaluation `X` iff its
homogenization `A₀ ⊗ T₀ + ∑ A_i ⊗ T_i` has an invertible evaluation `(T₀, T)`. -/
theorem exists_det_evalLinearBlock_ne_zero_iff_homogeneous {K : Type*} [Field K] [Infinite K]
    {n m d : ℕ} (A₀ : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K) :
    (∃ X : Fin m → Matrix (Fin d) (Fin d) K,
      (A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) + ∑ i, A i ⊗ₖ X i).det ≠ 0) ↔
    (∃ (T₀ : Matrix (Fin d) (Fin d) K) (T : Fin m → Matrix (Fin d) (Fin d) K),
      (A₀ ⊗ₖ T₀ + ∑ i, A i ⊗ₖ T i).det ≠ 0) := by
  classical
  refine ⟨fun ⟨X, hX⟩ => ⟨1, X, hX⟩, fun ⟨T₀, T, hM⟩ => ?_⟩
  let T₀P : Matrix (Fin d) (Fin d) (Polynomial K) :=
    T₀.map Polynomial.C - (Polynomial.X : Polynomial K) • 1
  let p : Polynomial K := T₀P.det
  let q : Polynomial K :=
    (A₀.map Polynomial.C ⊗ₖ T₀P + ∑ i, (A i).map Polynomial.C ⊗ₖ (T i).map Polynomial.C).det
  have hp_ne : p ≠ 0 := by
    rw [show p = (-T₀.charmatrix).det from congrArg Matrix.det <| Matrix.ext fun a b => by
        by_cases h : a = b <;> simp [T₀P, Matrix.charmatrix, h], Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (by norm_num)) (Matrix.charpoly_monic T₀).ne_zero
  have heval_p (t : K) : p.eval t = (T₀ - t • (1 : Matrix (Fin d) (Fin d) K)).det :=
    (RingHom.map_det (Polynomial.evalRingHom t) T₀P).trans <|
      congrArg Matrix.det (Matrix.ext fun a b => by by_cases h : a = b <;> simp [T₀P, h])
  have heval_q (t : K) : q.eval t =
      (A₀ ⊗ₖ (T₀ - t • (1 : Matrix (Fin d) (Fin d) K)) + ∑ i, A i ⊗ₖ T i).det :=
    (RingHom.map_det (Polynomial.evalRingHom t) _).trans <| congrArg Matrix.det <|
      Matrix.ext fun ⟨_, a⟩ ⟨_, b⟩ => by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, map_add, map_sum, Polynomial.coe_evalRingHom]
        by_cases h : a = b <;> simp [T₀P, h]
  have hq_ne : q ≠ 0 := fun hq0 => hM (by simpa [hq0] using (heval_q 0).symm)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (p * q).roots.toFinset
  have hpq : (T₀ - t • (1 : Matrix (Fin d) (Fin d) K)).det ≠ 0 ∧
      (A₀ ⊗ₖ (T₀ - t • (1 : Matrix (Fin d) (Fin d) K)) + ∑ i, A i ⊗ₖ T i).det ≠ 0 := by
    rw [← heval_p t, ← heval_q t, ← mul_ne_zero_iff, ← Polynomial.eval_mul]
    exact fun h0 =>
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hp_ne hq_ne)).mpr h0))
  set T₀' := T₀ - t • (1 : Matrix (Fin d) (Fin d) K)
  refine ⟨fun i => T i * T₀'⁻¹, ?_⟩
  rw [show A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) + ∑ i, A i ⊗ₖ (T i * T₀'⁻¹) =
      (A₀ ⊗ₖ T₀' + ∑ i, A i ⊗ₖ T i) * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ T₀'⁻¹) by
    rw [Matrix.add_mul, Finset.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv T₀' (isUnit_iff_ne_zero.mpr hpq.1)]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]), Matrix.det_mul, Matrix.det_kronecker,
    det_one, one_pow, one_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin]
  exact mul_ne_zero hpq.2 (pow_ne_zero n (inv_ne_zero hpq.1))
end MatrixEvaluation

/-! ### Serialized integer formula matrices and matrix tuples -/

section Encodings
/-- Encoding of an integer postfix formula token `NoncommFormulaToken ℤ` (`kind` and `varIdx` in
unary via `encUnary`; `coeff` in binary via `encIntBin`). -/
abbrev encIntFormulaToken : NoncommFormulaToken ℤ ↪ List Bool :=
  encNoncommFormulaTokenWith ℤ encIntBin
/-- Encoding of an RPN token sequence for an integer non-commutative formula (`kind` and `varIdx`
in unary via `encUnary`; `coeff` in binary via `encIntBin`). -/
abbrev encIntFormulaRPN : List (NoncommFormulaToken ℤ) ↪ List Bool :=
  encNoncommFormulaRPNWith ℤ encIntBin
/-- Framed row-major encoding of a matrix of integer RPN formula token sequences. -/
abbrev encIntFormulaEntries : List (List (List (NoncommFormulaToken ℤ))) ↪ List Bool :=
  encList (encList encIntFormulaRPN)

/-- Matrix of integer non-commutative formulas serialized as RPN token streams (`encUnary` dims). -/
@[ext] structure IntFormulaMatrix where
  /-- Declared row count. -/ numRows : ℕ
  /-- Declared column count. -/ numCols : ℕ
  /-- Declared variable count. -/ numVars : ℕ
  /-- Row-major matrix of RPN token lists. -/
  entries : List (List (List (NoncommFormulaToken ℤ)))
  deriving Repr, DecidableEq
/-- Structured encoding of `IntFormulaMatrix`. -/
enc_structure encIntFormulaMatrix : IntFormulaMatrix where
  numRows : encUnary, numCols : encUnary, numVars : encUnary, entries : encIntFormulaEntries

/-- Tuple of integer `IntTable` matrices with shared declared square dimension `dim`. -/
@[ext] structure IntMatrixTuple where
  /-- Declared square matrix dimension. -/ dim : ℕ
  /-- Integer coefficient matrices `[L₀, L₁, …, L_m]`. -/ matrices : List IntTable
  deriving Repr, DecidableEq
/-- Structured encoding of `IntMatrixTuple`. -/
enc_structure encIntMatrixTuple : IntMatrixTuple where
  dim : encUnary, matrices : (encList IntTable.enc)

namespace IntFormulaMatrix
/-- Lookup the RPN token list at `(i, j)`, defaulting to `[]` out of bounds. -/
def entryTokens (M : IntFormulaMatrix) (i j : ℕ) : List (NoncommFormulaToken ℤ) :=
  (M.entries.getD i []).getD j []
/-- Defining equation for `IntFormulaMatrix.entryTokens`. -/
@[scoped grind =] theorem entryTokens_eq (M : IntFormulaMatrix) (i j : ℕ) :
    M.entryTokens i j = (M.entries.getD i []).getD j [] := by rfl
section OfMatrix
variable {r c m : ℕ} (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
/-- Serialize a formula matrix via `Formula.toRPN`. -/
def ofMatrix : IntFormulaMatrix :=
  ⟨r, c, m, List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => (Φ i j).toRPN⟩
/-- Defining equation for `IntFormulaMatrix.ofMatrix`. -/
theorem ofMatrix_eq : ofMatrix Φ =
    ⟨r, c, m, List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => (Φ i j).toRPN⟩ := by rfl
/-- `ofMatrix Φ` preserves `numRows`. -/
@[simp, scoped grind =] theorem numRows_ofMatrix : (ofMatrix Φ).numRows = r := by rfl
/-- `ofMatrix Φ` preserves `numCols`. -/
@[simp, scoped grind =] theorem numCols_ofMatrix : (ofMatrix Φ).numCols = c := by rfl
/-- `ofMatrix Φ` preserves `numVars`. -/
@[simp, scoped grind =] theorem numVars_ofMatrix : (ofMatrix Φ).numVars = m := by rfl
/-- In-bounds RPN lookup on `ofMatrix Φ` recovers `(Φ i j).toRPN`. -/
@[simp, scoped grind =] theorem entryTokens_ofMatrix (i : Fin r) (j : Fin c) :
    (ofMatrix Φ).entryTokens i.val j.val = (Φ i j).toRPN := by
  simp [entryTokens, ofMatrix, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
/-- Rectangular shape invariant for an `IntFormulaMatrix`. -/
def WellFormed (M : IntFormulaMatrix) : Prop :=
  M.entries.length = M.numRows ∧ ∀ row ∈ M.entries, row.length = M.numCols
/-- Defining equivalence for `IntFormulaMatrix.WellFormed`. -/
@[simp, scoped grind =] theorem wellFormed_iff (M : IntFormulaMatrix) :
    M.WellFormed ↔ M.entries.length = M.numRows ∧ ∀ row ∈ M.entries, row.length = M.numCols := by
  rfl
/-- Every matrix serialized via `ofMatrix` is `WellFormed`. -/
theorem wellFormed_ofMatrix : (ofMatrix Φ).WellFormed :=
  ⟨by simp [ofMatrix], fun _ h => (List.mem_ofFn.mp h).elim fun _ heq => by simp [← heq]⟩
end OfMatrix
/-- `IntFormulaMatrix.ofMatrix` is injective on formula matrices of fixed dimensions. -/
theorem ofMatrix_injective {r c m : ℕ} :
    Function.Injective (ofMatrix (r := r) (c := c) (m := m)) :=
  fun _ _ h => Matrix.ext fun i j => Formula.toRPN_injective <| by
    simpa only [entryTokens_ofMatrix] using congrArg (fun M => M.entryTokens i.val j.val) h
end IntFormulaMatrix

namespace IntMatrixTuple
variable (T : IntMatrixTuple)
/-- Read the `k`-th matrix of `T` as an `r × c` integer matrix (defaulting to `0`). -/
def coeffMatrix (r c k : ℕ) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => (T.matrices.getD k ⟨0, 0, []⟩).entry i.val j.val
/-- Entrywise formula for `IntMatrixTuple.coeffMatrix`. -/
@[simp, scoped grind =] theorem coeffMatrix_apply (r c k : ℕ) (i : Fin r) (j : Fin c) :
    T.coeffMatrix r c k i j = (T.matrices.getD k ⟨0, 0, []⟩).entry i.val j.val := by rfl
/-- Interpret `T` as `T.matrices.length` matrices of size `T.dim × T.dim` over `R`. -/
def toMatrices (R : Type*) [Ring R] : Fin T.matrices.length → Matrix (Fin T.dim) (Fin T.dim) R :=
  fun k => Matrix.of fun i j => algebraMap ℤ R ((T.matrices[k]).entry i.val j.val)
/-- Entrywise formula for `IntMatrixTuple.toMatrices`. -/
@[simp, scoped grind =] theorem toMatrices_apply (R : Type*) [Ring R]
    (k : Fin T.matrices.length) (i j : Fin T.dim) :
    T.toMatrices R k i j = algebraMap ℤ R ((T.matrices[k]).entry i.val j.val) := by rfl
/-- `toMatrices` agrees with mapping `algebraMap ℤ R` over `coeffMatrix T.dim T.dim`. -/
theorem toMatrices_eq_map_coeffMatrix (R : Type*) [Ring R] (k : Fin T.matrices.length) :
    T.toMatrices R k = (T.coeffMatrix T.dim T.dim k.val).map (algebraMap ℤ R) :=
  Matrix.ext fun _ _ => by simp
/-- Square well-formedness invariant for an `IntMatrixTuple`. -/
def WellFormed : Prop :=
  ∀ M ∈ T.matrices, M.WellFormed ∧ M.numRows = T.dim ∧ M.numCols = T.dim
/-- Defining equivalence for `IntMatrixTuple.WellFormed`. -/
@[simp, scoped grind =] theorem wellFormed_iff :
    T.WellFormed ↔ ∀ M ∈ T.matrices, M.WellFormed ∧ M.numRows = T.dim ∧ M.numCols = T.dim := by rfl
end IntMatrixTuple
end Encodings

/-! ### Single-pass RPN Schur-complement linearizer -/

section CompilerDefs
section FormulaDims
variable {m : ℕ}
/-- Vertex count allocated by `higmanLinearize` for a single formula. -/
def formulaDagSize : Formula (arithSignature ℤ) m → ℕ
  | .input _ => 3
  | .gate (.const _) _ => 3
  | .gate .add args => formulaDagSize (args 0) + formulaDagSize (args 1)
  | .gate .mul args => formulaDagSize (args 0) + formulaDagSize (args 1)
/-- `formulaDagSize` on an input leaf. -/
@[simp, scoped grind =] theorem formulaDagSize_input (i : Fin m) :
    formulaDagSize (Formula.input i : Formula (arithSignature ℤ) m) = 3 := by rfl
/-- `formulaDagSize` on a constant leaf. -/
@[simp, scoped grind =] theorem formulaDagSize_const (c : ℤ)
    (args : Fin 0 → Formula (arithSignature ℤ) m) :
    formulaDagSize (Formula.gate (σ := arithSignature ℤ) (.const c) args) = 3 := by rfl
/-- `formulaDagSize` on an addition gate. -/
@[simp, scoped grind =] theorem formulaDagSize_add (args : Fin 2 → Formula (arithSignature ℤ) m) :
    formulaDagSize (Formula.gate (σ := arithSignature ℤ) .add args) =
      formulaDagSize (args 0) + formulaDagSize (args 1) := by rfl
/-- `formulaDagSize` on a multiplication gate. -/
@[simp, scoped grind =] theorem formulaDagSize_mul (args : Fin 2 → Formula (arithSignature ℤ) m) :
    formulaDagSize (Formula.gate (σ := arithSignature ℤ) .mul args) =
      formulaDagSize (args 0) + formulaDagSize (args 1) := by rfl
/-- Every formula receives at least `3` vertices (`3 ≤ formulaDagSize F`). -/
theorem three_le_formulaDagSize (F : Formula (arithSignature ℤ) m) : 3 ≤ formulaDagSize F := by
  induction F with
  | input _ => exact le_rfl
  | gate op _ ih => cases op with
    | const _ => exact le_rfl
    | add | mul => exact le_trans (ih 0) (Nat.le_add_right _ _)
scoped grind_pattern three_le_formulaDagSize => formulaDagSize F
/-- Linear upper bound on `formulaDagSize`: at most `3 * (F.leafSize + F.size)`. -/
theorem formulaDagSize_le (F : Formula (arithSignature ℤ) m) :
    formulaDagSize F ≤ 3 * (F.leafSize + F.size) := by
  induction F with
  | input _ => simp
  | gate op _ ih => cases op with
    | const _ => simp
    | add | mul =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [formulaDagSize, Formula.leafSize_gate, Formula.size_gate, Fin.sum_univ_two]
      omega

variable {r c : ℕ} (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
/-- Uniform per-cell block size `B ≥ 3` used by `higmanLinearize` on `Φ`. -/
def matrixBlockDim : ℕ :=
  max 3 (Finset.univ.sup fun p : Fin r × Fin c => formulaDagSize (Φ p.1 p.2))
/-- Defining equation for `matrixBlockDim`. -/
@[scoped grind =] theorem matrixBlockDim_eq : matrixBlockDim Φ =
    max 3 (Finset.univ.sup fun p : Fin r × Fin c => formulaDagSize (Φ p.1 p.2)) := by rfl
/-- `matrixBlockDim Φ` is always at least `3`. -/
theorem three_le_matrixBlockDim : 3 ≤ matrixBlockDim Φ := le_max_left 3 _
scoped grind_pattern three_le_matrixBlockDim => matrixBlockDim Φ
/-- Every entry's `formulaDagSize` is bounded by `matrixBlockDim Φ`. -/
theorem formulaDagSize_le_matrixBlockDim (i : Fin r) (j : Fin c) :
    formulaDagSize (Φ i j) ≤ matrixBlockDim Φ :=
  le_max_of_le_right (Finset.le_sup (f := fun p : Fin r × Fin c => formulaDagSize (Φ p.1 p.2))
    (Finset.mem_univ (i, j)))
/-- Total auxiliary Schur-complement block dimension `r * c * matrixBlockDim Φ`. -/
def matrixAuxDim : ℕ := r * c * matrixBlockDim Φ
/-- Defining equation for `matrixAuxDim`. -/
@[scoped grind =] theorem matrixAuxDim_eq : matrixAuxDim Φ = r * c * matrixBlockDim Φ := by rfl
/-- Polynomial upper bound on `matrixAuxDim Φ` when every entry has `leafSize + size ≤ s`. -/
theorem matrixAuxDim_le {s : ℕ} (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s) :
    matrixAuxDim Φ ≤ r * c * max 3 (3 * s) :=
  Nat.mul_le_mul_left _ <| max_le_max_left 3 <| Finset.sup_le fun p _ =>
    (formulaDagSize_le (Φ p.1 p.2)).trans (Nat.mul_le_mul_left 3 (hs p.1 p.2))
end FormulaDims

private structure LinearCell where
  tag : ℕ
  varIdx : ℕ
  coeff : ℤ
  deriving Repr, DecidableEq
private enc_structure encLinearCell : LinearCell where
  tag : encUnary, varIdx : encUnary, coeff : encIntBin
private structure LinearDag where
  size : ℕ
  rows : List (List LinearCell)
  deriving Repr, DecidableEq
private enc_structure encLinearDag : LinearDag where
  size : encUnary, rows : (encList (encList encLinearCell))

private def zeroCell : LinearCell := ⟨0, 0, 0⟩
private def constCell (c : ℤ) : LinearCell := ⟨1, 0, c⟩
private def varCell (v : ℕ) : LinearCell := ⟨2, v, 0⟩
private def dagCell (G : LinearDag) (i j : ℕ) : LinearCell := (G.rows.getD i []).getD j zeroCell
private def cellCoeff (k : ℕ) (c : LinearCell) : ℤ :=
  if k == 0 then (if c.tag == 1 then c.coeff else 0)
  else if c.tag == 2 && c.varIdx == k - 1 then 1 else 0
private def dagOfLeaf (cell : LinearCell) : LinearDag :=
  ⟨3, [[zeroCell, constCell 1, zeroCell], [zeroCell, zeroCell, cell],
       [zeroCell, zeroCell, zeroCell]]⟩
private def dagBinCell (isAdd : Bool) (G₁ G₂ : LinearDag) (i j : ℕ) : LinearCell :=
  if i < G₁.size then
    if j < G₁.size then dagCell G₁ i j
    else if isAdd && i == 0 && j == G₁.size then constCell (-1)
    else if i + 1 == G₁.size && j == G₁.size + (if isAdd then G₂.size - 1 else 0) then
      constCell (-1)
    else zeroCell
  else if G₁.size ≤ j then dagCell G₂ (i - G₁.size) (j - G₁.size) else zeroCell
private def dagBin (isAdd : Bool) (G₁ G₂ : LinearDag) : LinearDag :=
  let n := G₁.size + G₂.size
  ⟨n, (List.range n).map fun i => (List.range n).map fun j => dagBinCell isAdd G₁ G₂ i j⟩
private def higmanRpnStep (stk : List LinearDag) (tok : NoncommFormulaToken ℤ) : List LinearDag :=
  let d := dagOfLeaf (constCell 0)
  if tok.kind == 0 then dagOfLeaf (varCell tok.varIdx) :: stk
  else if tok.kind == 1 then dagOfLeaf (constCell tok.coeff) :: stk
  else if !stk.isEmpty then
    if !stk.tail.isEmpty then
      dagBin (tok.kind == 2) (stk.tail.headD d) (stk.headD d) :: stk.tail.tail
    else stk
  else stk
private def compileFormulaRPN (toks : List (NoncommFormulaToken ℤ)) : LinearDag :=
  (toks.foldl higmanRpnStep []).headD (dagOfLeaf (constCell 0))
private def compiledRows (M : IntFormulaMatrix) : List (List LinearDag) :=
  (List.range M.numRows).map fun i =>
    (List.range M.numCols).map fun j => compileFormulaRPN (M.entryTokens i j)
private def blockSize (dags : List (List LinearDag)) : ℕ :=
  ((dags.flatten).map fun G => G.size).foldl max 3
private def linearizedEntry (M : IntFormulaMatrix) (dags : List (List LinearDag))
    (B k e f : ℕ) : ℤ :=
  if e < M.numRows then
    if f < M.numCols then 0
    else if k == 0 then
      if (f - M.numCols) / B / M.numCols == e && (f - M.numCols) % B == 0 then -1 else 0
    else 0
  else if f < M.numCols then
    if k == 0 then
      let G := (dags.getD ((e - M.numRows) / B / M.numCols) []).getD
        ((e - M.numRows) / B % M.numCols) (dagOfLeaf (constCell 0))
      if (e - M.numRows) / B % M.numCols == f && (e - M.numRows) % B + 1 == G.size then 1 else 0
    else 0
  else if e - M.numRows == f - M.numCols then (if k == 0 then 1 else 0)
  else if (e - M.numRows) / B == (f - M.numCols) / B &&
      (e - M.numRows) % B < (f - M.numCols) % B then
    let G := (dags.getD ((e - M.numRows) / B / M.numCols) []).getD
      ((e - M.numRows) / B % M.numCols) (dagOfLeaf (constCell 0))
    cellCoeff k (dagCell G ((e - M.numRows) % B) ((f - M.numCols) % B))
  else 0

/-- **Single-pass RPN Schur-complement Higman linearizer**
([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2, pp. 57-59): compiles each
entry of `M : IntFormulaMatrix` in one `List.foldl` pass and emits `[L₀, L₁, …, L_m]` of
`[[0, U], [V, A]]` with unit-upper-triangular `A` and zero coefficient growth. -/
def higmanLinearize (M : IntFormulaMatrix) : IntMatrixTuple :=
  let dags := compiledRows M
  let B := blockSize dags
  let aux := M.numRows * M.numCols * B
  let d := max M.numRows M.numCols + aux
  ⟨d, (List.range (M.numVars + 1)).map fun k =>
    Cslib.RowTable.tabulate (M.numRows + aux) (M.numCols + aux) (linearizedEntry M dags B k)⟩
/-- Affine block evaluation of `higmanLinearize (IntFormulaMatrix.ofMatrix Φ)` at `X`. -/
def evalHigmanLinearize {R : Type*} [Ring R] {r c m d : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (r + matrixAuxDim Φ) × Fin d) (Fin (c + matrixAuxDim Φ) × Fin d) R :=
  let T := higmanLinearize (IntFormulaMatrix.ofMatrix Φ)
  evalLinearBlock (T.coeffMatrix (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) 0)
    (fun t : Fin m => T.coeffMatrix (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) (t.val + 1)) X
/-- Defining equation for `evalHigmanLinearize`. -/
@[simp, scoped grind =] theorem evalHigmanLinearize_eq {R : Type*} [Ring R] {r c m d : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) R) :
    evalHigmanLinearize Φ X = evalLinearBlock
      ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
        (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) 0)
      (fun t : Fin m => (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
        (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) (t.val + 1)) X := by rfl
/-- `higmanLinearize M` always emits `M.numVars + 1` matrices (`[L₀, L₁, …, L_m]`). -/
@[simp, scoped grind =] theorem higmanLinearize_matrices_length (M : IntFormulaMatrix) :
    (higmanLinearize M).matrices.length = M.numVars + 1 := by simp [higmanLinearize]
/-- Every matrix emitted by `higmanLinearize M` is a well-formed `IntTable`. -/
theorem higmanLinearize_table_wellFormed (M : IntFormulaMatrix) {T : IntTable}
    (hT : T ∈ (higmanLinearize M).matrices) : T.WellFormed := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
  exact Cslib.RowTable.wellFormed_tabulate _ _ _
end CompilerDefs

/-! ### Structural properties, zero coefficient growth, and Schur-complement equivalence -/

section CompilerCorrectness
private def formulaDag {m : ℕ} : Formula (arithSignature ℤ) m → LinearDag
  | .input v => dagOfLeaf (varCell v.val)
  | .gate (.const c) _ => dagOfLeaf (constCell c)
  | .gate .add args => dagBin true (formulaDag (args 0)) (formulaDag (args 1))
  | .gate .mul args => dagBin false (formulaDag (args 0)) (formulaDag (args 1))
private theorem compileFormulaRPN_toRPN {m : ℕ} (F : Formula (arithSignature ℤ) m) :
    compileFormulaRPN F.toRPN = formulaDag F := by
  have hfold : ∀ (E : Formula (arithSignature ℤ) m) stk,
      E.toRPN.foldl higmanRpnStep stk = formulaDag E :: stk := fun E => by
    induction E with
    | input _ => exact fun _ => rfl
    | gate op _ ih =>
      intro stk
      cases op with
      | const _ => rfl
      | add | mul =>
        simp only [Formula.toRPN, List.foldl_append, ih 0, ih 1, formulaDag]
        rfl
  simp [compileFormulaRPN, hfold]
private theorem formulaDag_size {m : ℕ} (F : Formula (arithSignature ℤ) m) :
    (formulaDag F).size = formulaDagSize F := by
  induction F with
  | input _ => rfl
  | gate op _ ih => cases op with
    | const _ => rfl
    | add | mul => simp [formulaDag, dagBin, ih 0, ih 1]
private theorem blockSize_ofMatrix {r c m : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    blockSize (compiledRows (IntFormulaMatrix.ofMatrix Φ)) = matrixBlockDim Φ := by
  have hle : ∀ (init B : ℕ) (l : List ℕ), l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ l, x ≤ B :=
    fun init B l => by
      induction l generalizing init with
      | nil => simp
      | cons a t ih =>
        rw [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
        tauto
  unfold blockSize matrixBlockDim
  refine le_antisymm ((hle 3 _ _).mpr ⟨le_max_left 3 _, fun x hx => ?_⟩)
    (max_le ((hle 3 _ _).mp le_rfl).1 (Finset.sup_le fun p _ => ?_))
  · simp only [compiledRows, List.mem_map, List.mem_flatten, List.mem_range,
      IntFormulaMatrix.numRows_ofMatrix, IntFormulaMatrix.numCols_ofMatrix] at hx
    obtain ⟨_, ⟨_, ⟨i, hi, rfl⟩, hGm⟩, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hGm
    have hj' : j < c := List.mem_range.mp hj
    rw [IntFormulaMatrix.entryTokens_ofMatrix Φ ⟨i, hi⟩ ⟨j, hj'⟩, compileFormulaRPN_toRPN,
      formulaDag_size]
    exact le_max_of_le_right (Finset.le_sup
      (f := fun p : Fin r × Fin c => formulaDagSize (Φ p.1 p.2))
      (Finset.mem_univ (⟨i, hi⟩, ⟨j, hj'⟩)))
  · exact ((hle 3 _ _).mp le_rfl).2 _ <| by
      simp only [compiledRows, List.mem_map, List.mem_flatten, List.mem_range,
        IntFormulaMatrix.numRows_ofMatrix, IntFormulaMatrix.numCols_ofMatrix]
      exact ⟨_, ⟨_, ⟨p.1.val, p.1.isLt, rfl⟩, List.mem_map.mpr ⟨p.2.val,
        List.mem_range.mpr p.2.isLt, rfl⟩⟩, by
        rw [IntFormulaMatrix.entryTokens_ofMatrix, compileFormulaRPN_toRPN, formulaDag_size]⟩

/-- Exact output dimension of `higmanLinearize` on a serialized formula matrix `ofMatrix Φ`. -/
@[simp, scoped grind =] theorem higmanLinearize_dim_ofMatrix {r c m : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).dim = max r c + matrixAuxDim Φ := by
  simp [higmanLinearize, blockSize_ofMatrix, matrixAuxDim]
/-- Polynomial upper bound on the output dimension of `higmanLinearize (.ofMatrix Φ)`
([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2). -/
theorem higmanLinearize_dim_ofMatrix_le {r c m s : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s) :
    (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).dim ≤ max r c + r * c * max 3 (3 * s) := by
  rw [higmanLinearize_dim_ofMatrix]
  exact Nat.add_le_add_left (matrixAuxDim_le Φ hs) _
/-- On any square `IntFormulaMatrix` (`M.numRows = M.numCols`), `higmanLinearize M` produces a
square `WellFormed` tuple. -/
theorem higmanLinearize_wellFormed (M : IntFormulaMatrix) (hsq : M.numRows = M.numCols) :
    (higmanLinearize M).WellFormed := fun T hT => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
  simp [Cslib.RowTable.wellFormed_tabulate, higmanLinearize, hsq]

private theorem dagCell_prop {P : LinearCell → Prop} (h0 : P zeroCell) {G : LinearDag}
    (hG : ∀ row ∈ G.rows, ∀ c ∈ row, P c) (i j : ℕ) : P (dagCell G i j) := by
  simp only [dagCell, List.getD_eq_getElem?_getD]
  rcases h1 : G.rows[i]? with _ | row
  · simpa [h1] using h0
  · rcases h2 : row[j]? with _ | c
    · simpa [h1, h2] using h0
    · simpa [h1, h2] using hG row (List.mem_of_getElem? h1) c (List.mem_of_getElem? h2)
private theorem higmanRpnStep_cellProp {P : LinearCell → Prop}
    (h0 : P zeroCell) (h1 : P (constCell 1)) (hm1 : P (constCell (-1)))
    {stk : List LinearDag} {tok : NoncommFormulaToken ℤ}
    (hv : P (varCell tok.varIdx)) (hc : P (constCell tok.coeff))
    (hstk : ∀ G ∈ stk, ∀ row ∈ G.rows, ∀ c ∈ row, P c) :
    ∀ G ∈ higmanRpnStep stk tok, ∀ row ∈ G.rows, ∀ c ∈ row, P c := by
  intro G hG row hrow c hcm
  unfold higmanRpnStep at hG
  split_ifs at hG <;> try exact hstk G hG row hrow c hcm
  all_goals rcases List.mem_cons.mp hG with rfl | hm
  all_goals try exact hstk G hm row hrow c hcm
  all_goals try exact hstk G (List.mem_of_mem_tail (List.mem_of_mem_tail hm)) row hrow c hcm
  · exact (by simp [dagOfLeaf, h0, h1, hv] : ∀ r ∈ (dagOfLeaf _).rows, ∀ x ∈ r, P x) _ hrow _ hcm
  · exact (by simp [dagOfLeaf, h0, h1, hc] : ∀ r ∈ (dagOfLeaf _).rows, ∀ x ∈ r, P x) _ hrow _ hcm
  · match stk with
    | [] | [_] => simp_all
    | g₂ :: g₁ :: _ =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcm
      dsimp only [dagBinCell]
      split_ifs <;> solve
        | exact h0 | exact hm1 | exact dagCell_prop h0 (hstk g₁ (by simp)) _ _
        | exact dagCell_prop h0 (hstk g₂ (by simp)) _ _

/-- **Zero coefficient growth**: every entry of every matrix emitted by `higmanLinearize M` is
`0`, `1`, `-1`, or the constant `tok.coeff` of some token appearing in `M.entries`. -/
theorem higmanLinearize_zero_coeff_growth (M : IntFormulaMatrix) {T : IntTable}
    (hT : T ∈ (higmanLinearize M).matrices) (e f : ℕ) :
    T.entry e f = 0 ∨ T.entry e f = 1 ∨ T.entry e f = -1 ∨
      ∃ row ∈ M.entries, ∃ toks ∈ row, ∃ tok ∈ toks, T.entry e f = tok.coeff := by
  let P (c : LinearCell) : Prop := c.tag = 1 → c.coeff = 0 ∨ c.coeff = 1 ∨ c.coeff = -1 ∨
    ∃ row ∈ M.entries, ∃ toks ∈ row, ∃ tok ∈ toks, c.coeff = tok.coeff
  have h0 : P zeroCell := fun h => by simp [zeroCell] at h
  have hleaf0 : ∀ r ∈ (dagOfLeaf (constCell 0)).rows, ∀ c ∈ r, P c := by
    simp [dagOfLeaf, P, zeroCell, constCell]
  have hdag : ∀ ci cj, ∀ r ∈ (((compiledRows M).getD ci []).getD cj
      (dagOfLeaf (constCell 0))).rows, ∀ c ∈ r, P c := fun ci cj => by
    by_cases h : ci < M.numRows ∧ cj < M.numCols
    · simp only [compiledRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        h.1, h.2, Option.map_some, Option.getD_some, compileFormulaRPN]
      have htok : ∀ t ∈ M.entryTokens ci cj,
          ∃ row ∈ M.entries, ∃ toks ∈ row, ∃ tok ∈ toks, t.coeff = tok.coeff := fun t ht => by
        simp only [IntFormulaMatrix.entryTokens, List.getD_eq_getElem?_getD] at ht
        rcases h1 : M.entries[ci]? with _ | row
        · simp [h1] at ht
        · rcases h2 : row[cj]? with _ | toks
          · simp [h1, h2] at ht
          · exact ⟨row, List.mem_of_getElem? h1, toks, List.mem_of_getElem? h2, t,
              by simpa [h1, h2] using ht, rfl⟩
      have hfold : ∀ (l : List (NoncommFormulaToken ℤ)) stk, (∀ t ∈ l, t ∈ M.entryTokens ci cj) →
          (∀ G ∈ stk, ∀ row ∈ G.rows, ∀ c ∈ row, P c) →
          ∀ G ∈ l.foldl higmanRpnStep stk, ∀ row ∈ G.rows, ∀ c ∈ row, P c := fun l => by
        induction l with
        | nil => exact fun _ _ h => h
        | cons t ts ih =>
          exact fun stk hl hstk => ih _ (fun x hx => hl x (List.mem_cons_of_mem t hx))
            (higmanRpnStep_cellProp h0 (fun _ => .inr (.inl rfl)) (fun _ => .inr (.inr (.inl rfl)))
              (fun h => by simp [varCell] at h)
              (fun _ => .inr (.inr (.inr (htok t (hl t List.mem_cons_self))))) hstk)
      rcases hres : (M.entryTokens ci cj).foldl higmanRpnStep [] with _ | ⟨G, _⟩
      · simpa [hres] using hleaf0
      · simpa [hres] using hfold _ [] (fun _ h => h) (fun _ h => (List.not_mem_nil h).elim) G
          (hres ▸ List.mem_cons_self)
    · by_cases hci : ci < M.numRows
      · simpa [compiledRows, List.getD_eq_getElem?_getD, hci,
          show ¬ cj < M.numCols by omega] using hleaf0
      · simpa [compiledRows, List.getD_eq_getElem?_getD, hci] using hleaf0
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
  rw [Cslib.RowTable.entry_tabulate]
  split_ifs
  · dsimp only [linearizedEntry]
    split_ifs <;> try solve | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
    dsimp only [cellCoeff]
    split_ifs with _ htag <;> first
      | exact dagCell_prop h0 (hdag _ _) _ _ (beq_iff_eq.mp htag)
      | exact .inl rfl
      | exact .inr (.inl rfl)
  · exact .inl rfl

/-- **Zero coefficient growth bound for `ofMatrix Φ`**: if every integer constant in `Φ` has
absolute value at most `M`, every entry of every matrix emitted by `higmanLinearize (.ofMatrix Φ)`
has absolute value at most `max M 1` ([GargGurvitsOliveiraWigderson2020], Appendix A.1,
Proposition A.2). -/
theorem higmanLinearize_entry_abs_le_ofMatrix {r c m M : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) {T : IntTable}
    (hT : T ∈ (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).matrices) (e f : ℕ) :
    |T.entry e f| ≤ (max M 1 : ℕ) := by
  have htok : ∀ (F : Formula (arithSignature ℤ) m) (tok : NoncommFormulaToken ℤ),
      tok ∈ F.toRPN → |tok.coeff| ≤ (maxAbsConst F : ℕ) := fun F => by
    induction F with
    | input _ => simp [Formula.toRPN]
    | gate op args ih =>
      intro tok hmem
      cases op with
      | const c =>
        simp only [Formula.toRPN, List.mem_singleton] at hmem
        subst hmem
        rw [Int.abs_eq_natAbs]
        exact_mod_cast le_max_left c.natAbs _
      | add | mul =>
        simp only [Formula.toRPN, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (h0 | h1) | rfl
        · exact (ih 0 tok h0).trans <| Nat.cast_le.mpr <| le_max_of_le_right <|
            Finset.le_sup (f := fun j => maxAbsConst (args j)) (Finset.mem_univ 0)
        · exact (ih 1 tok h1).trans <| Nat.cast_le.mpr <| le_max_of_le_right <|
            Finset.le_sup (f := fun j => maxAbsConst (args j)) (Finset.mem_univ 1)
        · simp
  rcases higmanLinearize_zero_coeff_growth (IntFormulaMatrix.ofMatrix Φ) hT e f with
    h | h | h | ⟨row, hrow, toks, htoks, tok, hmem, h⟩
  · simp [h]
  · rw [h, abs_one]
    exact_mod_cast le_max_right M 1
  · rw [h, abs_neg, abs_one]
    exact_mod_cast le_max_right M 1
  · rw [IntFormulaMatrix.ofMatrix_eq] at hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp htoks
    rw [h]
    exact (htok (Φ i j) tok hmem).trans (by exact_mod_cast (hM i j).trans (le_max_left M 1))

/-- The top-left `M.numRows × M.numCols` block of every matrix emitted by `higmanLinearize M`
is identically zero. -/
theorem higmanLinearize_block_zero (M : IntFormulaMatrix) {T : IntTable}
    (hT : T ∈ (higmanLinearize M).matrices) {e f : ℕ} (he : e < M.numRows) (hf : f < M.numCols) :
    T.entry e f = 0 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
  rw [Cslib.RowTable.entry_tabulate_of_lt _ (by omega) (by omega)]
  simp [linearizedEntry, he, hf]

/-- The bottom-right auxiliary block `A` of `higmanLinearize M` is unit-upper-triangular. -/
theorem higmanLinearize_block_unitUpperTri (M : IntFormulaMatrix) (k : ℕ) {u v : ℕ}
    (hu : M.numRows + u < ((higmanLinearize M).matrices.getD k ⟨0, 0, []⟩).numRows) :
    (u = v → ((higmanLinearize M).matrices.getD k ⟨0, 0, []⟩).entry
        (M.numRows + u) (M.numCols + v) = if k = 0 then 1 else 0) ∧
    (v < u → ((higmanLinearize M).matrices.getD k ⟨0, 0, []⟩).entry
        (M.numRows + u) (M.numCols + v) = 0) := by
  have hk : k < M.numVars + 1 := by
    by_contra hk
    simp [higmanLinearize, List.getD_eq_getElem?_getD, hk] at hu
  rw [show (higmanLinearize M).matrices.getD k ⟨0, 0, []⟩ =
      Cslib.RowTable.tabulate (M.numRows + M.numRows * M.numCols * blockSize (compiledRows M))
        (M.numCols + M.numRows * M.numCols * blockSize (compiledRows M))
        (linearizedEntry M (compiledRows M) (blockSize (compiledRows M)) k) by
      simp [higmanLinearize, List.getD_eq_getElem?_getD, hk]] at hu ⊢
  simp only [Cslib.RowTable.numRows_tabulate] at hu
  refine ⟨fun huv => ?_, fun hvu => ?_⟩
  · rw [Cslib.RowTable.entry_tabulate_of_lt _ hu (by omega)]
    simp [linearizedEntry, huv]
  · rw [Cslib.RowTable.entry_tabulate_of_lt _ hu (by omega)]
    have hnot : ¬ (u / blockSize (compiledRows M) = v / blockSize (compiledRows M) ∧
        u % blockSize (compiledRows M) < v % blockSize (compiledRows M)) := fun ⟨hd, hm⟩ => by
      rw [← Nat.div_add_mod u (blockSize (compiledRows M)),
        ← Nat.div_add_mod v (blockSize (compiledRows M)), hd] at hvu
      omega
    simp [linearizedEntry, show u ≠ v by omega, hnot]

/-- **Block Schur-complement factorization for `higmanPad`**
([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2, pp. 57-59): over any ring `R`,
if `IsUnit A`, `A * W = V`, and `Φ + U * W = 0`, then
`[[I, U], [0, A]] * (Φ ⊕ I_N) * [[I, 0], [W, I]] = [[0, U], [V, A]]`. -/
theorem schurComplement_higmanPad {R : Type*} [Ring R] {r c N : ℕ}
    (Φ : Matrix (Fin r) (Fin c) R) (U : Matrix (Fin r) (Fin N) R)
    (V : Matrix (Fin N) (Fin c) R) (A : Matrix (Fin N) (Fin N) R)
    (W : Matrix (Fin N) (Fin c) R) (hA : IsUnit A) (hAW : A * W = V) (hUW : Φ + U * W = 0) :
    ∃ (P : Matrix (Fin (r + N)) (Fin (r + N)) R) (Q : Matrix (Fin (c + N)) (Fin (c + N)) R),
      IsUnit P ∧ IsUnit Q ∧
      P * higmanPad Φ N * Q = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 U V A) := by
  obtain ⟨uA, huA⟩ := hA
  let P₀ : Matrix (Fin r ⊕ Fin N) (Fin r ⊕ Fin N) R := fromBlocks 1 U 0 A
  let Q₀ : Matrix (Fin c ⊕ Fin N) (Fin c ⊕ Fin N) R := fromBlocks 1 0 W 1
  have hP₀ : IsUnit P₀ := ⟨⟨P₀, fromBlocks 1 (-(U * uA.inv)) 0 uA.inv,
    by simp [P₀, fromBlocks_multiply, ← huA, ← fromBlocks_one],
    by simp [P₀, fromBlocks_multiply, Matrix.mul_assoc, ← huA, ← fromBlocks_one]⟩, rfl⟩
  have hQ₀ : IsUnit Q₀ := ⟨⟨Q₀, fromBlocks 1 0 (-W) 1,
    by simp [Q₀, fromBlocks_multiply, ← fromBlocks_one],
    by simp [Q₀, fromBlocks_multiply, ← fromBlocks_one]⟩, rfl⟩
  refine ⟨reindex finSumFinEquiv finSumFinEquiv P₀, reindex finSumFinEquiv finSumFinEquiv Q₀,
    hP₀.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom,
    hQ₀.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom, ?_⟩
  simp only [higmanPad, reindex_apply, submatrix_mul_equiv]
  congr 1
  simp [P₀, Q₀, fromBlocks_multiply, hAW, hUW]

/-! #### Formula-DAG matrix evaluation and Schur-complement equivalence -/

section FormulaDagEval
variable {R : Type*} [Ring R] {r c m : ℕ}
  (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
private def cellEval (x : Fin m → R) (c : LinearCell) : R :=
  if c.tag == 1 then algebraMap ℤ R c.coeff
  else if c.tag == 2 then (if h : c.varIdx < m then x ⟨c.varIdx, h⟩ else 0)
  else 0
private theorem eval_cellCoeff (x : Fin m → R) (c : LinearCell) :
    algebraMap ℤ R (cellCoeff 0 c) +
      ∑ t : Fin m, algebraMap ℤ R (cellCoeff (t.val + 1) c) * x t = cellEval x c := by
  unfold cellCoeff cellEval
  rcases h : c.tag with _ | _ | _ | n <;> try solve | simp
  simp only [beq_self_eq_true, show (2 == 1) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, map_zero, zero_add, Nat.add_sub_cancel, Bool.true_and]
  split_ifs with hv
  · rw [Finset.sum_eq_single ⟨c.varIdx, hv⟩] <;>
      simp +contextual [beq_false_of_ne, Fin.ext_iff, Ne.symm]
  · exact Finset.sum_eq_zero fun t _ => by simp [beq_false_of_ne (by omega : c.varIdx ≠ t.val)]
private def dagA (G : LinearDag) (x : Fin m → R) (i j : ℕ) : R :=
  if i = j then 1 else if i < j then cellEval x (dagCell G i j) else 0
private def DagSol (G : LinearDag) (x : Fin m → R) (val : R) (v : ℕ → R) : Prop :=
  2 ≤ G.size ∧ v 0 = val ∧ v (G.size - 1) = 1 ∧ (∀ i ≥ G.size, v i = 0) ∧
    ∀ i, ∑ j ∈ Finset.range G.size, dagA G x i j * v j = if i + 1 = G.size then 1 else 0
private theorem dagSol_bin (isAdd : Bool) {G₁ G₂ : LinearDag} {x : Fin m → R} {val₁ val₂ : R}
    {v₁ v₂ : ℕ → R} (h1 : DagSol G₁ x val₁ v₁) (h2 : DagSol G₂ x val₂ v₂) :
    ∃ w : ℕ → R, DagSol (dagBin isAdd G₁ G₂) x (if isAdd then val₁ + val₂ else val₁ * val₂) w := by
  obtain ⟨⟨h21, hv1, _, _, heq1⟩, ⟨h22, hv2, hl2, h02, heq2⟩⟩ := And.intro h1 h2
  let w (k : ℕ) : R := if k < G₁.size then
    if isAdd then v₁ k + (if k = 0 then val₂ else 0) else v₁ k * val₂ else v₂ (k - G₁.size)
  refine ⟨w, by dsimp [dagBin]; omega, by cases isAdd <;> simp [w, show 0 < G₁.size by omega, hv1],
    by simpa [w, dagBin, show ¬ G₁.size + G₂.size - 1 < G₁.size by omega,
      show G₁.size + G₂.size - 1 - G₁.size = G₂.size - 1 by omega] using hl2,
    fun k (hk : G₁.size + G₂.size ≤ k) => by
      simp [w, show ¬ k < G₁.size by omega, h02 (k - G₁.size) (by omega)], fun i => ?_⟩
  simp only [show (dagBin isAdd G₁ G₂).size = G₁.size + G₂.size from rfl]
  have hc (j) (hj : j < G₁.size + G₂.size) (hij : i < j) : dagCell (dagBin isAdd G₁ G₂) i j =
      dagBinCell isAdd G₁ G₂ i j := by
    simp [dagCell, dagBin, List.getD_eq_getElem?_getD, hij.trans hj, hj]
  rw [Finset.sum_range_add]
  by_cases hi1 : i < G₁.size
  · let k := if isAdd then G₂.size - 1 else 0
    have hk : k < G₂.size := by cases isAdd <;> simp [k] <;> omega
    rw [(Finset.sum_congr rfl fun j hj => by
          simp +contextual [dagA, hc j (Nat.lt_add_right _ (Finset.mem_range.mp hj)), dagBinCell,
            hi1, Finset.mem_range.mp hj, w] : (∑ j ∈ Finset.range G₁.size, _) = ∑ j ∈ _,
          dagA G₁ x i j * if isAdd then v₁ j + (if j = 0 then val₂ else 0) else v₁ j * val₂),
      (Finset.sum_congr rfl fun b hb => by
        simp only [dagA, show i ≠ G₁.size + b by omega, show i < G₁.size + b by omega,
          hc (G₁.size + b) (Nat.add_lt_add_left (Finset.mem_range.mp hb) _) (by omega), dagBinCell,
          hi1, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, w, Nat.add_sub_cancel_left,
          Bool.and_eq_true, beq_iff_eq, Nat.add_eq_left, Nat.add_left_cancel_iff, k]
        split_ifs <;> first | omega | simp [cellEval, constCell, zeroCell] :
        (∑ b ∈ Finset.range G₂.size, _) = ∑ b ∈ _,
          ((if (isAdd = true ∧ i = 0) ∧ b = 0 then -v₂ b else 0) +
           if i + 1 = G₁.size ∧ b = k then -v₂ b else 0))]
    simp only [ite_and, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_range, show 0 < G₂.size by omega, hk, ↓reduceIte, hv2,
      show i + 1 ≠ G₁.size + G₂.size by omega]
    cases isAdd
    · simp only [k, Bool.false_eq_true, ↓reduceIte, zero_add, ← mul_assoc, ← Finset.sum_mul,
        heq1 i, hv2]
      split_ifs <;> simp
    · simp only [k, ↓reduceIte, mul_add, Finset.sum_add_distrib, heq1 i, hl2, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, show 0 < G₁.size by omega]
      simp only [dagA, Nat.not_lt_zero, ↓reduceIte, ite_mul, one_mul, zero_mul]
      split_ifs <;> abel
  · rw [Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        simp [dagA, show i ≠ j by omega, show ¬ i < j by omega],
      zero_add, (Finset.sum_congr rfl fun b hb => by
        simp +contextual [dagA, hc (G₁.size + b) (Nat.add_lt_add_left (Finset.mem_range.mp hb) _),
          dagBinCell, hi1, w, show i = G₁.size + b ↔ i - G₁.size = b by omega,
          show i < G₁.size + b ↔ i - G₁.size < b by omega] :
        (∑ b ∈ Finset.range G₂.size, _) = ∑ b ∈ _, dagA G₂ x (i - G₁.size) b * v₂ b)]
    simpa [show i - G₁.size + 1 = G₂.size ↔ i + 1 = G₁.size + G₂.size by omega] using
      heq2 (i - G₁.size)
private theorem formulaDag_dagSol (F : Formula (arithSignature ℤ) m) (x : Fin m → R) :
    ∃ v : ℕ → R, DagSol (formulaDag F) x (evalZ x F) v := by
  have hleaf (c) : ∃ v, DagSol (dagOfLeaf c) x (cellEval x c) v :=
    ⟨fun | 0 => cellEval x c | 1 => -cellEval x c | 2 => 1 | _ => 0, by simp [dagOfLeaf], rfl, rfl,
     fun i (hi : 3 ≤ i) => by rcases i with _ | _ | _ | _ <;> first | omega | rfl,
     fun i => by rcases i with _ | _ | _ | _ <;>
       simp [Finset.sum_range_succ, dagA, dagOfLeaf, dagCell, cellEval, zeroCell, constCell]⟩
  induction F with
  | input v => simpa [formulaDag, evalZ, (show cellEval x (varCell v.val) = x v by
      simp [cellEval, varCell, v.isLt])] using hleaf (varCell v.val)
  | gate op _ ih => cases op with
    | const c => exact hleaf (constCell c)
    | add => exact match ih 0, ih 1 with | ⟨_, h1⟩, ⟨_, h2⟩ => dagSol_bin true h1 h2
    | mul => exact match ih 0, ih 1 with | ⟨_, h1⟩, ⟨_, h2⟩ => dagSol_bin false h1 h2
private theorem auxCoord_div_mod {B : ℕ} (i : Fin r) (j : Fin c) (a : Fin B) :
    let u := (i.val * c + j.val) * B + a.val
    u / B = i.val * c + j.val ∧ u % B = a.val ∧
      (i.val * c + j.val) / c = i.val ∧ (i.val * c + j.val) % c = j.val :=
  ⟨by rw [mul_comm _ B, Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt), Nat.div_eq_of_lt a.isLt,
      add_zero],
   by rw [mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt],
   by rw [mul_comm _ c, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
      add_zero],
   by rw [mul_comm _ c, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
private def auxEquiv : (Fin r × Fin c) × Fin (matrixBlockDim Φ) ≃ Fin (matrixAuxDim Φ) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (matrixBlockDim Φ)))).trans finProdFinEquiv
private theorem auxEquiv_val (ci : Fin r) (cj : Fin c) (a : Fin (matrixBlockDim Φ)) :
    (auxEquiv Φ ((ci, cj), a)).val = (ci.val * c + cj.val) * matrixBlockDim Φ + a.val := by
  change a.val + matrixBlockDim Φ * (cj.val + c * ci.val) = _
  ring
private def blockU : Matrix (Fin r) (Fin (matrixAuxDim Φ)) R := Matrix.of fun i v =>
  match (auxEquiv Φ).symm v with | ((ci, _), a) => if ci = i ∧ a.val = 0 then -1 else 0
private def blockV : Matrix (Fin (matrixAuxDim Φ)) (Fin c) R := Matrix.of fun u j =>
  match (auxEquiv Φ).symm u with
    | ((ci, cj), a) => if cj = j ∧ a.val + 1 = (formulaDag (Φ ci cj)).size then 1 else 0
private def blockA (x : Fin m → R) : Matrix (Fin (matrixAuxDim Φ)) (Fin (matrixAuxDim Φ)) R :=
  Matrix.of fun u v => match (auxEquiv Φ).symm u, (auxEquiv Φ).symm v with
    | ((ci, cj), a), ((di, dj), b) =>
      if (ci, cj) = (di, dj) then dagA (formulaDag (Φ ci cj)) x a.val b.val else 0
@[local simp] private theorem blockU_aux (i ci : Fin r) (cj : Fin c) (a : Fin (matrixBlockDim Φ)) :
    (blockU Φ : Matrix _ _ R) i (auxEquiv Φ ((ci, cj), a)) =
      if ci = i ∧ a.val = 0 then -1 else 0 := by
  rw [blockU, Matrix.of_apply, Equiv.symm_apply_apply]
@[local simp] private theorem blockV_aux (ci : Fin r) (cj j : Fin c) (a : Fin (matrixBlockDim Φ)) :
    (blockV Φ : Matrix _ _ R) (auxEquiv Φ ((ci, cj), a)) j =
      if cj = j ∧ a.val + 1 = (formulaDag (Φ ci cj)).size then 1 else 0 := by
  rw [blockV, Matrix.of_apply, Equiv.symm_apply_apply]
@[local simp] private theorem blockA_aux (x : Fin m → R) (ci di : Fin r) (cj dj : Fin c)
    (a b : Fin (matrixBlockDim Φ)) :
    blockA Φ x (auxEquiv Φ ((ci, cj), a)) (auxEquiv Φ ((di, dj), b)) =
      if (ci, cj) = (di, dj) then dagA (formulaDag (Φ ci cj)) x a.val b.val else 0 := by
  rw [blockA, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
private theorem blockA_isStrictUpperTriangular (x : Fin m → R) :
    (blockA Φ x - 1).IsStrictUpperTriangular := by
  intro u v huv
  obtain ⟨⟨⟨ci, cj⟩, a⟩, rfl⟩ := (auxEquiv Φ).surjective u
  obtain ⟨⟨⟨di, dj⟩, b⟩, rfl⟩ := (auxEquiv Φ).surjective v
  have hv : (auxEquiv Φ ((di, dj), b)).val ≤ (auxEquiv Φ ((ci, cj), a)).val := not_lt.mp huv
  simp only [Matrix.sub_apply, blockA_aux, dagA, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h1 : (ci, cj) = (di, dj)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rw [auxEquiv_val, auxEquiv_val] at hv
    by_cases h2 : a.val = b.val <;>
      simp [h2, Fin.ext_iff, show a.val ≠ b.val → ¬ (a.val < b.val) by omega]
  · simp [h1]
private theorem blockA_isUnit (x : Fin m → R) : IsUnit (blockA Φ x) :=
  (show blockA Φ x = 1 + (blockA Φ x - 1) by abel) ▸ IsNilpotent.isUnit_one_add
    ⟨matrixAuxDim Φ, Cslib.ForMathlib.Matrix.strictUpper_pow_eq_zero
      (blockA_isStrictUpperTriangular Φ x)⟩
private theorem higmanLinearize_eval_eq_fromBlocks (x : Fin m → R) :
    Matrix.of (fun e f =>
      algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
        (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) 0 e f) +
        ∑ t : Fin m, algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
          (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) (t.val + 1) e f) * x t) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (blockU Φ) (blockV Φ) (blockA Φ x)) := by
  have hgetT (k) (hk : k < m + 1) : (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).matrices.getD
      k ⟨0, 0, []⟩ = Cslib.RowTable.tabulate (r + matrixAuxDim Φ) (c + matrixAuxDim Φ)
        (linearizedEntry (IntFormulaMatrix.ofMatrix Φ) (compiledRows (IntFormulaMatrix.ofMatrix Φ))
          (matrixBlockDim Φ) k) := by
    simp [higmanLinearize, blockSize_ofMatrix Φ, matrixAuxDim, List.getD_eq_getElem?_getD, hk]
  have hgetD (i : Fin r) (j : Fin c) : ((compiledRows (IntFormulaMatrix.ofMatrix Φ)).getD i.val
      []).getD j.val (dagOfLeaf (constCell 0)) = formulaDag (Φ i j) := by
    simp only [compiledRows, IntFormulaMatrix.numRows_ofMatrix, IntFormulaMatrix.numCols_ofMatrix,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, i.isLt, j.isLt,
      Option.map_some, Option.getD_some, IntFormulaMatrix.entryTokens_ofMatrix,
      compileFormulaRPN_toRPN]
  ext e f
  obtain ⟨e', rfl⟩ := finSumFinEquiv.surjective e
  obtain ⟨f', rfl⟩ := finSumFinEquiv.surjective f
  simp only [Matrix.of_apply, IntMatrixTuple.coeffMatrix_apply, hgetT 0 (Nat.zero_lt_succ m),
    hgetT _ (Nat.succ_lt_succ (Fin.isLt _)), Cslib.RowTable.entry_tabulate_of_lt _ (Fin.isLt _)
      (Fin.isLt _), reindex_apply, submatrix_apply, Equiv.symm_apply_apply, linearizedEntry,
    IntFormulaMatrix.numRows_ofMatrix, IntFormulaMatrix.numCols_ofMatrix]
  rcases e' with i | u <;> rcases f' with j | v
  · simp [i.isLt, j.isLt]
  · obtain ⟨⟨⟨ci, cj⟩, a⟩, rfl⟩ := (auxEquiv Φ).surjective v
    obtain ⟨hd1, hd2, hd3, _⟩ := auxCoord_div_mod ci cj a
    simp only [fromBlocks_apply₁₂, blockU_aux, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, auxEquiv_val, i.isLt,
      Nat.not_lt.mpr (Nat.le_add_right c _), ↓reduceIte, Nat.add_sub_cancel_left, hd1, hd2, hd3,
      Fin.ext_iff]
    by_cases h : ci.val = i.val ∧ a.val = 0 <;> simp [h]
  · obtain ⟨⟨⟨ci, cj⟩, a⟩, rfl⟩ := (auxEquiv Φ).surjective u
    obtain ⟨hd1, hd2, hd3, hd4⟩ := auxCoord_div_mod ci cj a
    simp only [fromBlocks_apply₂₁, blockV_aux, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, auxEquiv_val, j.isLt,
      Nat.not_lt.mpr (Nat.le_add_right r _), ↓reduceIte, Nat.add_sub_cancel_left, hd1, hd2, hd3,
      hd4, hgetD ci cj, Fin.ext_iff]
    by_cases h : cj.val = j.val ∧ a.val + 1 = (formulaDag (Φ ci cj)).size <;> simp [h]
  · obtain ⟨⟨⟨ci, cj⟩, a⟩, rfl⟩ := (auxEquiv Φ).surjective u
    obtain ⟨⟨⟨di, dj⟩, b⟩, rfl⟩ := (auxEquiv Φ).surjective v
    obtain ⟨⟨hdp1, hdp2, hdp3, hdp4⟩, ⟨hdq1, hdq2, hdq3, hdq4⟩⟩ :=
      And.intro (auxCoord_div_mod ci cj a) (auxCoord_div_mod di dj b)
    simp only [fromBlocks_apply₂₂, blockA_aux, dagA, finSumFinEquiv_apply_right, Fin.val_natAdd,
      auxEquiv_val, Nat.not_lt.mpr (Nat.le_add_right r _), Nat.not_lt.mpr (Nat.le_add_right c _),
      ↓reduceIte, Nat.add_sub_cancel_left, hdp1, hdp2, hdq1, hdq2]
    by_cases h1 : (ci, cj) = (di, dj)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      by_cases h2 : a.val = b.val
      · simp [h2]
      · by_cases hlt : a.val < b.val
        · simpa only [h2, hlt, Nat.add_left_cancel_iff, beq_self_eq_true, Bool.true_and,
            decide_eq_true_eq, ↓reduceIte, beq_iff_eq, hdp3, hdp4, hgetD ci cj] using
            eval_cellCoeff x (dagCell (formulaDag (Φ ci cj)) a.val b.val)
        · simp [h2, hlt]
    · have hne_d : ci.val * c + cj.val ≠ di.val * c + dj.val := fun h => h1 <| Prod.ext
        (Fin.ext <| by simpa [hdp3, hdq3] using congrArg (· / c) h)
        (Fin.ext <| by simpa [hdp4, hdq4] using congrArg (· % c) h)
      simp [h1, hne_d, show (ci.val * c + cj.val) * matrixBlockDim Φ + a.val ≠
        (di.val * c + dj.val) * matrixBlockDim Φ + b.val from fun heq =>
        hne_d (by simpa [hdp1, hdq1] using congrArg (· / matrixBlockDim Φ) heq)]

/-- **Block decomposition of the compiled linear pencil**: over any ring `R` and point `x`, the
linear pencil `L(x)` of `higmanLinearize (.ofMatrix Φ)` has the block form `[[0, U], [V, A]]` with
unit-upper-triangular `A` (`A u u = 1`, `A u v = 0` for `v < u`, and `IsUnit A`). -/
theorem higmanLinearize_eval_fromBlocks (x : Fin m → R) :
    ∃ (U : Matrix (Fin r) (Fin (matrixAuxDim Φ)) R)
      (V : Matrix (Fin (matrixAuxDim Φ)) (Fin c) R)
      (A : Matrix (Fin (matrixAuxDim Φ)) (Fin (matrixAuxDim Φ)) R),
      (∀ u, A u u = 1) ∧ (∀ u v, v < u → A u v = 0) ∧ IsUnit A ∧
      ∀ e f, reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 U V A) e f =
        algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
          (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) 0 e f) +
          ∑ t : Fin m, algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
            (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) (t.val + 1) e f) * x t := by
  have hstr := blockA_isStrictUpperTriangular Φ x
  refine ⟨blockU Φ, blockV Φ, blockA Φ x,
    fun u => sub_eq_zero.mp (by simpa using hstr (lt_irrefl u)),
    fun u v hvu => by
      simpa [Matrix.one_apply_ne (ne_of_gt hvu)] using hstr (not_lt.mpr (le_of_lt hvu)),
    blockA_isUnit Φ x,
    fun e f => congrFun (congrFun (higmanLinearize_eval_eq_fromBlocks Φ x).symm e) f⟩

/-- **Algebraic Schur-complement equivalence for `higmanLinearize`**
([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2, pp. 57-59): for every
formula matrix `Φ`, ring `R`, and point `x : Fin m → R`, there exist units `P, Q` over `R` such
that `P * (Φ(x) ⊕ I_N) * Q = L(x)`. -/
theorem higmanLinearize_schurComplement_equiv (x : Fin m → R) :
    ∃ (P : Matrix (Fin (r + matrixAuxDim Φ)) (Fin (r + matrixAuxDim Φ)) R)
      (Q : Matrix (Fin (c + matrixAuxDim Φ)) (Fin (c + matrixAuxDim Φ)) R),
      IsUnit P ∧ IsUnit Q ∧
      ∀ e f, (P * higmanPad (Φ.map (evalZ x)) (matrixAuxDim Φ) * Q) e f =
        algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
          (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) 0 e f) +
          ∑ t : Fin m, algebraMap ℤ R ((higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).coeffMatrix
            (r + matrixAuxDim Φ) (c + matrixAuxDim Φ) (t.val + 1) e f) * x t := by
  choose cvec hcvec using fun i j => formulaDag_dagSol (Φ i j) x
  let W : Matrix _ (Fin c) R := Matrix.of fun u j => match (auxEquiv Φ).symm u with
    | ((ci, cj), a) => if cj = j then cvec ci cj a.val else 0
  have hAW : blockA Φ x * W = blockV Φ := Matrix.ext fun u j => by
    obtain ⟨⟨⟨ci, cj⟩, a⟩, rfl⟩ := (auxEquiv Φ).surjective u
    rw [Matrix.mul_apply, ← (auxEquiv Φ).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem (ci, cj) (Finset.mem_univ _)]
    · rcases eq_or_ne cj j with rfl | hcj
      · obtain ⟨_, _, _, h0, heq⟩ := hcvec ci cj
        simp only [blockV_aux, blockA_aux, W, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          true_and]
        rw [Fin.sum_univ_eq_sum_range (fun b => dagA _ x a.val b * cvec ci cj b),
          ← Finset.sum_subset (Finset.range_mono
              ((formulaDag_size _).symm ▸ formulaDagSize_le_matrixBlockDim Φ ci cj))
            (fun b _ hb => by simp [h0 b (Nat.not_lt.mp (Finset.mem_range.not.mp hb))])]
        exact heq a.val
      · simp [W, hcj]
    · exact fun _ _ hne => Finset.sum_eq_zero fun _ _ => by simp [blockA, Ne.symm hne]
  have hUW : Φ.map (evalZ x) + blockU Φ * W = 0 := Matrix.ext fun i j => by
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply,
      ← (auxEquiv Φ).sum_comp, Finset.sum_eq_single_of_mem
        ((i, j), ⟨0, Nat.zero_lt_of_lt (three_le_matrixBlockDim Φ)⟩) (Finset.mem_univ _)]
    · obtain ⟨_, hv0, _⟩ := hcvec i j
      simp [W, hv0]
    · rintro ⟨⟨ci, cj⟩, a⟩ _ hne
      simp only [blockU_aux, W, Matrix.of_apply, Equiv.symm_apply_apply]
      split_ifs with h1 h2 <;>
        solve | exact (hne (Prod.ext (Prod.ext h1.1 h2) (Fin.ext h1.2))).elim | simp
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := schurComplement_higmanPad _ _ _ _ W (blockA_isUnit Φ x) hAW hUW
  exact ⟨P, Q, hP, hQ, fun e f => congrFun (congrFun
    (hPQ.trans (higmanLinearize_eval_eq_fromBlocks Φ x).symm) e) f⟩
end FormulaDagEval

section HigmanCorollaries
variable {K : Type*} [Field K] {r c n m d : ℕ}
/-- **Exact rank-shift invariance for `higmanLinearize`**. -/
theorem rank_higmanLinearize_ofMatrix (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) K) :
    (evalHigmanLinearize Φ X).rank = (evalFormulaMatrix Φ X).rank + matrixAuxDim Φ * d := by
  obtain ⟨_, _, hP, hQ, hEq⟩ :=
    higmanLinearize_schurComplement_equiv (R := Matrix (Fin d) (Fin d) K) Φ X
  exact rank_evalLinearBlock_of_higman_equiv hP hQ hEq
/-- **Exact row and column corank invariance for `higmanLinearize`**. -/
theorem corank_higmanLinearize_ofMatrix (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) K) :
    (r + matrixAuxDim Φ) * d - (evalHigmanLinearize Φ X).rank =
      r * d - (evalFormulaMatrix Φ X).rank ∧
    (c + matrixAuxDim Φ) * d - (evalHigmanLinearize Φ X).rank =
      c * d - (evalFormulaMatrix Φ X).rank := by
  obtain ⟨_, _, hP, hQ, hEq⟩ :=
    higmanLinearize_schurComplement_equiv (R := Matrix (Fin d) (Fin d) K) Φ X
  exact corank_evalLinearBlock_of_higman_equiv hP hQ hEq
/-- **Square matrix-evaluation invertibility equivalence for `higmanLinearize`**. -/
theorem det_higmanLinearize_ne_zero_iff (Φ : Matrix (Fin n) (Fin n) (Formula (arithSignature ℤ) m))
    (X : Fin m → Matrix (Fin d) (Fin d) K) :
    (evalHigmanLinearize Φ X).det ≠ 0 ↔ (evalFormulaMatrix Φ X).det ≠ 0 := by
  obtain ⟨_, _, hP, hQ, hEq⟩ :=
    higmanLinearize_schurComplement_equiv (R := Matrix (Fin d) (Fin d) K) Φ X
  exact det_evalLinearBlock_ne_zero_iff_of_higman_equiv hP hQ hEq
end HigmanCorollaries

/-- **Homogeneous blow-up invertibility bridge for `higmanLinearize`**: over any infinite field
`K`, `Φ(X)` has an invertible `d × d` evaluation iff the homogeneous blow-up
`∑ k, B k ⊗ₖ (higmanLinearize (.ofMatrix Φ)).toMatrices K k` has an invertible evaluation. -/
theorem exists_det_higmanLinearize_toMatrices_ne_zero_iff {K : Type*} [Field K] [Infinite K]
    {n m d : ℕ} (Φ : Matrix (Fin n) (Fin n) (Formula (arithSignature ℤ) m)) :
    (∃ X : Fin m → Matrix (Fin d) (Fin d) K, (evalFormulaMatrix Φ X).det ≠ 0) ↔
    (∃ B : Fin (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).matrices.length →
        Matrix (Fin d) (Fin d) K,
      (∑ k, B k ⊗ₖ (higmanLinearize (IntFormulaMatrix.ofMatrix Φ)).toMatrices K k).det ≠ 0) := by
  set T := higmanLinearize (IntFormulaMatrix.ofMatrix Φ)
  have hdim : T.dim = n + matrixAuxDim Φ := by simp [T]
  have hlen : T.matrices.length = m + 1 := by simp [T]
  let A₀ : Matrix (Fin T.dim) (Fin T.dim) K := T.toMatrices K ⟨0, by omega⟩
  let A : Fin m → Matrix (Fin T.dim) (Fin T.dim) K := fun i => T.toMatrices K ⟨i.val + 1, by omega⟩
  have hsum : ∀ f : Fin T.matrices.length → Matrix (Fin d) (Fin d) K,
      (∑ k, T.toMatrices K k ⊗ₖ f k) =
        A₀ ⊗ₖ f ⟨0, by omega⟩ + ∑ i : Fin m, A i ⊗ₖ f ⟨i.val + 1, by omega⟩ := fun f =>
    ((finCongr hlen).symm.sum_comp _).symm.trans (Fin.sum_univ_succ _)
  have hstep1 : (∃ X : Fin m → Matrix (Fin d) (Fin d) K, (evalFormulaMatrix Φ X).det ≠ 0) ↔
      (∃ X : Fin m → Matrix (Fin d) (Fin d) K,
        (A₀ ⊗ₖ (1 : Matrix _ _ K) + ∑ i, A i ⊗ₖ X i).det ≠ 0) := exists_congr fun X => by
    rw [← det_higmanLinearize_ne_zero_iff Φ X, evalHigmanLinearize_eq, evalLinearBlock_eq]
    let e := Equiv.prodCongr (finCongr hdim).symm (Equiv.refl (Fin d))
    rw [show A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) + ∑ i, A i ⊗ₖ X i = reindex e e
        ((T.coeffMatrix (n + matrixAuxDim Φ) (n + matrixAuxDim Φ) 0).map (algebraMap ℤ K) ⊗ₖ 1 +
          ∑ i : Fin m, (T.coeffMatrix (n + matrixAuxDim Φ) (n + matrixAuxDim Φ) (i.val + 1)).map
            (algebraMap ℤ K) ⊗ₖ X i) from Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => by
        simp [e, A₀, A, IntMatrixTuple.toMatrices_eq_map_coeffMatrix, Matrix.kroneckerMap_apply],
      Matrix.det_reindex_self e]
  rw [hstep1, exists_det_evalLinearBlock_ne_zero_iff_homogeneous A₀ A]
  refine ⟨fun ⟨B₀, B, hB⟩ => ⟨fun k => if hk : k.val = 0 then B₀ else B ⟨k.val - 1, by omega⟩, ?_⟩,
    fun ⟨B', hB'⟩ => ⟨B' ⟨0, by omega⟩, fun i => B' ⟨i.val + 1, by omega⟩, ?_⟩⟩
  · rw [← Cslib.ForMathlib.Matrix.det_sum_kronecker_comm (T.toMatrices K), hsum]
    simpa using hB
  · rwa [← Cslib.ForMathlib.Matrix.det_sum_kronecker_comm (T.toMatrices K) B', hsum B'] at hB'
end CompilerCorrectness

/-! ### Polynomial-time computability of `higmanLinearize` -/

section CompilerPolyTime
open ComputableInPolyTime
attribute [local fun_prop] polytime_getElem?_getD polytime_list_decide_eq_nil
  encLinearCell_tag_polyTime encLinearCell_varIdx_polyTime encLinearCell_coeff_polyTime
  encLinearDag_size_polyTime encLinearDag_rows_polyTime
attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encLinearCell_mk_polyTime encLinearDag_mk_polyTime
@[local fun_prop] private theorem dagBin_polyTime {α : Type} {encIn : α ↪ List Bool}
    {b : α → Bool} {G₁ G₂ : α → LinearDag} (hb : ComputableInPolyTime b encIn encBool)
    (h1 : ComputableInPolyTime G₁ encIn encLinearDag)
    (h2 : ComputableInPolyTime G₂ encIn encLinearDag) :
    ComputableInPolyTime (fun x => dagBin (b x) (G₁ x) (G₂ x)) encIn encLinearDag := by
  unfold dagBin dagBinCell dagCell zeroCell constCell
  exact encLinearDag_mk_polyTime (by polytime)
    (ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime)))
@[local fun_prop] private theorem compileFormulaRPN_polyTime :
    ComputableInPolyTime compileFormulaRPN encIntFormulaRPN encLinearDag := by
  have hfold := (foldl_spec (encIn := encIntFormulaRPN) (encA := encIntFormulaToken)
    (encB := encList encLinearDag) (encL := encIntFormulaRPN) (list := id) (init := fun _ => [])
    (step := higmanRpnStep) (by polytime) (by polytime)
    (by polytime [higmanRpnStep, dagOfLeaf, zeroCell, constCell, varCell])
    (fun toks consumed stk => (stk.map fun G => G.size).sum ≤ 3 * consumed.length ∧
      stk.length ≤ consumed.length ∧
      (∀ G ∈ stk, G.rows.length = G.size ∧ ∀ row ∈ G.rows, row.length = G.size) ∧
      (∀ G ∈ stk, ∀ row ∈ G.rows, ∀ c ∈ row, c.tag ≤ 2 ∧
        c.varIdx ≤ (encIntFormulaRPN toks).length ∧
        (encIntBin c.coeff).length ≤ (encIntFormulaRPN toks).length + 2))
    (fun _ => by simp)
    (fun toks consumed stk tok hpref ⟨hsum, hlen, hshape, hcell⟩ => by
      have htok_le := SizedListEncoding.length_elem_le (encA := encIntFormulaToken)
        (encL := encIntFormulaRPN) toks tok (hpref.subset (by simp))
      have hv : (encUnary tok.varIdx).length ≤ (encIntFormulaToken tok).length := by
        enc_len [encIntFormulaToken, encNoncommFormulaTokenWith_apply]
      have hc : (encIntBin tok.coeff).length ≤ (encIntFormulaToken tok).length := by
        enc_len [encIntFormulaToken, encNoncommFormulaTokenWith_apply]
      simp only [encUnary_apply, List.length_replicate] at hv
      simp only [List.length_append, List.length_singleton]
      have hcell' := higmanRpnStep_cellProp (P := fun c : LinearCell =>
        c.tag ≤ 2 ∧ c.varIdx ≤ (encIntFormulaRPN toks).length ∧
          (encIntBin c.coeff).length ≤ (encIntFormulaRPN toks).length + 2)
        (by simp [zeroCell]) (by simp [constCell]) (by simp [constCell])
        ⟨by simp [varCell], hv.trans htok_le, by simp [varCell]⟩
        ⟨by simp [constCell], by simp [constCell], (hc.trans htok_le).trans (by omega)⟩ hcell
      unfold higmanRpnStep at hcell' ⊢
      dsimp only at hcell' ⊢
      split_ifs at hcell' ⊢
      all_goals try exact ⟨by omega, by omega, hshape, hcell'⟩
      all_goals try exact ⟨show 3 + (stk.map fun G => G.size).sum ≤
            3 * (consumed.length + 1) by omega, Nat.succ_le_succ hlen,
        fun G hG => (List.mem_cons.mp hG).elim (fun h => by simp [h, dagOfLeaf]) (hshape G),
        hcell'⟩
      match stk with
      | [] | [_] => simp_all
      | g₂ :: g₁ :: rest =>
        simp only [List.tail_cons, List.headD_cons, List.map_cons, List.sum_cons,
          List.length_cons, dagBin] at hsum hlen ⊢
        exact ⟨by omega, by omega, fun G hG => (List.mem_cons.mp hG).elim
          (fun h => by simp [h]) (fun hm => hshape G (by simp [hm])), hcell'⟩)
    (PolyBounded.of_forall_le 801 4 fun _ => le_rfl)
    (fun toks consumed stk hpref ⟨hsum, hlen, hshape, hcell⟩ => by
      set L := (encIntFormulaRPN toks).length
      have hk : consumed.length ≤ L := hpref.length_le.trans (length_le_length_encList _ toks)
      refine length_encList_le_pow encLinearDag (hlen.trans hk) (c := 400) (k := 3) fun G hG => ?_
      have hGs : G.size ≤ 3 * L := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem hG)).trans (hsum.trans (by omega))
      have hrows := length_encList_le_mul (encList encLinearCell) (b := 60 * (L + 1) ^ 2)
        ((hshape G hG).1.symm ▸ hGs) fun row hrow =>
        (length_encList_le_mul encLinearCell (b := 3 * L + 8) ((hshape G hG).2 row hrow ▸ hGs)
          fun c hc => by
            have := hcell G hG row hrow c hc
            simp only [encLinearCell_apply, length_encProd, encUnary_apply, List.length_replicate]
            omega).trans (by nlinarith)
      simp only [encLinearDag_apply, length_encProd, encUnary_apply, List.length_replicate]
      nlinarith)).1
  polytime [compileFormulaRPN, dagOfLeaf, zeroCell, constCell]
@[local fun_prop] private theorem blockSize_polyTime :
    ComputableInPolyTime blockSize (encList (encList encLinearDag)) encUnary :=
  (unary_foldl_max 3).comp (by polytime)
@[local fun_prop] private theorem compiledRows_polyTime :
    ComputableInPolyTime compiledRows encIntFormulaMatrix (encList (encList encLinearDag)) := by
  unfold compiledRows IntFormulaMatrix.entryTokens
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))

/-- **Polynomial-time computability of `higmanLinearize`** ([GargGurvitsOliveiraWigderson2020],
Appendix A.1, Proposition A.2, pp. 57-59): runs in deterministic polynomial time on a multi-tape
Turing machine under `encIntFormulaMatrix` and `encIntMatrixTuple`. -/
theorem higmanLinearize_computableInPolyTime :
    ComputableInPolyTime higmanLinearize encIntFormulaMatrix encIntMatrixTuple :=
  encIntMatrixTuple_mk_polyTime (by polytime) <| ComputableInPolyTime.mapWithInput (by polytime) <|
    IntTable.enc_mk_polyTime (by polytime) (by polytime) <|
      Cslib.computableInPolyTime_tabulateTable (by polytime) (by polytime) <| by
        polytime [linearizedEntry, cellCoeff, dagCell, dagOfLeaf, zeroCell, constCell]
end CompilerPolyTime

/-! ### Concrete `2 × 2` Higman example (`[[1, x], [y, z + x * y]]`, GGOW p. 58) -/

section ConcreteWitness
private def ggowExamplePhi : Matrix (Fin 2) (Fin 2) (Formula (arithSignature ℤ) 3) :=
  !![.gate (.const 1) Fin.elim0, .input 0;
     .input 1, .gate .add ![.input 2, .gate .mul ![.input 0, .input 1]]]

/-- Executable verification of `higmanLinearize` on `[[1, x], [y, z + x * y]]`: dim `38`, `4`
well-formed `38 × 38` tables with entries in `{-1, 0, 1}`. -/
private example :
    let T := higmanLinearize (IntFormulaMatrix.ofMatrix ggowExamplePhi)
    T.dim = 38 ∧ T.matrices.length = 4 ∧
      T.matrices.all fun M => M.numRows == 38 && M.numCols == 38 &&
        M.rows.all fun row => row.all fun z => z == -1 || z == 0 || z == 1 := by decide
/-- Non-vacuity witness at `d = 1` over `ℚ` at `(x, y, z) = (0, 0, 1)`. -/
private example :
    (evalHigmanLinearize ggowExamplePhi
      (![0, 0, 1] : Fin 3 → Matrix (Fin 1) (Fin 1) ℚ)).det ≠ 0 := by
  rw [det_higmanLinearize_ne_zero_iff,
    show evalFormulaMatrix ggowExamplePhi (![0, 0, 1] : Fin 3 → Matrix (Fin 1) (Fin 1) ℚ) = 1 from
      Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
          simp [ggowExamplePhi, evalZ], Matrix.det_one]
  exact one_ne_zero
/-- Non-vacuity witness at `d = 2` over `ℚ` with `z = 0` (`X = E₀₁, Y = E₁₀, Z = 0`). -/
private example :
    (evalHigmanLinearize ggowExamplePhi
      (![!![0, 1; 0, 0], !![0, 0; 1, 0], 0] : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)).det ≠ 0 := by
  rw [det_higmanLinearize_ne_zero_iff]
  set X : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := ![!![0, 1; 0, 0], !![0, 0; 1, 0], 0]
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := Matrix.of fun p q =>
    if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (0, 1) ∧ q = (0, 1)) ∨
        (p = (1, 0) ∧ q = (1, 0)) ∨ (p = (1, 1) ∧ q = (0, 0)) then 1
    else if p = (1, 1) ∧ q = (1, 1) then -1 else 0
  have hmul : evalFormulaMatrix ggowExamplePhi X * B = 1 :=
    Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [ggowExamplePhi, evalZ, X, B, Matrix.mul_apply, Fintype.sum_prod_type]
  exact fun hd => zero_ne_one (α := ℚ) <| by
    simpa [Matrix.det_mul, hd] using congrArg Matrix.det hmul
/-- Sharpness witness for `[Infinite K]` in `exists_det_evalLinearBlock_ne_zero_iff_homogeneous`. -/
private example :
    let A₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
    let A₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    (∃ (T₀ T₁ : Matrix (Fin 1) (Fin 1) (ZMod 2)), (A₀ ⊗ₖ T₀ + A₁ ⊗ₖ T₁).det ≠ 0) ∧
    ∀ X : Matrix (Fin 1) (Fin 1) (ZMod 2), (A₀ ⊗ₖ 1 + A₁ ⊗ₖ X).det = 0 :=
  ⟨⟨0, 1, by decide⟩, by decide⟩
end ConcreteWitness
end Cslib.Circuits.Arithmetic.Noncommutative.Higman
