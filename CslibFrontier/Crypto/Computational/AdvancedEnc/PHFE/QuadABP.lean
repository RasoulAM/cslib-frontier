/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ABP.IKRandomizedEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualBasisSample
public import CslibFrontier.Crypto.Computational.AdvancedEnc.PHFE.Defs
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Defs
public import CslibFrontier.Crypto.Computational.Pairing.SXDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Tactic.PolyTime

/-!
# Quadratic-in-Private, ABP-in-Public Functionality for `SKPHFE`

Defines the `(ABP, deg 2)` partially-hiding functionality class `quadABPPHFEFunc S` over
`ZMod (S.primeOrder κ)` (strictly subsuming `(arith-NC^0, deg 2)`), the prepended-`1` arithmetic
branching program combinator `prependOne` isolating row `0` of `ikMatrix` as `[1, 0, …, 0]`, a
deterministic polynomial-time compiler from `SPRG.Defs.SparseTerm` lists (`HasArithNC0Deg2`) into
`QuadABPFn`, additive zero-sum shares `zeroSumShares`, affine IK edge-coefficient extraction
`ikEdgeCoeffs`, and executable division-free ABP/Schur-weight evaluation.

## Main definitions

* `Cslib.Crypto.PHFE.prependOne`: prepends a unit-weight source edge to a `MatrixABP`.
* `Cslib.Crypto.PHFE.augVec`, `evalPrivAug`: augmented vector `(1, v_0, …, v_{n-1})`.
* `Cslib.Crypto.PHFE.QuadABPTerm`, `QuadABPFn`, `quadABPPHFEFunc`: wire-encoded `(ABP, deg 2)`
  partially-hiding functionality class.
* `Cslib.Crypto.PHFE.sparseUnitVec`, `compileSparseTermToQuadABP`,
  `compileSparsePolyListToQuadABP`: polynomial-time compiler from `SparseTerm` lists to `QuadABPFn`.
* `Cslib.Crypto.PHFE.phfeSlotALen`, `phfeSlotBLen`, `phfeDim`, `outputKeyCount`, `totalKeyCount`,
  `outputRandCount`, `totalRandCount`, `zeroSumShares`, `ikEdgeCoeffs`: layout dimensions,
  zero-sum shares, and affine IK matrix coefficients.
* `Cslib.Crypto.PHFE.PHFEPp`, `PHFEMsk`, `PHFESk`, `PHFECt`: wire-level structured records and
  framed encodings/decoders for the `(ABP, deg 2)` `SKPHFE` construction.
* `Cslib.Crypto.PHFE.phfeTermEvalAndWeights`: executable division-free ABP evaluation and
  Schur weights via `IKRandomizedEncoding`.

## Main results

* `Cslib.Crypto.PHFE.eval_prependOne`, `schurWeight_prependOne`,
  `ikPublicXEncode_prependOne_zero`, `ikPublicXEncode_prependOne_succ`: algebraic API for
  prepended-`1` ABPs.
* `Cslib.Crypto.PHFE.eval_compileSparseTermToQuadABP`,
  `eval_compileSparsePolyListToQuadABP`, `computableInPolyTime_compileSparsePolyListToQuadABP`,
  `computableInPolyTime_compileSparsePolyList`: exactness and uniform varying-modulus
  polynomial-time certification of the `(arith-NC^0, deg 2)` compiler.
* `Cslib.Crypto.PHFE.sum_zeroSumShares_zmod`, `dotProduct_ikEdgeCoeffs`,
  `phfeTermEvalAndWeights_spec`: algebraic identities for zero-sum shares, affine IK edge
  coefficients, and executable Schur-weight soundness.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix A, Definitions A.1-A.3, pp. 36-37).
* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*][IshaiKushilevitz2002] (ICALP 2002; public-`x` ABP randomized encodings).
* Builds on in-repo `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `46966f3adca4574fe44e5e50c5df408f8cc4174c`), including direct imports
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean`
  (Samuel Schlesinger, Karn Seth),
  and `CslibFrontier/Computability/Circuit/Arithmetic/ABP/IKRandomizedEncoding.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/IPFE/DualBasisSample.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/PHFE/Defs.lean`,
  `CslibFrontier/Crypto/Computational/Obfuscation/SPRG/Defs.lean`,
  `CslibFrontier/Crypto/Computational/Pairing/SXDH.lean` (Samuel Schlesinger), as well as
  transitive APIs `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`
  (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/ZModLinAlg.lean`
  (Edward Lockhart), and `CslibFrontier/Crypto/Computational/LWE/PrimeModulus.lean`
  (Samuel Schlesinger, real-roots).
-/

public section

namespace Cslib.Crypto.PHFE

open Cslib Cslib.Crypto Cslib.Crypto.AdvancedEnc.IPFE Cslib.Complexity.ZModLinAlg
open Cslib.Circuits.Arithmetic.ABP Cslib.Circuits.Arithmetic.Hierarchy
open Cslib.Crypto.Obfuscation.SPRG Cslib.ForMathlib.Matrix Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### Prepended-1 arithmetic branching programs -/

section PrependOne

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- Prepend a fresh source vertex connected only to the original source by constant edge `1`.
Row `0` of `(prependOne P).ikMatrix x` is `[1, 0, …, 0]`, independent of `x`. -/
@[expose] def prependOne (P : MatrixABP R n (k + 1)) : MatrixABP R n (k + 2) where
  edge p :=
    if h0 : p.row.val = 0 then
      if p.col.val = 1 then ⟨1, fun _ => 0⟩ else AffineLabel.ofScalar 0
    else
      P.edge ⟨⟨p.row.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
          (Nat.le_of_lt_succ p.row.isLt)⟩,
        ⟨p.col.val - 1, Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.lt) Nat.one_pos)
          (Nat.le_of_lt_succ p.col.isLt)⟩,
        Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) p.lt⟩

/-- Entry `(0, 0)` of `(prependOne P).ikMatrix x` is `1`. -/
@[scoped grind =]
theorem ikMatrix_prependOne_zero_zero (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    (prependOne P).ikMatrix x 0 0 = 1 := by
  rw [MatrixABP.ikMatrix_apply_of_le _ _ le_rfl]
  simp [prependOne, AffineLabel.eval]

/-- Entry `(0, j.succ)` of `(prependOne P).ikMatrix x` is `0`. -/
@[scoped grind =]
theorem ikMatrix_prependOne_zero_succ (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (j : Fin (k + 1)) : (prependOne P).ikMatrix x 0 j.succ = 0 := by
  rw [MatrixABP.ikMatrix_apply_of_le _ _ (Fin.zero_le _)]
  simp [prependOne, AffineLabel.ofScalar, AffineLabel.eval]

/-- Entry `(t.succ, 0)` of `(prependOne P).ikMatrix x` is `-1` at `t = 0` and `0` otherwise. -/
@[simp, scoped grind =]
theorem ikMatrix_prependOne_succ_zero (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (t : Fin (k + 1)) :
    (prependOne P).ikMatrix x t.succ 0 = if t = 0 then -1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [ite_eq_left rfl, MatrixABP.ikMatrix_apply_subdiag]
    ext
    simp
  · rw [ite_eq_right ht, MatrixABP.ikMatrix_apply_below_subdiag]
    change 1 < t.val + 1
    exact Nat.succ_lt_succ (Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht))

/-- Lower-right block `(t.succ, j.succ)` of `(prependOne P).ikMatrix x` equals
`P.ikMatrix x t j`. -/
@[simp, scoped grind =]
theorem ikMatrix_prependOne_succ_succ (P : MatrixABP R n (k + 1)) (x : Fin n → R)
    (t j : Fin (k + 1)) : (prependOne P).ikMatrix x t.succ j.succ = P.ikMatrix x t j := by
  rcases le_or_gt t j with hle | hgt
  · rw [MatrixABP.ikMatrix_apply_of_le _ _ (Fin.succ_le_succ_iff.mpr hle),
      MatrixABP.ikMatrix_apply_of_le _ _ hle]
    simp only [prependOne, Fin.val_castSucc, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  · by_cases hsub : t.val = j.val + 1
    · rw [MatrixABP.ikMatrix_apply_subdiag _ _ (Fin.ext (by simp [hsub])),
        MatrixABP.ikMatrix_apply_subdiag _ _ (Fin.ext (by simp [hsub]))]
    · have hlt : j.val + 1 < t.val := by omega
      have hlt' : j.succ.succ < t.succ.castSucc := Nat.succ_lt_succ hlt
      rw [MatrixABP.ikMatrix_apply_below_subdiag _ _ hlt',
        MatrixABP.ikMatrix_apply_below_subdiag _ _ hlt]

/-- Prepending a unit edge preserves ABP evaluation identically. -/
@[simp, scoped grind =]
theorem eval_prependOne (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    (prependOne P).eval x = P.eval x := by
  rw [MatrixABP.eval_eq_det_ikMatrix, MatrixABP.eval_eq_det_ikMatrix, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ]
  have hrest : ∑ i : Fin (k + 1),
      (-1 : R) ^ (i.succ : ℕ) * (prependOne P).ikMatrix x 0 i.succ *
        (((prependOne P).ikMatrix x).submatrix Fin.succ i.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [ikMatrix_prependOne_zero_succ, mul_zero, zero_mul]
  rw [hrest, add_zero, ikMatrix_prependOne_zero_zero]
  have hsub : ((prependOne P).ikMatrix x).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
      P.ikMatrix x := by
    ext i j
    simp [Fin.succAbove_zero]
  rw [hsub]
  simp

private theorem schurWeight_unique {E : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (hE : IsIKHessenberg E) {w : Fin (k + 2) → R} (hlast : w (Fin.last (k + 1)) = 1)
    (horth : ∀ i : Fin (k + 1), E i.succ ⬝ᵥ w = 0) : w = schurWeight E := by
  set U : Matrix (Fin (k + 1)) (Fin (k + 1)) R := -E.submatrix Fin.succ Fin.castSucc
  set v : Fin (k + 1) → R := fun i => E i.succ (Fin.last (k + 1))
  have hUw : U *ᵥ (fun j : Fin (k + 1) => w j.castSucc) = v := by
    funext i
    have hi := horth i
    rw [dotProduct, Fin.sum_univ_castSucc, hlast, mul_one] at hi
    rw [Matrix.mulVec, dotProduct]
    have hneg : ∑ j : Fin (k + 1), U i j * w j.castSucc =
        -(∑ j : Fin (k + 1), E i.succ j.castSucc * w j.castSucc) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [U]
    rw [hneg]
    exact neg_eq_of_add_eq_zero_right hi
  have hpref : (fun j : Fin (k + 1) => w j.castSucc) = unitUpperInv U *ᵥ v := by
    rw [← hUw, Matrix.mulVec_mulVec, unitUpperInv_mul hE, Matrix.one_mulVec]
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [schurWeight, hlast]
  · simpa [schurWeight] using congrFun hpref j'

/-- The Schur weights of `(prependOne P).ikMatrix x` are
`Fin.cases (P.eval x) (schurWeight (P.ikMatrix x))`. -/
@[simp, scoped grind =]
theorem schurWeight_prependOne (P : MatrixABP R n (k + 1)) (x : Fin n → R) :
    schurWeight ((prependOne P).ikMatrix x) =
      Fin.cases (P.eval x) (schurWeight (P.ikMatrix x)) := by
  have hH := isIKHessenberg_ikMatrix P x
  refine (schurWeight_unique (isIKHessenberg_ikMatrix (prependOne P) x) ?_ ?_).symm
  · rw [← Fin.succ_last, Fin.cases_succ]
    simp [schurWeight]
  · intro i
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, ikMatrix_prependOne_succ_zero,
      ikMatrix_prependOne_succ_succ]
    refine Fin.cases ?_ (fun t => ?_) i
    · simp only [↓reduceIte, neg_one_mul]
      change -P.eval x + linearReconstruct (P.ikMatrix x) = 0
      rw [linearReconstruct_eq_det hH, P.eval_eq_det_ikMatrix x, neg_add_cancel]
    · simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
      exact dotProduct_schurWeight_succ hH t

/-- Coordinate `0` of `ikPublicXEncode (prependOne P)` is `y - rL 0` (independent of `x`). -/
@[simp, scoped grind =]
theorem ikPublicXEncode_prependOne_zero (P : MatrixABP R n (k + 1)) (x : Fin n → R) (y : R)
    (rL : Fin (k + 1) → R) :
    ikPublicXEncode (prependOne P) x y rL 0 = y - rL 0 := by
  simp only [ikPublicXEncode, ikMatrix_prependOne_zero_zero, mul_one,
    ikMatrix_prependOne_succ_zero, mul_ite, mul_neg, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]

/-- Coordinate `j.succ` of `ikPublicXEncode (prependOne P)` is purely linear in `(rL, P.ikMatrix x)`
(independent of `y`). -/
@[simp, scoped grind =]
theorem ikPublicXEncode_prependOne_succ (P : MatrixABP R n (k + 1)) (x : Fin n → R) (y : R)
    (rL : Fin (k + 1) → R) (j : Fin (k + 1)) :
    ikPublicXEncode (prependOne P) x y rL j.succ = ∑ t : Fin (k + 1), rL t * P.ikMatrix x t j := by
  simp only [ikPublicXEncode, ikMatrix_prependOne_zero_succ, mul_zero, zero_add,
    ikMatrix_prependOne_succ_succ]

end PrependOne

/-! ### `(ABP, deg 2)` functionality class and `(arith-NC^0, deg 2)` compiler -/

/-- Augmented vector `(1, v_0, …, v_{n-1}) : Fin (n + 1) → R`. -/
abbrev augVec {R : Type*} [One R] {n : ℕ} (v : Fin n → R) : Fin (n + 1) → R :=
  Fin.cons 1 v

/-- One term `P(X) * Y'_{idxA} * Y'_{idxB}` of a quadratic-in-private, ABP-in-public function,
where `Y' = (1, Y_0, …, Y_{nPriv-1})`. The ABP matrix dimension is `dimPred + 1 ≥ 1`. -/
@[ext] structure QuadABPTerm where
  /-- One less than the ABP matrix dimension (`matrixDim = dimPred + 1`, encoded in unary). -/
  dimPred : ℕ
  /-- Forward edge label table `edges[i][j] = const :: [coeff_0, …, coeff_{nPub-1}]`. -/
  edges : List (List (List ℕ))
  /-- First augmented private index (`0` selects `1`; `j + 1` selects `Y_j`). -/
  idxA : ℕ
  /-- Second augmented private index (`0` selects `1`; `j + 1` selects `Y_j`). -/
  idxB : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding and total polynomial-time decoder for `QuadABPTerm`. -/
dec_structure encQuadABPTerm decQuadABPTerm : QuadABPTerm where
  dimPred : Decoder.unary,
  edges : (Decoder.list (Decoder.list (Decoder.list Decoder.nat))),
  idxA : Decoder.nat,
  idxB : Decoder.nat

/-- Multi-output quadratic-in-private, ABP-in-public function descriptor `f(X, Y)`. -/
@[ext] structure QuadABPFn where
  /-- Number of public input variables `|X|` (unary). -/
  nPub : ℕ
  /-- Number of private input variables `|Y|` (unary). -/
  nPriv : ℕ
  /-- For each output coordinate `r`, the list of `QuadABPTerm` summands. -/
  outputs : List (List QuadABPTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding and total polynomial-time decoder for `QuadABPFn`. -/
dec_structure encQuadABPFn decQuadABPFn : QuadABPFn where
  nPub : Decoder.unary,
  nPriv : Decoder.unary,
  outputs : (Decoder.list (Decoder.list decQuadABPTerm))

/-- View a `QuadABPTerm` as an `ABPCode` of modulus `q`, `nPub` variables, and dimension
`t.dimPred + 1`. -/
@[expose] def QuadABPTerm.toABPCode (q nPub : ℕ) (t : QuadABPTerm) : ABPCode where
  modulus := q
  numVars := nPub
  matrixDim := t.dimPred + 1
  edges := t.edges

/-- Interpret a `QuadABPTerm` as a `MatrixABP (ZMod q) nPub (t.dimPred + 1)`. -/
@[expose] def QuadABPTerm.toMatrixABP (q nPub : ℕ) (t : QuadABPTerm) :
    MatrixABP (ZMod q) nPub (t.dimPred + 1) :=
  (t.toABPCode q nPub).toMatrixABP

/-- Evaluate the augmented private vector `Y' = (1, Y_0, …, Y_{nPriv-1})` at index `idx` (returning
`0` if `idx ≥ nPriv + 1`). -/
@[expose] def evalPrivAug {q nPriv : ℕ} (Y : Fin nPriv → ZMod q) (idx : ℕ) : ZMod q :=
  if h : idx < nPriv + 1 then augVec Y ⟨idx, h⟩ else 0

@[simp, scoped grind =]
theorem evalPrivAug_zero {q nPriv : ℕ} (Y : Fin nPriv → ZMod q) : evalPrivAug Y 0 = 1 := by
  simp [evalPrivAug]

@[simp, scoped grind =]
theorem evalPrivAug_succ_of_lt {q nPriv : ℕ} (Y : Fin nPriv → ZMod q) {j : ℕ} (hj : j < nPriv) :
    evalPrivAug Y (j + 1) = Y ⟨j, hj⟩ := by
  have h : j + 1 < nPriv + 1 := Nat.succ_lt_succ hj
  rw [evalPrivAug, dite_eq_left h]
  rfl

@[simp, scoped grind =]
theorem evalPrivAug_of_ge {q nPriv : ℕ} (Y : Fin nPriv → ZMod q) {idx : ℕ} (h : nPriv + 1 ≤ idx) :
    evalPrivAug Y idx = 0 := by
  rw [evalPrivAug, dite_eq_right (not_lt.mpr h)]

/-- Evaluate one `QuadABPTerm` at `(X, Y)`. -/
@[expose] noncomputable def QuadABPTerm.eval {q nPub nPriv : ℕ} (t : QuadABPTerm)
    (X : Fin nPub → ZMod q) (Y : Fin nPriv → ZMod q) : ZMod q :=
  (t.toMatrixABP q nPub).eval X * evalPrivAug Y t.idxA * evalPrivAug Y t.idxB

/-- Evaluate a multi-output `QuadABPFn` at `(X, Y)`. -/
@[expose] noncomputable def QuadABPFn.eval {q : ℕ} (f : QuadABPFn)
    (X : Fin f.nPub → ZMod q) (Y : Fin f.nPriv → ZMod q) (r : Fin f.outputs.length) : ZMod q :=
  ((f.outputs.getD r.val []).map fun t => t.eval X Y).sum

/-- The `(ABP, deg 2)` partially-hiding functionality class over `ZMod (S.primeOrder κ)` for any
`S : PrimePairingSetup`. -/
@[expose] noncomputable def quadABPPHFEFunc (S : PrimePairingSetup) : PHFEFunctionality where
  prime := S.primeOrder
  Fn _ := QuadABPFn
  encFn _ := encQuadABPFn
  pubLen _ f := f.nPub
  privLen _ f := f.nPriv
  outLen _ f := f.outputs.length
  eval _ f X Y := f.eval X Y

/-- Sparse vector of length `len` holding `val` at position `idx` and `0` elsewhere. -/
@[expose] def sparseUnitVec (len idx val : ℕ) : List ℕ :=
  (List.range len).map fun i => if i == idx then val else 0

@[simp, scoped grind =]
theorem length_sparseUnitVec (len idx val : ℕ) : (sparseUnitVec len idx val).length = len := by
  simp [sparseUnitVec]

/-- Compile a `SparseTerm q` (`CslibFrontier/Crypto/Computational/Obfuscation/SPRG/Defs.lean`)
into a chain `QuadABPTerm` of dimension `t.pubVars.length + 1`. -/
@[expose] def compileSparseTermToQuadABP (q nPub nPriv : ℕ) (t : SparseTerm q) : QuadABPTerm :=
  let k := t.pubVars.length
  let edges := (List.range (k + 2)).map fun i =>
    (List.range (k + 2)).map fun j =>
      if j == i + 1 then
        if i == 0 then [t.coeff.val]
        else
          let v := t.pubVars.getD (i - 1) 0
          if v < nPub then 0 :: sparseUnitVec nPub v 1 else [1]
      else []
  let privIdx (j : ℕ) : ℕ := if j < nPriv then j + 1 else 0
  let idxA := match t.privVars with | [] => 0 | j :: _ => privIdx j
  let idxB := match t.privVars with | [] => 0 | [_] => 0 | _ :: j :: _ => privIdx j
  ⟨k, edges, idxA, idxB⟩

@[simp, scoped grind =]
theorem dimPred_compileSparseTermToQuadABP (q nPub nPriv : ℕ) (t : SparseTerm q) :
    (compileSparseTermToQuadABP q nPub nPriv t).dimPred = t.pubVars.length := rfl

/-- Compile a multi-output list of `SparseTerm q` polynomials into a `QuadABPFn`. -/
@[expose] def compileSparsePolyListToQuadABP (q nPub nPriv : ℕ)
    (polys : List (List (SparseTerm q))) : QuadABPFn where
  nPub := nPub
  nPriv := nPriv
  outputs := polys.map fun ts => ts.map (compileSparseTermToQuadABP q nPub nPriv)

private theorem toMatrixABP_compileSparseTerm_edge {q nPub nPriv : ℕ} [NeZero q]
    (t : SparseTerm q) (X : Fin nPub → ZMod q) (p : StrictUpperIdx (t.pubVars.length + 2)) :
    (((compileSparseTermToQuadABP q nPub nPriv t).toMatrixABP q nPub).edge p).eval X =
      if p.col.val = p.row.val + 1 then
        if p.row.val = 0 then t.coeff
        else
          if h : t.pubVars.getD (p.row.val - 1) 0 < nPub then
            X ⟨t.pubVars.getD (p.row.val - 1) 0, h⟩
          else 1
      else 0 := by
  have hi : p.row.val < t.pubVars.length + 2 := p.row.isLt
  have hj : p.col.val < t.pubVars.length + 2 := p.col.isLt
  have hrow : ((compileSparseTermToQuadABP q nPub nPriv t).edges.getD p.row.val []).getD
      p.col.val [] =
      if p.col.val == p.row.val + 1 then
        if p.row.val == 0 then [t.coeff.val]
        else
          let v := t.pubVars.getD (p.row.val - 1) 0
          if v < nPub then 0 :: sparseUnitVec nPub v 1 else [1]
      else [] := by
    simp only [compileSparseTermToQuadABP]
    rw [List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
  change ((compileSparseTermToQuadABP q nPub nPriv t).edges.getD p.row.val [] |>.getD p.col.val []
      |>.getD 0 0 : ZMod q) +
      ∑ k : Fin nPub,
        (((compileSparseTermToQuadABP q nPub nPriv t).edges.getD p.row.val [] |>.getD p.col.val []
          |>.getD (k.val + 1) 0 : ZMod q)) * X k = _
  rw [hrow]
  by_cases hstep : p.col.val = p.row.val + 1
  · simp only [hstep, beq_self_eq_true, ↓reduceIte]
    by_cases h0 : p.row.val = 0
    · simp [h0]
    · simp only [h0, beq_iff_eq, ↓reduceIte]
      split_ifs with hv
      · simp only [List.getD_cons_zero, Nat.cast_zero, zero_add, List.getD_cons_succ,
          sparseUnitVec]
        rw [Finset.sum_eq_single ⟨t.pubVars.getD (p.row.val - 1) 0, hv⟩]
        · rw [List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map,
            List.getElem?_range hv]
          simp
        · intro b _ hb
          rw [List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map,
            List.getElem?_range b.isLt]
          have hne : b.val ≠ t.pubVars.getD (p.row.val - 1) 0 := fun heq => hb (Fin.ext heq)
          simp only [Option.map_some, Option.getD_some, beq_iff_eq]
          rw [ite_eq_right hne]
          simp
        · exact fun h => absurd (Finset.mem_univ _) h
      · simp
  · simp [hstep]

private theorem pathSums_compileSparseTerm {q nPub nPriv : ℕ} [NeZero q]
    (t : SparseTerm q) (X : Fin nPub → ZMod q) :
    ∀ (r : ℕ) (hr : r ≤ t.pubVars.length),
      ((compileSparseTermToQuadABP q nPub nPriv t).toMatrixABP q nPub).pathSums X
          ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ =
        t.coeff * ((t.pubVars.take r).map fun i => if h : i < nPub then X ⟨i, h⟩ else 1).prod
  | 0, hr => by
    let P : MatrixABP (ZMod q) nPub (t.pubVars.length + 1) :=
      (compileSparseTermToQuadABP q nPub nPriv t).toMatrixABP q nPub
    change P.pathSums X (Fin.succ (0 : Fin (t.pubVars.length + 1))) = _
    rw [MatrixABP.pathSums_succ]
    change (∑ j : Fin 1, P.pathSums X ⟨j.val, by omega⟩ *
      (P.edge ⟨⟨j.val, by omega⟩, (0 : Fin (t.pubVars.length + 1)).succ,
        j.isLt⟩).eval X) = _
    rw [Fin.sum_univ_one]
    change P.pathSums X 0 * (P.edge ⟨0, (0 : Fin (t.pubVars.length + 1)).succ,
      Fin.succ_pos 0⟩).eval X = _
    simp only [MatrixABP.pathSums_zero, one_mul, List.take_zero, List.map_nil, List.prod_nil,
      mul_one]
    exact toMatrixABP_compileSparseTerm_edge (nPriv := nPriv) t X
      ⟨0, (0 : Fin (t.pubVars.length + 1)).succ, Fin.succ_pos 0⟩
  | r + 1, hr => by
    let P : MatrixABP (ZMod q) nPub (t.pubVars.length + 1) :=
      (compileSparseTermToQuadABP q nPub nPriv t).toMatrixABP q nPub
    let colIdx : Fin (t.pubVars.length + 1) := ⟨r + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hr)⟩
    change P.pathSums X colIdx.succ = _
    rw [MatrixABP.pathSums_succ]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · have ih : P.pathSums X ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hr))⟩ =
          t.coeff * ((t.pubVars.take r).map fun i => if h : i < nPub then X ⟨i, h⟩ else 1).prod :=
        pathSums_compileSparseTerm (nPriv := nPriv) t X r (Nat.le_of_succ_le hr)
      simp only [Fin.val_last]
      change P.pathSums X ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hr))⟩ *
        (P.edge ⟨⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hr))⟩,
          colIdx.succ, Nat.lt_succ_self (r + 1)⟩).eval X = _
      rw [ih]
      have hedge := toMatrixABP_compileSparseTerm_edge (nPriv := nPriv) t X
        ⟨⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hr))⟩, colIdx.succ,
          Nat.lt_succ_self (r + 1)⟩
      simp only [colIdx, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hedge
      change _ * ((P.edge ⟨⟨r + 1, _⟩, colIdx.succ, _⟩).eval X) = _
      rw [hedge, List.take_succ_eq_append_getElem (by omega : r < t.pubVars.length),
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, mul_assoc]
      congr 2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < t.pubVars.length)]
    · intro a _ ha
      have haLt : a.val < t.pubVars.length + 2 := by omega
      have hedge := toMatrixABP_compileSparseTerm_edge (nPriv := nPriv) t X
        ⟨⟨a.val, haLt⟩, colIdx.succ, a.isLt⟩
      have hne : r + 2 ≠ a.val + 1 := fun heq => ha (Fin.ext (by
        simp only [Fin.val_last]
        omega))
      simp only [colIdx, Fin.val_succ, hne, ↓reduceIte] at hedge
      change _ * ((P.edge ⟨⟨a.val, haLt⟩, colIdx.succ, _⟩).eval X) = 0
      rw [hedge, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact evaluation preservation of `compileSparseTermToQuadABP` for every `SparseTerm` with
private degree `≤ 2`. -/
theorem eval_compileSparseTermToQuadABP {q nPub nPriv : ℕ} [NeZero q] (t : SparseTerm q)
    (hdeg : t.privVars.length ≤ 2) (X : Fin nPub → ZMod q) (Y : Fin nPriv → ZMod q) :
    (compileSparseTermToQuadABP q nPub nPriv t).eval X Y =
      MvPolynomial.eval (Sum.elim X Y) (t.toMvPoly nPub nPriv) := by
  have hpub : ((compileSparseTermToQuadABP q nPub nPriv t).toMatrixABP q nPub).eval X =
      t.coeff * (t.pubVars.map fun i => if h : i < nPub then X ⟨i, h⟩ else 1).prod := by
    have h := pathSums_compileSparseTerm (nPriv := nPriv) t X t.pubVars.length le_rfl
    simpa [MatrixABP.eval, Fin.last] using h
  have hpriv : evalPrivAug Y (compileSparseTermToQuadABP q nPub nPriv t).idxA *
      evalPrivAug Y (compileSparseTermToQuadABP q nPub nPriv t).idxB =
      (t.privVars.map fun j => if h : j < nPriv then Y ⟨j, h⟩ else 1).prod := by
    rcases hpv : t.privVars with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [compileSparseTermToQuadABP, hpv]
    · simp only [compileSparseTermToQuadABP, hpv, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, evalPrivAug_zero]
      split_ifs with ha <;> simp [ha]
    · cases l with
      | nil =>
        simp only [compileSparseTermToQuadABP, hpv, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        by_cases ha : a < nPriv <;> by_cases hb : b < nPriv <;> simp [ha, hb]
      | cons _ _ => simp [hpv] at hdeg
  rw [QuadABPTerm.eval, mul_assoc, hpub, hpriv]
  simp [SparseTerm.toMvPoly, map_mul, map_list_prod, List.map_map, Function.comp_def,
    apply_dite (MvPolynomial.eval (Sum.elim X Y)), mul_assoc]

/-- Exact multi-output evaluation preservation of `compileSparsePolyListToQuadABP`. -/
theorem eval_compileSparsePolyListToQuadABP {q nPub nPriv : ℕ} [NeZero q]
    (polys : List (List (SparseTerm q)))
    (hdeg : ∀ ts ∈ polys, ∀ t ∈ ts, t.privVars.length ≤ 2)
    (X : Fin nPub → ZMod q) (Y : Fin nPriv → ZMod q)
    (r : Fin (compileSparsePolyListToQuadABP q nPub nPriv polys).outputs.length) :
    (compileSparsePolyListToQuadABP q nPub nPriv polys).eval X Y r =
      MvPolynomial.eval (Sum.elim X Y)
        (sparsePolyToMvPoly nPub nPriv (polys.getD r.val [])) := by
  have hr : r.val < polys.length := by simpa [compileSparsePolyListToQuadABP] using r.isLt
  simp only [QuadABPFn.eval, compileSparsePolyListToQuadABP, sparsePolyToMvPoly,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some,
    Option.getD_some, List.map_map, map_list_sum]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  exact eval_compileSparseTermToQuadABP t (hdeg _ (List.getElem_mem hr) t ht) X Y

/-! ### Uniform polynomial-time compilation of sparse polynomials -/

/-- `sparseUnitVec` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sparseUnitVec :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sparseUnitVec p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encNat) (encList encNat) := by
  unfold sparseUnitVec
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat) (by polytime) ?_
  have hcmp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2 == p.1.1.2)
      (encProd (encProd (encProd encUnary encNat) encNat) encUnary) encBool :=
    (ComputableInPolyTime.unary_to_binary.comp (by polytime)).beq (by polytime)
  exact ComputableInPolyTime.ite hcmp (by polytime) (.const 0)

private structure RawSparseTerm where
  coeff : ℤ
  pubVars : List ℕ
  privVars : List ℕ

private enc_structure encRawSparseTerm : RawSparseTerm where
  coeff : encIntBin, pubVars : (encList encNat), privVars : (encList encNat)

private def compileRawSparseTerm (nPub nPriv : ℕ) (t : RawSparseTerm) : QuadABPTerm :=
  let k := t.pubVars.length
  let edges := (List.range (k + 2)).map fun i =>
    (List.range (k + 2)).map fun j =>
      if j == i + 1 then
        if i == 0 then [t.coeff.natAbs]
        else
          let v := t.pubVars.getD (i - 1) 0
          if v < nPub then 0 :: sparseUnitVec nPub v 1 else [1]
      else []
  let privIdx (j : ℕ) : ℕ := if j < nPriv then j + 1 else 0
  let idxA := match t.privVars with | [] => 0 | j :: _ => privIdx j
  let idxB := match t.privVars with | [] => 0 | [_] => 0 | _ :: j :: _ => privIdx j
  ⟨k, edges, idxA, idxB⟩

private def sparseTermToRaw {q : ℕ} (t : SparseTerm q) : RawSparseTerm :=
  ⟨(t.coeff.val : ℤ), t.pubVars, t.privVars⟩

private theorem encSparseTerm_eq_raw {q : ℕ} [NeZero q] (t : SparseTerm q) :
    encSparseTerm q t = encRawSparseTerm (sparseTermToRaw t) := by
  rw [encSparseTerm_apply, encRawSparseTerm_apply]
  simp only [encSparseTermFields, encRawSparseTermFields, sparseTermToRaw, encProd_apply]
  have hcoeff : PrimeLWE.encZMod q t.coeff = encIntBin (t.coeff.val : ℤ) := by
    change encIntBin (ZMod.cast t.coeff : ℤ) = encIntBin (t.coeff.val : ℤ)
    exact congrArg encIntBin (ZMod.cast_eq_val t.coeff)
  rw [hcoeff]

private theorem compileRawSparseTerm_toRaw {q : ℕ} (nPub nPriv : ℕ) (t : SparseTerm q) :
    compileRawSparseTerm nPub nPriv (sparseTermToRaw t) =
      compileSparseTermToQuadABP q nPub nPriv t := by
  simp [compileRawSparseTerm, compileSparseTermToQuadABP, sparseTermToRaw]

private theorem encList_map_of_eq {α β : Type} {eα : α ↪ List Bool} {eβ : β ↪ List Bool}
    (f : α → β) (hf : ∀ a, eα a = eβ (f a)) (l : List α) :
    encList eα l = encList eβ (l.map f) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, encList_cons, hf, ih]

private theorem computableInPolyTime_binLtUnary {α : Type} {enc : α ↪ List Bool}
    {a b : α → ℕ} (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool := by
  have _ : ComputableInPolyTime b enc encNat := ComputableInPolyTime.unary_to_binary.comp hb
  polytime

/-- **Uniform varying-modulus polynomial-time compilation**: compiling `polys : List (List
(SparseTerm (q a)))` into `QuadABPFn` is computable in polynomial time uniformly across inputs `a`
with varying nonzero modulus `q a`. -/
theorem computableInPolyTime_compileSparsePolyListToQuadABP {α : Type}
    {encIn : α ↪ List Bool} {q nPub nPriv : α → ℕ} [∀ a, NeZero (q a)]
    {polys : (a : α) → List (List (SparseTerm (q a)))}
    (hpub : ComputableInPolyTime nPub encIn encUnary)
    (hpriv : ComputableInPolyTime nPriv encIn encUnary)
    (hpolys : ComputableInPolyTime
      (fun a => encList (encList (encSparseTerm (q a))) (polys a)) encIn encBits) :
    ComputableInPolyTime
      (fun a => compileSparsePolyListToQuadABP (q a) (nPub a) (nPriv a) (polys a))
      encIn encQuadABPFn := by
  let P := (ℕ × ℕ) × RawSparseTerm
  let C := (P × ℕ) × ℕ
  let encP : P ↪ List Bool := encProd (encProd encUnary encUnary) encRawSparseTerm
  let encCell : C ↪ List Bool := encProd (encProd encP encUnary) encUnary
  have hcell : ComputableInPolyTime
      (fun a : C => if a.2 == a.1.2 + 1 then
        if a.1.2 == 0 then [a.1.1.2.coeff.natAbs] else
          let v := a.1.1.2.pubVars.getD (a.1.2 - 1) 0
          if v < a.1.1.1.1 then 0 :: sparseUnitVec a.1.1.1.1 v 1 else [1]
      else []) encCell (encList encNat) := by
    have _ : ComputableInPolyTime (fun a : C => a.1.1.2.coeff.natAbs) encCell encNat :=
      ComputableInPolyTime.intBin_natAbs.comp (by polytime)
    have hlt := computableInPolyTime_binLtUnary (enc := encCell)
      (a := fun a : C => a.1.1.2.pubVars.getD (a.1.2 - 1) 0)
      (b := fun a => a.1.1.1.1) (by polytime) (by polytime)
    have hcons := (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const (encIn := encCell) 0).prod
        (computableInPolyTime_sparseUnitVec.comp
          (g := fun a : C => ((a.1.1.1.1, a.1.1.2.pubVars.getD (a.1.2 - 1) 0), 1)) (by polytime)))
    simpa only [decide_eq_true_eq, Function.comp_apply] using ComputableInPolyTime.ite (by polytime)
      (ComputableInPolyTime.ite (by polytime) (by polytime)
        (ComputableInPolyTime.ite' hlt hcons (.const [1]))) (.const [])
  have hprivAt (pos : ℕ) : ComputableInPolyTime
      (fun p : P => if pos < p.2.privVars.length then
        if p.2.privVars.getD pos 0 < p.1.2 then p.2.privVars.getD pos 0 + 1 else 0 else 0)
      encP encNat := by
    have hpos : ComputableInPolyTime (fun p : P => decide (pos < p.2.privVars.length))
        encP encBool := by polytime
    have hlt := computableInPolyTime_binLtUnary (enc := encP)
      (a := fun p : P => p.2.privVars.getD pos 0) (b := fun p => p.1.2)
      (by polytime) (by polytime)
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hpos
      (ComputableInPolyTime.ite' hlt (by polytime : ComputableInPolyTime
        (fun p : P => p.2.privVars.getD pos 0 + 1) encP encNat) (.const 0)) (.const 0)
  have hterm : ComputableInPolyTime
      (fun p : P => compileRawSparseTerm p.1.1 p.1.2 p.2) encP encQuadABPTerm :=
    encQuadABPTerm_mk_polyTime (by polytime)
      (ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList (encList encNat))
        (by polytime) (ComputableInPolyTime.mapWithInput (encA := encUnary)
          (encB := encList encNat) (by polytime) hcell))
      ((hprivAt 0).of_enc_eq fun p => congrArg encNat (by cases p.2.privVars <;> simp))
      ((hprivAt 1).of_enc_eq fun p => congrArg encNat (by
        rcases p.2.privVars with _ | ⟨_, _ | _⟩ <;> simp))
  have hraw : ComputableInPolyTime (fun a => (polys a).map (List.map sparseTermToRaw))
      encIn (encList (encList encRawSparseTerm)) :=
    hpolys.of_enc_eq fun a =>
      (encList_map_of_eq (List.map sparseTermToRaw)
        (fun ts => encList_map_of_eq sparseTermToRaw encSparseTerm_eq_raw ts) (polys a)).symm
  have houts := ComputableInPolyTime.mapWithInput (encA := encList encRawSparseTerm)
    (encB := encList encQuadABPTerm)
    (f := fun a ts => ts.map (compileRawSparseTerm (nPub a) (nPriv a))) hraw
    (ComputableInPolyTime.mapWith hterm
      ((hpub.comp (ComputableInPolyTime.fst _ _)).prod
        (hpriv.comp (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.snd _ _))
  refine (encQuadABPFn_mk_polyTime hpub hpriv houts).of_enc_eq fun a => congrArg encQuadABPFn ?_
  ext <;> simp [compileSparsePolyListToQuadABP, List.map_map, Function.comp_def,
    compileRawSparseTerm_toRaw]

/-- Direct uniform varying-modulus compilation on `SPRG.Defs.SparsePolyList Param prime` (matching
`HasArithNC0Deg2.genPoly_poly` for downstream `NC⁰` FE consumers). -/
theorem computableInPolyTime_compileSparsePolyList {Param : Type}
    {encParam : Param ↪ List Bool} {prime nPub nPriv : Param → ℕ} [∀ p, NeZero (prime p)]
    (hpub : ComputableInPolyTime nPub encParam encUnary)
    (hpriv : ComputableInPolyTime nPriv encParam encUnary) :
    ComputableInPolyTime
      (fun x : SparsePolyList Param prime =>
        compileSparsePolyListToQuadABP (prime x.param) (nPub x.param) (nPriv x.param) x.polys)
      (encSparsePolyList Param encParam prime) encQuadABPFn :=
  computableInPolyTime_compileSparsePolyListToQuadABP
    (hpub.comp (encSparsePolyList_param_polyTime Param encParam prime ComputableInPolyTime.id'))
    (hpriv.comp (encSparsePolyList_param_polyTime Param encParam prime ComputableInPolyTime.id'))
    (encSparsePolyList_polys_polyTime Param encParam prime ComputableInPolyTime.id')

/-! ### 3-slot FH-IPFE dimensions, zero-sum shares, and affine IK edge coefficients -/

/-- Length of Slot A (`v ⊗ Y', u ⊗ Y', u ⊗ v, α X'`) in the 3-slot FH-IPFE vector. -/
@[expose] def phfeSlotALen (nPub nPriv : ℕ) : ℕ :=
  4 * (nPriv + 1) + 4 + (nPub + 1)

/-- Length of Slot B (`t Y', s Y', s t, α X'`, used by `Sim.encSim2`) in the 3-slot FH-IPFE. -/
@[expose] def phfeSlotBLen (nPub nPriv : ℕ) : ℕ :=
  2 * (nPriv + 1) + 1 + (nPub + 1)

/-- Total FH-IPFE vector dimension `phfeDim nPub nPriv = 6 * nPriv + 2 * nPub + 14`, strictly
linear in `nPub + nPriv + 1`. -/
@[expose] def phfeDim (nPub nPriv : ℕ) : ℕ :=
  phfeSlotALen nPub nPriv + phfeSlotBLen nPub nPriv + 1

/-- Closed-form linear formula for `phfeDim`. -/
@[simp, scoped grind =]
theorem phfeDim_eq (nPub nPriv : ℕ) : phfeDim nPub nPriv = 6 * nPriv + 2 * nPub + 14 := by
  simp only [phfeDim, phfeSlotALen, phfeSlotBLen]
  omega

@[fun_prop] theorem computableInPolyTime_phfeSlotBLen {α : Type} {encIn : α ↪ List Bool}
    {nPub nPriv : α → ℕ}
    (h1 : ComputableInPolyTime nPub encIn encUnary)
    (h2 : ComputableInPolyTime nPriv encIn encUnary) :
    ComputableInPolyTime (fun a => phfeSlotBLen (nPub a) (nPriv a)) encIn encUnary := by
  unfold phfeSlotBLen
  polytime

@[fun_prop] theorem computableInPolyTime_phfeDim {α : Type} {encIn : α ↪ List Bool}
    {nPub nPriv : α → ℕ}
    (h1 : ComputableInPolyTime nPub encIn encUnary)
    (h2 : ComputableInPolyTime nPriv encIn encUnary) :
    ComputableInPolyTime (fun a => phfeDim (nPub a) (nPriv a)) encIn encUnary := by
  unfold phfeDim phfeSlotALen phfeSlotBLen
  polytime

/-- Number of FH-IPFE key rows for one output's term list (`∑ (dimPred + 2)`). -/
@[expose] def outputKeyCount (terms : List QuadABPTerm) : ℕ :=
  (terms.map fun t => t.dimPred + 2).sum

/-- Total number of FH-IPFE key rows across all outputs of `f`. -/
@[expose] def totalKeyCount (f : QuadABPFn) : ℕ :=
  (f.outputs.map outputKeyCount).sum

/-- Number of randomness scalars (`rL` + zero-sum shares `σ`) for one output's term list. -/
@[expose] def outputRandCount (terms : List QuadABPTerm) : ℕ :=
  (terms.map fun t => t.dimPred + 1).sum + (terms.length - 1)

/-- Total number of randomness scalars drawn by `phfeKeyGenTyped` for `f`. -/
@[expose] def totalRandCount (f : QuadABPFn) : ℕ :=
  (f.outputs.map outputRandCount).sum

@[fun_prop] theorem computableInPolyTime_outputKeyCount :
    ComputableInPolyTime outputKeyCount (encList encQuadABPTerm) encUnary :=
  ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.map (by polytime))

@[fun_prop] theorem computableInPolyTime_outputRandCount :
    ComputableInPolyTime outputRandCount (encList encQuadABPTerm) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.map (by polytime))) (by polytime)

@[fun_prop] theorem computableInPolyTime_totalKeyCount :
    ComputableInPolyTime totalKeyCount encQuadABPFn encUnary :=
  ComputableInPolyTime.unary_sum.comp
    ((ComputableInPolyTime.map computableInPolyTime_outputKeyCount).comp (by polytime))

@[fun_prop] theorem computableInPolyTime_totalRandCount :
    ComputableInPolyTime totalRandCount encQuadABPFn encUnary :=
  ComputableInPolyTime.unary_sum.comp
    ((ComputableInPolyTime.map computableInPolyTime_outputRandCount).comp (by polytime))

/-- Build `T` additive zero-sum shares modulo `q` from the first `T - 1` entries of `raw`. -/
@[expose] def zeroSumShares (q T : ℕ) (raw : List ℕ) : List ℕ :=
  match T with
  | 0 => []
  | T' + 1 =>
    let pref := (List.range T').map fun s => raw.getD s 0 % q
    pref ++ [(q - pref.sum % q) % q]

@[simp, scoped grind =]
theorem length_zeroSumShares (q T : ℕ) (raw : List ℕ) : (zeroSumShares q T raw).length = T := by
  cases T <;> simp [zeroSumShares]

/-- The additive zero-sum shares always sum to `0` in `ZMod q`. -/
@[simp, scoped grind =]
theorem sum_zeroSumShares_zmod {q : ℕ} [NeZero q] (T : ℕ) (raw : List ℕ) :
    ((zeroSumShares q T raw).map (Nat.cast : ℕ → ZMod q)).sum = 0 := by
  cases T with
  | zero => simp [zeroSumShares]
  | succ T' =>
    have hq : 0 < q := NeZero.pos q
    set pref := (List.range T').map fun s => raw.getD s 0 % q
    have hle : pref.sum % q ≤ q := (Nat.mod_lt _ hq).le
    simp only [zeroSumShares, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ZMod.natCast_mod]
    have hpref : (pref.map (Nat.cast : ℕ → ZMod q)).sum = ((pref.sum % q : ℕ) : ZMod q) := by
      rw [ZMod.natCast_mod, Nat.cast_list_sum]
    rw [hpref, ← Nat.cast_add, Nat.add_sub_of_le hle, ZMod.natCast_self]

/-- `zeroSumShares` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_zeroSumShares :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => zeroSumShares p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) (encList encNat)) (encList encNat) := by
  let encP := encProd (encProd encNat encUnary) (encList encNat)
  have hpref : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (List.range (p.1.2 - 1)).map fun s => p.2.getD s 0 % p.1.1)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat) (by polytime)
      (by polytime)
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        let pref := (List.range (p.1.2 - 1)).map fun s => p.2.getD s 0 % p.1.1
        pref ++ [(p.1.1 - pref.sum % p.1.1) % p.1.1])
      encP (encList encNat) := by
    have _ := hpref
    polytime
  have hzero : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.2 == 0) encP encBool := by
    polytime
  exact (ComputableInPolyTime.ite hzero (.const []) hbody).of_enc_eq fun p =>
    congrArg (encList encNat) (by rcases p.1.2 with _ | T' <;> simp [zeroSumShares])

/-- Affine coefficient vector `[const, coeff_0, …, coeff_{nPub-1}]` of entry `(row, col)` of
`(t.toMatrixABP q nPub).ikMatrix X` over `ZMod q` (length `nPub + 1`). -/
@[expose] def ikEdgeCoeffs (q nPub : ℕ) (t : QuadABPTerm) (row col : ℕ) : List ℕ :=
  if row < col + 1 then
    let e := (t.edges.getD row []).getD (col + 1) []
    (List.range (nPub + 1)).map fun u => e.getD u 0 % q
  else if row == col + 1 then
    (q - 1) % q :: List.replicate nPub 0
  else
    List.replicate (nPub + 1) 0

@[simp, scoped grind =]
theorem length_ikEdgeCoeffs (q nPub : ℕ) (t : QuadABPTerm) (row col : ℕ) :
    (ikEdgeCoeffs q nPub t row col).length = nPub + 1 := by
  unfold ikEdgeCoeffs
  split_ifs <;> simp

/-- Dotting `ikEdgeCoeffs q nPub t row col` with `augVec X` evaluates
`(t.toMatrixABP q nPub).ikMatrix X row col` identically. -/
theorem dotProduct_ikEdgeCoeffs {q nPub : ℕ} [NeZero q] (t : QuadABPTerm)
    (X : Fin nPub → ZMod q) (row col : Fin (t.dimPred + 1)) :
    dotProduct (toZModVec q (nPub + 1) (ikEdgeCoeffs q nPub t row.val col.val)) (augVec X) =
      (t.toMatrixABP q nPub).ikMatrix X row col := by
  have hq : 0 < q := NeZero.pos q
  unfold ikEdgeCoeffs
  by_cases hle : row ≤ col
  · have hlt : row.val < col.val + 1 := by omega
    rw [ite_eq_left hlt, MatrixABP.ikMatrix_apply_of_le _ _ hle, dotProduct, Fin.sum_univ_succ]
    simp only [augVec, Fin.cons_zero, mul_one, Fin.cons_succ, toZModVec_apply, Fin.val_zero,
      Fin.val_succ, Fin.val_castSucc, QuadABPTerm.toMatrixABP, QuadABPTerm.toABPCode,
      ABPCode.toMatrixABP, AffineLabel.eval, Algebra.algebraMap_self, RingHom.id_apply]
    change (((((List.range (nPub + 1)).map fun u =>
        ((t.edges.getD row.val []).getD (col.val + 1) []).getD u 0 % q).getD 0 0 : ℕ) : ZMod q)) +
        ∑ i : Fin nPub, ((((List.range (nPub + 1)).map fun u =>
          ((t.edges.getD row.val []).getD (col.val + 1) []).getD u 0 % q).getD (i.val + 1) 0 :
            ℕ) : ZMod q) * X i =
      (((t.edges.getD row.val []).getD (col.val + 1) []).getD 0 0 : ZMod q) +
        ∑ i : Fin nPub,
          (((t.edges.getD row.val []).getD (col.val + 1) []).getD (i.val + 1) 0 : ZMod q) * X i
    congr 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _)]
      simp [ZMod.natCast_mod]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (Nat.succ_lt_succ i.isLt)]
      simp [ZMod.natCast_mod]
  · have hgt : ¬ row.val < col.val + 1 := by omega
    rw [ite_eq_right hgt]
    by_cases hsub : row.val = col.val + 1
    · rw [ite_eq_left (by simp [hsub]),
        MatrixABP.ikMatrix_apply_subdiag _ _ (Fin.ext (by simp [hsub])), dotProduct,
        Fin.sum_univ_succ]
      simp only [augVec, Fin.cons_zero, mul_one, Fin.cons_succ, toZModVec_apply, Fin.val_zero,
        Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ZMod.natCast_mod]
      have hrest : ∑ i : Fin nPub,
          (((List.replicate nPub 0).getD i.val 0 : ℕ) : ZMod q) * X i = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [hrest, add_zero, Nat.cast_sub hq, ZMod.natCast_self, zero_sub, Nat.cast_one]
    · have hbelow : col.succ < row.castSucc := by
        change col.val + 1 < row.val
        omega
      rw [ite_eq_right (by simp [hsub]),
        MatrixABP.ikMatrix_apply_below_subdiag _ _ hbelow, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        simp [toZModVec_apply, List.getD_eq_getElem?_getD, i.isLt]

/-- Input record to `ikEdgeCoeffs`. -/
structure IKEdgeCoeffsInput where
  /-- Prime modulus `q` (binary). -/ q : ℕ
  /-- Number of public variables (unary). -/ nPub : ℕ
  /-- Term whose ABP edges are queried. -/ term : QuadABPTerm
  /-- Row index (unary). -/ row : ℕ
  /-- Column index (unary). -/ col : ℕ

/-- Framed encoding of `IKEdgeCoeffsInput`. -/
enc_structure encIKEdgeCoeffsInput : IKEdgeCoeffsInput where
  q : encNat, nPub : encUnary, term : encQuadABPTerm, row : encUnary, col : encUnary

/-- `ikEdgeCoeffs` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ikEdgeCoeffs :
    ComputableInPolyTime
      (fun x : IKEdgeCoeffsInput => ikEdgeCoeffs x.q x.nPub x.term x.row x.col)
      encIKEdgeCoeffsInput (encList encNat) := by
  have hbr1 : ComputableInPolyTime
      (fun x : IKEdgeCoeffsInput =>
        (List.range (x.nPub + 1)).map fun u =>
          ((x.term.edges.getD x.row []).getD (x.col + 1) []).getD u 0 % x.q)
      encIKEdgeCoeffsInput (encList encNat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat) (by polytime)
      (by polytime)
  have hbr2 : ComputableInPolyTime
      (fun x : IKEdgeCoeffsInput => (x.q - 1) % x.q :: List.replicate x.nPub 0)
      encIKEdgeCoeffsInput (encList encNat) := by
    have _ := ComputableInPolyTime.replicate (by polytime : ComputableInPolyTime
      (fun x : IKEdgeCoeffsInput => x.nPub) encIKEdgeCoeffsInput encUnary)
      (.const (encOut := encNat) 0)
    polytime
  have hbr3 : ComputableInPolyTime
      (fun x : IKEdgeCoeffsInput => List.replicate (x.nPub + 1) 0)
      encIKEdgeCoeffsInput (encList encNat) :=
    ComputableInPolyTime.replicate (by polytime) (.const 0)
  have hlt : ComputableInPolyTime (fun x : IKEdgeCoeffsInput => decide (x.row < x.col + 1))
      encIKEdgeCoeffsInput encBool := by polytime
  have heq : ComputableInPolyTime (fun x : IKEdgeCoeffsInput => x.row == x.col + 1)
      encIKEdgeCoeffsInput encBool := by polytime
  unfold ikEdgeCoeffs
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite' hlt hbr1 (ComputableInPolyTime.ite heq hbr2 hbr3)

/-! ### Wire-level `PHFEPp`, `PHFEMsk`, `PHFESk`, `PHFECt` -/

/-- Typed public parameters `(desc, nPub, nPriv)` generated by `phfePPGen`. -/
@[ext] structure PHFEPp (S : PrimePairingSetup) where
  /-- Public pairing-group description sampled by `S.setup`. -/ desc : S.P.G₀.Desc
  /-- Public input length `|X|` (unary). -/ nPub : ℕ
  /-- Private input length `|Y|` (unary). -/ nPriv : ℕ

/-- Framed binary encoding of `PHFEPp S`. -/
enc_structure encPHFEPp (S : PrimePairingSetup) : PHFEPp S where
  desc : S.P.G₀.encDesc, nPub : encUnary, nPriv : encUnary

/-- Word-level master secret key containing the FH-IPFE dual basis matrices and quadratic masking
scalars `(a, b, W_0, W_1, Z_0, Z_1)`. -/
@[ext] structure PHFEMsk where
  /-- DPVS basis matrix `B` of dimension `(2 * ℓ + 2) × (2 * ℓ + 2)`. -/ basisMat : List (List ℕ)
  /-- DPVS dual basis matrix `B* = (B⁻¹)ᵀ`. -/ dualBasisMat : List (List ℕ)
  /-- Left DDH secret `a ∈ ZMod q`. -/ aExp : ℕ
  /-- Right DDH secret `b ∈ ZMod q`. -/ bExp : ℕ
  /-- Left mask vector `W_0` (length `nPriv + 1`). -/ w0 : List ℕ
  /-- Left mask vector `W_1` (length `nPriv + 1`). -/ w1 : List ℕ
  /-- Right mask vector `Z_0` (length `nPriv + 1`). -/ z0 : List ℕ
  /-- Right mask vector `Z_1` (length `nPriv + 1`). -/ z1 : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding and total polynomial-time decoder for `PHFEMsk`. -/
dec_structure encPHFEMsk decPHFEMsk : PHFEMsk where
  basisMat : (Decoder.list (Decoder.list Decoder.nat)),
  dualBasisMat : (Decoder.list (Decoder.list Decoder.nat)),
  aExp : Decoder.nat, bExp : Decoder.nat,
  w0 : (Decoder.list Decoder.nat), w1 : (Decoder.list Decoder.nat),
  z0 : (Decoder.list Decoder.nat), z1 : (Decoder.list Decoder.nat)

/-- Function secret key `sk_f` carrying the public function descriptor `fn` and flat list of
`totalKeyCount fn` FH-IPFE keys in `G₀`. -/
@[ext] structure PHFESk where
  /-- Public `(ABP, deg 2)` function descriptor `f`. -/ fn : QuadABPFn
  /-- Flat list of `totalKeyCount fn` FH-IPFE key vectors in `G₀^{2 * ℓ + 2}`. -/
  ipfeKeys : List (List (List Bool))
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding and total polynomial-time decoder for `PHFESk`. -/
dec_structure encPHFESk decPHFESk : PHFESk where
  fn : decQuadABPFn, ipfeKeys : (Decoder.list (Decoder.list Decoder.bits))

/-- Ciphertext `ct` carrying `L ∈ G₀^{nPriv+1}`, `R ∈ G₁^{nPriv+1}`, and one FH-IPFE ciphertext
`ipfeCt ∈ G₁^{2 * ℓ + 2}`. -/
@[ext] structure PHFECt where
  /-- Left masked encodings `[Y'_j + u_0 W_{0,j} + u_1 W_{1,j}]₀ ∈ G₀^{nPriv+1}`. -/
  leftElems : List (List Bool)
  /-- Right masked encodings `[Y'_j + v_0 Z_{0,j} + v_1 Z_{1,j}]₁ ∈ G₁^{nPriv+1}`. -/
  rightElems : List (List Bool)
  /-- Single 3-slot FH-IPFE ciphertext in `G₁^{2 * ℓ + 2}`. -/
  ipfeCt : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding and total polynomial-time decoder for `PHFECt`. -/
dec_structure encPHFECt decPHFECt : PHFECt where
  leftElems : (Decoder.list Decoder.bits),
  rightElems : (Decoder.list Decoder.bits),
  ipfeCt : (Decoder.list Decoder.bits)

/-! ### Executable IK matrix and division-free Schur weights -/

/-- Compute `(P.eval X, schurWeight ((prependOne P).ikMatrix X))` modulo `q` for term `t` and
public input `xNat`. -/
def phfeTermEvalAndWeights (q nPub : ℕ) (t : QuadABPTerm) (xNat : List ℕ) :
    ℕ × List ℕ :=
  let M := ikMatrixWord (t.toABPCode q nPub) xNat
  let evalP := ikLinearDecodeWord ⟨q, M⟩
  (evalP, evalP :: schurWeightWord q M)

/-- Exact soundness of `phfeTermEvalAndWeights`: recovers `(P.eval X, schurWeight (prependOne P))`
modulo `q`. -/
theorem phfeTermEvalAndWeights_spec {q nPub : ℕ} [NeZero q] (t : QuadABPTerm)
    (X : Fin nPub → ZMod q) :
    let res := phfeTermEvalAndWeights q nPub t (zmodVecToNatList X)
    (res.1 : ZMod q) = (t.toMatrixABP q nPub).eval X ∧
    res.2.length = t.dimPred + 2 ∧
    ∀ j : Fin (t.dimPred + 2),
      (res.2.getD j.val 0 : ZMod q) =
        schurWeight ((prependOne (t.toMatrixABP q nPub)).ikMatrix X) j := by
  dsimp only [phfeTermEvalAndWeights]
  have : NeZero (t.toABPCode q nPub).modulus := ‹NeZero q›
  have hM : ikMatrixWord (t.toABPCode q nPub) (zmodVecToNatList X) =
      matrixToWord ((t.toMatrixABP q nPub).ikMatrix X) :=
    ikMatrixWord_eq_matrixToWord (t.toABPCode q nPub) X
  rw [hM]
  set P := t.toMatrixABP q nPub
  have hH := isIKHessenberg_ikMatrix P X
  obtain ⟨hwLen, hwGet⟩ := schurWeightWord_matrixToWord hH
  have heval : (ikLinearDecodeWord ⟨q, matrixToWord (P.ikMatrix X)⟩ : ZMod q) = P.eval X := by
    rw [ikLinearDecodeWord_matrixToWord hH, linearReconstruct_eq_det hH,
      ← P.eval_eq_det_ikMatrix X, ZMod.natCast_zmod_val]
  refine ⟨heval, by simp [hwLen], fun j => ?_⟩
  rw [schurWeight_prependOne]
  refine Fin.cases ?_ (fun j' => ?_) j
  · simpa only [Fin.val_zero, List.getD_cons_zero, Fin.cases_zero] using heval
  · simpa only [Fin.val_succ, List.getD_cons_succ, Fin.cases_succ] using hwGet j'

/-- Input record to `phfeTermEvalAndWeights`. -/
structure TermWeightsInput where
  /-- Modulus `q` (binary). -/ q : ℕ
  /-- Public input length `|X|` (unary). -/ nPub : ℕ
  /-- Quadratic ABP term `t`. -/ term : QuadABPTerm
  /-- Public input residues `xNat`. -/ xNat : List ℕ

/-- Framed binary encoding of `TermWeightsInput`. -/
enc_structure encTermWeightsInput : TermWeightsInput where
  q : encNat, nPub : encUnary, term : encQuadABPTerm, xNat : (encList encNat)

/-- `phfeTermEvalAndWeights` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_phfeTermEvalAndWeights :
    ComputableInPolyTime
      (fun a : TermWeightsInput => phfeTermEvalAndWeights a.q a.nPub a.term a.xNat)
      encTermWeightsInput (encProd encNat (encList encNat)) := by
  have hcode : ComputableInPolyTime
      (fun a : TermWeightsInput => a.term.toABPCode a.q a.nPub)
      encTermWeightsInput encABPCode := by
    unfold QuadABPTerm.toABPCode
    exact encABPCode_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
  have hxNat : ComputableInPolyTime (fun a : TermWeightsInput => a.xNat)
      encTermWeightsInput (encList encNat) := by
    polytime
  have hM : ComputableInPolyTime
      (fun a : TermWeightsInput => ikMatrixWord (a.term.toABPCode a.q a.nPub) a.xNat)
      encTermWeightsInput encIKMatrixWord :=
    computableInPolyTime_ikMatrixWord.comp
      (g := fun a : TermWeightsInput => (a.term.toABPCode a.q a.nPub, a.xNat)) (hcode.prod hxNat)
  have hdecIn : ComputableInPolyTime
      (fun a : TermWeightsInput =>
        (⟨a.q, ikMatrixWord (a.term.toABPCode a.q a.nPub) a.xNat⟩ : IKDecodeInput))
      encTermWeightsInput encIKDecodeInput :=
    encIKDecodeInput_mk_polyTime (by polytime) hM
  have heval : ComputableInPolyTime
      (fun a : TermWeightsInput =>
        ikLinearDecodeWord ⟨a.q, ikMatrixWord (a.term.toABPCode a.q a.nPub) a.xNat⟩)
      encTermWeightsInput encNat :=
    computableInPolyTime_ikLinearDecodeWord.comp hdecIn
  have hw : ComputableInPolyTime
      (fun a : TermWeightsInput =>
        schurWeightWord a.q (ikMatrixWord (a.term.toABPCode a.q a.nPub) a.xNat))
      encTermWeightsInput (encList encNat) :=
    computableInPolyTime_schurWeightWord.comp hdecIn
  unfold phfeTermEvalAndWeights
  exact heval.prod ((ComputableInPolyTime.cons encNat).comp (heval.prod hw))

end Cslib.Crypto.PHFE
