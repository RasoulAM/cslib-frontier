/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ABP.IKRandomizedEncoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Foundations.Data.Nat.PairIdx
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Executable Ishai-Kushilevitz Randomized Encodings and Uniform PPT Certificates

This module builds on
`CslibFrontier.Computability.Circuit.Arithmetic.ABP.IKRandomizedEncoding.Basic`
(which establishes the algebraic normal form, linear Schur decoding, 0-distance perfect simulation,
public-`x` degree-2 specialization, and degree-3 polynomial bounds) to provide executable wire-level
`ZMod p` algorithms and uniform Turing-machine efficiency certificates:

* Deterministic wire-level IK matrix evaluator `ikMatrixWord`, division-free back-substitution
  Schur-weight evaluator `schurWeightWord`, encoder `ikEncodeDetWord`, simulator `ikSimDetWord`,
  and linear-in-row-0 decoder `ikLinearDecodeWord`, each certified with `ComputableInPolyTime`.
* Fair-coin uniform strict-PPT programs `ikEncodeProgram` and `ikSimProgram`, each certified with
  `IsPPTOn`, satisfying zero-error decoding on every supported output
  (`ikLinearDecodeWord_of_mem_support_ikEncodeProgram`) and statistical distance at most
  `2 / 2 ^ precision` (`closeTo_ikEncodeProgram_ikSimProgram`).

## Main definitions

* `Cslib.Circuits.Arithmetic.ABP.strictUpperFlatEquiv`: canonical column-major bijection between
  `StrictUpperIdx m` and `Fin (m * (m - 1) / 2)` via `Nat.pairIdx`.
* `Cslib.Circuits.Arithmetic.ABP.IKEncodeRandInput`, `IKEncodeInput`, `IKSimRandInput`,
  `IKSimInput`, `IKDecodeInput`: framed `enc_structure` wire input records.
* `Cslib.Circuits.Arithmetic.ABP.ikMatrixWord`, `schurWeightWord`, `ikEncodeDetWord`,
  `ikSimDetWord`, `ikLinearDecodeWord`: executable `ZMod p` IK matrix evaluator, Schur-weight
  back-substitution, encoder, simulator, and linear decoder.
* `Cslib.Circuits.Arithmetic.ABP.ikEncodeProgram`, `ikSimProgram`: fair-coin strict-PPT programs.

## Main results

* `Cslib.Circuits.Arithmetic.ABP.ikMatrixWord_eq_matrixToWord`,
  `Cslib.Circuits.Arithmetic.ABP.schurWeightWord_matrixToWord`,
  `Cslib.Circuits.Arithmetic.ABP.ikEncodeDetWord_eq_matrixToWord`,
  `Cslib.Circuits.Arithmetic.ABP.ikSimDetWord_eq_matrixToWord`,
  `Cslib.Circuits.Arithmetic.ABP.ikLinearDecodeWord_matrixToWord`: exact algebraic soundness.
* `Cslib.Circuits.Arithmetic.ABP.computableInPolyTime_ikMatrixWord`,
  `Cslib.Circuits.Arithmetic.ABP.computableInPolyTime_schurWeightWord`,
  `Cslib.Circuits.Arithmetic.ABP.computableInPolyTime_ikEncodeDetWord`,
  `Cslib.Circuits.Arithmetic.ABP.computableInPolyTime_ikSimDetWord`,
  `Cslib.Circuits.Arithmetic.ABP.computableInPolyTime_ikLinearDecodeWord`: uniform polynomial-time
  certificates.
* `Cslib.Circuits.Arithmetic.ABP.isPPTOn_ikEncodeProgram`,
  `Cslib.Circuits.Arithmetic.ABP.isPPTOn_ikSimProgram`: uniform strict-PPT certificates.
* `Cslib.Circuits.Arithmetic.ABP.ikLinearDecodeWord_of_mem_support_ikEncodeProgram`,
  `Cslib.Circuits.Arithmetic.ABP.closeTo_ikEncodeProgram_ikSimProgram`: zero-error decoding and
  statistical privacy for the fair-coin PPT programs.

## References

* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*][IshaiKushilevitz2002], ICALP 2002 (and FOCS 2000 *Randomizing Polynomials*).
* Builds on in-repo `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `46966f3adca4574fe44e5e50c5df408f8cc4174c`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`
  (Samuel Schlesinger, Erik Demaine),
  `CslibFrontier/Foundations/Data/List/Lookup.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger),
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  and `Nat.pairIdx`, `Cslib.ProbComp.sampleModNat`, `Cslib.Probability.IsPPTOn`,
  `Cslib.Probability.CloseTo`, and `relabel_uniform` (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.ABP

open Cslib Cslib.Circuits.Arithmetic.Hierarchy Cslib.ForMathlib.Matrix Cslib.Probability
  Cslib.ProbComp Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix

/-! ### Column-major flat indexing of strictly upper-triangular entries -/

/-- Canonical bijection between `StrictUpperIdx m` and `Fin (m * (m - 1) / 2)` via
`Nat.pairIdx`. -/
@[expose] noncomputable def strictUpperFlatEquiv (m : ℕ) :
    StrictUpperIdx m ≃ Fin (m * (m - 1) / 2) :=
  Equiv.ofBijective
    (fun p => ⟨Nat.pairIdx p.row.val p.col.val, Nat.pairIdx_lt p.lt p.col.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q h => by
      obtain ⟨hrow, hcol⟩ := Nat.pairIdx_inj p.lt q.lt (congrArg Fin.val h)
      exact StrictUpperIdx.ext (Fin.ext hrow) (Fin.ext hcol),
      by rw [card_strictUpperIdx, Fintype.card_fin]⟩)

/-! ### Wire-level `enc_structure` records and executable `ZMod p` algorithms -/

/-- Deterministic IK encoder input: wire-encoded ABP `code`, input vector `input`, and flat
left/right randomness lists `randL`, `randR`. -/
structure IKEncodeRandInput where
  /-- Wire-level `ZMod p` ABP description. -/
  code : ABPCode
  /-- Input vector `x` in canonical binary natural residues. -/
  input : List ℕ
  /-- Flat list of `m * (m - 1) / 2` left unit upper-triangular mask entries. -/
  randL : List ℕ
  /-- Flat list of `m * (m - 1) / 2` right unit upper-triangular mask entries. -/
  randR : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `IKEncodeRandInput`. -/
enc_structure encIKEncodeRandInput : IKEncodeRandInput where
  code : encABPCode,
  input : (encList encNat),
  randL : (encList encNat),
  randR : (encList encNat)

/-- Randomized IK encoder input: `code`, `input`, and unary statistical precision parameter
`precision`. -/
structure IKEncodeInput where
  /-- Wire-level `ZMod p` ABP description. -/
  code : ABPCode
  /-- Input vector `x` in canonical binary natural residues. -/
  input : List ℕ
  /-- Unary precision parameter controlling fair-coin modular sampling bias. -/
  precision : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `IKEncodeInput`. -/
enc_structure encIKEncodeInput : IKEncodeInput where
  code : encABPCode,
  input : (encList encNat),
  precision : encUnary

/-- Deterministic IK simulator input: unary matrix dimension `dim`, binary `modulus` and output
`value`, and flat randomness lists `randL`, `randR`. -/
structure IKSimRandInput where
  /-- Matrix dimension `m = k + 1` (unary). -/
  dim : ℕ
  /-- Ring modulus `p` (binary). -/
  modulus : ℕ
  /-- Target evaluation scalar `s` (binary). -/
  value : ℕ
  /-- Flat left randomness list. -/
  randL : List ℕ
  /-- Flat right randomness list. -/
  randR : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `IKSimRandInput`. -/
enc_structure encIKSimRandInput : IKSimRandInput where
  dim : encUnary,
  modulus : encNat,
  value : encNat,
  randL : (encList encNat),
  randR : (encList encNat)

/-- Randomized IK simulator input: unary `dim`, binary `modulus` and `value`, and unary
`precision`. -/
structure IKSimInput where
  /-- Matrix dimension `m = k + 1` (unary). -/
  dim : ℕ
  /-- Ring modulus `p` (binary). -/
  modulus : ℕ
  /-- Target evaluation scalar `s` (binary). -/
  value : ℕ
  /-- Unary statistical precision parameter. -/
  precision : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `IKSimInput`. -/
enc_structure encIKSimInput : IKSimInput where
  dim : encUnary,
  modulus : encNat,
  value : encNat,
  precision : encUnary

/-- Linear IK decoder input: binary `modulus` and encoded `(k + 1) x (k + 1)` matrix `matrix`. -/
structure IKDecodeInput where
  /-- Ring modulus `p` (binary). -/
  modulus : ℕ
  /-- Row-major encoded IK matrix. -/
  matrix : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of a row-major `ZMod p` matrix word (`List (List ℕ)` of binary natural
residues). -/
abbrev encIKMatrixWord : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Framed encoding of `IKDecodeInput`. -/
enc_structure encIKDecodeInput : IKDecodeInput where
  modulus : encNat,
  matrix : encIKMatrixWord

private def evalEdgeMod (p n : ℕ) (edge x : List ℕ) : ℕ :=
  (edge.getD 0 0 +
    ((List.range n).map fun idx => edge.getD (idx + 1) 0 * x.getD idx 0).sum) % p

private def ikMatrixEntryMod (code : ABPCode) (x : List ℕ) (i j : ℕ) : ℕ :=
  if i < j + 1 then
    evalEdgeMod code.modulus code.numVars ((code.edges.getD i []).getD (j + 1) []) x
  else if i == j + 1 then
    (code.modulus - 1) % code.modulus
  else
    0

private def canonicalEntryMod (p m value i j : ℕ) : ℕ :=
  if i == 0 && j + 1 == m then value % p
  else if i == j + 1 then (p - 1) % p
  else 0

private def unitUpperEntryMod (p : ℕ) (r : List ℕ) (i j : ℕ) : ℕ :=
  if i == j then 1 % p
  else if i < j then r.getD (Nat.pairIdx i j) 0 % p
  else 0

private def matMulMod (p m : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i =>
    (List.range m).map fun j =>
      (((List.range m).map fun t => (A.getD i []).getD t 0 * (B.getD t []).getD j 0).sum) % p

/-- Executable row-major `code.matrixDim × code.matrixDim` IK matrix
`(code.toMatrixABP).ikMatrix x` modulo `code.modulus`. -/
@[expose] def ikMatrixWord (code : ABPCode) (x : List ℕ) : List (List ℕ) :=
  let p := code.modulus
  let m := code.matrixDim
  (List.range m).map fun i => (List.range m).map fun j =>
    if i < j + 1 then
      let edge := (code.edges.getD i []).getD (j + 1) []
      (edge.getD 0 0 +
        ((List.range code.numVars).map fun idx =>
          edge.getD (idx + 1) 0 * x.getD idx 0).sum) % p
    else if i == j + 1 then
      (p - 1) % p
    else
      0

/-- Deterministic wire-level IK encoder computing `L * M(x) * R` modulo `inp.code.modulus`. -/
@[expose] def ikEncodeDetWord (inp : IKEncodeRandInput) : List (List ℕ) :=
  let p := inp.code.modulus
  let m := inp.code.matrixDim
  let unitUpper (r : List ℕ) := (List.range m).map fun i => (List.range m).map fun j =>
    if i == j then 1 % p
    else if i < j then r.getD (Nat.pairIdx i j) 0 % p
    else 0
  let matMul (A B : List (List ℕ)) := (List.range m).map fun i => (List.range m).map fun j =>
    (((List.range m).map fun t => (A.getD i []).getD t 0 * (B.getD t []).getD j 0).sum) % p
  matMul (matMul (unitUpper inp.randL) (ikMatrixWord inp.code inp.input))
    (unitUpper inp.randR)

/-- Deterministic wire-level IK simulator computing `L * canonicalMatrix * R` modulo `p`. -/
@[expose] def ikSimDetWord (inp : IKSimRandInput) : List (List ℕ) :=
  let p := inp.modulus
  let m := inp.dim
  let unitUpper (r : List ℕ) := (List.range m).map fun i => (List.range m).map fun j =>
    if i == j then 1 % p
    else if i < j then r.getD (Nat.pairIdx i j) 0 % p
    else 0
  let matMul (A B : List (List ℕ)) := (List.range m).map fun i => (List.range m).map fun j =>
    (((List.range m).map fun t => (A.getD i []).getD t 0 * (B.getD t []).getD j 0).sum) % p
  let C := (List.range m).map fun i => (List.range m).map fun j =>
    if i == 0 && j + 1 == m then inp.value % p
    else if i == j + 1 then (p - 1) % p
    else 0
  matMul (matMul (unitUpper inp.randL) C) (unitUpper inp.randR)

private def safeMod (p x : ℕ) : ℕ :=
  if p == 0 then 0 else x % p

private def backSubStep (p k : ℕ) (E : List (List ℕ)) (acc : List ℕ) (s : ℕ) : List ℕ :=
  let row := k - s
  let next := safeMod p
    (((List.range (s + 1)).map fun t =>
      ((E.getD row []).getD (row + t) 0) * acc.getD t 0).sum)
  next :: acc

/-- Executable division-free back-substitution computing `schurWeight E` modulo `p` for an IK
Hessenberg matrix `E`. -/
@[expose] def schurWeightWord (p : ℕ) (E : List (List ℕ)) : List ℕ :=
  let k := E.length - 1
  let sMod (x : ℕ) := if p == 0 then 0 else x % p
  (List.range k).foldl
    (fun acc s =>
      let row := k - s
      let next := sMod
        (((List.range (s + 1)).map fun t =>
          ((E.getD row []).getD (row + t) 0) * acc.getD t 0).sum)
      next :: acc)
    [sMod 1]

/-- **Executable linear-in-row-0 IK decoder**: computes `E 0 ⬝ᵥ schurWeight E` modulo `p` by
division-free back-substitution. -/
@[expose] def ikLinearDecodeWord (inp : IKDecodeInput) : ℕ :=
  let p := inp.modulus
  let sMod (x : ℕ) := if p == 0 then 0 else x % p
  let w := schurWeightWord p inp.matrix
  sMod
    (((List.range inp.matrix.length).map fun j =>
      (inp.matrix.getD 0 []).getD j 0 * w.getD j 0).sum)

/-- Serialize an `m x m` matrix over `ZMod p` into canonical row-major `List (List ℕ)`. -/
@[expose] def matrixToWord {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p)) : List (List ℕ) :=
  List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => (M i j).val

private theorem ikMatrixWord_eq (code : ABPCode) (x : List ℕ) :
    ikMatrixWord code x =
      (List.range code.matrixDim).map fun i => (List.range code.matrixDim).map fun j =>
        ikMatrixEntryMod code x i j :=
  rfl

private theorem schurWeightWord_eq (p : ℕ) (E : List (List ℕ)) :
    schurWeightWord p E =
      (List.range (E.length - 1)).foldl (backSubStep p (E.length - 1) E) [safeMod p 1] :=
  rfl

private theorem ikEncodeDetWord_eq (inp : IKEncodeRandInput) :
    ikEncodeDetWord inp =
      let p := inp.code.modulus
      let m := inp.code.matrixDim
      let L := (List.range m).map fun i => (List.range m).map fun j =>
        unitUpperEntryMod p inp.randL i j
      let R := (List.range m).map fun i => (List.range m).map fun j =>
        unitUpperEntryMod p inp.randR i j
      matMulMod p m (matMulMod p m L (ikMatrixWord inp.code inp.input)) R :=
  rfl

private theorem ikSimDetWord_eq (inp : IKSimRandInput) :
    ikSimDetWord inp =
      let p := inp.modulus
      let m := inp.dim
      let L := (List.range m).map fun i => (List.range m).map fun j =>
        unitUpperEntryMod p inp.randL i j
      let C := (List.range m).map fun i => (List.range m).map fun j =>
        canonicalEntryMod p m inp.value i j
      let R := (List.range m).map fun i => (List.range m).map fun j =>
        unitUpperEntryMod p inp.randR i j
      matMulMod p m (matMulMod p m L C) R :=
  rfl

private theorem ikLinearDecodeWord_eq (inp : IKDecodeInput) :
    ikLinearDecodeWord inp =
      safeMod inp.modulus
        (((List.range inp.matrix.length).map fun j =>
          (inp.matrix.getD 0 []).getD j 0 *
            (schurWeightWord inp.modulus inp.matrix).getD j 0).sum) :=
  rfl

/-! ### Exact algebraic soundness of executable encoder, simulator, and decoder -/

private theorem getD_matrixToWord {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p)) (i j : Fin m) :
    ((matrixToWord M).getD i.val []).getD j.val 0 = (M i j).val := by
  unfold matrixToWord
  rw [List.getD_ofFn_of_lt _ i.isLt, List.getD_ofFn_of_lt _ j.isLt]

private theorem matMulMod_eq_matrixToWord {p m : ℕ}
    {A B : List (List ℕ)} {Am Bm : Matrix (Fin m) (Fin m) (ZMod p)}
    (hA : ∀ i j : Fin m, ((A.getD i.val []).getD j.val 0 : ZMod p) = Am i j)
    (hB : ∀ i j : Fin m, ((B.getD i.val []).getD j.val 0 : ZMod p) = Bm i j) :
    matMulMod p m A B = matrixToWord (Am * Bm) := by
  apply List.ext_getElem
  · simp [matMulMod, matrixToWord]
  · intro i hi1 hi2
    simp only [matMulMod, matrixToWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hi : i < m := by simpa [matMulMod] using hi1
      have hj : j < m := by simpa using hj1
      rw [← ZMod.val_natCast, List.sum_map_range, Matrix.mul_apply, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.cast_mul, hA ⟨i, hi⟩ t, hB t ⟨j, hj⟩]

private theorem unitUpperEntryMod_cast {p m : ℕ} (r : List ℕ) (i j : Fin m) :
    (unitUpperEntryMod p r i.val j.val : ZMod p) =
      unitUpperMatrix (fun q : StrictUpperIdx m =>
        (r.getD (Nat.pairIdx q.row.val q.col.val) 0 : ZMod p)) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i.val ≠ j.val := ne_of_lt hij
    have hlt : i.val < j.val := hij
    simp [unitUpperEntryMod, hne, hlt, unitUpperMatrix_of_lt _ hij]
  · simp [unitUpperEntryMod]
  · have hne : i.val ≠ j.val := ne_of_gt hji
    have hnlt : ¬ i.val < j.val := not_lt.mpr (le_of_lt hji)
    simp [unitUpperEntryMod, hne, hnlt, unitUpperMatrix_of_gt _ hji]

private theorem getD_flatRandList {p k : ℕ} [NeZero p]
    (r : StrictUpperIdx (k + 1) → ZMod p) (q : StrictUpperIdx (k + 1)) :
    ((List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
        (r ((strictUpperFlatEquiv (k + 1)).symm idx)).val).getD
      (Nat.pairIdx q.row.val q.col.val) 0 : ZMod p) = r q := by
  have hlt' : Nat.pairIdx q.row.val q.col.val < (k + 1) * k / 2 := by
    simpa [Nat.add_sub_cancel] using Nat.pairIdx_lt q.lt q.col.isLt
  rw [List.getD_ofFn_of_lt _ hlt', ZMod.natCast_zmod_val]
  have heq : (strictUpperFlatEquiv (k + 1)).symm ⟨Nat.pairIdx q.row.val q.col.val, hlt'⟩ =
      q := by
    apply (strictUpperFlatEquiv (k + 1)).injective
    simp [strictUpperFlatEquiv]
  rw [heq]

private theorem ikMatrixEntryMod_cast (code : ABPCode) [NeZero code.modulus]
    (x : Fin code.numVars → ZMod code.modulus) (i j : Fin code.matrixDim) :
    (ikMatrixEntryMod code (List.ofFn fun idx => (x idx).val) i.val j.val : ZMod code.modulus) =
      code.toMatrixABP.ikMatrix x i j := by
  by_cases hlt : i.val < j.val + 1
  · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
    unfold ikMatrixEntryMod evalEdgeMod
    simp only [hlt, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, List.sum_map_range, Nat.cast_sum,
      MatrixABP.ikMatrix_apply_of_le _ _ hle, ABPCode.toMatrixABP, AffineLabel.eval,
      Algebra.algebraMap_self, RingHom.id_apply, Fin.val_castSucc, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  · by_cases heq : i.val = j.val + 1
    · have hsub : i.castSucc = j.succ := Fin.ext heq
      unfold ikMatrixEntryMod
      simp only [heq, lt_self_iff_false, beq_self_eq_true, ↓reduceIte]
      change (((code.modulus - 1) % code.modulus : ℕ) : ZMod code.modulus) =
        code.toMatrixABP.ikMatrix x i j
      rw [ZMod.natCast_mod, ZMod.natCast_self_sub_one, MatrixABP.ikMatrix_apply_subdiag _ _ hsub]
    · have hbelow : j.succ < i.castSucc := by
        change j.val + 1 < i.val
        omega
      simp [ikMatrixEntryMod, hlt, heq, MatrixABP.ikMatrix_apply_below_subdiag _ _ hbelow]

/-- Exact algebraic soundness of `ikMatrixWord`: on canonical natural-residue inputs `x`,
`ikMatrixWord code` outputs `matrixToWord (code.toMatrixABP.ikMatrix x)`. -/
theorem ikMatrixWord_eq_matrixToWord (code : ABPCode) [NeZero code.modulus]
    (x : Fin code.numVars → ZMod code.modulus) :
    ikMatrixWord code (List.ofFn fun idx => (x idx).val) =
      matrixToWord (code.toMatrixABP.ikMatrix x) := by
  rw [ikMatrixWord_eq]
  apply List.ext_getElem
  · simp [matrixToWord]
  · intro i hi1 _
    simp only [matrixToWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      simp only [List.length_map, List.length_range] at hi1 hj1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hlt : ikMatrixEntryMod code (List.ofFn fun idx => (x idx).val) i j <
          code.modulus := by
        unfold ikMatrixEntryMod evalEdgeMod
        split_ifs
        · exact Nat.mod_lt _ (NeZero.pos code.modulus)
        · exact Nat.mod_lt _ (NeZero.pos code.modulus)
        · exact NeZero.pos code.modulus
      rw [← ZMod.val_natCast_of_lt hlt, ikMatrixEntryMod_cast code x ⟨i, hi1⟩ ⟨j, hj1⟩]

private theorem getD_unitUpperGrid {p k : ℕ} [NeZero p]
    (r : StrictUpperIdx (k + 1) → ZMod p) (i j : Fin (k + 1)) :
    let rl := List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
      (r ((strictUpperFlatEquiv (k + 1)).symm idx)).val
    ((((List.range (k + 1)).map fun a => (List.range (k + 1)).map fun b =>
        unitUpperEntryMod p rl a b).getD i.val []).getD j.val 0 : ZMod p) =
      unitUpperMatrix r i j := by
  dsimp only
  rw [List.getD_map_range _ _ i.isLt, List.getD_map_range _ _ j.isLt, unitUpperEntryMod_cast]
  congr 1
  funext q
  exact getD_flatRandList r q

/-- Exact algebraic soundness of `ikEncodeDetWord`: its output is the canonical row-major
serialization of `ikEncodeWith P x rL rR`. -/
theorem ikEncodeDetWord_eq_matrixToWord {p n k : ℕ} [NeZero p]
    (P : MatrixABP (ZMod p) n (k + 1)) (x : Fin n → ZMod p)
    (rL rR : StrictUpperIdx (k + 1) → ZMod p) :
    ikEncodeDetWord
      ⟨P.toABPCode, List.ofFn fun idx => (x idx).val,
        List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
          (rL ((strictUpperFlatEquiv (k + 1)).symm idx)).val,
        List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
          (rR ((strictUpperFlatEquiv (k + 1)).symm idx)).val⟩ =
      matrixToWord (ikEncodeWith P x rL rR) := by
  have : NeZero P.toABPCode.modulus := ‹NeZero p›
  have hW : ikMatrixWord P.toABPCode (List.ofFn fun idx => (x idx).val) =
      matrixToWord (P.ikMatrix x) := by
    have h := ikMatrixWord_eq_matrixToWord P.toABPCode x
    rw [ABPCode.toMatrixABP_toABPCode] at h
    exact h
  have hM : ∀ i j : Fin (k + 1),
      (((ikMatrixWord P.toABPCode (List.ofFn fun idx => (x idx).val)).getD i.val []).getD
          j.val 0 : ZMod p) = P.ikMatrix x i j := fun i j => by
    rw [hW, getD_matrixToWord, ZMod.natCast_zmod_val]
  have hLM := matMulMod_eq_matrixToWord (getD_unitUpperGrid rL) hM
  rw [ikEncodeDetWord_eq]
  change matMulMod p (k + 1)
    (matMulMod p (k + 1)
      ((List.range (k + 1)).map fun a => (List.range (k + 1)).map fun b =>
        unitUpperEntryMod p (List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
          (rL ((strictUpperFlatEquiv (k + 1)).symm idx)).val) a b)
      (ikMatrixWord P.toABPCode (List.ofFn fun idx => (x idx).val)))
    ((List.range (k + 1)).map fun a => (List.range (k + 1)).map fun b =>
      unitUpperEntryMod p (List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
        (rR ((strictUpperFlatEquiv (k + 1)).symm idx)).val) a b) =
    matrixToWord (ikEncodeWith P x rL rR)
  rw [hLM]
  exact matMulMod_eq_matrixToWord
    (fun i j => by rw [getD_matrixToWord, ZMod.natCast_zmod_val]) (getD_unitUpperGrid rR)

/-- Exact algebraic soundness of `ikSimDetWord`: its output is the canonical row-major
serialization of `unitUpperMatrix rL * canonicalMatrix k s * unitUpperMatrix rR`. -/
theorem ikSimDetWord_eq_matrixToWord {p k : ℕ} [NeZero p] (s : ZMod p)
    (rL rR : StrictUpperIdx (k + 1) → ZMod p) :
    ikSimDetWord
      ⟨k + 1, p, s.val,
        List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
          (rL ((strictUpperFlatEquiv (k + 1)).symm idx)).val,
        List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
          (rR ((strictUpperFlatEquiv (k + 1)).symm idx)).val⟩ =
      matrixToWord (unitUpperMatrix rL * canonicalMatrix k s * unitUpperMatrix rR) := by
  have hC : ∀ i j : Fin (k + 1),
      ((((List.range (k + 1)).map fun a => (List.range (k + 1)).map fun b =>
          canonicalEntryMod p (k + 1) s.val a b).getD i.val []).getD j.val 0 : ZMod p) =
        canonicalMatrix k s i j := fun i j => by
    rw [List.getD_map_range _ _ i.isLt, List.getD_map_range _ _ j.isLt]
    unfold canonicalEntryMod canonicalMatrix
    by_cases h0 : i = 0 ∧ j = Fin.last k
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · have h0' : ¬ (i = 0 ∧ j.val = k) := fun ⟨hi, hj⟩ =>
        h0 ⟨hi, Fin.ext (by simp [hj])⟩
      by_cases hsub : i.val = j.val + 1
      · simp [h0, hsub, ZMod.natCast_self_sub_one]
      · simp [h0, h0', hsub]
  have hLC := matMulMod_eq_matrixToWord (getD_unitUpperGrid rL) hC
  rw [ikSimDetWord_eq]
  dsimp only
  rw [hLC]
  exact matMulMod_eq_matrixToWord
    (fun i j => by rw [getD_matrixToWord, ZMod.natCast_zmod_val]) (getD_unitUpperGrid rR)

private theorem schurWeightWord_prefix {p k : ℕ} [NeZero p]
    {E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)} (hE : IsIKHessenberg E) :
    ∀ (s : ℕ) (hs : s ≤ k),
      let acc := (List.range s).foldl (backSubStep p k (matrixToWord E)) [safeMod p 1]
      acc.length = s + 1 ∧
      ∀ t : ℕ, (ht : t ≤ s) → (acc.getD t 0 : ZMod p) = schurWeight E ⟨k - s + t, by omega⟩
  | 0, _ => by
    refine ⟨by simp, fun t ht => ?_⟩
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    have hp : p ≠ 0 := NeZero.ne p
    have hlast : (⟨k - 0 + 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext
      simp
    rw [hlast]
    simp [safeMod, hp, schurWeight]
  | s + 1, hs => by
    obtain ⟨hlen, hacc⟩ := schurWeightWord_prefix hE s (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range s).foldl (backSubStep p k (matrixToWord E)) [safeMod p 1]
    have hp : p ≠ 0 := NeZero.ne p
    refine ⟨by simp [backSubStep, hlen], fun t ht => ?_⟩
    cases t with
    | zero =>
      simp only [backSubStep, List.getD_cons_zero, safeMod, beq_iff_eq, hp, ↓reduceIte,
        ZMod.natCast_mod]
      rw [List.sum_map_range, Nat.cast_sum]
      have hi : k - (s + 1) < k := by omega
      have hidx : (⟨k - (s + 1) + 0, by omega⟩ : Fin (k + 1)) =
          (⟨k - (s + 1), hi⟩ : Fin k).castSucc := Fin.ext (by simp)
      rw [hidx, schurWeight_recurrence hE ⟨k - (s + 1), hi⟩]
      have hdim : s + 1 = k - (⟨k - (s + 1), hi⟩ : Fin k).val := by
        dsimp only
        omega
      refine (Finset.sum_equiv (finCongr hdim) (fun _ => by simp) fun a _ => ?_)
      rw [Nat.cast_mul, hacc a.val (by omega),
        getD_matrixToWord E ⟨k - s, by omega⟩ ⟨k - s + a.val, by omega⟩, ZMod.natCast_zmod_val]
      congr 1
      · congr 1
        · exact Fin.ext (by
            simp only [Fin.val_succ]
            omega)
        · exact Fin.ext (by
            simp only [finCongr_apply, Fin.val_cast]
            omega)
      · exact congrArg (schurWeight E) (Fin.ext (by
          simp only [finCongr_apply, Fin.val_cast]
          omega))
    | succ t' =>
      simp only [backSubStep, List.getD_cons_succ]
      rw [hacc t' (by omega)]
      exact congrArg (schurWeight E) (Fin.ext (by
        dsimp only
        omega))

/-- Exact algebraic soundness of `schurWeightWord`: on every canonical serialization of an IK
Hessenberg matrix `E` of dimension `k + 1` over `ZMod p`, `schurWeightWord p (matrixToWord E)`
has length `k + 1` and its `j`-th entry casts to `schurWeight E j` in `ZMod p`. -/
theorem schurWeightWord_matrixToWord {p k : ℕ} [NeZero p]
    {E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)} (hE : IsIKHessenberg E) :
    (schurWeightWord p (matrixToWord E)).length = k + 1 ∧
    ∀ j : Fin (k + 1),
      ((schurWeightWord p (matrixToWord E)).getD j.val 0 : ZMod p) = schurWeight E j := by
  have hlen : (matrixToWord E).length = k + 1 := by simp [matrixToWord]
  obtain ⟨hwLen, hwGet⟩ := schurWeightWord_prefix hE k le_rfl
  rw [schurWeightWord_eq, hlen, Nat.add_sub_cancel]
  refine ⟨hwLen, fun j => ?_⟩
  have hj := hwGet j.val (Nat.le_of_lt_succ j.isLt)
  have hfin : (⟨k - k + j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp)
  rwa [hfin] at hj

/-- **Exact soundness of `ikLinearDecodeWord`**: on every canonical serialization of an IK
Hessenberg matrix `E` over `ZMod p`, `ikLinearDecodeWord` outputs `(linearReconstruct E).val`
(which equals `E.det.val`). -/
theorem ikLinearDecodeWord_matrixToWord {p k : ℕ} [NeZero p]
    {E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)} (hE : IsIKHessenberg E) :
    ikLinearDecodeWord ⟨p, matrixToWord E⟩ = (linearReconstruct E).val := by
  have hp : p ≠ 0 := NeZero.ne p
  have hlen : (matrixToWord E).length = k + 1 := by simp [matrixToWord]
  have hw := (schurWeightWord_matrixToWord hE).2
  have hcast : (ikLinearDecodeWord ⟨p, matrixToWord E⟩ : ZMod p) = linearReconstruct E := by
    rw [ikLinearDecodeWord_eq]
    simp only [hlen, safeMod, beq_iff_eq, hp, ↓reduceIte, ZMod.natCast_mod]
    rw [List.sum_map_range, Nat.cast_sum, linearReconstruct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, hw j]
    have hE0 : (((matrixToWord E).getD 0 []).getD j.val 0 : ZMod p) = E 0 j := by
      have h := getD_matrixToWord E 0 j
      simp only [Fin.val_zero] at h
      rw [h, ZMod.natCast_zmod_val]
    rw [hE0]
  have hlt : ikLinearDecodeWord ⟨p, matrixToWord E⟩ < p := by
    rw [ikLinearDecodeWord_eq]
    simp [safeMod, hp, Nat.mod_lt _ (NeZero.pos p)]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-! ### Polynomial-time Turing machine certificates -/

open ComputableInPolyTime

private theorem computableInPolyTime_pairIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.pairIdx p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  dsimp only [Nat.pairIdx]
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 * (p.2 - 1))
      (encProd encUnary encUnary) encUnary := by polytime
  exact unary_add' ((unary_div_const 2).comp h1) (fst encUnary encUnary)

private theorem computableInPolyTime_evalEdgeMod :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List ℕ =>
        evalEdgeMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encNat encUnary) (encList encNat)) (encList encNat)) encNat := by
  unfold evalEdgeMod
  have hsum : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × List ℕ =>
      ((List.range q.1.1.2).map fun idx => q.1.2.getD (idx + 1) 0 * q.2.getD idx 0).sum)
      (encProd (encProd (encProd encNat encUnary) (encList encNat)) (encList encNat)) encNat :=
    binary_sum.comp <| mapWithInput (encA := encUnary) (encB := encNat) (by polytime) (by polytime)
  exact binary_mod' (binary_add' (by polytime) hsum) (by polytime)

private theorem computableInPolyTime_ikMatrixEntryMod :
    ComputableInPolyTime (fun q : ((ABPCode × List ℕ) × ℕ) × ℕ =>
        ikMatrixEntryMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encABPCode (encList encNat)) encUnary) encUnary) encNat := by
  have hev : ComputableInPolyTime (fun q : ((ABPCode × List ℕ) × ℕ) × ℕ =>
      evalEdgeMod q.1.1.1.modulus q.1.1.1.numVars
        ((q.1.1.1.edges.getD q.1.2 []).getD (q.2 + 1) []) q.1.1.2)
      (encProd (encProd (encProd encABPCode (encList encNat)) encUnary) encUnary) encNat :=
    computableInPolyTime_evalEdgeMod.comp
      (g := fun q : ((ABPCode × List ℕ) × ℕ) × ℕ =>
        (((q.1.1.1.modulus, q.1.1.1.numVars),
          (q.1.1.1.edges.getD q.1.2 []).getD (q.2 + 1) []), q.1.1.2)) (by polytime)
  unfold ikMatrixEntryMod
  have hcond : ComputableInPolyTime
      (fun q : ((ABPCode × List ℕ) × ℕ) × ℕ => decide (q.1.2 < q.2 + 1))
      (encProd (encProd (encProd encABPCode (encList encNat)) encUnary) encUnary) encBool := by
    polytime
  have hbranch : ComputableInPolyTime (fun q : ((ABPCode × List ℕ) × ℕ) × ℕ =>
      if q.1.2 == q.2 + 1 then (q.1.1.1.modulus - 1) % q.1.1.1.modulus else 0)
      (encProd (encProd (encProd encABPCode (encList encNat)) encUnary) encUnary) encNat :=
    ite' (by polytime) (binary_mod' (binary_sub' (by polytime) (const 1)) (by polytime)) (const 0)
  simpa only [decide_eq_true_eq] using ite' hcond hev hbranch

private theorem computableInPolyTime_canonicalEntryMod :
    ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        canonicalEntryMod q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encNat encUnary) encNat) encUnary) encUnary) encNat := by
  unfold canonicalEntryMod
  exact ite' (by polytime)
    (binary_mod' (by polytime) (by polytime))
    (ite' (by polytime)
      (binary_mod' (binary_sub' (by polytime) (const 1)) (by polytime)) (const 0))

private theorem computableInPolyTime_unitUpperEntryMod :
    ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
        unitUpperEntryMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encNat (encList encNat)) encUnary) encUnary) encNat := by
  have _ : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
      Nat.pairIdx q.1.2 q.2)
      (encProd (encProd (encProd encNat (encList encNat)) encUnary) encUnary) encUnary :=
    computableInPolyTime_pairIdx.comp
      (g := fun q : ((ℕ × List ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (by polytime)
  unfold unitUpperEntryMod
  have hlt : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => decide (q.1.2 < q.2))
      (encProd (encProd (encProd encNat (encList encNat)) encUnary) encUnary) encBool := by
    polytime
  have hbranch : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
      if q.1.2 < q.2 then q.1.1.2.getD (Nat.pairIdx q.1.2 q.2) 0 % q.1.1.1 else 0)
      (encProd (encProd (encProd encNat (encList encNat)) encUnary) encUnary) encNat := by
    simpa only [decide_eq_true_eq] using
      ite' hlt (binary_mod' (by polytime) (by polytime)) (const 0)
  exact ite' (by polytime) (binary_mod' (const 1) (by polytime)) hbranch

private theorem computableInPolyTime_matMulMod :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℕ)) × List (List ℕ) =>
        matMulMod q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encNat encUnary) (encList (encList encNat)))
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  unfold matMulMod
  refine mapWithInput (encA := encUnary) (encB := encList encNat) (by polytime) ?_
  refine mapWithInput (encA := encUnary) (encB := encNat) (by polytime) ?_
  exact binary_mod'
    (binary_sum.comp (mapWithInput (encA := encUnary) (encB := encNat) (by polytime) (by polytime)))
    (by polytime)

private theorem computableInPolyTime_unitUpperGrid {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {m : α → ℕ} {r : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hr : ComputableInPolyTime r encIn (encList encNat)) :
    ComputableInPolyTime (fun a =>
      (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
        unitUpperEntryMod (p a) (r a) i j) encIn (encList (encList encNat)) := by
  refine mapWithInput (encA := encUnary) (encB := encList encNat) (unary_range' hm) ?_
  refine mapWithInput (encA := encUnary) (encB := encNat)
    (unary_range' (hm.comp (fst encIn encUnary))) ?_
  exact computableInPolyTime_unitUpperEntryMod.comp
    (g := fun q : (α × ℕ) × ℕ => (((p q.1.1, r q.1.1), q.1.2), q.2)) (by polytime)

private theorem computableInPolyTime_sandwichMatMul {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {m : α → ℕ} {rL rR : α → List ℕ} {entry : α → ℕ → ℕ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hrL : ComputableInPolyTime rL encIn (encList encNat))
    (hrR : ComputableInPolyTime rR encIn (encList encNat))
    (hentry : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => entry q.1.1 q.1.2 q.2)
      (encProd (encProd encIn encUnary) encUnary) encNat) :
    ComputableInPolyTime (fun a =>
      let L := (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
        unitUpperEntryMod (p a) (rL a) i j
      let M := (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
        entry a i j
      let R := (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
        unitUpperEntryMod (p a) (rR a) i j
      matMulMod (p a) (m a) (matMulMod (p a) (m a) L M) R)
      encIn encIKMatrixWord := by
  have _ := computableInPolyTime_unitUpperGrid hp hm hrL
  have _ := computableInPolyTime_unitUpperGrid hp hm hrR
  have _ : ComputableInPolyTime (fun a =>
      (List.range (m a)).map fun i => (List.range (m a)).map fun j => entry a i j)
      encIn encIKMatrixWord :=
    mapWithInput (encA := encUnary) (encB := encList encNat) (unary_range' hm) <|
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (hm.comp (fst encIn encUnary))) hentry
  have _ := computableInPolyTime_matMulMod.comp
    (g := fun a =>
      (((p a, m a),
        (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
          unitUpperEntryMod (p a) (rL a) i j),
        (List.range (m a)).map fun i => (List.range (m a)).map fun j => entry a i j)) (by polytime)
  exact computableInPolyTime_matMulMod.comp
    (g := fun a =>
      (((p a, m a),
        matMulMod (p a) (m a)
          ((List.range (m a)).map fun i => (List.range (m a)).map fun j =>
            unitUpperEntryMod (p a) (rL a) i j)
          ((List.range (m a)).map fun i => (List.range (m a)).map fun j => entry a i j)),
        (List.range (m a)).map fun i => (List.range (m a)).map fun j =>
          unitUpperEntryMod (p a) (rR a) i j)) (by polytime)

/-- Executable IK matrix evaluation `ikMatrixWord` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ikMatrixWord :
    ComputableInPolyTime (fun q : ABPCode × List ℕ => ikMatrixWord q.1 q.2)
      (encProd encABPCode (encList encNat)) encIKMatrixWord := by
  refine mapWithInput (encA := encUnary) (encB := encList encNat)
    (unary_range' (by polytime)) ?_
  refine mapWithInput (encA := encUnary) (encB := encNat)
    (unary_range' (by polytime)) ?_
  exact computableInPolyTime_ikMatrixEntryMod

/-- Deterministic IK encoding `ikEncodeDetWord` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ikEncodeDetWord :
    ComputableInPolyTime ikEncodeDetWord encIKEncodeRandInput encIKMatrixWord :=
  computableInPolyTime_sandwichMatMul (by polytime) (by polytime) (by polytime) (by polytime) <|
    computableInPolyTime_ikMatrixEntryMod.comp
      (g := fun q : (IKEncodeRandInput × ℕ) × ℕ =>
        (((q.1.1.code, q.1.1.input), q.1.2), q.2)) (by polytime)

/-- Deterministic IK simulation `ikSimDetWord` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ikSimDetWord :
    ComputableInPolyTime ikSimDetWord encIKSimRandInput encIKMatrixWord :=
  computableInPolyTime_sandwichMatMul (by polytime) (by polytime) (by polytime) (by polytime) <|
    computableInPolyTime_canonicalEntryMod.comp
      (g := fun q : (IKSimRandInput × ℕ) × ℕ =>
        (((((q.1.1.modulus, q.1.1.dim), q.1.1.value), q.1.2), q.2))) (by polytime)

private theorem encNat_length_safeMod_le (p x : ℕ) :
    (encNat (safeMod p x)).length ≤ (encNat p).length := by
  unfold safeMod
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp0 : p ≠ 0 := Nat.ne_of_gt hp
    simp only [beq_iff_eq, hp0, ↓reduceIte, encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (Nat.mod_lt x hp).le

private theorem computableInPolyTime_safeMod :
    ComputableInPolyTime (fun q : ℕ × ℕ => safeMod q.1 q.2)
      (encProd encNat encNat) encNat := by
  unfold safeMod
  exact ite' (by polytime) (const 0) (binary_mod' (by polytime) (by polytime))

/-- **Polynomial-time Schur weights**: `schurWeightWord` is uniformly computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_schurWeightWord :
    ComputableInPolyTime (fun inp : IKDecodeInput => schurWeightWord inp.modulus inp.matrix)
      encIKDecodeInput (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun q : (IKDecodeInput × List ℕ) × ℕ =>
        backSubStep q.1.1.modulus (q.1.1.matrix.length - 1) q.1.1.matrix q.1.2 q.2)
      (encProd (encProd encIKDecodeInput (encList encNat)) encUnary) (encList encNat) := by
    have hnext : ComputableInPolyTime
        (fun q : (IKDecodeInput × List ℕ) × ℕ =>
          safeMod q.1.1.modulus
            (((List.range (q.2 + 1)).map fun t =>
              ((q.1.1.matrix.getD (q.1.1.matrix.length - 1 - q.2) []).getD
                (q.1.1.matrix.length - 1 - q.2 + t) 0) * q.1.2.getD t 0).sum))
        (encProd (encProd encIKDecodeInput (encList encNat)) encUnary) encNat :=
      computableInPolyTime_safeMod.comp
        (g := fun q : (IKDecodeInput × List ℕ) × ℕ =>
          (q.1.1.modulus,
            ((List.range (q.2 + 1)).map fun t =>
              ((q.1.1.matrix.getD (q.1.1.matrix.length - 1 - q.2) []).getD
                (q.1.1.matrix.length - 1 - q.2 + t) 0) * q.1.2.getD t 0).sum)) (by polytime)
    exact (cons encNat).comp (hnext.prod (by polytime))
  refine foldlWith_of_bounded_growth (encIn := encIKDecodeInput) (encA := encUnary)
    (encB := encList encNat) (encL := encList encUnary) (encP := encIKDecodeInput)
    (par := id) (list := fun inp => List.range (inp.matrix.length - 1))
    (init := fun inp => [safeMod inp.modulus 1])
    (step := fun inp acc s => backSubStep inp.modulus (inp.matrix.length - 1) inp.matrix acc s)
    id' (by polytime)
    ((cons encNat).comp ((computableInPolyTime_safeMod.comp
      (g := fun inp : IKDecodeInput => (inp.modulus, 1)) (by polytime)).prod (const [])))
    hstep
    (growth := fun inp => 2 * (encIKDecodeInput inp).length + 1)
    (by growth_poly) fun inp acc s _ => ?_
  have hp_le : (encNat inp.modulus).length ≤ (encIKDecodeInput inp).length := by
    enc_len [encIKDecodeInput_apply]
  have hnext_le : (encNat (safeMod inp.modulus
      (((List.range (s + 1)).map fun t =>
        ((inp.matrix.getD (inp.matrix.length - 1 - s) []).getD
          (inp.matrix.length - 1 - s + t) 0) * acc.getD t 0).sum))).length ≤
      (encIKDecodeInput inp).length :=
    (encNat_length_safeMod_le _ _).trans hp_le
  unfold backSubStep
  dsimp only [id_eq]
  enc_len [encList_cons]

/-- **Polynomial-time decoding**: `ikLinearDecodeWord` is uniformly computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_ikLinearDecodeWord :
    ComputableInPolyTime ikLinearDecodeWord encIKDecodeInput encNat := by
  have _ := computableInPolyTime_schurWeightWord
  exact computableInPolyTime_safeMod.comp
    (g := fun inp : IKDecodeInput =>
      (inp.modulus,
        ((List.range inp.matrix.length).map fun j =>
          (inp.matrix.getD 0 []).getD j 0 *
            (schurWeightWord inp.modulus inp.matrix).getD j 0).sum)) (by polytime)

/-! ### Uniform strict-PPT fair-coin IK encoder and simulator with `CloseTo` privacy -/

/-- Fair-coin PPT Ishai-Kushilevitz randomized encoder sampling `2 * (m * (m - 1) / 2)`
approximate residues modulo `p` with `precision + 2 * count + p.size` fair bits per residue. -/
noncomputable def ikEncodeProgram (inp : IKEncodeInput) : ProbComp (List (List ℕ)) :=
  let count := inp.code.matrixDim * (inp.code.matrixDim - 1) / 2
  let width := inp.precision + 2 * count + inp.code.modulus.size
  (fun randAll =>
    ikEncodeDetWord ⟨inp.code, inp.input, randAll.take count, randAll.drop count⟩) <$>
    OracleComp.replicate (2 * count) (sampleModNat width inp.code.modulus)

/-- Fair-coin PPT Ishai-Kushilevitz simulator matching `ikEncodeProgram` within statistical
distance `2 / 2 ^ precision`. -/
noncomputable def ikSimProgram (inp : IKSimInput) : ProbComp (List (List ℕ)) :=
  let count := inp.dim * (inp.dim - 1) / 2
  let width := inp.precision + 2 * count + inp.modulus.size
  (fun randAll =>
    ikSimDetWord ⟨inp.dim, inp.modulus, inp.value, randAll.take count, randAll.drop count⟩) <$>
    OracleComp.replicate (2 * count) (sampleModNat width inp.modulus)

private theorem isPPTOn_ikRandProgram {α : Type} {encIn : α ↪ List Bool}
    {dim precision modulus : α → ℕ} {cb : α → List ℕ → List ℕ → List (List ℕ)}
    (hdim : ComputableInPolyTime dim encIn encUnary)
    (hprec : ComputableInPolyTime precision encIn encUnary)
    (hmod : ComputableInPolyTime modulus encIn encNat)
    (hcb : ComputableInPolyTime (fun q : (α × List ℕ) × List ℕ => cb q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encNat)) (encList encNat)) encIKMatrixWord) :
    IsPPTOn encIn encIKMatrixWord (fun a =>
      let count := dim a * (dim a - 1) / 2
      let width := precision a + 2 * count + (modulus a).size
      (fun randAll => cb a (randAll.take count) (randAll.drop count)) <$>
        OracleComp.replicate (2 * count) (sampleModNat width (modulus a))) := by
  have hcount : ComputableInPolyTime (fun a => dim a * (dim a - 1) / 2) encIn encUnary :=
    (unary_div_const 2).comp (by polytime)
  have hsize : ComputableInPolyTime (fun a => (modulus a).size) encIn encUnary :=
    binary_size.comp hmod
  have hwidth : ComputableInPolyTime (fun a =>
      precision a + 2 * (dim a * (dim a - 1) / 2) + (modulus a).size) encIn encUnary :=
    unary_add' (unary_add' hprec (unary_mul' (const 2) hcount)) hsize
  have hsample := (isPPTOn_sampleModNat hwidth hmod).replicate (unary_mul' (const 2) hcount)
  have hc1 := hcount.comp (fst encIn (encList encNat))
  have htake := listTakeWithInput (snd encIn (encList encNat)) hc1
  have hdrop := listDropWithInput (snd encIn (encList encNat)) hc1
  exact hsample.map_with (hcb.comp (((fst encIn (encList encNat)).prod htake).prod hdrop))

/-- **Uniform strict-PPT certificate** for the Ishai-Kushilevitz randomized encoder. -/
@[fun_prop] theorem isPPTOn_ikEncodeProgram :
    IsPPTOn encIKEncodeInput encIKMatrixWord ikEncodeProgram := by
  unfold ikEncodeProgram
  refine isPPTOn_ikRandProgram (dim := fun inp : IKEncodeInput => inp.code.matrixDim)
    (precision := fun inp => inp.precision) (modulus := fun inp => inp.code.modulus)
    (cb := fun inp rl rr => ikEncodeDetWord ⟨inp.code, inp.input, rl, rr⟩)
    (by polytime) (by polytime) (by polytime) ?_
  exact computableInPolyTime_ikEncodeDetWord.comp (by polytime)

/-- **Uniform strict-PPT certificate** for the Ishai-Kushilevitz simulator. -/
@[fun_prop] theorem isPPTOn_ikSimProgram :
    IsPPTOn encIKSimInput encIKMatrixWord ikSimProgram := by
  unfold ikSimProgram
  refine isPPTOn_ikRandProgram (dim := fun inp : IKSimInput => inp.dim)
    (precision := fun inp => inp.precision) (modulus := fun inp => inp.modulus)
    (cb := fun inp rl rr => ikSimDetWord ⟨inp.dim, inp.modulus, inp.value, rl, rr⟩)
    (by polytime) (by polytime) (by polytime) ?_
  exact computableInPolyTime_ikSimDetWord.comp (by polytime)

private noncomputable def twoCountEquivPair (k : ℕ) (R : Type*) :
    (Fin (2 * ((k + 1) * k / 2)) → R) ≃
      (StrictUpperIdx (k + 1) → R) × (StrictUpperIdx (k + 1) → R) :=
  let c := (k + 1) * k / 2
  let eFin : Fin (2 * c) ≃ StrictUpperIdx (k + 1) ⊕ StrictUpperIdx (k + 1) :=
    (finCongr (Nat.two_mul c)).trans <|
      finSumFinEquiv.symm.trans <|
        Equiv.sumCongr (strictUpperFlatEquiv (k + 1)).symm (strictUpperFlatEquiv (k + 1)).symm
  (Equiv.arrowCongr eFin (Equiv.refl R)).trans (Equiv.sumArrowEquivProdArrow _ _ R)

private theorem split_ofFn_twoCount {p k : ℕ} (v : Fin (2 * ((k + 1) * k / 2)) → ZMod p) :
    let c := (k + 1) * k / 2
    let rL := (twoCountEquivPair k (ZMod p) v).1
    let rR := (twoCountEquivPair k (ZMod p) v).2
    (List.ofFn fun j => (v j).val).take c =
      List.ofFn (fun idx : Fin c => (rL ((strictUpperFlatEquiv (k + 1)).symm idx)).val) ∧
    (List.ofFn fun j => (v j).val).drop c =
      List.ofFn (fun idx : Fin c => (rR ((strictUpperFlatEquiv (k + 1)).symm idx)).val) := by
  dsimp only
  let c := (k + 1) * k / 2
  have htake : (List.ofFn fun j : Fin (2 * c) => (v j).val).take c =
      List.ofFn (fun idx : Fin c =>
        (v (finSumFinEquiv (m := 2 * c) (n := 0)
          (.inl (finProdFinEquiv ((0 : Fin 2), idx))))).val) := by
    simpa using Cslib.ForMathlib.List.take_drop_ofFn_finSumFinEquiv
      (trials := 2) (m := c) (mVer := 0) (fun j : Fin (2 * c) => (v j).val) 0
  have hcongr : (List.ofFn fun j : Fin (2 * c) => (v j).val) =
      List.ofFn (fun j : Fin (c + c) => (v (j.cast (Nat.two_mul c).symm)).val) :=
    List.ofFn_congr (Nat.two_mul c) (fun j : Fin (2 * c) => (v j).val)
  have hdrop : (List.ofFn fun j : Fin (2 * c) => (v j).val).drop c =
      List.ofFn (fun idx : Fin c =>
        (v ((finSumFinEquiv (.inr idx)).cast (Nat.two_mul c).symm)).val) := by
    rw [hcongr]
    exact Cslib.ForMathlib.List.drop_ofFn_finSumFinEquiv
      (fun j : Fin (c + c) => (v (j.cast (Nat.two_mul c).symm)).val)
  constructor
  · rw [htake]
    congr 1
    funext idx
    congr 1
    simp only [twoCountEquivPair, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst]
    congr 1
    ext
    simp [finSumFinEquiv, finProdFinEquiv]
  · rw [hdrop]
    congr 1
    funext idx
    congr 1
    simp only [twoCountEquivPair, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.sumArrowEquivProdArrow_apply_snd]
    congr 1
    ext
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_symm, Equiv.apply_symm_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rfl

/-- **Zero-error decoding on every supported output** of the fair-coin PPT encoder
`ikEncodeProgram`: `ikLinearDecodeWord` recovers `(P.eval x).val` with probability `1`. -/
theorem ikLinearDecodeWord_of_mem_support_ikEncodeProgram {p n k : ℕ} [NeZero p]
    (P : MatrixABP (ZMod p) n (k + 1)) (x : Fin n → ZMod p) (precision : ℕ)
    {E : List (List ℕ)}
    (hE : E ∈ (ProbComp.eval
      (ikEncodeProgram ⟨P.toABPCode, List.ofFn fun i => (x i).val, precision⟩)).support) :
    ikLinearDecodeWord ⟨p, E⟩ = (P.eval x).val := by
  set c := (k + 1) * k / 2
  set width := precision + 2 * c + p.size
  simp only [ikEncodeProgram, MatrixABP.toABPCode, Nat.add_sub_cancel, ProbComp.eval_map,
    PMF.mem_support_map_iff] at hE
  obtain ⟨randAll, hrand, rfl⟩ := hE
  have hmod : randAll ∈ (ProbComp.eval
      (OracleComp.replicate (2 * c) (sampleModIndex width p))).support := by
    rwa [sampleModIndex_eq_sampleModNat width (NeZero.pos p)]
  obtain ⟨v, rfl⟩ := exists_vector_of_mem_support_replicate_sampleModIndex hmod
  obtain ⟨hL, hR⟩ := split_ofFn_twoCount (k := k) v
  set rL := (twoCountEquivPair k (ZMod p) v).1
  set rR := (twoCountEquivPair k (ZMod p) v).2
  have hword : ikEncodeDetWord ⟨P.toABPCode, List.ofFn fun i => (x i).val,
      (List.ofFn fun j => (v j).val).take c, (List.ofFn fun j => (v j).val).drop c⟩ =
      matrixToWord (ikEncodeWith P x rL rR) := by
    rw [hL, hR]
    exact ikEncodeDetWord_eq_matrixToWord P x rL rR
  change ikLinearDecodeWord ⟨p, ikEncodeDetWord ⟨P.toABPCode, List.ofFn fun i => (x i).val,
    (List.ofFn fun j => (v j).val).take c, (List.ofFn fun j => (v j).val).drop c⟩⟩ = (P.eval x).val
  rw [hword, ikLinearDecodeWord_matrixToWord (isIKHessenberg_ikEncodeWith P x rL rR),
    linearReconstruct_ikEncodeWith]

private theorem closeTo_ikRandProgram {p k : ℕ} [NeZero p] (precision : ℕ)
    (cb : List ℕ → List ℕ → List (List ℕ))
    (idealMat : (StrictUpperIdx (k + 1) → ZMod p) → (StrictUpperIdx (k + 1) → ZMod p) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p))
    (hsound : ∀ rL rR,
      cb (List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
            (rL ((strictUpperFlatEquiv (k + 1)).symm idx)).val)
          (List.ofFn fun idx : Fin ((k + 1) * k / 2) =>
            (rR ((strictUpperFlatEquiv (k + 1)).symm idx)).val) =
        matrixToWord (idealMat rL rR)) :
    let c := (k + 1) * k / 2
    CloseTo
      (((PMF.uniformOfFintype (StrictUpperIdx (k + 1) → ZMod p)).bind fun rL =>
          (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → ZMod p)).map fun rR =>
            idealMat rL rR).map matrixToWord)
      (ProbComp.eval
        ((fun randAll => cb (randAll.take c) (randAll.drop c)) <$>
          OracleComp.replicate (2 * c) (sampleModNat (precision + 2 * c + p.size) p)))
      (1 / 2 ^ precision) := by
  dsimp only
  set c := (k + 1) * k / 2
  let post : List ℕ → List (List ℕ) := fun randAll => cb (randAll.take c) (randAll.drop c)
  have hclose := (closeTo_replicate_sampleModNat_add_size (2 * c) precision p).map post
  rw [← ProbComp.eval_map] at hclose
  have hideal : ((PMF.uniformOfFintype (Fin (2 * c) → ZMod p)).map
      (fun v => List.ofFn fun j => (v j).val)).map post =
      ((PMF.uniformOfFintype (StrictUpperIdx (k + 1) → ZMod p)).bind fun rL =>
        (PMF.uniformOfFintype (StrictUpperIdx (k + 1) → ZMod p)).map fun rR =>
          idealMat rL rR).map matrixToWord := by
    rw [PMF.map_comp]
    relabel_uniform (twoCountEquivPair k (ZMod p)) with v
    obtain ⟨hL, hR⟩ := split_ofFn_twoCount (k := k) v
    dsimp only [Function.comp_def, post]
    rw [hL, hR]
    exact hsound (twoCountEquivPair k (ZMod p) v).1 (twoCountEquivPair k (ZMod p) v).2
  rwa [hideal] at hclose

/-- The fair-coin PPT encoder `ikEncodeProgram` is within statistical distance `1 / 2 ^ precision`
of the serialized ideal distribution `(ikEncodeDist P x).map matrixToWord`. -/
theorem closeTo_ikEncodeDist_ikEncodeProgram {p n k : ℕ} [NeZero p]
    (P : MatrixABP (ZMod p) n (k + 1)) (x : Fin n → ZMod p) (precision : ℕ) :
    CloseTo ((ikEncodeDist P x).map matrixToWord)
      (ProbComp.eval (ikEncodeProgram ⟨P.toABPCode, List.ofFn fun i => (x i).val, precision⟩))
      (1 / 2 ^ precision) := by
  simpa [ikEncodeProgram, ikEncodeDist, MatrixABP.toABPCode] using
    closeTo_ikRandProgram (p := p) (k := k) precision
      (fun rl rr => ikEncodeDetWord ⟨P.toABPCode, List.ofFn fun i => (x i).val, rl, rr⟩)
      (ikEncodeWith P x) (ikEncodeDetWord_eq_matrixToWord P x)

/-- The fair-coin PPT simulator `ikSimProgram` is within statistical distance `1 / 2 ^ precision`
of the serialized ideal simulator `(ikSimDist k s).map matrixToWord`. -/
theorem closeTo_ikSimDist_ikSimProgram {p k : ℕ} [NeZero p] (s : ZMod p) (precision : ℕ) :
    CloseTo ((ikSimDist k s).map matrixToWord)
      (ProbComp.eval (ikSimProgram ⟨k + 1, p, s.val, precision⟩))
      (1 / 2 ^ precision) := by
  simpa [ikSimProgram, ikSimDist] using
    closeTo_ikRandProgram (p := p) (k := k) precision
      (fun rl rr => ikSimDetWord ⟨k + 1, p, s.val, rl, rr⟩)
      (fun rL rR => unitUpperMatrix rL * canonicalMatrix k s * unitUpperMatrix rR)
      (ikSimDetWord_eq_matrixToWord s)

/-- **Statistical privacy for the uniform strict-PPT fair-coin programs**: `ikEncodeProgram` and
`ikSimProgram` are within statistical distance `2 / 2 ^ precision` for every positive modulus `p`
and ABP `P`. -/
theorem closeTo_ikEncodeProgram_ikSimProgram {p n k : ℕ} [NeZero p]
    (P : MatrixABP (ZMod p) n (k + 1)) (x : Fin n → ZMod p) (precision : ℕ) :
    CloseTo
      (ProbComp.eval (ikEncodeProgram ⟨P.toABPCode, List.ofFn fun i => (x i).val, precision⟩))
      (ProbComp.eval (ikSimProgram ⟨k + 1, p, (P.eval x).val, precision⟩))
      (2 / 2 ^ precision) := by
  have h1 := (closeTo_ikEncodeDist_ikEncodeProgram P x precision).symm
  have h2 := closeTo_ikSimDist_ikSimProgram (k := k) (P.eval x) precision
  rw [ikEncodeDist_eq_ikSimDist P x] at h1
  have hsum : (1 : ℝ≥0∞) / 2 ^ precision + 1 / 2 ^ precision = 2 / 2 ^ precision := by
    rw [← ENNReal.add_div, one_add_one_eq_two]
  simpa only [hsum] using h1.trans h2

end Cslib.Circuits.Arithmetic.ABP
