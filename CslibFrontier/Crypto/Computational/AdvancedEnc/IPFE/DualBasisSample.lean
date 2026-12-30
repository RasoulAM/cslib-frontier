/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Languages.Probabilistic.Repeat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Dual Basis Linear Algebra and Strict-PPT LDU Basis Sampling over `ZMod q`

Provides the `GL (Fin N) (ZMod q)` dual-basis involution (`dualMat`, `dualGL`), executable
`ZMod q` matrix-vector multiplication (`matVecMulMod`), and a uniform strict-PPT LDU dual-basis
sampler (`sampleDualBasis`) whose output is always an exact invertible dual pair `(B, (B⁻¹)ᵀ)`
and lies within statistical distance `N ^ 2 / 2 ^ n + N / q` of the exact uniform distribution on
`GL (Fin N) (ZMod q)`.

Provides the linear-algebra and basis-sampling layer for `k = 1` dual pairing vector spaces
(`DualPairingAlgebra.lean`) and function-hiding IPFE (`FunctionHiding.lean`).

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.encMatNat`: framed binary encoding of `List (List ℕ)`.
* `Cslib.Crypto.AdvancedEnc.IPFE.dualMat`, `Cslib.Crypto.AdvancedEnc.IPFE.dualGL`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dualGLEquiv`: dual basis matrix `(B⁻¹)ᵀ` and involution on
  `GL (Fin N) (ZMod q)`.
* `Cslib.Crypto.AdvancedEnc.IPFE.ofZModMat`, `Cslib.Crypto.AdvancedEnc.IPFE.zmodVecToNatList`:
  canonical `List (List ℕ)` and `List ℕ` representations of `ZMod q` matrices and vectors.
* `Cslib.Crypto.AdvancedEnc.IPFE.matVecMulMod`, `Cslib.Crypto.AdvancedEnc.IPFE.sampleDualBasis`:
  executable modular matrix-vector multiplication and strict-PPT LDU dual-basis sampler.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.dotProduct_mulVec_dualMat`: `⟨B *ᵥ u, dualMat B *ᵥ v⟩ = ⟨u, v⟩`.
* `Cslib.Crypto.AdvancedEnc.IPFE.matVecMulMod_ofZModMat`: exact algebraic correspondence of
  executable `matVecMulMod` with `ZMod q` matrix-vector multiplication.
* `Cslib.Crypto.AdvancedEnc.IPFE.mem_support_sampleDualBasis`,
  `Cslib.Crypto.AdvancedEnc.IPFE.closeTo_replicate_sampleExp_ofFn`,
  `Cslib.Crypto.AdvancedEnc.IPFE.closeTo_sampleDualBasis_uniformGL`: invertibility on full support
  and `N ^ 2 / 2 ^ n + N / q` statistical closeness to uniform `GL (Fin N) (ZMod q)`.
* `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_matVecMulMod`,
  `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_sampleDualBasis`: uniform polynomial-time and strict-PPT
  certificates.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; dual pairing vector space and function-hiding IPFE
  background).
* Builds on in-repo `cslib-frontier` foundations
  (https://github.com/cslib-community/cslib-frontier, commit
  `03f8486b7fed7663767c5aedcdf252840d997666`, Apache-2.0), directly importing modules authored by
  Edward Lockhart
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg`),
  Erik Demaine
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`),
  and Phillipp Schoppmann (`CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic`).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

/-- Framed binary encoding of a matrix of binary natural numbers (`List (List ℕ)`). -/
abbrev encMatNat : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-! ### Dual basis involution on `GL (Fin N) (ZMod q)` -/

/-- Dual basis matrix `B* = (B⁻¹)ᵀ` for `B : GL (Fin N) (ZMod q)`. -/
@[expose] def dualMat {q N : ℕ} (B : GL (Fin N) (ZMod q)) : Matrix (Fin N) (Fin N) (ZMod q) :=
  (B⁻¹ : GL (Fin N) (ZMod q)).valᵀ

/-- The dual basis `B* = (B⁻¹)ᵀ` as an element of `GL (Fin N) (ZMod q)`. -/
@[expose] def dualGL {q N : ℕ} (B : GL (Fin N) (ZMod q)) : GL (Fin N) (ZMod q) where
  val := (B⁻¹ : GL (Fin N) (ZMod q)).valᵀ
  inv := B.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Unfolding `(dualGL B).val` to `dualMat B`. -/
@[simp, scoped grind =]
theorem dualGL_val {q N : ℕ} (B : GL (Fin N) (ZMod q)) :
    (dualGL B).val = dualMat B :=
  rfl

/-- `dualGL` is an involution on `GL (Fin N) (ZMod q)`. -/
@[simp, scoped grind =]
theorem dualGL_dualGL {q N : ℕ} (B : GL (Fin N) (ZMod q)) :
    dualGL (dualGL B) = B := by
  ext i j
  rfl

/-- Applying `dualMat` to `dualGL B` recovers `B.val`. -/
@[simp, scoped grind =]
theorem dualMat_dualGL {q N : ℕ} (B : GL (Fin N) (ZMod q)) :
    dualMat (dualGL B) = B.val := by
  ext i j
  rfl

/-- `dualMat` preserves matrix multiplication: `(B * T)* = B* * T*`. -/
@[simp, scoped grind =]
theorem dualMat_mul {q N : ℕ} (B T : GL (Fin N) (ZMod q)) :
    dualMat (B * T) = dualMat B * dualMat T := by
  simp only [dualMat, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- `dualGL` as an equivalence on `GL (Fin N) (ZMod q)`. -/
@[expose] def dualGLEquiv (q N : ℕ) : GL (Fin N) (ZMod q) ≃ GL (Fin N) (ZMod q) where
  toFun := dualGL
  invFun := dualGL
  left_inv := dualGL_dualGL
  right_inv := dualGL_dualGL

/-- **Dual-basis inner-product invariance**: `⟨B *ᵥ u, B* *ᵥ v⟩ = ⟨u, v⟩`. -/
@[simp, scoped grind =]
theorem dotProduct_mulVec_dualMat {q N : ℕ} (B : GL (Fin N) (ZMod q))
    (u v : Fin N → ZMod q) :
    dotProduct (B.val *ᵥ u) (dualMat B *ᵥ v) = dotProduct u v := by
  rw [Matrix.dotProduct_mulVec, dualMat, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  change dotProduct (((B⁻¹ * B : GL (Fin N) (ZMod q)).val) *ᵥ u) v = dotProduct u v
  rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-! ### Canonical list-matrix conversions and executable modular matrix arithmetic -/

private def toZModMat (q N : ℕ) (M : List (List ℕ)) : Matrix (Fin N) (Fin N) (ZMod q) :=
  fun i j => ((M.getD i.val []).getD j.val 0 : ZMod q)

/-- Canonical `List (List ℕ)` representation of an `N × N` matrix over `ZMod q`. -/
@[expose] def ofZModMat {q N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod q)) : List (List ℕ) :=
  List.ofFn fun i : Fin N => List.ofFn fun j : Fin N => (M i j).val

/-- Canonical `List ℕ` representation of a `Fin N → ZMod q` vector. -/
@[expose] def zmodVecToNatList {q N : ℕ} (v : Fin N → ZMod q) : List ℕ :=
  List.ofFn fun i : Fin N => (v i).val

/-- Round-trip of `toZModVec` on `zmodVecToNatList`. -/
@[simp, scoped grind =]
theorem toZModVec_zmodVecToNatList {q N : ℕ} [NeZero q] (v : Fin N → ZMod q) :
    toZModVec q N (zmodVecToNatList v) = v := by
  ext i
  simp [toZModVec_apply, zmodVecToNatList, List.getD_eq_getElem?_getD]

/-- `zmodVecToNatList` has length `N`. -/
@[simp, scoped grind =]
theorem length_zmodVecToNatList {q N : ℕ} (v : Fin N → ZMod q) :
    (zmodVecToNatList v).length = N := by
  simp [zmodVecToNatList]

private def matTranspose (N : ℕ) (M : List (List ℕ)) : List (List ℕ) :=
  (List.range N).map fun j => M.map fun row => row.getD j 0

/-- Modular matrix-vector product `M *ᵥ v mod q` on list representations. -/
@[expose] def matVecMulMod (q : ℕ) (M : List (List ℕ)) (v : List ℕ) : List ℕ :=
  M.map fun row => dotProductNat q row v

private def matMulMod (q N : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  let bt := matTranspose N B
  A.map fun row => bt.map fun col => dotProductNat q row col

private def unitLowerInv (q N : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.zipIdx.foldl (fun invRows rowIdx =>
    let e := (List.range N).map fun j => if j == rowIdx.2 then 1 % q else 0
    let newRow := (rowIdx.1.zip invRows).foldl
      (fun acc p => subScaledMod q p.1 acc p.2) e
    invRows ++ [newRow]) []

private def diagMat (q N : ℕ) (ds : List ℕ) : List (List ℕ) :=
  (List.range N).map fun i => (List.range N).map fun j => if i == j then ds.getD i 0 % q else 0

private def lduTriFactor (isLower : Bool) (q N : ℕ) (raw : List (List ℕ)) : List (List ℕ) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    if (if isLower then decide (j < i) else decide (i < j)) then
      (raw.getD i []).getD j 0 % q
    else if j == i then 1 % q else 0

private def lduDiagList (q N : ℕ) (raw : List (List ℕ)) : List ℕ :=
  (List.range N).map fun i =>
    let x := (raw.getD i []).getD i 0 % q
    if x == 0 then 1 % q else x

private def lduFromRaw (q N : ℕ) (raw : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let L := lduTriFactor true q N raw
  let ds := lduDiagList q N raw
  let U := lduTriFactor false q N raw
  let D := diagMat q N ds
  let DInv := diagMat q N (ds.map fun x => invModNat q x)
  let LInv := unitLowerInv q N L
  let UInv := matTranspose N (unitLowerInv q N (matTranspose N U))
  let B := matMulMod q N (matMulMod q N L D) U
  let BStar := matTranspose N (matMulMod q N (matMulMod q N UInv DInv) LInv)
  (B, BStar)

private theorem matTranspose_ofZModMat {q N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod q)) :
    matTranspose N (ofZModMat M) = ofZModMat Mᵀ := by
  refine List.ext_getElem (by simp [matTranspose, ofZModMat]) fun i hi _ => ?_
  simp only [matTranspose, ofZModMat, List.length_map, List.length_range] at hi
  refine List.ext_getElem (by simp [matTranspose, ofZModMat]) fun j hj _ => ?_
  simp only [matTranspose, ofZModMat, List.getElem_map, List.getElem_range, List.length_map,
    List.length_ofFn] at hj ⊢
  simp [List.getD_eq_getElem?_getD, hi]

/-- `matVecMulMod` computes `M *ᵥ toZModVec q N v` on canonical list representations for any
list `v` (truncating beyond `N` and zero-padding missing entries). -/
theorem matVecMulMod_ofZModMat {q N : ℕ} [NeZero q]
    (M : Matrix (Fin N) (Fin N) (ZMod q)) (v : List ℕ) :
    matVecMulMod q (ofZModMat M) v = zmodVecToNatList (M *ᵥ toZModVec q N v) := by
  refine List.ext_getElem (by simp [matVecMulMod, ofZModMat, zmodVecToNatList]) fun i hi _ => ?_
  simp only [matVecMulMod, ofZModMat, List.length_map, List.length_ofFn] at hi
  simp only [matVecMulMod, ofZModMat, zmodVecToNatList, List.getElem_map, List.getElem_ofFn]
  have hcast : (dotProductNat q (List.ofFn fun j => (M ⟨i, hi⟩ j).val) v : ZMod q) =
      (M *ᵥ toZModVec q N v) ⟨i, hi⟩ := by
    rw [dotProductNat_cast]
    have hzip : ((List.ofFn fun j : Fin N => (M ⟨i, hi⟩ j).val).zip v).map
        (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
        List.ofFn fun j : Fin (min N v.length) =>
          M ⟨i, hi⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (min_le_left _ _)⟩ *
            (v.getD j.val 0 : ZMod q) := by
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_zip, List.length_ofFn] at hj
      have hjv : j < v.length := lt_of_lt_of_le hj (min_le_right _ _)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv]
    rw [hzip, List.sum_ofFn, Matrix.mulVec, dotProduct,
      ← Finset.sum_filter_of_ne (p := fun j : Fin N => j.val < min N v.length)]
    · refine Finset.sum_nbij
        (fun j : Fin (min N v.length) =>
          (⟨j.val, Nat.lt_of_lt_of_le j.isLt (min_le_left _ _)⟩ : Fin N))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ => by simp [toZModVec_apply]
    · intro j _ hne
      by_contra hlt
      have hge : v.length ≤ j.val := by omega
      exact hne (by simp [toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge])
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (dotProductNat_lt (NeZero.pos q) _ _)] at hval

private theorem matMulMod_ofZModMat {q N : ℕ} [NeZero q]
    (A B : Matrix (Fin N) (Fin N) (ZMod q)) :
    matMulMod q N (ofZModMat A) (ofZModMat B) = ofZModMat (A * B) := by
  unfold matMulMod
  rw [matTranspose_ofZModMat]
  refine List.ext_getElem (by simp [ofZModMat]) fun i hi _ => ?_
  simp only [ofZModMat, List.length_map, List.length_ofFn] at hi
  refine List.ext_getElem (by simp [ofZModMat]) fun j hj _ => ?_
  simp only [ofZModMat, List.length_map, List.length_ofFn, List.getElem_map,
    List.getElem_ofFn] at hj ⊢
  exact dotProductNat_ofFn_val q N (fun k => A ⟨i, hi⟩ k) (fun k => B k ⟨j, hj⟩)

private theorem foldl_subScaledMod_spec {q N : ℕ} (hq : 0 < q) (e : List ℕ)
    (heLen : e.length = N) (heLt : ∀ x ∈ e, x < q) :
    ∀ (pairs : List (ℕ × List ℕ)), (∀ p ∈ pairs, p.2.length = N) →
      let res := pairs.foldl (fun acc p => subScaledMod q p.1 acc p.2) e
      res.length = N ∧ (∀ x ∈ res, x < q) ∧
        toZModVec q N res =
          toZModVec q N e - (pairs.map fun p => (p.1 : ZMod q) • toZModVec q N p.2).sum
  | [], _ => ⟨heLen, heLt, by simp⟩
  | p :: ps, hps => by
    have hpLen : p.2.length = N := hps p (List.mem_cons_self ..)
    have hstepLen : (subScaledMod q p.1 e p.2).length = N := by
      rw [subScaledMod_length, heLen, hpLen, min_self]
    have hstepLt : ∀ x ∈ subScaledMod q p.1 e p.2, x < q := fun _ => subScaledMod_mem_lt hq _ _ _
    have ih := foldl_subScaledMod_spec hq (subScaledMod q p.1 e p.2) hstepLen hstepLt ps
      (fun r hr => hps r (List.mem_cons_of_mem _ hr))
    refine ⟨ih.1, ih.2.1, ?_⟩
    rw [List.foldl_cons, ih.2.2, toZModVec_subScaledMod hq p.1 heLen hpLen,
      List.map_cons, List.sum_cons, sub_sub]

private theorem zip_sum_eq_filter_sum {q N k : ℕ} [NeZero q] (hk : k < N)
    (L : Matrix (Fin N) (Fin N) (ZMod q)) (Rk : List (List ℕ)) (hlen : Rk.length = k) (j : Fin N) :
    ((((List.ofFn fun t : Fin N => (L ⟨k, hk⟩ t).val).zip Rk).map
        fun p => (p.1 : ZMod q) • toZModVec q N p.2).sum) j =
      ∑ t : Fin N, if t.val < k then L ⟨k, hk⟩ t * toZModMat q N Rk t j else 0 := by
  have hz : (((List.ofFn fun t : Fin N => (L ⟨k, hk⟩ t).val).zip Rk).map
      fun p => (p.1 : ZMod q) • toZModVec q N p.2) =
      List.ofFn fun t : Fin k =>
        L ⟨k, hk⟩ ⟨t.val, by omega⟩ • toZModVec q N (Rk.getD t.val []) := by
    refine List.ext_getElem (by simp [hlen, Nat.min_eq_right hk.le]) fun t ht _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, hlen,
      Nat.min_eq_right hk.le] at ht
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ ht)]
  rw [hz, List.sum_ofFn, Finset.sum_apply, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun t : Fin k => (⟨t.val, by omega⟩ : Fin N))
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun t ht => ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun t _ => by simp [toZModMat, toZModVec_apply]

private theorem unitLowerInv_row_step {q N k : ℕ} [NeZero q] (hk : k + 1 ≤ N)
    (L : Matrix (Fin N) (Fin N) (ZMod q))
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j : Fin N, i < j → L i j = 0)
    (Rk : List (List ℕ)) (hlen : Rk.length = k)
    (hinv : ∀ row ∈ Rk, row.length = N ∧ ∀ x ∈ row, x < q)
    (hmul : ∀ i : Fin N, i.val < k → ∀ j : Fin N,
      ∑ t : Fin N, (if t.val < k then L i t * toZModMat q N Rk t j else 0) =
        (1 : Matrix (Fin N) (Fin N) (ZMod q)) i j) :
    let e : List ℕ := (List.range N).map fun j => if j == k then 1 % q else 0
    let rowK := List.ofFn fun j : Fin N => (L ⟨k, hk⟩ j).val
    let newRow := (rowK.zip Rk).foldl (fun acc p => subScaledMod q p.1 acc p.2) e
    let Rk1 := Rk ++ [newRow]
    Rk1.length = k + 1 ∧ (∀ row ∈ Rk1, row.length = N ∧ ∀ x ∈ row, x < q) ∧
      ∀ i : Fin N, i.val < k + 1 → ∀ j : Fin N,
        ∑ t : Fin N, (if t.val < k + 1 then L i t * toZModMat q N Rk1 t j else 0) =
          (1 : Matrix (Fin N) (Fin N) (ZMod q)) i j := by
  have hq : 0 < q := NeZero.pos q
  intro e rowK newRow Rk1
  have hspec := foldl_subScaledMod_spec hq e (by simp [e]) (fun x hx => by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; split_ifs <;> [exact Nat.mod_lt _ hq; exact hq])
    (rowK.zip Rk) (fun p hp => (hinv p.2 (List.of_mem_zip hp).2).1)
  have hget (t : Fin N) (ht : t.val < k) (j : Fin N) :
      toZModMat q N Rk1 t j = toZModMat q N Rk t j := by
    simp only [Rk1, toZModMat, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ ht)]
  refine ⟨by simp [Rk1, hlen], fun row hrow => ?_, fun i hi j => ?_⟩
  · rcases List.mem_append.mp hrow with h | h
    · exact hinv row h
    · rw [List.mem_singleton.mp h]; exact ⟨hspec.1, hspec.2.1⟩
  · by_cases hik : i.val < k
    · rw [← hmul i hik j]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases htk : t.val < k
      · simp [htk, Nat.lt_succ_of_lt htk, hget t htk j]
      · by_cases hteq : t.val = k
        · simp [hteq, hupper i t (Fin.lt_def.mpr (by omega))]
        · simp [htk, show ¬ t.val < k + 1 by omega]
    · have hikEq : i.val = k := by omega
      obtain rfl : i = ⟨k, hk⟩ := Fin.ext hikEq
      have hadd (t : Fin N) :
          (if t.val < k + 1 then L ⟨k, hk⟩ t * toZModMat q N Rk1 t j else 0) =
          (if t.val < k then L ⟨k, hk⟩ t * toZModMat q N Rk t j else 0) +
            (if t = ⟨k, hk⟩ then L ⟨k, hk⟩ t * toZModVec q N newRow j else 0) := by
        by_cases htk : t.val < k
        · simp [htk, Nat.lt_succ_of_lt htk, show t ≠ ⟨k, hk⟩ from fun h => by subst h; omega,
            hget t htk j]
        · by_cases hteq : t = ⟨k, hk⟩
          · subst hteq; simp [Rk1, toZModMat, toZModVec_apply, List.getD_eq_getElem?_getD, hlen]
          · simp [htk, hteq, show ¬ t.val < k + 1 from fun h => hteq (Fin.ext (by omega))]
      simp_rw [hadd]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [hdiag ⟨k, hk⟩, one_mul, hspec.2.2, Pi.sub_apply,
        zip_sum_eq_filter_sum hk L Rk hlen j, add_sub_cancel]
      simp only [e, toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Matrix.one_apply,
        Fin.ext_iff]
      by_cases hjk : j.val = k
      · simp [hjk]
      · simp [hjk, Ne.symm hjk]

private theorem unitLowerInv_spec {q N : ℕ} [NeZero q] (L : Matrix (Fin N) (Fin N) (ZMod q))
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j : Fin N, i < j → L i j = 0) :
    let R := unitLowerInv q N (ofZModMat L)
    R.length = N ∧ (∀ row ∈ R, row.length = N ∧ ∀ x ∈ row, x < q) ∧
      L * toZModMat q N R = 1 := by
  let stepFn : List (List ℕ) → List ℕ × ℕ → List (List ℕ) := fun invRows rowIdx =>
    let e := (List.range N).map fun j => if j == rowIdx.2 then 1 % q else 0
    invRows ++ [(rowIdx.1.zip invRows).foldl (fun acc p => subScaledMod q p.1 acc p.2) e]
  have hstep : ∀ k ≤ N,
      let Rk := ((ofZModMat L).zipIdx.take k).foldl stepFn []
      Rk.length = k ∧ (∀ row ∈ Rk, row.length = N ∧ ∀ x ∈ row, x < q) ∧
        ∀ i : Fin N, i.val < k → ∀ j : Fin N,
          ∑ t : Fin N, (if t.val < k then L i t * toZModMat q N Rk t j else 0) =
            (1 : Matrix (Fin N) (Fin N) (ZMod q)) i j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun _ h => by simp at h, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hinv, hmul⟩ := ih (Nat.le_of_succ_le hk)
      have hRk1 : ((ofZModMat L).zipIdx.take (k + 1)).foldl stepFn [] =
          ((ofZModMat L).zipIdx.take k).foldl stepFn [] ++
            [((List.ofFn fun j : Fin N => (L ⟨k, hk⟩ j).val).zip
                (((ofZModMat L).zipIdx.take k).foldl stepFn [])).foldl
              (fun acc p => subScaledMod q p.1 acc p.2)
              ((List.range N).map fun j => if j == k then 1 % q else 0)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ofZModMat]; omega)]
        simp [ofZModMat, stepFn]
      simpa only [hRk1] using unitLowerInv_row_step hk L hdiag hupper _ hlen hinv hmul
  obtain ⟨hlen, hinv, hmul⟩ := hstep N le_rfl
  rw [List.take_of_length_le (by simp [ofZModMat])] at hlen hinv hmul
  refine ⟨hlen, hinv, ?_⟩
  ext i j
  simpa [unitLowerInv, stepFn, Matrix.mul_apply, Fin.isLt] using hmul i i.isLt j

private noncomputable def lduGL {q N : ℕ} [Fact q.Prime] (R : Matrix (Fin N) (Fin N) (ZMod q)) :
    GL (Fin N) (ZMod q) :=
  let _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let L : Matrix (Fin N) (Fin N) (ZMod q) :=
    Matrix.of fun i j => if j < i then R i j else if j = i then 1 else 0
  let D : Matrix (Fin N) (Fin N) (ZMod q) :=
    Matrix.diagonal fun i => if R i i = 0 then 1 else R i i
  let U : Matrix (Fin N) (Fin N) (ZMod q) :=
    Matrix.of fun i j => if i < j then R i j else if j = i then 1 else 0
  have hL : L * toZModMat q N (unitLowerInv q N (ofZModMat L)) = 1 :=
    (unitLowerInv_spec L (fun i => by simp [L]) (fun i j hij => by
      simp [L, not_lt.mpr hij.le, hij.ne'])).2.2
  have hUt : Uᵀ * toZModMat q N (unitLowerInv q N (ofZModMat Uᵀ)) = 1 :=
    (unitLowerInv_spec Uᵀ (fun i => by simp [U]) (fun i j hij => by
      simp [U, not_lt.mpr hij.le, hij.ne])).2.2
  let LGL : GL (Fin N) (ZMod q) :=
    ⟨L, toZModMat q N (unitLowerInv q N (ofZModMat L)), hL, mul_eq_one_comm.mp hL⟩
  let UGL : GL (Fin N) (ZMod q) :=
    ⟨U, (toZModMat q N (unitLowerInv q N (ofZModMat Uᵀ)))ᵀ,
      by rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one]; exact mul_eq_one_comm.mp hUt,
      by rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one]; exact hUt⟩
  let DGL : GL (Fin N) (ZMod q) :=
    ⟨D, Matrix.diagonal fun i => (if R i i = 0 then (1 : ZMod q) else R i i)⁻¹,
      by ext i j; by_cases h : i = j
         · subst h; by_cases hr : R i i = 0 <;> simp [D, hr]
         · simp [D, h],
      by ext i j; by_cases h : i = j
         · subst h; by_cases hr : R i i = 0 <;> simp [D, hr]
         · simp [D, h]⟩
  LGL * DGL * UGL

private theorem unitLowerInv_eq_ofZModMat {q N : ℕ} [NeZero q]
    (L : Matrix (Fin N) (Fin N) (ZMod q))
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j : Fin N, i < j → L i j = 0) :
    unitLowerInv q N (ofZModMat L) =
      ofZModMat (toZModMat q N (unitLowerInv q N (ofZModMat L))) := by
  obtain ⟨hlen, hrows, -⟩ := unitLowerInv_spec L hdiag hupper
  set R := unitLowerInv q N (ofZModMat L)
  refine List.ext_getElem (by simp [ofZModMat, hlen]) fun i hi _ => ?_
  have hri := hrows R[i] (List.getElem_mem hi)
  refine List.ext_getElem (by simp [ofZModMat, hri.1]) fun j hj _ => ?_
  have hx := hri.2 _ (List.getElem_mem hj)
  simp only [ofZModMat, List.getElem_ofFn, toZModMat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hj,
    ZMod.val_natCast_of_lt hx]

private theorem lduTriFactor_ofZModMat {q N : ℕ} [Fact q.Prime] (isLower : Bool)
    (R : Matrix (Fin N) (Fin N) (ZMod q)) :
    lduTriFactor isLower q N (ofZModMat R) =
      ofZModMat (Matrix.of fun i j : Fin N =>
        if (if isLower then decide (j < i) else decide (i < j)) then R i j
        else if j = i then 1 else 0) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have h1mod : 1 % q = (1 : ZMod q).val := by rw [ZMod.val_one, Nat.mod_eq_of_lt hq.one_lt]
  refine List.ext_getElem (by simp [lduTriFactor, ofZModMat]) fun i hi _ => ?_
  simp only [lduTriFactor, List.length_map, List.length_range] at hi
  refine List.ext_getElem (by simp [lduTriFactor, ofZModMat]) fun j hj _ => ?_
  simp only [lduTriFactor, ofZModMat, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, List.getElem_ofFn, Matrix.of_apply] at hj ⊢
  have hget : ((List.ofFn fun i : Fin N => List.ofFn fun j : Fin N => (R i j).val).getD i []).getD
      j 0 % q = (R ⟨i, hi⟩ ⟨j, hj⟩).val := by
    simp [List.getD_eq_getElem?_getD, hi, hj, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  cases isLower
  · by_cases hlt : i < j
    · simp only [Bool.false_eq_true, ↓reduceIte, hlt, decide_true, Fin.lt_def, hget]
    · by_cases heq : j = i
      · simp [heq, h1mod]
      · simp [hlt, heq, Fin.lt_def, Fin.ext_iff]
  · by_cases hlt : j < i
    · simp only [↓reduceIte, hlt, decide_true, Fin.lt_def, hget]
    · by_cases heq : j = i
      · simp [heq, h1mod]
      · simp [hlt, heq, Fin.lt_def, Fin.ext_iff]

private theorem lduDiagList_ofZModMat {q N : ℕ} [Fact q.Prime]
    (R : Matrix (Fin N) (Fin N) (ZMod q)) :
    lduDiagList q N (ofZModMat R) =
      List.ofFn fun i : Fin N => (if R i i = 0 then (1 : ZMod q) else R i i).val := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have h1mod : 1 % q = (1 : ZMod q).val := by rw [ZMod.val_one, Nat.mod_eq_of_lt hq.one_lt]
  refine List.ext_getElem (by simp [lduDiagList]) fun i hi _ => ?_
  simp only [lduDiagList, List.length_map, List.length_range] at hi
  simp only [lduDiagList, List.getElem_map, List.getElem_range, List.getElem_ofFn, ofZModMat,
    List.getD_eq_getElem?_getD, hi, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some,
    Nat.mod_eq_of_lt (ZMod.val_lt _)]
  by_cases hr : R ⟨i, hi⟩ ⟨i, hi⟩ = 0
  · simp [hr, h1mod]
  · have hne : (R ⟨i, hi⟩ ⟨i, hi⟩).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    simp [hr, hne]

private theorem diagMat_ofFn {q N : ℕ} [NeZero q] (v : Fin N → ZMod q) :
    diagMat q N (List.ofFn fun i => (v i).val) = ofZModMat (Matrix.diagonal v) := by
  refine List.ext_getElem (by simp [diagMat, ofZModMat]) fun i hi _ => ?_
  simp only [diagMat, List.length_map, List.length_range] at hi
  refine List.ext_getElem (by simp [diagMat, ofZModMat]) fun j hj _ => ?_
  simp only [diagMat, ofZModMat, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, List.getElem_ofFn] at hj ⊢
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal, List.getD_eq_getElem?_getD, hi, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · have hne : (⟨i, hi⟩ : Fin N) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
    simp [Matrix.diagonal, hij, hne]

private theorem lduFromRaw_ofZModMat {q N : ℕ} [Fact q.Prime]
    (R : Matrix (Fin N) (Fin N) (ZMod q)) :
    lduFromRaw q N (ofZModMat R) = (ofZModMat (lduGL R).val, ofZModMat (dualMat (lduGL R))) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  let L : Matrix (Fin N) (Fin N) (ZMod q) :=
    Matrix.of fun i j => if j < i then R i j else if j = i then 1 else 0
  let dVec : Fin N → ZMod q := fun i => if R i i = 0 then 1 else R i i
  let U : Matrix (Fin N) (Fin N) (ZMod q) :=
    Matrix.of fun i j => if i < j then R i j else if j = i then 1 else 0
  have hL : lduTriFactor true q N (ofZModMat R) = ofZModMat L := by
    simpa [L] using lduTriFactor_ofZModMat true R
  have hU : lduTriFactor false q N (ofZModMat R) = ofZModMat U := by
    simpa [U] using lduTriFactor_ofZModMat false R
  have hdsInv : (List.ofFn fun i : Fin N => (dVec i).val).map (invModNat q) =
      List.ofFn fun i : Fin N => ((dVec i)⁻¹).val := by
    rw [List.map_ofFn]
    refine List.ofFn_inj.mpr (funext fun i => invModNat_zmod_val hq ?_)
    dsimp [dVec]; split_ifs with h <;> [exact one_ne_zero; exact h]
  have hLInv := unitLowerInv_eq_ofZModMat L (fun i => by simp [L])
    (fun i j hij => by simp [L, not_lt.mpr hij.le, hij.ne'])
  have hUtInv := unitLowerInv_eq_ofZModMat Uᵀ (fun i => by simp [U])
    (fun i j hij => by simp [U, not_lt.mpr hij.le, hij.ne])
  unfold lduFromRaw
  dsimp only
  rw [hL, lduDiagList_ofZModMat R, hU, diagMat_ofFn dVec, hdsInv,
    diagMat_ofFn (fun i => (dVec i)⁻¹), matTranspose_ofZModMat, hLInv, hUtInv,
    matTranspose_ofZModMat, matMulMod_ofZModMat, matMulMod_ofZModMat, matMulMod_ofZModMat,
    matMulMod_ofZModMat, matTranspose_ofZModMat]
  simp only [lduGL, dualMat, mul_inv_rev, Units.val_mul, Units.inv_mk, Prod.mk.injEq]
  exact ⟨by simp [L, U, dVec], by simp [L, U, dVec, Matrix.mul_assoc]⟩

/-! ### LDU injectivity and statistical closeness to uniform on `GL (Fin N) (ZMod q)` -/

private theorem lduGL_injOn_nonzeroDiag {q N : ℕ} [Fact q.Prime]
    {R₁ R₂ : Matrix (Fin N) (Fin N) (ZMod q)}
    (h₁ : ∀ i, R₁ i i ≠ 0) (h₂ : ∀ i, R₂ i i ≠ 0)
    (heq : lduGL R₁ = lduGL R₂) : R₁ = R₂ := by
  let L (R : Matrix _ _ (ZMod q)) (i j : Fin N) := if j < i then R i j else if j = i then 1 else 0
  let U (R : Matrix _ _ (ZMod q)) (i j : Fin N) := if i < j then R i j else if j = i then 1 else 0
  have hval : Matrix.of (L R₁) * Matrix.diagonal (fun t => R₁ t t) * Matrix.of (U R₁) =
      Matrix.of (L R₂) * Matrix.diagonal (fun t => R₂ t t) * Matrix.of (U R₂) := by
    simpa only [lduGL, Units.val_mul, L, U, h₁, h₂, ↓reduceIte] using congrArg Units.val heq
  refine Matrix.ext fun i j => Nat.strongRecOn (motive := fun m => ∀ i j : Fin N,
      i.val + j.val = m → R₁ i j = R₂ i j) (i.val + j.val) (fun m ih i j hm => ?_) i j rfl
  set kf := min i j
  have hsum := congrFun (congrFun hval i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at hsum
  simp only [Matrix.mul_diagonal, Matrix.of_apply] at hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kf),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ kf),
    Finset.sum_congr rfl (g := fun t => L R₂ i t * R₂ t t * U R₂ t j) fun t ht => ?_,
    add_right_cancel_iff] at hsum
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact mul_left_cancel₀ (h₂ i) (by
        simpa [kf, min_eq_left hij.le, L, U, hij, ih _ (by omega) i i rfl] using hsum)
    · simpa [kf, L, U] using hsum
    · exact mul_right_cancel₀ (h₂ j) (by
        simpa [kf, min_eq_right hji.le, L, U, hji, ih _ (by omega) j j rfl] using hsum)
  · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ht) with htk | hkt
    · have hti : t < i := htk.trans_le (min_le_left i j)
      have htj : t < j := htk.trans_le (min_le_right i j)
      simp [L, U, hti, htj, ih _ (by omega) i t rfl, ih _ (by omega) t t rfl,
        ih _ (by omega) t j rfl]
    · rcases min_lt_iff.mp (show min i j < t from hkt) with hit | hjt
      · simp [L, not_lt.mpr hit.le, hit.ne']
      · simp [U, not_lt.mpr hjt.le, hjt.ne]

private theorem one_sub_nonzeroDiag_div_le (q N : ℕ) [Fact q.Prime] :
    1 - ((Finset.univ.filter
        (fun R : Matrix (Fin N) (Fin N) (ZMod q) => ∀ i, R i i ≠ 0)).card : ℝ) /
      (Fintype.card (Matrix (Fin N) (Fin N) (ZMod q)) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
  classical
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  rw [Finset.card_equiv Matrix.of.symm (t := Fintype.piFinset fun i : Fin N =>
      Fintype.piFinset fun j : Fin N =>
        if i = j then Finset.univ.erase (0 : ZMod q) else Finset.univ) fun R => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h i j => by split_ifs with hij <;> simp [hij, h],
        fun h i => by simpa using h i i⟩,
    Fintype.card_congr Matrix.of.symm]
  simp only [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_div_distrib]
  simp only [apply_ite Finset.card, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, apply_ite Nat.cast, apply_ite (· / (q : ℝ)), div_self hqR.ne',
    Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.prod_const, Fintype.card_fin,
    Nat.cast_sub hq.pos, Nat.cast_one, sub_div]
  have hbern := one_add_mul_le_pow (a := -(1 / (q : ℝ)))
    (by linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ q by exact_mod_cast hq.pos) hqR.le]) N
  linarith [show 1 - (N : ℝ) / (q : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ N by
    simpa [sub_eq_add_neg, div_eq_mul_inv, mul_neg] using hbern]

private theorem closeTo_map_lduGL_uniformGL (q N : ℕ) [Fact q.Prime] :
    CloseTo ((PMF.uniformOfFintype (Matrix (Fin N) (Fin N) (ZMod q))).map lduGL)
      (PMF.uniformOfFintype (GL (Fin N) (ZMod q)))
      ((N : ℝ≥0) / q : ℝ≥0) := by
  classical
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set M := Fintype.card (Matrix (Fin N) (Fin N) (ZMod q))
  set G := Fintype.card (GL (Fin N) (ZMod q))
  have hGM : (G : ℝ≥0∞) ≤ (M : ℝ≥0∞) :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective Units.val fun _ _ h => Units.ext h)
  let Good := Finset.univ.filter fun R : Matrix (Fin N) (Fin N) (ZMod q) => ∀ i, R i i ≠ 0
  let Img : Finset (GL (Fin N) (ZMod q)) := Good.image lduGL
  have hImgCard : Img.card = Good.card := Finset.card_image_of_injOn fun _ h₁ _ h₂ =>
    lduGL_injOn_nonzeroDiag (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  refine CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)
  rw [tsum_fintype]
  refine (ENNReal.le_sub_of_add_le_right (b := (Good.card : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) (c := 1)
    (ENNReal.mul_ne_top (by simp) (by simp [M, Fintype.card_pos.ne'])) ?_).trans ?_
  · rw [← hImgCard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.univ_inter Img,
      ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (g := fun _ => (G : ℝ≥0∞)⁻¹) fun B _ => ?_).trans_eq ?_
    · by_cases hB : B ∈ Img
      · obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hB
        have hle : (M : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype _).map lduGL) (lduGL R) :=
          (PMF.map_apply ..).symm ▸
            le_trans (by simp [PMF.uniformOfFintype_apply, M]) (le_tsum _ R)
        simpa [hB, PMF.uniformOfFintype_apply] using
          (add_le_add_left (tsub_le_tsub_left hle (G : ℝ≥0∞)⁻¹) (M : ℝ≥0∞)⁻¹).trans_eq
            (tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr hGM))
      · simp [hB, PMF.uniformOfFintype_apply, G]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)]
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast Good.card, ← ENNReal.ofReal_natCast M,
      ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv,
      ← ENNReal.ofReal_sub _ (by positivity)]
    exact (ENNReal.ofReal_le_ofReal <| by simpa using one_sub_nonzeroDiag_div_le q N).trans_eq
      ENNReal.ofReal_coe_nnreal

/-- Strict-PPT LDU dual-basis sampler: draws `N * N` approximate exponents via `F.sampleExp n d`
and outputs `(B, B*)` via `lduFromRaw`. -/
noncomputable def sampleDualBasis (F : PrimeOrderGroupFamily) (n N : ℕ) (d : F.Desc) :
    ProbComp (List (List ℕ) × List (List ℕ)) := do
  let raw ← OracleComp.replicate N (OracleComp.replicate N (F.sampleExp n d))
  return lduFromRaw (F.order d) N raw

/-! ### Polynomial-time and strict-PPT certificates -/

private theorem computableInPolyTime_matTranspose {α : Type} {encIn : α ↪ List Bool}
    {N : α → ℕ} {M : α → List (List ℕ)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hM : ComputableInPolyTime M encIn encMatNat) :
    ComputableInPolyTime (fun a => matTranspose (N a) (M a)) encIn encMatNat := by
  have hrow : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) => p.1.map fun row => row.getD p.2 0)
      (encProd encMatNat encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWith
      (by polytime : ComputableInPolyTime (fun q : ℕ × List ℕ => q.2.getD q.1 0)
        (encProd encUnary (encList encNat)) encNat)
      (by polytime) (by polytime)
  unfold matTranspose
  exact ComputableInPolyTime.mapWith hrow hM (ComputableInPolyTime.unary_range' hN)

/-- `matVecMulMod` modulo `F.order d` is uniformly computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_matVecMulMod (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {M : α → List (List ℕ)} {v : α → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hM : ComputableInPolyTime M encIn encMatNat)
    (hv : ComputableInPolyTime v encIn (encList encNat)) :
    ComputableInPolyTime (fun a => matVecMulMod (F.order (d a)) (M a) (v a))
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWith
    (F.computableInPolyTime_dotProductNat (by polytime) (by polytime) (by polytime) :
      ComputableInPolyTime
        (fun p : (F.Desc × List ℕ) × List ℕ => dotProductNat (F.order p.1.1) p.2 p.1.2)
        (encProd (encProd F.encDesc (encList encNat)) (encList encNat)) encNat)
    (hd.prod hv) hM

private theorem computableInPolyTime_matMulMod (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {N : α → ℕ} {A B : α → List (List ℕ)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hA : ComputableInPolyTime A encIn encMatNat)
    (hB : ComputableInPolyTime B encIn encMatNat) :
    ComputableInPolyTime (fun a => matMulMod (F.order (d a)) (N a) (A a) (B a))
      encIn encMatNat := by
  have hbt := computableInPolyTime_matTranspose hN hB
  have hdot : ComputableInPolyTime
      (fun q : (F.Desc × List ℕ) × List ℕ => dotProductNat (F.order q.1.1) q.1.2 q.2)
      (encProd (encProd F.encDesc (encList encNat)) (encList encNat)) encNat :=
    F.computableInPolyTime_dotProductNat (by polytime) (by polytime) (by polytime)
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List (List ℕ)) × List ℕ =>
        p.1.2.map fun col => dotProductNat (F.order p.1.1) p.2 col)
      (encProd (encProd F.encDesc encMatNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.mapWith hdot
      (par := fun p : (F.Desc × List (List ℕ)) × List ℕ => (p.1.1, p.2))
      (by polytime) (by polytime)
  exact ComputableInPolyTime.mapWith hstep (hd.prod hbt) hA

private theorem encList_subScaledMod_foldl_le (q N idx : ℕ) (pairs : List (ℕ × List ℕ)) :
    let e := (List.range N).map fun j => if j == idx then 1 % q else 0
    (encList encNat (pairs.foldl (fun acc p => subScaledMod q p.1 acc p.2) e)).length ≤
      N * (2 * ((encNat q).length + 1) + 1) := by
  intro e
  set cur := pairs.foldl (fun acc p => subScaledMod q p.1 acc p.2) e
  have hlen : cur.length ≤ N :=
    List.foldlRecOn (motive := fun c : List ℕ => c.length ≤ N) _ _ (by simp [e])
      fun _ hc _ _ => (subScaledMod_length ..).le.trans ((min_le_left _ _).trans hc)
  refine (length_encList_le encNat cur fun a ha => ?_).trans (Nat.mul_le_mul_right _ hlen)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hae : a ∈ e := List.foldlRecOn (motive := fun c => ∀ y ∈ c, y ∈ e) _ _
      (fun _ h => h) (fun _ hc _ _ _ hy => hc _ (subScaledMod_zero_mem _ _ _ hy)) a ha
    rcases List.mem_map.mp hae with ⟨_, _, rfl⟩
    split_ifs <;> simp [encNat_apply]
  · have hlt : a < q := List.foldlRecOn (motive := fun c => ∀ y ∈ c, y < q) _ _
      (fun y hy => by
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        split_ifs <;> [exact Nat.mod_lt _ hq; exact hq])
      (fun _ _ _ _ _ => subScaledMod_mem_lt hq _ _ _) a ha
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      (Nat.size_le_size hlt.le).trans (Nat.le_succ _)

private theorem unitLowerInv_inner_step_poly :
    ComputableInPolyTime
      (fun ⟨⟨⟨q, N⟩, ⟨row, i⟩⟩, inv⟩ =>
        let e := (List.range N).map fun j => if j == i then 1 % q else 0
        (row.zip inv).foldl (fun acc p => subScaledMod q p.1 acc p.2) e)
      (encProd (encProd (encProd encNat encUnary) (encProd (encList encNat) encUnary)) encMatNat)
      (encList encNat) := by
  let encIn := encProd (encProd (encProd encNat encUnary)
    (encProd (encList encNat) encUnary)) encMatNat
  have he : ComputableInPolyTime
      (fun ⟨⟨⟨q, N⟩, ⟨_, i⟩⟩, _⟩ => (List.range N).map fun j => if j == i then 1 % q else 0)
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => if p.2 == p.1.2 then 1 % p.1.1 else 0)
        (encProd (encProd encNat encUnary) encUnary) encNat)
      (par := fun (⟨⟨⟨q, _⟩, ⟨_, i⟩⟩, _⟩ : ((ℕ × ℕ) × (List ℕ × ℕ)) × List (List ℕ)) => (q, i))
      (by polytime) (by polytime)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × List ℕ) => subScaledMod p.1.1 p.2.1 p.1.2 p.2.2)
      (encProd (encProd encNat (encList encNat)) (encProd encNat (encList encNat)))
      (encList encNat) :=
    computableInPolyTime_subScaledMod.comp
      (g := fun p : (ℕ × List ℕ) × (ℕ × List ℕ) => (((p.1.1, p.2.1), p.1.2), p.2.2)) (by polytime)
  refine ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encProd encNat (encList encNat))
    (encB := encList encNat) (encL := encList (encProd encNat (encList encNat))) (encP := encNat)
    (par := fun ⟨⟨⟨q, _⟩, _⟩, _⟩ => q) (list := fun ⟨⟨_, ⟨row, _⟩⟩, inv⟩ => row.zip inv)
    (init := fun ⟨⟨⟨q, N⟩, ⟨_, i⟩⟩, _⟩ => (List.range N).map fun j => if j == i then 1 % q else 0)
    (step := fun q acc p => subScaledMod q p.1 acc p.2)
    (by polytime) (by polytime) he hstep
    (B := fun ⟨⟨⟨q, N⟩, _⟩, _⟩ => N * (2 * ((encNat q).length + 1) + 1)) (by growth_poly)
    fun ⟨⟨⟨q, N⟩, ⟨row, i⟩⟩, inv⟩ j _ => encList_subScaledMod_foldl_le q N i ((row.zip inv).take j)

private theorem computableInPolyTime_unitLowerInv {α : Type} {encIn : α ↪ List Bool}
    {q N : α → ℕ} {L : α → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hL : ComputableInPolyTime L encIn encMatNat) :
    ComputableInPolyTime (fun a => unitLowerInv (q a) (N a) (L a)) encIn encMatNat := by
  have hzipIdx : ComputableInPolyTime (fun a => (L a).zipIdx) encIn
      (encList (encProd (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp hL
  have hstep : ComputableInPolyTime
      (fun ⟨⟨⟨q, N⟩, inv⟩, ⟨row, i⟩⟩ =>
        let e := (List.range N).map fun j => if j == i then 1 % q else 0
        inv ++ [(row.zip inv).foldl (fun acc p => subScaledMod q p.1 acc p.2) e])
      (encProd (encProd (encProd encNat encUnary) encMatNat) (encProd (encList encNat) encUnary))
      encMatNat := by
    have _ : ComputableInPolyTime
        (fun ⟨⟨⟨q, N⟩, inv⟩, ⟨row, i⟩⟩ =>
          let e := (List.range N).map fun j => if j == i then 1 % q else 0
          (row.zip inv).foldl (fun acc p => subScaledMod q p.1 acc p.2) e)
        (encProd (encProd (encProd encNat encUnary) encMatNat) (encProd (encList encNat) encUnary))
        (encList encNat) :=
      unitLowerInv_inner_step_poly.comp
        (g := fun x : ((ℕ × ℕ) × List (List ℕ)) × (List ℕ × ℕ) => ((x.1.1, x.2), x.1.2))
        (by polytime)
    polytime
  have hNlen : PolyBounded (fun x => (encIn x).length) N := by
    simpa only [encUnary_apply, List.length_replicate] using hN.polyBounded_length
  have hqlen : PolyBounded (fun x => (encIn x).length) (fun a => (encNat (q a)).length) :=
    hq.polyBounded_length
  unfold unitLowerInv
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := encIn)
    (encA := encProd (encList encNat) encUnary) (encB := encMatNat)
    (encL := encList (encProd (encList encNat) encUnary)) (encP := encProd encNat encUnary)
    (par := fun a => (q a, N a)) (list := fun a => (L a).zipIdx) (init := fun _ => [])
    (step := fun p invRows rowIdx =>
      let e := (List.range p.2).map fun j => if j == rowIdx.2 then 1 % p.1 else 0
      invRows ++ [(rowIdx.1.zip invRows).foldl (fun acc r => subScaledMod p.1 r.1 acc r.2) e])
    (hq.prod hN) hzipIdx (.const []) hstep
    (growth := fun a => 2 * (N a * (2 * ((encNat (q a)).length + 1) + 1)) + 1)
    (by growth_poly) fun a invRows rowIdx _ => ?_
  set newRow := (rowIdx.1.zip invRows).foldl (fun acc r => subScaledMod (q a) r.1 acc r.2)
    ((List.range (N a)).map fun j => if j == rowIdx.2 then 1 % q a else 0)
  have hrowEnc : (encList encNat newRow).length ≤ N a * (2 * ((encNat (q a)).length + 1) + 1) :=
    encList_subScaledMod_foldl_le (q a) (N a) rowIdx.2 (rowIdx.1.zip invRows)
  have happ : (encMatNat (invRows ++ [newRow])).length =
      (encMatNat invRows).length + (2 * (encList encNat newRow).length + 1) := by
    change (encList (encList encNat) (invRows ++ [newRow])).length = _
    rw [encList_append, List.length_append]
    simp [encList, Cslib.Encoding.length_delimit, encMatNat]
  rw [happ]
  omega

private theorem computableInPolyTime_diagMat {α : Type} {encIn : α ↪ List Bool}
    {q N : α → ℕ} {ds : α → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hds : ComputableInPolyTime ds encIn (encList encNat)) :
    ComputableInPolyTime (fun a => diagMat (q a) (N a) (ds a)) encIn encMatNat := by
  have hrow : ComputableInPolyTime
      (fun ⟨⟨⟨q, N⟩, ds⟩, i⟩ =>
        (List.range N).map fun j => if i == j then ds.getD i 0 % q else 0)
      (encProd (encProd (encProd encNat encUnary) (encList encNat)) encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWith
      (by polytime : ComputableInPolyTime
        (fun ⟨⟨⟨q, ds⟩, i⟩, j⟩ => if i == j then ds.getD i 0 % q else 0)
        (encProd (encProd (encProd encNat (encList encNat)) encUnary) encUnary) encNat)
      (par := fun (⟨⟨⟨q, _⟩, ds⟩, i⟩ : ((ℕ × ℕ) × List ℕ) × ℕ) => ((q, ds), i))
      (by polytime) (by polytime)
  unfold diagMat
  exact ComputableInPolyTime.mapWith hrow ((hq.prod hN).prod hds)
    (ComputableInPolyTime.unary_range' hN)

private theorem computableInPolyTime_lduTriFactor (isLower : Bool)
    {α : Type} {encIn : α ↪ List Bool}
    {q N : α → ℕ} {raw : α → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hraw : ComputableInPolyTime raw encIn encMatNat) :
    ComputableInPolyTime (fun a => lduTriFactor isLower (q a) (N a) (raw a)) encIn encMatNat := by
  have hentry : ComputableInPolyTime
      (fun ⟨⟨⟨q, raw⟩, i⟩, j⟩ =>
        if (if isLower then decide (j < i) else decide (i < j)) then
          (raw.getD i []).getD j 0 % q
        else if j == i then 1 % q else 0)
      (encProd (encProd (encProd encNat encMatNat) encUnary) encUnary) encNat := by
    cases isLower <;> dsimp only <;> polytime
  have hrow : ComputableInPolyTime
      (fun ⟨⟨⟨q, N⟩, raw⟩, i⟩ =>
        (List.range N).map fun j =>
          if (if isLower then decide (j < i) else decide (i < j)) then
            (raw.getD i []).getD j 0 % q
          else if j == i then 1 % q else 0)
      (encProd (encProd (encProd encNat encUnary) encMatNat) encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWith hentry
      (par := fun (⟨⟨⟨q, _⟩, raw⟩, i⟩ : ((ℕ × ℕ) × List (List ℕ)) × ℕ) => ((q, raw), i))
      (by polytime) (by polytime)
  unfold lduTriFactor
  exact ComputableInPolyTime.mapWith hrow ((hq.prod hN).prod hraw)
    (ComputableInPolyTime.unary_range' hN)

private theorem computableInPolyTime_lduDiagList {α : Type} {encIn : α ↪ List Bool}
    {q N : α → ℕ} {raw : α → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hraw : ComputableInPolyTime raw encIn encMatNat) :
    ComputableInPolyTime (fun a => lduDiagList (q a) (N a) (raw a)) encIn (encList encNat) := by
  have hent : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ℕ =>
        let x := (p.1.2.getD p.2 []).getD p.2 0 % p.1.1
        if x == 0 then 1 % p.1.1 else x)
      (encProd (encProd encNat encMatNat) encUnary) encNat := by polytime
  unfold lduDiagList
  exact ComputableInPolyTime.mapWith hent (hq.prod hraw) (ComputableInPolyTime.unary_range' hN)

private theorem computableInPolyTime_lduFromRaw (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {N : α → ℕ} {raw : α → List (List ℕ)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hraw : ComputableInPolyTime raw encIn encMatNat) :
    ComputableInPolyTime (fun a => lduFromRaw (F.order (d a)) (N a) (raw a))
      encIn (encProd encMatNat encMatNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) encIn encNat := by polytime
  have hL := computableInPolyTime_lduTriFactor true hq hN hraw
  have hU := computableInPolyTime_lduTriFactor false hq hN hraw
  have hds := computableInPolyTime_lduDiagList hq hN hraw
  have hdsInv : ComputableInPolyTime
      (fun a => (lduDiagList (F.order (d a)) (N a) (raw a)).map (invModNat (F.order (d a))))
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith
      (F.computableInPolyTime_invModNat (d := Prod.fst) (x := Prod.snd) (by polytime) (by polytime))
      hd hds
  have hD := computableInPolyTime_diagMat hq hN hds
  have hDInv := computableInPolyTime_diagMat hq hN hdsInv
  have hLInv := computableInPolyTime_unitLowerInv hq hN hL
  have hUInv := computableInPolyTime_matTranspose hN
    (computableInPolyTime_unitLowerInv hq hN (computableInPolyTime_matTranspose hN hU))
  have hB := computableInPolyTime_matMulMod F hd hN
    (computableInPolyTime_matMulMod F hd hN hL hD) hU
  have hBStar := computableInPolyTime_matTranspose hN
    (computableInPolyTime_matMulMod F hd hN
      (computableInPolyTime_matMulMod F hd hN hUInv hDInv) hLInv)
  exact hB.prod hBStar

/-- `sampleDualBasis` is uniform strict PPT (unary `n` and `N`). -/
theorem isPPTOn_sampleDualBasis (F : PrimeOrderGroupFamily) {α : Type} {encIn : α ↪ List Bool}
    {n N : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn (encProd encMatNat encMatNat)
      (fun a => sampleDualBasis F (n a) (N a) (d a)) :=
  ((((F.isPPTOn_sampleExp hn hd).replicate hN).replicate hN).map_with
    (f := fun a raw => lduFromRaw (F.order (d a)) (N a) raw)
    (computableInPolyTime_lduFromRaw F (d := fun p => d p.1) (N := fun p => N p.1)
      (raw := Prod.snd) (by polytime) (by polytime) (by polytime))).congr
    fun _ => by simp [sampleDualBasis, PMF.map]

/-- Every dual basis `(BMat, BStarMat)` in the support of `sampleDualBasis F n N d` represents an
exact invertible dual pair `(B.val, dualMat B)` for some `B : GL (Fin N) (ZMod (F.order d))`. -/
theorem mem_support_sampleDualBasis (F : PrimeOrderGroupFamily) {n N : ℕ} {d : F.Desc}
    {BMat BStarMat : List (List ℕ)}
    (h : (BMat, BStarMat) ∈ (ProbComp.eval (sampleDualBasis F n N d)).support) :
    ∃ B : GL (Fin N) (ZMod (F.order d)),
      BMat = ofZModMat B.val ∧ BStarMat = ofZModMat (dualMat B) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  supp_cases h [sampleDualBasis] with ⟨raw, hraw, heq⟩
  obtain ⟨hlen, hrows⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hraw
  let R : Matrix (Fin N) (Fin N) (ZMod (F.order d)) := toZModMat (F.order d) N raw
  have hrawEq : raw = ofZModMat R := by
    refine List.ext_getElem (by simp [ofZModMat, hlen]) fun i hi _ => ?_
    obtain ⟨hrlen, hrmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp
      (hrows raw[i] (List.getElem_mem hi))
    refine List.ext_getElem (by simp [ofZModMat, hrlen]) fun j hj _ => ?_
    have hlt := F.lt_order_of_mem_support_sampleExp (hrmem _ (List.getElem_mem hj))
    simp only [R, ofZModMat, toZModMat, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hj,
      ZMod.val_natCast_of_lt hlt]
  rw [hrawEq, lduFromRaw_ofZModMat] at heq
  exact ⟨lduGL R, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩

/-- Helper lemma: `OracleComp.replicate k (F.sampleExp n d)` is within `k / 2 ^ n` of canonical
uniform residues in `Fin k → ZMod (F.order d)`. -/
theorem closeTo_replicate_sampleExp_ofFn (F : PrimeOrderGroupFamily) (n k : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d)))
      ((PMF.uniformOfFintype (Fin k → ZMod (F.order d))).map fun v => List.ofFn fun j => (v j).val)
      ((k : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) := by
  have h1 : CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hc := (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val
    have hL : ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        ZMod.val = ProbComp.eval (F.sampleExp n d) := by
      rw [PMF.map_comp]
      exact (PMF.map_congr_on_support _ _ id fun x hx =>
        ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hx)).trans (PMF.map_id _)
    rwa [hL] at hc
  have hiid := (h1.iid k).map List.ofFn
  rw [← ProbComp.eval_replicate_iid, PMF.iid_map, PMF.map_comp, PMF.iid_uniformOfFintype] at hiid
  refine hiid.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast k, ← ENNReal.coe_mul, mul_one_div]

/-- **Statistical closeness of `sampleDualBasis` to exact `Uniform(GL_N)`**:
the output of `sampleDualBasis F n N d` is within statistical distance `N ^ 2 / 2 ^ n + N / q`
of sampling `B ← Uniform(GL (Fin N) (ZMod q))` and outputting
`(ofZModMat B.val, ofZModMat (dualMat B))`. -/
theorem closeTo_sampleDualBasis_uniformGL (F : PrimeOrderGroupFamily) (n N : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (sampleDualBasis F n N d))
      ((PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).map fun B =>
        (ofZModMat B.val, ofZModMat (dualMat B)))
      (((N * N : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + (N : ℝ≥0) / (F.order d : ℝ≥0) : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hmat := ((closeTo_replicate_sampleExp_ofFn F n N d).iid N).map List.ofFn
  rw [← ProbComp.eval_replicate_iid, PMF.iid_map, PMF.map_comp, PMF.iid_uniformOfFintype] at hmat
  change CloseTo _
    ((PMF.uniformOfFintype (Matrix (Fin N) (Fin N) (ZMod (F.order d)))).map ofZModMat) _ at hmat
  have hstep1 := hmat.map (lduFromRaw (F.order d) N)
  rw [show (ProbComp.eval _).map (lduFromRaw (F.order d) N) =
      ProbComp.eval (sampleDualBasis F n N d) by simp [sampleDualBasis, PMF.map],
    PMF.map_comp, show lduFromRaw (F.order d) N ∘ ofZModMat =
      (fun B => (ofZModMat B.val, ofZModMat (dualMat B))) ∘ lduGL from
      funext lduFromRaw_ofZModMat, ← PMF.map_comp] at hstep1
  exact (hstep1.trans ((closeTo_map_lduGL_uniformGL (F.order d) N).map
    fun B => (ofZModMat B.val, ofZModMat (dualMat B)))).mono (le_of_eq <| by
      rw [← ENNReal.coe_natCast N, ← ENNReal.coe_mul, ← ENNReal.coe_add, Nat.cast_mul,
        mul_div_assoc])

end Cslib.Crypto.AdvancedEnc.IPFE
