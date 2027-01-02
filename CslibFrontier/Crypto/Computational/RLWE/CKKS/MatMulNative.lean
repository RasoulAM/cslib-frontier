/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Homomorphic CKKS Matrix Multiplication

Provides full-input polynomial-time native `List ℕ` and `List ℤ` realizations, exact semantic
equivalences, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the
depth-3 Jiang–Kim–Lauter–Song CKKS square matrix multiplication pipeline in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`, reusing `ckksSparseDiagLinearResidues`,
`ckksMulRescaleResidues`, `ctModSwitchResidues`, `ctAddResidues`, `encCtResidues`, and
`encKeySwitchKeyResidues` (background: [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[JiangKimLauterSong2018]):

1. **Named records and `enc_structure` encodings** (`CKKSMatMulLevelParams`,
   `CKKSMatMulKeysResidues`, `CKKSMatMulDiagsResidues`): bundle the level-indexed parameters
   `(b, q3, q2, q1, q0, ℓ3, ℓ2, ℓ1)`, evaluation keys `(rotTop, rotMid, rlk)`, and diagonal tables
   `(diagSigma, diagTau, diagPhi, diagPsi)` with canonical projections from `LeveledParams m`,
   `MatMulKeys`, and `MatMulDiags`.
2. **Rescaled sparse diagonal linear transform** (`sparseDiagLinearRescaleResidues`): composes
   `ctModSwitchResidues` with `ckksSparseDiagLinearResidues`. Agreement holds unconditionally when
   `m = 0 ∨ q ≤ 1 ∨ q' ≤ 1`, and requires `offsets` to enumerate `S` (and be `Nodup` when
   `S.Nonempty`) only when `m ≠ 0 ∧ 1 < q ∧ 1 < q'`.
3. **Depth-3 homomorphic matrix multiplication** (`ckksMatMulResidues`): inlines duplicate-free
   diagonal offset lists for `sigmaDiags`, `tauDiags`, `phiDiags`, and `psiDiags`, guards on
   `r = 0 ∨ d < r ∨ P.q0 = 0` so `r` stays binary (only `d` is unary), traverses `diags.diagPhi`
   and `diags.diagPsi` linearly with `List.zip`, and agrees unconditionally with `CKKS.ckksMatMul`
   for all `m, r, P, ℓ, hr : r * r = 2 ^ m / 2, keys, diags, ctA, ctB` (covering `r = 0`, `m = 0`,
   and every `q_i = 1`; on raw `CKKSMatMulLevelParams` inputs with any `q_i = 0`,
   `ckksMatMulResidues` collapses to `(List.replicate d 0, List.replicate d 0)`).
4. **End-to-end encrypt–matmul–decrypt pipeline and error bound**
   (`ckksMatMulEncryptDecryptResidues`, `ckksMatMulResidues_phase_and_error_le`): composes
   `ckksEncryptResidues` (twice), `ckksMatMulResidues`, and `ckksDecryptIntResidues` with exact
   agreement, uniform polynomial-time certificate, and end-to-end canonical-embedding error bound
   chaining `ckksMatMulResidues_eq` into `CKKS.ckksMatMul_phase_and_error_le`.

## Scope

All operations reuse `ckksEncryptResidues`, `ckksDecryptIntResidues`,
`ckksSparseDiagLinearResidues`, `ckksMulRescaleResidues`, `ctModSwitchResidues`, `ctAddResidues`,
`encCtResidues`, and `encKeySwitchKeyResidues` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. The three native domain records
use `enc_structure` (`encCKKSMatMulLevelParams`, `encCKKSMatMulKeysResidues`,
`encCKKSMatMulDiagsResidues`) with binary encodings for all moduli, gadget parameters, keys,
diagonals, and ciphertexts. In all three public evaluators, only ring degree `d` uses unary
`encUnary` (`r` is kept binary via `r = 0 ∨ d < r ∨ P.q0 = 0`, with exported `sigma`/`tau` offset
enumerators; the polynomial-time proof caps the range at `min d r`). `ckksMatMulResidues`
truncates its loop to the shortest of `r`, `diags.diagPhi.length`, and `diags.diagPsi.length`.
Underlying noise bounds, canonical-embedding
error arithmetic, and approximate decryption live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`, while
`ckksMatMulResidues_phase_and_error_le` lifts the phase-and-error bound onto the native output.

Registered in `CslibFrontierResults.Entries.CKKSMatMulNative` under `"ckks-matmul-native"`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSMatMulLevelParams`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSMatMulLevelParams`,
  `Cslib.Crypto.RLWE.CKKS.ckksMatMulLevelParams`: level-indexed parameter record, its
  `enc_structure` encoding, and projection from `LeveledParams m`.
* `Cslib.Crypto.RLWE.CKKS.CKKSMatMulKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSMatMulKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksMatMulKeysResidues`: evaluation-key residue bundle, its
  `enc_structure` encoding, and projection from `MatMulKeys`.
* `Cslib.Crypto.RLWE.CKKS.CKKSMatMulDiagsResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSMatMulDiagsResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksMatMulDiagsResidues`: diagonal table bundle, its `enc_structure`
  encoding, and projection from `MatMulDiags`.
* `Cslib.Crypto.RLWE.CKKS.sigmaDiagsList`, `Cslib.Crypto.RLWE.CKKS.tauDiagsList`,
  `Cslib.Crypto.RLWE.CKKS.phiDiagsList`, `Cslib.Crypto.RLWE.CKKS.psiDiagsList`: duplicate-free
  diagonal offset enumerators for `sigmaDiags`, `tauDiags`, `phiDiags`, and `psiDiags`.
* `Cslib.Crypto.RLWE.CKKS.sparseDiagLinearRescaleResidues`: native rescaled sparse diagonal linear
  transform reusing `ckksSparseDiagLinearResidues` and `ctModSwitchResidues`.
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulResidues`: native depth-3 homomorphic CKKS matrix
  multiplication with inlined offset enumerators, linear `List.zip` traversal, and
  `r = 0 ∨ d < r ∨ P.q0 = 0` guard.
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulEncryptDecryptResidues`: end-to-end native
  encrypt–matmul–decrypt pipeline composing `ckksEncryptResidues`, `ckksMatMulResidues`, and
  `ckksDecryptIntResidues`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.sigmaDiagsList_eq`, `Cslib.Crypto.RLWE.CKKS.tauDiagsList_eq`,
  `Cslib.Crypto.RLWE.CKKS.phiDiagsList_eq`, `Cslib.Crypto.RLWE.CKKS.psiDiagsList_eq`:
  duplicate-freeness and exact membership equivalences for the four diagonal offset enumerators.
* `Cslib.Crypto.RLWE.CKKS.sparseDiagLinearRescaleResidues_eq`: exact agreement with
  `sparseDiagLinearRescale` under `S.Nonempty → 1 < q → 1 < q' → offsets.Nodup` and
  `m ≠ 0 → 1 < q → 1 < q' → ...`.
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulResidues_eq`: unconditional exact agreement with
  `CKKS.ckksMatMul` (including `r = 0`, `m = 0`, and all `q_i = 1`).
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulEncryptDecryptResidues_eq`: unconditional exact agreement of
  `ckksMatMulEncryptDecryptResidues` with centered decryption phase after `CKKS.encrypt` and
  `CKKS.ckksMatMul`.
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulResidues_phase_and_error_le`: end-to-end canonical-embedding
  error bound for `ckksDecryptIntResidues` applied to `ckksMatMulResidues`, chaining
  `ckksMatMulResidues_eq` into `CKKS.ckksMatMul_phase_and_error_le`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_sigmaDiagsList`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_tauDiagsList`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_phiDiagsList`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_psiDiagsList`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_sparseDiagLinearRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMatMulResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMatMulEncryptDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222, ACM, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Named Native Records and `enc_structure` Encodings -/

/-- Level-indexed modulus and gadget-length parameters for depth-3 `ckksMatMul` from level
`ℓ + 3` down to level `ℓ`. -/
@[ext] structure CKKSMatMulLevelParams where
  /-- Gadget decomposition bit-width `P.b`. -/
  b : ℕ
  /-- Modulus at level `ℓ + 3`. -/
  q3 : ℕ
  /-- Modulus at level `ℓ + 2`. -/
  q2 : ℕ
  /-- Modulus at level `ℓ + 1`. -/
  q1 : ℕ
  /-- Output modulus at level `ℓ`. -/
  q0 : ℕ
  /-- Gadget length at level `ℓ + 3`. -/
  ℓ3 : ℕ
  /-- Gadget length at level `ℓ + 2`. -/
  ℓ2 : ℕ
  /-- Gadget length at level `ℓ + 1`. -/
  ℓ1 : ℕ
  deriving DecidableEq

/-- Binary encoding of `CKKSMatMulLevelParams` via `enc_structure`. -/
enc_structure encCKKSMatMulLevelParams : CKKSMatMulLevelParams where
  b : encNat, q3 : encNat, q2 : encNat, q1 : encNat, q0 : encNat,
  ℓ3 : encNat, ℓ2 : encNat, ℓ1 : encNat

/-- Canonical projection of `LeveledParams m` at base level `ℓ` to `CKKSMatMulLevelParams`. -/
@[expose] def ckksMatMulLevelParams {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) :
    CKKSMatMulLevelParams :=
  ⟨P.b, P.q (ℓ + 3), P.q (ℓ + 2), P.q (ℓ + 1), P.q ℓ,
    P.ksLen (ℓ + 3), P.ksLen (ℓ + 2), P.ksLen (ℓ + 1)⟩

/-- Native residue-list bundle of the evaluation keys for depth-3 `ckksMatMul`. -/
@[ext] structure CKKSMatMulKeysResidues where
  /-- Level-`ℓ + 3` rotation keys indexed by offset. -/
  rotTop : List (List (List ℕ × List ℕ))
  /-- Level-`ℓ + 2` rotation keys indexed by offset. -/
  rotMid : List (List (List ℕ × List ℕ))
  /-- Level-`ℓ + 1` relinearization key. -/
  rlk : List (List ℕ × List ℕ)
  deriving DecidableEq

/-- Binary encoding of `CKKSMatMulKeysResidues` via `enc_structure`. -/
enc_structure encCKKSMatMulKeysResidues : CKKSMatMulKeysResidues where
  rotTop : (encList encKeySwitchKeyResidues), rotMid : (encList encKeySwitchKeyResidues),
  rlk : encKeySwitchKeyResidues

/-- Canonical residue projection of `CKKS.MatMulKeys`. -/
@[expose] def ckksMatMulKeysResidues {m : ℕ} {P : LeveledParams m} {ℓ : ℕ}
    (keys : MatMulKeys P ℓ) : CKKSMatMulKeysResidues :=
  ⟨kskFamilyResidues keys.rotTop,
   kskFamilyResidues keys.rotMid,
   kskResidues keys.rlk⟩

/-- Native signed integer polynomial bundle of the four diagonal tables for `ckksMatMul`. -/
@[ext] structure CKKSMatMulDiagsResidues where
  /-- Signed coefficient lists for `diagSigma` indexed by offset. -/
  diagSigma : List (List ℤ)
  /-- Signed coefficient lists for `diagTau` indexed by offset. -/
  diagTau : List (List ℤ)
  /-- Signed coefficient lists for `diagPhi k` indexed by `k` then offset. -/
  diagPhi : List (List (List ℤ))
  /-- Signed coefficient lists for `diagPsi k` indexed by `k` then offset. -/
  diagPsi : List (List (List ℤ))
  deriving DecidableEq

/-- Binary encoding of `CKKSMatMulDiagsResidues` via `enc_structure`. -/
enc_structure encCKKSMatMulDiagsResidues : CKKSMatMulDiagsResidues where
  diagSigma : (encList (encList encIntBin)), diagTau : (encList (encList encIntBin)),
  diagPhi : (encList (encList (encList encIntBin))),
  diagPsi : (encList (encList (encList encIntBin)))

/-! ### 2. Duplicate-Free Offset Enumerators and Native Operations -/

/-- Canonical integer-coefficient projection of `CKKS.MatMulDiags`. -/
@[expose] def ckksMatMulDiagsResidues {m r : ℕ} (diags : MatMulDiags m r) :
    CKKSMatMulDiagsResidues :=
  ⟨List.ofFn fun δ => List.ofFn (diags.diagSigma δ).coeffs,
   List.ofFn fun δ => List.ofFn (diags.diagTau δ).coeffs,
   List.ofFn fun k => List.ofFn fun δ => List.ofFn (diags.diagPhi k δ).coeffs,
   List.ofFn fun k => List.ofFn fun δ => List.ofFn (diags.diagPsi k δ).coeffs⟩

/-- Duplicate-free offset list enumerating `sigmaDiags r`. -/
@[expose] def sigmaDiagsList (r : ℕ) : List ℕ :=
  List.range r ++ (List.range (r - 1)).map fun i => r * r - r + (i + 1)

/-- Duplicate-free offset list enumerating `tauDiags r`. -/
@[expose] def tauDiagsList (r : ℕ) : List ℕ :=
  (List.range r).map fun j => j * r

/-- Duplicate-free offset list enumerating `phiDiags r k`. -/
@[expose] def phiDiagsList (r k : ℕ) : List ℕ :=
  if k = 0 then [0] else [k, r * r - r + k]

/-- Duplicate-free singleton offset list enumerating `psiDiags r k`. -/
@[expose] def psiDiagsList (r k : ℕ) : List ℕ :=
  [k * r]

/-- Native rescaled sparse diagonal linear transform composing `ctModSwitchResidues` with
`ckksSparseDiagLinearResidues`. -/
@[expose] def sparseDiagLinearRescaleResidues (d q q' b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagPts : List (List ℤ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctModSwitchResidues q q' (ckksSparseDiagLinearResidues d q b ℓ offsets rotPows diagPts ct)

/-- Native depth-3 homomorphic CKKS matrix multiplication realizing `CKKS.ckksMatMul`: inlines the
four diagonal offset lists, guards on `r = 0 ∨ d < r ∨ P.q0 = 0` so `r` stays binary (only `d` is
unary), and walks `diags.diagPhi` and `diags.diagPsi` linearly with `List.zip`. -/
@[expose] def ckksMatMulResidues (d r : ℕ) (P : CKKSMatMulLevelParams)
    (keys : CKKSMatMulKeysResidues) (diags : CKKSMatMulDiagsResidues)
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let z := (List.replicate d 0, List.replicate d 0)
  if r = 0 ∨ d < r ∨ P.q0 = 0 then z
  else
    let ctA0 := sparseDiagLinearRescaleResidues d P.q3 P.q2 P.b P.ℓ3
      (List.range r ++ (List.range (r - 1)).map fun i => r * r - r + (i + 1))
      keys.rotTop diags.diagSigma ctA
    let ctB0 := sparseDiagLinearRescaleResidues d P.q3 P.q2 P.b P.ℓ3
      ((List.range r).map fun j => j * r) keys.rotTop diags.diagTau ctB
    ((List.range r).zip (diags.diagPhi.zip diags.diagPsi)).foldl
      (fun acc (k, (dPhi, dPsi)) =>
        let ctAk := sparseDiagLinearRescaleResidues d P.q2 P.q1 P.b P.ℓ2
          (if k = 0 then [0] else [k, r * r - r + k]) keys.rotMid dPhi ctA0
        let ctBk := sparseDiagLinearRescaleResidues d P.q2 P.q1 P.b P.ℓ2
          [k * r] keys.rotMid dPsi ctB0
        ctAddResidues P.q0 acc
          (ckksMulRescaleResidues d P.q1 P.q0 P.b P.ℓ1 keys.rlk ctAk ctBk)) z

/-- End-to-end native encrypt–matmul–decrypt pipeline: encrypts `(mA, eA)` and `(mB, eB)` under
`(sTop, aA)` and `(sTop, aB)` at level `ℓ + 3`, runs `ckksMatMulResidues`, and returns the
centered integer phase under `sOut` at level `ℓ`. -/
@[expose] def ckksMatMulEncryptDecryptResidues (d r : ℕ) (P : CKKSMatMulLevelParams)
    (keys : CKKSMatMulKeysResidues) (diags : CKKSMatMulDiagsResidues)
    (sTop sOut aA aB : List ℕ) (mA eA mB eB : List ℤ) : List ℤ :=
  let ctA := ckksEncryptResidues d P.q3 sTop aA mA eA
  let ctB := ckksEncryptResidues d P.q3 sTop aB mB eB
  let ctC := ckksMatMulResidues d r P keys diags ctA ctB
  ckksDecryptIntResidues d P.q0 sOut ctC

/-! ### 3. Offset Equivalences and Exact Semantic Equivalences -/

/-- `sigmaDiagsList r` is duplicate-free and enumerates `sigmaDiags r`. -/
theorem sigmaDiagsList_eq (r : ℕ) :
    (sigmaDiagsList r).Nodup ∧
      ∀ k, k ∈ sigmaDiagsList r ↔ ∃ hk : k < r * r, ⟨k, hk⟩ ∈ sigmaDiags r := by
  have hrr (hr : 2 ≤ r) : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr
  refine ⟨List.nodup_append.mpr ⟨List.nodup_range, List.nodup_range.map fun _ _ h => by omega,
    fun a ha b hb hab => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at ha hi
      have := hrr (by omega)
      omega⟩, fun k => by
    simp only [sigmaDiagsList, List.mem_append, List.mem_range, List.mem_map, sigmaDiags,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff]
    exact ⟨fun h => h.elim
        (fun hk => ⟨lt_of_lt_of_le hk (Nat.le_mul_self r), Or.inl ⟨⟨k, hk⟩, rfl⟩⟩)
        (fun ⟨i, hi, he⟩ => by
          have := hrr (by omega)
          exact ⟨by omega, Or.inr ⟨⟨i + 1, by omega⟩, Nat.succ_ne_zero i, he⟩⟩),
      fun ⟨_, h⟩ => h.elim (fun ⟨i, hi⟩ => Or.inl (hi ▸ i.isLt))
        (fun ⟨i, hne, hi⟩ => Or.inr ⟨i.val - 1, by omega,
          (congrArg (r * r - r + ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne))).trans hi⟩)⟩⟩

/-- `tauDiagsList r` is duplicate-free and enumerates `tauDiags r`. -/
theorem tauDiagsList_eq (r : ℕ) :
    (tauDiagsList r).Nodup ∧
      ∀ k, k ∈ tauDiagsList r ↔ ∃ hk : k < r * r, ⟨k, hk⟩ ∈ tauDiags r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [tauDiagsList]
  · refine ⟨List.nodup_range.map fun _ _ h => Nat.eq_of_mul_eq_mul_right hr h, fun k => ?_⟩
    simp only [tauDiagsList, List.mem_map, List.mem_range, tauDiags, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨j, hj, he⟩ => ⟨he ▸ Nat.mul_lt_mul_of_pos_right hj hr, ⟨j, hj⟩, he⟩,
      fun ⟨_, ⟨j, he⟩⟩ => ⟨j.val, j.isLt, he⟩⟩

/-- `phiDiagsList r k.val` is duplicate-free and enumerates `phiDiags r k`. -/
theorem phiDiagsList_eq (r : ℕ) (k : Fin r) :
    (phiDiagsList r k.val).Nodup ∧
      ∀ x, x ∈ phiDiagsList r k.val ↔ ∃ hx : x < r * r, ⟨x, hx⟩ ∈ phiDiags r k := by
  by_cases hk : k.val = 0
  · simp only [phiDiagsList, phiDiags, hk, ↓reduceIte, List.nodup_singleton, true_and,
      List.mem_singleton, Finset.mem_singleton, Fin.ext_iff]
    exact fun x => ⟨fun h => ⟨h ▸ Nat.mul_pos k.pos k.pos, h⟩, fun ⟨_, h⟩ => h⟩
  · have hlt := k.isLt
    have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    simp only [phiDiagsList, phiDiags, hk, ↓reduceIte, List.nodup_cons, List.nodup_nil,
      not_false_eq_true, and_true, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    exact ⟨by omega, fun x => ⟨fun h => h.elim (fun he => ⟨he ▸ lt_of_lt_of_le hlt
        (Nat.le_mul_self r), Or.inl he⟩) (fun he => ⟨by omega, Or.inr he⟩), fun ⟨_, h⟩ => h⟩⟩

/-- `psiDiagsList r k.val` is duplicate-free and enumerates `psiDiags r k`. -/
theorem psiDiagsList_eq (r : ℕ) (k : Fin r) :
    (psiDiagsList r k.val).Nodup ∧
      ∀ x, x ∈ psiDiagsList r k.val ↔ ∃ hx : x < r * r, ⟨x, hx⟩ ∈ psiDiags r k := by
  simp only [psiDiagsList, psiDiags, List.nodup_singleton, true_and, List.mem_singleton,
    Finset.mem_singleton, Fin.ext_iff]
  exact fun x => ⟨fun h => ⟨h ▸ Nat.mul_lt_mul_of_pos_right k.isLt k.pos, h⟩, fun ⟨_, h⟩ => h⟩

private theorem ctModSwitchResidues_zero_collapse {d q q' : ℕ} (p : List ℕ × List ℕ)
    (hp1 : p.1.length = d) (hp2 : p.2.length = d) (hdeg : q = 0 ∨ q' = 0 ∨ q' = 1) :
    ctModSwitchResidues q q' p = (List.replicate d 0, List.replicate d 0) := by
  have hval (x : ℤ) : ZMod.modulusSwitchResidue q q' x = 0 := by
    rcases hdeg with rfl | rfl | rfl
    · simp [ZMod.modulusSwitchResidue]
    · have hd : (q : ℤ) / (2 * (q : ℤ)) = 0 :=
        if hq : q = 0 then by simp [hq] else Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp [ZMod.modulusSwitchResidue, hd]
    · simp [ZMod.modulusSwitchResidue]
  exact Prod.ext
    (by simp [ctModSwitchResidues, List.map_congr_left (g := fun _ => 0) fun _ _ => hval _,
      List.map_const', hp1])
    (by simp [ctModSwitchResidues, List.map_congr_left (g := fun _ => 0) fun _ _ => hval _,
      List.map_const', hp2])

private theorem ctModSwitch_eq_rescale {m q q' : ℕ} (ct : Ciphertext (2 ^ m) q) :
    ciphertextModSwitch q' ct = rescale q q' ct :=
  Ciphertext.ext
    (Negacyclic.ext (funext fun _ => by simp [rescale_mask_coeffs, polyModSwitch_coeffs]))
    (Negacyclic.ext (funext fun _ => by simp [rescale_body_coeffs, polyModSwitch_coeffs]))

private theorem ckksSparseDiagLinear_m0_eq {q ℓ : ℕ} (b : ℕ)
    (offsets : List ℕ) (ct : Ciphertext 1 q) :
    ckksSparseDiagLinearResidues 1 q b ℓ offsets [] [] (ctResidues ct) = ([0], [0]) := by
  have hz (l : List ℕ) : negacyclicMulResidues 1 q [0] l = [0] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have hget := getD_negacyclicMulResidues 1 q [0] l 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      Nat.zero_lt_one, ↓reduceIte] at hget
    rw [hget]
    simp [mulZJet, Cslib.ForMathlib.Polynomial.CoeffList.mulJet,
      Cslib.ForMathlib.Polynomial.CoeffList.cauchyCoeff, List.range_succ]
  simp [ckksSparseDiagLinearResidues, ctMulConstResidues, hz]

/-- `sparseDiagLinearRescaleResidues` computes `ctResidues (sparseDiagLinearRescale ...)` for all
`m, q, q', b, ℓ : ℕ`, requiring `offsets.Nodup` only when `S.Nonempty ∧ 1 < q ∧ 1 < q'` and exact
membership only when `m ≠ 0 ∧ 1 < q ∧ 1 < q'`. -/
theorem sparseDiagLinearRescaleResidues_eq {m q q' ℓ : ℕ}
    (b : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (offsets : List ℕ) (hnd : S.Nonempty → 1 < q → 1 < q' → offsets.Nodup)
    (hmem : m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    sparseDiagLinearRescaleResidues (2 ^ m) q q' b ℓ offsets
        (kskFamilyResidues rotPow)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (ctResidues ct) =
      ctResidues (sparseDiagLinearRescale q q' b S rotPow diagPt ct) := by
  by_cases hdeg : q = 0 ∨ q' = 0 ∨ q' = 1
  · have hms (x : ZMod q) : ZMod.modulusSwitch q' x = 0 := by
      rcases hdeg with rfl | rfl | rfl
      · simp [ZMod.modulusSwitch]
      · simp [ZMod.modulusSwitch]
      · exact Subsingleton.elim _ 0
    rw [sparseDiagLinearRescaleResidues,
      ctModSwitchResidues_zero_collapse (d := 2 ^ m) _ (by simp [ckksSparseDiagLinearResidues])
        (by simp [ckksSparseDiagLinearResidues]) hdeg,
      show sparseDiagLinearRescale q q' b S rotPow diagPt ct = 0 from
        Ciphertext.ext (Negacyclic.ext (funext fun _ => by simp [sparseDiagLinearRescale, hms]))
          (Negacyclic.ext (funext fun _ => by simp [sparseDiagLinearRescale, hms])),
      ctResidues_zero]
  · have hq0 : q ≠ 0 := fun h => hdeg (Or.inl h)
    have hq'1 : 1 < q' := by omega
    by_cases hq1 : q = 1
    · rw [sparseDiagLinearRescaleResidues, sparseDiagLinearRescale,
        ckksSparseDiagLinearResidues_eq b S (fun _ => hq0) offsets
          (fun h => absurd hq1 h) (fun h => absurd hq1 h) rotPow diagPt ct,
        ctModSwitchResidues_eq, ctModSwitch_eq_rescale]
    · have hqgt1 : 1 < q := by omega
      by_cases hm0 : m = 0
      · subst hm0
        let : NeZero q := ⟨hq0⟩
        have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j _ => by
          have hj := j.isLt
          exact absurd hj (Nat.not_lt_zero _)
        rw [sparseDiagLinearRescaleResidues,
          show kskFamilyResidues rotPow = [] from rfl,
          show (List.ofFn fun j : Fin (2 ^ 0 / 2) => List.ofFn (diagPt j).coeffs) = [] from rfl,
          show ckksSparseDiagLinearResidues (2 ^ 0) q b ℓ offsets [] [] (ctResidues ct) =
            ([0], [0]) from ckksSparseDiagLinear_m0_eq b offsets ct,
          sparseDiagLinearRescale,
          show sparseDiagLinear b S rotPow diagPt ct = 0 from by
            subst hS
            exact Ciphertext.ext (by simp [sparseDiagLinear_mask])
              (by simp [sparseDiagLinear_body])]
        simpa [ctResidues_zero] using (ctModSwitchResidues_eq (q' := q')
          (0 : Ciphertext 1 q)).trans (congrArg ctResidues (ctModSwitch_eq_rescale (m := 0) 0))
      · have hnd' : q ≠ 1 → offsets.Nodup := fun _ => by
          by_cases hS : S.Nonempty
          · exact hnd hS hqgt1 hq'1
          · cases offsets with
            | nil => exact List.nodup_nil
            | cons k _ =>
              obtain ⟨_, hk⟩ := (hmem hm0 hqgt1 hq'1 k).mp (List.mem_cons_self ..)
              exact absurd (Finset.not_nonempty_iff_eq_empty.mp hS ▸ hk) (Finset.notMem_empty _)
        rw [sparseDiagLinearRescaleResidues, sparseDiagLinearRescale,
          ckksSparseDiagLinearResidues_eq b S (fun _ => hq0) offsets hnd'
            (fun _ => hmem hm0 hqgt1 hq'1) rotPow diagPt ct,
          ctModSwitchResidues_eq, ctModSwitch_eq_rescale]

private theorem sparseDiagLinearRescale_cast_eq {m r q q' ℓ : ℕ} (hr : r * r = 2 ^ m / 2)
    (b : ℕ) (S : Finset (Fin (r * r))) (offsets : List ℕ)
    (hoff : offsets.Nodup ∧ ∀ k, k ∈ offsets ↔ ∃ hk : k < r * r, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    sparseDiagLinearRescaleResidues (2 ^ m) q q' b ℓ offsets
        (kskFamilyResidues rotPow)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (ctResidues ct) =
      ctResidues (sparseDiagLinearRescale q q' b (castDiags hr S) rotPow diagPt ct) :=
  sparseDiagLinearRescaleResidues_eq b (castDiags hr S) offsets (fun _ _ _ => hoff.1)
    (fun _ _ _ k => (hoff.2 k).trans <| by
      simp only [castDiags, Finset.mem_map, Equiv.coe_toEmbedding, finCongr_apply, Fin.ext_iff,
        Fin.val_cast]
      exact ⟨fun ⟨hk, hmem⟩ => ⟨hr ▸ hk, ⟨k, hk⟩, hmem, rfl⟩,
        fun ⟨hk, x, hmem, hx⟩ =>
          ⟨hr.symm ▸ hk, (show x = ⟨k, hr.symm ▸ hk⟩ from Fin.ext hx) ▸ hmem⟩⟩)
    rotPow diagPt ct

private theorem foldl_ctAddResidues_ofFn {d q r : ℕ} [NeZero q]
    (prod : Fin r → Ciphertext d q) :
    ∀ (n : ℕ) (hn : n ≤ r),
      (List.ofFn fun j : Fin n => ctResidues (prod ⟨j.val, j.isLt.trans_le hn⟩)).foldl
        (ctAddResidues q) (List.replicate d 0, List.replicate d 0) =
      ctResidues ⟨∑ j : Fin n, (prod ⟨j.val, j.isLt.trans_le hn⟩).mask,
                  ∑ j : Fin n, (prod ⟨j.val, j.isLt.trans_le hn⟩).body⟩
  | 0, _ => by
    simp only [List.ofFn_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact (ctResidues_zero (d := d) (q := q)).symm
  | n + 1, hn => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [foldl_ctAddResidues_ofFn prod n (Nat.le_of_succ_le hn), ctAddResidues_eq]
    exact congrArg ctResidues (Ciphertext.ext (by simp [Fin.sum_univ_castSucc, Ciphertext.mask_add])
      (by simp [Fin.sum_univ_castSucc, Ciphertext.body_add]))

/-- `ckksMatMulResidues` agrees unconditionally with `CKKS.ckksMatMul` for all `m, r, P, ℓ`,
`hr : r * r = 2 ^ m / 2`, keys, diagonals, and ciphertexts (including `r = 0`, `m = 0`, and every
`q_i = 1`). -/
theorem ckksMatMulResidues_eq {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r)
    (ctA ctB : Ciphertext (2 ^ m) (P.q (ℓ + 3))) :
    ckksMatMulResidues (2 ^ m) r (ckksMatMulLevelParams P ℓ)
        (ckksMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
        (ctResidues ctA) (ctResidues ctB) =
      ctResidues (ckksMatMul P ℓ hr keys diags ctA ctB) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ckksMatMulResidues, true_or, ↓reduceIte, ckksMatMul, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact (ctResidues_zero (d := 2 ^ m) (q := P.q ℓ)).symm
  · have hrl : r ≤ 2 ^ m := (Nat.le_mul_self r).trans (by omega)
    have hq0 : P.q ℓ ≠ 0 := (P.q_pos ℓ).ne'
    let : NeZero (P.q ℓ) := ⟨hq0⟩
    have hA0 := sparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 2)) hr P.b (sigmaDiags r)
      (sigmaDiagsList r) (sigmaDiagsList_eq r) keys.rotTop diags.diagSigma ctA
    have hB0 := sparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 2)) hr P.b (tauDiags r)
      (tauDiagsList r) (tauDiagsList_eq r) keys.rotTop diags.diagTau ctB
    have hrange : List.range r = List.ofFn (fun k : Fin r => k.val) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    have hprod (k : Fin r) := by
      have hAk := sparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 1)) hr P.b (phiDiags r k)
        (phiDiagsList r k.val) (phiDiagsList_eq r k) keys.rotMid (diags.diagPhi k)
        (sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
          (castDiags hr (sigmaDiags r)) keys.rotTop diags.diagSigma ctA)
      have hBk := sparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 1)) hr P.b (psiDiags r k)
        (psiDiagsList r k.val) (psiDiagsList_eq r k) keys.rotMid (diags.diagPsi k)
        (sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
          (castDiags hr (tauDiags r)) keys.rotTop diags.diagTau ctB)
      dsimp only [phiDiagsList, psiDiagsList] at hAk hBk
      exact (congrArg₂ (ckksMulRescaleResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
        (kskResidues keys.rlk)) hAk hBk).trans
        (ckksMulRescaleResidues_eq P.b keys.rlk _ _)
    rw [ckksMatMulResidues,
      ite_eq_right (by simp [hr0, Nat.not_lt.mpr hrl, ckksMatMulLevelParams, hq0])]
    dsimp only [ckksMatMulLevelParams, ckksMatMulKeysResidues, ckksMatMulDiagsResidues]
    dsimp only [sigmaDiagsList, tauDiagsList] at hA0 hB0
    rw [hA0, hB0, hrange, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
      ← List.foldl_map, List.map_ofFn]
    simpa only [Function.comp_def, hprod, Fin.eta, ckksMatMul, mulRescaleWith,
      materializeCiphertext_eq] using foldl_ctAddResidues_ofFn (q := P.q ℓ) _ r le_rfl

/-- `ckksMatMulEncryptDecryptResidues` agrees unconditionally with encrypting `mA, mB` at level
`ℓ + 3` under `sTop`, running `CKKS.ckksMatMul`, and taking the centered integer phase at level `ℓ`
under independent `sOut` (for all `m, r, P, ℓ, hr : r * r = 2 ^ m / 2`, keys, diagonals, secrets
`sTop, sOut`, masks, plaintexts, and errors). -/
theorem ckksMatMulEncryptDecryptResidues_eq {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r)
    (sTop : Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
    (sOut : Negacyclic (ZMod (P.q ℓ)) (2 ^ m))
    (aA aB : Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
    (mA eA mB eB : Negacyclic ℤ (2 ^ m)) :
    ckksMatMulEncryptDecryptResidues (2 ^ m) r (ckksMatMulLevelParams P ℓ)
        (ckksMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
        (polyResidues sTop.coeffs) (polyResidues sOut.coeffs)
        (polyResidues aA.coeffs) (polyResidues aB.coeffs)
        (List.ofFn mA.coeffs) (List.ofFn eA.coeffs)
        (List.ofFn mB.coeffs) (List.ofFn eB.coeffs) =
      List.ofFn (centerLiftPoly
        ((ckksMatMul P ℓ hr keys diags
            (encrypt sTop aA mA eA)
            (encrypt sTop aB mB eB)).phase sOut)).coeffs := by
  dsimp only [ckksMatMulEncryptDecryptResidues]
  rw [show (ckksMatMulLevelParams P ℓ).q3 = P.q (ℓ + 3) from rfl,
      show (ckksMatMulLevelParams P ℓ).q0 = P.q ℓ from rfl,
      ckksEncryptResidues_eq (fun _ => (P.q_pos (ℓ + 3)).ne'),
      ckksEncryptResidues_eq (fun _ => (P.q_pos (ℓ + 3)).ne'),
      ckksMatMulResidues_eq P ℓ hr keys diags,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos ℓ).ne')]

/-- End-to-end phase and canonical-embedding error bound for the native residue output of
`ckksDecryptIntResidues` applied to `ckksMatMulResidues`, chaining `ckksMatMulResidues_eq` and
`ckksDecryptIntResidues_eq` into `CKKS.ckksMatMul_phase_and_error_le`. -/
theorem ckksMatMulResidues_phase_and_error_le {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic ℤ (2 ^ m))
    (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r) {ε_diag M_A M_B E_A E_B : ℝ}
    (hkeys : ValidMatMulKeys P ℓ hr s keys) (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (ctA ctB : Ciphertext (2 ^ m) (P.q (ℓ + 3))) (vA vB : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ)
    (hphA : 0 < r → ctA.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) vA)
    (hphB : 0 < r → ctB.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) vB)
    (hMA : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hMB : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hEA : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) vA j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A)
    (hEB : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) vB j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec B ((finCongr hr).symm j)‖ ≤ E_B) :
    ∃ vC : Negacyclic ℤ (2 ^ m),
      ckksDecryptIntResidues (2 ^ m) (P.q ℓ) (polyResidues (castPoly (q := P.q ℓ) s).coeffs)
          (ckksMatMulResidues (2 ^ m) r (ckksMatMulLevelParams P ℓ)
            (ckksMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
            (ctResidues ctA) (ctResidues ctB)) =
        List.ofFn (centerLiftPoly (castPoly (q := P.q ℓ) vC)).coeffs ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vC j -
          (P.Δ ℓ : ℂ) * matToVec (A * B) ((finCongr hr).symm j)‖ ≤
          ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag := by
  obtain ⟨vC, hphC, hEC⟩ := ckksMatMul_phase_and_error_le P ℓ hr s keys diags hkeys hdiags
    ctA ctB vA vB A B hphA hphB hMA hMB hEA hEB
  refine ⟨vC, ?_, hEC⟩
  rw [ckksMatMulResidues_eq P ℓ hr keys diags,
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos ℓ).ne'), hphC]

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `sigmaDiagsList` is computable in uniform polynomial time with unary `r`. -/
@[fun_prop]
theorem computableInPolyTime_sigmaDiagsList {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => sigmaDiagsList (r x)) enc (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (r x)).map id) enc (encList encNat) := by
    realize_ppt
  have h2 : ComputableInPolyTime
      (fun x => (List.range (r x - 1)).map fun i => r x * r x - r x + (i + 1))
      enc (encList encNat) := by realize_ppt
  exact ((ComputableInPolyTime.listAppend encNat).comp (h1.prod h2)).of_enc_eq fun x => by
    simp [sigmaDiagsList]

/-- `tauDiagsList` is computable in uniform polynomial time with unary `r`. -/
@[fun_prop]
theorem computableInPolyTime_tauDiagsList {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => tauDiagsList (r x)) enc (encList encNat) := by
  realize_ppt [tauDiagsList]

/-- `phiDiagsList` is computable in uniform polynomial time with binary `r` and `k`. -/
@[fun_prop]
theorem computableInPolyTime_phiDiagsList {α : Type} {enc : α ↪ List Bool} {r k : α → ℕ}
    (hr : ComputableInPolyTime r enc encNat) (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => phiDiagsList (r x) (k x)) enc (encList encNat) := by
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (k x = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime (fun _ => ([0] : List ℕ)) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => [k x, r x * r x - r x + k x])
      enc (encList encNat))).of_enc_eq fun x => by
    by_cases h0 : k x = 0 <;> simp [phiDiagsList, h0]

/-- `psiDiagsList` is computable in uniform polynomial time with binary `r` and `k`. -/
@[fun_prop]
theorem computableInPolyTime_psiDiagsList {α : Type} {enc : α ↪ List Bool} {r k : α → ℕ}
    (hr : ComputableInPolyTime r enc encNat) (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => psiDiagsList (r x) (k x)) enc (encList encNat) := by
  realize_ppt [psiDiagsList]

/-- `sparseDiagLinearRescaleResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `q'`, `b`, `ℓ`, `offsets`, rotation keys, diagonal polynomials, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_sparseDiagLinearRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List ℕ × List ℕ))} {diagPts : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => sparseDiagLinearRescaleResidues (d x) (q x) (q' x) (b x) (ℓ x) (offsets x)
        (rotPows x) (diagPts x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_ctModSwitchResidues hq hq'
    (computableInPolyTime_ckksSparseDiagLinearResidues hd hq hb hℓ hoff hrot hdiag hct)

/-- `ckksMatMulResidues` is computable in uniform polynomial time with unary `d` and binary `r`,
`P`, `keys`, `diags`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_ckksMatMulResidues {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} {P : α → CKKSMatMulLevelParams}
    {keys : α → CKKSMatMulKeysResidues} {diags : α → CKKSMatMulDiagsResidues}
    {ctA ctB : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hP : ComputableInPolyTime P enc encCKKSMatMulLevelParams)
    (hkeys : ComputableInPolyTime keys enc encCKKSMatMulKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSMatMulDiagsResidues)
    (hctA : ComputableInPolyTime ctA enc encCtResidues)
    (hctB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksMatMulResidues (d x) (r x) (P x) (keys x) (diags x) (ctA x) (ctB x))
      enc encCtResidues := by
  let rCap (x : α) := min (d x) (r x)
  let q0p (x : α) := if (P x).q0 = 0 then 1 else (P x).q0
  let z (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
  let ctA0 (x : α) := sparseDiagLinearRescaleResidues (d x) (P x).q3 (P x).q2 (P x).b (P x).ℓ3
    (sigmaDiagsList (rCap x)) (keys x).rotTop (diags x).diagSigma (ctA x)
  let ctB0 (x : α) := sparseDiagLinearRescaleResidues (d x) (P x).q3 (P x).q2 (P x).b (P x).ℓ3
    (tauDiagsList (rCap x)) (keys x).rotTop (diags x).diagTau (ctB x)
  have hrCap : ComputableInPolyTime rCap enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hd hr
  have hq0p : ComputableInPolyTime q0p enc encNat := by realize_ppt [q0p]
  have hq0p_pos (x : α) : 0 < q0p x := by
    by_cases h : (P x).q0 = 0 <;> simp [q0p, h, Nat.pos_of_ne_zero]
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd enc encCtResidues) encCtResidues)
    (encA := encProd encNat
      (encProd (encList (encList encIntBin)) (encList (encList encIntBin))))
    (encB := encCtResidues) (par := fun x => ((x, ctA0 x), ctB0 x))
    (list := fun x => (List.range (rCap x)).zip ((diags x).diagPhi.zip (diags x).diagPsi))
    (init := z)
    (step := fun p acc e =>
      ctAddResidues (q0p p.1.1) acc
        (ckksMulRescaleResidues (d p.1.1) (P p.1.1).q1 (q0p p.1.1) (P p.1.1).b (P p.1.1).ℓ1
          (keys p.1.1).rlk
          (sparseDiagLinearRescaleResidues (d p.1.1) (P p.1.1).q2 (P p.1.1).q1 (P p.1.1).b
            (P p.1.1).ℓ2 (phiDiagsList (r p.1.1) e.1) (keys p.1.1).rotMid e.2.1 p.1.2)
          (sparseDiagLinearRescaleResidues (d p.1.1) (P p.1.1).q2 (P p.1.1).q1 (P p.1.1).b
            (P p.1.1).ℓ2 (psiDiagsList (r p.1.1) e.1) (keys p.1.1).rotMid e.2.2 p.2)))
    (by
      have := computableInPolyTime_sigmaDiagsList hrCap
      have := computableInPolyTime_tauDiagsList hrCap
      realize_ppt [ctA0, ctB0])
    (by
      have := ComputableInPolyTime.range_binary' hrCap
      realize_ppt)
    (by realize_ppt)
    (by
      have := @computableInPolyTime_phiDiagsList
      have := @computableInPolyTime_psiDiagsList
      realize_ppt)
    (fun x acc => acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ v ∈ acc.1, v < q0p x) ∧ (∀ v ∈ acc.2, v < q0p x))
    (fun x => ⟨by simp [z], by simp [z],
      fun _ hv => List.eq_of_mem_replicate hv ▸ hq0p_pos x,
      fun _ hv => List.eq_of_mem_replicate hv ▸ hq0p_pos x⟩)
    (fun x acc _ _ hinv =>
      ctAddResidues_bounds (d x) (q0p x) (fun _ => (hq0p_pos x).ne') acc _ ⟨hinv.1, hinv.2.1⟩)
    (by growth_poly [(by simpa [encUnary_apply] using hd.polyBounded_length :
      PolyBounded (fun x => (enc x).length) d), hq0p.polyBounded_length])
    (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q0p x) acc hinv)
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime
      (fun x => decide (r x = 0 ∨ d x < r x ∨ (P x).q0 = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime z enc encCtResidues) hfold).of_enc_eq fun x => by
    by_cases hg : r x = 0 ∨ d x < r x ∨ (P x).q0 = 0
    · simp [ckksMatMulResidues, hg, z]
    · push Not at hg
      simp [ckksMatMulResidues, hg.1, Nat.not_lt.mpr hg.2.1, hg.2.2,
        Nat.min_eq_right hg.2.1, q0p, ctA0, ctB0, z, rCap, sigmaDiagsList, tauDiagsList,
        phiDiagsList, psiDiagsList]

/-- `ckksMatMulEncryptDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `r`, `P`, `keys`, `diags`, secrets, masks, plaintexts, and errors. -/
@[fun_prop]
theorem computableInPolyTime_ckksMatMulEncryptDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} {P : α → CKKSMatMulLevelParams}
    {keys : α → CKKSMatMulKeysResidues} {diags : α → CKKSMatMulDiagsResidues}
    {sTop sOut aA aB : α → List ℕ} {mA eA mB eB : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hP : ComputableInPolyTime P enc encCKKSMatMulLevelParams)
    (hkeys : ComputableInPolyTime keys enc encCKKSMatMulKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSMatMulDiagsResidues)
    (hsTop : ComputableInPolyTime sTop enc (encList encNat))
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (haA : ComputableInPolyTime aA enc (encList encNat))
    (haB : ComputableInPolyTime aB enc (encList encNat))
    (hmA : ComputableInPolyTime mA enc (encList encIntBin))
    (heA : ComputableInPolyTime eA enc (encList encIntBin))
    (hmB : ComputableInPolyTime mB enc (encList encIntBin))
    (heB : ComputableInPolyTime eB enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksMatMulEncryptDecryptResidues (d x) (r x) (P x) (keys x) (diags x)
        (sTop x) (sOut x) (aA x) (aB x) (mA x) (eA x) (mB x) (eB x))
      enc (encList encIntBin) := by
  unfold ckksMatMulEncryptDecryptResidues
  realize_ppt

/-! ### 5. Closed Boundary and Separation Witnesses -/

-- Heavy m = 3, r = 2 and q_i = 1 level witnesses live in CslibFrontierTests/Crypto/CKKS.lean.

-- Boundary agreements: m = 0 / r = 0, r = 1 / m = 1, and q_i = 0 collapse.
private example :
    let mkP (m : ℕ) : LeveledParams m :=
      ⟨fun _ => 5, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       3, fun _ => 1, fun _ => by decide, 0, 0, 0⟩
    let k0 : MatMulKeys (mkP 0) 0 := ⟨fun j => j.elim0, fun j => j.elim0, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let d0 : MatMulDiags 0 0 := ⟨fun j => j.elim0, fun j => j.elim0,
      fun k => k.elim0, fun k => k.elim0⟩
    let k1 : MatMulKeys (mkP 1) 0 :=
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let d1 : MatMulDiags 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩
    let pZero : List CKKSMatMulLevelParams :=
      [⟨3, 0, 17, 13, 11, 2, 2, 2⟩, ⟨3, 19, 0, 13, 11, 2, 2, 2⟩,
       ⟨3, 19, 17, 0, 11, 2, 2, 2⟩, ⟨3, 19, 17, 13, 0, 2, 2, 2⟩]
    let kList : CKKSMatMulKeysResidues :=
      ⟨[[([1, 2], [3, 4])]], [[([2, 1], [4, 3])]], [([1, 0], [0, 1])]⟩
    let dList : CKKSMatMulDiagsResidues :=
      ⟨[[1, 0]], [[0, 1]], [[[1, -1]]], [[[-1, 1]]]⟩
    ckksMatMulResidues 1 0 (ckksMatMulLevelParams (mkP 0) 0) (ckksMatMulKeysResidues k0)
        (ckksMatMulDiagsResidues d0) (ctResidues (0 : Ciphertext 1 5))
        (ctResidues (0 : Ciphertext 1 5)) =
      ctResidues (ckksMatMul (mkP 0) 0 rfl k0 d0 0 0) ∧
    ckksMatMulResidues 2 1 (ckksMatMulLevelParams (mkP 1) 0) (ckksMatMulKeysResidues k1)
        (ckksMatMulDiagsResidues d1) (ctResidues (0 : Ciphertext 2 5))
        (ctResidues (0 : Ciphertext 2 5)) =
      ctResidues (ckksMatMul (mkP 1) 0 rfl k1 d1 0 0) ∧
    (∀ P ∈ pZero, ckksMatMulResidues 2 1 P kList dList ([1, 2], [3, 4]) ([2, 1], [4, 3]) =
      ([0, 0], [0, 0])) := by
  intro mkP k0 d0 k1 d1 pZero kList dList
  exact ⟨ckksMatMulResidues_eq (mkP 0) 0 rfl k0 d0 0 0,
    ckksMatMulResidues_eq (mkP 1) 0 rfl k1 d1 0 0, by decide +kernel⟩

-- Boundary agreements for sparseDiagLinearRescaleResidues at q ∈ {0,1}, q' ∈ {0,1}, S = ∅, m = 0.
private example :
    let S0 : Finset (Fin (2 ^ 1 / 2)) := {⟨0, by decide⟩}
    let rot1 (q : ℕ) : Fin (2 ^ 1 / 2) → KeySwitchKey 2 q 1 := fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    let dp1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ 2 := fun _ => 0
    (∀ (q q' : ℕ), q ≤ 1 ∨ q' ≤ 1 → ∀ (offsets : List ℕ) (ct : Ciphertext 2 q),
      sparseDiagLinearRescaleResidues 2 q q' 2 1 offsets (kskFamilyResidues (rot1 q))
          (List.ofFn fun j => List.ofFn (dp1 j).coeffs) (ctResidues ct) =
        ctResidues (sparseDiagLinearRescale q q' 2 S0 (rot1 q) dp1 ct)) ∧
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [] (kskFamilyResidues (rot1 5))
        (List.ofFn fun j => List.ofFn (dp1 j).coeffs) (ctResidues (0 : Ciphertext 2 5)) =
      ctResidues (sparseDiagLinearRescale 5 3 2 ∅ (rot1 5) dp1 0) ∧
    sparseDiagLinearRescaleResidues 1 5 3 2 1 [0] [] [] (ctResidues (0 : Ciphertext 1 5)) =
      ctResidues (sparseDiagLinearRescale 5 3 2 (∅ : Finset (Fin (2 ^ 0 / 2)))
        (fun j => (j.elim0 : KeySwitchKey 1 5 1)) (fun j => j.elim0) 0) := by
  intro S0 rot1 dp1
  exact ⟨fun q q' hq offsets ct =>
      sparseDiagLinearRescaleResidues_eq 2 S0 offsets (fun _ _ _ => by omega)
        (fun _ _ _ => by omega) (rot1 q) dp1 ct,
    sparseDiagLinearRescaleResidues_eq 2 ∅ [] (fun h => absurd h Finset.not_nonempty_empty)
      (fun _ _ _ k => by simp) (rot1 5) dp1 0,
    sparseDiagLinearRescaleResidues_eq 2 ∅ [0] (fun h => absurd h Finset.not_nonempty_empty)
      (fun h => absurd rfl h) (fun j => (j.elim0 : KeySwitchKey 1 5 1)) (fun j => j.elim0) 0⟩

-- Concrete ≠ separations for hnd (duplicate [0, 0]) and hmem (missing []) at m = 1, q = 5, q' = 3.
private example :
    let rot : List (List (List ℕ × List ℕ)) := [[([1, 2], [3, 4])]]
    let dp : List (List ℤ) := [[2, 0]]
    let ct : List ℕ × List ℕ := ([0, 1], [1, 0])
    let p : Fin 1 → Negacyclic (ZMod 5) 2 := fun _ => Negacyclic.ofCoeffs ![1, 2]
    let p' : Fin 1 → Negacyclic (ZMod 5) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let ksk : Fin 1 → KeySwitchKey 2 5 1 := fun _ => ⟨![⟨p 0, p' 0⟩]⟩
    let dpt : Fin 1 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![2, 0]
    let ct' : Ciphertext 2 5 := ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]⟩
    let S0 : Finset (Fin (2 ^ 1 / 2)) := {⟨0, by decide⟩}
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [] rot dp ct = ([0, 0], [0, 0]) ∧
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [0] rot dp ct =
      ctResidues (sparseDiagLinearRescale 5 3 2 S0 ksk dpt ct') ∧
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [0, 0] rot dp ct = ([2, 1], [0, 2]) ∧
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [] rot dp ct ≠
      ctResidues (sparseDiagLinearRescale 5 3 2 S0 ksk dpt ct') ∧
    sparseDiagLinearRescaleResidues 2 5 3 2 1 [0, 0] rot dp ct ≠
      ctResidues (sparseDiagLinearRescale 5 3 2 S0 ksk dpt ct') := by
  intro rot dp ct p p' ksk dpt ct' S0
  have hspec : sparseDiagLinearRescaleResidues 2 5 3 2 1 [0] rot dp ct =
      ctResidues (sparseDiagLinearRescale 5 3 2 S0 ksk dpt ct') := by
    simpa [rot, dp, ct, ksk, dpt, ct', p, p', kskFamilyResidues, kskResidues, ctResidues,
      polyResidues, List.ofFn_succ, List.ofFn_zero, show (1 : ZMod 5).val = 1 by decide,
      show (2 : ZMod 5).val = 2 by decide, show (3 : ZMod 5).val = 3 by decide,
      show (4 : ZMod 5).val = 4 by decide] using
      sparseDiagLinearRescaleResidues_eq (m := 1) (q := 5) (q' := 3) (ℓ := 1) 2 S0 [0]
        (fun _ _ _ => by decide) (fun _ _ _ k => by simp [S0]) ksk dpt ct'
  have h0 : sparseDiagLinearRescaleResidues 2 5 3 2 1 [] rot dp ct = ([0, 0], [0, 0]) := by decide
  have h1 : sparseDiagLinearRescaleResidues 2 5 3 2 1 [0] rot dp ct = ([2, 2], [0, 2]) := by decide
  have h2 : sparseDiagLinearRescaleResidues 2 5 3 2 1 [0, 0] rot dp ct = ([2, 1], [0, 2]) := by
    decide
  refine ⟨h0, hspec, h2, ?_, ?_⟩
  · rw [← hspec, h0, h1]
    decide
  · rw [← hspec, h2, h1]
    decide

-- Pinned non-degenerate m = 1, r = 1, d = 2 witness for ckksMatMulEncryptDecryptResidues with
-- modulus chain q_i = 5 * 2 ^ i (5 ∣ 40) and independent secrets sTop ≠ sOut, linked to _eq.
private example :
    let P : LeveledParams 1 :=
      ⟨fun i => 5 * 2 ^ i, fun i => by positivity,
       fun _ => 2, fun _ => by norm_num,
       fun i => (by
         push_cast [pow_succ]
         field_simp),
       3, fun i => i + 1,
       fun i => (Nat.mul_le_mul_right (2 ^ i) (show 5 ≤ 2 ^ 3 by decide)).trans (by
         rw [← pow_add, add_comm]
         exact Nat.pow_le_pow_right (by decide) (by omega)),
       0, 0, 0⟩
    let kTop : Fin 1 → KeySwitchKey 2 40 4 :=
      fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩⟩
    let kMid : Fin 1 → KeySwitchKey 2 20 3 :=
      fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![4, 3]⟩⟩
    let rlk : KeySwitchKey 2 10 2 :=
      ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩⟩
    let keys : MatMulKeys P 0 := ⟨kTop, kMid, rlk⟩
    let diags : MatMulDiags 1 1 :=
      ⟨fun _ => Negacyclic.ofCoeffs ![1, 0], fun _ => Negacyclic.ofCoeffs ![1, 1],
       fun _ _ => Negacyclic.ofCoeffs ![1, 0], fun _ _ => Negacyclic.ofCoeffs ![0, 1]⟩
    let sTop : Negacyclic (ZMod 40) 2 := Negacyclic.ofCoeffs ![1, 2]
    let sOut : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 4]
    let aA : Negacyclic (ZMod 40) 2 := Negacyclic.ofCoeffs ![2, 1]
    let aB : Negacyclic (ZMod 40) 2 := Negacyclic.ofCoeffs ![1, 3]
    let mA : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 1]
    let eA : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let mB : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    let eB : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let out := ckksMatMulEncryptDecryptResidues 2 1 (ckksMatMulLevelParams P 0)
      (ckksMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
      (polyResidues sTop.coeffs) (polyResidues sOut.coeffs)
      (polyResidues aA.coeffs) (polyResidues aB.coeffs)
      (List.ofFn mA.coeffs) (List.ofFn eA.coeffs) (List.ofFn mB.coeffs) (List.ofFn eB.coeffs)
    out = [-1, 2] ∧ out ≠ [0, 0] ∧
    out = List.ofFn (centerLiftPoly
      ((ckksMatMul P 0 rfl keys diags (encrypt sTop aA mA eA)
        (encrypt sTop aB mB eB)).phase sOut)).coeffs := by
  intro P kTop kMid rlk keys diags sTop sOut aA aB mA eA mB eB out
  have hval : out = [-1, 2] := by
    simp only [out, P, kTop, kMid, rlk, keys, diags, sTop, sOut, aA, aB, mA, eA, mB, eB,
      ckksMatMulLevelParams, ckksMatMulKeysResidues, ckksMatMulDiagsResidues,
      kskFamilyResidues, kskResidues, ctResidues, polyResidues, List.ofFn_succ,
      List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul,
      show (0 : ZMod 10).val = 0 by decide, show (1 : ZMod 10).val = 1 by decide,
      show (2 : ZMod 20).val = 2 by decide, show (4 : ZMod 20).val = 4 by decide,
      show (1 : ZMod 40).val = 1 by decide, show (2 : ZMod 40).val = 2 by decide,
      show (3 : ZMod 40).val = 3 by decide, show (3 : ZMod 5).val = 3 by decide]
    decide +kernel
  have hne : out ≠ [0, 0] := by
    rw [hval]
    decide
  exact ⟨hval, hne,
    ckksMatMulEncryptDecryptResidues_eq P 0 rfl keys diags sTop sOut aA aB mA eA mB eB⟩

end Cslib.Crypto.RLWE.CKKS
