/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMulNative
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinearNative
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.MatMul
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key Depth-3 CKKS Matrix Multiplication

Provides full-input polynomial-time native residue-list realizations, semantic equivalences under
zero-collapse guards, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses,
and active, boundary, and guard-separation witnesses for multi-key sparse diagonal linear
transforms and Jiang–Kim–Lauter–Song depth-3 multi-key CKKS square matrix multiplication in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMul.lean`, reusing `mkRotStepResidues`,
`encMKRotKeyTable`, `mkAddResidues`, `mkMulConstResidues`, `mkRescaleResidues`,
`mkCKKSMulRescaleResidues`, `mkPartialsZip`, `mkCombineResidues`, `kskFamilyResidues`,
`encIntPolyList`, `encMKCtResidues_length_le_of_bounds`, `CKKSMatMulLevelParams`,
`CKKSMatMulDiagsResidues`, and `sigma/tau/phi/psiDiagsList` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [CheonKimKimSong2017],
[JiangKimLauterSong2018]):

1. **Named evaluation-key record and `enc_structure` encoding** (`MKMatMulKeysResidues`):
   bundles per-party evaluation keys `(rotTop, rotMid, a', rks)` (using `kskFamilyResidues` for
   rotation-key families) with canonical projection from `MKMatMulKeys`, reusing
   `CKKSMatMulLevelParams` and `CKKSMatMulDiagsResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMulNative.lean`.
2. **Core multi-key sparse diagonal and matrix-multiplication evaluators**
   (`mkSparseDiagLinearResidues`, `mkSparseDiagLinearRescaleResidues`, `mkMatMulResidues`):
   short-circuit empty offset lists and degenerate degree/modulus cases (`d ≤ 1`, `q = 1`, and
   `q ≤ 1 ∨ q' ≤ 1` when rescaling), compose `mkRotStepResidues`, `mkMulConstResidues`,
   `mkRescaleResidues`, and `mkCKKSMulRescaleResidues`, reuse `sigmaDiagsList`, `tauDiagsList`,
   `phiDiagsList`, and `psiDiagsList` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMulNative.lean`, and traverse
   `diagPhi`/`diagPsi` linearly via `List.zip`.
3. **End-to-end distributed-combine pipelines** (`mkSparseDiagLinearCombineResidues`,
   `mkSparseDiagLinearRescaleCombineResidues`, `mkMatMulCombineResidues`): compose the three core
   evaluators with `mkPartialsZip` and `mkCombineResidues` at the output modulus.

## Scope

All native definitions are computable and reuse `MKCtResidues`, `encMKCtResidues`,
`MKRelinKeyResidues`, `encMKRelinKeyResidues`, `encMKRotKeyTable`, `encPolyVecResidues`,
`encIntPolyList`, `kskFamilyResidues`, `CKKSMatMulLevelParams`, `CKKSMatMulDiagsResidues`, and
`sigma/tau/phi/psiDiagsList` from
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinearNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMulNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. Only the ring degree `d` uses
unary `encUnary`. Party count `n` is derived from `ct.masks.length`, `r` stays binary via the
`r = 0 ∨ d < r ∨ P.q0 = 0` guard in `mkMatMulResidues` (short-circuiting `d < r` before walking
`List.range r`; the polynomial-time proof caps the range at `min d r`), and all moduli,
scale `η`, gadget parameters, offsets, keys, diagonals, ciphertexts,
and smudging noise lists use binary encodings (`encNat` / `encIntBin`). In `mkMatMulResidues`, raw
inputs with `r = 0`, `d < r`, or `P.q0 = 0` return the zero ciphertext of mask count
`ctA.masks.length` and degree `d`, and the inner loop truncates to the shortest of `r`,
`diags.diagPhi.length`, and `diags.diagPsi.length`.

All six `computableInPolyTime_*` theorems are unconditional. Agreement guards:
* `mkSparseDiagLinearResidues_eq`: `S.Nonempty → 0 < q`, `S.Nonempty → 1 < q → offsets.Nodup`, and
  `m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`.
* `mkSparseDiagLinearRescaleResidues_eq`: `S.Nonempty → 1 < q → 1 < q' → offsets.Nodup` and
  `m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`.
* `mkMatMulResidues_eq`: unconditional for all `n, m, r, P, ℓ, hr : r * r = 2 ^ m / 2`, keys,
  diagonals, and ciphertexts (including `r = 0`, `r = 1`, `m = 0`, `n = 0`, and every `q_i = 1`).
* `mkSparseDiagLinearCombineResidues_eq`: `(S.Nonempty ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`,
  `S.Nonempty → 1 < q → offsets.Nodup`, and
  `m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`.
* `mkSparseDiagLinearRescaleCombineResidues_eq`: `(n ≠ 0 ∧ η ≠ 0) → 0 < q'`,
  `S.Nonempty → 1 < q → 1 < q' → offsets.Nodup`, and
  `m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`.
* `mkMatMulCombineResidues_eq`: unconditional for all `n, m, r, η, P, ℓ, hr : r * r = 2 ^ m / 2`,
  keys, diagonals, ciphertexts, secrets, and smudging noise.

Noise bounds, canonical-embedding error bounds, and proper-coalition smudging simulation live in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMul.lean`. All 12 public theorems are
registered in `CslibFrontierResults.Entries.MultiKeyMatMulNative`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKMatMulKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKMatMulKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkMatMulKeysResidues`: multi-key evaluation-key bundle, binary
  `enc_structure` encoding, and projection from `MKMatMulKeys` via `kskFamilyResidues`.
* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkMatMulResidues`: native residue-list realizations of
  `mkSparseDiagLinear`, `mkSparseDiagLinearRescale`, and `mkMatMul`.
* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescaleCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkMatMulCombineResidues`: end-to-end distributed partial-decryption
  and combine pipelines reusing `mkPartialsZip` and `mkCombineResidues`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkMatMulResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescaleCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkMatMulCombineResidues_eq`: semantic equivalences on canonical
  residue projections.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSparseDiagLinearResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSparseDiagLinearRescaleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkMatMulResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSparseDiagLinearCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSparseDiagLinearRescaleCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkMatMulCombineResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222, ACM, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Turing.MultiTapeTM

/-! ### 1. Named Evaluation-Key Record and `enc_structure` Encoding -/

/-- Native residue-list bundle of multi-key evaluation keys for depth-3 `mkMatMul`. -/
@[ext] structure MKMatMulKeysResidues where
  /-- Per-party rotation-key table at level `ℓ + 3` indexed by offset then party. -/
  rotTop : List (List (List (List ℕ × List ℕ)))
  /-- Per-party rotation-key table at level `ℓ + 2` indexed by offset then party. -/
  rotMid : List (List (List (List ℕ × List ℕ)))
  /-- Level-`ℓ + 1` CRS mask vector `a'`. -/
  a' : List (List ℕ)
  /-- Per-party level-`ℓ + 1` multi-key relinearization keys. -/
  rks : List MKRelinKeyResidues

/-- Binary encoding of `MKMatMulKeysResidues` via `enc_structure`. -/
enc_structure encMKMatMulKeysResidues : MKMatMulKeysResidues where
  rotTop : encMKRotKeyTable, rotMid : encMKRotKeyTable,
  a' : encPolyVecResidues, rks : (encList encMKRelinKeyResidues)

/-- Canonical residue projection of `MKMatMulKeys`, using `kskFamilyResidues` for rotation-key
families. -/
@[expose] def mkMatMulKeysResidues {n m : ℕ} {P : LeveledParams m} {ℓ : ℕ}
    (keys : MKMatMulKeys n P ℓ) : MKMatMulKeysResidues :=
  ⟨List.ofFn fun j => kskFamilyResidues (keys.rotTop j),
   List.ofFn fun j => kskFamilyResidues (keys.rotMid j),
   polyVecResidues fun i => (keys.a' i).coeffs,
   List.ofFn fun i => mkRelinKeyResidues (keys.rks i)⟩

/-! ### 2. Native Sparse Diagonal, MatMul, and Distributed-Combine Operations -/

/-- Native residue-list realization of `mkSparseDiagLinear`: short-circuits `offsets = []`, `d ≤ 1`,
or `q = 1` to the zero ciphertext, applies `mkRotStepResidues` and `mkMulConstResidues` for each
offset in `offsets`, and sums masks and body componentwise via `mkSumCtResidues`. -/
@[expose] def mkSparseDiagLinearResidues (d q b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List ℤ)) (ct : MKCtResidues) : MKCtResidues :=
  let zero := List.replicate d 0
  let z : MKCtResidues := ⟨List.replicate ct.masks.length zero, zero⟩
  if offsets.isEmpty || d ≤ 1 || q = 1 then z
  else
    let terms := offsets.map fun k =>
      let dp := (diagPts.getD k []).map fun c => (c % (q : ℤ)).toNat
      mkMulConstResidues d q dp (mkRotStepResidues d q b ℓ k (rotPows.getD k []) ct)
    mkSumCtResidues d q ct.masks.length terms

/-- Native residue-list realization of `mkSparseDiagLinearRescale`: short-circuits `offsets = []`,
`d ≤ 1`, `q ≤ 1`, or `q' ≤ 1` to the zero ciphertext and otherwise composes
`mkRescaleResidues q q'` with `mkSparseDiagLinearResidues`. -/
@[expose] def mkSparseDiagLinearRescaleResidues (d q q' b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List ℤ)) (ct : MKCtResidues) : MKCtResidues :=
  let zero := List.replicate d 0
  if offsets.isEmpty || d ≤ 1 || q ≤ 1 || q' ≤ 1 then
    ⟨List.replicate ct.masks.length zero, zero⟩
  else mkRescaleResidues q q' (mkSparseDiagLinearResidues d q b ℓ offsets rotPows diagPts ct)

/-- Native depth-3 multi-key packed CKKS matrix multiplication realizing `mkMatMul`: reuses the
four promoted diagonal offset enumerators, guards on `r = 0 ∨ d < r ∨ P.q0 = 0` so `r` stays binary
(only `d` is unary), traverses `diags.diagPhi` and `diags.diagPsi` linearly with `List.zip`, and
sums the `mkCKKSMulRescaleResidues` products with `mkAddResidues`. -/
@[expose] def mkMatMulResidues (d r : ℕ) (P : CKKSMatMulLevelParams)
    (keys : MKMatMulKeysResidues) (diags : CKKSMatMulDiagsResidues)
    (ctA ctB : MKCtResidues) : MKCtResidues :=
  let zero := List.replicate d 0
  let z : MKCtResidues := ⟨List.replicate ctA.masks.length zero, zero⟩
  if r = 0 ∨ d < r ∨ P.q0 = 0 then z
  else
    let ctA0 := mkSparseDiagLinearRescaleResidues d P.q3 P.q2 P.b P.ℓ3
      (sigmaDiagsList r) keys.rotTop diags.diagSigma ctA
    let ctB0 := mkSparseDiagLinearRescaleResidues d P.q3 P.q2 P.b P.ℓ3
      (tauDiagsList r) keys.rotTop diags.diagTau ctB
    ((List.range r).zip (diags.diagPhi.zip diags.diagPsi)).foldl
      (fun acc (k, dPhi, dPsi) =>
        let ctAk := mkSparseDiagLinearRescaleResidues d P.q2 P.q1 P.b P.ℓ2
          (phiDiagsList r k) keys.rotMid dPhi ctA0
        let ctBk := mkSparseDiagLinearRescaleResidues d P.q2 P.q1 P.b P.ℓ2
          (psiDiagsList r k) keys.rotMid dPsi ctB0
        mkAddResidues P.q0 acc
          (mkCKKSMulRescaleResidues d P.q1 P.q0 P.b P.ℓ1 keys.a' keys.rks ctAk ctBk)) z

/-- End-to-end native multi-key sparse diagonal linear transform followed by `η`-scaled partial
decryption and `mkCombineResidues`. -/
@[expose] def mkSparseDiagLinearCombineResidues (d q η b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List (List ℕ × List ℕ)))) (diagPts : List (List ℤ))
    (ct : MKCtResidues) (s : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let lin := mkSparseDiagLinearResidues d q b ℓ offsets rotPows diagPts ct
  mkCombineResidues d q lin (mkPartialsZip d q η lin s eSm)

/-- End-to-end native rescaled multi-key sparse diagonal linear transform followed by `η`-scaled
partial decryption and `mkCombineResidues` at output modulus `q'`. -/
@[expose] def mkSparseDiagLinearRescaleCombineResidues (d q q' η b ℓ : ℕ) (offsets : List ℕ)
    (rotPows : List (List (List (List ℕ × List ℕ)))) (diagPts : List (List ℤ))
    (ct : MKCtResidues) (s : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let lin := mkSparseDiagLinearRescaleResidues d q q' b ℓ offsets rotPows diagPts ct
  mkCombineResidues d q' lin (mkPartialsZip d q' η lin s eSm)

/-- End-to-end native depth-3 multi-key CKKS matrix multiplication followed by `η`-scaled partial
decryption and `mkCombineResidues` at output modulus `P.q0`. -/
@[expose] def mkMatMulCombineResidues (d r η : ℕ) (P : CKKSMatMulLevelParams)
    (keys : MKMatMulKeysResidues) (diags : CKKSMatMulDiagsResidues)
    (ctA ctB : MKCtResidues) (s : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctC := mkMatMulResidues d r P keys diags ctA ctB
  mkCombineResidues d P.q0 ctC (mkPartialsZip d P.q0 η ctC s eSm)

/-! ### 3. Private Semantic Helpers -/

private theorem mkCtResidues_zero_eq {n d q : ℕ} :
    mkCtResidues (⟨fun _ => 0, 0⟩ : MKCiphertext n d q) =
      ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ :=
  MKCtResidues.ext
    (by simp [mkCtResidues, polyVecResidues, polyResidues_zero, List.ofFn_const])
    (by simp [mkCtResidues, polyResidues_zero])

private theorem mkCombine_zero_eq {n d : ℕ}
    (s : Fin n → Negacyclic (ZMod 0) d) (eSm : Fin n → Negacyclic ℤ d) :
    mkCombineResidues d 0 ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩
        (mkPartialsZip d 0 0 ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩
          (polyVecResidues fun i => (s i).coeffs) (List.ofFn fun i => List.ofFn (eSm i).coeffs)) =
      polyResidues (mkCombine (⟨fun _ => 0, 0⟩ : MKCiphertext n d 0)
        fun i => mkPartial 0 (⟨fun _ => 0, 0⟩ : MKCiphertext n d 0) i (s i) (eSm i)).coeffs := by
  have hpad0 : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
    padResidues_eq_replicate_zero d 0 _ fun _ h => List.eq_of_mem_replicate h
  have hmul0 (l : List ℕ) : negacyclicMulResidues d 0 (List.replicate d 0) l =
      List.replicate d 0 :=
    negacyclicMulResidues_zero_of_or d 0 _ l (.inl fun _ h => List.eq_of_mem_replicate h)
  have hps : mkPartialsZip d 0 0 ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩
      (polyVecResidues fun i => (s i).coeffs) (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.replicate n (List.replicate d 0) :=
    List.ext_getElem (by simp [mkPartialsZip, polyVecResidues]) fun i hi _ => by
      simp [mkPartialsZip, mkPartialResidues, ThresholdFHE.partialScaledResidues,
        polyVecResidues, hpad0, hmul0, addResidues]
  rw [hps, mkCombineResidues, ThresholdFHE.combineResidues,
    foldl_addResidues_replicate_zero d 0 _ fun _ h => List.eq_of_mem_replicate h,
    hpad0, subResidues_replicate_zero]
  simp [mkCombine, mkPartial, ThresholdFHE.partialScaled, polyResidues_zero]

/-! ### 4. Semantic Equivalences -/

/-- `mkSparseDiagLinearResidues` agrees with `mkSparseDiagLinear` whenever
`S.Nonempty → 0 < q`, `S.Nonempty → 1 < q → offsets.Nodup`, and
`m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`. -/
theorem mkSparseDiagLinearResidues_eq {n m q ℓ : ℕ} (b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (offsets : List ℕ)
    (hq : S.Nonempty → 0 < q) (hnd : S.Nonempty → 1 < q → offsets.Nodup)
    (hmem : m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    mkSparseDiagLinearResidues (2 ^ m) q b ℓ offsets
        (List.ofFn fun j => kskFamilyResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (mkCtResidues ct) =
      mkCtResidues (mkSparseDiagLinear b ℓ S rotPow diagPt ct) := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [show S = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun j _ => absurd j.isLt (by omega),
      show mkSparseDiagLinear b ℓ ∅ rotPow diagPt ct = ⟨fun _ => 0, 0⟩ by simp [mkSparseDiagLinear],
      mkCtResidues_zero_eq]
    simp [mkSparseDiagLinearResidues, mkCtResidues, polyVecResidues]
  by_cases hq1 : q = 1
  · subst hq1
    rw [show mkSparseDiagLinear b ℓ S rotPow diagPt ct = ⟨fun _ => 0, 0⟩ from
      MKCiphertext.ext (funext fun _ => Negacyclic.ext (funext fun _ => Subsingleton.elim _ 0))
        (Negacyclic.ext (funext fun _ => Subsingleton.elim _ 0)), mkCtResidues_zero_eq]
    simp [mkSparseDiagLinearResidues, mkCtResidues, polyVecResidues]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [List.eq_nil_iff_forall_not_mem.mpr fun k hk =>
      Finset.notMem_empty _ ((hmem hm0 hq1 k).mp hk).2,
      show mkSparseDiagLinear b ℓ ∅ rotPow diagPt ct = ⟨fun _ => 0, 0⟩ by simp [mkSparseDiagLinear],
      mkCtResidues_zero_eq]
    simp [mkSparseDiagLinearResidues, mkCtResidues, polyVecResidues]
  have hqpos : 0 < q := hq hSne
  have : NeZero q := ⟨hqpos.ne'⟩
  have hmem' := hmem hm0 hq1
  have hd1 : ¬(2 ^ m ≤ 1) := not_le.mpr (Nat.one_lt_pow hm0 (by decide))
  have hperm : offsets.Perm ((S.sort (· ≤ ·)).map Fin.val) :=
    (List.perm_ext_iff_of_nodup (hnd hSne (by omega))
      ((S.sort_nodup (· ≤ ·)).map fun _ _ h => Fin.ext h)).mpr fun k => (hmem' k).trans
      ⟨fun ⟨hk, hs⟩ => List.mem_map.mpr ⟨⟨k, hk⟩, (S.mem_sort _).mpr hs, rfl⟩, fun hm =>
        let ⟨j, hj, he⟩ := List.mem_map.mp hm
        ⟨he ▸ j.isLt, (Fin.ext he : j = ⟨k, he ▸ j.isLt⟩) ▸ (S.mem_sort _).mp hj⟩⟩
  have hoff_ne : offsets.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr
    ⟨hSne.choose.val, (hmem' _).mpr ⟨hSne.choose.isLt, hSne.choose_spec⟩⟩
  let term (j : Fin (2 ^ m / 2)) :=
    (mkRotStep b ℓ j.val (rotPow j) ct).mulConst (castPoly (q := q) (diagPt j))
  let f : Fin offsets.length → MKCiphertext n (2 ^ m) q :=
    fun i => term ⟨offsets[i], ((hmem' offsets[i]).mp (List.getElem_mem i.isLt)).1⟩
  have hat : (List.ofFn f).Perm ((S.sort (· ≤ ·)).map term) := by
    have hp := hperm.map fun k => if hk : k < 2 ^ m / 2 then term ⟨k, hk⟩ else ⟨fun _ => 0, 0⟩
    rw [show offsets.map _ = List.ofFn f from List.ext_getElem (by simp) fun i hi _ => by
      rw [List.getElem_map, List.getElem_ofFn,
        dite_eq_left ((hmem' _).mp (List.getElem_mem (by simpa using hi))).1]
      rfl, List.map_map] at hp
    exact hp.trans <| List.Perm.of_eq <| List.map_congr_left fun j _ => by simp [j.isLt]
  simp only [mkSparseDiagLinearResidues, hoff_ne, decide_eq_false hd1, decide_eq_false hq1,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (mkCtResidues ct).masks.length = n by simp [mkCtResidues, polyVecResidues]]
  rw [show offsets.map _ = List.ofFn (fun i => mkCtResidues (f i)) from
      List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_ofFn, f, mkRotStepResidues_eq b _ (fun _ _ =>
          hqpos), List.getD_ofFn_of_lt _ ((hmem' _).mp (List.getElem_mem (by simpa using hi))).1,
          intResidues_castPoly (fun _ => hqpos), mkMulConstResidues_eq (fun _ => hqpos)]
        rfl, mkSumCtResidues_ofFn f]
  simp only [mkCtResidues, mkSparseDiagLinear, hSne.ne_empty, ↓reduceIte, Vector.getElem_ofFn,
    Fin.eta, materializePoly_eq, List.map_map, Function.comp_def]
  exact MKCtResidues.ext
    (congrArg List.ofFn <| funext fun p => congrArg (polyResidues ∘ Negacyclic.coeffs) <| by
      simpa only [List.map_ofFn, List.map_map, Function.comp_def, List.sum_ofFn, term] using
        (hat.map fun t => t.masks p).sum_eq)
    (congrArg (polyResidues ∘ Negacyclic.coeffs) <| by
      simpa only [List.map_ofFn, List.map_map, Function.comp_def, List.sum_ofFn, term] using
        (hat.map MKCiphertext.body).sum_eq)

/-- `mkSparseDiagLinearRescaleResidues` agrees with `mkSparseDiagLinearRescale` whenever
`S.Nonempty → 1 < q → 1 < q' → offsets.Nodup` and
`m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`. -/
theorem mkSparseDiagLinearRescaleResidues_eq {n m q q' ℓ : ℕ} (b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (offsets : List ℕ)
    (hnd : S.Nonempty → 1 < q → 1 < q' → offsets.Nodup)
    (hmem : m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    mkSparseDiagLinearRescaleResidues (2 ^ m) q q' b ℓ offsets
        (List.ofFn fun j => kskFamilyResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (mkCtResidues ct) =
      mkCtResidues (mkSparseDiagLinearRescale q q' b ℓ S rotPow diagPt ct) := by
  by_cases hdeg : q ≤ 1 ∨ q' ≤ 1
  · have hms (x : ZMod q) : ZMod.modulusSwitch q' x = 0 := by
      rcases hdeg with hq | hq'
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
        · simp [ZMod.modulusSwitch]
        · rw [Subsingleton.elim x 0]
          simp [ZMod.modulusSwitch]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq' with rfl | rfl
        · simp [ZMod.modulusSwitch]
        · exact Subsingleton.elim _ 0
    have hzero : mkSparseDiagLinearRescale q q' b ℓ S rotPow diagPt ct = ⟨fun _ => 0, 0⟩ := by
      dsimp only [mkSparseDiagLinearRescale]
      split_ifs
      · rfl
      · exact MKCiphertext.ext (funext fun _ => Negacyclic.ext (funext fun _ => by
          simp only [materializePoly_eq, mkRescale, Vector.getElem_ofFn, hms]
          rfl))
          (Negacyclic.ext (funext fun _ => by
            simp only [materializePoly_eq, mkRescale, hms]
            rfl))
    rw [hzero, mkCtResidues_zero_eq]
    rcases hdeg with hq | hq'
    · simp [mkSparseDiagLinearRescaleResidues, hq, mkCtResidues, polyVecResidues]
    · simp [mkSparseDiagLinearRescaleResidues, hq', mkCtResidues, polyVecResidues]
  · push Not at hdeg
    obtain ⟨hqgt1, hq'gt1⟩ := hdeg
    by_cases hm0 : m = 0
    · subst hm0
      have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j _ =>
        absurd j.isLt (Nat.not_lt_zero _)
      subst hS
      rw [show mkSparseDiagLinearRescale q q' b ℓ ∅ rotPow diagPt ct = ⟨fun _ => 0, 0⟩ by
        simp [mkSparseDiagLinearRescale], mkCtResidues_zero_eq]
      simp [mkSparseDiagLinearRescaleResidues, mkCtResidues, polyVecResidues]
    · rcases S.eq_empty_or_nonempty with rfl | hSne
      · have hnil : offsets = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
          obtain ⟨_, h⟩ := (hmem hm0 hqgt1 hq'gt1 k).mp hk
          exact Finset.notMem_empty _ h
        subst hnil
        simpa [mkSparseDiagLinearRescaleResidues, mkSparseDiagLinearRescale, mkCtResidues,
          polyVecResidues] using (mkCtResidues_zero_eq (n := n) (d := 2 ^ m) (q := q')).symm
      · have hne : offsets.isEmpty = false := by
          cases offsets with
          | nil =>
            have := (hmem hm0 hqgt1 hq'gt1 hSne.choose.val).mpr ⟨hSne.choose.isLt, hSne.choose_spec⟩
            exact absurd this List.not_mem_nil
          | cons _ _ => rfl
        have hd1 : ¬(2 ^ m ≤ 1) := by
          have : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
          omega
        have hlin := mkSparseDiagLinearResidues_eq b S offsets (fun _ => by omega)
          (fun hS _ => hnd hS hqgt1 hq'gt1) (fun hm _ => hmem hm hqgt1 hq'gt1) rotPow diagPt ct
        simp only [mkSparseDiagLinearRescaleResidues, hne, decide_eq_false hd1,
          decide_eq_false (by omega : ¬q ≤ 1), decide_eq_false (by omega : ¬q' ≤ 1),
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, mkSparseDiagLinearRescale, hSne.ne_empty,
          hlin, mkRescaleResidues_eq]
        exact congrArg mkCtResidues (MKCiphertext.ext
          (funext fun _ => Negacyclic.ext (funext fun _ => by simp [materializePoly_eq]))
          (Negacyclic.ext (funext fun _ => by simp [materializePoly_eq])))

private theorem mkSparseDiagLinearRescale_cast_eq {n m r q q' ℓ : ℕ} (hr : r * r = 2 ^ m / 2)
    (b : ℕ) (S : Finset (Fin (r * r))) (offsets : List ℕ)
    (hoff : offsets.Nodup ∧ ∀ k, k ∈ offsets ↔ ∃ hk : k < r * r, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    mkSparseDiagLinearRescaleResidues (2 ^ m) q q' b ℓ offsets
        (List.ofFn fun j => kskFamilyResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (mkCtResidues ct) =
      mkCtResidues (mkSparseDiagLinearRescale q q' b ℓ (castDiags hr S) rotPow diagPt ct) :=
  mkSparseDiagLinearRescaleResidues_eq b (castDiags hr S) offsets (fun _ _ _ => hoff.1)
    (fun _ _ _ k => (hoff.2 k).trans <| by
      simp only [castDiags, Finset.mem_map, Equiv.coe_toEmbedding, finCongr_apply, Fin.ext_iff,
        Fin.val_cast]
      exact ⟨fun ⟨hk, hm⟩ => ⟨hr ▸ hk, ⟨k, hk⟩, hm, rfl⟩,
        fun ⟨hk, x, hm, hx⟩ => ⟨hr.symm ▸ hk, (show x = ⟨k, hr.symm ▸ hk⟩ from Fin.ext hx) ▸ hm⟩⟩)
    rotPow diagPt ct

private theorem foldl_mkAddResidues_ofFn {n d q r : ℕ} (hq : d ≠ 0 → 0 < q)
    (prod : Fin r → MKCiphertext n d q) :
    ∀ (k : ℕ) (hk : k ≤ r),
      (List.ofFn fun j : Fin k => mkCtResidues (prod ⟨j.val, j.isLt.trans_le hk⟩)).foldl
        (mkAddResidues q) (mkCtResidues (⟨fun _ => 0, 0⟩ : MKCiphertext n d q)) =
      mkCtResidues ⟨fun p => ∑ j : Fin k, (prod ⟨j.val, j.isLt.trans_le hk⟩).masks p,
                    ∑ j : Fin k, (prod ⟨j.val, j.isLt.trans_le hk⟩).body⟩
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [foldl_mkAddResidues_ofFn hq prod k (Nat.le_of_succ_le hk), mkAddResidues_eq hq]
    exact congrArg mkCtResidues (MKCiphertext.ext
      (funext fun _ => by simp [MKCiphertext.add, Fin.sum_univ_castSucc])
      (by simp [MKCiphertext.add, Fin.sum_univ_castSucc]))

/-- Unconditional semantic equivalence for `mkMatMulResidues` against `mkMatMul` for all
`n, m, r, P, ℓ, hr : r * r = 2 ^ m / 2`, keys, diagonals, and ciphertexts (including `r = 0`,
`r = 1`, `m = 0`, `n = 0`, and every `q_i = 1`). -/
theorem mkMatMulResidues_eq {n m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (keys : MKMatMulKeys n P ℓ) (diags : MatMulDiags m r)
    (ctA ctB : MKCiphertext n (2 ^ m) (P.q (ℓ + 3))) :
    mkMatMulResidues (2 ^ m) r (ckksMatMulLevelParams P ℓ)
        (mkMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
        (mkCtResidues ctA) (mkCtResidues ctB) =
      mkCtResidues (mkMatMul P ℓ hr keys diags ctA ctB) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mkMatMulResidues, true_or, ↓reduceIte, mkMatMul, Finset.univ_eq_empty,
      Finset.sum_empty, materializePoly_eq]
    simpa [mkCtResidues, polyVecResidues] using
      (mkCtResidues_zero_eq (n := n) (d := 2 ^ m) (q := P.q ℓ)).symm
  · have hrl : r ≤ 2 ^ m := (Nat.le_mul_self r).trans (by omega)
    have hq0 : P.q ℓ ≠ 0 := (P.q_pos ℓ).ne'
    have hA0 := mkSparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 2)) hr P.b (sigmaDiags r)
      (sigmaDiagsList r) (sigmaDiagsList_eq r) keys.rotTop diags.diagSigma ctA
    have hB0 := mkSparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 2)) hr P.b (tauDiags r)
      (tauDiagsList r) (tauDiagsList_eq r) keys.rotTop diags.diagTau ctB
    have hprod (k : Fin r) := by
      have hAk := mkSparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 1)) hr P.b (phiDiags r k)
        (phiDiagsList r k.val) (phiDiagsList_eq r k) keys.rotMid (diags.diagPhi k)
        (mkSparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b (P.ksLen (ℓ + 3))
          (castDiags hr (sigmaDiags r)) keys.rotTop diags.diagSigma ctA)
      have hBk := mkSparseDiagLinearRescale_cast_eq (q' := P.q (ℓ + 1)) hr P.b (psiDiags r k)
        (psiDiagsList r k.val) (psiDiagsList_eq r k) keys.rotMid (diags.diagPsi k)
        (mkSparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b (P.ksLen (ℓ + 3))
          (castDiags hr (tauDiags r)) keys.rotTop diags.diagTau ctB)
      exact (congrArg₂ (mkCKKSMulRescaleResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) P.b
        (P.ksLen (ℓ + 1)) (polyVecResidues fun i => (keys.a' i).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (keys.rks i))) hAk hBk).trans
        (mkCKKSMulRescaleResidues_eq P.b keys.a' keys.rks _ _)
    rw [mkMatMulResidues,
      ite_eq_right (by simp [hr0, Nat.not_lt.mpr hrl, ckksMatMulLevelParams, hq0])]
    dsimp only [ckksMatMulLevelParams, mkMatMulKeysResidues, ckksMatMulDiagsResidues]
    rw [hA0, hB0, show List.range r = List.ofFn (fun k : Fin r => k.val) from
        List.ext_getElem (by simp) fun _ _ _ => by simp,
      Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
      ← List.foldl_map, List.map_ofFn,
      show (⟨List.replicate (mkCtResidues ctA).masks.length (List.replicate (2 ^ m) 0),
          List.replicate (2 ^ m) 0⟩ : MKCtResidues) =
        mkCtResidues (⟨fun _ => 0, 0⟩ : MKCiphertext n (2 ^ m) (P.q ℓ)) by
        simpa [mkCtResidues, polyVecResidues] using mkCtResidues_zero_eq.symm]
    simpa only [Function.comp_def, hprod, Fin.eta, mkMatMul, Vector.getElem_ofFn,
      materializePoly_eq] using foldl_mkAddResidues_ofFn (fun _ => P.q_pos ℓ) _ r le_rfl

/-- `mkSparseDiagLinearCombineResidues` agrees with `mkCombine` of partywise `mkPartial` on
`mkSparseDiagLinear` whenever `(S.Nonempty ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`,
`S.Nonempty → 1 < q → offsets.Nodup`, and
`m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`. -/
theorem mkSparseDiagLinearCombineResidues_eq {n m q ℓ : ℕ} (η b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (offsets : List ℕ)
    (hq : (S.Nonempty ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q)
    (hnd : S.Nonempty → 1 < q → offsets.Nodup)
    (hmem : m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let lin := mkSparseDiagLinear b ℓ S rotPow diagPt ct
    mkSparseDiagLinearCombineResidues (2 ^ m) q η b ℓ offsets
        (List.ofFn fun j => kskFamilyResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (mkCombine lin fun i => mkPartial η lin i (s i) (eSm i)).coeffs := by
  have hlin := mkSparseDiagLinearResidues_eq b S offsets (fun h => hq (.inl h)) hnd hmem
    rotPow diagPt ct
  dsimp only [mkSparseDiagLinearCombineResidues]
  rw [hlin]
  by_cases hpos : 0 < q
  · rw [mkPartialsZip_eq η (fun _ _ _ => hpos), mkCombineResidues_eq (fun _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    subst hq0
    have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h => absurd (hq (.inl h)) hpos
    by_cases hn0 : n = 0
    · subst hn0
      simp only [polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
      exact mkCombineResidues_eq (fun _ h => absurd rfl h) _ Fin.elim0
    · have hη0 : η = 0 := by_contra fun h => absurd (hq (.inr ⟨hn0, h⟩)) hpos
      subst hS hη0
      have hz0 : mkSparseDiagLinear b ℓ ∅ rotPow diagPt ct = ⟨fun _ => 0, 0⟩ := by
        simp [mkSparseDiagLinear]
      rw [hz0, mkCtResidues_zero_eq]
      exact mkCombine_zero_eq s eSm

/-- `mkSparseDiagLinearRescaleCombineResidues` agrees with `mkCombine` of partywise `mkPartial` on
`mkSparseDiagLinearRescale` whenever `(n ≠ 0 ∧ η ≠ 0) → 0 < q'`,
`S.Nonempty → 1 < q → 1 < q' → offsets.Nodup`, and
`m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S`. -/
theorem mkSparseDiagLinearRescaleCombineResidues_eq {n m q q' ℓ : ℕ} (η b : ℕ)
    (S : Finset (Fin (2 ^ m / 2))) (offsets : List ℕ)
    (hq' : (n ≠ 0 ∧ η ≠ 0) → 0 < q')
    (hnd : S.Nonempty → 1 < q → 1 < q' → offsets.Nodup)
    (hmem : m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q') (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let lin := mkSparseDiagLinearRescale q q' b ℓ S rotPow diagPt ct
    mkSparseDiagLinearRescaleCombineResidues (2 ^ m) q q' η b ℓ offsets
        (List.ofFn fun j => kskFamilyResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (mkCombine lin fun i => mkPartial η lin i (s i) (eSm i)).coeffs := by
  have hlin := mkSparseDiagLinearRescaleResidues_eq b S offsets hnd hmem rotPow diagPt ct
  dsimp only [mkSparseDiagLinearRescaleCombineResidues]
  rw [hlin]
  by_cases hpos : 0 < q'
  · rw [mkPartialsZip_eq η (fun _ _ _ => hpos), mkCombineResidues_eq (fun _ _ => hpos)]
  · have hq0 : q' = 0 := by omega
    subst hq0
    by_cases hn0 : n = 0
    · subst hn0
      simp only [polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
      exact mkCombineResidues_eq (fun _ h => absurd rfl h) _ Fin.elim0
    · have hη0 : η = 0 := by_contra fun h => absurd (hq' ⟨hn0, h⟩) hpos
      subst hη0
      have hz0 : mkSparseDiagLinearRescale q 0 b ℓ S rotPow diagPt ct = ⟨fun _ => 0, 0⟩ := by
        dsimp only [mkSparseDiagLinearRescale]
        split_ifs
        · rfl
        · exact MKCiphertext.ext (funext fun _ => Negacyclic.ext (funext fun _ => by
            simp only [materializePoly_eq, mkRescale, Vector.getElem_ofFn,
              ZMod.modulusSwitch, Nat.cast_zero, zero_div, zero_mul, round_zero, Int.cast_zero,
              Negacyclic.coeffs_zero]
            rfl))
            (Negacyclic.ext (funext fun _ => by
              simp only [materializePoly_eq, mkRescale, ZMod.modulusSwitch,
                Nat.cast_zero, zero_div, zero_mul, round_zero, Int.cast_zero,
                Negacyclic.coeffs_zero]
              rfl))
      rw [hz0, mkCtResidues_zero_eq]
      exact mkCombine_zero_eq s eSm

/-- Unconditional semantic equivalence for `mkMatMulCombineResidues` against `mkCombine` of
partywise `mkPartial` on `mkMatMul` for all `n, m, r, η, P, ℓ, hr : r * r = 2 ^ m / 2`, keys,
diagonals, ciphertexts, secrets, and smudging noise. -/
theorem mkMatMulCombineResidues_eq {n m r : ℕ} (η : ℕ) (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (keys : MKMatMulKeys n P ℓ) (diags : MatMulDiags m r)
    (ctA ctB : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)))
    (s : Fin n → Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctC := mkMatMul P ℓ hr keys diags ctA ctB
    mkMatMulCombineResidues (2 ^ m) r η (ckksMatMulLevelParams P ℓ)
        (mkMatMulKeysResidues keys) (ckksMatMulDiagsResidues diags)
        (mkCtResidues ctA) (mkCtResidues ctB)
        (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (mkCombine ctC fun i => mkPartial η ctC i (s i) (eSm i)).coeffs := by
  dsimp only [mkMatMulCombineResidues]
  rw [mkMatMulResidues_eq P ℓ hr keys diags ctA ctB,
    show (ckksMatMulLevelParams P ℓ).q0 = P.q ℓ from rfl,
    mkPartialsZip_eq η (fun _ _ _ => P.q_pos ℓ),
    mkCombineResidues_eq (fun _ _ => P.q_pos ℓ)]

/-! ### 5. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `mkSparseDiagLinearResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `offsets`, rotation keys, diagonal polynomials, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_mkSparseDiagLinearResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List ℤ)} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkSparseDiagLinearResidues (d x) (q x) (b x) (ℓ x) (offsets x)
        (rotPows x) (diagPts x) (ct x))
      enc encMKCtResidues := by
  let zero (x : α) := List.replicate (d x) 0
  let z (x : α) : MKCtResidues := ⟨List.replicate (ct x).masks.length (zero x), zero x⟩
  let terms (x : α) := (offsets x).map fun k =>
    let dp := ((diagPts x).getD k []).map fun c => (c % (q x : ℤ)).toNat
    mkMulConstResidues (d x) (q x) dp
      (mkRotStepResidues (d x) (q x) (b x) (ℓ x) k ((rotPows x).getD k []) (ct x))
  have hrotGet : ComputableInPolyTime
      (fun p : α × ℕ => (rotPows p.1).getD p.2 [])
      (encProd enc encNat) (encList encKeySwitchKeyResidues) :=
    ComputableInPolyTime.listGetD_binary ([] : List (List (List ℕ × List ℕ)))
      (by realize_ppt) (by realize_ppt)
  have hdiagGet : ComputableInPolyTime
      (fun p : α × ℕ => (diagPts p.1).getD p.2 [])
      (encProd enc encNat) (encList encIntBin) :=
    ComputableInPolyTime.listGetD_binary ([] : List ℤ) (by realize_ppt) (by realize_ppt)
  have hterms : ComputableInPolyTime terms enc (encList encMKCtResidues) := by
    have hstep : ComputableInPolyTime
        (fun p : α × ℕ =>
          let dp := ((diagPts p.1).getD p.2 []).map fun c => (c % (q p.1 : ℤ)).toNat
          mkMulConstResidues (d p.1) (q p.1) dp
            (mkRotStepResidues (d p.1) (q p.1) (b p.1) (ℓ p.1) p.2
              ((rotPows p.1).getD p.2 []) (ct p.1)))
        (encProd enc encNat) encMKCtResidues := by realize_ppt
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hoff
  have hn : ComputableInPolyTime (fun x => (ct x).masks.length) enc encUnary := by realize_ppt
  have hsum : ComputableInPolyTime
      (fun x => mkSumCtResidues (d x) (q x) (ct x).masks.length (terms x)) enc encMKCtResidues :=
    computableInPolyTime_mkSumCtResidues hd hq hn hterms
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime
      (fun x => decide ((offsets x).isEmpty || d x ≤ 1 || q x = 1)) enc encBool)
    (by realize_ppt : ComputableInPolyTime z enc encMKCtResidues) hsum).of_enc_eq fun x => by
    by_cases h0 : ((offsets x).isEmpty || d x ≤ 1 || q x = 1) = true <;>
      simp [mkSparseDiagLinearResidues, h0, z, zero, terms]

/-- `mkSparseDiagLinearRescaleResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `q'`, `b`, `ℓ`, `offsets`, rotation keys, diagonal polynomials, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_mkSparseDiagLinearRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List ℤ)} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkSparseDiagLinearRescaleResidues (d x) (q x) (q' x) (b x) (ℓ x) (offsets x)
        (rotPows x) (diagPts x) (ct x))
      enc encMKCtResidues := by
  unfold mkSparseDiagLinearRescaleResidues
  realize_ppt

/-- `mkMatMulResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `P`,
`keys`, `diags`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_mkMatMulResidues {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} {P : α → CKKSMatMulLevelParams}
    {keys : α → MKMatMulKeysResidues} {diags : α → CKKSMatMulDiagsResidues}
    {ctA ctB : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hP : ComputableInPolyTime P enc encCKKSMatMulLevelParams)
    (hkeys : ComputableInPolyTime keys enc encMKMatMulKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSMatMulDiagsResidues)
    (hctA : ComputableInPolyTime ctA enc encMKCtResidues)
    (hctB : ComputableInPolyTime ctB enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkMatMulResidues (d x) (r x) (P x) (keys x) (diags x) (ctA x) (ctB x))
      enc encMKCtResidues := by
  let rCap (x : α) := min (d x) (r x)
  let q0p (x : α) := if (P x).q0 = 0 then 1 else (P x).q0
  let z (x : α) : MKCtResidues :=
    ⟨List.replicate (ctA x).masks.length (List.replicate (d x) 0), List.replicate (d x) 0⟩
  let ctA0 (x : α) := mkSparseDiagLinearRescaleResidues (d x) (P x).q3 (P x).q2 (P x).b (P x).ℓ3
    (sigmaDiagsList (rCap x)) (keys x).rotTop (diags x).diagSigma (ctA x)
  let ctB0 (x : α) := mkSparseDiagLinearRescaleResidues (d x) (P x).q3 (P x).q2 (P x).b (P x).ℓ3
    (tauDiagsList (rCap x)) (keys x).rotTop (diags x).diagTau (ctB x)
  have hrCap := ComputableInPolyTime.binary_min_unary' hd hr
  have hq0p : ComputableInPolyTime q0p enc encNat := by realize_ppt [q0p]
  have hq0p_pos (x : α) : 0 < q0p x := by
    dsimp [q0p]
    split_ifs <;> omega
  let step (p : (α × MKCtResidues) × MKCtResidues) (acc : MKCtResidues)
      (e : ℕ × List (List ℤ) × List (List ℤ)) :=
    mkAddResidues (q0p p.1.1) acc
      (mkCKKSMulRescaleResidues (d p.1.1) (P p.1.1).q1 (q0p p.1.1) (P p.1.1).b (P p.1.1).ℓ1
        (keys p.1.1).a' (keys p.1.1).rks
        (mkSparseDiagLinearRescaleResidues (d p.1.1) (P p.1.1).q2 (P p.1.1).q1 (P p.1.1).b
          (P p.1.1).ℓ2 (phiDiagsList (r p.1.1) e.1) (keys p.1.1).rotMid e.2.1 p.1.2)
        (mkSparseDiagLinearRescaleResidues (d p.1.1) (P p.1.1).q2 (P p.1.1).q1 (P p.1.1).b
          (P p.1.1).ℓ2 (psiDiagsList (r p.1.1) e.1) (keys p.1.1).rotMid e.2.2 p.2))
  have hfold := ComputableInPolyTime.foldlWith_inv (step := step)
    (encA := encProd encNat (encProd encIntPolyList encIntPolyList))
    (by realize_ppt [ctA0, ctB0] : ComputableInPolyTime (fun x => ((x, ctA0 x), ctB0 x)) enc
      (encProd (encProd enc encMKCtResidues) encMKCtResidues))
    (by
      have := ComputableInPolyTime.range_binary' hrCap
      realize_ppt : ComputableInPolyTime
        (fun x => (List.range (rCap x)).zip ((diags x).diagPhi.zip (diags x).diagPsi)) enc _)
    (by realize_ppt : ComputableInPolyTime z enc encMKCtResidues)
    (by realize_ppt [step, q0p])
    (fun x acc => acc.masks.length ≤ (ctA x).masks.length ∧
      (∀ v ∈ acc.masks, v.length ≤ d x ∧ ∀ w ∈ v, w < q0p x) ∧
      acc.body.length ≤ d x ∧ ∀ w ∈ acc.body, w < q0p x)
    (fun x => ⟨by simp [z], fun _ hv => (List.eq_of_mem_replicate hv) ▸
        ⟨by simp, fun _ hw => List.eq_of_mem_replicate hw ▸ hq0p_pos x⟩,
      by simp [z], fun _ hw => List.eq_of_mem_replicate hw ▸ hq0p_pos x⟩)
    (fun x acc _ _ ⟨hml, hms, hbl, _⟩ =>
      let hb := addResidues_bounds (d x) (q0p x) (fun _ => (hq0p_pos x).ne')
      ⟨by simpa [step, mkAddResidues] using (Nat.min_le_left _ _).trans hml,
       fun v hv => let ⟨p, hp, he⟩ := List.mem_map.mp hv
         he ▸ hb p.1 p.2 (hms p.1 (List.of_mem_zip hp).1).1,
       hb acc.body _ hbl⟩)
    (by
      have h1 : ComputableInPolyTime (fun x => (ctA x).masks.length) enc encUnary := by realize_ppt
      growth_poly [by simpa only [encUnary_apply] using hd.polyBounded_length,
        by simpa only [encUnary_apply] using h1.polyBounded_length, hq0p.polyBounded_length])
    (fun x acc ⟨hml, hms, hbl, hbw⟩ =>
      encMKCtResidues_length_le_of_bounds (ctA x).masks.length (d x) (q0p x) acc hml hms ⟨hbl, hbw⟩)
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime
      (fun x => decide (r x = 0 ∨ d x < r x ∨ (P x).q0 = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime z enc encMKCtResidues) hfold).of_enc_eq fun x => by
    by_cases hg : r x = 0 ∨ d x < r x ∨ (P x).q0 = 0
    · simp [mkMatMulResidues, hg, z]
    · push Not at hg
      simp [mkMatMulResidues, hg.1, Nat.not_lt.mpr hg.2.1, hg.2.2, Nat.min_eq_right hg.2.1,
        q0p, ctA0, ctB0, z, rCap, step]

/-- `mkSparseDiagLinearCombineResidues` is computable in uniform polynomial time with unary `d`
and binary `q`, `η`, `b`, `ℓ`, `offsets`, rotation keys, diagonals, ciphertext, secrets, and
smudging noise. -/
@[fun_prop]
theorem computableInPolyTime_mkSparseDiagLinearCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List (List ℕ × List ℕ)))} {diagPts : α → List (List ℤ)}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSparseDiagLinearCombineResidues (d x) (q x) (η x) (b x) (ℓ x) (offsets x)
        (rotPows x) (diagPts x) (ct x) (s x) (eSm x))
      enc (encList encNat) := by
  unfold mkSparseDiagLinearCombineResidues
  realize_ppt

/-- `mkSparseDiagLinearRescaleCombineResidues` is computable in uniform polynomial time with unary
`d` and binary `q`, `q'`, `η`, `b`, `ℓ`, `offsets`, rotation keys, diagonals, ciphertext, secrets,
and smudging noise. -/
@[fun_prop]
theorem computableInPolyTime_mkSparseDiagLinearRescaleCombineResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' η b ℓ : α → ℕ} {offsets : α → List ℕ}
    {rotPows : α → List (List (List (List ℕ × List ℕ)))} {diagPts : α → List (List ℤ)}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hη : ComputableInPolyTime η enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hoff : ComputableInPolyTime offsets enc (encList encNat))
    (hrot : ComputableInPolyTime rotPows enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSparseDiagLinearRescaleCombineResidues (d x) (q x) (q' x) (η x) (b x) (ℓ x)
        (offsets x) (rotPows x) (diagPts x) (ct x) (s x) (eSm x))
      enc (encList encNat) := by
  unfold mkSparseDiagLinearRescaleCombineResidues
  realize_ppt

/-- `mkMatMulCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `η`, `P`, `keys`, `diags`, `ctA`, `ctB`, secrets, and smudging noise. -/
@[fun_prop]
theorem computableInPolyTime_mkMatMulCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d r η : α → ℕ} {P : α → CKKSMatMulLevelParams}
    {keys : α → MKMatMulKeysResidues} {diags : α → CKKSMatMulDiagsResidues}
    {ctA ctB : α → MKCtResidues} {s : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hη : ComputableInPolyTime η enc encNat)
    (hP : ComputableInPolyTime P enc encCKKSMatMulLevelParams)
    (hkeys : ComputableInPolyTime keys enc encMKMatMulKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSMatMulDiagsResidues)
    (hctA : ComputableInPolyTime ctA enc encMKCtResidues)
    (hctB : ComputableInPolyTime ctB enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkMatMulCombineResidues (d x) (r x) (η x) (P x) (keys x) (diags x)
        (ctA x) (ctB x) (s x) (eSm x))
      enc (encList encNat) := by
  unfold mkMatMulCombineResidues
  realize_ppt

/-! ### 6. Active, Boundary, and Guard-Separation Witnesses -/

-- Active m = 3, d = 8, r = 2, n = 2 witness for mkMatMulResidues and mkMatMulCombineResidues
-- with nonzero masks, keys, diagonals, and smudging noise, linked to *_eq.
private def witPL : CKKSMatMulLevelParams := ⟨5, 24, 12, 6, 3, 1, 1, 1⟩
private def witRtL (δ p : ℕ) : List (List ℕ × List ℕ) :=
  [([δ + 1, p + 1, 0, 1, 0, 0, 1, 0], [1, δ, 1, 0, p, 0, 0, 1])]
private def witRmL (δ p : ℕ) : List (List ℕ × List ℕ) :=
  [([1, δ + p, 1, 0, 0, 1, 0, 0], [p + 1, 1, 0, δ, 0, 0, 1, 0])]
private def witKL : MKMatMulKeysResidues :=
  ⟨[[witRtL 0 0, witRtL 0 1], [witRtL 1 0, witRtL 1 1],
    [witRtL 2 0, witRtL 2 1], [witRtL 3 0, witRtL 3 1]],
   [[witRmL 0 0, witRmL 0 1], [witRmL 1 0, witRmL 1 1],
    [witRmL 2 0, witRmL 2 1], [witRmL 3 0, witRmL 3 1]],
   [[1, 2, 0, 1, 0, 0, 1, 0]],
   [⟨[[1, 0, 1, 0, 0, 1, 0, 0]], [[0, 1, 0, 1, 0, 0, 1, 0]], [[1, 1, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨[[2, 0, 1, 0, 0, 1, 0, 0]], [[0, 1, 1, 1, 0, 0, 1, 0]], [[1, 1, 0, 0, 2, 0, 0, 1]]⟩]⟩
private def witDL : CKKSMatMulDiagsResidues :=
  ⟨[[1, 1, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0]],
   [[1, 0, 0, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0]],
   [[[1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]],
    [[1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0],
     [1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]],
   [[[1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0],
     [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0],
     [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0]]]⟩
private def witAL : MKCtResidues :=
  ⟨[[1, 0, 2, 0, 1, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1, 0]], [2, 1, 0, 1, 1, 0, 2, 0]⟩
private def witBL : MKCtResidues :=
  ⟨[[0, 2, 1, 0, 0, 1, 1, 0], [1, 1, 0, 1, 2, 0, 0, 1]], [1, 2, 1, 0, 0, 2, 0, 1]⟩
private def witSL : List (List ℕ) := [[1, 0, 2, 1, 0, 1, 0, 0], [2, 1, 0, 1, 1, 0, 0, 2]]
private def witEL : List (List ℤ) := [[1, -1, 0, 1, 0, 0, 1, 0], [0, 1, -1, 0, 1, 0, 0, 1]]

private example :
    (mkMatMulResidues 8 2 witPL witKL witDL witAL witBL).masks ≠
      [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]] ∧
    mkMatMulCombineResidues 8 2 1 witPL witKL witDL witAL witBL witSL witEL ≠
      [0, 0, 0, 0, 0, 0, 0, 0] := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private abbrev witMKP3 : LeveledParams 3 :=
  ⟨fun i => 3 * 2 ^ i, fun i => by positivity, fun _ => 2, fun _ => by norm_num,
   fun i => by
     push_cast [pow_succ]
     field_simp,
   5, fun i => if i ≤ 3 then 1 else i, fun i => by
     by_cases hi : i ≤ 3
     · simp only [hi, ↓reduceIte, one_mul]
       have := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
       omega
     · simp only [hi, ↓reduceIte]
       have h1 : 3 * 2 ^ i ≤ 2 ^ (i + 2) := by
         calc 3 * 2 ^ i ≤ 4 * 2 ^ i := Nat.mul_le_mul_right _ (by decide)
           _ = 2 ^ (i + 2) := by
             rw [pow_add]
             ring
       exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
   0, 0, 0⟩

private abbrev witDiags3 : MatMulDiags 3 2 :=
  ⟨fun δ => Negacyclic.ofCoeffs ![δ.val % 2 + 1, 1, 0, 0, 0, 0, 0, 0],
   fun δ => Negacyclic.ofCoeffs ![1, δ.val % 2, 0, 1, 0, 0, 0, 0],
   fun k δ => Negacyclic.ofCoeffs ![1, (k.val + δ.val) % 2, 0, 0, 0, 0, 0, 0],
   fun k δ => Negacyclic.ofCoeffs ![(k.val + 1) % 2, 1, δ.val % 2, 0, 0, 0, 0, 0]⟩

private abbrev witCtA3 : MKCiphertext 2 8 24 :=
  ⟨![Negacyclic.ofCoeffs ![1, 0, 2, 0, 1, 0, 0, 1],
     Negacyclic.ofCoeffs ![0, 1, 1, 2, 0, 0, 1, 0]],
   Negacyclic.ofCoeffs ![2, 1, 0, 1, 1, 0, 2, 0]⟩

private abbrev witCtB3 : MKCiphertext 2 8 24 :=
  ⟨![Negacyclic.ofCoeffs ![0, 2, 1, 0, 0, 1, 1, 0],
     Negacyclic.ofCoeffs ![1, 1, 0, 1, 2, 0, 0, 1]],
   Negacyclic.ofCoeffs ![1, 2, 1, 0, 0, 2, 0, 1]⟩

private abbrev witS3 : Fin 2 → Negacyclic (ZMod 3) 8 :=
  ![Negacyclic.ofCoeffs ![1, 0, 2, 1, 0, 1, 0, 0],
    Negacyclic.ofCoeffs ![2, 1, 0, 1, 1, 0, 0, 2]]

private abbrev witESm3 : Fin 2 → Negacyclic ℤ 8 :=
  ![Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 1, 0],
    Negacyclic.ofCoeffs ![0, 1, -1, 0, 1, 0, 0, 1]]

private example :
    let witRotTop3 : Fin 4 → Fin 2 → KeySwitchKey 8 24 1 :=
      fun δ p => ⟨![⟨Negacyclic.ofCoeffs ![δ.val + 1, p.val + 1, 0, 1, 0, 0, 1, 0],
                      Negacyclic.ofCoeffs ![1, δ.val, 1, 0, p.val, 0, 0, 1]⟩]⟩
    let witRotMid3 : Fin 4 → Fin 2 → KeySwitchKey 8 12 1 :=
      fun δ p => ⟨![⟨Negacyclic.ofCoeffs ![1, δ.val + p.val, 1, 0, 0, 1, 0, 0],
                      Negacyclic.ofCoeffs ![p.val + 1, 1, 0, δ.val, 0, 0, 1, 0]⟩]⟩
    let witKeys3 : MKMatMulKeys 2 witMKP3 0 :=
      ⟨witRotTop3, witRotMid3,
       ![Negacyclic.ofCoeffs ![1, 2, 0, 1, 0, 0, 1, 0]],
       fun p => ⟨![Negacyclic.ofCoeffs ![p.val + 1, 0, 1, 0, 0, 1, 0, 0]],
                 ![Negacyclic.ofCoeffs ![0, 1, p.val, 1, 0, 0, 1, 0]],
                 ![Negacyclic.ofCoeffs ![1, 1, 0, 0, p.val + 1, 0, 0, 1]]⟩⟩
    let out := mkMatMulResidues (2 ^ 3) 2 (ckksMatMulLevelParams witMKP3 0)
      (mkMatMulKeysResidues witKeys3) (ckksMatMulDiagsResidues witDiags3)
      (mkCtResidues witCtA3) (mkCtResidues witCtB3)
    let comb := mkMatMulCombineResidues (2 ^ 3) 2 1 (ckksMatMulLevelParams witMKP3 0)
      (mkMatMulKeysResidues witKeys3) (ckksMatMulDiagsResidues witDiags3)
      (mkCtResidues witCtA3) (mkCtResidues witCtB3)
      (polyVecResidues fun i => (witS3 i).coeffs)
      (List.ofFn fun i => List.ofFn (witESm3 i).coeffs)
    out = mkCtResidues (mkMatMul witMKP3 0 rfl witKeys3 witDiags3 witCtA3 witCtB3) ∧
    comb = polyResidues (mkCombine (mkMatMul witMKP3 0 rfl witKeys3 witDiags3 witCtA3 witCtB3)
      fun i => mkPartial 1 (mkMatMul witMKP3 0 rfl witKeys3 witDiags3 witCtA3 witCtB3)
        i (witS3 i) (witESm3 i)).coeffs ∧
    out.masks.length = 2 ∧ out.body.length = 8 ∧
    ckksMatMulLevelParams witMKP3 0 = witPL := by
  intro witRotTop3 witRotMid3 witKeys3 out comb
  have h1 := mkMatMulResidues_eq witMKP3 0 rfl witKeys3 witDiags3 witCtA3 witCtB3
  have h2 := mkMatMulCombineResidues_eq 1 witMKP3 0 rfl witKeys3 witDiags3 witCtA3 witCtB3
    witS3 witESm3
  exact ⟨h1, h2,
    by
      rw [show out = _ from h1]
      simp [mkCtResidues, polyVecResidues],
    by
      rw [show out = _ from h1]
      simp [mkCtResidues, polyResidues],
    CKKSMatMulLevelParams.ext rfl rfl rfl rfl rfl rfl rfl rfl⟩

private example :
    ckksMatMulDiagsResidues witDiags3 = witDL ∧
    mkCtResidues witCtA3 = witAL ∧
    mkCtResidues witCtB3 = witBL ∧
    (polyVecResidues fun i => (witS3 i).coeffs) = witSL ∧
    (List.ofFn fun i => List.ofFn (witESm3 i).coeffs) = witEL := by
  have hz8 : ∀ (q : ℕ) (v : Fin 8 → ZMod q), polyResidues v =
      [(v 0).val, (v 1).val, (v 2).val, (v 3).val,
       (v 4).val, (v 5).val, (v 6).val, (v 7).val] := fun _ _ => rfl
  exact ⟨CKKSMatMulDiagsResidues.ext (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext
      (by
        simp only [mkCtResidues, polyVecResidues, hz8, List.ofFn_succ,
          List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, witAL]
        decide +kernel)
      (by
        simp only [mkCtResidues, hz8, Fin.isValue, Matrix.cons_val_zero, witAL]
        decide +kernel),
    MKCtResidues.ext
      (by
        simp only [mkCtResidues, polyVecResidues, hz8, List.ofFn_succ,
          List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, witBL]
        decide +kernel)
      (by
        simp only [mkCtResidues, hz8, Fin.isValue, Matrix.cons_val_zero, witBL]
        decide +kernel),
    by
      simp only [witS3, polyVecResidues, hz8, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
        Matrix.cons_val_zero, witSL]
      decide +kernel,
    by decide +kernel⟩

private example :
    let witRotTop3 : Fin 4 → Fin 2 → KeySwitchKey 8 24 1 :=
      fun δ p => ⟨![⟨Negacyclic.ofCoeffs ![δ.val + 1, p.val + 1, 0, 1, 0, 0, 1, 0],
                      Negacyclic.ofCoeffs ![1, δ.val, 1, 0, p.val, 0, 0, 1]⟩]⟩
    let witRotMid3 : Fin 4 → Fin 2 → KeySwitchKey 8 12 1 :=
      fun δ p => ⟨![⟨Negacyclic.ofCoeffs ![1, δ.val + p.val, 1, 0, 0, 1, 0, 0],
                      Negacyclic.ofCoeffs ![p.val + 1, 1, 0, δ.val, 0, 0, 1, 0]⟩]⟩
    let witKeys3 : MKMatMulKeys 2 witMKP3 0 :=
      ⟨witRotTop3, witRotMid3,
       ![Negacyclic.ofCoeffs ![1, 2, 0, 1, 0, 0, 1, 0]],
       fun p => ⟨![Negacyclic.ofCoeffs ![p.val + 1, 0, 1, 0, 0, 1, 0, 0]],
                 ![Negacyclic.ofCoeffs ![0, 1, p.val, 1, 0, 0, 1, 0]],
                 ![Negacyclic.ofCoeffs ![1, 1, 0, 0, p.val + 1, 0, 0, 1]]⟩⟩
    mkMatMulKeysResidues witKeys3 = witKL := by
  intro witRotTop3 witRotMid3 witKeys3
  have hz8 : ∀ (q : ℕ) (v : Fin 8 → ZMod q), polyResidues v =
      [(v 0).val, (v 1).val, (v 2).val, (v 3).val,
       (v 4).val, (v 5).val, (v 6).val, (v 7).val] := fun _ _ => rfl
  have hrt : ∀ (δ : Fin 4) (p : Fin 2), kskResidues (witRotTop3 δ p) = witRtL δ.val p.val := by
    intro δ p
    fin_cases δ <;> fin_cases p <;>
      simp only [witRotTop3, witRtL, kskResidues, ctResidues, hz8, Fin.isValue] <;> decide +kernel
  have hrm : ∀ (δ : Fin 4) (p : Fin 2), kskResidues (witRotMid3 δ p) = witRmL δ.val p.val := by
    intro δ p
    fin_cases δ <;> fin_cases p <;>
      simp only [witRotMid3, witRmL, kskResidues, ctResidues, hz8, Fin.isValue] <;> decide +kernel
  exact MKMatMulKeysResidues.ext
    (by
      simp only [mkMatMulKeysResidues, witKeys3, kskFamilyResidues, List.ofFn_succ,
        List.ofFn_zero, Fin.isValue, hrt, witKL]
      decide +kernel)
    (by
      simp only [mkMatMulKeysResidues, witKeys3, kskFamilyResidues, List.ofFn_succ,
        List.ofFn_zero, Fin.isValue, hrm, witKL]
      decide +kernel)
    (by
      simp only [mkMatMulKeysResidues, witKeys3, polyVecResidues, hz8, List.ofFn_succ,
        List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, witKL]
      decide +kernel)
    (by
      simp only [mkMatMulKeysResidues, witKeys3, mkRelinKeyResidues, polyVecResidues, hz8,
        List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, witKL,
        List.cons.injEq, and_true]
      exact ⟨by refine MKRelinKeyResidues.ext ?_ ?_ ?_ <;> decide +kernel,
        by refine MKRelinKeyResidues.ext ?_ ?_ ?_ <;> decide +kernel⟩)

-- Boundary agreements: r = 0, m = 0, r = 1, S = ∅, n = 0, q ∈ {0, 1}, q' ∈ {0, 1}, η = 0.
private example :
    let mkP (m : ℕ) : LeveledParams m :=
      ⟨fun _ => 5, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       3, fun _ => 1, fun _ => by decide, 0, 0, 0⟩
    let k0 : MKMatMulKeys 0 (mkP 0) 0 :=
      ⟨fun j => j.elim0, fun j => j.elim0, fun _ => 0, fun i => i.elim0⟩
    let d0 : MatMulDiags 0 0 :=
      ⟨fun j => j.elim0, fun j => j.elim0, fun k => k.elim0, fun k => k.elim0⟩
    let k1 : MKMatMulKeys 0 (mkP 1) 0 :=
      ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ => 0, fun i => i.elim0⟩
    let d1 : MatMulDiags 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩
    let zP : List CKKSMatMulLevelParams := [⟨3, 19, 17, 13, 0, 2, 2, 2⟩]
    let zK : MKMatMulKeysResidues := ⟨[], [], [], []⟩
    let zD : CKKSMatMulDiagsResidues := ⟨[], [], [], []⟩
    let zCt : MKCtResidues := ⟨[[1, 2]], [3, 4]⟩
    mkMatMulResidues 1 0 (ckksMatMulLevelParams (mkP 0) 0) (mkMatMulKeysResidues k0)
        (ckksMatMulDiagsResidues d0) (mkCtResidues (⟨fun i => i.elim0, 0⟩ : MKCiphertext 0 1 5))
        (mkCtResidues (⟨fun i => i.elim0, 0⟩ : MKCiphertext 0 1 5)) =
      mkCtResidues (mkMatMul (mkP 0) 0 rfl k0 d0 ⟨fun i => i.elim0, 0⟩ ⟨fun i => i.elim0, 0⟩) ∧
    mkMatMulCombineResidues 2 1 1 (ckksMatMulLevelParams (mkP 1) 0) (mkMatMulKeysResidues k1)
        (ckksMatMulDiagsResidues d1) (mkCtResidues (⟨fun i => i.elim0, 0⟩ : MKCiphertext 0 2 5))
        (mkCtResidues (⟨fun i => i.elim0, 0⟩ : MKCiphertext 0 2 5)) [] [] =
      polyResidues (mkCombine (mkMatMul (mkP 1) 0 rfl k1 d1 ⟨fun i => i.elim0, 0⟩
        ⟨fun i => i.elim0, 0⟩) Fin.elim0).coeffs ∧
    (∀ P ∈ zP, mkMatMulResidues 2 1 P zK zD zCt zCt = ⟨[[0, 0]], [0, 0]⟩) ∧
    mkSparseDiagLinearResidues 1 0 2 1 [0, 1] [] []
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 1 0)) =
      mkCtResidues (mkSparseDiagLinear (m := 0) 2 1 ∅
        (fun j => j.elim0) (fun j => j.elim0) (⟨![0], 0⟩ : MKCiphertext 1 1 0)) ∧
    mkSparseDiagLinearResidues 2 1 2 1 [0, 1]
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 1 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 1)) =
      mkCtResidues (mkSparseDiagLinear (m := 1) 2 1 {⟨0, by decide⟩}
        (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 1)) ∧
    mkSparseDiagLinearRescaleResidues 2 5 1 2 1 [0, 1]
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 5 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 5)) =
      mkCtResidues (mkSparseDiagLinearRescale (m := 1) 5 1 2 1 {⟨0, by decide⟩}
        (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 5)) ∧
    mkSparseDiagLinearCombineResidues 2 0 0 2 1 []
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 0 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 0))
        (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 2).coeffs)
        (List.ofFn fun _ : Fin 1 => List.ofFn (Negacyclic.ofCoeffs ![1, -1]).coeffs) =
      polyResidues (mkCombine (mkSparseDiagLinear (m := 1) 2 1 ∅ (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩)
          (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 0))
        fun i => mkPartial 0 (mkSparseDiagLinear (m := 1) 2 1 ∅ (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩)
          (fun _ => 0) ⟨![0], 0⟩) i 0 (Negacyclic.ofCoeffs ![1, -1])).coeffs ∧
    mkSparseDiagLinearRescaleCombineResidues 2 5 0 0 2 1 [0]
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 5 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 5))
        (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 2).coeffs)
        (List.ofFn fun _ : Fin 1 => List.ofFn (Negacyclic.ofCoeffs ![1, -1]).coeffs) =
      polyResidues (mkCombine
        (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 {⟨0, by decide⟩}
          (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 5))
        fun i => mkPartial 0
          (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 {⟨0, by decide⟩}
            (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) ⟨![0], 0⟩)
          i 0 (Negacyclic.ofCoeffs ![1, -1])).coeffs := by
  intro mkP k0 d0 k1 d1 zP zK zD zCt
  exact ⟨mkMatMulResidues_eq (mkP 0) 0 rfl k0 d0 _ _,
    mkMatMulCombineResidues_eq 1 (mkP 1) 0 rfl k1 d1 _ _ Fin.elim0 Fin.elim0,
    fun P hP => by
      rcases List.mem_singleton.mp hP with rfl
      exact MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    mkSparseDiagLinearResidues_eq (m := 0) 2 ∅ [0, 1]
      (fun h => absurd h Finset.not_nonempty_empty) (fun h => absurd h Finset.not_nonempty_empty)
      (fun h => absurd rfl h) _ _ _,
    mkSparseDiagLinearResidues_eq (m := 1) 2 {⟨0, by decide⟩} [0, 1]
      (fun _ => Nat.one_pos) (fun _ h => absurd h (by omega)) (fun _ h => absurd rfl h) _ _ _,
    mkSparseDiagLinearRescaleResidues_eq (m := 1) 2 {⟨0, by decide⟩} [0, 1]
      (fun _ _ h => absurd h (by omega)) (fun _ _ h => absurd h (by omega)) _ _ _,
    mkSparseDiagLinearCombineResidues_eq (m := 1) 0 2 ∅ [] (fun h => h.elim (fun h => absurd h
        Finset.not_nonempty_empty) fun h => absurd rfl h.2)
      (fun h => absurd h Finset.not_nonempty_empty) (fun _ _ _ => by simp) _ _ _ _ _,
    mkSparseDiagLinearRescaleCombineResidues_eq (m := 1) 0 2 {⟨0, by decide⟩} [0]
      (fun h => absurd rfl h.2) (fun _ _ h => absurd h (by omega))
      (fun _ _ h => absurd h (by omega)) _ _ _ _ _⟩

-- Additional boundaries: raw d < r in mkMatMulResidues and Rescale at q ∈ {0, 1}.
private example :
    mkMatMulResidues 2 3 ⟨5, 19, 17, 13, 11, 2, 2, 2⟩ ⟨[], [], [], []⟩ ⟨[], [], [], []⟩
        ⟨[[1, 2]], [3, 4]⟩ ⟨[[1, 2]], [3, 4]⟩ = ⟨[[0, 0]], [0, 0]⟩ ∧
    mkSparseDiagLinearRescaleResidues 2 0 3 2 1 [0]
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 0 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 0)) =
      mkCtResidues (mkSparseDiagLinearRescale (m := 1) 0 3 2 1 {⟨0, by decide⟩}
        (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 0)) ∧
    mkSparseDiagLinearRescaleResidues 2 1 3 2 1 [0]
        (List.ofFn fun j => kskFamilyResidues
          ((fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩ : Fin 1 → Fin 1 → KeySwitchKey 2 1 1) j))
        (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 2).coeffs)
        (mkCtResidues (⟨![0], 0⟩ : MKCiphertext 1 2 1)) =
      mkCtResidues (mkSparseDiagLinearRescale (m := 1) 1 3 2 1 {⟨0, by decide⟩}
        (fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun _ => 0) (⟨![0], 0⟩ : MKCiphertext 1 2 1)) :=
  ⟨MKCtResidues.ext (by decide +kernel) (by decide +kernel),
   mkSparseDiagLinearRescaleResidues_eq (m := 1) 2 {⟨0, by decide⟩} [0]
     (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega)) _ _ _,
   mkSparseDiagLinearRescaleResidues_eq (m := 1) 2 {⟨0, by decide⟩} [0]
     (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega)) _ _ _⟩

-- Guard separations (≠) for mkSparseDiagLinearResidues_eq and mkSparseDiagLinearRescaleResidues_eq.
private example :
    let S0 : Finset (Fin (2 ^ 1 / 2)) := {⟨0, by decide⟩}
    let rk0 : Fin 1 → Fin 0 → KeySwitchKey 2 0 1 := fun _ i => i.elim0
    let rk1 : Fin 1 → Fin 1 → KeySwitchKey 2 5 1 := fun _ _ => ⟨![⟨0, 0⟩]⟩
    let dp1 : Fin 1 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let dp2 : Fin 1 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![2, 0]
    let ct0 : MKCiphertext 0 2 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1, 1]⟩
    let ct1 : MKCiphertext 1 2 5 := ⟨![0], Negacyclic.ofCoeffs ![1, 1]⟩
    mkSparseDiagLinearResidues 2 0 2 1 [0] [[]] [[1, -1]] (mkCtResidues ct0) ≠
      mkCtResidues (mkSparseDiagLinear 2 1 S0 rk0 dp1 ct0) ∧
    mkSparseDiagLinearResidues 2 5 2 1 [0, 0] [[[([0, 0], [0, 0])]]] [[2, 0]] (mkCtResidues ct1) ≠
      mkCtResidues (mkSparseDiagLinear 2 1 S0 rk1 dp2 ct1) ∧
    mkSparseDiagLinearResidues 2 5 2 1 [] [[[([0, 0], [0, 0])]]] [[2, 0]] (mkCtResidues ct1) ≠
      mkCtResidues (mkSparseDiagLinear 2 1 S0 rk1 dp2 ct1) ∧
    mkSparseDiagLinearRescaleResidues 2 5 3 2 1 [0, 0] [[[([0, 0], [0, 0])]]] [[2, 0]]
        (mkCtResidues ct1) ≠
      mkCtResidues (mkSparseDiagLinearRescale 5 3 2 1 S0 rk1 dp2 ct1) ∧
    mkSparseDiagLinearRescaleResidues 2 5 3 2 1 [] [[[([0, 0], [0, 0])]]] [[2, 0]]
        (mkCtResidues ct1) ≠
      mkCtResidues (mkSparseDiagLinearRescale 5 3 2 1 S0 rk1 dp2 ct1) := by
  intro S0 rk0 rk1 dp1 dp2 ct0 ct1
  have hS0_q0 : (mkSparseDiagLinearResidues 2 0 2 1 [0] [[]] [[1, -1]]
      (mkCtResidues ct0)).body = [1, 1] := by decide +kernel
  have hS0_spec : (mkCtResidues (mkSparseDiagLinear 2 1 S0 rk0 dp1 ct0)).body = [2, 0] := by
    simp only [mkCtResidues, mkSparseDiagLinear, show S0 ≠ ∅ by decide, ↓reduceIte,
      Finset.sort_singleton, List.map_singleton, List.sum_singleton, Vector.getElem_ofFn, Fin.eta,
      materializePoly_eq, mkRotStep, S0, dp1, ct0, polyResidues]
    decide +kernel
  have hok5 : mkSparseDiagLinearResidues 2 5 2 1 [0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1) = mkCtResidues (mkSparseDiagLinear 2 1 S0 rk1 dp2 ct1) := by
    simpa [kskFamilyResidues, kskResidues, ctResidues, mkCtResidues, polyVecResidues, polyResidues,
      S0, rk1, dp2, ct1, List.ofFn_succ, List.ofFn_zero] using
      mkSparseDiagLinearResidues_eq 2 S0 [0] (fun _ => by decide) (fun _ _ => by decide)
        (fun _ _ k => by simp [S0]) rk1 dp2 ct1
  have hokR : mkSparseDiagLinearRescaleResidues 2 5 3 2 1 [0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1) = mkCtResidues (mkSparseDiagLinearRescale 5 3 2 1 S0 rk1 dp2 ct1) := by
    simpa [kskFamilyResidues, kskResidues, ctResidues, mkCtResidues, polyVecResidues, polyResidues,
      S0, rk1, dp2, ct1, List.ofFn_succ, List.ofFn_zero] using
      mkSparseDiagLinearRescaleResidues_eq 2 S0 [0] (fun _ _ _ => by decide)
        (fun _ _ _ k => by simp [S0]) rk1 dp2 ct1
  have hdup5 : (mkSparseDiagLinearResidues 2 5 2 1 [0, 0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1)).body = [4, 4] := by decide +kernel
  have hok5_val : (mkSparseDiagLinearResidues 2 5 2 1 [0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1)).body = [2, 2] := by decide +kernel
  have hdupR : (mkSparseDiagLinearRescaleResidues 2 5 3 2 1 [0, 0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1)).body = [2, 2] := by decide +kernel
  have hokR_val : (mkSparseDiagLinearRescaleResidues 2 5 3 2 1 [0] [[[([0, 0], [0, 0])]]] [[2, 0]]
      (mkCtResidues ct1)).body = [1, 1] := by decide +kernel
  refine ⟨fun h => absurd (hS0_q0 ▸ hS0_spec ▸ congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (hdup5 ▸ hok5_val ▸ congrArg MKCtResidues.body (h.trans hok5.symm)) (by decide),
    fun h => absurd (hok5_val ▸ congrArg MKCtResidues.body (h.trans hok5.symm)) (by decide),
    fun h => absurd (hdupR ▸ hokR_val ▸ congrArg MKCtResidues.body (h.trans hokR.symm)) (by decide),
    fun h => absurd (hokR_val ▸ congrArg MKCtResidues.body (h.trans hokR.symm)) (by decide)⟩

-- Guard separations (≠) for mkSparseDiagLinear{,Rescale}CombineResidues_eq.
private example :
    let S0 : Finset (Fin (2 ^ 1 / 2)) := {⟨0, by decide⟩}
    let rk0 : Fin 1 → Fin 0 → KeySwitchKey 2 0 1 := fun _ i => i.elim0
    let rk2 (q : ℕ) : Fin 1 → Fin 2 → KeySwitchKey 2 q 1 := fun _ _ => ⟨![⟨0, 0⟩]⟩
    let dp1 : Fin 1 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let dp2 : Fin 1 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![2, 0]
    let ct0 : MKCiphertext 0 2 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1, 1]⟩
    let ct2 (q : ℕ) : MKCiphertext 2 2 q := ⟨![0, 0], 0⟩
    let eOpp : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![-1, 0]]
    mkSparseDiagLinearCombineResidues 2 0 0 2 1 [0] [[]] [[1, -1]] (mkCtResidues ct0) [] [] ≠
      polyResidues (mkCombine (mkSparseDiagLinear 2 1 S0 rk0 dp1 ct0) Fin.elim0).coeffs ∧
    mkSparseDiagLinearCombineResidues 2 0 1 2 1 []
        (List.ofFn fun j => kskFamilyResidues (rk2 0 j))
        (List.ofFn fun j => List.ofFn (dp2 j).coeffs)
        (mkCtResidues (ct2 0)) [[0, 0], [0, 0]] [[0, 0], [-1, 0]] ≠
      polyResidues (mkCombine (mkSparseDiagLinear (m := 1) 2 1 ∅ (rk2 0) dp2 (ct2 0))
        fun i => mkPartial 1 (mkSparseDiagLinear (m := 1) 2 1 ∅ (rk2 0) dp2 (ct2 0))
          i 0 (eOpp i)).coeffs ∧
    mkSparseDiagLinearRescaleCombineResidues 2 5 0 1 2 1 []
        (List.ofFn fun j => kskFamilyResidues (rk2 5 j))
        (List.ofFn fun j => List.ofFn (dp2 j).coeffs)
        (mkCtResidues (ct2 5)) [[0, 0], [0, 0]] [[0, 0], [-1, 0]] ≠
      polyResidues (mkCombine (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 ∅ (rk2 5) dp2 (ct2 5))
        fun i => mkPartial 1 (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 ∅ (rk2 5) dp2 (ct2 5))
          i 0 (eOpp i)).coeffs := by
  intro S0 rk0 rk2 dp1 dp2 ct0 ct2 eOpp
  refine ⟨fun h => by
      have hl : mkSparseDiagLinearCombineResidues 2 0 0 2 1 [0] [[]] [[1, -1]]
          (mkCtResidues ct0) [] [] = [1, 1] := by decide +kernel
      have hr : polyResidues (mkCombine (mkSparseDiagLinear 2 1 S0 rk0 dp1 ct0)
          Fin.elim0).coeffs = [2, 0] := by
        simp only [mkCombine, Finset.univ_eq_empty, Finset.sum_empty, mkSparseDiagLinear,
          show S0 ≠ ∅ by decide, ↓reduceIte, Finset.sort_singleton, List.map_singleton,
          List.sum_singleton, Vector.getElem_ofFn, Fin.eta, materializePoly_eq, mkRotStep,
          S0, dp1, ct0, polyResidues]
        decide +kernel
      exact absurd (hl ▸ hr ▸ h) (by decide),
    fun h => by
      have hl : mkSparseDiagLinearCombineResidues 2 0 1 2 1 []
          (List.ofFn fun j => kskFamilyResidues (rk2 0 j))
          (List.ofFn fun j => List.ofFn (dp2 j).coeffs)
          (mkCtResidues (ct2 0)) [[0, 0], [0, 0]] [[0, 0], [-1, 0]] = [0, 0] := by
        simp only [mkSparseDiagLinearCombineResidues, mkSparseDiagLinearResidues,
          List.isEmpty_nil, Bool.true_or, ↓reduceIte]
        decide +kernel
      have hr : polyResidues (mkCombine (mkSparseDiagLinear (m := 1) 2 1 ∅ (rk2 0) dp2 (ct2 0))
          fun i => mkPartial 1 (mkSparseDiagLinear (m := 1) 2 1 ∅ (rk2 0) dp2 (ct2 0))
            i 0 (eOpp i)).coeffs = [1, 0] := by
        simp only [mkCombine, mkPartial, mkSparseDiagLinear, ↓reduceIte, eOpp, polyResidues,
          List.ofFn_succ, List.ofFn_zero]
        decide +kernel
      exact absurd (hl ▸ hr ▸ h) (by decide),
    fun h => by
      have hl : mkSparseDiagLinearRescaleCombineResidues 2 5 0 1 2 1 []
          (List.ofFn fun j => kskFamilyResidues (rk2 5 j))
          (List.ofFn fun j => List.ofFn (dp2 j).coeffs)
          (mkCtResidues (ct2 5)) [[0, 0], [0, 0]] [[0, 0], [-1, 0]] = [0, 0] := by
        simp only [mkSparseDiagLinearRescaleCombineResidues, mkSparseDiagLinearRescaleResidues,
          List.isEmpty_nil, Bool.true_or, ↓reduceIte]
        decide +kernel
      have hr : polyResidues
          (mkCombine (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 ∅ (rk2 5) dp2 (ct2 5))
            fun i => mkPartial 1 (mkSparseDiagLinearRescale (m := 1) 5 0 2 1 ∅ (rk2 5) dp2 (ct2 5))
              i 0 (eOpp i)).coeffs = [1, 0] := by
        simp only [mkCombine, mkPartial, mkSparseDiagLinearRescale, ↓reduceIte, eOpp, polyResidues,
          List.ofFn_succ, List.ofFn_zero]
        decide +kernel
      exact absurd (hl ▸ hr ▸ h) (by decide)⟩

end Cslib.Crypto.RLWE.MultiKey
