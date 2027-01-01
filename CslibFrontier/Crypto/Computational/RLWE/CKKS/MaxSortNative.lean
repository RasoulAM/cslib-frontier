/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSortNative.Core
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Abs, Max, and Bitonic Sort

Re-exports the native residue-list definitions, `q ≤ 1` collapse lemmas, and exact semantic and
centered-integer-decryption equivalences from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative/Core.lean`, proves the eight
`CKKS.decode` and error-bound bridges against
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`,
and supplies eleven uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates
plus concrete active, boundary, and input-separation witnesses (background: [Batcher1968],
[CheonKimKimSong2017], [LeeLeeLeeKimNo2021]).

## Scope

The four `decode_*_eq_decrypt` bridges guard level bounds with `m ≠ 0 →` alongside the
output-modulus/size guards from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative/Core.lean`;
`decode_ckksAbsDecryptResidues_error_le` and `decode_ckksCompareSwapDecryptResidues_error_le` take
unconditional level bounds, while `decode_ckksTournamentMaxDecryptResidues_error_le` and
`decode_ckksBitonicSortDecryptResidues_error_le` guard their level bounds with `2 < P.q ℓ →`
(where `j : Fin (2 ^ m / 2)` forces `m ≥ 1`, `r ≥ 1` gives `*Err ≥ 2`, and `r = 0` with `P.q ℓ ≤ 2`
forces `msg + e = 0`).

All eleven `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in unary
(`encUnary`). Level `ℓ`, moduli and keys (`keys : CKKSLeveledKeysResidues`), precomputed step,
comparison, round, and layer leaf tables (`stepLeaves`, `compLeaves`, `roundLeaves`,
`layerLeaves`), direction flag `ascending`, `depth`, step pair `kj`, signed secret key `s_key`,
`CKKSPlainInput` records, masks, messages, errors, and ciphertexts use binary encodings (`encNat`,
`encBool`, `encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`,
`encCKKSPlainInput`, `encIntTable`, `encList encIntTable`, `encRoundLeaves`). The sign iteration
count `k`, round
count `r`, merge height `m`, and sort depth are derived directly from the encoded table and
ciphertext list lengths, so there are no unary `k`, `r`, `m`, or `depth` arguments.
`leveledKeysResidues`, `signStepLeafTables`, `chebBSGSLeafCoeffs`, `reluRoundLeaves`, and
`stageRoundLeaves` are `noncomputable` representation maps passed as precomputed binary inputs, so
the PPT bounds are polynomial in their encoded sizes rather than in binary `k`, `r`, or real
coefficients. Complex-slot `CKKS.decode` is `noncomputable` and lies outside the PPT theorems
(which cover residue evaluation and centered integer decryption only). All 29 headline theorems are
registered in `CslibFrontierResults.Entries.CKKSMaxSortNative`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.encRoundLeaves`: binary encoding of lists of `(stepLeaves, compLeaves)`
  ReLU round leaf tables.

## Main results

* `Cslib.Crypto.RLWE.CKKS.decode_ckksAbsDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksCompareSwapDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksTournamentMaxDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBitonicSortDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksAbsDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksCompareSwapDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksTournamentMaxDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBitonicSortDecryptResidues_error_le`: `CKKS.decode` bridges
  and worst-case error bounds.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksAbsResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksCompareSwapResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksTournamentMaxResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBitonicCompareLayerResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBitonicLayerStepResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBitonicMergeResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBitonicSortResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksAbsDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksCompareSwapDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksTournamentMaxDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBitonicSortDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates (only `d` is unary).

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Conference
  Proceedings, vol. 32, pp. 307–314, 1968.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, pp. 618–647, Springer
  International Publishing, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Analytic `CKKS.decode` and Error-Bound Bridges -/

/-- Decoding `ckksAbsDecryptResidues` agrees with `CKKS.decrypt` on `ckksAbs` for all
`m, k, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top`. -/
theorem decode_ckksAbsDecryptResidues_eq_decrypt {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * k))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksAbsDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P k (ℓ + 1)) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksAbs P rlk k ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_of_eq_centerLift P s_key _ _
      (ckksAbsDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding both outputs of `ckksCompareSwapDecryptResidues` agrees with `CKKS.decrypt` on both
outputs of `ckksCompareSwap` for all `m, k, ℓ, top : ℕ` with
`m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top`. -/
theorem decode_ckksCompareSwapDecryptResidues_eq_decrypt {m k ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m))
    (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    let out := ckksCompareSwapDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
      (signStepLeafTables P k (ℓ + 1 + 3)) (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
      (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
      (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
      (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)
    let res := ckksCompareSwap P rlk k ℓ
      (encrypt (castPoly s_key) a_a msg_a e_a) (encrypt (castPoly s_key) a_b msg_b e_b)
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => out.1.getD i.val 0) =
        decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) res.1 ∧
      decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => out.2.getD i.val 0) =
        decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) res.2 := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨funext fun j => Fin.elim0 (by simpa using j),
      funext fun j => Fin.elim0 (by simpa using j)⟩
  · have h := ckksCompareSwapDecryptResidues_eq P rlk (htop hm) s_key a_a a_b msg_a e_a msg_b e_b
    exact ⟨decode_of_eq_centerLift P s_key _ _ (congrArg Prod.fst h),
      decode_of_eq_centerLift P s_key _ _ (congrArg Prod.snd h)⟩

/-- Decoding `ckksTournamentMaxDecryptResidues` agrees with `CKKS.decrypt` on `ckksTournamentMax`
for all `m, k, ℓ, r, top : ℕ` with `m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top`.
-/
theorem decode_ckksTournamentMaxDecryptResidues_eq_decrypt {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m))
    (a : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + r * (1 + 3 * (k + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    let cts := Vector.ofFn fun i => encrypt (castPoly s_key) (a i) (msg i) (e i)
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksTournamentMaxDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (stageRoundLeaves P k ℓ r) (List.ofFn s_key.coeffs) inputs).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTournamentMax P rlk k ℓ r cts) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_of_eq_centerLift P s_key _ _
      (ckksTournamentMaxDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding entry `p` of `ckksBitonicSortDecryptResidues` agrees with `CKKS.decrypt` on entry `p`
of `ckksBitonicSort` for all `m, k, ℓ, r, top : ℕ` with
`m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top`. -/
theorem decode_ckksBitonicSortDecryptResidues_eq_decrypt {m k ℓ r top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) →
      ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top)
    (ascending : Bool) (s_key : Negacyclic ℤ (2 ^ m))
    (a : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q
      (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) (p : Fin (BitonicSort.arity r)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    let cts := Vector.ofFn fun i => encrypt (castPoly s_key) (a i) (msg i) (e i)
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        ((ckksBitonicSortDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (stageRoundLeaves P k ℓ (BitonicSort.numBitonicLayers r)) ascending
          (List.ofFn s_key.coeffs) inputs).getD p.val []).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        ((ckksBitonicSort P rlk k ℓ r ascending cts).get p) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · have h := ckksBitonicSortDecryptResidues_eq P rlk (htop hm) ascending s_key a msg e
    refine decode_of_eq_centerLift P s_key _ _ ?_
    rw [h, List.getD_ofFn_of_lt _ p.isLt []]

/-- End-to-end decoding error bound chaining `ckksAbsDecryptResidues` to
`CKKS.decrypt_ckksAbs_error_le`. -/
theorem decode_ckksAbsDecryptResidues_error_le {m k₁ k₂ ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + 1 + 3 * (k₁ + k₂) ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k₁ + k₂)))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ} (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksAbsErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksAbsDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (signStepLeafTables P (k₁ + k₂) (ℓ + 1)) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j - ((|x j| : ℝ) : ℂ)‖ ≤
      ckksAbsErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ + max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  rw [decode_ckksAbsDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a msg e]
  exact decrypt_ckksAbs_error_le P s_key rlk k₁ k₂ ℓ hrlk (encrypt (castPoly s_key) a msg e)
    (msg + e) x (by rw [phase_encrypt, map_add]) hx hE hnowrap hk₁ j

/-- End-to-end decoding error bound chaining `ckksCompareSwapDecryptResidues` to
`CKKS.decrypt_ckksCompareSwap_error_le`. -/
theorem decode_ckksCompareSwapDecryptResidues_error_le {m k₁ k₂ ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + 1 + 3 * (k₁ + k₂ + 1) ≤ top)
    (a_a a_b : Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1)))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ : ℝ}
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg_a + e_a) j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg_b + e_b) j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b)
    (hnowrap : P.Δ ℓ + ckksCompareSwapErr P (k₁ + k₂) ℓ E_a E_b < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    let out := ckksCompareSwapDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
      (signStepLeafTables P (k₁ + k₂) (ℓ + 1 + 3))
      (chebBSGSLeafCoeffs P 1 1 (ℓ + 1) compStepCoeffs)
      (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
      (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
      (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)
    let ε := ckksCompareSwapErr P (k₁ + k₂) ℓ E_a E_b / P.Δ ℓ +
      (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => out.1.getD i.val 0) j
        - ((min (a j) (b j) : ℝ) : ℂ)‖ ≤ ε ∧
      ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => out.2.getD i.val 0)
        j - ((max (a j) (b j) : ℝ) : ℂ)‖ ≤ ε := by
  obtain ⟨h1, h2⟩ := decode_ckksCompareSwapDecryptResidues_eq_decrypt P rlk (fun _ _ => htop)
    s_key a_a a_b msg_a e_a msg_b e_b
  dsimp only
  rw [h1, h2]
  exact decrypt_ckksCompareSwap_error_le P s_key rlk k₁ k₂ ℓ hrlk
    (encrypt (castPoly s_key) a_a msg_a e_a) (encrypt (castPoly s_key) a_b msg_b e_b)
    (msg_a + e_a) (msg_b + e_b) a b (by rw [phase_encrypt, map_add])
    (by rw [phase_encrypt, map_add]) ha hb hab hE_a hE_b hnowrap hk₁ j

private theorem rescaleNoise_ge_one {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) :
    1 ≤ rescaleNoise P :=
  one_le_mul_of_one_le_of_one_le
    (by
      have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
      cast_linarith)
    (by
      have : (0 : ℝ) ≤ (2 ^ m : ℕ) * (P.secretBound : ℝ) := by positivity
      linarith)

private theorem dropErr_ge_one {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (ℓ : ℕ) {M E : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E) : 1 ≤ dropErr P ℓ M E :=
  (rescaleNoise_ge_one P hm).trans (le_add_of_nonneg_left (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (mul_nonneg (add_nonneg (P.Δ_pos _).le (by norm_num)) hE)
      (div_nonneg (mul_nonneg (P.Δ_pos _).le hM) (by norm_num)))))

private theorem mulRescaleErr_ge_one {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (ℓ : ℕ)
    {M₁ M₂ E₁ E₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    1 ≤ mulRescaleErr P ℓ M₁ M₂ E₁ E₂ := by
  have := (P.Δ_pos (ℓ + 1)).le
  exact (rescaleNoise_ge_one P hm).trans (le_add_of_nonneg_left (by positivity))

private theorem dropLevelsErr_ge {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M) :
    ∀ r ℓ {E : ℝ}, 0 ≤ E → 0 ≤ dropLevelsErr P M r ℓ E ∧ (r ≠ 0 → 1 ≤ dropLevelsErr P M r ℓ E)
  | 0, _, _, hE => ⟨hE, fun h => absurd rfl h⟩
  | r + 1, ℓ, E, hE =>
    have h1 := zero_le_one.trans (dropErr_ge_one P hm (ℓ + r) hM hE)
    ⟨(dropLevelsErr_ge P hm hM r ℓ h1).1, fun _ => by
      cases r with
      | zero => exact dropErr_ge_one P hm ℓ hM hE
      | succ r' => exact (dropLevelsErr_ge P hm hM (r' + 1) ℓ h1).2 r'.succ_ne_zero⟩

private theorem ckksReluErr_ge_one {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (k ℓ : ℕ) {E : ℝ}
    (hE : 0 ≤ E) : 1 ≤ ckksReluErr P k ℓ E :=
  mulRescaleErr_ge_one P hm ℓ zero_le_one zero_le_one
    (dropLevelsErr_ge P hm zero_le_one (3 * (k + 1)) (ℓ + 1) hE).1
    (ckksChebBSGSErr_pos P 1 1 (ℓ + 1) _ compStepCoeffs).le

private theorem ckksCompareSwapErr_ge_two {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (k ℓ : ℕ)
    {E : ℝ} (hE : 0 ≤ E) : 2 ≤ ckksCompareSwapErr P k ℓ E E :=
  le_trans (by norm_num) (add_le_add (le_trans ((dropLevelsErr_ge P hm zero_le_one
    (1 + 3 * (k + 1)) ℓ hE).2 (by omega)) (le_max_left _ _))
    (ckksReluErr_ge_one P hm k ℓ (add_nonneg hE hE)))

private theorem ckksTournamentMaxErr_ge {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (k : ℕ) :
    ∀ r ℓ {E : ℝ}, 0 ≤ E → 0 ≤ ckksTournamentMaxErr P k ℓ r E ∧
      (r ≠ 0 → 2 ≤ ckksTournamentMaxErr P k ℓ r E)
  | 0, _, _, hE => ⟨hE, fun h => absurd rfl h⟩
  | r + 1, ℓ, E, hE =>
    let hE' := (ckksTournamentMaxErr_ge P hm k r (ℓ + (1 + 3 * (k + 1))) hE).1
    let h2 := le_trans (by norm_num) (add_le_add
      ((dropLevelsErr_ge P hm (by norm_num) (1 + 3 * (k + 1)) ℓ hE').2 (by omega))
      (ckksReluErr_ge_one P hm k ℓ (add_nonneg hE' hE')))
    ⟨le_trans (by norm_num) h2, fun _ => h2⟩

private theorem ckksBitonicSortErr_ge_two {m : ℕ} (P : LeveledParams m) (hm : 1 ≤ m) (k ℓ r : ℕ)
    (hr : r ≠ 0) {E : ℝ} (hE : 0 ≤ E) : 2 ≤ ckksBitonicSortErr P k ℓ r E := by
  have hM : ∀ n ℓ' E', 0 ≤ E' → 0 ≤ ckksBitonicMergeErr P k ℓ' n E' ∧
      (n ≠ 0 → 2 ≤ ckksBitonicMergeErr P k ℓ' n E') := fun n => by
    induction n with
    | zero => exact fun _ _ h => ⟨h, fun hn => absurd rfl hn⟩
    | succ n ih =>
      intro ℓ' E' hE'
      have h2 := ckksCompareSwapErr_ge_two P hm k (ℓ' + n * (1 + 3 * (k + 1))) hE'
      refine ⟨(ih ℓ' _ (le_trans (by norm_num) h2)).1, fun _ => ?_⟩
      cases n with
      | zero => exact h2
      | succ n' => exact (ih ℓ' _ (le_trans (by norm_num) h2)).2 n'.succ_ne_zero
  have hS : ∀ r' ℓ', 0 ≤ ckksBitonicSortErr P k ℓ' r' E := fun r' =>
    Nat.rec (fun _ => hE) (fun r' ih ℓ' => (hM (r' + 1) ℓ' _ (ih _)).1) r'
  cases r with
  | zero => exact absurd rfl hr
  | succ r' => exact (hM (r' + 1) ℓ _ (hS r' _)).2 r'.succ_ne_zero

private theorem ckksDecryptIntResidues_encrypt_zero (d q : ℕ) (s a : List ℕ) (m e : List ℤ)
    (hz : ∀ i < d, m.getD i 0 + e.getD i 0 = 0) :
    ckksDecryptIntResidues d q s (ckksEncryptResidues d q s a m e) = List.replicate d 0 := by
  have hltq (x : ℤ) : (x % (q : ℤ)).toNat % q = (x % (q : ℤ)).toNat ∧
      (((x % (q : ℤ)).toNat : ℤ) % (q : ℤ)).toNat = (x % (q : ℤ)).toNat :=
    (Nat.eq_zero_or_pos q).elim (fun h => by
        subst h
        cases x <;> simp) fun hq =>
      let hlt := (Int.toNat_lt (Int.emod_nonneg x (by omega))).mpr (Int.emod_lt_of_pos x (by omega))
      ⟨Nat.mod_eq_of_lt hlt, by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt), Int.toNat_natCast]⟩
  have hbody : padResidues d q ((List.range d).map fun i =>
      ((((negacyclicMulResidues d q (padResidues d q a) (padResidues d q s)).getD i 0 : ℤ) +
        m.getD i 0 + e.getD i 0) % (q : ℤ)).toNat) =
      negacyclicMulResidues d q (padResidues d q a) (padResidues d q s) :=
    List.ext_getElem (by simp [padResidues]) fun i hi _ => by
      have hid : i < d := by simpa [padResidues] using hi
      have hzi : m[i]?.getD 0 + e[i]?.getD 0 = 0 := by
        simpa [List.getD_eq_getElem?_getD] using hz i hid
      simp only [padResidues, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hid, Option.map_some, Option.getD_some,
        add_assoc, hzi, add_zero, negacyclicMulResidues]
      rw [(hltq _).2, (hltq _).1]
  have hpad : padResidues d q (padResidues d q a) = padResidues d q a :=
    List.ext_getElem (by simp [padResidues]) fun i hi _ => by
      simp [padResidues, List.getD_eq_getElem?_getD, show i < d by simpa [padResidues] using hi]
  dsimp only [ckksDecryptIntResidues, ckksEncryptResidues]
  rw [hpad, hbody]
  exact List.ext_getElem (by simp [subResidues]) fun _ _ _ => by
    simp [subResidues, valMinAbsResidue]

private theorem decode_zero_of_q_le_two {m ℓ : ℕ} (P : LeveledParams m)
    (hq : P.q ℓ ≤ 2) (msg e : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ)
    {E_in : ℝ} (hx : ∀ j, |x j| ≤ 1 / 2)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + E_in < (P.q ℓ : ℝ) / 2) (j : Fin (2 ^ m / 2)) :
    (∀ i < 2 ^ m, (List.ofFn msg.coeffs).getD i 0 + (List.ofFn e.coeffs).getD i 0 = 0) ∧
      ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (Negacyclic.ofCoeffs fun i => (List.replicate (2 ^ m) (0 : ℤ)).getD i.val 0) j -
        (x j : ℂ)‖ ≤ E_in / P.Δ ℓ := by
  have hme0 : msg + e = 0 := by
    ext k
    have hk := abs_coeffs_int_le_of_approx (one_le_of_fin_half j) (P.Δ_pos ℓ).le (msg + e)
      (fun j' => (x j' : ℂ)) (fun j' => by simpa [Complex.norm_real] using hx j')
      (by simpa using hE) k
    exact Int.abs_lt_one_iff.mp
      (by exact_mod_cast (by cast_linarith : |((msg + e).coeffs k : ℝ)| < 1))
  refine ⟨fun i hi => by
      simpa [List.getD_eq_getElem?_getD, hi] using
        congrArg (fun p : Negacyclic ℤ (2 ^ m) => p.coeffs ⟨i, hi⟩) hme0, ?_⟩
  have hEj := hE j
  rw [hme0, map_zero, Pi.zero_apply, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (P.Δ_pos ℓ), Complex.norm_real, Real.norm_eq_abs] at hEj
  rw [show (Negacyclic.ofCoeffs fun i : Fin (2 ^ m) =>
      (List.replicate (2 ^ m) (0 : ℤ)).getD i.val 0) = 0 from
    by
      ext i
      simp [List.getD_eq_getElem?_getD, i.isLt]]
  simpa [decode_apply, norm_neg, Complex.norm_real, Real.norm_eq_abs] using
    (le_div_iff₀' (P.Δ_pos ℓ)).mpr hEj

/-- End-to-end decoding error bound chaining `ckksTournamentMaxDecryptResidues` to
`CKKS.decrypt_ckksTournamentMax_error_le`. -/
theorem decode_ckksTournamentMaxDecryptResidues_error_le {m k₁ k₂ ℓ r top : ℕ}
    (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (htop : 2 < P.q ℓ → ℓ + r * (1 + 3 * (k₁ + k₂ + 1)) ≤ top)
    (a : Fin (BitonicSort.arity r) →
      Negacyclic (ZMod (P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hx : ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg p + e p) j -
      (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))) : ℂ) * (x p j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + ckksTournamentMaxErr P (k₁ + k₂) ℓ r E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
          (ckksTournamentMaxDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
            (stageRoundLeaves P (k₁ + k₂) ℓ r) (List.ofFn s_key.coeffs) inputs).getD i.val 0) j -
        ((Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩)
          (fun p => x p j) : ℝ) : ℂ)‖ ≤
      ckksTournamentMaxErr P (k₁ + k₂) ℓ r E_in / P.Δ ℓ +
        (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) := by
  dsimp only
  by_cases hq2 : 2 < P.q ℓ
  · rw [decode_ckksTournamentMaxDecryptResidues_eq_decrypt P rlk (fun _ _ => htop hq2)
      s_key a msg e]
    exact decrypt_ckksTournamentMax_error_le P s_key rlk k₁ k₂ ℓ r hrlk _
      (fun p => msg p + e p) x (fun p => by
        simp [Vector.get, phase_encrypt, map_add, Fin.cast]) hx hE hnowrap hk₁ j
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain ⟨hz, hb⟩ := decode_zero_of_q_le_two P (Nat.le_of_not_lt hq2) (msg ⟨0, by decide⟩)
        (e ⟨0, by decide⟩) (x ⟨0, by decide⟩) (hx _) (by simpa using hE _)
        (by simpa [ckksTournamentMaxErr] using hnowrap) j
      have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
          (fun p : Fin (BitonicSort.arity 0) => x p j) = x ⟨0, by decide⟩ j := by
        have huniv : ∀ p ∈ (Finset.univ : Finset (Fin (BitonicSort.arity 0))),
            x p j = x ⟨0, by decide⟩ j := fun p _ =>
          congrArg (fun q => x q j) (Fin.ext (by
            have := p.isLt
            simp [BitonicSort.arity] at this
            omega))
        exact le_antisymm (Finset.sup'_le _ _ fun p hp => (huniv p hp).le)
          (Finset.le_sup' (f := fun p => x p j) (Finset.mem_univ _))
      rw [show ckksTournamentMaxDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (stageRoundLeaves P (k₁ + k₂) ℓ 0) (List.ofFn s_key.coeffs) _ =
          List.replicate (2 ^ m) 0 by
        simp only [stageRoundLeaves, List.ofFn_eq_map,
          show List.finRange (BitonicSort.arity 0) = [⟨0, by decide⟩] from rfl,
          List.map_cons, List.map_nil, ckksTournamentMaxDecryptResidues, List.foldl_nil,
          Nat.add_zero]
        exact ckksDecryptIntResidues_encrypt_zero _ _ _ _ _ _
          (by simpa [List.ofFn_eq_map] using hz), hsup]
      simpa [ckksTournamentMaxErr] using hb
    · exfalso
      have hEnn : 0 ≤ E_in := (norm_nonneg _).trans
        (hE ⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩ j)
      have h2 := (ckksTournamentMaxErr_ge P (one_le_of_fin_half j) (k₁ + k₂) r ℓ hEnn).2 hr.ne'
      cast_linarith [P.Δ_pos ℓ]

/-- End-to-end decoding error bound chaining `ckksBitonicSortDecryptResidues` to
`CKKS.decrypt_ckksBitonicSort_error_le`. -/
theorem decode_ckksBitonicSortDecryptResidues_error_le {m k₁ k₂ ℓ r top : ℕ}
    (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (htop : 2 < P.q ℓ → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1)) ≤ top)
    (ascending : Bool)
    (a : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q
      (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))))) (2 ^ m))
    (msg e : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hx : ∀ p j, |x p j| ≤ 1 / 2)
    (hE : ∀ p j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg p + e p) j -
      (P.Δ (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) : ℂ) * (x p j : ℂ)‖ ≤
        E_in)
    (hnowrap : P.Δ ℓ * (1 / 2) + ckksBitonicSortErr P (k₁ + k₂) ℓ r E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (p : Fin (BitonicSort.arity r))
    (j : Fin (2 ^ m / 2)) :
    let inputs := List.ofFn fun i =>
      CKKSPlainInput.mk (polyResidues (a i).coeffs) (List.ofFn (msg i).coeffs)
        (List.ofFn (e i).coeffs)
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
          ((ckksBitonicSortDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
            (stageRoundLeaves P (k₁ + k₂) ℓ (BitonicSort.numBitonicLayers r)) ascending
            (List.ofFn s_key.coeffs) inputs).getD p.val []).getD i.val 0) j -
        ((BitonicSort.sort id r ascending (fun q => x q j) p : ℝ) : ℂ)‖ ≤
      ckksBitonicSortErr P (k₁ + k₂) ℓ r E_in / P.Δ ℓ +
        (BitonicSort.numBitonicLayers r : ℝ) *
          ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) := by
  dsimp only
  by_cases hq2 : 2 < P.q ℓ
  · rw [decode_ckksBitonicSortDecryptResidues_eq_decrypt P rlk (fun _ _ => htop hq2) ascending
      s_key a msg e p]
    exact decrypt_ckksBitonicSort_error_le P s_key rlk k₁ k₂ ℓ r hrlk ascending _
      (fun q => msg q + e q) x (fun q => by
        simp [Vector.get, phase_encrypt, map_add, Fin.cast]) hx hE hnowrap hk₁ p j
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hp0 : p = ⟨0, by decide⟩ := Fin.ext (by
        have := p.isLt
        simp [BitonicSort.arity] at this
        omega)
      subst hp0
      obtain ⟨hz, hb⟩ := decode_zero_of_q_le_two P (Nat.le_of_not_lt hq2) (msg ⟨0, by decide⟩)
        (e ⟨0, by decide⟩) (x ⟨0, by decide⟩) (hx _)
        (by simpa [BitonicSort.numBitonicLayers] using hE _)
        (by simpa [ckksBitonicSortErr] using hnowrap) j
      rw [show (ckksBitonicSortDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (stageRoundLeaves P (k₁ + k₂) ℓ (BitonicSort.numBitonicLayers 0)) ascending
          (List.ofFn s_key.coeffs) _).getD 0 [] = List.replicate (2 ^ m) 0 by
        simp only [BitonicSort.numBitonicLayers, List.ofFn_eq_map,
          show List.finRange (BitonicSort.arity 0) = [⟨0, by decide⟩] from rfl,
          List.map_cons, List.map_nil, ckksBitonicSortDecryptResidues, ckksBitonicSortResidues,
          List.length_singleton, show (1 : ℕ).size = 1 from rfl, Nat.sub_self, List.range_zero,
          List.flatMap_nil, List.zip_nil_left, List.foldl_nil, Nat.add_zero, List.getD_cons_zero]
        exact ckksDecryptIntResidues_encrypt_zero _ _ _ _ _ _
          (by simpa [List.ofFn_eq_map] using hz)]
      simpa [ckksBitonicSortErr, BitonicSort.numBitonicLayers, BitonicSort.sort] using hb
    · exfalso
      have hEnn : 0 ≤ E_in := (norm_nonneg _).trans
        (hE ⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩ j)
      have h2 := ckksBitonicSortErr_ge_two P (one_le_of_fin_half j) (k₁ + k₂) ℓ r hr.ne' hEnn
      cast_linarith [P.Δ_pos ℓ]

/-! ### 2. Local Ciphertext Bounds for Fold Invariants -/

private def ctBnd (maxLen maxBits : ℕ) (ct : List ℕ × List ℕ) : Prop :=
  ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen ∧
    (∀ r ∈ ct.1, (encNat r).length ≤ maxBits) ∧ (∀ r ∈ ct.2, (encNat r).length ≤ maxBits)

private theorem ctBnd_enc_le {maxLen maxBits : ℕ} {ct : List ℕ × List ℕ}
    (h : ctBnd maxLen maxBits ct) :
    (encCtResidues ct).length ≤ 3 * (maxLen * (2 * maxBits + 1)) + 1 := by
  obtain ⟨hl1, hl2, hb1, hb2⟩ := h
  have h1 := length_encList_le_mul encNat hl1 hb1
  have h2 := length_encList_le_mul encNat hl2 hb2
  enc_len [encCtResidues]

private theorem keysQs_getD_le {maxBits : ℕ} (keys : CKKSLeveledKeysResidues) (k : ℕ)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat (keys.qs.getD k 0)).length ≤ maxBits :=
  have hqs : (encList encNat keys.qs).length ≤ (encCKKSLeveledKeysResidues keys).length := by
    enc_len [encCKKSLeveledKeysResidues_apply]
  (List.getD_mem_or keys.qs k 0).elim
    (fun h => ((length_le_encList_of_mem encNat h).trans hqs).trans (by omega))
    (fun h => h.symm ▸ (Nat.le_add_right _ _).trans hk)

private theorem modSwitch_ctBnd (q q' maxLen maxBits : ℕ) (ct : List ℕ × List ℕ)
    (hl : ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen) (hq'B : (encNat q').length ≤ maxBits)
    (hzB : (encNat 0).length ≤ maxBits) : ctBnd maxLen maxBits (ctModSwitchResidues q q' ct) :=
  let hb r := if h : q ≤ 1 ∨ q' ≤ 1 then
      (Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one h r) ▸ hzB
    else let _ : NeZero q' := ⟨by omega⟩
      (ZMod.modulusSwitchResidue_eq_val (by omega : 0 < q) (by omega : 0 < q') r) ▸
        (length_encNat_mono (ZMod.val_lt _).le).trans hq'B
  ⟨by simpa [ctModSwitchResidues] using hl.1, by simpa [ctModSwitchResidues] using hl.2,
   fun _ hr => (List.mem_map.mp hr).elim fun _ h => h.2 ▸ hb _,
   fun _ hr => (List.mem_map.mp hr).elim fun _ h => h.2 ▸ hb _⟩

private theorem dropLevels_ctBnd (d maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (k ℓ : ℕ) (ct : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hct : ctBnd maxLen maxBits ct) : ctBnd maxLen maxBits (ckksDropLevelsResidues d k ℓ K ct) :=
  Nat.rec (motive := fun n => ctBnd maxLen maxBits ((List.range n).foldl (fun acc i =>
      ckksDropLevelResidues d (K.qs.getD (ℓ + min k K.qs.length - 1 - i + 1) 0)
        (K.qs.getD (ℓ + min k K.qs.length - 1 - i) 0)
        (K.deltas.getD (ℓ + min k K.qs.length - 1 - i + 1) 0) acc) ct)) hct (fun _ _ => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [ckksDropLevelResidues, ckksLinCombRescaleResidues]
      split_ifs
      · simp [ctBnd, hd]
      · exact modSwitch_ctBnd _ _ maxLen maxBits _
          ⟨by simpa [ctAddResidues, addResidues] using (min_le_left _ _).trans (by simp [hd]),
           by simpa [ctAddResidues, addResidues] using (min_le_left _ _).trans (by simp [hd])⟩
          (keysQs_getD_le K _ hk) ((Nat.le_add_right _ _).trans hk)) (min k K.qs.length)

private theorem ctAddSub_drop_relu_ctBnd (d lvl maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (x y : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hx : ctBnd maxLen maxBits x) :
    let dr := ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) lvl K x
    let rel := ckksReluResidues d lvl K sL cL y
    let qLo := K.qs.getD lvl 0
    ctBnd maxLen maxBits (ctAddResidues qLo dr rel) ∧
      ctBnd maxLen maxBits (ctSubResidues qLo dr rel) := by
  let dr := ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) lvl K x
  let rel := ckksReluResidues d lvl K sL cL y
  obtain ⟨hd1, hd2, hb1, hb2⟩ := dropLevels_ctBnd d maxLen maxBits K _ lvl x hd hk hx
  have hrz : K.qs.getD lvl 0 = 0 → ∀ r ∈ rel.1 ++ rel.2, r = 0 := fun hq0 => by
    cases hq : K.qs.getD (lvl + 1) 0 with
    | zero => simp [rel, ckksReluResidues, show K.qs[lvl]?.getD 0 = 0 from hq0,
        show K.qs[lvl + 1]?.getD 0 = 0 from hq, ckksMulRescaleResidues_zero_q]
    | succ q'' =>
      intro r hr
      simp only [rel, ckksReluResidues, ckksMulRescaleResidues, mulRelinResidues,
        ctModSwitchResidues, ← List.map_append, List.mem_map] at hr
      exact hr.elim fun _ hx =>
        hx.2 ▸ Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr (by omega)) _
  have hboth (f : ℕ → ℕ → ℕ) (h0 : K.qs.getD lvl 0 = 0 → ∀ a b, b = 0 → f a b = a)
      (hp : 0 < K.qs.getD lvl 0 → ∀ a b, f a b < K.qs.getD lvl 0) : ctBnd maxLen maxBits
      ((dr.1.zip rel.1).map fun p => f p.1 p.2, (dr.2.zip rel.2).map fun p => f p.1 p.2) :=
    let hf (a b : ℕ) (h : a ∈ dr.1 ∧ b ∈ rel.1 ∨ a ∈ dr.2 ∧ b ∈ rel.2) :=
      (Nat.eq_zero_or_pos (K.qs.getD lvl 0)).elim
        (fun hq0 =>
          h.elim (fun ⟨ha, hb⟩ => (h0 hq0 a b (hrz hq0 b (by simp [hb]))).symm ▸ hb1 a ha)
            (fun ⟨ha, hb⟩ => (h0 hq0 a b (hrz hq0 b (by simp [hb]))).symm ▸ hb2 a ha))
        (fun hqP => (length_encNat_mono (hp hqP a b).le).trans (keysQs_getD_le K lvl hk))
    ⟨by simpa using (min_le_left _ _).trans hd1, by simpa using (min_le_left _ _).trans hd2,
     fun _ h => (List.mem_map.mp h).elim fun _ hp => hp.2 ▸ hf _ _ (Or.inl (List.of_mem_zip hp.1)),
     fun _ h => (List.mem_map.mp h).elim fun _ hp => hp.2 ▸ hf _ _ (Or.inr (List.of_mem_zip hp.1))⟩
  exact ⟨hboth (fun a b => (a + b) % K.qs.getD lvl 0) (fun hq _ _ hb => by simp [hb,
        show K.qs[lvl]?.getD 0 = 0 from hq]) (fun hq _ _ => Nat.mod_lt _ hq),
    hboth (fun a b => (((a : ℤ) - b) % (K.qs.getD lvl 0 : ℤ)).toNat)
      (fun hq _ _ hb => by simp [hb, show K.qs[lvl]?.getD 0 = 0 from hq])
      (fun hq _ _ => (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
        (Int.emod_lt_of_pos _ (by omega)))⟩

private theorem compareLayer_ctBnd (d lvl maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hcts : ∀ c ∈ cts, ctBnd maxLen maxBits c) :
    ∀ c ∈ ckksBitonicCompareLayerResidues d lvl K sL cL asc cts, ctBnd maxLen maxBits c := by
  have hsw : ∀ p ∈ ((cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2))).map fun p =>
      ckksCompareSwapResidues d lvl K sL cL p.1 p.2,
      ctBnd maxLen maxBits p.1 ∧ ctBnd maxLen maxBits p.2 := fun p hp => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
    exact ⟨(ctAddSub_drop_relu_ctBnd d lvl maxLen maxBits K sL cL a _ hd hk
        (hcts a (List.mem_of_mem_take (List.of_mem_zip hab).1))).2,
      (ctAddSub_drop_relu_ctBnd d lvl maxLen maxBits K sL cL b _ hd hk
        (hcts b (List.mem_of_mem_drop (List.of_mem_zip hab).2))).1⟩
  intro c hc
  dsimp only [ckksBitonicCompareLayerResidues] at hc
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hc <;>
    rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    first
    | exact (hsw _ (List.mem_map.mpr hp)).1
    | exact (hsw _ (List.mem_map.mpr hp)).2

private theorem layerStep_ctBnd (d lvl maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (depth : ℕ) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (kj : ℕ × ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hcts : ∀ c ∈ cts, ctBnd maxLen maxBits c) :
    ∀ c ∈ ckksBitonicLayerStepResidues d lvl K sL cL depth asc cts kj,
      ctBnd maxLen maxBits c := fun c hc =>
  (List.mem_append.mp hc).elim
    (fun h => let ⟨_, _, hb⟩ := List.mem_flatMap.mp h
      compareLayer_ctBnd d lvl maxLen maxBits K sL cL _ _ hd hk
        (fun x hx => hcts x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) c hb)
    (fun h => hcts c (List.mem_of_mem_drop h))

private theorem encListCt_input_bnd {d : ℕ} (cts : List (List ℕ × List ℕ))
    (keys : CKKSLeveledKeysResidues) :
    ∀ c ∈ cts, ctBnd (d + (encList encCtResidues cts).length)
      ((encNat 0).length + (encCKKSLeveledKeysResidues keys).length +
        (encList encCtResidues cts).length) c := fun c hc => by
  have hcl : 2 * (encCtResidues c).length + 1 ≤ (encList encCtResidues cts).length :=
    length_two_encElem_le_encList encCtResidues hc
  have h1 : (encList encNat c.1).length ≤ (encCtResidues c).length := by
    enc_len [encCtResidues]
  have h2 : (encList encNat c.2).length ≤ (encCtResidues c).length := by
    enc_len [encCtResidues]
  have hl1 := (Cslib.Encoding.length_le_length_encList encNat c.1).trans h1
  have hl2 := (Cslib.Encoding.length_le_length_encList encNat c.2).trans h2
  refine ⟨by omega, by omega,
    fun r hr => (length_le_encList_of_mem encNat hr).trans (by omega),
    fun r hr => (length_le_encList_of_mem encNat hr).trans (by omega)⟩

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem ppt_keysQ {α : Type} {enc : α ↪ List Bool}
    {keys : α → CKKSLeveledKeysResidues} {idx : α → ℕ}
    (hk : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hi : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x => (keys x).qs.getD (idx x) 0) enc encNat :=
  ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat)) hi

private theorem ppt_stepLen {α : Type} {enc : α ↪ List Bool}
    {stepLeaves : α → List (List (List ℤ))}
    (hs : ComputableInPolyTime stepLeaves enc (encList encIntTable)) :
    ComputableInPolyTime (fun x => (stepLeaves x).length) enc encNat := by
  realize_ppt

private theorem ppt_ctsLenU {α : Type} {enc : α ↪ List Bool}
    {cts : α → List (List ℕ × List ℕ)}
    (hc : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x => (cts x).length) enc encUnary := by
  realize_ppt

private theorem ppt_roundSum {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {f : β → List (List (List ℤ))}
    (hxs : ComputableInPolyTime xs enc (encList encB))
    (hf : ComputableInPolyTime f encB (encList encIntTable))
    (hb : ∀ b, (f b).length ≤ (encB b).length) :
    ComputableInPolyTime (fun x => (xs x).foldl (fun a b => a + (1 + 3 * ((f b).length + 1))) 0)
      enc encNat := by
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × β =>
      p.1.2 + (1 + 3 * ((f p.2).length + 1))) (encProd (encProd encBool encNat) encB) encNat := by
    have hl : ComputableInPolyTime (fun p : (Bool × ℕ) × β => (f p.2).length) _ encNat :=
      ppt_stepLen (hf.comp (ComputableInPolyTime.snd (encProd encBool encNat) encB))
    realize_ppt
  have hsize : PolyBounded (fun x => (enc x).length) (fun x =>
      (encNat ((xs x).length * (4 + 3 * (encList encB (xs x)).length))).length) := by
    have _ := hxs.polyBounded_length
    have _ : PolyBounded (fun x => (enc x).length) (fun x => (xs x).length) :=
      hxs.polyBounded_length.mono fun x => Cslib.Encoding.length_le_length_encList encB (xs x)
    have hbd : PolyBounded (fun x => (enc x).length)
        (fun x => (xs x).length * (4 + 3 * (encList encB (xs x)).length)) := by
      growth_poly
    exact hbd.mono fun x => length_encNat_le_self _
  exact (ComputableInPolyTime.foldlWith_spec (encP := encBool) (encA := encB) (encB := encNat)
    (step := fun _ a b => a + (1 + 3 * ((f b).length + 1)))
    (.const false) hxs (.const 0) hstep
    (fun x pre acc => acc ≤ pre.length * (4 + 3 * (encList encB (xs x)).length))
    (fun _ => Nat.zero_le _)
    (fun x pre acc b hpre hinv => by
      have hmem : b ∈ xs x := hpre.subset (by simp)
      have hle : (f b).length ≤ (encList encB (xs x)).length :=
        (hb b).trans (length_le_encList_of_mem encB hmem)
      rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
      omega)
    hsize (fun x pre acc hpre hinv => by
      have hp : pre.length ≤ (xs x).length := hpre.length_le
      exact length_encNat_mono (hinv.trans (Nat.mul_le_mul_right _ hp)))).1

private theorem ppt_lenSizeSubOne {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).length.size - 1) enc encUnary := by
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encB).comp hxs))
  realize_ppt

private theorem ppt_sortScheduleB {α : Type} {enc : α ↪ List Bool} {β : Type} {encB : β ↪ List Bool}
    {xs : α → List β} (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => (List.range ((xs x).length.size - 1)).flatMap
      fun k => (List.range (k + 1)).reverse.map (k, ·)) enc (encList (encProd encNat encNat)) := by
  have hdU := ppt_lenSizeSubOne hxs
  have hschedU : ComputableInPolyTime (fun x => (List.range ((xs x).length.size - 1)).flatMap
      fun k => (List.range (k + 1)).reverse.map (k, ·)) enc (encList (encProd encUnary encUnary)) :=
    by realize_ppt
  exact (ComputableInPolyTime.mapWith (encP := encBool) (encA := encProd encUnary encUnary)
    (encB := encProd encNat encNat)
    ((ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt : ComputableInPolyTime (fun p : Bool × (ℕ × ℕ) => p.2.1) _ encUnary)).prod
     (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt : ComputableInPolyTime (fun p : Bool × (ℕ × ℕ) => p.2.2) _ encUnary)))
    (ComputableInPolyTime.const false) hschedU).of_enc_eq fun _ => congrArg _ (by simp)

private theorem ppt_keyMod {α : Type} {enc : α ↪ List Bool} {s_key : α → List ℤ} {q : α → ℕ}
    (hs : ComputableInPolyTime s_key enc (encList encIntBin))
    (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => (s_key x).map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) :=
  ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd encNat encIntBin)
      (ComputableInPolyTime.fst encNat encIntBin)) hq hs

private theorem ppt_encryptInputs {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s : α → List ℕ} {inps : α → List CKKSPlainInput}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hi : ComputableInPolyTime inps enc (encList encCKKSPlainInput)) :
    ComputableInPolyTime (fun x => (inps x).map fun inp =>
      ckksEncryptResidues (d x) (q x) (s x) inp.a inp.msg inp.e)
      enc (encList encCtResidues) := by
  have hp := ComputableInPolyTime.fst (encProd (encProd encUnary encNat) (encList encNat))
    encCKKSPlainInput
  let encM := encProd (encProd (encProd encUnary encNat) (encList encNat)) encCKKSPlainInput
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × CKKSPlainInput => p.2.a)
      encM (encList encNat) := by polytime
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × CKKSPlainInput => p.2.msg)
      encM (encList encIntBin) := by polytime
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × CKKSPlainInput => p.2.e)
      encM (encList encIntBin) := by polytime
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_ckksEncryptResidues hp.fst'.fst' hp.fst'.snd' hp.snd' ha hm he)
    ((hd.prod hq).prod hs) hi

/-- `ckksAbsResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `stepLeaves`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksAbsResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksAbsResidues (d x) (ℓ x) (keys x) (stepLeaves x) (ct x))
      enc encCtResidues := by
  have hlen := ppt_stepLen hsteps
  have hdrop := computableInPolyTime_ckksDropLevelsResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => 3 * (stepLeaves x).length) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hct
  have hsgn := computableInPolyTime_ckksIterSignResidues hd
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hsteps hct
  have hq1 := ppt_keysQ hkeys (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) _ _)
  have hq0 := ppt_keysQ hkeys hℓ
  have hks := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
  have hrlk := ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) []
    (by polytime : ComputableInPolyTime (fun x => (keys x).rlks) enc
      (encList encKeySwitchKeyResidues))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat)
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 (by polytime) hks hrlk hdrop hsgn

/-- `ckksCompareSwapResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `stepLeaves`, `compLeaves`, `ct_a`, and `ct_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksCompareSwapResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksCompareSwapResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (ct_a x) (ct_b x))
      enc (encProd encCtResidues encCtResidues) := by
  have hlen := ppt_stepLen hsteps
  have hstep : ComputableInPolyTime (fun x => 1 + 3 * ((stepLeaves x).length + 1)) enc encNat := by
    realize_ppt
  have hqt := ppt_keysQ hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + (1 + 3 * ((stepLeaves x).length + 1)))
      enc encNat)
  have hqo := ppt_keysQ hkeys hℓ
  have hrel := computableInPolyTime_ckksReluResidues hd hℓ hkeys hsteps hcomp
    (computableInPolyTime_ctSubResidues hqt ha hb)
  have hda := computableInPolyTime_ckksDropLevelsResidues hd hstep hℓ hkeys ha
  have hdb := computableInPolyTime_ckksDropLevelsResidues hd hstep hℓ hkeys hb
  exact (computableInPolyTime_ctSubResidues hqo hda hrel).prod
    (computableInPolyTime_ctAddResidues hqo hdb hrel)

/-- `ckksBitonicCompareLayerResidues` is computable in uniform polynomial time with unary `d` and
binary `ℓ`, `keys`, `stepLeaves`, `compLeaves`, `ascending`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicCompareLayerResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksBitonicCompareLayerResidues (d x) (ℓ x) (keys x) (stepLeaves x)
        (compLeaves x) (asc x) (cts x))
      enc (encList encCtResidues) := by
  unfold ckksBitonicCompareLayerResidues
  realize_ppt

private theorem ppt_layerChunk {α : Type} {enc : α ↪ List Bool}
    {cts : α → List (List ℕ × List ℕ)} {kj : α → ℕ × ℕ}
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues))
    (hkj : ComputableInPolyTime kj enc (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => 2 * min (2 ^ min (kj x).2 (cts x).length.size) (cts x).length)
      enc encUnary := by
  have hctsLen := ppt_ctsLenU hcts
  have hsz : ComputableInPolyTime (fun x => (cts x).length.size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hctsLen)
  have hexp : ComputableInPolyTime (fun x => min (kj x).2 (cts x).length.size) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hsz
      (by realize_ppt : ComputableInPolyTime (fun x => (kj x).2) enc encNat)).of_enc_eq
      fun _ => congrArg encUnary (Nat.min_comm _ _)
  have hhalf := ComputableInPolyTime.binary_min_unary' hctsLen
    (ComputableInPolyTime.binary_two_pow.comp hexp)
  exact (ComputableInPolyTime.unary_add.comp (hhalf.pair hhalf)).of_enc_eq fun x =>
    congrArg encUnary (by
      dsimp only [Function.comp_def]
      rw [Nat.min_comm]
      omega)

private theorem ppt_layerFlat {α : Type} {enc : α ↪ List Bool}
    {d ℓ depth : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)} {kj : α → ℕ × ℕ}
    {chunk nChunks : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues))
    (hkj : ComputableInPolyTime kj enc (encProd encNat encNat))
    (hchunk : ComputableInPolyTime chunk enc encUnary)
    (hnChunks : ComputableInPolyTime nChunks enc encUnary) :
    ComputableInPolyTime (fun x => (List.range (nChunks x)).flatMap fun b =>
      ckksBitonicCompareLayerResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (if (kj x).1 + 1 = depth x then asc x else !(b.testBit ((kj x).1 - (kj x).2)))
        (((cts x).drop (min (b * chunk x) (cts x).length)).take (chunk x)))
      enc (encList encCtResidues) := by
  have hctsLen := ppt_ctsLenU hcts
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encCtResidues)
    (by realize_ppt) ?_
  have hfs := ComputableInPolyTime.fst enc encUnary
  have hb := ComputableInPolyTime.snd enc encUnary
  have hoff : ComputableInPolyTime (fun p : α × ℕ =>
      min (p.2 * chunk p.1) (cts p.1).length) (encProd enc encUnary) encUnary :=
    (ComputableInPolyTime.binary_min_unary' (hctsLen.comp hfs)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hb)
        (ComputableInPolyTime.unary_to_binary.comp (hchunk.comp hfs)))).of_enc_eq
      fun _ => congrArg encUnary (Nat.min_comm _ _)
  have hsub := ComputableInPolyTime.binary_sub'
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).1) _ encNat)
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).2) _ encNat)
  have ht := ComputableInPolyTime.binary_testBit_binary
    (ComputableInPolyTime.unary_to_binary.comp hb) hsub
  realize_ppt

/-- `ckksBitonicLayerStepResidues` is computable in uniform polynomial time with unary `d` and
binary `ℓ`, `keys`, `stepLeaves`, `compLeaves`, `depth`, `ascending`, `cts`, and `kj`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicLayerStepResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ depth : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)} {kj : α → ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues))
    (hkj : ComputableInPolyTime kj enc (encProd encNat encNat)) :
    ComputableInPolyTime
      (fun x => ckksBitonicLayerStepResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (depth x) (asc x) (cts x) (kj x))
      enc (encList encCtResidues) := by
  have hctsLen := ppt_ctsLenU hcts
  let chunk (x : α) : ℕ := 2 * min (2 ^ min (kj x).2 (cts x).length.size) (cts x).length
  have hchunk := ppt_layerChunk hcts hkj
  have hnChunks : ComputableInPolyTime
      (fun x => if chunk x = 0 then 0 else (cts x).length / chunk x) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hctsLen (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hctsLen)
      (ComputableInPolyTime.unary_to_binary.comp hchunk))).of_enc_eq fun x => congrArg encUnary (by
        split_ifs with h0
        · dsimp only [Function.comp_def, chunk] at h0 ⊢
          rw [h0, Nat.div_zero, Nat.min_zero]
        · exact (Nat.min_eq_right (Nat.div_le_self _ _)).symm)
  have hflat := ppt_layerFlat hd hℓ hkeys hsteps hcomp hdepth hasc hcts hkj hchunk hnChunks
  have htail := (ComputableInPolyTime.binary_min_unary' hctsLen (ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.unary_to_binary.comp hnChunks)
    (ComputableInPolyTime.unary_to_binary.comp hchunk))).of_enc_eq
    fun _ => congrArg encUnary (Nat.min_comm _ _)
  have hdrop := ComputableInPolyTime.listDropWithInput hcts htail
  dsimp only [ckksBitonicLayerStepResidues]
  realize_ppt

private theorem polyBounded_foldStateSize {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {cts : α → List (List ℕ × List ℕ)}
    {start : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues))
    (hstart : ComputableInPolyTime start enc encNat) :
    PolyBounded (fun x => (enc x).length) (fun x =>
      2 * ((cts x).length * (2 * (3 * ((d x + (encList encCtResidues (cts x)).length) *
        (2 * ((encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
          (encList encCtResidues (cts x)).length) + 1)) + 1) + 1)) +
        (encNat (start x)).length + 2) := by
  have _ := hd.polyBounded_length
  have _ := hkeys.polyBounded_length
  have _ := hcts.polyBounded_length
  have _ := hstart.polyBounded_length
  have _ := (ppt_ctsLenU hcts).polyBounded_length
  growth_poly

private theorem ppt_tournStep :
    let encRL := encProd (encList encIntTable) encIntTable
    let encP := encProd encUnary encCKKSLeveledKeysResidues
    let encSt := encProd (encList encCtResidues) encNat
    ComputableInPolyTime (fun q : ((ℕ × CKKSLeveledKeysResidues) ×
      (List (List ℕ × List ℕ) × ℕ)) × (List (List (List ℤ)) × List (List ℤ)) =>
      let ((d, K), (cts, cur)) := q.1
      let (sL, cL) := q.2
      let lv := cur - (1 + 3 * (sL.length + 1))
      (pairAdjacent (fun a b =>
        ctAddResidues (K.qs.getD lv 0) (ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) lv K b)
          (ckksReluResidues d lv K sL cL (ctSubResidues (K.qs.getD cur 0) a b))) cts, lv))
      (encProd (encProd encP encSt) encRL) encSt := by
  let encRL := encProd (encList encIntTable) encIntTable
  let encP := encProd encUnary encCKKSLeveledKeysResidues
  let encSt := encProd (encList encCtResidues) encNat
  let encW := encProd (encProd (encProd (encProd encP encNat) encRL) encCtResidues) encCtResidues
  have hpair := ComputableInPolyTime.pairAdjacentWith
    (encP := encProd (encProd encP encNat) encRL) (encA := encCtResidues) (encB := encCtResidues)
    (f := fun p a b =>
      let ((d, K), cur) := p.1
      let (sL, cL) := p.2
      ctAddResidues (K.qs.getD (cur - (1 + 3 * (sL.length + 1))) 0)
        (ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) (cur - (1 + 3 * (sL.length + 1))) K b)
        (ckksReluResidues d (cur - (1 + 3 * (sL.length + 1))) K sL cL
          (ctSubResidues (K.qs.getD cur 0) a b)))
    (by
      have _ := ppt_stepLen (enc := encW) (by polytime : ComputableInPolyTime (fun w => w.1.1.2.1)
        encW _)
      have hK := (by polytime : ComputableInPolyTime (fun w => w.1.1.1.1.2) encW
        encCKKSLeveledKeysResidues)
      have _ := ppt_keysQ hK (by realize_ppt : ComputableInPolyTime
        (fun w => w.1.1.1.2 - (1 + 3 * (w.1.1.2.1.length + 1))) encW encNat)
      have _ := ppt_keysQ hK (by polytime : ComputableInPolyTime (fun w => w.1.1.1.2) encW _)
      realize_ppt)
  have _ := ppt_stepLen (enc := encProd (encProd encP encSt) encRL)
    (by polytime : ComputableInPolyTime (fun q => q.2.1) _ _)
  exact (hpair.comp (by realize_ppt : ComputableInPolyTime
    (fun q => (((q.1.1, q.1.2.2), q.2), q.1.2.1)) (encProd (encProd encP encSt) encRL)
    (encStreamInput (encProd (encProd encP encNat) encRL) encCtResidues))).prod (by realize_ppt)

private theorem ppt_foldStart {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {ℓ : α → ℕ} {xs : α → List β} {f : β → List (List (List ℤ))}
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hxs : ComputableInPolyTime xs enc (encList encB))
    (hf : ComputableInPolyTime f encB (encList encIntTable))
    (hb : ∀ b, (f b).length ≤ (encB b).length) :
    ComputableInPolyTime (fun x =>
      ℓ x + (xs x).foldl (fun a b => a + (1 + 3 * ((f b).length + 1))) 0) enc encNat := by
  have hsum := ppt_roundSum hxs hf hb
  realize_ppt

/-- Binary encoding of a list of `(stepLeaves, compLeaves)` ReLU round leaf tables. -/
abbrev encRoundLeaves :
    List (List (List (List ℤ)) × List (List ℤ)) ↪ List Bool :=
  encList (encProd (encList encIntTable) encIntTable)

private theorem foldState_enc_le {n maxLen maxBits start cur : ℕ} {cts : List (List ℕ × List ℕ)}
    (hlen : cts.length ≤ n) (hcur : cur ≤ start) (hb : ∀ c ∈ cts, ctBnd maxLen maxBits c) :
    (encProd (encList encCtResidues) encNat (cts, cur)).length ≤
      2 * (n * (2 * (3 * (maxLen * (2 * maxBits + 1)) + 1) + 1)) + (encNat start).length + 2 := by
  have h1 := length_encList_le_mul encCtResidues hlen fun _ hc => ctBnd_enc_le (hb _ hc)
  have h2 := length_encNat_mono hcur
  rw [encProd_apply, List.length_append, length_delimit]
  dsimp only
  omega

/-- `ckksTournamentMaxResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `roundLeaves`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksTournamentMaxResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {roundLeaves : α → List (List (List (List ℤ)) × List (List ℤ))}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hrounds : ComputableInPolyTime roundLeaves enc encRoundLeaves)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksTournamentMaxResidues (d x) (ℓ x) (keys x) (roundLeaves x) (cts x))
      enc encCtResidues := by
  have hstart := ppt_foldStart (f := Prod.fst) hℓ hrounds (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.1).trans
      (by enc_len [encProd_apply]))
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd encUnary encCKKSLeveledKeysResidues)
    (encA := encProd (encList encIntTable) encIntTable)
    (encB := encProd (encList encCtResidues) encNat)
    (step := fun (d0, K) (cts0, cur) (sL, cL) =>
      let lv := cur - (1 + 3 * (sL.length + 1))
      (pairAdjacent (fun a b =>
        ctAddResidues (K.qs.getD lv 0) (ckksDropLevelsResidues d0 (1 + 3 * (sL.length + 1)) lv K b)
          (ckksReluResidues d0 lv K sL cL (ctSubResidues (K.qs.getD cur 0) a b))) cts0, lv))
    (hd.prod hkeys) hrounds (hcts.prod hstart) ppt_tournStep
    (fun x st => st.1.length ≤ (cts x).length ∧
      st.2 ≤ ℓ x + (roundLeaves x).foldl (fun a rl => a + (1 + 3 * (rl.1.length + 1))) 0 ∧
      ∀ c ∈ st.1, ctBnd (d x + (encList encCtResidues (cts x)).length)
        ((encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
          (encList encCtResidues (cts x)).length) c)
    (fun x => ⟨le_rfl, le_rfl, encListCt_input_bnd (cts x) (keys x)⟩)
    (fun x st rl _ hinv =>
      ⟨(ComputableInOWithOutput.pairAdjacent_mem_args st.1).1.trans hinv.1,
       (Nat.sub_le _ _).trans hinv.2.1, fun c hc =>
         let ⟨_, _, b, hb, heq⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 c hc
         heq ▸ (ctAddSub_drop_relu_ctBnd (d x) _ _ _ (keys x) rl.1 rl.2 b _
           (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hinv.2.2 b hb)).1⟩)
    (polyBounded_foldStateSize hd hkeys hcts hstart)
    (fun _ _ hinv => foldState_enc_le hinv.1 hinv.2.1 hinv.2.2)
  exact ComputableInPolyTime.listGetD_dyn hfold.fst' (.const 0)
    ((ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)).prod
      (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)))

private theorem ppt_layerPairStep :
    let encRL := encProd (encList encIntTable) encIntTable
    let encPair := encProd (encProd encNat encNat) encRL
    let encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encBool)
    let encSt := encProd (encList encCtResidues) encNat
    ComputableInPolyTime (fun q : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × Bool)) ×
      (List (List ℕ × List ℕ) × ℕ)) × ((ℕ × ℕ) × (List (List (List ℤ)) × List (List ℤ))) =>
      let (((d, K), (depth, asc)), (cts, cur)) := q.1
      let (kj, (sL, cL)) := q.2
      let lv := cur - (1 + 3 * (sL.length + 1))
      (ckksBitonicLayerStepResidues d lv K sL cL depth asc cts kj, lv))
      (encProd (encProd encP encSt) encPair) encSt := by
  let encArg := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encBool)) (encProd (encList encCtResidues) encNat))
    (encProd (encProd encNat encNat) (encProd (encList encIntTable) encIntTable))
  have _ := ppt_stepLen (enc := encArg)
    (by polytime : ComputableInPolyTime (fun (_, (_, (sL, _))) => sL) encArg _)
  have hlv : ComputableInPolyTime (fun ((_, (_, cur)), (_, (sL, _))) =>
      cur - (1 + 3 * (sL.length + 1))) encArg encNat := by realize_ppt
  exact (computableInPolyTime_ckksBitonicLayerStepResidues (by polytime) hlv (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)).prod hlv

private theorem ppt_foldLayerPairs {α : Type} {enc : α ↪ List Bool}
    {d ℓ depth : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {asc : α → Bool}
    {cts : α → List (List ℕ × List ℕ)}
    {pairs : α → List ((ℕ × ℕ) × (List (List (List ℤ)) × List (List ℤ)))}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues))
    (hpairs : ComputableInPolyTime pairs enc (encList (encProd (encProd encNat encNat)
      (encProd (encList encIntTable) encIntTable)))) :
    ComputableInPolyTime (fun x =>
      let start := ℓ x + (pairs x).foldl (fun a (_, (sL, _)) => a + (1 + 3 * (sL.length + 1))) 0
      ((pairs x).foldl (fun st (kj, (sL, cL)) =>
        let lv := st.2 - (1 + 3 * (sL.length + 1))
        (ckksBitonicLayerStepResidues (d x) lv (keys x) sL cL (depth x) (asc x) st.1 kj, lv))
        (cts x, start)).1)
      enc (encList encCtResidues) := by
  have hstart := ppt_foldStart (f := fun p => p.2.1) hℓ hpairs (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.2.1).trans
      (by enc_len [encProd_apply]))
  exact (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encBool))
    (encA := encProd (encProd encNat encNat) (encProd (encList encIntTable) encIntTable))
    (encB := encProd (encList encCtResidues) encNat)
    (step := fun ((d0, K), (dp, a0)) (cts0, cur) (kj, (sL, cL)) =>
      let lv := cur - (1 + 3 * (sL.length + 1))
      (ckksBitonicLayerStepResidues d0 lv K sL cL dp a0 cts0 kj, lv))
    ((hd.prod hkeys).prod (hdepth.prod hasc)) hpairs (hcts.prod hstart) ppt_layerPairStep
    (fun x st => st.1.length = (cts x).length ∧
      st.2 ≤ ℓ x + (pairs x).foldl (fun a b => a + (1 + 3 * (b.2.1.length + 1))) 0 ∧
      ∀ c ∈ st.1, ctBnd (d x + (encList encCtResidues (cts x)).length)
        ((encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
          (encList encCtResidues (cts x)).length) c)
    (fun x => ⟨rfl, le_rfl, encListCt_input_bnd (cts x) (keys x)⟩)
    (fun x st p _ hinv =>
      ⟨(ckksBitonicLayerStepResidues_length ..).trans hinv.1, (Nat.sub_le _ _).trans hinv.2.1,
       layerStep_ctBnd (d x) (st.2 - (1 + 3 * (p.2.1.length + 1))) _ _
         (keys x) p.2.1 p.2.2 (depth x) (asc x) st.1 p.1
         (Nat.le_add_right _ _) (Nat.le_add_right _ _) hinv.2.2⟩)
    (polyBounded_foldStateSize hd hkeys hcts hstart)
    (fun _ _ hinv => foldState_enc_le hinv.1.le hinv.2.1 hinv.2.2)).fst'

/-- `ckksBitonicMergeResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `layerLeaves`, `ascending`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicMergeResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {layerLeaves : α → List (List (List (List ℤ)) × List (List ℤ))}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc encRoundLeaves)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksBitonicMergeResidues (d x) (ℓ x) (keys x) (layerLeaves x) (asc x) (cts x))
      enc (encList encCtResidues) := by
  have hmU := ppt_lenSizeSubOne hcts
  have hmB := ComputableInPolyTime.unary_to_binary.comp hmU
  have hsched := ComputableInPolyTime.mapWith (encP := encNat) (encA := encUnary)
    (encB := encProd encNat encNat)
    ((ComputableInPolyTime.fst encNat encUnary).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
    hmB (by realize_ppt : ComputableInPolyTime
      (fun x => (List.range ((cts x).length.size - 1)).reverse) enc (encList encUnary))
  have hpairs := (ComputableInPolyTime.zip (encProd encNat encNat)
    (encProd (encList encIntTable) encIntTable)).comp (hsched.prod hlayers)
  exact ppt_foldLayerPairs hd hℓ (by realize_ppt) hkeys hasc hcts hpairs

/-- `ckksBitonicSortResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `layerLeaves`, `ascending`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicSortResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {layerLeaves : α → List (List (List (List ℤ)) × List (List ℤ))}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc encRoundLeaves)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksBitonicSortResidues (d x) (ℓ x) (keys x) (layerLeaves x) (asc x) (cts x))
      enc (encList encCtResidues) := by
  have hschedB := ppt_sortScheduleB hcts
  have hpairs : ComputableInPolyTime (fun x =>
      ((List.range ((cts x).length.size - 1)).flatMap fun k =>
        (List.range (k + 1)).reverse.map (k, ·)).zip (layerLeaves x)) enc
      (encList (encProd (encProd encNat encNat)
        (encProd (encList encIntTable) encIntTable))) := by realize_ppt
  have _ := ppt_lenSizeSubOne hcts
  exact ppt_foldLayerPairs hd hℓ (by realize_ppt) hkeys hasc hcts hpairs

/-- `ckksAbsDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `stepLeaves`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksAbsDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {s_key : α → List ℤ}
    {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksAbsDecryptResidues (d x) (ℓ x) (keys x) (stepLeaves x)
        (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) := by
  have hlen := ppt_stepLen hsteps
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksAbsResidues hd hℓ hkeys hsteps hct

/-- `ckksCompareSwapDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `ℓ`, `keys`, `stepLeaves`, `compLeaves`, `s_key`, `a_a`, `a_b`, `msg_a`, `e_a`, `msg_b`,
and `e_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksCompareSwapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {stepLeaves : α → List (List (List ℤ))} {compLeaves : α → List (List ℤ)}
    {s_key : α → List ℤ} {a_a a_b : α → List ℕ} {msg_a e_a msg_b e_b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hsteps : ComputableInPolyTime stepLeaves enc (encList encIntTable))
    (hcomp : ComputableInPolyTime compLeaves enc encIntTable)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (haa : ComputableInPolyTime a_a enc (encList encNat))
    (hab : ComputableInPolyTime a_b enc (encList encNat))
    (hma : ComputableInPolyTime msg_a enc (encList encIntBin))
    (hea : ComputableInPolyTime e_a enc (encList encIntBin))
    (hmb : ComputableInPolyTime msg_b enc (encList encIntBin))
    (heb : ComputableInPolyTime e_b enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksCompareSwapDecryptResidues (d x) (ℓ x) (keys x) (stepLeaves x) (compLeaves x)
        (s_key x) (a_a x) (a_b x) (msg_a x) (e_a x) (msg_b x) (e_b x))
      enc (encProd (encList encIntBin) (encList encIntBin)) := by
  have hlen := ppt_stepLen hsteps
  have hqt := ppt_keysQ hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1 + 3 * ((stepLeaves x).length + 1))
      enc encNat)
  have hqo := ppt_keysQ hkeys hℓ
  have hst := ppt_keyMod hskey hqt
  have hso := ppt_keyMod hskey hqo
  have hout := computableInPolyTime_ckksCompareSwapResidues hd hℓ hkeys hsteps hcomp
    (computableInPolyTime_ckksEncryptResidues hd hqt hst haa hma hea)
    (computableInPolyTime_ckksEncryptResidues hd hqt hst hab hmb heb)
  exact (computableInPolyTime_ckksDecryptIntResidues hd hqo hso hout.fst').prod
    (computableInPolyTime_ckksDecryptIntResidues hd hqo hso hout.snd')

/-- `ckksTournamentMaxDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `ℓ`, `keys`, `roundLeaves`, `s_key`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_ckksTournamentMaxDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {roundLeaves : α → List (List (List (List ℤ)) × List (List ℤ))}
    {s_key : α → List ℤ} {inputs : α → List CKKSPlainInput}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hrounds : ComputableInPolyTime roundLeaves enc encRoundLeaves)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinps : ComputableInPolyTime inputs enc (encList encCKKSPlainInput)) :
    ComputableInPolyTime
      (fun x => ckksTournamentMaxDecryptResidues (d x) (ℓ x) (keys x) (roundLeaves x)
        (s_key x) (inputs x))
      enc (encList encIntBin) := by
  have hsum := ppt_roundSum (f := Prod.fst) hrounds (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.1).trans
      (by enc_len [encProd_apply]))
  have hqt := ppt_keysQ hkeys (by realize_ppt : ComputableInPolyTime
    (fun x => ℓ x + (roundLeaves x).foldl (fun a b => a + (1 + 3 * (b.1.length + 1))) 0)
    enc encNat)
  have hqo := ppt_keysQ hkeys hℓ
  have hcts := ppt_encryptInputs hd hqt (ppt_keyMod hskey hqt) hinps
  exact computableInPolyTime_ckksDecryptIntResidues hd hqo (ppt_keyMod hskey hqo)
    (computableInPolyTime_ckksTournamentMaxResidues hd hℓ hkeys hrounds hcts)

/-- `ckksBitonicSortDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `ℓ`, `keys`, `layerLeaves`, `ascending`, `s_key`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicSortDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {layerLeaves : α → List (List (List (List ℤ)) × List (List ℤ))}
    {asc : α → Bool} {s_key : α → List ℤ} {inputs : α → List CKKSPlainInput}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc encRoundLeaves)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinps : ComputableInPolyTime inputs enc (encList encCKKSPlainInput)) :
    ComputableInPolyTime
      (fun x => ckksBitonicSortDecryptResidues (d x) (ℓ x) (keys x) (layerLeaves x)
        (asc x) (s_key x) (inputs x))
      enc (encList (encList encIntBin)) := by
  have hpairs := (ComputableInPolyTime.zip (encProd encNat encNat)
    (encProd (encList encIntTable) encIntTable)).comp ((ppt_sortScheduleB hinps).prod hlayers)
  have hsum := ppt_roundSum (f := fun p => p.2.1) hpairs (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.2.1).trans
      (by enc_len [encProd_apply]))
  have hqt := ppt_keysQ hkeys (by realize_ppt : ComputableInPolyTime
    (fun x => ℓ x + (((List.range ((inputs x).length.size - 1)).flatMap fun k =>
      (List.range (k + 1)).reverse.map (k, ·)).zip (layerLeaves x)).foldl
      (fun a b => a + (1 + 3 * (b.2.1.length + 1))) 0) enc encNat)
  have hqo := ppt_keysQ hkeys hℓ
  have hcts := ppt_encryptInputs hd hqt (ppt_keyMod hskey hqt) hinps
  have hout := computableInPolyTime_ckksBitonicSortResidues hd hℓ hkeys hlayers hasc hcts
  have hp := ComputableInPolyTime.fst (encProd (encProd encUnary encNat) (encList encNat))
    encCtResidues
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_ckksDecryptIntResidues hp.fst'.fst' hp.fst'.snd' hp.snd'
      (ComputableInPolyTime.snd _ _))
    ((hd.prod hqo).prod (ppt_keyMod hskey hqo)) hout

/-! ### 4. Concrete Active, Boundary, and Input-Separation Witnesses -/

private def msWitRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (k / 4 + 2) =>
    ([(2 * k + 3 * j.val + 5) % 2 ^ (5 + 4 * k), (3 * k + 5 * j.val + 7) % 2 ^ (5 + 4 * k)],
     [(5 * k + 7 * j.val + 11) % 2 ^ (5 + 4 * k), (7 * k + 11 * j.val + 13) % 2 ^ (5 + 4 * k)])
private def msWitKeys : CKKSLeveledKeysResidues :=
  ⟨List.ofFn fun k : Fin 13 => 2 ^ (5 + 4 * k.val), List.replicate 13 16, 16,
   List.ofFn fun k : Fin 13 => k.val / 4 + 2, List.ofFn fun k : Fin 13 => msWitRlk k.val⟩
private def q1Keys : CKKSLeveledKeysResidues :=
  ⟨1 :: List.ofFn fun k : Fin 12 => 2 ^ (5 + 4 * (k.val + 1)), List.replicate 13 16, 16,
   List.ofFn fun k : Fin 13 => k.val / 4 + 2,
   [] :: List.ofFn fun k : Fin 12 => msWitRlk (k.val + 1)⟩
private def msWitSignStep : List (List ℤ) := [[0, -4], [0, 20]]
private def msWitCompLeaf : List (List ℤ) := [[0, -2], [8, 10]]
private def msWitKeyS : List ℤ := [-1, 1]
private def witIn0 : CKKSPlainInput := ⟨[17, 29], [48, -12], [1, -1]⟩
private def witIn1 : CKKSPlainInput := ⟨[11, 23], [16, 4], [-1, 2]⟩
private def witIn2 : CKKSPlainInput := ⟨[7, 13], [-20, 32], [2, 0]⟩
private def witIn3 : CKKSPlainInput := ⟨[5, 19], [8, -24], [0, -2]⟩

private def witR0 (r : ℕ) : List (List (List (List ℤ)) × List (List ℤ)) :=
  List.replicate r ([], msWitCompLeaf)
private def msWitCtR (lvl : ℕ) (inp : CKKSPlainInput) : List ℕ × List ℕ :=
  let q := 2 ^ (5 + 4 * lvl)
  ckksEncryptResidues 2 q (msWitKeyS.map fun c => (c % (q : ℤ)).toNat) inp.a inp.msg inp.e
private def witL2 (lvl : ℕ) := [msWitCtR lvl witIn0, msWitCtR lvl witIn1]
private def witL4 (lvl : ℕ) := [msWitCtR lvl witIn0, msWitCtR lvl witIn1, msWitCtR lvl witIn2,
  msWitCtR lvl witIn3]
private def witI4 := [witIn0, witIn1, witIn2, witIn3]
private def witZ2 : List (List ℕ × List ℕ) := [([], []), ([], [])]
private def msWitSKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => msWitKeyS.getD i.val 0
private def msMkCt {P : LeveledParams 1} (lvl : ℕ) (inp : CKKSPlainInput) :
    Ciphertext (2 ^ 1) (P.q lvl) :=
  encrypt (castPoly (q := P.q lvl) msWitSKey) (Negacyclic.ofCoeffs fun i => inp.a.getD i.val 0)
    (Negacyclic.ofCoeffs fun i => inp.msg.getD i.val 0)
    (Negacyclic.ofCoeffs fun i => inp.e.getD i.val 0)
private theorem msWitStepEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    signStepLeafTables P 1 ℓ = [msWitSignStep] := by
  simp only [signStepLeafTables, chebBSGSLeafCoeffs, hΔ,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, msWitSignStep,
    signStepCoeffs, List.ofFn_succ, List.ofFn_zero]
  norm_num
private theorem msWitCompEq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ : ℕ) :
    chebBSGSLeafCoeffs P 1 1 ℓ compStepCoeffs = msWitCompLeaf := by
  simp only [chebBSGSLeafCoeffs, hΔ, Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot,
    Cslib.ForMathlib.Polynomial.Chebyshev.chebRem, msWitCompLeaf, compStepCoeffs,
    List.ofFn_succ, List.ofFn_zero]
  norm_num
private theorem witR0Eq_of (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) (ℓ r : ℕ) :
    stageRoundLeaves P 0 ℓ r = witR0 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stageRoundLeaves, reluRoundLeaves, List.replicate_succ, witR0,
      show signStepLeafTables P 0 _ = [] from rfl, msWitCompEq_of P hΔ]
    exact congrArg (([], msWitCompLeaf) :: ·) ih
private theorem msWitKeysEq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 16) (hks : ∀ j, P.ksLen j = j / 4 + 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = msWitRlk k) :
    leveledKeysResidues P rlk 12 = msWitKeys := by
  simp only [leveledKeysResidues, msWitKeys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, List.replicate_succ, List.replicate_zero]
private theorem msWitOfFn2 {α : Type} (l : List α) (d : α) (hl : l.length = 2) :
    List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val d) = l := by
  match l, hl with
  | [x, y], _ => simp [List.ofFn_succ, List.ofFn_zero]
private theorem msWitPolyRes2 (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbound : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    polyResidues
        (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => (aL.getD i.val 0 : ZMod (P.q lvl))).coeffs =
      aL := by
  match aL, ha with
  | [x, y], _ =>
    have hx : x < 2 ^ (5 + 4 * lvl) := hbound x List.mem_cons_self
    have hy : y < 2 ^ (5 + 4 * lvl) := hbound y (.tail _ List.mem_cons_self)
    simp [polyResidues, hQ, List.ofFn_succ, List.ofFn_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
private theorem msWitMkCtR_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (inp : CKKSPlainInput) (ha : inp.a.length = 2) (hm : inp.msg.length = 2)
    (he : inp.e.length = 2) (hbound : ∀ r ∈ inp.a, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (msMkCt (P := P) lvl inp) = msWitCtR lvl inp := by
  have : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
  dsimp only [msMkCt, msWitCtR]
  rw [← ckksEncryptResidues_eq (fun _ => (P.q_pos lvl).ne'),
    ← intResidues_castPoly (fun _ => P.q_pos lvl), msWitPolyRes2 P hQ lvl inp.a ha hbound]
  simp only [msWitSKey, Negacyclic.coeffs_ofCoeffs, hQ, msWitOfFn2 _ _ hm, msWitOfFn2 _ _ he,
    msWitOfFn2 _ _ (show msWitKeyS.length = 2 by rfl)]
  rfl
private theorem witInput_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (inp : CKKSPlainInput) (ha : inp.a.length = 2) (hm : inp.msg.length = 2)
    (he : inp.e.length = 2) (hbound : ∀ r ∈ inp.a, r < 2 ^ (5 + 4 * lvl)) :
    CKKSPlainInput.mk
      (polyResidues (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) =>
        (inp.a.getD i.val 0 : ZMod (P.q lvl))).coeffs)
      (List.ofFn (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => inp.msg.getD i.val 0).coeffs)
      (List.ofFn (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => inp.e.getD i.val 0).coeffs) = inp := by
  cases inp
  simp only [msWitPolyRes2 P hQ lvl _ ha hbound, msWitOfFn2 _ _ hm, msWitOfFn2 _ _ he]

private def witPair {α : Type} (x y : α) : Fin (BitonicSort.arity 1) → α :=
  fun i => if i.val = 0 then x else y
private theorem witOfFn_arity1 {α : Type} (f : Fin (BitonicSort.arity 1) → α) :
    List.ofFn f = [f ⟨0, by decide⟩, f ⟨1, by decide⟩] := by
  simp only [BitonicSort.arity]
  rfl
private def top0Keys : CKKSLeveledKeysResidues := ⟨[32], [16], 16, [2], [msWitRlk 0]⟩

private theorem witKeys0Eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 16) (hks : ∀ j, P.ksLen j = j / 4 + 2)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = msWitRlk k) :
    leveledKeysResidues P rlk 0 = top0Keys := by
  simp only [leveledKeysResidues, top0Keys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    show 2 ^ (5 + 4 * 0) = 32 by decide, show 0 / 4 + 2 = 2 by decide]

private theorem msWitParams_exists :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      (∀ j, P.q j = 2 ^ (5 + 4 * j)) ∧ (∀ j, P.Δ j = 16) ∧ P.b = 16 ∧
      (∀ j, P.ksLen j = j / 4 + 2) ∧ (∀ k, kskResidues (rlk k) = msWitRlk k) := by
  let P : LeveledParams 1 :=
    ⟨fun ℓ => 2 ^ (5 + 4 * ℓ), fun _ => Nat.pow_pos (by decide),
     fun _ => 16, fun _ => by norm_num,
     fun ℓ => by
       have : (2 : ℝ) ^ (5 + 4 * (ℓ + 1)) = (2 : ℝ) ^ (5 + 4 * ℓ) * 16 := by
         rw [show 5 + 4 * (ℓ + 1) = (5 + 4 * ℓ) + 4 by omega, pow_add]
         norm_num
       have hpos : (2 : ℝ) ^ (5 + 4 * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
       rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
       field_simp,
     16, fun ℓ => ℓ / 4 + 2, fun ℓ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
  let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
    ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => (((msWitRlk k).getD j.val ([], [])).1.getD i.val 0),
      Negacyclic.ofCoeffs fun i => (((msWitRlk k).getD j.val ([], [])).2.getD i.val 0)⟩⟩
  refine ⟨P, rlk, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun k => ?_⟩
  simp only [kskResidues, ctResidues, polyResidues, rlk, msWitRlk, P, ZMod.val_natCast,
    List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  have hfr : List.finRange 2 = [0, 1] := rfl
  simp [List.getD_eq_getElem?_getD, j.isLt, hfr]

-- Active evaluations for `Abs`, `CompareSwap`, `TournamentMax`, and `CompareLayer` (`ℓ = 0`).
private example :
    ckksAbsResidues 2 0 msWitKeys [] (msWitCtR 1 witIn0) = ([7, 12], [1, 31]) ∧
    ckksAbsResidues 2 0 msWitKeys [msWitSignStep] (msWitCtR 4 witIn0) = ([14, 24], [8, 11]) ∧
    ckksCompareSwapResidues 2 0 msWitKeys [] msWitCompLeaf (msWitCtR 4 witIn0) (msWitCtR 4 witIn1) =
      (([29, 28], [4, 16]), ([31, 24], [12, 17])) ∧
    ckksCompareSwapResidues 2 0 msWitKeys [msWitSignStep] msWitCompLeaf (msWitCtR 7 witIn0)
        (msWitCtR 7 witIn1) = (([16, 22], [26, 0]), ([12, 30], [22, 1])) ∧
    ckksTournamentMaxResidues 2 0 msWitKeys (witR0 0) [msWitCtR 0 witIn0] = ([17, 29], [3, 7]) ∧
    ckksTournamentMaxResidues 2 0 msWitKeys (witR0 1) (witL2 4) = ([31, 24], [12, 17]) ∧
    ckksTournamentMaxResidues 2 0 msWitKeys (witR0 2) (witL4 8) = ([13, 1], [28, 17]) ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true [] = [] ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true (witL2 4) =
      [([29, 28], [4, 16]), ([31, 24], [12, 17])] ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf false (witL2 4) =
      [([31, 24], [12, 17]), ([29, 28], [4, 16])] ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true (witL4 4) =
      [([26, 16], [0, 22]), ([5, 24], [22, 16]), ([30, 26], [29, 11]), ([11, 18], [7, 2])] ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf false (witL4 4) =
      [([30, 26], [29, 11]), ([11, 18], [7, 2]), ([26, 16], [0, 22]), ([5, 24], [22, 16])] := by
  decide +kernel

-- Active evaluations for `Merge`, `Sort`, and all four centered-integer-decrypt pipelines.
private example :
    ckksBitonicMergeResidues 2 0 msWitKeys (witR0 0) true [msWitCtR 0 witIn0] =
      [([17, 29], [3, 7])] ∧
    ckksBitonicMergeResidues 2 0 msWitKeys (witR0 1) true (witL2 4) =
      [([29, 28], [4, 16]), ([31, 24], [12, 17])] ∧
    ckksBitonicMergeResidues 2 0 msWitKeys (witR0 2) true (witL4 8) =
      [([9, 30], [8, 17]), ([29, 24], [2, 21]), ([27, 4], [17, 27]), ([7, 26], [31, 18])] ∧
    ckksBitonicSortResidues 2 0 msWitKeys (witR0 0) true [msWitCtR 0 witIn0] =
      [([17, 29], [3, 7])] ∧
    ckksBitonicSortResidues 2 0 msWitKeys (witR0 1) true (witL2 4) =
      [([29, 28], [4, 16]), ([31, 24], [12, 17])] ∧
    ckksBitonicSortResidues 2 0 msWitKeys (witR0 3) true (witL4 12) =
      [([27, 19], [25, 28]), ([5, 9], [2, 21]), ([0, 2], [8, 15]), ([8, 22], [23, 19])] ∧
    ckksBitonicSortResidues 2 0 msWitKeys (witR0 3) false (witL4 12) =
      [([8, 22], [23, 19]), ([0, 2], [8, 15]), ([5, 9], [2, 21]), ([27, 19], [25, 28])] ∧
    ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg witIn0.e = [-12, 4] ∧
    ckksAbsDecryptResidues 2 0 msWitKeys [msWitSignStep] msWitKeyS witIn0.a witIn0.msg witIn0.e =
      [14, -11] ∧
    ckksCompareSwapDecryptResidues 2 0 msWitKeys [] msWitCompLeaf msWitKeyS witIn0.a witIn1.a
        witIn0.msg witIn0.e witIn1.msg witIn1.e = ([-3, 15], [3, 10]) ∧
    ckksCompareSwapDecryptResidues 2 0 msWitKeys [msWitSignStep] msWitCompLeaf msWitKeyS witIn0.a
        witIn1.a witIn0.msg witIn0.e witIn1.msg witIn1.e = ([0, 6], [0, -13]) ∧
    ckksTournamentMaxDecryptResidues 2 0 msWitKeys (witR0 0) msWitKeyS [witIn0] = [-15, -13] ∧
    ckksTournamentMaxDecryptResidues 2 0 msWitKeys (witR0 2) msWitKeyS witI4 = [10, 5] ∧
    ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 0) true msWitKeyS [witIn0] = [[-15, -13]] ∧
    ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 3) true msWitKeyS witI4 =
      [[7, -12], [16, -7], [10, -15], [-11, 1]] ∧
    ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 3) false msWitKeyS witI4 =
      [[-11, 1], [10, -15], [16, -7], [7, -12]] := by
  decide +kernel

-- Degenerate boundaries: `d = 0` and `q ℓ = 1` (`top = 12`).
private example :
    ckksAbsResidues 0 0 msWitKeys [] ([], []) = ([], []) ∧
    ckksCompareSwapResidues 0 0 msWitKeys [] msWitCompLeaf ([], []) ([], []) =
      (([], []), ([], [])) ∧
    ckksTournamentMaxResidues 0 0 msWitKeys (witR0 1) witZ2 = ([], []) ∧
    ckksBitonicCompareLayerResidues 0 0 msWitKeys [] msWitCompLeaf true witZ2 = witZ2 ∧
    ckksBitonicMergeResidues 0 0 msWitKeys (witR0 1) true witZ2 = witZ2 ∧
    ckksBitonicSortResidues 0 0 msWitKeys (witR0 1) true witZ2 = witZ2 ∧
    ckksBitonicSortDecryptResidues 0 0 msWitKeys (witR0 1) true [] [⟨[], [], []⟩, ⟨[], [], []⟩] =
      [[], []] ∧
    ckksAbsResidues 2 0 q1Keys [] (msWitCtR 1 witIn0) = ([0, 0], [0, 0]) ∧
    ckksCompareSwapResidues 2 0 q1Keys [] msWitCompLeaf (msWitCtR 4 witIn0) (msWitCtR 4 witIn1) =
      (([0, 0], [0, 0]), ([0, 0], [0, 0])) ∧
    ckksTournamentMaxResidues 2 0 q1Keys (witR0 1) (witL2 4) = ([0, 0], [0, 0]) ∧
    ckksBitonicSortResidues 2 0 q1Keys (witR0 1) true (witL2 4) =
      witZ2.map (fun _ => ([0, 0], [0, 0])) ∧
    ckksBitonicSortDecryptResidues 2 0 q1Keys (witR0 1) true msWitKeyS [witIn0, witIn1] =
      [[0, 0], [0, 0]] := by
  decide +kernel

-- Genuine `LeveledParams 1` witness: `P.q 1 = 1, top = 0 < ℓ = 1` collapses & `r = 0` decrypt `≠`.
private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K0 := leveledKeysResidues P rlk1 0
    let ct5 : Ciphertext (2 ^ 1) (P.q 5) := 0
    let cv : Vector (Ciphertext (2 ^ 1) (P.q 5)) (1 + 1) := Vector.ofFn fun _ => ct5
    let cts1 {l : ℕ} : Vector (Ciphertext (2 ^ 1) (P.q l)) (BitonicSort.arity 1) :=
      Vector.ofFn fun _ => 0
    let cr (v : Vector _ _) := List.ofFn fun p => ctResidues (v.get p)
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    let inp5 : CKKSPlainInput := ⟨[0, 0], [5, 0], [0, 0]⟩
    let cts0 {l : ℕ} : Vector (Ciphertext (2 ^ 1) (P.q l)) (BitonicSort.arity 0) :=
      Vector.ofFn fun _ => encrypt (castPoly s0) 0 m5 0
    ckksAbsResidues 2 1 K0 (signStepLeafTables P 1 2) (ctResidues ct5) =
        ctResidues (ckksAbs P rlk1 1 1 ct5) ∧
      ckksCompareSwapResidues 2 1 K0 (signStepLeafTables P 0 5)
          (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) (ctResidues ct5) (ctResidues ct5) =
        (ctResidues (ckksCompareSwap P rlk1 0 1 ct5 ct5).1,
         ctResidues (ckksCompareSwap P rlk1 0 1 ct5 ct5).2) ∧
      ckksTournamentMaxResidues 2 1 K0 (stageRoundLeaves P 0 1 1) (cr cts1) =
        ctResidues (ckksTournamentMax P rlk1 0 1 1 cts1) ∧
      ckksBitonicCompareLayerResidues 2 1 K0 (signStepLeafTables P 0 5)
          (chebBSGSLeafCoeffs P 1 1 2 compStepCoeffs) true (cr cv) =
        cr (ckksBitonicCompareLayer P rlk1 0 1 true cv) ∧
      ckksBitonicMergeResidues 2 1 K0 (stageRoundLeaves P 0 1 1) true (cr cts1) =
        cr (ckksBitonicMerge P rlk1 0 1 1 true cts1) ∧
      ckksBitonicSortResidues 2 1 K0 (stageRoundLeaves P 0 1 (BitonicSort.numBitonicLayers 1)) true
          (cr cts1) = cr (ckksBitonicSort P rlk1 0 1 1 true cts1) ∧
      ckksTournamentMaxDecryptResidues 2 1 K0 [] (List.ofFn s0.coeffs) [inp5] ≠
        List.ofFn (centerLiftPoly ((ckksTournamentMax P rlk1 0 1 0 cts0).phase
          (castPoly (q := P.q 1) s0))).coeffs ∧
      ckksBitonicSortDecryptResidues 2 1 K0 [] true (List.ofFn s0.coeffs) [inp5] ≠
        List.ofFn fun p => List.ofFn (centerLiftPoly
          (((ckksBitonicSort P rlk1 0 1 0 true cts0).get p).phase
            (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 K0 ct5 cv cts1 cr s0 m5 inp5 cts0
  refine ⟨ckksAbsResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct5,
    ckksCompareSwapResidues_eq (top := 0) P rlk1 (fun h => absurd rfl h) ct5 ct5,
    ckksTournamentMaxResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) cts1,
    ckksBitonicCompareLayerResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cv,
    ckksBitonicMergeResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cts1,
    ckksBitonicSortResidues_eq (top := 0) P rlk1 (fun _ h => absurd rfl h) true cts1, ?_, ?_⟩
  · rw [show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ => Subsingleton.elim _ 0)]
    simp only [ckksTournamentMaxDecryptResidues, List.foldl_nil, Nat.add_zero,
      K0, leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ,
      List.getD_nil, centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksEncryptResidues,
      ckksDecryptIntResidues, subResidues, padResidues, negacyclicMulResidues, s0, inp5]
    decide +kernel
  · rw [show (List.ofFn fun p : Fin (BitonicSort.arity 0) => List.ofFn (centerLiftPoly
        (((ckksBitonicSort P rlk1 0 1 0 true cts0).get p).phase
          (castPoly (q := P.q 1) s0))).coeffs) = [[0, 0]] by
      simp only [List.ofFn_eq_map, show List.finRange (BitonicSort.arity 0) = [⟨0, by decide⟩]
        from rfl, List.map_cons, List.map_nil,
        show Ciphertext.phase _ _ = 0 from Negacyclic.ext (funext fun _ => Subsingleton.elim _ 0),
        centerLiftPoly, Negacyclic.coeffs_ofCoeffs]
      decide +kernel]
    simp only [ckksBitonicSortDecryptResidues, ckksBitonicSortResidues, List.length_singleton,
      show (1 : ℕ).size = 1 from rfl, Nat.sub_self, List.range_zero, List.flatMap_nil,
      List.zip_nil_left, List.foldl_nil, Nat.add_zero, K0, leveledKeysResidues, P,
      List.ofFn_eq_map, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      ckksEncryptResidues, ckksDecryptIntResidues, subResidues, padResidues,
      negacyclicMulResidues, s0, inp5]
    decide +kernel

-- Genuine `LeveledParams 1` witness showing `r = 0, top = 0 < ℓ = 1` decrypt fails to match
-- `centerLiftPoly` on a non-zero message.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let msg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [-1, 0].getD i.val 0
      let inp : CKKSPlainInput := ⟨[0, 0], [-1, 0], [0, 0]⟩
      let ctsT := Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
        encrypt (castPoly (q := P.q (1 + 0 * (1 + 3 * (0 + 1)))) msWitSKey) 0 msg 0
      let ctsS := Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
        encrypt (castPoly (q := P.q (1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1))))
          msWitSKey) 0 msg 0
      ckksTournamentMaxDecryptResidues 2 1 (leveledKeysResidues P rlk 0) [] msWitKeyS [inp] ≠
        List.ofFn (centerLiftPoly ((ckksTournamentMax P rlk 0 1 0 ctsT).phase
          (castPoly msWitSKey))).coeffs ∧
      ckksBitonicSortDecryptResidues 2 1 (leveledKeysResidues P rlk 0) [] true msWitKeyS [inp] ≠
        List.ofFn fun p => List.ofFn (centerLiftPoly
          (((ckksBitonicSort P rlk 0 1 0 true ctsS).get p).phase (castPoly msWitSKey))).coeffs := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := msWitParams_exists
  have hk0 := witKeys0Eq_of P hQ hΔ hb hks rlk hrlk
  have hcl : List.ofFn (centerLiftPoly (castPoly (q := P.q 1)
      (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => ([-1, 0] : List ℤ).getD i.val 0))).coeffs =
      [-1, 0] := by
    have hq1 : P.q 1 = 512 := by
      rw [hQ]
      decide
    rw [hq1]
    decide +kernel
  have hph : ((encrypt (castPoly (q := P.q 1) msWitSKey) 0
      (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) 0).phase
      (castPoly msWitSKey)) =
      castPoly (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) := by
    rw [phase_encrypt, add_zero]
  refine ⟨P, rlk, ?_, ?_⟩
  · rw [hk0, ckksTournamentMax_zero, Vector.get_ofFn,
      show ∀ (h : 1 + 0 * (1 + 3 * (0 + 1)) = 1), congrArg P.q h ▸
        (encrypt (castPoly (q := P.q (1 + 0 * (1 + 3 * (0 + 1)))) msWitSKey) 0
          (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) 0) =
        encrypt (castPoly (q := P.q 1) msWitSKey) 0
          (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) 0 from fun _ => rfl,
      hph, hcl]
    · decide +kernel
    · rfl
  · rw [hk0, ckksBitonicSort_zero, List.ofFn_eq_map,
      show List.finRange (BitonicSort.arity 0) = [⟨0, Nat.one_pos⟩] from rfl]
    simp only [List.map_cons, List.map_nil]
    have hL0 : BitonicSort.numBitonicLayers 0 = 0 := rfl
    have heq : (Vector.ofFn fun i : Fin (BitonicSort.arity 0) =>
        congrArg P.q (show 1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1)) = 1 by
          simp [hL0]) ▸ (Vector.ofFn fun _ : Fin (BitonicSort.arity 0) =>
            encrypt (castPoly (q := P.q (1 + BitonicSort.numBitonicLayers 0 * (1 + 3 * (0 + 1))))
              msWitSKey) 0 (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) 0).get
          i).get ⟨0, Nat.one_pos⟩ =
        encrypt (castPoly (q := P.q 1) msWitSKey) 0
          (Negacyclic.ofCoeffs fun j => ([-1, 0] : List ℤ).getD j.val 0) 0 := by
      simp only [Vector.get_ofFn]
      exact Vector.get_ofFn _ _
    rw [heq, hph, hcl]
    decide +kernel

-- Isolated `≠` input separations (`rlks`, `stepLeaves`, `compLeaves`, and exact `top - 1`).
private example :
    ckksAbsResidues 2 0
        ⟨msWitKeys.qs, msWitKeys.deltas, msWitKeys.b, msWitKeys.ksLens, msWitKeys.rlks.set 1 []⟩
        [msWitSignStep] (msWitCtR 4 witIn0) ≠
      ckksAbsResidues 2 0 msWitKeys [msWitSignStep] (msWitCtR 4 witIn0) ∧
    ckksAbsResidues 2 0 msWitKeys [[[0, -4], [0, 21]]] (msWitCtR 4 witIn0) ≠
      ckksAbsResidues 2 0 msWitKeys [msWitSignStep] (msWitCtR 4 witIn0) ∧
    ckksCompareSwapResidues 2 0 msWitKeys [] [[0, -2], [8, 11]] (msWitCtR 4 witIn0)
        (msWitCtR 4 witIn1) ≠
      ckksCompareSwapResidues 2 0 msWitKeys [] msWitCompLeaf (msWitCtR 4 witIn0)
        (msWitCtR 4 witIn1) ∧
    ckksAbsResidues 2 0
        ⟨msWitKeys.qs.take 4, msWitKeys.deltas, msWitKeys.b, msWitKeys.ksLens, msWitKeys.rlks⟩
        [msWitSignStep] (msWitCtR 4 witIn0) ≠
      ckksAbsResidues 2 0 msWitKeys [msWitSignStep] (msWitCtR 4 witIn0) ∧
    ckksCompareSwapResidues 2 0
        ⟨msWitKeys.qs.take 4, msWitKeys.deltas, msWitKeys.b, msWitKeys.ksLens, msWitKeys.rlks⟩
        [] msWitCompLeaf (msWitCtR 4 witIn0) (msWitCtR 4 witIn1) ≠
      ckksCompareSwapResidues 2 0 msWitKeys [] msWitCompLeaf (msWitCtR 4 witIn0)
        (msWitCtR 4 witIn1) ∧
    ckksTournamentMaxResidues 2 0
        ⟨msWitKeys.qs.take 8, msWitKeys.deltas, msWitKeys.b, msWitKeys.ksLens, msWitKeys.rlks⟩
        (witR0 2) (witL4 8) ≠
      ckksTournamentMaxResidues 2 0 msWitKeys (witR0 2) (witL4 8) ∧
    ckksBitonicSortResidues 2 0
        ⟨msWitKeys.qs.take 12, msWitKeys.deltas, msWitKeys.b, msWitKeys.ksLens, msWitKeys.rlks⟩
        (witR0 3) true (witL4 12) ≠
      ckksBitonicSortResidues 2 0 msWitKeys (witR0 3) true (witL4 12) := by
  decide +kernel

-- Isolated `≠` input separations (`a`, `msg`, `e`, `s_key`, `ascending`, and input order).
private example :
    ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS [18, 29] witIn0.msg witIn0.e ≠
      ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg witIn0.e ∧
    ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a [49, -12] witIn0.e ≠
      ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg witIn0.e ∧
    ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg [2, -1] ≠
      ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg witIn0.e ∧
    ckksAbsDecryptResidues 2 0 msWitKeys [] [1, 1] witIn0.a witIn0.msg witIn0.e ≠
      ckksAbsDecryptResidues 2 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg witIn0.e ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true (witL2 4) ≠
      ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf false (witL2 4) ∧
    ckksBitonicMergeResidues 2 0 msWitKeys (witR0 1) true (witL2 4) ≠
      ckksBitonicMergeResidues 2 0 msWitKeys (witR0 1) false (witL2 4) ∧
    ckksBitonicSortResidues 2 0 msWitKeys (witR0 1) true (witL2 4) ≠
      ckksBitonicSortResidues 2 0 msWitKeys (witR0 1) false (witL2 4) ∧
    ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 1) true msWitKeyS [witIn0, witIn1] ≠
      ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 1) false msWitKeyS [witIn0, witIn1] ∧
    ckksCompareSwapResidues 2 0 msWitKeys [] msWitCompLeaf (msWitCtR 4 witIn0) (msWitCtR 4 witIn2) ≠
      ckksCompareSwapResidues 2 0 msWitKeys [] msWitCompLeaf (msWitCtR 4 witIn2)
        (msWitCtR 4 witIn0) ∧
    ckksTournamentMaxResidues 2 0 msWitKeys (witR0 1) [msWitCtR 4 witIn0, msWitCtR 4 witIn2] ≠
      ckksTournamentMaxResidues 2 0 msWitKeys (witR0 1) [msWitCtR 4 witIn2, msWitCtR 4 witIn0] ∧
    ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true (witL4 4) ≠
      ckksBitonicCompareLayerResidues 2 0 msWitKeys [] msWitCompLeaf true
        [msWitCtR 4 witIn1, msWitCtR 4 witIn0, msWitCtR 4 witIn2, msWitCtR 4 witIn3] ∧
    ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 3) true msWitKeyS witI4 ≠
      ckksBitonicSortDecryptResidues 2 0 msWitKeys (witR0 3) true msWitKeyS
        [witIn1, witIn0, witIn2, witIn3] := by
  decide +kernel

-- Shared `LeveledParams 1` link helpers keeping each witness example concise.
private def witMkA {P : LeveledParams 1} (lvl : ℕ) (inp : CKKSPlainInput) :
    Negacyclic (ZMod (P.q lvl)) (2 ^ 1) := Negacyclic.ofCoeffs fun i => inp.a.getD i.val 0
private def witMkZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) :=
  Negacyclic.ofCoeffs fun i => l.getD i.val 0
private def witCts1 {P : LeveledParams 1} (lvl : ℕ) :=
  Vector.ofFn fun i => encrypt (castPoly msWitSKey)
    (witPair (witMkA (P := P) lvl witIn0) (witMkA lvl witIn1) i)
    (witPair (witMkZ witIn0.msg) (witMkZ witIn1.msg) i)
    (witPair (witMkZ witIn0.e) (witMkZ witIn1.e) i)

private theorem witCts1Res (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (h0 : ∀ r ∈ witIn0.a, r < 2 ^ (5 + 4 * lvl))
    (h1 : ∀ r ∈ witIn1.a, r < 2 ^ (5 + 4 * lvl)) :
    (List.ofFn fun p => ctResidues ((witCts1 (P := P) lvl).get p)) =
      [msWitCtR lvl witIn0, msWitCtR lvl witIn1] := by
  rw [witOfFn_arity1]
  simp only [witCts1, Vector.get_ofFn, witPair, ↓reduceIte, one_ne_zero]
  rw [show encrypt (castPoly msWitSKey) (witMkA lvl witIn0) (witMkZ witIn0.msg) (witMkZ witIn0.e) =
      msMkCt lvl witIn0 from rfl,
    show encrypt (castPoly msWitSKey) (witMkA lvl witIn1) (witMkZ witIn1.msg) (witMkZ witIn1.e) =
      msMkCt lvl witIn1 from rfl,
    msWitMkCtR_eq_of P hQ lvl witIn0 rfl rfl rfl h0,
    msWitMkCtR_eq_of P hQ lvl witIn1 rfl rfl rfl h1]

private theorem witPairInps_eq (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (h0 : ∀ r ∈ witIn0.a, r < 2 ^ (5 + 4 * lvl))
    (h1 : ∀ r ∈ witIn1.a, r < 2 ^ (5 + 4 * lvl)) :
    (List.ofFn fun i => CKKSPlainInput.mk
      (polyResidues (witPair (witMkA (P := P) lvl witIn0) (witMkA lvl witIn1) i).coeffs)
      (List.ofFn (witPair (witMkZ witIn0.msg) (witMkZ witIn1.msg) i).coeffs)
      (List.ofFn (witPair (witMkZ witIn0.e) (witMkZ witIn1.e) i).coeffs)) = [witIn0, witIn1] := by
  rw [witOfFn_arity1]
  simp only [witPair, ↓reduceIte, one_ne_zero, witMkA, witMkZ,
    witInput_eq_of P hQ lvl witIn0 rfl rfl rfl h0, witInput_eq_of P hQ lvl witIn1 rfl rfl rfl h1]

-- Genuine `LeveledParams 1` link witnesses tying all six `*_eq`, four `*Decrypt*_eq`, and four
-- `decode_*_eq_decrypt` theorems to the pinned outputs.
private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      ctResidues (ckksAbs P rlk 0 0 (msMkCt 1 witIn0)) = ([7, 12], [1, 31]) ∧
      ctResidues (ckksAbs P rlk 1 0 (msMkCt 4 witIn0)) = ([14, 24], [8, 11]) ∧
      (let p := ckksCompareSwap P rlk 0 0 (msMkCt 4 witIn0) (msMkCt 4 witIn1)
       (ctResidues p.1, ctResidues p.2) = (([29, 28], [4, 16]), ([31, 24], [12, 17]))) ∧
      ctResidues (ckksTournamentMax P rlk 0 0 1 (witCts1 4)) = ([31, 24], [12, 17]) ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicCompareLayer P rlk 0 0 true
          (Vector.ofFn fun j : Fin (1 + 1) =>
            if j.val = 0 then msMkCt 4 witIn0 else msMkCt 4 witIn1)).get i)) =
        [([29, 28], [4, 16]), ([31, 24], [12, 17])] ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicMerge P rlk 0 0 1 true (witCts1 4)).get i)) =
        [([29, 28], [4, 16]), ([31, 24], [12, 17])] ∧
      List.ofFn (fun i => ctResidues ((ckksBitonicSort P rlk 0 0 1 true
          (witCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (0 + 1))))).get i)) =
        [([29, 28], [4, 16]), ([31, 24], [12, 17])] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := msWitParams_exists
  have hk := msWitKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hm := fun lvl inp ha hm he hbd => msWitMkCtR_eq_of P hQ lvl inp ha hm he hbd
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksAbsResidues_eq (top := 12) P rlk (fun _ => by omega), hk,
      show signStepLeafTables P 0 1 = [] from rfl, hm 1 witIn0 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksAbsResidues_eq (top := 12) P rlk (fun _ => by omega), hk, msWitStepEq_of P hΔ 1,
      hm 4 witIn0 rfl rfl rfl (by decide)]
    decide +kernel
  · dsimp only
    rw [← ckksCompareSwapResidues_eq (top := 12) P rlk (fun _ => by omega), hk,
      show signStepLeafTables P 0 _ = [] from rfl, msWitCompEq_of P hΔ 1,
      hm 4 witIn0 rfl rfl rfl (by decide), hm 4 witIn1 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksTournamentMaxResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      witR0Eq_of P hΔ 0 1, witCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicCompareLayerResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      show signStepLeafTables P 0 _ = [] from rfl, msWitCompEq_of P hΔ 1,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Vector.get_ofFn, Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.succ_ne_zero,
      hm 4 witIn0 rfl rfl rfl (by decide), hm 4 witIn1 rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksBitonicMergeResidues_eq (top := 12) P rlk (fun _ _ => by omega), hk,
      witR0Eq_of P hΔ 0 1, witCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel
  · rw [← ckksBitonicSortResidues_eq (top := 12) P rlk (fun _ _ => by decide), hk,
      show BitonicSort.numBitonicLayers 1 = 1 from rfl, witR0Eq_of P hΔ 0 1,
      witCts1Res P hQ _ (by decide) (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let c0 := encrypt (castPoly msWitSKey) (witMkA (P := P) 1 witIn0)
        (witMkZ witIn0.msg) (witMkZ witIn0.e)
      let cs := ckksCompareSwap P rlk 0 0
        (encrypt (castPoly msWitSKey) (witMkA 4 witIn0) (witMkZ witIn0.msg) (witMkZ witIn0.e))
        (encrypt (castPoly msWitSKey) (witMkA 4 witIn1) (witMkZ witIn1.msg) (witMkZ witIn1.e))
      let tm := ckksTournamentMax P rlk 0 0 1 (witCts1 4)
      let bs := ckksBitonicSort P rlk 0 0 1 true
        (witCts1 (0 + BitonicSort.numBitonicLayers 1 * (1 + 3 * (0 + 1))))
      List.ofFn (centerLiftPoly ((ckksAbs P rlk 0 0 c0).phase (castPoly msWitSKey))).coeffs =
          [-12, 4] ∧
        (List.ofFn (centerLiftPoly (cs.1.phase (castPoly msWitSKey))).coeffs,
         List.ofFn (centerLiftPoly (cs.2.phase (castPoly msWitSKey))).coeffs) =
          ([-3, 15], [3, 10]) ∧
        List.ofFn (centerLiftPoly (tm.phase (castPoly msWitSKey))).coeffs = [3, 10] ∧
        (List.ofFn fun p => List.ofFn (centerLiftPoly
          ((bs.get p).phase (castPoly msWitSKey))).coeffs) = [[-3, 15], [3, 10]] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly msWitSKey)
          (ckksAbs P rlk 0 0 c0) = dec [-12, 4] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly msWitSKey) cs.1 = dec [-3, 15] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly msWitSKey) cs.2 = dec [3, 10] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly msWitSKey) tm = dec [3, 10] ∧
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly msWitSKey)
          (bs.get ⟨0, by decide⟩) = dec [-3, 15] := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := msWitParams_exists
  have hk := msWitKeysEq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn msWitSKey.coeffs = msWitKeyS := by
    simpa [msWitSKey] using msWitOfFn2 msWitKeyS 0 rfl
  have hL : BitonicSort.numBitonicLayers 1 = 1 := rfl
  have hrA : ckksAbsDecryptResidues (2 ^ 1) 0 msWitKeys [] msWitKeyS witIn0.a witIn0.msg
      witIn0.e = [-12, 4] := by decide +kernel
  have hrC : ckksCompareSwapDecryptResidues (2 ^ 1) 0 msWitKeys [] msWitCompLeaf msWitKeyS
      witIn0.a witIn1.a witIn0.msg witIn0.e witIn1.msg witIn1.e = ([-3, 15], [3, 10]) := by
    decide +kernel
  have hrT : ckksTournamentMaxDecryptResidues (2 ^ 1) 0 msWitKeys (witR0 1) msWitKeyS
      [witIn0, witIn1] = [3, 10] := by decide +kernel
  have hrS : ckksBitonicSortDecryptResidues (2 ^ 1) 0 msWitKeys (witR0 1) true msWitKeyS
      [witIn0, witIn1] = [[-3, 15], [3, 10]] := by decide +kernel
  have ⟨hC1, hC2⟩ := decode_ckksCompareSwapDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
    (fun _ _ => by decide) msWitSKey (witMkA 4 witIn0) (witMkA 4 witIn1)
    (witMkZ witIn0.msg) (witMkZ witIn0.e) (witMkZ witIn1.msg) (witMkZ witIn1.e)
  rw [hk, show signStepLeafTables P 0 _ = [] from rfl, msWitCompEq_of P hΔ 1, hs, witMkA,
    witMkA, witMkZ, witMkZ, witMkZ, witMkZ, msWitPolyRes2 P hQ 4 witIn0.a rfl (by decide),
    msWitPolyRes2 P hQ 4 witIn1.a rfl (by decide),
    msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, hrC] at hC1 hC2
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, hC1.symm, hC2.symm, ?_, ?_⟩
  · rw [← ckksAbsDecryptResidues_eq (k := 0) (top := 12) P rlk (fun _ => by decide), hk,
      show signStepLeafTables P 0 1 = [] from rfl, hs, witMkA, witMkZ, witMkZ,
      msWitPolyRes2 P hQ 1 witIn0.a rfl (by decide), msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, hrA]
  · rw [← ckksCompareSwapDecryptResidues_eq (k := 0) (top := 12) P rlk (fun _ => by decide), hk,
      show signStepLeafTables P 0 _ = [] from rfl, msWitCompEq_of P hΔ 1, hs, witMkA, witMkA,
      witMkZ, witMkZ, witMkZ, witMkZ, msWitPolyRes2 P hQ 4 witIn0.a rfl (by decide),
      msWitPolyRes2 P hQ 4 witIn1.a rfl (by decide),
      msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, hrC]
  · rw [witCts1, ← ckksTournamentMaxDecryptResidues_eq (k := 0) (top := 12) P rlk
      (fun _ => by decide), hk, witR0Eq_of P hΔ 0 1, hs,
      witPairInps_eq P hQ 4 (by decide) (by decide), hrT]
  · rw [witCts1, ← ckksBitonicSortDecryptResidues_eq (k := 0) (top := 12) P rlk
      (fun _ => by decide), hk, hL, witR0Eq_of P hΔ 0 1, hs,
      witPairInps_eq P hQ 4 (by decide) (by decide), hrS]
  · rw [← decode_ckksAbsDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, show signStepLeafTables P 0 1 = [] from rfl, hs, witMkA,
      witMkZ, witMkZ, msWitPolyRes2 P hQ 1 witIn0.a rfl (by decide),
      msWitOfFn2 _ _ rfl, msWitOfFn2 _ _ rfl, hrA]
  · rw [witCts1, ← decode_ckksTournamentMaxDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, witR0Eq_of P hΔ 0 1, hs,
      witPairInps_eq P hQ 4 (by decide) (by decide), hrT]
  · rw [witCts1, ← decode_ckksBitonicSortDecryptResidues_eq_decrypt (k := 0) (top := 12) P rlk
      (fun _ _ => by decide), hk, hL, witR0Eq_of P hΔ 0 1, hs,
      witPairInps_eq P hQ 4 (by decide) (by decide), hrS]
    rfl

end Cslib.Crypto.RLWE.CKKS
