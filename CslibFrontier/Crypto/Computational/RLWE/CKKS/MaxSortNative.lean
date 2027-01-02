/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSortNative.Core
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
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
(background: [Batcher1968], [CheonKimKimSong2017], [LeeLeeLeeKimNo2021]). Concrete active, boundary,
and input-separation witnesses live in `CslibFrontierTests.Crypto.CKKS`.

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
`encCKKSPlainInput`, `encIntTable`, `encList encIntTable`, `encCKKSReluRoundLeaves`). The sign
iteration count `k`, round
count `r`, merge height `m`, and sort depth are derived directly from the encoded table and
ciphertext list lengths, so there are no unary `k`, `r`, `m`, or `depth` arguments.
`leveledKeysResidues`, `signStepLeafTables`, `chebBSGSLeafCoeffs`, `reluRoundLeaves`, and
`stageRoundLeaves` are `noncomputable` representation maps passed as precomputed binary inputs, so
the PPT bounds are polynomial in their encoded sizes rather than in binary `k`, `r`, or real
coefficients. Complex-slot `CKKS.decode` is `noncomputable` and lies outside the PPT theorems
(which cover residue evaluation and centered integer decryption only). All 29 headline theorems are
registered in `CslibFrontierResults.Entries.CKKSMaxSortNative`.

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
  · exact decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      fun _ _ => ckksAbsDecryptResidues_eq P rlk (htop hm) s_key a msg e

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
    exact ⟨decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
        fun _ _ => congrArg Prod.fst h,
      decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
        fun _ _ => congrArg Prod.snd h⟩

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
  · exact decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      fun _ _ => ckksTournamentMaxDecryptResidues_eq P rlk (htop hm) s_key a msg e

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
    refine decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly s_key) _ _
      fun _ _ => ?_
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
          ckksRunBitonicLayersResidues, List.length_singleton,
          show (1 : ℕ).size - 1 = 0 from rfl, show bitonicSortSchedule 0 = [] from rfl,
          List.zip_nil_left, List.foldl_nil, Nat.add_zero, List.getD_cons_zero]
        exact ckksDecryptIntResidues_encrypt_zero _ _ _ _ _ _
          (by simpa [List.ofFn_eq_map] using hz)]
      simpa [ckksBitonicSortErr, BitonicSort.numBitonicLayers, BitonicSort.sort] using hb
    · exfalso
      have hEnn : 0 ≤ E_in := (norm_nonneg _).trans
        (hE ⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩ j)
      have h2 := ckksBitonicSortErr_ge_two P (one_le_of_fin_half j) (k₁ + k₂) ℓ r hr.ne' hEnn
      cast_linarith [P.Δ_pos ℓ]

/-! ### 2. Local Ciphertext Bounds for Fold Invariants -/

private theorem ctAddSub_drop_relu_ctBounded (d lvl maxLen maxBits : ℕ)
    (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (x y : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hx : ctBounded maxLen maxBits x) :
    let dr := ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) lvl K x
    let rel := ckksReluResidues d lvl K sL cL y
    let qLo := K.qs.getD lvl 0
    ctBounded maxLen maxBits (ctAddResidues qLo dr rel) ∧
      ctBounded maxLen maxBits (ctSubResidues qLo dr rel) := by
  let dr := ckksDropLevelsResidues d (1 + 3 * (sL.length + 1)) lvl K x
  let rel := ckksReluResidues d lvl K sL cL y
  obtain ⟨hd1, hd2, hb1, hb2⟩ :=
    ckksDropLevelsResidues_ctBounded d maxLen maxBits K _ lvl x hd hk hx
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
      (hp : 0 < K.qs.getD lvl 0 → ∀ a b, f a b < K.qs.getD lvl 0) : ctBounded maxLen maxBits
      ((dr.1.zip rel.1).map fun p => f p.1 p.2, (dr.2.zip rel.2).map fun p => f p.1 p.2) :=
    let hf (a b : ℕ) (h : a ∈ dr.1 ∧ b ∈ rel.1 ∨ a ∈ dr.2 ∧ b ∈ rel.2) :=
      (Nat.eq_zero_or_pos (K.qs.getD lvl 0)).elim
        (fun hq0 =>
          h.elim (fun ⟨ha, hb⟩ => (h0 hq0 a b (hrz hq0 b (by simp [hb]))).symm ▸ hb1 a ha)
            (fun ⟨ha, hb⟩ => (h0 hq0 a b (hrz hq0 b (by simp [hb]))).symm ▸ hb2 a ha))
        (fun hqP => (length_encNat_mono (hp hqP a b).le).trans (keys_qs_getD_le K lvl hk))
    ⟨by simpa using (min_le_left _ _).trans hd1, by simpa using (min_le_left _ _).trans hd2,
     fun _ h => (List.mem_map.mp h).elim fun _ hp => hp.2 ▸ hf _ _ (Or.inl (List.of_mem_zip hp.1)),
     fun _ h => (List.mem_map.mp h).elim fun _ hp => hp.2 ▸ hf _ _ (Or.inr (List.of_mem_zip hp.1))⟩
  exact ⟨hboth (fun a b => (a + b) % K.qs.getD lvl 0) (fun hq _ _ hb => by simp [hb,
        show K.qs[lvl]?.getD 0 = 0 from hq]) (fun hq _ _ => Nat.mod_lt _ hq),
    hboth (fun a b => (((a : ℤ) - b) % (K.qs.getD lvl 0 : ℤ)).toNat)
      (fun hq _ _ hb => by simp [hb, show K.qs[lvl]?.getD 0 = 0 from hq])
      (fun hq _ _ => (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
        (Int.emod_lt_of_pos _ (by omega)))⟩

private theorem compareLayer_ctBounded (d lvl maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hcts : ∀ c ∈ cts, ctBounded maxLen maxBits c) :
    ∀ c ∈ ckksBitonicCompareLayerResidues d lvl K sL cL asc cts, ctBounded maxLen maxBits c := by
  have hsw : ∀ p ∈ ((cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2))).map fun p =>
      ckksCompareSwapResidues d lvl K sL cL p.1 p.2,
      ctBounded maxLen maxBits p.1 ∧ ctBounded maxLen maxBits p.2 := fun p hp => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
    exact ⟨(ctAddSub_drop_relu_ctBounded d lvl maxLen maxBits K sL cL a _ hd hk
        (hcts a (List.mem_of_mem_take (List.of_mem_zip hab).1))).2,
      (ctAddSub_drop_relu_ctBounded d lvl maxLen maxBits K sL cL b _ hd hk
        (hcts b (List.mem_of_mem_drop (List.of_mem_zip hab).2))).1⟩
  intro c hc
  dsimp only [ckksBitonicCompareLayerResidues] at hc
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hc <;>
    rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    first
    | exact (hsw _ (List.mem_map.mpr hp)).1
    | exact (hsw _ (List.mem_map.mpr hp)).2

private theorem layerStep_ctBounded (d lvl maxLen maxBits : ℕ) (K : CKKSLeveledKeysResidues)
    (sL : List (List (List ℤ))) (cL : List (List ℤ)) (depth : ℕ) (asc : Bool)
    (cts : List (List ℕ × List ℕ)) (kj : ℕ × ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues K).length ≤ maxBits)
    (hcts : ∀ c ∈ cts, ctBounded maxLen maxBits c) :
    ∀ c ∈ ckksBitonicLayerStepResidues d lvl K sL cL depth asc cts kj,
      ctBounded maxLen maxBits c :=
  bitonicLayerStep_mem _ depth asc cts kj
    (fun dir u hu => compareLayer_ctBounded d lvl maxLen maxBits K sL cL dir u hd hk hu) hcts

private theorem encListCt_input_bnd {d : ℕ} (cts : List (List ℕ × List ℕ))
    (keys : CKKSLeveledKeysResidues) :
    ∀ c ∈ cts, ctBounded (d + (encList encCtResidues cts).length)
      ((encNat 0).length + (encCKKSLeveledKeysResidues keys).length +
        (encList encCtResidues cts).length) c := fun c hc => by
  have hcl : 2 * (encCtResidues c).length + 1 ≤ (encList encCtResidues cts).length :=
    length_two_encElem_le_encList encCtResidues hc
  obtain ⟨hl1, hl2, hb1, hb2⟩ := ctBounded_input_le (d := d) c
    (maxBits := (encNat 0).length + (encCKKSLeveledKeysResidues keys).length +
      (encList encCtResidues cts).length) (by omega)
  exact ⟨hl1.trans (by omega), hl2.trans (by omega), hb1, hb2⟩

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
  exact computableInPolyTime_ckksMulRescaleAt hd hℓ hkeys hdrop hsgn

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
  unfold ckksBitonicLayerStepResidues
  exact computableInPolyTime_bitonicLayerStep (by realize_ppt) (by realize_ppt) hdepth hasc hcts hkj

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
    let encP := encProd encUnary encCKKSLeveledKeysResidues
    let encSt := encProd (encList encCtResidues) encNat
    ComputableInPolyTime (fun q : ((ℕ × CKKSLeveledKeysResidues) ×
      (List (List ℕ × List ℕ) × ℕ)) × CKKSReluRoundLeaves =>
      ckksTournamentStepResidues q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd encP encSt) encCKKSReluRoundLeaves) encSt := by
  let encP := encProd encUnary encCKKSLeveledKeysResidues
  let encSt := encProd (encList encCtResidues) encNat
  let encW :=
    encProd (encProd (encProd (encProd encP encNat) encCKKSReluRoundLeaves) encCtResidues)
      encCtResidues
  have hpair := ComputableInPolyTime.pairAdjacentWith
    (encP := encProd (encProd encP encNat) encCKKSReluRoundLeaves)
    (encA := encCtResidues) (encB := encCtResidues)
    (f := fun p a b =>
      let lv := p.1.2 - (1 + 3 * (p.2.stepLeaves.length + 1))
      ctAddResidues (p.1.1.2.qs.getD lv 0)
        (ckksDropLevelsResidues p.1.1.1 (1 + 3 * (p.2.stepLeaves.length + 1)) lv p.1.1.2 b)
        (ckksReluResidues p.1.1.1 lv p.1.1.2 p.2.stepLeaves p.2.compLeaf
          (ctSubResidues (p.1.1.2.qs.getD p.1.2 0) a b)))
    (by
      have _ := ppt_stepLen (enc := encW) (by polytime : ComputableInPolyTime (fun w =>
        w.1.1.2.stepLeaves) encW _)
      have hK : ComputableInPolyTime (fun w => w.1.1.1.1.2) encW encCKKSLeveledKeysResidues :=
        by polytime
      have _ := ppt_keysQ hK (by realize_ppt : ComputableInPolyTime
        (fun w => w.1.1.1.2 - (1 + 3 * (w.1.1.2.stepLeaves.length + 1))) encW encNat)
      have _ := ppt_keysQ hK (by polytime : ComputableInPolyTime (fun w => w.1.1.1.2) encW _)
      realize_ppt)
  have _ := ppt_stepLen (enc := encProd (encProd encP encSt) encCKKSReluRoundLeaves)
    (by polytime : ComputableInPolyTime (fun q => q.2.stepLeaves) _ _)
  exact (hpair.comp (by realize_ppt : ComputableInPolyTime
    (fun q => (((q.1.1, q.1.2.2), q.2), q.1.2.1)) (encProd (encProd encP encSt)
      encCKKSReluRoundLeaves) (encStreamInput (encProd (encProd encP encNat)
      encCKKSReluRoundLeaves) encCtResidues))).prod (by realize_ppt)

private theorem ppt_foldStart {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {ℓ : α → ℕ} {xs : α → List β} {f : β → List (List (List ℤ))}
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hxs : ComputableInPolyTime xs enc (encList encB))
    (hf : ComputableInPolyTime f encB (encList encIntTable))
    (hb : ∀ b, (f b).length ≤ (encB b).length) :
    ComputableInPolyTime (fun x =>
      ℓ x + (xs x).foldl (fun a b => a + (1 + 3 * ((f b).length + 1))) 0) enc encNat := by
  have hsum := ppt_roundSum hxs hf hb
  realize_ppt

private theorem foldState_enc_le {n maxLen maxBits start cur : ℕ} {cts : List (List ℕ × List ℕ)}
    (hlen : cts.length ≤ n) (hcur : cur ≤ start) (hb : ∀ c ∈ cts, ctBounded maxLen maxBits c) :
    (encProd (encList encCtResidues) encNat (cts, cur)).length ≤
      2 * (n * (2 * (3 * (maxLen * (2 * maxBits + 1)) + 1) + 1)) + (encNat start).length + 2 := by
  have h1 := length_encList_le_mul encCtResidues hlen fun _ hc => ctBounded_enc_le (hb _ hc)
  have h2 := length_encNat_mono hcur
  rw [encProd_apply, List.length_append, length_delimit]
  dsimp only
  omega

/-- `ckksTournamentMaxResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `roundLeaves`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksTournamentMaxResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {roundLeaves : α → List CKKSReluRoundLeaves}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hrounds : ComputableInPolyTime roundLeaves enc (encList encCKKSReluRoundLeaves))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksTournamentMaxResidues (d x) (ℓ x) (keys x) (roundLeaves x) (cts x))
      enc encCtResidues := by
  have hstart := ppt_foldStart (f := CKKSReluRoundLeaves.stepLeaves) hℓ hrounds (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.stepLeaves).trans
      (by enc_len [encCKKSReluRoundLeaves_apply]))
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd encUnary encCKKSLeveledKeysResidues) (encA := encCKKSReluRoundLeaves)
    (encB := encProd (encList encCtResidues) encNat)
    (step := fun (d0, K) st rl => ckksTournamentStepResidues d0 K st rl)
    (hd.prod hkeys) hrounds (hcts.prod hstart) ppt_tournStep
    (fun x st => st.1.length ≤ (cts x).length ∧
      st.2 ≤ ℓ x + (roundLeaves x).foldl
        (fun a rl => a + (1 + 3 * (rl.stepLeaves.length + 1))) 0 ∧
      ∀ c ∈ st.1, ctBounded (d x + (encList encCtResidues (cts x)).length)
        ((encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
          (encList encCtResidues (cts x)).length) c)
    (fun x => ⟨le_rfl, le_rfl, encListCt_input_bnd (cts x) (keys x)⟩)
    (fun x st rl _ hinv =>
      ⟨(ComputableInOWithOutput.pairAdjacent_mem_args st.1).1.trans hinv.1,
       (Nat.sub_le _ _).trans hinv.2.1, fun c hc =>
         let ⟨_, _, b, hb, heq⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 c hc
         heq ▸ (ctAddSub_drop_relu_ctBounded (d x) _ _ _ (keys x) rl.stepLeaves rl.compLeaf b _
           (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hinv.2.2 b hb)).1⟩)
    (polyBounded_foldStateSize hd hkeys hcts hstart)
    (fun _ _ hinv => foldState_enc_le hinv.1 hinv.2.1 hinv.2.2)
  exact ComputableInPolyTime.listGetD_dyn hfold.fst' (.const 0)
    ((ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)).prod
      (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)))

private theorem ppt_layerPairStep :
    let encPair := encProd (encProd encNat encNat) encCKKSReluRoundLeaves
    let encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encBool)
    let encSt := encProd (encList encCtResidues) encNat
    ComputableInPolyTime (fun q : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × Bool)) ×
      (List (List ℕ × List ℕ) × ℕ)) × ((ℕ × ℕ) × CKKSReluRoundLeaves) =>
      ckksBitonicLayerFoldStepResidues q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encP encSt) encPair) encSt := by
  let encArg := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encBool)) (encProd (encList encCtResidues) encNat))
    (encProd (encProd encNat encNat) encCKKSReluRoundLeaves)
  have _ := ppt_stepLen (enc := encArg)
    (by polytime : ComputableInPolyTime (fun (_, (_, rl)) => rl.stepLeaves) encArg _)
  have hlv : ComputableInPolyTime (fun ((_, (_, cur)), (_, rl)) =>
      cur - (1 + 3 * (rl.stepLeaves.length + 1))) encArg encNat := by realize_ppt
  exact (computableInPolyTime_ckksBitonicLayerStepResidues (by polytime) hlv (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)).prod hlv

private theorem ppt_runBitonicLayers {α : Type} {enc : α ↪ List Bool}
    {d ℓ depth : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {asc : α → Bool}
    {sched : α → List (ℕ × ℕ)} {layerLeaves : α → List CKKSReluRoundLeaves}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hsched : ComputableInPolyTime sched enc (encList (encProd encNat encNat)))
    (hlayers : ComputableInPolyTime layerLeaves enc (encList encCKKSReluRoundLeaves))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x =>
      ckksRunBitonicLayersResidues (d x) (ℓ x) (keys x) (depth x) (asc x) (sched x)
        (layerLeaves x) (cts x)) enc (encList encCtResidues) := by
  have hpairs := (ComputableInPolyTime.zip (encProd encNat encNat)
    encCKKSReluRoundLeaves).comp (hsched.prod hlayers)
  have hstart := ppt_foldStart (f := fun p => p.2.stepLeaves) hℓ hpairs (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.2.stepLeaves).trans
      (by enc_len [encProd_apply, encCKKSReluRoundLeaves_apply]))
  exact (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encBool))
    (encA := encProd (encProd encNat encNat) encCKKSReluRoundLeaves)
    (encB := encProd (encList encCtResidues) encNat)
    (step := fun ((d0, K), (dp, a0)) st p =>
      ckksBitonicLayerFoldStepResidues d0 K dp a0 st p.1 p.2)
    ((hd.prod hkeys).prod (hdepth.prod hasc)) hpairs (hcts.prod hstart) ppt_layerPairStep
    (fun x st => st.1.length = (cts x).length ∧
      st.2 ≤ ℓ x + ((sched x).zip (layerLeaves x)).foldl
        (fun a b => a + (1 + 3 * (b.2.stepLeaves.length + 1))) 0 ∧
      ∀ c ∈ st.1, ctBounded (d x + (encList encCtResidues (cts x)).length)
        ((encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
          (encList encCtResidues (cts x)).length) c)
    (fun x => ⟨rfl, le_rfl, encListCt_input_bnd (cts x) (keys x)⟩)
    (fun x st p _ hinv =>
      ⟨(ckksBitonicLayerStepResidues_length ..).trans hinv.1, (Nat.sub_le _ _).trans hinv.2.1,
       layerStep_ctBounded (d x) (st.2 - (1 + 3 * (p.2.stepLeaves.length + 1))) _ _
         (keys x) p.2.stepLeaves p.2.compLeaf (depth x) (asc x) st.1 p.1
         (Nat.le_add_right _ _) (Nat.le_add_right _ _) hinv.2.2⟩)
    (polyBounded_foldStateSize hd hkeys hcts hstart)
    (fun _ _ hinv => foldState_enc_le hinv.1.le hinv.2.1 hinv.2.2)).fst'

/-- `ckksBitonicMergeResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `layerLeaves`, `ascending`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicMergeResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {layerLeaves : α → List CKKSReluRoundLeaves}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc (encList encCKKSReluRoundLeaves))
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksBitonicMergeResidues (d x) (ℓ x) (keys x) (layerLeaves x) (asc x) (cts x))
      enc (encList encCtResidues) := by
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encCtResidues).comp hcts))
  have hmU : ComputableInPolyTime (fun x => (cts x).length.size - 1) enc encUnary := by realize_ppt
  have hmB := ComputableInPolyTime.unary_to_binary.comp hmU
  have hsched := ComputableInPolyTime.mapWith (encP := encNat) (encA := encUnary)
    (encB := encProd encNat encNat)
    ((ComputableInPolyTime.fst encNat encUnary).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
    hmB (by realize_ppt : ComputableInPolyTime
      (fun x => (List.range ((cts x).length.size - 1)).reverse) enc (encList encUnary))
  exact ppt_runBitonicLayers hd hℓ (by realize_ppt) hkeys hasc hsched hlayers hcts

/-- `ckksBitonicSortResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `layerLeaves`, `ascending`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBitonicSortResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {layerLeaves : α → List CKKSReluRoundLeaves}
    {asc : α → Bool} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc (encList encCKKSReluRoundLeaves))
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksBitonicSortResidues (d x) (ℓ x) (keys x) (layerLeaves x) (asc x) (cts x))
      enc (encList encCtResidues) := by
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encCtResidues).comp hcts))
  exact ppt_runBitonicLayers hd hℓ (by realize_ppt) hkeys hasc
    (computableInPolyTime_bitonicSortSchedule hcts) hlayers hcts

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
    {roundLeaves : α → List CKKSReluRoundLeaves}
    {s_key : α → List ℤ} {inputs : α → List CKKSPlainInput}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hrounds : ComputableInPolyTime roundLeaves enc (encList encCKKSReluRoundLeaves))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinps : ComputableInPolyTime inputs enc (encList encCKKSPlainInput)) :
    ComputableInPolyTime
      (fun x => ckksTournamentMaxDecryptResidues (d x) (ℓ x) (keys x) (roundLeaves x)
        (s_key x) (inputs x))
      enc (encList encIntBin) := by
  have hsum := ppt_roundSum (f := CKKSReluRoundLeaves.stepLeaves) hrounds (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.stepLeaves).trans
      (by enc_len [encCKKSReluRoundLeaves_apply]))
  have hqt := ppt_keysQ hkeys (by realize_ppt : ComputableInPolyTime
    (fun x => ℓ x + (roundLeaves x).foldl
      (fun a b => a + (1 + 3 * (b.stepLeaves.length + 1))) 0)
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
    {layerLeaves : α → List CKKSReluRoundLeaves}
    {asc : α → Bool} {s_key : α → List ℤ} {inputs : α → List CKKSPlainInput}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hlayers : ComputableInPolyTime layerLeaves enc (encList encCKKSReluRoundLeaves))
    (hasc : ComputableInPolyTime asc enc encBool)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinps : ComputableInPolyTime inputs enc (encList encCKKSPlainInput)) :
    ComputableInPolyTime
      (fun x => ckksBitonicSortDecryptResidues (d x) (ℓ x) (keys x) (layerLeaves x)
        (asc x) (s_key x) (inputs x))
      enc (encList (encList encIntBin)) := by
  have hschedB := computableInPolyTime_bitonicSortSchedule hinps
  have hpairs := (ComputableInPolyTime.zip (encProd encNat encNat)
    encCKKSReluRoundLeaves).comp (hschedB.prod hlayers)
  have hsum := ppt_roundSum (f := fun p => p.2.stepLeaves) hpairs (by polytime)
    (fun b => (Cslib.Encoding.length_le_length_encList encIntTable b.2.stepLeaves).trans
      (by enc_len [encProd_apply, encCKKSReluRoundLeaves_apply]))
  have hqt := ppt_keysQ hkeys (by realize_ppt : ComputableInPolyTime
    (fun x => ℓ x + ((bitonicSortSchedule ((inputs x).length.size - 1)).zip (layerLeaves x)).foldl
      (fun a b => a + (1 + 3 * (b.2.stepLeaves.length + 1))) 0) enc encNat)
  have hqo := ppt_keysQ hkeys hℓ
  have hcts := ppt_encryptInputs hd hqt (ppt_keyMod hskey hqt) hinps
  have hout := computableInPolyTime_ckksBitonicSortResidues hd hℓ hkeys hlayers hasc hcts
  have hp := ComputableInPolyTime.fst (encProd (encProd encUnary encNat) (encList encNat))
    encCtResidues
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_ckksDecryptIntResidues hp.fst'.fst' hp.fst'.snd' hp.snd'
      (ComputableInPolyTime.snd _ _))
    ((hd.prod hqo).prod (ppt_keyMod hskey hqo)) hout

end Cslib.Crypto.RLWE.CKKS
