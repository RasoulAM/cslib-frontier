/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaiseNative
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Native
public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Bidirectional CKKS ↔ TFHE Scheme Switching

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the deterministic bidirectional scheme-
switching and slotwise lookup-table operations in
`CslibFrontier/Crypto/Computational/RLWE/SchemeSwitch.lean` (background: [ChenDaiKimSong2021],
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [ChillottiGamaGeorgievaIzabachene2016]), reusing
`CKKS.slotToCoeffResidues`, `CKKS.coeffToSlotHalfResidues`, `InspiRING.preprocessPackResidues`,
`InspiRING.packResidues`, `InspiRING.keyBundleResidues`, `TFHE.sampleExtractAtResidues`,
`TFHE.sampleExtractResidues`, `TFHE.lweKeySwitchResidues`, `TFHE.lweModSwitchResidues`,
`TFHE.blindRotateResidues`, `encCtResidues`, `encLWECtResidues`, `encKeySwitchKeyResidues`,
`encLWEKSKResidues`, `encBKResidues`, and `Cslib.encIntTable` without adding duplicate encoding
aliases or wrapper defs:

1. **`CKKS → LWE` (`ckksToLWEResidues`, `ckksToLWEResidues_eq`)**: composes
   `CKKS.slotToCoeffResidues` with `TFHE.sampleExtractAtResidues` over `List.range d`, guarded by
   `m ≠ 0 → 0 < q` (holding unconditionally at `m = 0`, including `q = 0`).
2. **`LWE → CKKS` (`lweToCKKSHalfResidues`, `lweToCKKSResidues`, `lweToCKKSHalfResidues_eq`,
   `lweToCKKSResidues_eq`)**: composes `InspiRING.preprocessPackResidues`,
   `InspiRING.packResidues`, and `CKKS.coeffToSlotHalfResidues` (sharing `pre` and `packed` across
   both halves in `lweToCKKSResidues`), guarded by `m ≠ 0 → Odd q` (holding unconditionally at
   `m = 0`, including `q = 0` and even `q`).
3. **Slotwise LUT evaluation (`lweEvalLUTResidues`, `ckksEvalLUTResidues`,
   `lweEvalLUTResidues_eq`, `ckksEvalLUTResidues_eq`)**: derives the bootstrapping-key dimension
   `n := bk.length` inside `lweEvalLUTResidues` (`lweKeySwitchResidues` → `lweModSwitchResidues` →
   `blindRotateResidues` → `sampleExtractResidues`, guarded by `0 < q` under `[NeZero d]`), and
   composes `ckksToLWEResidues`, `List.map (lweEvalLUTResidues ...)`, and `lweToCKKSResidues` in
   `ckksEvalLUTResidues` (guarded by `m ≠ 0 → Odd q`).
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli `q`, gadget bit-widths `b*`, digit counts `ℓ*`, keys,
   diagonals, test polynomials, and ciphertexts in binary (`encNat` / `encIntBin`); only ring
   degree `d = 2 ^ m` uses unary `encUnary` (with `n := bk.length` derived from `bk`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `SchemeSwitch.ckksToLWE`, `SchemeSwitch.lweToCKKSHalf`,
`SchemeSwitch.lweToCKKS`, `SchemeSwitch.lweEvalLUT`, and `SchemeSwitch.ckksEvalLUT`. Complex
canonical embeddings, noise-bound proofs, sampling, non-negacyclic LUT extensions, rescaling
between stages, and security claims remain outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWEResidues`: native `CKKS → LWE` switching.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalfResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSResidues`: native one-half and two-half `LWE → CKKS`
  switching sharing `InspiRING.preprocessPackResidues` and `InspiRING.packResidues`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUTResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUTResidues`: native single-ciphertext LWE and
  end-to-end slotwise CKKS negacyclic LUT evaluation.

## Main results

* `Cslib.Crypto.RLWE.SchemeSwitch.sampleExtractAtResidues_eq_schemeSwitch`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWEResidues_eq`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalfResidues_eq`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSResidues_eq`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUTResidues_eq`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUTResidues_eq`: exact algebraic agreement theorems
  with zero-collapse and odd-modulus guards.
* `Cslib.Crypto.RLWE.SchemeSwitch.computableInPolyTime_ckksToLWEResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.computableInPolyTime_lweToCKKSHalfResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.computableInPolyTime_lweToCKKSResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.computableInPolyTime_lweEvalLUTResidues`,
  `Cslib.Crypto.RLWE.SchemeSwitch.computableInPolyTime_ckksEvalLUTResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], Applied Cryptography and Network Security (ACNS 2021),
  Lecture Notes in Computer Science, vol. 12726, pp. 460–479, Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
-/

public section

namespace Cslib.Crypto.RLWE.SchemeSwitch

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.TFHE
open Turing.MultiTapeTM

/-! ### 1. Native Scheme-Switching and LUT Operations -/

/-- Native `CKKS → LWE` switching: applies `CKKS.slotToCoeffResidues` and extracts all `d` scalar
LWE ciphertexts via `TFHE.sampleExtractAtResidues`. -/
@[expose] def ckksToLWEResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagLo diagHi : List (List ℤ))
    (ctLo ctHi : List ℕ × List ℕ) : List (List ℕ × ℕ) :=
  let ct := slotToCoeffResidues d q b ℓ rotPows diagLo diagHi ctLo ctHi
  (List.range d).map fun r => sampleExtractAtResidues d q r ct

/-- Native one-half `LWE → CKKS` switching: packs `cts` via `InspiRING.preprocessPackResidues` and
`InspiRING.packResidues`, then applies `CKKS.coeffToSlotHalfResidues`. -/
@[expose] def lweToCKKSHalfResidues (d q b_pk b_c2s ℓ_pk ℓ_c2s : ℕ)
    (kb : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagPt : List (List ℤ)) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let pre := InspiRING.preprocessPackResidues d q b_pk ℓ_pk (cts.map Prod.fst) kb
  let packed := InspiRING.packResidues d q pre (cts.map Prod.snd)
  coeffToSlotHalfResidues d q b_c2s ℓ_c2s rotPows ck diagPt packed

/-- Native two-half `LWE → CKKS` switching, sharing `InspiRING.preprocessPackResidues` and
`InspiRING.packResidues` across both `CKKS.coeffToSlotHalfResidues` halves. -/
@[expose] def lweToCKKSResidues (d q b_pk b_c2s ℓ_pk ℓ_c2s : ℕ)
    (kb : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagLo diagHi : List (List ℤ)) (cts : List (List ℕ × ℕ)) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let pre := InspiRING.preprocessPackResidues d q b_pk ℓ_pk (cts.map Prod.fst) kb
  let packed := InspiRING.packResidues d q pre (cts.map Prod.snd)
  (coeffToSlotHalfResidues d q b_c2s ℓ_c2s rotPows ck diagLo packed,
   coeffToSlotHalfResidues d q b_c2s ℓ_c2s rotPows ck diagHi packed)

/-- Native single-ciphertext LWE LUT evaluation deriving `n := bk.length`: applies
`TFHE.lweKeySwitchResidues`, `TFHE.lweModSwitchResidues` to `2 * d`, `TFHE.blindRotateResidues`
on test polynomial `tv`, and `TFHE.sampleExtractResidues`. -/
@[expose] def lweEvalLUTResidues (d q b_g b_ks ℓ_g ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_in := lweKeySwitchResidues d bk.length q b_ks ℓ_ks ksk ct
  let ct_ms := lweModSwitchResidues q (2 * d) ct_in
  let acc := blindRotateResidues d q b_g ℓ_g bk ct_ms.1 ct_ms.2 tv
  sampleExtractResidues d q acc

/-- Native end-to-end slotwise CKKS LUT evaluation: composes `ckksToLWEResidues`,
`List.map (lweEvalLUTResidues ...)`, and `lweToCKKSResidues`. -/
@[expose] def ckksEvalLUTResidues (d q b_s2c b_g b_ks b_pk b_c2s ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s : ℕ)
    (rotS2C : List (List (List ℕ × List ℕ))) (diagLoS2C diagHiS2C : List (List ℤ))
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ)
    (kb : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (rotC2S : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagLoC2S diagHiC2S : List (List ℤ))
    (ctLo ctHi : List ℕ × List ℕ) : (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let cts := ckksToLWEResidues d q b_s2c ℓ_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi
  let evaled := cts.map (lweEvalLUTResidues d q b_g b_ks ℓ_g ℓ_ks bk ksk tv)
  lweToCKKSResidues d q b_pk b_c2s ℓ_pk ℓ_c2s kb rotC2S ck diagLoC2S diagHiC2S evaled

/-! ### 2. Exact Semantic Equivalences -/

/-- `sampleExtractAtResidues` agrees with `SchemeSwitch.sampleExtractAt` on canonical residue
representations whenever `r.val + 1 < d → 0 < q` (at `r.val = d - 1`, in particular at `d = 1`, it
holds unconditionally including `q = 0`). -/
theorem sampleExtractAtResidues_eq_schemeSwitch {d q : ℕ} [NeZero d] (r : Fin d)
    (hr : r.val + 1 < d → 0 < q) (ct : Ciphertext d q) :
    sampleExtractAtResidues d q r.val (ctResidues ct) = lweCtResidues (sampleExtractAt r ct) := by
  rw [sampleExtractAtResidues_eq r hr ct]
  congr 1
  apply LWECiphertext.ext
  · funext j
    by_cases h0 : r.val = 0
    · simp only [sampleExtractAt, h0, ↓reduceIte, sampleExtract_mask, Cslib.rotMatrix,
        Matrix.of_apply]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj, show ¬ j.val ≤ 0 by omega]
    · simp only [sampleExtractAt, h0, ↓reduceIte, sampleExtract_mask, Ciphertext.mulConst,
        Negacyclic.coeffs_negacyclicMonomial_two_mul_sub_mul r.isLt.le, Cslib.rotMatrix,
        Matrix.of_apply]
      by_cases hj : j.val = 0
      · simp [hj, r.isLt]
      · simp only [hj]
        have hjlt := j.isLt
        have hrlt := r.isLt
        by_cases hle : j.val ≤ r.val
        · simp only [hle,
            show ¬ (d - j.val + r.val < d) by omega, ↓reduceDIte, neg_neg,
            show d - j.val + r.val - d = r.val - j.val by omega]
        · have hlt : d - j.val + r.val < d := by omega
          have heq : d + r.val - j.val = d - j.val + r.val := by omega
          simp only [hle, ↓reduceDIte]
          rw [dite_eq_left hlt]
          exact congrArg (fun x => -ct.mask.coeffs x) (Fin.ext heq)
  · by_cases h0 : r.val = 0
    · simp [sampleExtractAt, h0, sampleExtract_body, show (0 : Fin d) = r from Fin.ext h0.symm]
    · simp [sampleExtractAt, h0, sampleExtract_body, Ciphertext.mulConst,
        Negacyclic.coeffs_negacyclicMonomial_two_mul_sub_mul r.isLt.le, r.isLt]

/-- `ckksToLWEResidues` computes `List.ofFn fun r => lweCtResidues (ckksToLWE ... r)` for all
`m, q, b, ℓ` with `m ≠ 0 → 0 < q` (holding unconditionally at `m = 0`, including `q = 0`). -/
theorem ckksToLWEResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → 0 < q) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    ckksToLWEResidues (2 ^ m) q b ℓ
        (List.ofFn fun j => kskResidues (rotPow j))
        (List.ofFn fun j => List.ofFn (diagLo j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHi j).coeffs)
        (ctResidues ctLo) (ctResidues ctHi) =
      List.ofFn fun r : Fin (2 ^ m) =>
        lweCtResidues (ckksToLWE b rotPow diagLo diagHi ctLo ctHi r) := by
  have hq0 : m ≠ 0 → q ≠ 0 := fun hm => (hq hm).ne'
  rw [ckksToLWEResidues]
  dsimp only
  rw [slotToCoeffResidues_eq hq0 b rotPow diagLo diagHi ctLo ctHi]
  refine List.ext_getElem (by simp) fun r hr _ => ?_
  have hrd : r < 2 ^ m := by simpa using hr
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ckksToLWE]
  exact sampleExtractAtResidues_eq_schemeSwitch ⟨r, hrd⟩
    (fun hlt => hq fun hm => by
      subst hm
      omega) _

/-- `lweToCKKSHalfResidues` computes `ctResidues (lweToCKKSHalf ...)` for all
`m, q, b_pk, b_c2s, ℓ_pk, ℓ_c2s` with `m ≠ 0 → Odd q` (holding unconditionally at `m = 0`,
including `q = 0` and even `q`). -/
theorem lweToCKKSHalfResidues_eq {m q ℓ_pk ℓ_c2s : ℕ} (hodd : m ≠ 0 → Odd q)
    (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    lweToCKKSHalfResidues (2 ^ m) q b_pk b_c2s ℓ_pk ℓ_c2s
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rotPow j))
        (kskResidues ck)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) =
      ctResidues (lweToCKKSHalf b_pk b_c2s kb rotPow ck diagPt cts) := by
  by_cases hm : m = 0
  · subst hm
    have hdiag0 (ct : Ciphertext (2 ^ 0) q) : diagLinear b_c2s rotPow diagPt ct = 0 := by
      apply Ciphertext.ext
      · simp [diagLinear]
      · simp [diagLinear]
    rw [lweToCKKSHalfResidues, lweToCKKSHalf]
    dsimp only
    rw [coeffToSlotHalfResidues, ite_eq_left (by decide), coeffToSlotHalf]
    dsimp only
    rw [hdiag0]
    simp [conjugate, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      ctResidues, polyResidues]
  · have hq : 0 < q := by
      rcases hodd hm with ⟨k, rfl⟩
      omega
    have hfst : (List.ofFn fun r => lweCtResidues (cts r)).map Prod.fst =
        polyVecResidues (fun r => (cts r).mask) := by
      simp [polyVecResidues, lweCtResidues, List.map_ofFn, Function.comp_def]
    have hsnd : (List.ofFn fun r => lweCtResidues (cts r)).map Prod.snd =
        polyResidues (fun r => (cts r).body) := by
      simp [polyResidues, lweCtResidues, List.map_ofFn, Function.comp_def]
    rw [lweToCKKSHalfResidues, lweToCKKSHalf]
    dsimp only
    rw [hfst, hsnd,
      InspiRING.preprocessPackResidues_eq hq hodd b_pk (fun r => (cts r).mask) kb,
      InspiRING.packResidues_eq (fun _ => hq) _ (fun r => (cts r).body),
      coeffToSlotHalfResidues_eq (fun _ => hq.ne') b_c2s rotPow ck diagPt]

/-- `lweToCKKSResidues` computes `(ctResidues out.1, ctResidues out.2)` for `out := lweToCKKS ...`
for all `m, q, b_pk, b_c2s, ℓ_pk, ℓ_c2s` with `m ≠ 0 → Odd q` (holding unconditionally at `m = 0`,
including `q = 0` and even `q`). -/
theorem lweToCKKSResidues_eq {m q ℓ_pk ℓ_c2s : ℕ} (hodd : m ≠ 0 → Odd q)
    (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    let out := lweToCKKS b_pk b_c2s kb rotPow ck diagLo diagHi cts
    lweToCKKSResidues (2 ^ m) q b_pk b_c2s ℓ_pk ℓ_c2s
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rotPow j))
        (kskResidues ck)
        (List.ofFn fun j => List.ofFn (diagLo j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHi j).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) =
      (ctResidues out.1, ctResidues out.2) :=
  Prod.ext
    (lweToCKKSHalfResidues_eq hodd b_pk b_c2s kb rotPow ck diagLo cts)
    (lweToCKKSHalfResidues_eq hodd b_pk b_c2s kb rotPow ck diagHi cts)

/-- `lweEvalLUTResidues` computes `lweCtResidues (lweEvalLUT ...)` for all `d, q, b_g, b_ks, ℓ_g,
ℓ_ks, n` with `[NeZero d]` and `0 < q`. -/
theorem lweEvalLUTResidues_eq {d q ℓ_g ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_g) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext d q) :
    lweEvalLUTResidues d q b_g b_ks ℓ_g ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (lweEvalLUT b_g b_ks bk ksk f ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlen : (bkResidues bk).length = n := by simp [bkResidues]
  rw [lweEvalLUTResidues, lweEvalLUT]
  dsimp only
  rw [hlen, lweKeySwitchResidues_eq b_ks ksk ct, lweModSwitchResidues_eq, lweCtResidues,
    blindRotateResidues_eq b_g bk _ _ (testPoly f), sampleExtractResidues_eq]

/-- `ckksEvalLUTResidues` computes `(ctResidues out.1, ctResidues out.2)` for
`out := ckksEvalLUT ...` for all `m, q, ...` with `m ≠ 0 → Odd q` (holding unconditionally at
`m = 0`, including `q = 0` and even `q`). -/
theorem ckksEvalLUTResidues_eq {m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n : ℕ} (hodd : m ≠ 0 → Odd q)
    (b_s2c b_g b_ks b_pk b_c2s : ℕ)
    (rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_s2c)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    let out := ckksEvalLUT b_s2c b_g b_ks b_pk b_c2s rotS2C diagLoS2C diagHiS2C bk ksk f kb
      rotC2S ck diagLoC2S diagHiC2S ctLo ctHi
    ckksEvalLUTResidues (2 ^ m) q b_s2c b_g b_ks b_pk b_c2s ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s
        (List.ofFn fun j => kskResidues (rotS2C j))
        (List.ofFn fun j => List.ofFn (diagLoS2C j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHiS2C j).coeffs)
        (bkResidues bk) (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs)
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rotC2S j))
        (kskResidues ck)
        (List.ofFn fun j => List.ofFn (diagLoC2S j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHiC2S j).coeffs)
        (ctResidues ctLo) (ctResidues ctHi) =
      (ctResidues out.1, ctResidues out.2) := by
  by_cases hm : m = 0
  · subst hm
    simp [ckksEvalLUTResidues, lweToCKKSResidues, coeffToSlotHalfResidues,
      ckksEvalLUT, lweToCKKS, coeffToSlotHalf, diagLinear, conjugate, automorphKeySwitch,
      keySwitch, keySwitchWith, Ciphertext.mapAut, ctResidues, polyResidues]
  · have hq : 0 < q := by
      rcases hodd hm with ⟨k, rfl⟩
      omega
    rw [ckksEvalLUTResidues, ckksEvalLUT]
    dsimp only
    rw [ckksToLWEResidues_eq (fun _ => hq) b_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi,
      List.map_ofFn]
    have hmap : (List.ofFn fun r : Fin (2 ^ m) =>
        lweEvalLUTResidues (2 ^ m) q b_g b_ks ℓ_g ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
          (polyResidues (testPoly f).coeffs)
          (lweCtResidues (ckksToLWE b_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi r))) =
        List.ofFn fun r : Fin (2 ^ m) =>
          lweCtResidues (lweEvalLUT b_g b_ks bk ksk f
            (ckksToLWE b_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi r)) :=
      congrArg List.ofFn <| funext fun r => lweEvalLUTResidues_eq hq b_g b_ks bk ksk f _
    simpa only [Function.comp_def] using (congrArg
      (lweToCKKSResidues (2 ^ m) q b_pk b_c2s ℓ_pk ℓ_c2s
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rotC2S j)) (kskResidues ck)
        (List.ofFn fun j => List.ofFn (diagLoC2S j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHiC2S j).coeffs)) hmap).trans
      (lweToCKKSResidues_eq hodd b_pk b_c2s kb rotC2S ck diagLoC2S diagHiC2S _)

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksToLWEResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, keys, diagonals, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_ckksToLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {diagLo diagHi : α → List (List ℤ)} {ctLo ctHi : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiagLo : ComputableInPolyTime diagLo enc encIntTable)
    (hdiagHi : ComputableInPolyTime diagHi enc encIntTable)
    (hctLo : ComputableInPolyTime ctLo enc encCtResidues)
    (hctHi : ComputableInPolyTime ctHi enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksToLWEResidues (d x) (q x) (b x) (ℓ x) (rotPows x)
        (diagLo x) (diagHi x) (ctLo x) (ctHi x))
      enc (encList encLWECtResidues) := by
  unfold ckksToLWEResidues
  realize_ppt

/-- `lweToCKKSHalfResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_pk`, `b_c2s`, `ℓ_pk`, `ℓ_c2s`, keys, diagonals, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_lweToCKKSHalfResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_pk b_c2s ℓ_pk ℓ_c2s : α → ℕ}
    {kb : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {rotPows : α → List (List (List ℕ × List ℕ))} {ck : α → List (List ℕ × List ℕ)}
    {diagPt : α → List (List ℤ)} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_pk : ComputableInPolyTime b_pk enc encNat)
    (hb_c2s : ComputableInPolyTime b_c2s enc encNat)
    (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hℓ_c2s : ComputableInPolyTime ℓ_c2s enc encNat)
    (hkb : ComputableInPolyTime kb enc (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues))
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hdiag : ComputableInPolyTime diagPt enc encIntTable)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweToCKKSHalfResidues (d x) (q x) (b_pk x) (b_c2s x) (ℓ_pk x) (ℓ_c2s x)
        (kb x) (rotPows x) (ck x) (diagPt x) (cts x))
      enc encCtResidues := by
  unfold lweToCKKSHalfResidues
  realize_ppt

/-- `lweToCKKSResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_pk`, `b_c2s`, `ℓ_pk`, `ℓ_c2s`, keys, diagonals, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_lweToCKKSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_pk b_c2s ℓ_pk ℓ_c2s : α → ℕ}
    {kb : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {rotPows : α → List (List (List ℕ × List ℕ))} {ck : α → List (List ℕ × List ℕ)}
    {diagLo diagHi : α → List (List ℤ)} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_pk : ComputableInPolyTime b_pk enc encNat)
    (hb_c2s : ComputableInPolyTime b_c2s enc encNat)
    (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hℓ_c2s : ComputableInPolyTime ℓ_c2s enc encNat)
    (hkb : ComputableInPolyTime kb enc (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues))
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hdiagLo : ComputableInPolyTime diagLo enc encIntTable)
    (hdiagHi : ComputableInPolyTime diagHi enc encIntTable)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweToCKKSResidues (d x) (q x) (b_pk x) (b_c2s x) (ℓ_pk x) (ℓ_c2s x)
        (kb x) (rotPows x) (ck x) (diagLo x) (diagHi x) (cts x))
      enc (encProd encCtResidues encCtResidues) := by
  unfold lweToCKKSResidues
  realize_ppt

/-- `lweEvalLUTResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ_g`, `ℓ_ks`, keys, test polynomial, and ciphertext (`n := bk.length`). -/
@[fun_prop]
theorem computableInPolyTime_lweEvalLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ_g ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => lweEvalLUTResidues (d x) (q x) (b_g x) (b_ks x) (ℓ_g x) (ℓ_ks x)
        (bk x) (ksk x) (tv x) (ct x))
      enc encLWECtResidues := by
  unfold lweEvalLUTResidues
  realize_ppt

/-- `ckksEvalLUTResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
all gadget parameters, keys, diagonals, test polynomial, and ciphertexts (`n := bk.length`). -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_s2c b_g b_ks b_pk b_c2s ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s : α → ℕ}
    {rotS2C : α → List (List (List ℕ × List ℕ))}
    {diagLoS2C diagHiS2C : α → List (List ℤ)}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {kb : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {rotC2S : α → List (List (List ℕ × List ℕ))} {ck : α → List (List ℕ × List ℕ)}
    {diagLoC2S diagHiC2S : α → List (List ℤ)} {ctLo ctHi : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_s2c : ComputableInPolyTime b_s2c enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pk : ComputableInPolyTime b_pk enc encNat)
    (hb_c2s : ComputableInPolyTime b_c2s enc encNat)
    (hℓ_s2c : ComputableInPolyTime ℓ_s2c enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hℓ_c2s : ComputableInPolyTime ℓ_c2s enc encNat)
    (hrotS2C : ComputableInPolyTime rotS2C enc (encList encKeySwitchKeyResidues))
    (hdiagLoS2C : ComputableInPolyTime diagLoS2C enc encIntTable)
    (hdiagHiS2C : ComputableInPolyTime diagHiS2C enc encIntTable)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hkb : ComputableInPolyTime kb enc (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues))
    (hrotC2S : ComputableInPolyTime rotC2S enc (encList encKeySwitchKeyResidues))
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hdiagLoC2S : ComputableInPolyTime diagLoC2S enc encIntTable)
    (hdiagHiC2S : ComputableInPolyTime diagHiC2S enc encIntTable)
    (hctLo : ComputableInPolyTime ctLo enc encCtResidues)
    (hctHi : ComputableInPolyTime ctHi enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksEvalLUTResidues (d x) (q x) (b_s2c x) (b_g x) (b_ks x) (b_pk x) (b_c2s x)
        (ℓ_s2c x) (ℓ_g x) (ℓ_ks x) (ℓ_pk x) (ℓ_c2s x) (rotS2C x) (diagLoS2C x) (diagHiS2C x)
        (bk x) (ksk x) (tv x) (kb x) (rotC2S x) (ck x) (diagLoC2S x) (diagHiC2S x)
        (ctLo x) (ctHi x))
      enc (encProd encCtResidues encCtResidues) := by
  unfold ckksEvalLUTResidues
  realize_ppt

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- Active non-degenerate `m = 1` (`d = 2`, `n = 1`, `q = 17`, `b = 3`, `ℓ = 2`, nonzero keys,
-- diagonals, LUT, and ciphertexts) pinning exact outputs for all five operations.
private example :
    let p (a b : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![a, b]
    let pz (a b : ℤ) : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![a, b]
    let ksk0 : KeySwitchKey 2 17 2 := ⟨![⟨p 1 2, p 3 4⟩, ⟨p 5 6, p 7 8⟩]⟩
    let ksk1 : KeySwitchKey 2 17 2 := ⟨![⟨p 2 1, p 4 3⟩, ⟨p 6 5, p 8 7⟩]⟩
    let rotPow : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 17 2 := ![ksk0]
    let kb : InspiRING.KeyBundle (2 ^ 1) 17 2 := ⟨ksk0, ksk1⟩
    let diagLo : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![pz 2 (-1)]
    let diagHi : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![pz 1 3]
    let ctLo : Ciphertext (2 ^ 1) 17 := ⟨p 3 5, p 2 7⟩
    let ctHi : Ciphertext (2 ^ 1) 17 := ⟨p 1 4, p 6 9⟩
    let lwe0 : LWECiphertext 2 17 := ⟨![4, 9], 11⟩
    let lwe1 : LWECiphertext 2 17 := ⟨![2, 13], 5⟩
    let lwe2 : LWECiphertext 2 17 := ⟨![1, 9], 11⟩
    let cts : Fin (2 ^ 1) → LWECiphertext (2 ^ 1) 17 := ![lwe0, lwe1]
    let bk : Fin 1 → RGSWCiphertext 2 17 2 := ![⟨ksk0.entries, ksk1.entries⟩]
    let lksk : LWEKeySwitchKey 2 1 17 2 := ⟨![![⟨![1], 2⟩, ⟨![3], 4⟩], ![⟨![5], 6⟩, ⟨![7], 8⟩]]⟩
    let f : ZMod (2 * 2) → ZMod 17 := ![3, 6, 14, 11]
    let tv := polyResidues (testPoly f).coeffs
    let rotR := List.ofFn fun j => kskResidues (rotPow j)
    let dLoR := List.ofFn fun j => List.ofFn (diagLo j).coeffs
    let dHiR := List.ofFn fun j => List.ofFn (diagHi j).coeffs
    ckksToLWEResidues 2 17 3 2 rotR dLoR dHiR (ctResidues ctLo) (ctResidues ctHi) =
        [([11, 14], 12), ([3, 11], 14)] ∧
      lweToCKKSHalfResidues 2 17 3 3 2 2 (InspiRING.keyBundleResidues kb) rotR (kskResidues ksk1)
        dLoR (List.ofFn fun r => lweCtResidues (cts r)) = ([1, 10], [4, 6]) ∧
      lweToCKKSResidues 2 17 3 3 2 2 (InspiRING.keyBundleResidues kb) rotR (kskResidues ksk1)
        dLoR dHiR (List.ofFn fun r => lweCtResidues (cts r)) =
        (([1, 10], [4, 6]), ([16, 13], [8, 13])) ∧
      lweEvalLUTResidues 2 17 3 3 2 2 (bkResidues bk) (lweKSKResidues lksk) tv
        (lweCtResidues lwe2) = ([1, 8], 16) ∧
      ckksEvalLUTResidues 2 17 3 3 3 3 3 2 2 2 2 2 rotR dLoR dHiR
        (bkResidues bk) (lweKSKResidues lksk) tv (InspiRING.keyBundleResidues kb)
        rotR (kskResidues ksk1) dLoR dHiR (ctResidues ctLo) (ctResidues ctHi) =
        (([7, 15], [4, 2]), ([5, 1], [3, 9])) := by
  decide +kernel

-- Boundary agreements (`m = 0, q = 0`, `m = 0, q = 2`, `m = 1, q = 1`).
private example :
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let d0 : Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun _ => 0
    let ck0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let kb0 : InspiRING.KeyBundle (2 ^ 0) 0 0 := ⟨ck0, ck0⟩
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, 0⟩
    let lwe0 : Fin (2 ^ 0) → LWECiphertext (2 ^ 0) 0 := fun _ => ⟨![0], 0⟩
    let rot2 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 2 0 := fun _ => ⟨Fin.elim0⟩
    let ck2 : KeySwitchKey (2 ^ 0) 2 0 := ⟨Fin.elim0⟩
    let kb2 : InspiRING.KeyBundle (2 ^ 0) 2 0 := ⟨ck2, ck2⟩
    let bk2 : Fin 0 → RGSWCiphertext (2 ^ 0) 2 0 := Fin.elim0
    let lk2 : LWEKeySwitchKey (2 ^ 0) 0 2 0 := ⟨fun _ => Fin.elim0⟩
    let ct2 : Ciphertext (2 ^ 0) 2 := ⟨0, 0⟩
    let lwe2 : Fin (2 ^ 0) → LWECiphertext (2 ^ 0) 2 := fun _ => ⟨![1], 1⟩
    let bk1 : Fin 0 → RGSWCiphertext 2 1 0 := Fin.elim0
    let lk1 : LWEKeySwitchKey 2 0 1 0 := ⟨fun _ => Fin.elim0⟩
    let ct1 : LWECiphertext 2 1 := ⟨![0, 0], 0⟩
    ckksToLWEResidues 1 0 0 0 [] [] [] (ctResidues ct0) (ctResidues ct0) =
        List.ofFn (fun r => lweCtResidues (ckksToLWE 0 rot0 d0 d0 ct0 ct0 r)) ∧
      lweToCKKSHalfResidues 1 0 0 0 0 0 (InspiRING.keyBundleResidues kb0) [] (kskResidues ck0)
          [] (List.ofFn fun r => lweCtResidues (lwe0 r)) =
        ctResidues (lweToCKKSHalf 0 0 kb0 rot0 ck0 d0 lwe0) ∧
      lweToCKKSResidues 1 0 0 0 0 0 (InspiRING.keyBundleResidues kb0) [] (kskResidues ck0)
          [] [] (List.ofFn fun r => lweCtResidues (lwe0 r)) =
        (ctResidues (lweToCKKS 0 0 kb0 rot0 ck0 d0 d0 lwe0).1,
         ctResidues (lweToCKKS 0 0 kb0 rot0 ck0 d0 d0 lwe0).2) ∧
      lweToCKKSHalfResidues 1 2 0 0 0 0 (InspiRING.keyBundleResidues kb2) [] (kskResidues ck2)
          [] (List.ofFn fun r => lweCtResidues (lwe2 r)) =
        ctResidues (lweToCKKSHalf 0 0 kb2 rot2 ck2 d0 lwe2) ∧
      ckksEvalLUTResidues 1 2 0 0 0 0 0 0 0 0 0 0 [] [] [] (bkResidues bk2) (lweKSKResidues lk2)
          (polyResidues (testPoly (d := 2 ^ 0) (fun _ => (1 : ZMod 2))).coeffs)
          (InspiRING.keyBundleResidues kb2) [] (kskResidues ck2) [] []
          (ctResidues ct2) (ctResidues ct2) =
        (ctResidues (ckksEvalLUT 0 0 0 0 0 rot2 d0 d0 bk2 lk2 (fun _ => (1 : ZMod 2)) kb2
            rot2 ck2 d0 d0 ct2 ct2).1,
         ctResidues (ckksEvalLUT 0 0 0 0 0 rot2 d0 d0 bk2 lk2 (fun _ => (1 : ZMod 2)) kb2
            rot2 ck2 d0 d0 ct2 ct2).2) ∧
      lweEvalLUTResidues 2 1 0 0 0 0 (bkResidues bk1) (lweKSKResidues lk1)
          (polyResidues (testPoly (d := 2) (fun _ => (0 : ZMod 1))).coeffs) (lweCtResidues ct1) =
        lweCtResidues (lweEvalLUT 0 0 bk1 lk1 (fun _ => (0 : ZMod 1)) ct1) := by
  exact ⟨ckksToLWEResidues_eq (fun h => absurd rfl h) 0 _ _ _ _ _,
    lweToCKKSHalfResidues_eq (fun h => absurd rfl h) 0 0 _ _ _ _ _,
    lweToCKKSResidues_eq (fun h => absurd rfl h) 0 0 _ _ _ _ _ _,
    lweToCKKSHalfResidues_eq (fun h => absurd rfl h) 0 0 _ _ _ _ _,
    ckksEvalLUTResidues_eq (fun h => absurd rfl h) 0 0 0 0 0 _ _ _ _ _ _ _ _ _ _ _ _ _,
    lweEvalLUTResidues_eq (by decide) 0 0 _ _ _ _⟩

-- Concrete `≠` guard separations: `q = 0` for `lweEvalLUTResidues_eq`, `ckksToLWEResidues_eq`,
-- `ckksEvalLUTResidues_eq`, and `m = 1, q = 2` / `m = 2, q = 4` for `Odd q`.
private example :
    let bk0 : Fin 0 → RGSWCiphertext 1 0 0 := Fin.elim0
    let lk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : LWECiphertext 1 0 := ⟨![0], 0⟩
    let f0 : ZMod (2 * 1) → ZMod 0 := fun _ => 1
    lweEvalLUTResidues 1 0 0 0 0 0 (bkResidues bk0) (lweKSKResidues lk0)
        (polyResidues (testPoly f0).coeffs) (lweCtResidues ct0) ≠
      lweCtResidues (lweEvalLUT 0 0 bk0 lk0 f0 ct0) := by
  intro bk0 lk0 ct0 f0 h
  have h2 := congrArg Prod.snd h
  dsimp only [lweEvalLUTResidues, sampleExtractResidues, sampleExtractAtResidues,
    blindRotateResidues, blindRotateAccResidues, blindRotateAccWithResidues,
    lweEvalLUT, lweCtResidues] at h2
  rw [blindRotate_eq, lweModSwitch_body, sampleExtract_body] at h2
  simp only [Fin.foldl_zero, Ciphertext.mulConst, Negacyclic.negacyclicMonomial_eq_pow,
    lweKeySwitch_body, Fin.sum_univ_zero, ZMod.modulusSwitch, ct0, lk0,
    CharP.cast_eq_zero, div_zero, zero_mul, round_zero, Int.cast_zero, ZMod.val_zero,
    Nat.sub_zero, Nat.mul_one] at h2
  have hpow : (Negacyclic.negacyclicX (R := ZMod 0) (d := 1)) ^ 2 = 1 :=
    Negacyclic.negacyclicX_pow_two_mul_d
  rw [hpow, one_mul] at h2
  simp [coeffs_testPoly, f0] at h2

private example :
    let rot : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 0 0 := fun _ => ⟨Fin.elim0⟩
    let d1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![Negacyclic.ofCoeffs ![1, 0]]
    let ctP : Ciphertext (2 ^ 1) 0 := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
    ∃ ctHi : Ciphertext (2 ^ 1) 0,
      ckksToLWEResidues 2 0 0 0 (List.ofFn fun j => kskResidues (rot j))
          (List.ofFn fun j => List.ofFn (d1 j).coeffs)
          (List.ofFn fun j => List.ofFn (d1 j).coeffs)
          (ctResidues ctP) (ctResidues ctHi) ≠
        List.ofFn fun r => lweCtResidues (ckksToLWE 0 rot d1 d1 ctP ctHi r) := by
  intro rot d1 ctP
  let ctM : Ciphertext (2 ^ 1) 0 := ⟨0, Negacyclic.ofCoeffs ![-1, 0]⟩
  by_contra h
  push Not at h
  have heq : ctResidues ctM = ctResidues ctP := by decide +kernel
  have hsep : (List.ofFn fun r => lweCtResidues (ckksToLWE 0 rot d1 d1 ctP ctP r)) ≠
      (List.ofFn fun r => lweCtResidues (ckksToLWE 0 rot d1 d1 ctP ctM r)) := by
    intro hc
    have hb := congrArg (fun l => (l.getD 0 ([], 0)).2) hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 2 ^ 1 by decide,
      ↓reduceDIte, Option.getD_some, ckksToLWE, lweCtResidues, sampleExtractAt,
      ↓reduceIte, sampleExtract_body, slotToCoeff, diagLinear, sparseDiagLinear_body,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      Ciphertext.body_add, Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Pi.add_apply] at hb
    norm_num [ctP, ctM, rot, d1] at hb
    change (2 : ℤ).natAbs = (0 : ℤ).natAbs at hb
    omega
  exact hsep ((h ctP).symm.trans ((congrArg _ heq.symm).trans (h ctM)))

private example :
    let rot : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 0 0 := fun _ => ⟨Fin.elim0⟩
    let ck : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let kb : InspiRING.KeyBundle (2 ^ 1) 0 0 := ⟨ck, ck⟩
    let d1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![Negacyclic.ofCoeffs ![1, 0]]
    let bk : Fin 0 → RGSWCiphertext (2 ^ 1) 0 0 := Fin.elim0
    let lk : LWEKeySwitchKey (2 ^ 1) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let f : ZMod (2 * 2 ^ 1) → ZMod 0 := fun _ => 1
    let ct0 : Ciphertext (2 ^ 1) 0 := ⟨0, 0⟩
    let out := ckksEvalLUT 0 0 0 0 0 rot d1 d1 bk lk f kb rot ck d1 d1 ct0 ct0
    ckksEvalLUTResidues 2 0 0 0 0 0 0 0 0 0 0 0
        (List.ofFn fun j => kskResidues (rot j))
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (bkResidues bk) (lweKSKResidues lk) (polyResidues (testPoly f).coeffs)
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (ctResidues ct0) (ctResidues ct0) ≠
      (ctResidues out.1, ctResidues out.2) := by
  intro rot ck kb d1 bk lk f ct0 out h
  have hL : (ckksEvalLUTResidues 2 0 0 0 0 0 0 0 0 0 0 0
      (List.ofFn fun j => kskResidues (rot j))
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (bkResidues bk) (lweKSKResidues lk) (polyResidues (testPoly f).coeffs)
      (InspiRING.keyBundleResidues kb)
      (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (ctResidues ct0) (ctResidues ct0)).1.2.getD 0 0 = 0 := by
    simp [ckksEvalLUTResidues, lweToCKKSResidues, ckksToLWEResidues, slotToCoeffResidues,
      sampleExtractAtResidues, lweEvalLUTResidues, sampleExtractResidues, blindRotateResidues,
      blindRotateAccResidues, blindRotateAccWithResidues, InspiRING.preprocessPackResidues,
      InspiRING.packResidues, coeffToSlotHalfResidues, ckksDiagLinearResidues,
      ckksSparseDiagLinearResidues, conjugateResidues, automorphKeySwitchResidues,
      keySwitchWithResidues, ctAddResidues, addResidues, padResidues, subResidues,
      negacyclicInnerResidues, ctMulConstResidues, keySwitchResidues, galoisAutomorphResidues,
      negacyclicMulResidues, mulZJet, ForMathlib.Polynomial.CoeffList.mulJet,
      ForMathlib.Polynomial.CoeffList.cauchyCoeff, List.range_succ,
      show powMod 4 5 0 = 1 by decide, rot, ck, d1]
  have hR : (ctResidues out.1).2.getD 0 0 = 2 := by
    simp only [out, ckksEvalLUT, lweToCKKS, coeffToSlotHalf, diagLinear, sparseDiagLinear_body,
      InspiRING.pack, InspiRING.preprocessPack, conjugate, automorphKeySwitch, keySwitch,
      keySwitchWith, Ciphertext.mapAut, Ciphertext.body_add, lweEvalLUT, sampleExtract_body,
      blindRotate_eq, lweModSwitch_body, ZMod.modulusSwitch, ctResidues, polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 2 ^ 1 by decide, ↓reduceDIte,
      Option.getD_some, Negacyclic.coeffs_add, Negacyclic.coeffs_sum,
      Pi.add_apply, Negacyclic.negacyclicMonomial_eq_pow, castPoly]
    norm_num [rot, ck, kb, d1, bk, lk, f, ct0, Negacyclic.negacyclicX_pow_two_mul_d]
    rfl
  have h0 := congrArg (fun x => x.1.2.getD 0 0) h
  rw [hL, hR] at h0
  omega

private example :
    let kz : KeySwitchKey (2 ^ 1) 2 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩]⟩
    let r0 : KeySwitchKey (2 ^ 1) 2 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 0]⟩]⟩
    let ck : KeySwitchKey (2 ^ 1) 2 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩]⟩
    let kb : InspiRING.KeyBundle (2 ^ 1) 2 1 := ⟨kz, kz⟩
    let rot : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 2 1 := ![r0]
    let d1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![Negacyclic.ofCoeffs ![1, 0]]
    let cts : Fin (2 ^ 1) → LWECiphertext (2 ^ 1) 2 := ![⟨![1, 0], 0⟩, ⟨![0, 0], 0⟩]
    let out := lweToCKKS 1 1 kb rot ck d1 d1 cts
    lweToCKKSHalfResidues 2 2 1 1 1 1 (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) ≠
      ctResidues (lweToCKKSHalf 1 1 kb rot ck d1 cts) ∧
    lweToCKKSResidues 2 2 1 1 1 1 (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) ≠
      (ctResidues out.1, ctResidues out.2) := by
  intro kz r0 ck kb rot d1 cts out
  have hmod2 : Turing.MultiTapeTM.BinaryGcd.modInv 2 2 = 1 := by
    unfold Turing.MultiTapeTM.BinaryGcd.modInv
    decide
  have hinv2 : (2 : ZMod 2)⁻¹ = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, ZMod.inv_zero]
  have hsep : lweToCKKSHalfResidues 2 2 1 1 1 1 (InspiRING.keyBundleResidues kb)
      (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (List.ofFn fun r => lweCtResidues (cts r)) ≠
      ctResidues (lweToCKKSHalf 1 1 kb rot ck d1 cts) := by
    intro h
    have hL : (lweToCKKSHalfResidues 2 2 1 1 1 1 (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rot j)) (kskResidues ck)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r))).1.getD 0 0 = 1 := by
      rw [lweToCKKSHalfResidues, InspiRING.preprocessPackResidues]
      dsimp only
      rw [hmod2]
      decide +kernel
    have hR : (ctResidues (lweToCKKSHalf 1 1 kb rot ck d1 cts)).1.getD 0 0 = 0 := by
      have hz2 : Negacyclic.ofCoeffs (![0, 0] : Fin 2 → ZMod 2) = 0 := by
        ext i
        fin_cases i
        · rfl
        · rfl
      have hpre : InspiRING.preprocessPack 1 (fun r => (cts r).mask) kb = 0 := by
        apply Ciphertext.ext
        · simp [InspiRING.preprocessPack, hinv2, InspiRING.traceChain2KSK,
            InspiRING.fiveChainSteps, Ciphertext.mulConst, automorphKeySwitch, keySwitch,
            keySwitchWith, kb, kz, hz2]
        · simp [InspiRING.preprocessPack, hinv2, InspiRING.traceChain2KSK,
            InspiRING.fiveChainSteps, Ciphertext.mulConst, automorphKeySwitch, keySwitch,
            keySwitchWith, Ciphertext.mapAut, map_zero, kb, kz, hz2]
      have hmask : (lweToCKKSHalf 1 1 kb rot ck d1 cts).mask = 0 := by
        rw [lweToCKKSHalf]
        dsimp only
        rw [hpre]
        simp [InspiRING.pack, coeffToSlotHalf, diagLinear, sparseDiagLinear_mask, conjugate,
          automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
          map_zero, ck, d1]
      simp [ctResidues, hmask, polyResidues]
    have h0 := congrArg (fun x => x.1.getD 0 0) h
    rw [hL, hR] at h0
    omega
  exact ⟨hsep, fun h => hsep (congrArg Prod.fst h)⟩

private example :
    let p4 (a b c d : ℕ) : Negacyclic (ZMod 4) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let k0 : KeySwitchKey (2 ^ 2) 4 1 := ⟨![⟨p4 1 0 0 0, 0⟩]⟩
    let kz : KeySwitchKey (2 ^ 2) 4 1 := ⟨![⟨0, 0⟩]⟩
    let rot : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 4 1 := ![k0, kz]
    let kb : InspiRING.KeyBundle (2 ^ 2) 4 1 := ⟨kz, kz⟩
    let d1 : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0]
    let bk : Fin 1 → RGSWCiphertext (2 ^ 2) 4 1 := ![⟨k0.entries, k0.entries⟩]
    let lk : LWEKeySwitchKey (2 ^ 2) 1 4 1 :=
      ⟨![![⟨![1], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩]]⟩
    let f : ZMod (2 * 2 ^ 2) → ZMod 4 := ![1, 0, 0, 0, 3, 0, 0, 0]
    let ctLo : Ciphertext (2 ^ 2) 4 := ⟨p4 1 0 0 0, 0⟩
    let ctHi : Ciphertext (2 ^ 2) 4 := ⟨0, 0⟩
    let out := ckksEvalLUT 2 2 2 2 2 rot d1 d1 bk lk f kb rot k0 d1 d1 ctLo ctHi
    ckksEvalLUTResidues 4 4 2 2 2 2 2 1 1 1 1 1
        (List.ofFn fun j => kskResidues (rot j))
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (bkResidues bk) (lweKSKResidues lk) (polyResidues (testPoly f).coeffs)
        (InspiRING.keyBundleResidues kb)
        (List.ofFn fun j => kskResidues (rot j)) (kskResidues k0)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (List.ofFn fun j => List.ofFn (d1 j).coeffs)
        (ctResidues ctLo) (ctResidues ctHi) ≠
      (ctResidues out.1, ctResidues out.2) := by
  intro p4 k0 kz rot kb d1 bk lk f ctLo ctHi out h
  have hmod4 : Turing.MultiTapeTM.BinaryGcd.modInv 4 4 = 1 := by
    unfold Turing.MultiTapeTM.BinaryGcd.modInv
    decide
  have hinv4 : (2 ^ 2 : ZMod 4)⁻¹ = 0 := by
    rw [show (2 ^ 2 : ZMod 4) = 0 by decide, ZMod.inv_zero]
  have hL : (ckksEvalLUTResidues 4 4 2 2 2 2 2 1 1 1 1 1
      (List.ofFn fun j => kskResidues (rot j))
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (bkResidues bk) (lweKSKResidues lk) (polyResidues (testPoly f).coeffs)
      (InspiRING.keyBundleResidues kb)
      (List.ofFn fun j => kskResidues (rot j)) (kskResidues k0)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (List.ofFn fun j => List.ofFn (d1 j).coeffs)
      (ctResidues ctLo) (ctResidues ctHi)).1.1.getD 2 0 = 2 := by
    rw [ckksEvalLUTResidues, lweToCKKSResidues, InspiRING.preprocessPackResidues]
    dsimp only
    rw [hmod4]
    decide +kernel
  have hR : (ctResidues out.1).1.getD 2 0 = 0 := by
    have hpre : InspiRING.preprocessPack 2
        (fun r => (lweEvalLUT 2 2 bk lk f (ckksToLWE 2 rot d1 d1 ctLo ctHi r)).mask) kb = 0 := by
      apply Ciphertext.ext
      · simp [InspiRING.preprocessPack, hinv4, InspiRING.traceChain2KSK,
          InspiRING.fiveChainSteps, Ciphertext.mulConst, automorphKeySwitch, keySwitch,
          keySwitchWith, Ciphertext.mapAut, map_zero, kb, kz]
      · simp [InspiRING.preprocessPack, hinv4, InspiRING.traceChain2KSK,
          InspiRING.fiveChainSteps, Ciphertext.mulConst, automorphKeySwitch, keySwitch,
          keySwitchWith, Ciphertext.mapAut, map_zero, kb, kz]
    have hmask : out.1.mask = 0 := by
      rw [show out.1 = (ckksEvalLUT 2 2 2 2 2 rot d1 d1 bk lk f kb rot k0 d1 d1 ctLo ctHi).1
        from rfl, ckksEvalLUT, lweToCKKS]
      dsimp only
      rw [hpre]
      simp [InspiRING.pack, coeffToSlotHalf, diagLinear, sparseDiagLinear_mask, conjugate,
        automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
        map_zero, rot, k0, kz, d1]
    simp [ctResidues, hmask, polyResidues]
  have h0 := congrArg (fun x => x.1.1.getD 2 0) h
  rw [hL, hR] at h0
  omega

-- Concrete `≠` separation backing `r.val + 1 < 2 ^ m → 0 < q` in
-- `sampleExtractAtResidues_eq_schemeSwitch` (`m = 1, r = 0, q = 0`).
private example :
    let ct : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![0, 1], 0⟩
    sampleExtractAtResidues 2 0 0 (ctResidues ct) ≠ lweCtResidues (sampleExtractAt 0 ct) := by
  intro ct h
  have h1 := congrArg (fun x => x.1.getD 1 0) h
  have hL : (sampleExtractAtResidues 2 0 0 (ctResidues ct)).1.getD 1 0 = 0 := by decide +kernel
  have hR : (lweCtResidues (sampleExtractAt 0 ct)).1.getD 1 0 = 1 := by
    simp [lweCtResidues, polyResidues, sampleExtractAt, sampleExtract_mask, ct]
  rw [hL, hR] at h1
  omega

end Cslib.Crypto.RLWE.SchemeSwitch
