/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homomorphic Oblivious Encrypted-Index Array Read, Write, and Programs for TFHE

Constructs oblivious encrypted-index array read, encrypted-index array write, and arbitrary-length
read/write/copy memory programs over `2 ^ k`-entry `Vector (Ciphertext d q) (2 ^ k)` arrays in
TFHE, composing `TFHE.extractBits`
(`CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecision.lean`), `TFHE.circuitBootstrap`
(`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrap.lean`), `RLWE.cmuxTree`
(`CslibFrontier/Crypto/Computational/RLWE/CMuxTree.lean`), and `RLWE.rgswCMux`
(`CslibFrontier/Crypto/Computational/RLWE/RGSW.lean`). Background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiGamaGeorgievaIzabachene2017], and
[GentrySahaiWaters2013].

1. **Setup bundle and encrypted `k`-bit index expansion** (`cmuxStepNoise`, `ValidTFHEArrayKey`,
   `tfheIndexSelectors`, `tfheIndexSelectors_isRGSW`): extracts `k` LSB-first index bits from an
   LWE ciphertext encrypting `idx : Fin (2 ^ k)` at scale `⌊q / 2 ^ k⌋`, materializes each bit
   via `materializeLWECt`, and runs `circuitBootstrap` once per bit to produce a
   `Vector (RGSWCiphertext d q ℓOut) k` of `k` RGSW bit selectors (`k` circuit bootstraps total,
   independent of array length `2 ^ k`).
2. **Homomorphic oblivious array read** (`tfheArrayReadWith`, `tfheArrayRead`,
   `tfheArrayReadWith_phase_and_noise_le`, `tfheArrayRead_phase_and_noise_le`,
   `tfheArrayRead_decode_correct`): selects `arr[idx]` via `RLWE.cmuxTree` and
   `materializeCiphertext`, preserving the selected slot's full RLWE phase up to additive integer
   noise at most `bArr + k * cmuxStepNoise` (independent of `2 ^ k`).
3. **Homomorphic oblivious array write with zero extra bootstraps** (`tfheSlotCondUpdate`,
   `tfheArrayWriteWith`, `tfheArrayWrite`, `tfheArrayWriteWith_phase_and_noise_le`,
   `tfheArrayWrite_phase_and_noise_le`, `tfheArrayWrite_decode_correct`): updates each slot `j` in
   a `Vector.ofFn` by threading `cur` from `ctVal` through `k` materialized `rgswCMux` gates along
   the `k` selector bits (switching to `arr[j]` at the first mismatching bit and staying at
   `arr[j]` thereafter). Because `phase_rgswCMux_bool` adds at most `cmuxStepNoise` independently
   of `ct₁ - ct₀`, slot `j` carries noise at most `(if j = idx then bVal else bArr) + k *
   cmuxStepNoise`.
4. **Arbitrary-length oblivious memory programs** (`ArrayOp`, `PlainArrayOp`, `plainArrayExec`,
   `tfheArrayExec`, `tfheArrayExecNoise`, `tfheArrayExecNoise_le`, `ArrayOpEncodes`,
   `tfheArrayExec_phase_and_noise_le`): executes `List (ArrayOp n d q)` sequences of
   encrypted-index `.write ctIdx ctVal` and `.copy ctSrc ctDst` instructions with noise growth
   strictly additive per step (`+ k * cmuxStepNoise` for `.write`, `+ 2 * k * cmuxStepNoise` for
   `.copy`) and bounded above by `bInit + 2 * ops.length * k * cmuxStepNoise`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions), and all theorems are
  deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞` noise bounds
  over `Negacyclic (ZMod q) d`. No computational security proof, RLWE/LWE hardness reduction,
  sub-Gaussian noise analysis, or asymptotic runtime claim is made.
* The array length `2 ^ k` and the program's instruction list shape (number and order of `write`
  and `copy` instructions) are public parameters; every accessed index and every stored or written
  array element is encrypted.
* Every theorem using `ValidTFHEArrayKey` guards it on `k ≠ 0 →` (and additionally on
  `ops ≠ [] →` in `tfheArrayExec_phase_and_noise_le`), except `tfheIndexSelectors_isRGSW` where
  `r : Fin k` already implies `k ≠ 0`. Output RGSW gadget coverage `hqOut` is passed directly to
  `tfheArrayRead*`, `tfheArrayWrite*`, and `tfheArrayExec_phase_and_noise_le` rather than carried
  in `ValidTFHEArrayKey`. Likewise, `tfheArrayRead*` / `tfheArrayWrite*` guard `hidx`/`heIdx` on
  `k ≠ 0 →`, and fixed-slot `tfheArrayWrite*` theorems guard `harr` on `j ≠ idx →` and
  `hVal`/`heVal` on `j = idx →`, so degenerate `k = 0`, `q = 0`, `ops = []`, overwritten-slot,
  and untouched-slot regimes require no unused modulus, gadget, index, value, or old-slot
  hypotheses.
* `tfheIndexSelectors` invokes `extractBits` once into a `Vector (LWECiphertext n q) k`, calls
  `materializeLWECt` on each bit before `circuitBootstrap`, and materializes every RGSW row via
  `Vector.ofFn` and `materializeCiphertext`. Every array read, conditional slot update, and array
  write returns `materializeCiphertext`- or `Vector.ofFn`-backed outputs.
* `ValidTFHEArrayKey` is kept unguarded with explicit secret `S : Negacyclic ℤ d` and named
  fields; `decode_correct` theorems recover scaled constant-coefficient plaintexts via
  `ZMod.modulusSwitch`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.cmuxStepNoise`: worst-case additive `ℓ_∞` noise per `rgswCMux` step.
* `Cslib.Crypto.RLWE.TFHE.ValidTFHEArrayKey`: named-field `Prop` bundle holding odd modulus,
  gadget coverage, secret/key error bounds, and extraction/circuit-bootstrap margins.
* `Cslib.Crypto.RLWE.TFHE.tfheIndexSelectors`: materialized `k`-bit LWE-to-RGSW index expansion.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayReadWith`, `Cslib.Crypto.RLWE.TFHE.tfheArrayRead`:
  oblivious encrypted-index array read from precomputed RGSW selectors or an encrypted LWE index.
* `Cslib.Crypto.RLWE.TFHE.tfheSlotCondUpdate`, `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteWith`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWrite`: single-slot conditional updater and oblivious
  encrypted-index array write.
* `Cslib.Crypto.RLWE.TFHE.ArrayOp`, `Cslib.Crypto.RLWE.TFHE.PlainArrayOp`,
  `Cslib.Crypto.RLWE.TFHE.plainArrayExec`, `Cslib.Crypto.RLWE.TFHE.tfheArrayExec`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExecNoise`, `Cslib.Crypto.RLWE.TFHE.ArrayOpEncodes`:
  oblivious memory program syntax, plaintext/encrypted executors, exact step noise bound, and
  instruction-encoding relation.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheIndexSelectors_isRGSW`: `IsRGSW` correctness and
  `circuitBootNoiseBound` error bound for every selector bit `r : Fin k`.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayReadWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayRead_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayRead_decode_correct`: phase correctness, `2 ^ k`-independent
  noise growth `bArr + k * cmuxStepNoise`, and `ZMod.modulusSwitch` decoding for oblivious reads.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWrite_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWrite_decode_correct`: phase correctness for a fixed slot `j`,
  noise growth `(if j = idx then bVal else bArr) + k * cmuxStepNoise`, and `ZMod.modulusSwitch`
  decoding for oblivious writes.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayExecNoise_le`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExec_phase_and_noise_le`: linear-in-`ops.length` noise upper
  bound and full program correctness across arbitrary `write`/`copy` sequences.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances in
  Cryptology – ASIACRYPT 2017, Lecture Notes in Computer Science, vol. 10624, pp. 377–408,
  Springer, 2017.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Setup Bundle and Encrypted `k`-Bit Index Expansion -/

/-- Worst-case additive `ℓ_∞` noise introduced by a single base-`2 ^ bOut` `rgswCMux` step with
RGSW row error bound `bCb`. -/
@[expose] def cmuxStepNoise (d bOut ℓOut bCb : ℕ) : ℕ :=
  2 * ℓOut * d * (2 ^ bOut - 1) * bCb

/-- Bundled setup, gadget-coverage, error-bound, and modulus-switching margin hypotheses for
oblivious `2 ^ k`-entry TFHE array operations under explicit RLWE secret `S : Negacyclic ℤ d`. -/
structure ValidTFHEArrayKey {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs) : Prop where
  /-- Oddness of `q`, required for `2⁻¹` in `extractBits` and `circuitBootstrap`. -/
  hqOdd : Odd q
  /-- Blind-rotation gadget completeness. -/
  hqBr : q ≤ 2 ^ (ℓBr * bBr)
  /-- Private functional key-switching gadget completeness. -/
  hqPf : q ≤ 2 ^ (ℓPf * bPf)
  /-- LWE key-switching gadget completeness. -/
  hqKs : q ≤ 2 ^ (ℓKs * bKs)
  /-- Coefficientwise `ℓ_∞` bound on the RLWE secret key `S`. -/
  hS : ∀ r : Fin d, |S.coeffs r| ≤ sBd
  /-- Valid circuit-bootstrapping key with error bounds `brBd` and `pfBd`. -/
  hcbk : ∃ eBr0 eBr1 em0 em1 eb0 eb1,
    IsCircuitBootKey bBr bPf sIn (castPoly S) cbk eBr0 eBr1 em0 em1 eb0 eb1 ∧
    (∀ i j r, |(eBr0 i j).coeffs r| ≤ brBd) ∧
    (∀ i j r, |(eBr1 i j).coeffs r| ≤ brBd) ∧
    (∀ i j r, |(em0 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ pfBd) ∧
    (∀ i j r, |(em1 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ pfBd)
  /-- Valid LWE key-switching key with entrywise error bound `ksBd`. -/
  hksk : ∃ eKsk,
    IsLWEKeySwitchKey bKs (binarySecret q sIn) (castPoly S).coeffs ksk eKsk ∧
    ∀ l r, |eKsk l r| ≤ ksBd
  /-- Per-bit quarter-modulus extraction margin for all `k` index bits. -/
  hmarginEx : ∀ j : Fin k,
    d * (4 * extractBitShiftBound k q idxErrBd
      (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) j + q % 4) +
      q * (1 + BitString.weight sIn) < d * q
  /-- Quarter-modulus circuit-bootstrapping margin on extracted bit ciphertexts. -/
  hmarginCb : d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
    q * (1 + BitString.weight sIn) < d * q

/-- Expands an LWE encryption of a `k`-bit index `idx : Fin (2 ^ k)` at scale `⌊q / 2 ^ k⌋` into a
`Vector` of `k` LSB-first materialized RGSW bit selectors via `extractBits`, `materializeLWECt`,
and `circuitBootstrap` (`k` circuit bootstraps total, independent of array size `2 ^ k`). -/
@[expose] def tfheIndexSelectors {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs : ℕ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (ctIdx : LWECiphertext n q) : Vector (RGSWCiphertext d q ℓOut) k :=
  let bitsVec := Vector.ofFn (extractBits k bBr bKs cbk.bk ksk ctIdx)
  Vector.ofFn fun r : Fin k =>
    let rgsw := circuitBootstrap bBr bPf bOut ℓOut cbk (materializeLWECt bitsVec[r.val])
    ⟨(Vector.ofFn fun j => materializeCiphertext (rgsw.maskPart j)).get,
     (Vector.ofFn fun j => materializeCiphertext (rgsw.bodyPart j)).get⟩

/-- Correctness and noise bound for `tfheIndexSelectors`: under `ValidTFHEArrayKey`, entry
`r : Fin k` is a valid RGSW encryption of `idx.val.testBit r.val` under `castPoly S` with error
magnitude at most `circuitBootNoiseBound`. -/
theorem tfheIndexSelectors_isRGSW {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hkeys : ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (idx : Fin (2 ^ k)) (ctIdx : LWECiphertext n q) (eIdx : ℤ)
    (hidx : ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx)
    (heIdx : |eIdx| ≤ (idxErrBd : ℤ)) (r : Fin k) :
    ∃ e₀ e₁ : Fin ℓOut → Negacyclic ℤ d,
      IsRGSW bOut (castPoly S) (if idx.val.testBit r.val then 1 else 0)
        (tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx)[r.val] e₀ e₁ ∧
      (∀ j t, |(e₀ j).coeffs t| ≤
        circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) ∧
      (∀ j t, |(e₁ j).coeffs t| ≤
        circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) := by
  obtain ⟨eBr0, eBr1, em0, em1, eb0, eb1, hcbk, hbr0, hbr1, hm0, hb0, hm1, hb1⟩ := hkeys.hcbk
  obtain ⟨eKsk, hksk, heksk⟩ := hkeys.hksk
  obtain ⟨v, hvPh, hvBd⟩ := extractBits_correct k bBr bKs brBd ksBd idxErrBd hkeys.hqOdd
    hkeys.hqBr hkeys.hqKs (castPoly S) sIn cbk.bk eBr0 eBr1 hcbk.1 hbr0 hbr1 ksk eKsk hksk heksk
    hkeys.hmarginEx idx ctIdx eIdx hidx heIdx r
  have heq : (tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx)[r.val] =
      circuitBootstrap bBr bPf bOut ℓOut cbk (extractBits k bBr bKs cbk.bk ksk ctIdx r) := by
    simp only [tfheIndexSelectors, Vector.getElem_ofFn, materializeLWECt_eq]
    ext j <;> simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn,
      materializeCiphertext_eq, Fin.eta]
    all_goals rfl
  rw [heq]
  exact isRGSW_circuitBootstrap bBr bPf bOut ℓOut sBd brBd pfBd
    (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) hkeys.hqOdd hkeys.hqBr hkeys.hqPf sIn S hkeys.hS
    cbk eBr0 eBr1 em0 em1 eb0 eb1 hcbk hbr0 hbr1 hm0 hb0 hm1 hb1 _ (idx.val.testBit r.val) v hvPh
    hvBd hkeys.hmarginCb

/-! ### 2. Homomorphic Oblivious Array Read -/

/-- Oblivious array read using precomputed `Vector`-backed RGSW bit selectors, folding `arr` via
`RLWE.cmuxTree` and eagerly materializing the selected ciphertext. -/
@[expose] def tfheArrayReadWith {d q ℓOut k : ℕ} (bOut : ℕ)
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (arr : Vector (Ciphertext d q) (2 ^ k)) : Ciphertext d q :=
  materializeCiphertext (cmuxTree bOut ℓOut k (fun r => sels[r.val]) (fun j => arr[j.val]))

/-- Homomorphic oblivious encrypted-index array read: expands `ctIdx` once via `tfheIndexSelectors`
and selects `arr[idx]` via `tfheArrayReadWith`. -/
@[expose] def tfheArrayRead {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs : ℕ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctIdx : LWECiphertext n q) : Ciphertext d q :=
  let sels := tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx
  tfheArrayReadWith bOut sels arr

/-- Phase correctness and `2 ^ k`-independent noise bound for `tfheArrayReadWith`: requires no
phase or noise assumptions on unselected entries `arr[j]` (`j ≠ idx`). -/
theorem tfheArrayReadWith_phase_and_noise_le {d q ℓOut k : ℕ}
    (bOut bCb bArr : ℕ) (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hqPos : k ≠ 0 → 0 < q) (s : Negacyclic (ZMod q) d) (idx : Fin (2 ^ k))
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (hsels : ∀ r : Fin k, ∃ e₀ e₁ : Fin ℓOut → Negacyclic ℤ d,
      IsRGSW bOut s (if idx.val.testBit r.val then 1 else 0) sels[r.val] e₀ e₁ ∧
      (∀ j t, |(e₀ j).coeffs t| ≤ bCb) ∧ (∀ j t, |(e₁ j).coeffs t| ≤ bCb))
    (arr : Vector (Ciphertext d q) (2 ^ k)) (msg : Negacyclic (ZMod q) d)
    (eArr : Negacyclic ℤ d)
    (harr : arr[idx.val].phase s = msg + castPoly eArr)
    (heArr : ∀ t : Fin d, |eArr.coeffs t| ≤ bArr) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheArrayReadWith bOut sels arr).phase s = msg + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤ (bArr + k * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨eArr, ?_, fun t => by simpa only [zero_mul, add_zero] using heArr t⟩
    have hidx0 : arr[idx.val] = arr[0] :=
      congrArg (fun m : Fin (2 ^ 0) => arr[m.val])
        (Fin.ext (Nat.lt_one_iff.mp idx.isLt) : idx = ⟨0, Nat.zero_lt_one⟩)
    rw [hidx0] at harr
    simpa only [tfheArrayReadWith, materializeCiphertext_eq, cmuxTree] using harr
  · have : NeZero q := ⟨(hqPos hk).ne'⟩
    choose e₀ e₁ hrgsw he₀ he₁ using hsels
    obtain ⟨eTree, hph, hbd⟩ := cmuxTree_correct_and_noise_le bOut ℓOut bCb k (hqOut hk) s idx
      (fun r => sels[r.val]) e₀ e₁ hrgsw he₀ he₁ (fun j => arr[j.val])
    refine ⟨eArr + eTree, ?_, fun t => ?_⟩
    · simp only [tfheArrayReadWith, materializeCiphertext_eq, hph, harr, map_add, add_assoc]
    · rw [Negacyclic.coeffs_add, Pi.add_apply]
      simpa only [cmuxStepNoise, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (abs_add_le _ _).trans (add_le_add (heArr t) (hbd t))

private theorem decode_const_slot {d q pOut b : ℕ} [NeZero d] [NeZero pOut]
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (val : ZMod pOut) (e : Negacyclic ℤ d)
    (hph : ct.phase s = (((val.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly e)
    (he : |e.coeffs ⟨0, NeZero.pos d⟩| ≤ (b : ℤ))
    (hdec : 2 * pOut * b + 2 * (pOut - 1) * (q % pOut) < q) :
    ZMod.modulusSwitch pOut ((ct.phase s).coeffs ⟨0, NeZero.pos d⟩) = val := by
  have : NeZero q := ⟨by omega⟩
  rw [hph, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Negacyclic.coeffs_one]
  simp only [↓reduceIte, mul_one, coeffs_mapPoly, Int.coe_castRingHom]
  rw [Nat.cast_mul, ← Int.cast_natCast val.val, ← Int.cast_natCast (q / pOut),
    ← Int.cast_mul, ← Int.cast_add, mul_comm (val.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq he hdec

/-- End-to-end phase correctness and `2 ^ k`-independent noise bound for `tfheArrayRead`: requires
no phase or noise assumptions on unselected entries `arr[j]` (`j ≠ idx`). -/
theorem tfheArrayRead_phase_and_noise_le {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd bArr : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hkeys : k ≠ 0 →
      ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (idx : Fin (2 ^ k))
    (msg : Negacyclic (ZMod q) d) (eArr : Negacyclic ℤ d)
    (harr : arr[idx.val].phase (castPoly S) = msg + castPoly eArr)
    (heArr : ∀ t : Fin d, |eArr.coeffs t| ≤ bArr)
    (ctIdx : LWECiphertext n q) (eIdx : ℤ)
    (hidx : k ≠ 0 →
      ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx)
    (heIdx : k ≠ 0 → |eIdx| ≤ (idxErrBd : ℤ)) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheArrayRead k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx).phase (castPoly S) =
        msg + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤
        (bArr + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) : ℕ) :=
  tfheArrayReadWith_phase_and_noise_le bOut
    (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) bArr
    hqOut (fun hk => (hkeys hk).hqOdd.pos) (castPoly S) idx
    (tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx)
    (fun r => tfheIndexSelectors_isRGSW k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd
      sIn S cbk ksk (hkeys (Nat.ne_zero_of_lt r.isLt)) idx ctIdx eIdx
      (hidx (Nat.ne_zero_of_lt r.isLt)) (heIdx (Nat.ne_zero_of_lt r.isLt)) r)
    arr msg eArr harr heArr

/-- Scaled constant-coefficient decoding correctness for `tfheArrayRead` via
`ZMod.modulusSwitch`: requires no phase or noise assumptions on unselected entries. -/
theorem tfheArrayRead_decode_correct {n d q ℓBr ℓPf ℓKs pOut : ℕ} [NeZero d] [NeZero pOut]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd bArr : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hkeys : k ≠ 0 →
      ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (idx : Fin (2 ^ k))
    (val : ZMod pOut) (eArr : Negacyclic ℤ d)
    (harr : arr[idx.val].phase (castPoly S) =
      (((val.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly eArr)
    (heArr : ∀ t : Fin d, |eArr.coeffs t| ≤ bArr)
    (ctIdx : LWECiphertext n q) (eIdx : ℤ)
    (hidx : k ≠ 0 →
      ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx)
    (heIdx : k ≠ 0 → |eIdx| ≤ (idxErrBd : ℤ))
    (hdec : 2 * pOut * (bArr + k * cmuxStepNoise d bOut ℓOut
        (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
      2 * (pOut - 1) * (q % pOut) < q) :
    ZMod.modulusSwitch pOut
      (((tfheArrayRead k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx).phase (castPoly S)).coeffs
        ⟨0, NeZero.pos d⟩) = val := by
  obtain ⟨eOut, hph, he⟩ := tfheArrayRead_phase_and_noise_le k bBr bPf bOut ℓOut bKs sBd brBd pfBd
    ksBd idxErrBd bArr sIn S cbk ksk hqOut hkeys arr idx _ eArr harr heArr ctIdx eIdx hidx heIdx
  exact decode_const_slot _ _ val eOut hph (he ⟨0, NeZero.pos d⟩) hdec

/-! ### 3. Homomorphic Oblivious Array Write (Zero Extra Bootstraps) -/

/-- Single-slot conditional oblivious update along `k` LSB-first RGSW bit selectors: starts at
`ctVal` and threads `cur` through `k` materialized `rgswCMux` gates, keeping `cur` whenever the
selector bit matches `j.val.testBit r.val` and switching permanently to `ctOld` at the first
mismatching bit. -/
@[expose] def tfheSlotCondUpdate {d q ℓOut k : ℕ} (bOut : ℕ)
    (sels : Vector (RGSWCiphertext d q ℓOut) k) (j : Fin (2 ^ k))
    (ctOld ctVal : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl k (fun cur r =>
    let next := if j.val.testBit r.val then
      rgswCMux bOut ℓOut sels[r.val] ctOld cur
    else
      rgswCMux bOut ℓOut sels[r.val] cur ctOld
    materializeCiphertext next) ctVal

/-- Oblivious array write using precomputed `Vector`-backed RGSW bit selectors, applying
`tfheSlotCondUpdate` to every slot in `Vector.ofFn` (`0` extra bootstraps). -/
@[expose] def tfheArrayWriteWith {d q ℓOut k : ℕ} (bOut : ℕ)
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctVal : Ciphertext d q) :
    Vector (Ciphertext d q) (2 ^ k) :=
  Vector.ofFn fun j : Fin (2 ^ k) => tfheSlotCondUpdate bOut sels j arr[j.val] ctVal

/-- Homomorphic oblivious encrypted-index array write: expands `ctIdx` once via
`tfheIndexSelectors` and updates every slot conditionally via `tfheArrayWriteWith` (`k` circuit
bootstraps total, independent of array size `2 ^ k`). -/
@[expose] def tfheArrayWrite {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs : ℕ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctIdx : LWECiphertext n q)
    (ctVal : Ciphertext d q) : Vector (Ciphertext d q) (2 ^ k) :=
  let sels := tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx
  tfheArrayWriteWith bOut sels arr ctVal

private theorem rgswCondStep_phase_le {d q ℓOut : ℕ} [NeZero q]
    (bOut bCb : ℕ) (hqOut : q ≤ 2 ^ (ℓOut * bOut)) (s : Negacyclic (ZMod q) d)
    (bJ bI : Bool) (sel : RGSWCiphertext d q ℓOut) (e₀ e₁ : Fin ℓOut → Negacyclic ℤ d)
    (hsel : IsRGSW bOut s (if bI then 1 else 0) sel e₀ e₁)
    (he₀ : ∀ l t, |(e₀ l).coeffs t| ≤ bCb) (he₁ : ∀ l t, |(e₁ l).coeffs t| ≤ bCb)
    (ctOld cur : Ciphertext d q) :
    ∃ eExt : Negacyclic ℤ d,
      (materializeCiphertext (if bJ then rgswCMux bOut ℓOut sel ctOld cur
        else rgswCMux bOut ℓOut sel cur ctOld)).phase s =
        (if bJ = bI then cur else ctOld).phase s + castPoly eExt ∧
      ∀ t : Fin d, |eExt.coeffs t| ≤ cmuxStepNoise d bOut ℓOut bCb := by
  cases bJ <;> cases bI
  · exact ⟨_, by simpa [materializeCiphertext_eq] using
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s false sel e₀ e₁ hsel he₀ he₁ cur ctOld).1,
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s false sel e₀ e₁ hsel he₀ he₁ cur ctOld).2⟩
  · exact ⟨_, by simpa [materializeCiphertext_eq] using
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s true sel e₀ e₁ hsel he₀ he₁ cur ctOld).1,
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s true sel e₀ e₁ hsel he₀ he₁ cur ctOld).2⟩
  · exact ⟨_, by simpa [materializeCiphertext_eq] using
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s false sel e₀ e₁ hsel he₀ he₁ ctOld cur).1,
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s false sel e₀ e₁ hsel he₀ he₁ ctOld cur).2⟩
  · exact ⟨_, by simpa [materializeCiphertext_eq] using
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s true sel e₀ e₁ hsel he₀ he₁ ctOld cur).1,
      (phase_rgswCMux_bool bOut ℓOut bCb hqOut s true sel e₀ e₁ hsel he₀ he₁ ctOld cur).2⟩

private theorem tfheSlotCondUpdate_eq_phase_le {d q ℓOut k : ℕ} [NeZero q]
    (bOut bCb bVal : ℕ) (hqOut : q ≤ 2 ^ (ℓOut * bOut))
    (s : Negacyclic (ZMod q) d) (idx : Fin (2 ^ k))
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (hsels : ∀ r : Fin k, ∃ e₀ e₁ : Fin ℓOut → Negacyclic ℤ d,
      IsRGSW bOut s (if idx.val.testBit r.val then 1 else 0) sels[r.val] e₀ e₁ ∧
      (∀ l t, |(e₀ l).coeffs t| ≤ bCb) ∧ (∀ l t, |(e₁ l).coeffs t| ≤ bCb))
    (ctOld ctVal : Ciphertext d q) (msgVal : Negacyclic (ZMod q) d) (eVal : Negacyclic ℤ d)
    (hVal : ctVal.phase s = msgVal + castPoly eVal)
    (heVal : ∀ t : Fin d, |eVal.coeffs t| ≤ bVal) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheSlotCondUpdate bOut sels idx ctOld ctVal).phase s = msgVal + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤ (bVal + k * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
  let step (cur : Ciphertext d q) (r : Fin k) : Ciphertext d q :=
    materializeCiphertext (if idx.val.testBit r.val then rgswCMux bOut ℓOut sels[r.val] ctOld cur
      else rgswCMux bOut ℓOut sels[r.val] cur ctOld)
  have hinv : ∀ m (hm : m ≤ k),
      ∃ eCur : Negacyclic ℤ d,
        (Fin.foldl m (fun cur (r : Fin m) => step cur ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩)
          ctVal).phase s = msgVal + castPoly eCur ∧
        ∀ t : Fin d, |eCur.coeffs t| ≤ (bVal + m * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
    intro m hm
    induction m with
    | zero => exact ⟨eVal, by simp [Fin.foldl_zero, hVal], fun t => by
        simpa only [zero_mul, add_zero] using heVal t⟩
    | succ m ih =>
      obtain ⟨eCur, hCurPh, hCurBd⟩ := ih (Nat.le_of_succ_le hm)
      rw [Fin.foldl_succ_last]
      obtain ⟨e₀, e₁, hrgsw, he₀, he₁⟩ := hsels ⟨m, hm⟩
      obtain ⟨eExt, hstPh, hstBd⟩ := rgswCondStep_phase_le bOut bCb hqOut s
        (idx.val.testBit m) (idx.val.testBit m) sels[m] e₀ e₁ hrgsw he₀ he₁ ctOld _
      refine ⟨eCur + eExt, ?_, fun t => ?_⟩
      · dsimp only [step, Fin.val_last, Fin.val_castSucc]
        rw [hstPh, ite_eq_left rfl, hCurPh, map_add, add_assoc]
      · rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.succ_mul, Nat.cast_add, Nat.cast_add]
        have hC := hCurBd t
        rw [Nat.cast_add] at hC
        linarith [abs_add_le (eCur.coeffs t) (eExt.coeffs t), hC, hstBd t]
  exact hinv k le_rfl

private theorem tfheSlotCondUpdate_ne_phase_le {d q ℓOut k : ℕ} [NeZero q]
    (bOut bCb bArr : ℕ) (hqOut : q ≤ 2 ^ (ℓOut * bOut))
    (s : Negacyclic (ZMod q) d) (idx j : Fin (2 ^ k)) (hne : j ≠ idx)
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (hsels : ∀ r : Fin k, ∃ e₀ e₁ : Fin ℓOut → Negacyclic ℤ d,
      IsRGSW bOut s (if idx.val.testBit r.val then 1 else 0) sels[r.val] e₀ e₁ ∧
      (∀ l t, |(e₀ l).coeffs t| ≤ bCb) ∧ (∀ l t, |(e₁ l).coeffs t| ≤ bCb))
    (ctOld ctVal : Ciphertext d q) (msgOld : Negacyclic (ZMod q) d) (eOld : Negacyclic ℤ d)
    (hOld : ctOld.phase s = msgOld + castPoly eOld)
    (heOld : ∀ t : Fin d, |eOld.coeffs t| ≤ bArr) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheSlotCondUpdate bOut sels j ctOld ctVal).phase s = msgOld + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤ (bArr + k * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
  let step (cur : Ciphertext d q) (r : Fin k) : Ciphertext d q :=
    materializeCiphertext (if j.val.testBit r.val then rgswCMux bOut ℓOut sels[r.val] ctOld cur
      else rgswCMux bOut ℓOut sels[r.val] cur ctOld)
  have hinv : ∀ m (hm : m ≤ k), (∃ r : ℕ, r < m ∧ j.val.testBit r ≠ idx.val.testBit r) →
      ∃ eCur : Negacyclic ℤ d,
        (Fin.foldl m (fun cur (r : Fin m) => step cur ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩)
          ctVal).phase s = msgOld + castPoly eCur ∧
        ∀ t : Fin d, |eCur.coeffs t| ≤ (bArr + m * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
    intro m hm hmis
    induction m with
    | zero =>
      obtain ⟨r, hr, _⟩ := hmis
      omega
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      obtain ⟨e₀, e₁, hrgsw, he₀, he₁⟩ := hsels ⟨m, hm⟩
      obtain ⟨eExt, hstPh, hstBd⟩ := rgswCondStep_phase_le bOut bCb hqOut s
        (j.val.testBit m) (idx.val.testBit m) sels[m] e₀ e₁ hrgsw he₀ he₁ ctOld _
      by_cases hbit : j.val.testBit m = idx.val.testBit m
      · obtain ⟨r, hr, hrmis⟩ := hmis
        have hmis' : ∃ r : ℕ, r < m ∧ j.val.testBit r ≠ idx.val.testBit r :=
          ⟨r, (Nat.lt_succ_iff_lt_or_eq.mp hr).resolve_right (fun heq => hrmis (heq ▸ hbit)), hrmis⟩
        obtain ⟨eCur, hCurPh, hCurBd⟩ := ih (Nat.le_of_succ_le hm) hmis'
        refine ⟨eCur + eExt, ?_, fun t => ?_⟩
        · dsimp only [step, Fin.val_last, Fin.val_castSucc]
          rw [hstPh, ite_eq_left hbit, hCurPh, map_add, add_assoc]
        · rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.succ_mul, Nat.cast_add, Nat.cast_add]
          have hC := hCurBd t
          rw [Nat.cast_add] at hC
          linarith [abs_add_le (eCur.coeffs t) (eExt.coeffs t), hC, hstBd t]
      · refine ⟨eOld + eExt, ?_, fun t => ?_⟩
        · dsimp only [step, Fin.val_last, Fin.val_castSucc]
          rw [hstPh, ite_eq_right hbit, hOld, map_add, add_assoc]
        · rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.succ_mul, Nat.cast_add, Nat.cast_add]
          linarith [abs_add_le (eOld.coeffs t) (eExt.coeffs t), hstBd t, heOld t,
            Int.natCast_nonneg (m * cmuxStepNoise d bOut ℓOut bCb)]
  have hmisK : ∃ r : ℕ, r < k ∧ j.val.testBit r ≠ idx.val.testBit r := by
    by_contra hno
    apply hne
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < k
    · exact not_not.mp fun h => hno ⟨r, hr, h⟩
    · rw [Nat.testBit_lt_two_pow (j.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (idx.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact hinv k le_rfl hmisK

/-- Phase correctness and noise bound for a fixed slot `j` of `tfheArrayWriteWith`; requires
`harr` only when `j ≠ idx` and `hVal` only when `j = idx`, giving noise at most
`(if j = idx then bVal else bArr) + k * cmuxStepNoise`. -/
theorem tfheArrayWriteWith_phase_and_noise_le {d q ℓOut k : ℕ}
    (bOut bCb bArr bVal : ℕ) (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hqPos : k ≠ 0 → 0 < q) (s : Negacyclic (ZMod q) d) (idx : Fin (2 ^ k))
    (sels : Vector (RGSWCiphertext d q ℓOut) k)
    (hsels : ∀ r : Fin k, ∃ e₀ e₁ : Fin ℓOut → Negacyclic ℤ d,
      IsRGSW bOut s (if idx.val.testBit r.val then 1 else 0) sels[r.val] e₀ e₁ ∧
      (∀ l t, |(e₀ l).coeffs t| ≤ bCb) ∧ (∀ l t, |(e₁ l).coeffs t| ≤ bCb))
    (arr : Vector (Ciphertext d q) (2 ^ k)) (j : Fin (2 ^ k)) (msgOld : Negacyclic (ZMod q) d)
    (harr : j ≠ idx → ∃ e : Negacyclic ℤ d,
      arr[j.val].phase s = msgOld + castPoly e ∧ ∀ t : Fin d, |e.coeffs t| ≤ bArr)
    (ctVal : Ciphertext d q) (msgVal : Negacyclic (ZMod q) d)
    (hVal : j = idx → ∃ e : Negacyclic ℤ d,
      ctVal.phase s = msgVal + castPoly e ∧ ∀ t : Fin d, |e.coeffs t| ≤ bVal) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheArrayWriteWith bOut sels arr ctVal)[j.val].phase s =
        (if j = idx then msgVal else msgOld) + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤
        ((if j = idx then bVal else bArr) + k * cmuxStepNoise d bOut ℓOut bCb : ℕ) := by
  by_cases hk : k = 0
  · subst hk
    have hj : j = idx :=
      Fin.ext ((Nat.lt_one_iff.mp j.isLt).trans (Nat.lt_one_iff.mp idx.isLt).symm)
    obtain ⟨eVal, hph, heVal⟩ := hVal hj
    refine ⟨eVal, ?_, fun t => ?_⟩
    · simpa only [tfheArrayWriteWith, Vector.getElem_ofFn, tfheSlotCondUpdate, Fin.foldl_zero,
        hj, ↓reduceIte] using hph
    · simpa only [hj, ↓reduceIte, zero_mul, add_zero] using heVal t
  · have : NeZero q := ⟨(hqPos hk).ne'⟩
    by_cases hj : j = idx
    · subst hj
      obtain ⟨eVal, hph, heVal⟩ := hVal rfl
      simpa only [tfheArrayWriteWith, Vector.getElem_ofFn, ↓reduceIte] using
        tfheSlotCondUpdate_eq_phase_le bOut bCb bVal (hqOut hk) s j sels hsels
          arr[j.val] ctVal msgVal eVal hph heVal
    · obtain ⟨eOld, hOld, heOld⟩ := harr hj
      simpa only [tfheArrayWriteWith, Vector.getElem_ofFn, hj, ↓reduceIte] using
        tfheSlotCondUpdate_ne_phase_le bOut bCb bArr (hqOut hk) s idx j hj sels hsels
          arr[j.val] ctVal msgOld eOld hOld heOld

/-- End-to-end phase correctness and noise bound for a fixed slot `j` of `tfheArrayWrite` (`k`
circuit bootstraps total, zero extra bootstraps per slot); `harr` is needed only when `j ≠ idx`
and `hVal` only when `j = idx`. -/
theorem tfheArrayWrite_phase_and_noise_le {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd bArr bVal : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hkeys : k ≠ 0 →
      ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (idx j : Fin (2 ^ k)) (msgOld : Negacyclic (ZMod q) d)
    (harr : j ≠ idx → ∃ e : Negacyclic ℤ d,
      arr[j.val].phase (castPoly S) = msgOld + castPoly e ∧ ∀ t : Fin d, |e.coeffs t| ≤ bArr)
    (ctIdx : LWECiphertext n q) (eIdx : ℤ)
    (hidx : k ≠ 0 →
      ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx)
    (heIdx : k ≠ 0 → |eIdx| ≤ (idxErrBd : ℤ))
    (ctVal : Ciphertext d q) (msgVal : Negacyclic (ZMod q) d)
    (hVal : j = idx → ∃ e : Negacyclic ℤ d,
      ctVal.phase (castPoly S) = msgVal + castPoly e ∧ ∀ t : Fin d, |e.coeffs t| ≤ bVal) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx ctVal)[j.val].phase (castPoly S) =
        (if j = idx then msgVal else msgOld) + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤
        ((if j = idx then bVal else bArr) + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) : ℕ) :=
  tfheArrayWriteWith_phase_and_noise_le bOut
    (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) bArr bVal
    hqOut (fun hk => (hkeys hk).hqOdd.pos) (castPoly S) idx
    (tfheIndexSelectors k bBr bPf bOut ℓOut bKs cbk ksk ctIdx)
    (fun r => tfheIndexSelectors_isRGSW k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd
      sIn S cbk ksk (hkeys (Nat.ne_zero_of_lt r.isLt)) idx ctIdx eIdx
      (hidx (Nat.ne_zero_of_lt r.isLt)) (heIdx (Nat.ne_zero_of_lt r.isLt)) r)
    arr j msgOld harr ctVal msgVal hVal

/-- Scaled constant-coefficient decoding correctness for a fixed slot `j` of `tfheArrayWrite`;
`harr` is needed only when `j ≠ idx` and `hVal` only when `j = idx`. -/
theorem tfheArrayWrite_decode_correct {n d q ℓBr ℓPf ℓKs pOut : ℕ} [NeZero d] [NeZero pOut]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd bArr bVal : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hkeys : k ≠ 0 →
      ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (idx j : Fin (2 ^ k)) (oldVal : ZMod pOut)
    (harr : j ≠ idx → ∃ e : Negacyclic ℤ d,
      arr[j.val].phase (castPoly S) =
        (((oldVal.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly e ∧
      ∀ t : Fin d, |e.coeffs t| ≤ bArr)
    (ctIdx : LWECiphertext n q) (eIdx : ℤ)
    (hidx : k ≠ 0 →
      ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx)
    (heIdx : k ≠ 0 → |eIdx| ≤ (idxErrBd : ℤ))
    (ctVal : Ciphertext d q) (newVal : ZMod pOut)
    (hVal : j = idx → ∃ e : Negacyclic ℤ d,
      ctVal.phase (castPoly S) =
        (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly e ∧
      ∀ t : Fin d, |e.coeffs t| ≤ bVal)
    (hdec : 2 * pOut * ((if j = idx then bVal else bArr) + k * cmuxStepNoise d bOut ℓOut
        (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
      2 * (pOut - 1) * (q % pOut) < q) :
    ZMod.modulusSwitch pOut
      (((tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx ctVal)[j.val].phase
        (castPoly S)).coeffs ⟨0, NeZero.pos d⟩) = if j = idx then newVal else oldVal := by
  obtain ⟨eOut, hph, he⟩ := tfheArrayWrite_phase_and_noise_le k bBr bPf bOut ℓOut bKs sBd brBd pfBd
    ksBd idxErrBd bArr bVal sIn S cbk ksk hqOut hkeys arr idx j
    (((oldVal.val * (q / pOut) : ℕ) : ZMod q) • 1) harr ctIdx eIdx hidx heIdx
    ctVal (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) hVal
  set tgt : ZMod pOut := if j = idx then newVal else oldVal
  rw [show (if j = idx then (((newVal.val * (q / pOut) : ℕ) : ZMod q) • (1 : Negacyclic _ d))
      else (((oldVal.val * (q / pOut) : ℕ) : ZMod q) • 1)) =
      (((tgt.val * (q / pOut) : ℕ) : ZMod q) • 1) by
        by_cases hj : j = idx
        · simp [tgt, hj]
        · simp [tgt, hj]] at hph
  exact decode_const_slot _ _ tgt eOut hph (he ⟨0, NeZero.pos d⟩) hdec

/-! ### 4. Arbitrary-Length Oblivious Read/Write Memory Programs -/

/-- One encrypted-index memory instruction operating on a `2 ^ k`-entry encrypted TFHE array. -/
inductive ArrayOp (n d q : ℕ) : Type
  /-- Oblivious encrypted-index write `A[dec ctIdx] := ctVal`. -/
  | write (ctIdx : LWECiphertext n q) (ctVal : Ciphertext d q)
  /-- Oblivious encrypted-index copy `A[dec ctDst] := A[dec ctSrc]`. -/
  | copy (ctSrc ctDst : LWECiphertext n q)

/-- Plaintext counterpart of `ArrayOp` operating on a `Vector M (2 ^ k)`. -/
inductive PlainArrayOp (k : ℕ) (M : Type*) : Type _
  /-- Plaintext write `arr[idx] := val`. -/
  | write (idx : Fin (2 ^ k)) (val : M)
  /-- Plaintext copy `arr[dst] := arr[src]`. -/
  | copy (src dst : Fin (2 ^ k))

/-- Plaintext semantics of a sequence of `PlainArrayOp` instructions. -/
@[expose] def plainArrayExec {k : ℕ} {M : Type*} :
    List (PlainArrayOp k M) → Vector M (2 ^ k) → Vector M (2 ^ k)
  | [], arr => arr
  | .write idx val :: ops, arr => plainArrayExec ops (arr.set idx.val val)
  | .copy src dst :: ops, arr => plainArrayExec ops (arr.set dst.val arr[src.val])

/-- Homomorphic execution of a sequence of encrypted-index `ArrayOp` instructions on a
`Vector (Ciphertext d q) (2 ^ k)` array; `.copy` binds the read result once before writing. -/
@[expose] def tfheArrayExec {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs : ℕ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs) :
    List (ArrayOp n d q) → Vector (Ciphertext d q) (2 ^ k) → Vector (Ciphertext d q) (2 ^ k)
  | [], arr => arr
  | .write ctIdx ctVal :: ops, arr =>
      tfheArrayExec k bBr bPf bOut ℓOut bKs cbk ksk ops
        (tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx ctVal)
  | .copy ctSrc ctDst :: ops, arr =>
      let val := tfheArrayRead k bBr bPf bOut ℓOut bKs cbk ksk arr ctSrc
      tfheArrayExec k bBr bPf bOut ℓOut bKs cbk ksk ops
        (tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctDst val)

/-- Exact additive worst-case `ℓ_∞` noise budget tracked across `ops`: each `.write` adds
`k * cmuxStepNoise` and each `.copy` adds `2 * k * cmuxStepNoise`. -/
@[expose] def tfheArrayExecNoise {n d q : ℕ} (k bOut ℓOut bCb : ℕ) :
    List (ArrayOp n d q) → ℕ → ℕ
  | [], bCur => bCur
  | .write _ _ :: ops, bCur =>
      tfheArrayExecNoise k bOut ℓOut bCb ops (bCur + k * cmuxStepNoise d bOut ℓOut bCb)
  | .copy _ _ :: ops, bCur =>
      tfheArrayExecNoise k bOut ℓOut bCb ops (bCur + 2 * k * cmuxStepNoise d bOut ℓOut bCb)

/-- Linear-in-`ops.length` upper bound on `tfheArrayExecNoise`. -/
theorem tfheArrayExecNoise_le {n d q : ℕ} (k bOut ℓOut bCb : ℕ) :
    ∀ (ops : List (ArrayOp n d q)) (bCur : ℕ),
      tfheArrayExecNoise k bOut ℓOut bCb ops bCur ≤
        bCur + 2 * ops.length * k * cmuxStepNoise d bOut ℓOut bCb
  | [], bCur => by simp [tfheArrayExecNoise]
  | .write _ _ :: ops, bCur => by
    refine (tfheArrayExecNoise_le k bOut ℓOut bCb ops _).trans ?_
    simp only [List.length_cons]
    have h := Nat.le_mul_of_pos_left (k * cmuxStepNoise d bOut ℓOut bCb) (by decide : 0 < 2)
    linarith
  | .copy _ _ :: ops, bCur => by
    refine (tfheArrayExecNoise_le k bOut ℓOut bCb ops _).trans ?_
    simp only [List.length_cons]
    linarith

/-- Instruction-encoding relation pairing an encrypted `ArrayOp` with its plaintext
`PlainArrayOp` under secrets `(sIn, S)`, index noise bound `idxErrBd`, and write value bound
`bVal`. -/
inductive ArrayOpEncodes {n d q k : ℕ} (idxErrBd bVal : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d) :
    ArrayOp n d q → PlainArrayOp k (Negacyclic (ZMod q) d) → Prop
  /-- Encrypted `.write` instruction with bounded index and value noise. -/
  | write {ctIdx : LWECiphertext n q} {ctVal : Ciphertext d q}
      {idx : Fin (2 ^ k)} {msg : Negacyclic (ZMod q) d}
      (hidx : ∃ eIdx : ℤ,
        ctIdx.phase (binarySecret q sIn) = ((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx ∧
        |eIdx| ≤ (idxErrBd : ℤ))
      (hval : ∃ eVal : Negacyclic ℤ d,
        ctVal.phase (castPoly S) = msg + castPoly eVal ∧
        ∀ t : Fin d, |eVal.coeffs t| ≤ bVal) :
      ArrayOpEncodes idxErrBd bVal sIn S (.write ctIdx ctVal) (.write idx msg)
  /-- Encrypted `.copy` instruction with bounded source and destination index noise. -/
  | copy {ctSrc ctDst : LWECiphertext n q} {src dst : Fin (2 ^ k)}
      (hsrc : ∃ eSrc : ℤ,
        ctSrc.phase (binarySecret q sIn) = ((src.val * (q / 2 ^ k) : ℕ) : ZMod q) + eSrc ∧
        |eSrc| ≤ (idxErrBd : ℤ))
      (hdst : ∃ eDst : ℤ,
        ctDst.phase (binarySecret q sIn) = ((dst.val * (q / 2 ^ k) : ℕ) : ZMod q) + eDst ∧
        |eDst| ≤ (idxErrBd : ℤ)) :
      ArrayOpEncodes idxErrBd bVal sIn S (.copy ctSrc ctDst) (.copy src dst)

/-- End-to-end correctness of `tfheArrayExec`: for any sequence of encrypted `.write`/`.copy`
instructions encoding `pops`, every output slot matches `plainArrayExec pops msgs` with additive
noise at most `tfheArrayExecNoise` (which is at most `bInit + 2 * ops.length * k * cmuxStepNoise`).
`ValidTFHEArrayKey` and `hqOut` are guarded on both `k ≠ 0` and `ops ≠ []`. -/
theorem tfheArrayExec_phase_and_noise_le {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd : ℕ)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (ops : List (ArrayOp n d q)) (pops : List (PlainArrayOp k (Negacyclic (ZMod q) d)))
    (bCur : ℕ)
    (hqOut : k ≠ 0 → ops ≠ [] → q ≤ 2 ^ (ℓOut * bOut))
    (hkeys : k ≠ 0 → ops ≠ [] →
      ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk)
    (hops : List.Forall₂ (ArrayOpEncodes idxErrBd bCur sIn S) ops pops)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (msgs : Vector (Negacyclic (ZMod q) d) (2 ^ k))
    (harr : ∀ j : Fin (2 ^ k), ∃ e : Negacyclic ℤ d,
      arr[j.val].phase (castPoly S) = msgs[j.val] + castPoly e ∧ ∀ t : Fin d, |e.coeffs t| ≤ bCur)
    (j : Fin (2 ^ k)) :
    ∃ eOut : Negacyclic ℤ d,
      (tfheArrayExec k bBr bPf bOut ℓOut bKs cbk ksk ops arr)[j.val].phase (castPoly S) =
        (plainArrayExec pops msgs)[j.val] + castPoly eOut ∧
      ∀ t : Fin d, |eOut.coeffs t| ≤
        (tfheArrayExecNoise k bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd) ops bCur : ℕ) := by
  let bCb := circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd
  have hmono : ∀ {a b : ℕ}, a ≤ b →
      ∀ {op : ArrayOp n d q} {pop : PlainArrayOp k (Negacyclic (ZMod q) d)},
      ArrayOpEncodes idxErrBd a sIn S op pop → ArrayOpEncodes idxErrBd b sIn S op pop
    | _, _, hab, _, _, .write hidx ⟨eVal, hv, he⟩ =>
      .write hidx ⟨eVal, hv, fun t => (he t).trans (Int.ofNat_le.mpr hab)⟩
    | _, _, _, _, _, .copy hsrc hdst => .copy hsrc hdst
  induction ops generalizing pops bCur arr msgs with
  | nil =>
    cases hops
    exact harr j
  | cons op ops' ih =>
    cases hops with
    | cons hop hops' =>
      have hqNow : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut) := fun hk => hqOut hk (List.cons_ne_nil _ _)
      have hkeysNow : k ≠ 0 →
          ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk :=
        fun hk => hkeys hk (List.cons_ne_nil _ _)
      cases hop with
      | @write ctIdx ctVal idx msg hidx hval =>
        obtain ⟨eIdx, hidxPh, heIdx⟩ := hidx
        let bNext := bCur + k * cmuxStepNoise d bOut ℓOut bCb
        have harr' : ∀ i : Fin (2 ^ k), ∃ e : Negacyclic ℤ d,
            (tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx ctVal)[i.val].phase
              (castPoly S) = (msgs.set idx.val msg)[i.val] + castPoly e ∧
            ∀ t : Fin d, |e.coeffs t| ≤ bNext := fun i => by
          obtain ⟨e, hph, he⟩ := tfheArrayWrite_phase_and_noise_le k bBr bPf bOut ℓOut bKs sBd
            brBd pfBd ksBd idxErrBd bCur bCur sIn S cbk ksk hqNow hkeysNow arr idx i msgs[i.val]
            (fun _ => harr i) ctIdx eIdx (fun _ => hidxPh) (fun _ => heIdx) ctVal msg
            (fun _ => hval)
          refine ⟨e, ?_, by simpa only [ite_self, bNext, bCb] using he⟩
          simpa only [Vector.getElem_set, Fin.ext_iff, eq_comm] using hph
        exact ih _ bNext (fun hk _ => hqNow hk) (fun hk _ => hkeysNow hk)
          (hops'.imp fun _ _ h => hmono (Nat.le_add_right _ _) h) _ _ harr'
      | @copy ctSrc ctDst src dst hsrc hdst =>
        obtain ⟨eSrc, hsrcPh, heSrc⟩ := hsrc
        obtain ⟨eDst, hdstPh, heDst⟩ := hdst
        obtain ⟨eSrcArr, hsrcArrPh, hsrcArrBd⟩ := harr src
        obtain ⟨eRd, hrdPh, hrdBd⟩ := tfheArrayRead_phase_and_noise_le k bBr bPf bOut ℓOut bKs sBd
          brBd pfBd ksBd idxErrBd bCur sIn S cbk ksk hqNow hkeysNow arr src msgs[src.val] eSrcArr
          hsrcArrPh hsrcArrBd ctSrc eSrc (fun _ => hsrcPh) (fun _ => heSrc)
        let bRd := bCur + k * cmuxStepNoise d bOut ℓOut bCb
        let bNext := bCur + 2 * k * cmuxStepNoise d bOut ℓOut bCb
        let ctRd := tfheArrayRead k bBr bPf bOut ℓOut bKs cbk ksk arr ctSrc
        have harr' : ∀ i : Fin (2 ^ k), ∃ e : Negacyclic ℤ d,
            (tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctDst ctRd)[i.val].phase
              (castPoly S) = (msgs.set dst.val msgs[src.val])[i.val] + castPoly e ∧
            ∀ t : Fin d, |e.coeffs t| ≤ bNext := fun i => by
          obtain ⟨e, hph, he⟩ := tfheArrayWrite_phase_and_noise_le k bBr bPf bOut ℓOut bKs sBd
            brBd pfBd ksBd idxErrBd bCur bRd sIn S cbk ksk hqNow hkeysNow arr dst i msgs[i.val]
            (fun _ => harr i) ctDst eDst (fun _ => hdstPh) (fun _ => heDst) ctRd msgs[src.val]
            (fun _ => ⟨eRd, hrdPh, hrdBd⟩)
          refine ⟨e, ?_, fun t => (he t).trans (Int.ofNat_le.mpr ?_)⟩
          · simpa only [Vector.getElem_set, Fin.ext_iff, eq_comm] using hph
          · by_cases hid : i = dst
            · rw [ite_eq_left hid]
              simp only [bRd, bNext, bCb]
              linarith
            · rw [ite_eq_right hid]
              simp only [bNext, bCb, mul_assoc]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ two_pos) _
        exact ih _ bNext (fun hk _ => hqNow hk) (fun hk _ => hkeysNow hk)
          (hops'.imp fun _ _ h => hmono (Nat.le_add_right _ _) h) _ _ harr'

/-! ### 5. Closed Non-Vacuous and Boundary Witnesses -/

private theorem witArr_keys_valid (a a' : Fin 8 → Negacyclic (ZMod 4294967281) 16) :
    let q := 4294967281
    let sIn : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 16 := Negacyclic.negacyclicX
    let e : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i => if i.val % 2 = 0 then 1 else -1
    let cbk : CircuitBootKey 1 16 q 8 8 :=
      { bk := fun i => rgswEncrypt 4 (castPoly S) (if sIn i then 1 else 0) a a'
          (fun _ => e) (fun _ => e)
        pfksMask :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨a j, a j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (-castPoly (q := q) S)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨a' j, a' j * castPoly S + (2 ^ (j.val * 4) : ZMod q) • (-castPoly (q := q) S) +
                castPoly e⟩⟩ }
        pfksBody :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨a j, a j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (1 : Negacyclic (ZMod q) 16)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨a' j, a' j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                (1 : Negacyclic (ZMod q) 16) + castPoly e⟩⟩ } }
    let ksk : LWEKeySwitchKey 16 1 q 8 :=
      ⟨fun j r =>
        let m : Fin 1 → ZMod q := fun _ => ((j.val + r.val + 1 : ℕ) : ZMod q)
        ⟨m, m ⬝ᵥ binarySecret q sIn +
          (2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1⟩⟩
    ValidTFHEArrayKey 2 4 4 4 1 1 1 1 1 sIn S cbk ksk := by
  intro q sIn S e cbk ksk
  have he : ∀ t : Fin 16, |e.coeffs t| ≤ (1 : ℕ) := fun t => by
    simp only [e]
    split_ifs <;> decide
  have hS : ∀ t : Fin 16, |S.coeffs t| ≤ (1 : ℕ) := fun t => by
    simp only [S, Negacyclic.negacyclicX, Negacyclic.coeffs_negacyclicMonomial]
    split_ifs <;> decide
  have hphC (x : Ciphertext 16 q) (m : Negacyclic (ZMod q) 16)
      (hx : x.body = x.mask * castPoly S + m + castPoly e) :
      x.phase (castPoly S) = m + castPoly e := by
    rw [Ciphertext.phase, hx]
    ring
  refine ⟨⟨2147483640, by norm_num [q]⟩, by norm_num [q], by norm_num [q], by norm_num [q], hS,
    ⟨_, _, _, _, _, _,
      ⟨fun i => isRGSW_rgswEncrypt 4 (castPoly S) (if sIn i then 1 else 0) a a' _ _,
        ⟨fun _ _ => hphC _ _ rfl, fun _ => hphC _ _ rfl⟩,
        ⟨fun _ _ => hphC _ _ rfl, fun _ => hphC _ _ rfl⟩⟩,
      fun _ _ => he, fun _ _ => he, fun _ _ => he, fun _ => he, fun _ _ => he, fun _ => he⟩,
    ⟨fun _ _ => 1, fun _ _ => by
      dsimp only [ksk, LWECiphertext.phase]
      rw [Int.cast_one]
      ring, fun _ _ => by simp⟩,
    fun j => by
      fin_cases j <;> norm_num [extractBitShiftBound, pbsNoiseBound, BitString.weight, q, sIn],
    by norm_num [pbsNoiseBound, BitString.weight, q, sIn]⟩

-- Witness W1 (Non-vacuous `k = 2`, 4-entry oblivious array): `d = 16`, `n = 1`, `b = 4`, `ℓ = 8`,
-- `q = 2 ^ 32 - 15 = 4294967281` (`Odd q`, `q % 8 = 1`), `pOut = 8`, `sIn = ![true]`,
-- `S = negacyclicX`, nonzero masks and nonzero errors. Exercises:
--   * `tfheArrayRead` reading `A[2] = 3` from `A = ![1, 2, 3, 4]`,
--   * `tfheArrayWrite` setting `A[1] := 6` to yield `![1, 6, 3, 4]`,
--   * 2-step `tfheArrayExec` `[write 1 6, copy 1 3]` yielding `![1, 6, 3, 6]`,
-- decoded exactly via `ZMod.modulusSwitch 8`, plus `tfheArrayExecNoise ≤ 1 + 8 * cmuxStepNoise`.
private example :
    let q := 4294967281
    let sIn : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 16 := Negacyclic.negacyclicX
    let e : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i => if i.val % 2 = 0 then 1 else -1
    let a : Fin 8 → Negacyclic (ZMod q) 16 :=
      fun j => Negacyclic.ofCoeffs fun i => ((j.val + 1) * (i.val + 1) : ℕ)
    let a' : Fin 8 → Negacyclic (ZMod q) 16 :=
      fun j => Negacyclic.ofCoeffs fun i => ((j.val + 2) * (i.val + 3) : ℕ)
    let cbk : CircuitBootKey 1 16 q 8 8 :=
      { bk := fun i => rgswEncrypt 4 (castPoly S) (if sIn i then 1 else 0) a a'
          (fun _ => e) (fun _ => e)
        pfksMask :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨a j, a j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (-castPoly (q := q) S)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨a' j, a' j * castPoly S + (2 ^ (j.val * 4) : ZMod q) • (-castPoly (q := q) S) +
                castPoly e⟩⟩ }
        pfksBody :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨a j, a j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (1 : Negacyclic (ZMod q) 16)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨a' j, a' j * castPoly S + (2 ^ (j.val * 4) : ZMod q) •
                (1 : Negacyclic (ZMod q) 16) + castPoly e⟩⟩ } }
    let ksk : LWEKeySwitchKey 16 1 q 8 :=
      ⟨fun j r =>
        let m : Fin 1 → ZMod q := fun _ => ((j.val + r.val + 1 : ℕ) : ZMod q)
        ⟨m, m ⬝ᵥ binarySecret q sIn +
          (2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1⟩⟩
    let vals : Vector (ZMod 8) 4 := #v[1, 2, 3, 4]
    let arr : Vector (Ciphertext 16 q) 4 := Vector.ofFn fun j =>
      let m := a ⟨j.val, by omega⟩
      ⟨m, m * castPoly S + ((vals[j.val].val * (q / 8) : ℕ) : ZMod q) • 1 + castPoly e⟩
    let mkIdx (idx : Fin 4) : LWECiphertext 1 q :=
      let m : Fin 1 → ZMod q := fun _ => ((idx.val + 5 : ℕ) : ZMod q)
      ⟨m, m ⬝ᵥ binarySecret q sIn + (((idx.val * (q / 4) : ℕ) : ZMod q) + 1)⟩
    let ctVal : Ciphertext 16 q :=
      ⟨a 0, a 0 * castPoly S + ((6 * (q / 8) : ℕ) : ZMod q) • 1 + castPoly e⟩
    let ops : List (ArrayOp 1 16 q) := [.write (mkIdx 1) ctVal, .copy (mkIdx 1) (mkIdx 3)]
    let expectedExec : Vector (ZMod 8) 4 := #v[1, 6, 3, 6]
    let bCb := circuitBootNoiseBound 1 16 4 8 1 1 4 8 1
    Odd q ∧
      tfheArrayExecNoise 2 4 8 bCb ops 1 ≤ 1 + 2 * 2 * 2 * cmuxStepNoise 16 4 8 bCb ∧
      ZMod.modulusSwitch 8
        (((tfheArrayRead 2 4 4 4 8 4 cbk ksk arr (mkIdx 2)).phase (castPoly S)).coeffs 0) = 3 ∧
      (∀ j : Fin 4,
        ZMod.modulusSwitch 8
          (((tfheArrayWrite 2 4 4 4 8 4 cbk ksk arr (mkIdx 1) ctVal)[j.val].phase
            (castPoly S)).coeffs 0) = if j = 1 then 6 else vals[j.val]) ∧
      (∀ j : Fin 4,
        ∃ eOut : Negacyclic ℤ 16,
          (tfheArrayExec 2 4 4 4 8 4 cbk ksk ops arr)[j.val].phase (castPoly S) =
            (((expectedExec[j.val].val * (q / 8) : ℕ) : ZMod q) • 1) + castPoly eOut ∧
          ZMod.modulusSwitch 8
            (((tfheArrayExec 2 4 4 4 8 4 cbk ksk ops arr)[j.val].phase (castPoly S)).coeffs 0) =
              expectedExec[j.val]) := by
  intro q sIn S e a a' cbk ksk vals arr mkIdx ctVal ops expectedExec bCb
  have hkeys : ValidTFHEArrayKey 2 4 4 4 1 1 1 1 1 sIn S cbk ksk := witArr_keys_valid a a'
  have he : ∀ t : Fin 16, |e.coeffs t| ≤ (1 : ℕ) := fun t => by
    simp only [e]
    split_ifs <;> decide
  have harr : ∀ j : Fin 4, ∃ err : Negacyclic ℤ 16,
      arr[j.val].phase (castPoly S) =
        (((vals[j.val].val * (q / 8) : ℕ) : ZMod q) • 1) + castPoly err ∧
      ∀ t : Fin 16, |err.coeffs t| ≤ (1 : ℕ) := fun j =>
    ⟨e, by
      dsimp only [arr, Ciphertext.phase]
      rw [Vector.getElem_ofFn]
      ring, he⟩
  have hidx (idx : Fin 4) : (mkIdx idx).phase (binarySecret q sIn) =
      ((idx.val * (q / 4) : ℕ) : ZMod q) + (1 : ℤ) := by
    dsimp only [mkIdx, LWECiphertext.phase]
    rw [Int.cast_one]
    ring
  have hval : ctVal.phase (castPoly S) =
      (((6 : ZMod 8).val * (q / 8) : ℕ) : ZMod q) • 1 + castPoly e := by
    dsimp only [ctVal, Ciphertext.phase]
    rw [show (6 : ZMod 8).val = 6 by decide]
    ring
  have hpop := tfheArrayExecNoise_le 2 4 8 bCb ops 1
  let v6 : Negacyclic (ZMod q) 16 :=
    (((6 : ZMod 8).val * (q / 8) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) 16)
  let pops : List (PlainArrayOp 2 (Negacyclic (ZMod q) 16)) := [.write 1 v6, .copy 1 3]
  have hms : ∀ j : Fin 4, (plainArrayExec pops
      (Vector.ofFn fun i : Fin 4 => ((vals[i.val].val * (q / 8) : ℕ) : ZMod q) • 1))[j.val] =
      (((expectedExec[j.val].val * (q / 8) : ℕ) : ZMod q) • 1) := fun j => by
    dsimp only [plainArrayExec, pops]
    rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_ofFn]
    fin_cases j <;> simp [expectedExec, v6, vals, show (6 : ZMod 8).val = 6 by decide]
  obtain ⟨e2, he2, hbd2⟩ := harr 2
  refine ⟨hkeys.hqOdd, hpop,
    tfheArrayRead_decode_correct 2 4 4 4 8 4 1 1 1 1 1 1 sIn S cbk ksk
      (fun _ => by norm_num [q]) (fun _ => hkeys)
      arr 2 (vals[2]) e2 he2 hbd2 (mkIdx 2) 1 (fun _ => hidx 2) (fun _ => by norm_num)
      (by norm_num [bCb, circuitBootNoiseBound, cmuxStepNoise, q]),
    fun j => tfheArrayWrite_decode_correct 2 4 4 4 8 4 1 1 1 1 1 1 1 sIn S cbk ksk
      (fun _ => by norm_num [q]) (fun _ => hkeys) arr 1 j (vals[j.val]) (fun _ => harr j) (mkIdx 1)
      1 (fun _ => hidx 1) (fun _ => by norm_num) ctVal 6 (fun _ => ⟨e, hval, he⟩)
      (by
        by_cases hj : j = 1
        · simp only [hj, ↓reduceIte]
          norm_num [bCb, circuitBootNoiseBound, cmuxStepNoise, q]
        · simp only [hj, ↓reduceIte]
          norm_num [bCb, circuitBootNoiseBound, cmuxStepNoise, q]),
    fun j => ?_⟩
  have hops : List.Forall₂ (ArrayOpEncodes 1 1 sIn S) ops pops :=
    .cons (.write ⟨1, hidx 1, by norm_num⟩ ⟨e, hval, he⟩)
      (.cons (.copy ⟨1, hidx 1, by norm_num⟩ ⟨1, hidx 3, by norm_num⟩) .nil)
  obtain ⟨eOut, hph, hbd⟩ := tfheArrayExec_phase_and_noise_le 2 4 4 4 8 4 1 1 1 1 1 sIn S cbk ksk
    ops _ 1 (fun _ _ => by norm_num [q]) (fun _ _ => hkeys) hops arr
    (Vector.ofFn fun i => ((vals[i.val].val * (q / 8) : ℕ) : ZMod q) • 1)
    (fun i => by simpa only [Vector.getElem_ofFn] using harr i) j
  have hph' := hph.trans (congrArg (· + castPoly eOut) (hms j))
  exact ⟨eOut, hph', decode_const_slot _ _ expectedExec[j.val] eOut hph'
    ((hbd 0).trans (Int.ofNat_le.mpr hpop))
    (by norm_num [ops, bCb, circuitBootNoiseBound, cmuxStepNoise, q])⟩

-- Witness W2 (Degenerate boundary `k = 0`, `q = 0`, `ops = []`): all `ValidTFHEArrayKey`,
-- `hqOut`, `hidx`/`heIdx`, and write `harr` guards are inactive (even on non-matching
-- `ctIdx = ⟨1, 1⟩`), and `tfheArrayRead`, `tfheArrayWrite`, and `tfheArrayExec` succeed with zero
-- noise.
private example :
    let cbk : CircuitBootKey 1 1 0 0 0 :=
      { bk := fun _ => ⟨Fin.elim0, Fin.elim0⟩
        pfksMask := ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩
        pfksBody := ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩ }
    let ksk : LWEKeySwitchKey 1 1 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : Ciphertext 1 0 := ⟨0, 0⟩
    let arr : Vector (Ciphertext 1 0) 1 := #v[ct0]
    let ctIdx : LWECiphertext 1 0 := ⟨fun _ => 1, 1⟩
    (∃ e : Negacyclic ℤ 1,
      (tfheArrayRead 0 0 0 0 0 0 cbk ksk arr ctIdx).phase (castPoly (0 : Negacyclic ℤ 1)) =
        0 + castPoly e ∧ ∀ t : Fin 1, |e.coeffs t| ≤ 0) ∧
    (∃ e : Negacyclic ℤ 1,
      (tfheArrayWrite 0 0 0 0 0 0 cbk ksk arr ctIdx ct0)[0].phase
        (castPoly (0 : Negacyclic ℤ 1)) = 0 + castPoly e ∧ ∀ t : Fin 1, |e.coeffs t| ≤ 0) ∧
    (∃ e : Negacyclic ℤ 1,
      (tfheArrayExec 0 0 0 0 0 0 cbk ksk [] arr)[0].phase (castPoly (0 : Negacyclic ℤ 1)) =
        0 + castPoly e ∧ ∀ t : Fin 1, |e.coeffs t| ≤ 0) := by
  intro cbk ksk ct0 arr ctIdx
  have harr : ∀ j : Fin 1, ∃ e : Negacyclic ℤ 1,
      arr[j.val].phase (castPoly (0 : Negacyclic ℤ 1)) =
        (Vector.replicate 1 (0 : Negacyclic (ZMod 0) 1))[j.val] + castPoly e ∧
      ∀ t : Fin 1, |e.coeffs t| ≤ 0 := fun j =>
    ⟨0, by simp [arr, ct0, Ciphertext.phase], fun _ => by simp⟩
  exact ⟨tfheArrayRead_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 ![false] 0 cbk ksk
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) arr 0 0 0
      (by simp [arr, ct0, Ciphertext.phase]) (fun _ => by simp)
      ctIdx 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim),
    tfheArrayWrite_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 0 ![false] 0 cbk ksk
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) arr 0 0 0 (fun h => (h rfl).elim)
      ctIdx 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      ct0 0 (fun _ => ⟨0, by simp [ct0, Ciphertext.phase], fun _ => by simp⟩),
    tfheArrayExec_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 ![false] 0 cbk ksk [] [] 0
      (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) .nil arr _ harr 0⟩

end Cslib.Crypto.RLWE.TFHE
