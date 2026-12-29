/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ObliviousArray

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Oblivious Encrypted-Index TFHE Arrays

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the oblivious
encrypted-index array read, write, and memory-program operations in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/ObliviousArray.lean`:

1. **Encrypted `k`-bit index expansion** (`tfheIndexSelectorsResidues`): composes
   `extractBitsResidues` (`CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecisionNative.lean`)
   with `circuitBootstrapResidues`
   (`CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomainNative.lean`).
2. **Oblivious array read** (`tfheArrayReadResidues`): calls `cmuxTreeResidues`
   (`CslibFrontier/Crypto/Computational/RLWE/CMuxTree/Native.lean`) directly and caps
   `k' := min k arr.length` in `tfheArrayReadResidues` so `k` remains binary (`encNat`).
3. **Oblivious array write** (`tfheSlotCondUpdateResidues`, `tfheArrayWriteWithResidues`,
   `tfheArrayWriteResidues`): threads `rgswCMuxResidues`
   (`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`) along `sels.zipIdx`, handling
   `b_out = 0 ∨ ℓ_out = 0` directly without falling back to `ctVal` on nonzero slot indices and
   capping `k' := min k arr.length` in `tfheArrayWriteResidues`.
4. **Oblivious memory programs** (`ArrayOpResidues`, `encArrayOpResidues`, `arrayOpResidues`,
   `tfheArrayExecResidues`): represents instructions with a two-constructor inductive encoded via
   `encSum (encProd encLWECtResidues encCtResidues) (encProd encLWECtResidues encLWECtResidues)`
   and folds `tfheArrayWriteResidues` and `tfheArrayReadResidues` across the instruction list.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `tfheIndexSelectors`, `tfheArrayReadWith`, `tfheArrayRead`, `tfheSlotCondUpdate`,
`tfheArrayWriteWith`, `tfheArrayWrite`, and `tfheArrayExec`, reusing `encCircuitBootKeyResidues`,
`circuitBootKeyResidues`, `encLWEKSKResidues`, `lweKSKResidues`, `encLWECtResidues`,
`lweCtResidues`, `encRGSWResidues`, `encCtResidues`, `extractBitsResidues`,
`circuitBootstrapResidues`, `cmuxTreeResidues`, and `rgswCMuxResidues`.

* Ring degree `d` uses unary `encUnary` in all six operations.
* `ℓ_out` uses unary `encUnary` in `tfheIndexSelectorsResidues`, `tfheArrayReadResidues`,
  `tfheArrayWriteResidues`, and `tfheArrayExecResidues` (matching `TFHE.FullDomainNative` and
  `TFHE.LargePrecisionNative`), and binary `encNat` in `tfheSlotCondUpdateResidues` and
  `tfheArrayWriteWithResidues`.
* `k` uses unary `encUnary` only in `tfheIndexSelectorsResidues` (where `k` is the output list
  length); `tfheArrayReadResidues`, `tfheArrayWriteResidues`, and `tfheArrayExecResidues` cap
  `k' := min k arr.length` so `k` remains binary `encNat`.
* All moduli, decomposition bases, remaining gadget lengths (`q`, `b_br`, `b_pf`, `b_out`, `b_ks`,
  `ℓ_br`, `ℓ_pf`, `ℓ_ks`), slot indices `j`, keys, arrays, ops, and ciphertexts use binary
  `encNat`.

Noise sampling, sub-Gaussian analysis, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheIndexSelectorsResidues`: native `k`-bit LWE-to-RGSW index
  expansion.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayReadResidues`: native oblivious array read from an encrypted
  LWE index (calling `cmuxTreeResidues` directly).
* `Cslib.Crypto.RLWE.TFHE.tfheSlotCondUpdateResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteWithResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteResidues`: native single-slot conditional updater and
  oblivious array write.
* `Cslib.Crypto.RLWE.TFHE.ArrayOpResidues`,
  `Cslib.Crypto.RLWE.TFHE.encArrayOpResidues`,
  `Cslib.Crypto.RLWE.TFHE.arrayOpResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExecResidues`: native instruction type, canonical encoding,
  projection from `ArrayOp`, and oblivious memory-program executor.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheIndexSelectorsResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayReadResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExecResidues_eq`: exact agreement with the corresponding
  algebraic operations under zero-collapse positivity and oddness guards.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayReadWith_cmuxTreeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheSlotCondUpdateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteWithResidues_eq`: exact agreement on precomputed selector
  lists under `k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheIndexSelectorsResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheArrayReadResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheSlotCondUpdateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheArrayWriteWithResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheArrayWriteResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheArrayExecResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances
  in Cryptology – ASIACRYPT 2017, Lecture Notes in Computer Science, vol. 10624, pp. 377–408,
  Springer, 2017.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Oblivious Array Operations -/

/-- Native `k`-bit LWE-to-RGSW index expansion realizing `TFHE.tfheIndexSelectors`. -/
@[expose] def tfheIndexSelectorsResidues
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ctIdx : List ℕ × ℕ) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  (extractBitsResidues d q k b_br b_ks ℓ_br ℓ_ks cbk.1 ksk ctIdx).map fun s =>
    circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk s

/-- Native oblivious encrypted-index array read realizing `TFHE.tfheArrayRead`. Calls
`cmuxTreeResidues` directly and caps `k' := min k arr.length` so `k` remains binary (`encNat`)
while agreeing with `k` on canonical length-`2 ^ k` arrays. -/
@[expose] def tfheArrayReadResidues
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (arr : List (List ℕ × List ℕ)) (ctIdx : List ℕ × ℕ) : List ℕ × List ℕ :=
  let k' := min k arr.length
  if k' = 0 || b_out = 0 || ℓ_out = 0 then
    arr.headD (List.replicate d 0, List.replicate d 0)
  else if q = 0 then ([], [])
  else
    cmuxTreeResidues d q b_out ℓ_out
      (tfheIndexSelectorsResidues d q k' b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks cbk ksk ctIdx)
      arr

/-- Native single-slot conditional update realizing `TFHE.tfheSlotCondUpdate`. Handles `d = 0`,
empty `sels`, and `b_out = 0 ∨ ℓ_out = 0` directly (switching to `ctOld` whenever `j.testBit r` is
set), and fails closed to `([], [])` at `q = 0` when `sels` is nonempty and `d, b_out, ℓ_out` are
all nonzero. -/
@[expose] def tfheSlotCondUpdateResidues (d q b_out ℓ_out : ℕ)
    (sels : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (j : ℕ) (ctOld ctVal : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 then ([], [])
  else if sels.isEmpty then ctVal
  else if q = 0 && b_out ≠ 0 && ℓ_out ≠ 0 then ([], [])
  else
    sels.zipIdx.foldl
      (fun cur (sel, r) =>
        if b_out = 0 || ℓ_out = 0 then
          if j.testBit r then ctOld else cur
        else if j.testBit r then rgswCMuxResidues d q b_out ℓ_out sel ctOld cur
        else rgswCMuxResidues d q b_out ℓ_out sel cur ctOld)
      ctVal

/-- Native oblivious array write from precomputed RGSW selectors, realizing
`TFHE.tfheArrayWriteWith`. -/
@[expose] def tfheArrayWriteWithResidues (d q b_out ℓ_out : ℕ)
    (sels : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (arr : List (List ℕ × List ℕ)) (ctVal : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  arr.zipIdx.map fun (ctOld, j) =>
    tfheSlotCondUpdateResidues d q b_out ℓ_out sels j ctOld ctVal

/-- Native oblivious encrypted-index array write realizing `TFHE.tfheArrayWrite`. Caps
`k' := min k arr.length` so `k` remains binary (`encNat`), and handles `b_out = 0 ∨ ℓ_out = 0`
directly without running `extractBitsResidues`. -/
@[expose] def tfheArrayWriteResidues
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (arr : List (List ℕ × List ℕ)) (ctIdx : List ℕ × ℕ)
    (ctVal : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let k' := min k arr.length
  if b_out = 0 || ℓ_out = 0 then
    arr.zipIdx.map fun (ctOld, j) => if j = 0 then ctVal else ctOld
  else if k' = 0 then
    arr.map fun _ => ctVal
  else if q = 0 then
    arr.map fun _ => ([], [])
  else
    tfheArrayWriteWithResidues d q b_out ℓ_out
      (tfheIndexSelectorsResidues d q k' b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks cbk ksk ctIdx)
      arr ctVal

/-- Native residue representation of an oblivious array instruction (`ArrayOp`). -/
inductive ArrayOpResidues
  /-- Overwrite the slot encrypted by `idx` with `val`. -/
  | write (idx : List ℕ × ℕ) (val : List ℕ × List ℕ)
  /-- Copy the slot encrypted by `src` into the slot encrypted by `dst`. -/
  | copy (src dst : List ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Canonical encoding of `ArrayOpResidues` via `encSum` over `encLWECtResidues` and
`encCtResidues`. -/
@[expose] def encArrayOpResidues : ArrayOpResidues ↪ List Bool where
  toFun
    | .write idx val => encSum (encProd encLWECtResidues encCtResidues)
        (encProd encLWECtResidues encLWECtResidues) (.inl (idx, val))
    | .copy src dst => encSum (encProd encLWECtResidues encCtResidues)
        (encProd encLWECtResidues encLWECtResidues) (.inr (src, dst))
  inj' a b h := by
    have hinj := (encSum (encProd encLWECtResidues encCtResidues)
      (encProd encLWECtResidues encLWECtResidues)).injective
    cases a <;> cases b <;> cases hinj h <;> rfl

/-- Native residue projection of an `ArrayOp` instruction into `ArrayOpResidues`. -/
@[expose] def arrayOpResidues {n d q : ℕ} : ArrayOp n d q → ArrayOpResidues
  | .write ctIdx ctVal => .write (lweCtResidues ctIdx) (ctResidues ctVal)
  | .copy ctSrc ctDst => .copy (lweCtResidues ctSrc) (lweCtResidues ctDst)

/-- Native oblivious memory-program executor realizing `TFHE.tfheArrayExec`. -/
@[expose] def tfheArrayExecResidues
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ops : List ArrayOpResidues)
    (arr : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  ops.foldl
    (fun cur op =>
      match op with
      | .write ctIdx ctVal =>
          tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctIdx ctVal
      | .copy ctSrc ctDst =>
          let val := tfheArrayReadResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctSrc
          tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctDst val)
    arr

/-! ### 2. Exact Semantic Equivalences -/

/-- `tfheIndexSelectorsResidues` agrees with `TFHE.tfheIndexSelectors` whenever
`k ≠ 0 → 0 < q` and `k ≠ 0 → ℓ_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`. -/
theorem tfheIndexSelectorsResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hq : k ≠ 0 → 0 < q)
    (hodd : k ≠ 0 → ℓ_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ctIdx : LWECiphertext n q) :
    tfheIndexSelectorsResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (lweCtResidues ctIdx) =
      List.ofFn fun r : Fin k =>
        rgswResidues (tfheIndexSelectors k b_br b_pf b_out ℓ_out b_ks cbk ksk ctIdx)[r.val] := by
  have hsel (r : Fin k) :
      (tfheIndexSelectors k b_br b_pf b_out ℓ_out b_ks cbk ksk ctIdx)[r.val] =
        circuitBootstrap b_br b_pf b_out ℓ_out cbk
          (extractBits k b_br b_ks cbk.bk ksk ctIdx r) := by
    simp only [tfheIndexSelectors, Vector.getElem_ofFn, materializeLWECt_eq]
    ext j <;> simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn,
      materializeCiphertext_eq, Fin.eta]
    all_goals rfl
  by_cases hk : k = 0
  · subst hk
    simp [tfheIndexSelectorsResidues, extractBitsResidues]
  · have hqPos : 0 < q := hq hk
    by_cases hpf : ℓ_pf = 0 ∨ b_pf = 0
    · have hlen := extractBitsResidues_length k b_br b_ks ℓ_br ℓ_ks (fun _ => NeZero.ne d)
        (fun _ => hqPos.ne') (circuitBootKeyResidues cbk).1 (lweKSKResidues ksk)
        (lweCtResidues ctIdx)
      apply List.ext_getElem (by simp [tfheIndexSelectorsResidues, hlen]) fun r hr _ => ?_
      have hrk : r < k := by simpa [tfheIndexSelectorsResidues, hlen] using hr
      simp only [tfheIndexSelectorsResidues, List.getElem_map, List.getElem_ofFn, hsel ⟨r, hrk⟩,
        circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out hpf]
      unfold circuitBootstrapResidues
      apply Prod.ext <;>
        exact List.ext_getElem (by simp [rgswResidues]) fun _ _ _ => by
          simp [privFuncKeySwitchResidues_eq_zero (Or.inr hpf), rgswResidues, ctResidues,
            polyResidues, List.ofFn_const]
    · push Not at hpf
      by_cases hℓ : ℓ_out = 0
      · subst hℓ
        have hlen := extractBitsResidues_length k b_br b_ks ℓ_br ℓ_ks (fun _ => NeZero.ne d)
          (fun _ => hqPos.ne') (circuitBootKeyResidues cbk).1 (lweKSKResidues ksk)
          (lweCtResidues ctIdx)
        apply List.ext_getElem (by simp [tfheIndexSelectorsResidues, hlen]) fun _ _ _ => by
          simp [tfheIndexSelectorsResidues, circuitBootstrapResidues, rgswResidues]
      · have ho : Odd q := hodd hk hℓ hpf.1 hpf.2
        unfold tfheIndexSelectorsResidues
        rw [show (circuitBootKeyResidues cbk).1 = bkResidues cbk.bk from rfl,
          extractBitsResidues_eq k b_br b_ks (fun _ => hqPos) (fun _ _ => ho), List.map_ofFn]
        exact congrArg List.ofFn (funext fun r => by
          rw [hsel r]
          exact circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out (fun _ _ _ => ho) cbk _)

/-- `cmuxTreeResidues` agrees with `TFHE.tfheArrayReadWith` whenever
`k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`. -/
theorem tfheArrayReadWith_cmuxTreeResidues_eq {d q ℓ_out k : ℕ} (b_out : ℕ)
    (hq : k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (sels : Vector (RGSWCiphertext d q ℓ_out) k)
    (arr : Vector (Ciphertext d q) (2 ^ k)) :
    cmuxTreeResidues d q b_out ℓ_out
        (List.ofFn fun r : Fin k => rgswResidues sels[r.val])
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]) =
      ctResidues (tfheArrayReadWith b_out sels arr) := by
  simpa only [tfheArrayReadWith, materializeCiphertext_eq] using
    cmuxTreeResidues_eq (fun hk hd hb hℓ => hq hk hd hℓ hb)
      (fun r => sels[r.val]) (fun j => arr[j.val])

private theorem min_k_eq_of_arr {d q k : ℕ} (arr : Vector (Ciphertext d q) (2 ^ k)) :
    min k (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]).length = k :=
  (List.length_ofFn (f := fun j : Fin (2 ^ k) => ctResidues arr[j.val])).symm ▸
    Nat.min_eq_left Nat.lt_two_pow_self.le

/-- `tfheArrayReadResidues` agrees with `TFHE.tfheArrayRead` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q` and
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`. -/
theorem tfheArrayReadResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hq : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (hodd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctIdx : LWECiphertext n q) :
    tfheArrayReadResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]) (lweCtResidues ctIdx) =
      ctResidues (tfheArrayRead k b_br b_pf b_out ℓ_out b_ks cbk ksk arr ctIdx) := by
  rw [tfheArrayReadResidues, min_k_eq_of_arr arr]
  by_cases hskip : k = 0 ∨ b_out = 0 ∨ ℓ_out = 0
  · rw [ite_eq_left (by rcases hskip with rfl | rfl | rfl <;> simp)]
    have h0 : 0 < 2 ^ k := Nat.pow_pos two_pos
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left h0,
      Option.getD_some, tfheArrayRead, tfheArrayReadWith, materializeCiphertext_eq]
    rcases hskip with rfl | rfl | rfl
    · rfl
    · rw [cmuxTree_eq_zero_of_zero k _ (Or.inl rfl)]
    · rw [cmuxTree_eq_zero_of_zero k _ (Or.inr (Or.inl rfl))]
  · push Not at hskip
    have hqPos : 0 < q := hq hskip.1 hskip.2.2 hskip.2.1
    rw [ite_eq_right (by simp [hskip.1, hskip.2.1, hskip.2.2]), ite_eq_right hqPos.ne',
      tfheIndexSelectorsResidues_eq k b_br b_pf b_out ℓ_out b_ks
        (fun _ => hqPos)
        (fun hk hℓ => hodd hk hℓ hskip.2.1),
      tfheArrayReadWith_cmuxTreeResidues_eq b_out (fun _ _ _ _ => hqPos)]
    rfl

private theorem tfheSlotCondUpdate_eq_of_zero {d q ℓ_out k : ℕ} (b_out : ℕ)
    (h : b_out = 0 ∨ ℓ_out = 0)
    (sels : Vector (RGSWCiphertext d q ℓ_out) k) (j : Fin (2 ^ k))
    (ctOld ctVal : Ciphertext d q) :
    tfheSlotCondUpdate b_out sels j ctOld ctVal = if j.val = 0 then ctVal else ctOld := by
  have haux : ∀ m (hm : m ≤ k),
      Fin.foldl m (fun cur (r : Fin m) =>
        materializeCiphertext
          (if j.val.testBit r.val then rgswCMux b_out ℓ_out sels[r.val] ctOld cur
           else rgswCMux b_out ℓ_out sels[r.val] cur ctOld)) ctVal =
        if ∃ r < m, j.val.testBit r = true then ctOld else ctVal := by
    intro m hm
    induction m with
    | zero => simp [Fin.foldl_zero]
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hm), materializeCiphertext_eq]
      have hz := rgswCMux_eq_left_of_zero sels[m] (h.imp_right Or.inl)
      by_cases hbit : j.val.testBit m = true
      · simp only [hbit, ↓reduceIte, hz, show ∃ r < m + 1, j.val.testBit r = true from
          ⟨m, Nat.lt_succ_self m, hbit⟩]
      · have hiff : (∃ r < m + 1, j.val.testBit r = true) ↔ ∃ r < m, j.val.testBit r = true :=
          ⟨fun ⟨r, hr, hrb⟩ => ⟨r, (Nat.lt_succ_iff_lt_or_eq.mp hr).resolve_right
            (fun heq => hbit (heq ▸ hrb)), hrb⟩,
           fun ⟨r, hr, hrb⟩ => ⟨r, Nat.lt_succ_of_lt hr, hrb⟩⟩
        simp only [hbit, Bool.false_eq_true, ↓reduceIte, hz, hiff]
  have hkey : (∃ r < k, j.val.testBit r = true) ↔ j.val ≠ 0 := by
    constructor
    · rintro ⟨r, _, hrb⟩ hj0
      simp [hj0] at hrb
    · intro hj0
      by_contra hno
      apply hj0
      exact Nat.eq_of_testBit_eq fun r => by
        rw [Nat.zero_testBit]
        by_cases hr : r < k
        · cases hb : j.val.testBit r with
          | false => rfl
          | true => exact absurd ⟨r, hr, hb⟩ hno
        · exact Nat.testBit_lt_two_pow
            (j.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hr)))
  simpa only [tfheSlotCondUpdate, hkey, ite_not] using haux k le_rfl

/-- `tfheSlotCondUpdateResidues` agrees with `TFHE.tfheSlotCondUpdate` whenever
`k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`. -/
theorem tfheSlotCondUpdateResidues_eq {d q ℓ_out k : ℕ} (b_out : ℕ)
    (hq : k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (sels : Vector (RGSWCiphertext d q ℓ_out) k) (j : Fin (2 ^ k))
    (ctOld ctVal : Ciphertext d q) :
    tfheSlotCondUpdateResidues d q b_out ℓ_out
        (List.ofFn fun r : Fin k => rgswResidues sels[r.val])
        j.val (ctResidues ctOld) (ctResidues ctVal) =
      ctResidues (tfheSlotCondUpdate b_out sels j ctOld ctVal) := by
  by_cases hd : d = 0
  · subst hd
    simp [tfheSlotCondUpdateResidues, ctResidues, polyResidues]
  · by_cases hk : k = 0
    · subst hk
      simp [tfheSlotCondUpdateResidues, hd, tfheSlotCondUpdate, Fin.foldl_zero]
    · have hne : (List.ofFn fun r : Fin k => rgswResidues sels[r.val]).isEmpty = false := by
        cases k with
        | zero => exact absurd rfl hk
        | succ _ =>
          rw [List.ofFn_succ]
          rfl
      have hfold (m : ℕ) (hm : m ≤ k) (hz : b_out = 0 ∨ ℓ_out = 0 ∨ 0 < q) :
          (List.ofFn fun r : Fin m => (rgswResidues sels[r.val], r.val)).foldl
            (fun cur (sel, r) =>
              if b_out = 0 || ℓ_out = 0 then if j.val.testBit r then ctResidues ctOld else cur
              else if j.val.testBit r then
                rgswCMuxResidues d q b_out ℓ_out sel (ctResidues ctOld) cur
              else rgswCMuxResidues d q b_out ℓ_out sel cur (ctResidues ctOld))
            (ctResidues ctVal) =
          ctResidues (Fin.foldl m (fun cur (r : Fin m) =>
            materializeCiphertext
              (if j.val.testBit r.val then rgswCMux b_out ℓ_out sels[r.val] ctOld cur
               else rgswCMux b_out ℓ_out sels[r.val] cur ctOld)) ctVal) := by
        induction m with
        | zero => simp [Fin.foldl_zero]
        | succ m ih =>
          rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
            List.foldl_nil, Fin.foldl_succ_last]
          dsimp only [Fin.val_last, Fin.val_castSucc]
          rw [ih (Nat.le_of_succ_le hm), materializeCiphertext_eq]
          rcases hz with rfl | rfl | hqPos
          · by_cases hbit : j.val.testBit m = true <;>
              simp [hbit, rgswCMux_eq_left_of_zero _ (Or.inl rfl)]
          · by_cases hbit : j.val.testBit m = true <;>
              simp [hbit, rgswCMux_eq_left_of_zero _ (Or.inr (Or.inl rfl))]
          · have : NeZero q := ⟨hqPos.ne'⟩
            by_cases hbl : b_out = 0 ∨ ℓ_out = 0
            · rcases hbl with rfl | rfl <;>
                by_cases hbit : j.val.testBit m = true <;>
                simp [hbit, rgswCMux_eq_left_of_zero _ (Or.inl rfl),
                  rgswCMux_eq_left_of_zero _ (Or.inr (Or.inl rfl))]
            · push Not at hbl
              by_cases hbit : j.val.testBit m = true <;>
                simp [hbit, hbl.1, hbl.2, rgswCMuxResidues_eq]
      have hzip : (List.ofFn fun r : Fin k => rgswResidues sels[r.val]).zipIdx =
          List.ofFn fun r : Fin k => (rgswResidues sels[r.val], r.val) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      by_cases hbl : b_out = 0 ∨ ℓ_out = 0
      · rw [tfheSlotCondUpdateResidues, ite_eq_right hd, ite_eq_right (by simp [hne]),
          ite_eq_right (by rcases hbl with rfl | rfl <;> simp), hzip]
        exact hfold k le_rfl (hbl.imp_right Or.inl)
      · push Not at hbl
        have hqPos : 0 < q := hq hk hd hbl.2 hbl.1
        rw [tfheSlotCondUpdateResidues, ite_eq_right hd, ite_eq_right (by simp [hne]),
          ite_eq_right (by simp [hqPos.ne']), hzip]
        exact hfold k le_rfl (Or.inr (Or.inr hqPos))

/-- `tfheArrayWriteWithResidues` agrees with `TFHE.tfheArrayWriteWith` whenever
`k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`. -/
theorem tfheArrayWriteWithResidues_eq {d q ℓ_out k : ℕ} (b_out : ℕ)
    (hq : k ≠ 0 → d ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (sels : Vector (RGSWCiphertext d q ℓ_out) k)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctVal : Ciphertext d q) :
    tfheArrayWriteWithResidues d q b_out ℓ_out
        (List.ofFn fun r : Fin k => rgswResidues sels[r.val])
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]) (ctResidues ctVal) =
      List.ofFn fun j : Fin (2 ^ k) =>
        ctResidues (tfheArrayWriteWith b_out sels arr ctVal)[j.val] := by
  apply List.ext_getElem (by simp [tfheArrayWriteWithResidues]) fun j hj _ => ?_
  have hjlt : j < 2 ^ k := by simpa [tfheArrayWriteWithResidues] using hj
  simp only [tfheArrayWriteWithResidues, tfheArrayWriteWith, List.getElem_map, List.getElem_zipIdx,
    List.getElem_ofFn, Nat.zero_add, Vector.getElem_ofFn]
  exact tfheSlotCondUpdateResidues_eq b_out hq sels ⟨j, hjlt⟩ arr[j] ctVal

/-- `tfheArrayWriteResidues` agrees with `TFHE.tfheArrayWrite` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q` and
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`. -/
theorem tfheArrayWriteResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hq : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (hodd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (ctIdx : LWECiphertext n q)
    (ctVal : Ciphertext d q) :
    tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val])
        (lweCtResidues ctIdx) (ctResidues ctVal) =
      List.ofFn fun j : Fin (2 ^ k) =>
        ctResidues
          (tfheArrayWrite k b_br b_pf b_out ℓ_out b_ks cbk ksk arr ctIdx ctVal)[j.val] := by
  rw [tfheArrayWriteResidues, min_k_eq_of_arr arr]
  by_cases hbl : b_out = 0 ∨ ℓ_out = 0
  · rw [ite_eq_left (by rcases hbl with rfl | rfl <;> simp)]
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjlt : j < 2 ^ k := by simpa using hj
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add,
      tfheArrayWrite, tfheArrayWriteWith, Vector.getElem_ofFn]
    rw [tfheSlotCondUpdate_eq_of_zero b_out hbl _ ⟨j, hjlt⟩]
    split_ifs <;> rfl
  · push Not at hbl
    by_cases hk : k = 0
    · subst hk
      simp [hbl.1, hbl.2, tfheArrayWrite, tfheArrayWriteWith, tfheSlotCondUpdate, Fin.foldl_zero]
    · have hqPos : 0 < q := hq hk hbl.2 hbl.1
      rw [ite_eq_right (by simp [hbl.1, hbl.2]), ite_eq_right hk, ite_eq_right hqPos.ne',
        tfheIndexSelectorsResidues_eq k b_br b_pf b_out ℓ_out b_ks
          (fun _ => hqPos) (fun hk hℓ => hodd hk hℓ hbl.1),
        tfheArrayWriteWithResidues_eq b_out (fun _ _ _ _ => hqPos)]
      rfl

/-- `tfheArrayExecResidues` agrees with `TFHE.tfheArrayExec` whenever
`k ≠ 0 → ops ≠ [] → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q` and
`k ≠ 0 → ops ≠ [] → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`. -/
theorem tfheArrayExecResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k b_br b_pf b_out ℓ_out b_ks : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ops : List (ArrayOp n d q))
    (hq : k ≠ 0 → ops ≠ [] → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (hodd : k ≠ 0 → ops ≠ [] → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (arr : Vector (Ciphertext d q) (2 ^ k)) :
    tfheArrayExecResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]) =
      List.ofFn fun j : Fin (2 ^ k) =>
        ctResidues (tfheArrayExec k b_br b_pf b_out ℓ_out b_ks cbk ksk ops arr)[j.val] := by
  induction ops generalizing arr with
  | nil => simp [tfheArrayExecResidues, tfheArrayExec]
  | cons op ops' ih =>
    have hqNow : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q :=
      fun hk => hq hk (List.cons_ne_nil _ _)
    have hoddNow : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q :=
      fun hk => hodd hk (List.cons_ne_nil _ _)
    cases op with
    | write ctIdx ctVal =>
      rw [List.map_cons, tfheArrayExecResidues, List.foldl_cons]
      dsimp only [arrayOpResidues]
      rw [tfheArrayWriteResidues_eq k b_br b_pf b_out ℓ_out b_ks hqNow hoddNow]
      exact ih (fun hk _ => hqNow hk) (fun hk _ => hoddNow hk) _
    | copy ctSrc ctDst =>
      rw [List.map_cons, tfheArrayExecResidues, List.foldl_cons]
      dsimp only [arrayOpResidues]
      rw [tfheArrayReadResidues_eq k b_br b_pf b_out ℓ_out b_ks hqNow hoddNow,
        tfheArrayWriteResidues_eq k b_br b_pf b_out ℓ_out b_ks hqNow hoddNow]
      exact ih (fun hk _ => hqNow hk) (fun hk _ => hoddNow hk) _

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

private theorem encCt_empty_le {d q B : ℕ}
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    (encCtResidues ([], [])).length ≤ B :=
  (by simp [encCtResidues, encProd_apply] : (encCtResidues ([], [])).length = 1).le.trans
    ((Nat.le_add_left 1 _).trans hbd)

/-- `tfheIndexSelectorsResidues` is computable in uniform polynomial time with unary `d`, `k`,
`ℓ_out` and binary remaining scalar parameters. -/
@[fun_prop]
theorem computableInPolyTime_tfheIndexSelectorsResidues {α : Type} {enc : α ↪ List Bool}
    {d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {ctIdx : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hctIdx : ComputableInPolyTime ctIdx enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheIndexSelectorsResidues (d x) (q x) (k x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (ctIdx x))
      enc (encList encRGSWResidues) := by
  realize_ppt [tfheIndexSelectorsResidues]

private theorem computableInPolyTime_min_sels {α : Type} {enc : α ↪ List Bool}
    {d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {arr : α → List (List ℕ × List ℕ)} {ctIdx : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (harr : ComputableInPolyTime arr enc (encList encCtResidues))
    (hctIdx : ComputableInPolyTime ctIdx enc encLWECtResidues) :
    ComputableInPolyTime (fun x => min (k x) (arr x).length) enc encUnary ∧
    ComputableInPolyTime
      (fun x => tfheIndexSelectorsResidues (d x) (q x) (min (k x) (arr x).length) (b_br x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (ctIdx x))
      enc (encList encRGSWResidues) ∧
    ComputableInPolyTime ℓ_out enc encNat := by
  have hk' : ComputableInPolyTime (fun x => min (k x) (arr x).length) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' (by realize_ppt) hk).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_comm _ _)
  exact ⟨hk', computableInPolyTime_tfheIndexSelectorsResidues hd hq hk' hb_br hb_pf hb_out
    hℓ_br hℓ_pf hℓ_out hb_ks hℓ_ks hcbk hksk hctIdx, by realize_ppt⟩

/-- `tfheArrayReadResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out` and
binary `k` (capped at `arr.length`) and remaining scalar parameters. -/
@[fun_prop]
theorem computableInPolyTime_tfheArrayReadResidues {α : Type} {enc : α ↪ List Bool}
    {d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {arr : α → List (List ℕ × List ℕ)} {ctIdx : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (harr : ComputableInPolyTime arr enc (encList encCtResidues))
    (hctIdx : ComputableInPolyTime ctIdx enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheArrayReadResidues (d x) (q x) (k x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (arr x) (ctIdx x))
      enc encCtResidues := by
  have ⟨hk', hsels, hℓ_nat⟩ := computableInPolyTime_min_sels hd hq hk hb_br hb_pf hb_out hℓ_br
    hℓ_pf hℓ_out hb_ks hℓ_ks hcbk hksk harr hctIdx
  have hmain := computableInPolyTime_cmuxTreeResidues hd hq hb_out hℓ_nat hsels harr
  have hhd := ComputableInPolyTime.listHeadDWithInput harr (by realize_ppt :
    ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues)
  exact (ComputableInPolyTime.ite (by realize_ppt :
      ComputableInPolyTime
        (fun x => min (k x) (arr x).length = 0 || b_out x = 0 || ℓ_out x = 0) enc encBool)
    hhd
    (ComputableInPolyTime.ite (by realize_ppt :
      ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
      (ComputableInPolyTime.const ([], [])) hmain)).of_enc_eq fun x =>
    congrArg encCtResidues (by
      unfold tfheArrayReadResidues
      simp only [decide_eq_true_eq])

private theorem slotCondUpdate_step_enc_le (d q b_out ℓ_out j B : ℕ)
    (ctOld cur : List ℕ × List ℕ)
    (sel : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (r : ℕ)
    (hold : (encCtResidues ctOld).length ≤ B) (hc : (encCtResidues cur).length ≤ B)
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    (encCtResidues
      (if d = 0 then ([], [])
       else if b_out = 0 || ℓ_out = 0 then if j.testBit r then ctOld else cur
       else if q = 0 then ([], [])
       else if j.testBit r then rgswCMuxResidues d q b_out ℓ_out sel ctOld cur
       else rgswCMuxResidues d q b_out ℓ_out sel cur ctOld)).length ≤ B := by
  split_ifs with hd hbl _ hq
  · exact encCt_empty_le hbd
  · exact hold
  · exact hc
  · exact encCt_empty_le hbd
  · exact (rgswCMuxResidues_enc_le d q b_out ℓ_out (fun _ => hq) sel ctOld cur).trans hbd
  · exact (rgswCMuxResidues_enc_le d q b_out ℓ_out (fun _ => hq) sel cur ctOld).trans hbd

private theorem foldl_slotCondUpdate_congr (d q b_out ℓ_out j : ℕ)
    (ctOld : List ℕ × List ℕ) (hd0 : d ≠ 0) (hq0 : (q = 0 && b_out ≠ 0 && ℓ_out ≠ 0) ≠ true)
    (L : List ((List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ)) (init : List ℕ × List ℕ) :
    L.foldl (fun cur (sel, r) =>
      if b_out = 0 || ℓ_out = 0 then if j.testBit r then ctOld else cur
      else if j.testBit r then rgswCMuxResidues d q b_out ℓ_out sel ctOld cur
      else rgswCMuxResidues d q b_out ℓ_out sel cur ctOld) init =
    L.foldl (fun cur (sel, r) =>
      if d = 0 then ([], [])
      else if b_out = 0 || ℓ_out = 0 then if j.testBit r then ctOld else cur
      else if q = 0 then ([], [])
      else if j.testBit r then rgswCMuxResidues d q b_out ℓ_out sel ctOld cur
      else rgswCMuxResidues d q b_out ℓ_out sel cur ctOld) init := by
  induction L generalizing init with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨sel, r⟩
    simp only [List.foldl_cons]
    refine (congrArg (List.foldl _ · _) ?_).trans (ih _)
    by_cases hbl : b_out = 0 ∨ ℓ_out = 0
    · simp only [hd0, show (b_out = 0 || ℓ_out = 0) = true by rcases hbl with rfl | rfl <;> simp,
        ↓reduceIte]
    · push Not at hbl
      have hqn : q ≠ 0 := fun hz => hq0 (by simp [hz, hbl.1, hbl.2])
      simp only [hd0, hbl.1, hbl.2, hqn, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem slotCondUpdate_enc_le (d q b_out ℓ_out B : ℕ)
    (sels : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (j : ℕ) (ctOld ctVal : List ℕ × List ℕ)
    (hval : (encCtResidues ctVal).length ≤ B) (hold : (encCtResidues ctOld).length ≤ B)
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    (encCtResidues (tfheSlotCondUpdateResidues d q b_out ℓ_out sels j ctOld ctVal)).length ≤ B := by
  unfold tfheSlotCondUpdateResidues
  by_cases hd : d = 0
  · exact (ite_eq_left hd) ▸ encCt_empty_le hbd
  rw [ite_eq_right hd]
  by_cases he : sels.isEmpty = true
  · exact (ite_eq_left he) ▸ hval
  rw [ite_eq_right he]
  by_cases hq0 : (q = 0 && b_out ≠ 0 && ℓ_out ≠ 0) = true
  · exact (ite_eq_left hq0) ▸ encCt_empty_le hbd
  rw [ite_eq_right hq0, foldl_slotCondUpdate_congr d q b_out ℓ_out j ctOld hd hq0]
  exact sels.zipIdx.rec (fun _ h => h) (fun p _ ih _ h =>
    ih _ (slotCondUpdate_step_enc_le d q b_out ℓ_out j B ctOld _ p.1 p.2 hold h hbd)) ctVal hval

/-- `tfheSlotCondUpdateResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_out`, `ℓ_out`, `j`, selectors, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_tfheSlotCondUpdateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_out ℓ_out j : α → ℕ}
    {sels : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ctOld ctVal : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encNat)
    (hsels : ComputableInPolyTime sels enc (encList encRGSWResidues))
    (hj : ComputableInPolyTime j enc encNat)
    (hOld : ComputableInPolyTime ctOld enc encCtResidues)
    (hVal : ComputableInPolyTime ctVal enc encCtResidues) :
    ComputableInPolyTime
      (fun x => tfheSlotCondUpdateResidues (d x) (q x) (b_out x) (ℓ_out x)
        (sels x) (j x) (ctOld x) (ctVal x))
      enc encCtResidues := by
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hOldB := hOld.polyBounded_length
  have hValB := hVal.polyBounded_length
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encProd encNat encCtResidues)
  let step (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (List ℕ × List ℕ))) (cur : List ℕ × List ℕ)
      (e : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ) :=
    let (((d0, q0), (bo, lo)), (j0, old)) := p
    let (sel, r) := e
    if d0 = 0 then ([], [])
    else if bo = 0 || lo = 0 then if j0.testBit r then old else cur
    else if q0 = 0 then ([], [])
    else if j0.testBit r then rgswCMuxResidues d0 q0 bo lo sel old cur
    else rgswCMuxResidues d0 q0 bo lo sel cur old
  have hstep : ComputableInPolyTime (fun z => step z.1.1 z.1.2 z.2)
      (encProd (encProd encP encCtResidues) (encProd encRGSWResidues encUnary)) encCtResidues := by
    have hbit : ComputableInPolyTime
        (fun z : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (List ℕ × List ℕ))) × (List ℕ × List ℕ)) ×
            ((List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ) =>
          z.1.1.2.1.testBit z.2.2)
        (encProd (encProd encP encCtResidues) (encProd encRGSWResidues encUnary)) encBool :=
      ComputableInPolyTime.binary_testBit_binary (by realize_ppt) (by realize_ppt)
    dsimp only [step]
    realize_ppt
  let B (x : α) := (encCtResidues (ctVal x)).length + (encCtResidues (ctOld x)).length +
    (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := encP)
    (encA := encProd encRGSWResidues encUnary) (encL := encList (encProd encRGSWResidues encUnary))
    (encB := encCtResidues) (par := fun x => (((d x, q x), (b_out x, ℓ_out x)), (j x, ctOld x)))
    (list := fun x => (sels x).zipIdx) (init := ctVal) (step := step)
    (by realize_ppt) ((ComputableInPolyTime.zipIdx encRGSWResidues).comp hsels)
    hVal hstep (fun x cur => (encCtResidues cur).length ≤ B x)
    (fun _ => Nat.le_add_right_of_le (Nat.le_add_right _ _))
    (fun x cur ⟨sel, r⟩ _ hc =>
      slotCondUpdate_step_enc_le (d x) (q x) (b_out x) (ℓ_out x) (j x) (B x) (ctOld x) cur
        sel r (Nat.le_add_right_of_le (Nat.le_add_left _ _)) hc (Nat.le_add_left _ _))
    (size := B) (by growth_poly) (fun _ _ hc => hc)
  exact (by realize_ppt : ComputableInPolyTime (fun x =>
      if d x = 0 then ([], [])
      else if (sels x).isEmpty then ctVal x
      else if q x = 0 && b_out x ≠ 0 && ℓ_out x ≠ 0 then ([], [])
      else (sels x).zipIdx.foldl (step (((d x, q x), (b_out x, ℓ_out x)), (j x, ctOld x)))
        (ctVal x)) enc encCtResidues).of_enc_eq fun x => congrArg encCtResidues (by
    unfold tfheSlotCondUpdateResidues
    by_cases hd0 : d x = 0
    · simp only [hd0, ↓reduceIte]
    by_cases he : (sels x).isEmpty = true
    · simp only [hd0, he, ↓reduceIte]
    by_cases hq0 : (q x = 0 && b_out x ≠ 0 && ℓ_out x ≠ 0) = true
    · simp only [hd0, he, hq0, Bool.false_eq_true, ↓reduceIte]
    simp only [hd0, he, hq0, Bool.false_eq_true, ↓reduceIte]
    simpa only [step] using foldl_slotCondUpdate_congr (d x) (q x) (b_out x) (ℓ_out x) (j x)
      (ctOld x) hd0 hq0 (sels x).zipIdx (ctVal x))

/-- `tfheArrayWriteWithResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_out`, `ℓ_out`, selectors, array, and value ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_tfheArrayWriteWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_out ℓ_out : α → ℕ}
    {sels : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {arr : α → List (List ℕ × List ℕ)} {ctVal : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encNat)
    (hsels : ComputableInPolyTime sels enc (encList encRGSWResidues))
    (harr : ComputableInPolyTime arr enc (encList encCtResidues))
    (hVal : ComputableInPolyTime ctVal enc encCtResidues) :
    ComputableInPolyTime
      (fun x => tfheArrayWriteWithResidues (d x) (q x) (b_out x) (ℓ_out x)
        (sels x) (arr x) (ctVal x))
      enc (encList encCtResidues) := by
  have hfst := ComputableInPolyTime.fst enc (encProd encCtResidues encUnary)
  have hsnd := ComputableInPolyTime.snd enc (encProd encCtResidues encUnary)
  have hj : ComputableInPolyTime
      (fun p : α × ((List ℕ × List ℕ) × ℕ) => p.2.2)
      (encProd enc (encProd encCtResidues encUnary)) encNat := by
    have hu := (ComputableInPolyTime.snd _ _).comp hsnd
    realize_ppt
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_tfheSlotCondUpdateResidues (hd.comp hfst) (hq.comp hfst)
      (hb_out.comp hfst) (hℓ_out.comp hfst) (hsels.comp hfst) hj
      ((ComputableInPolyTime.fst _ _).comp hsnd) (hVal.comp hfst))
    ComputableInPolyTime.id' ((ComputableInPolyTime.zipIdx encCtResidues).comp harr)

/-- `tfheArrayWriteResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out` and
binary `k` (capped at `arr.length`) and remaining scalar parameters. -/
@[fun_prop]
theorem computableInPolyTime_tfheArrayWriteResidues {α : Type} {enc : α ↪ List Bool}
    {d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {arr : α → List (List ℕ × List ℕ)} {ctIdx : α → List ℕ × ℕ}
    {ctVal : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (harr : ComputableInPolyTime arr enc (encList encCtResidues))
    (hctIdx : ComputableInPolyTime ctIdx enc encLWECtResidues)
    (hVal : ComputableInPolyTime ctVal enc encCtResidues) :
    ComputableInPolyTime
      (fun x => tfheArrayWriteResidues (d x) (q x) (k x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (arr x) (ctIdx x) (ctVal x))
      enc (encList encCtResidues) := by
  have ⟨hk', hsels, hℓ_nat⟩ := computableInPolyTime_min_sels hd hq hk hb_br hb_pf hb_out hℓ_br
    hℓ_pf hℓ_out hb_ks hℓ_ks hcbk hksk harr hctIdx
  have hmain := computableInPolyTime_tfheArrayWriteWithResidues hd hq hb_out hℓ_nat hsels harr hVal
  have hfst := ComputableInPolyTime.fst enc (encProd encCtResidues encUnary)
  have hsnd := ComputableInPolyTime.snd enc (encProd encCtResidues encUnary)
  have hskip := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.ite (by realize_ppt :
        ComputableInPolyTime (fun p : α × ((List ℕ × List ℕ) × ℕ) => decide (p.2.2 = 0))
          (encProd enc (encProd encCtResidues encUnary)) encBool)
      (hVal.comp hfst) ((ComputableInPolyTime.fst _ _).comp hsnd))
    ComputableInPolyTime.id' ((ComputableInPolyTime.zipIdx encCtResidues).comp harr)
  have hmapVal : ComputableInPolyTime (fun x => (arr x).map fun _ => ctVal x)
      enc (encList encCtResidues) :=
    (ComputableInPolyTime.mapWith (hVal.comp hfst) ComputableInPolyTime.id'
      ((ComputableInPolyTime.zipIdx encCtResidues).comp harr)).of_enc_eq fun x =>
        congrArg (encList encCtResidues) (List.ext_getElem (by simp) fun _ _ _ => by simp)
  have hmapZero :
      ComputableInPolyTime (fun x => (arr x).map fun _ => (([] : List ℕ), ([] : List ℕ)))
        enc (encList encCtResidues) :=
    (ComputableInPolyTime.mapWith
      (ComputableInPolyTime.const (([] : List ℕ), ([] : List ℕ)))
      ComputableInPolyTime.id' ((ComputableInPolyTime.zipIdx encCtResidues).comp harr)).of_enc_eq
      fun x => congrArg (encList encCtResidues) (List.ext_getElem (by simp) fun _ _ _ => by simp)
  exact (ComputableInPolyTime.ite (by realize_ppt :
      ComputableInPolyTime (fun x => b_out x = 0 || ℓ_out x = 0) enc encBool) hskip
    (ComputableInPolyTime.ite (by realize_ppt :
        ComputableInPolyTime (fun x => decide (min (k x) (arr x).length = 0)) enc encBool) hmapVal
      (ComputableInPolyTime.ite (by realize_ppt :
          ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool) hmapZero hmain))).of_enc_eq
    fun x => congrArg (encList encCtResidues) (by
      unfold tfheArrayWriteResidues
      simp only [decide_eq_true_eq]
      split_ifs <;> rfl)

private theorem tfheArrayWriteResidues_bounds
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks B : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (arr : List (List ℕ × List ℕ)) (ctIdx : List ℕ × ℕ) (ctVal : List ℕ × List ℕ)
    (harr : ∀ c ∈ arr, (encCtResidues c).length ≤ B)
    (hval : (encCtResidues ctVal).length ≤ B)
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    let out := tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
      cbk ksk arr ctIdx ctVal
    out.length = arr.length ∧ ∀ c ∈ out, (encCtResidues c).length ≤ B := by
  unfold tfheArrayWriteResidues
  dsimp only
  split_ifs
  · exact ⟨by simp, fun _ hc => (List.mem_map.mp hc).elim fun ⟨old, r⟩ ⟨hp, he⟩ => he ▸ by
      by_cases hr : r = 0
      · exact ite_eq_left hr ▸ hval
      · exact ite_eq_right hr ▸ harr old (List.fst_mem_of_mem_zipIdx hp)⟩
  · exact ⟨by simp, fun _ hc => (List.mem_map.mp hc).elim fun _ ⟨_, he⟩ => he ▸ hval⟩
  · exact ⟨by simp, fun _ hc => (List.mem_map.mp hc).elim fun _ ⟨_, he⟩ => he ▸ encCt_empty_le hbd⟩
  · exact ⟨by simp [tfheArrayWriteWithResidues], fun _ hc =>
      (List.mem_map.mp hc).elim fun ⟨old, j⟩ ⟨hp, he⟩ => he ▸ slotCondUpdate_enc_le
        d q b_out ℓ_out B _ j old ctVal hval (harr old (List.fst_mem_of_mem_zipIdx hp)) hbd⟩

private theorem tfheArrayExec_step_bounds
    (d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks B : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (cur : List (List ℕ × List ℕ))
    (op : ((List ℕ × ℕ) × (List ℕ × List ℕ)) ⊕ ((List ℕ × ℕ) × (List ℕ × ℕ)))
    (hb : ∀ c ∈ cur, (encCtResidues c).length ≤ B)
    (hop : (encSum (encProd encLWECtResidues encCtResidues)
      (encProd encLWECtResidues encLWECtResidues) op).length ≤ B)
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    let out := match op with
      | .inl (ctIdx, ctVal) =>
          tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctIdx ctVal
      | .inr (ctSrc, ctDst) =>
          let val := tfheArrayReadResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctSrc
          tfheArrayWriteResidues d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
            cbk ksk cur ctDst val
    out.length = cur.length ∧ ∀ c ∈ out, (encCtResidues c).length ≤ B := by
  cases op with
  | inl w =>
    refine tfheArrayWriteResidues_bounds d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks B
      cbk ksk cur w.1 w.2 hb (Nat.le_trans ?_ hop) hbd
    rw [encSum_inl, List.length_cons]
    exact Nat.le_succ_of_le (by enc_len)
  | inr c =>
    refine tfheArrayWriteResidues_bounds d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks B
      cbk ksk cur c.2 _ hb ?_ hbd
    unfold tfheArrayReadResidues
    dsimp only
    split_ifs
    · cases cur with
      | cons a _ => exact hb a List.mem_cons_self
      | nil =>
        by_cases hd : d = 0
        · subst hd
          exact encCt_empty_le hbd
        · simpa [cmuxTreeResidues, hd] using
            cmuxTreeResidues_enc_le d q 0 0 B [] [] (by simp) hbd
    · exact encCt_empty_le hbd
    · exact cmuxTreeResidues_enc_le d q b_out ℓ_out B _ cur hb hbd

private def opToSum :
    ArrayOpResidues → ((List ℕ × ℕ) × (List ℕ × List ℕ)) ⊕ ((List ℕ × ℕ) × (List ℕ × ℕ))
  | .write i v => .inl (i, v)
  | .copy s d => .inr (s, d)

/-- `tfheArrayExecResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out` and
binary `k` (capped at `arr.length`) and remaining scalar parameters. -/
@[fun_prop]
theorem computableInPolyTime_tfheArrayExecResidues {α : Type} {enc : α ↪ List Bool}
    {d q k b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ops : α → List ArrayOpResidues} {arr : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hops : ComputableInPolyTime ops enc (encList encArrayOpResidues))
    (harr : ComputableInPolyTime arr enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => tfheArrayExecResidues (d x) (q x) (k x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (ops x) (arr x))
      enc (encList encCtResidues) := by
  let encOp := encSum (encProd encLWECtResidues encCtResidues)
    (encProd encLWECtResidues encLWECtResidues)
  have hops' : ComputableInPolyTime (fun x => (ops x).map opToSum) enc (encList encOp) :=
    hops.of_enc_eq fun x => (List.flatMap_map _ _ _).trans
      (congrArg (List.flatMap · (ops x)) (funext fun op => by cases op <;> rfl))
  let B x := (encList encCtResidues (arr x)).length +
    (encList encOp ((ops x).map opToSum)).length + (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hopsB := hops'.polyBounded_length
  have harrB := harr.polyBounded_length
  refine (ComputableInPolyTime.foldlWith_inv (encA := encOp) (encL := encList encOp)
    (encB := encList encCtResidues)
    (par := fun x => (((d x, q x), (k x, b_br x)),
      ((b_pf x, b_out x), ((ℓ_br x, ℓ_pf x), ((ℓ_out x, (b_ks x, ℓ_ks x)), (cbk x, ksk x))))))
    (list := fun x => (ops x).map opToSum) (init := arr)
    (step := fun (((d0, q0), (k0, bbr)), ((bpf, bout), ((lbr, lpf),
        ((lout, (bks, lks)), (cbk0, ksk0))))) cur op => match op with
      | .inl (i, v) =>
          tfheArrayWriteResidues d0 q0 k0 bbr bpf bout lbr lpf lout bks lks cbk0 ksk0 cur i v
      | .inr (s, t) =>
          tfheArrayWriteResidues d0 q0 k0 bbr bpf bout lbr lpf lout bks lks cbk0 ksk0 cur t
            (tfheArrayReadResidues d0 q0 k0 bbr bpf bout lbr lpf lout bks lks cbk0 ksk0 cur s))
    (by realize_ppt) hops' harr (by realize_ppt)
    (fun x cur => cur.length = (arr x).length ∧ ∀ c ∈ cur, (encCtResidues c).length ≤ B x)
    (fun _ => ⟨rfl, fun _ hc => (Nat.le_trans (Nat.le_mul_of_pos_left _ two_pos)
      (Nat.le_of_succ_le (length_two_encElem_le_encList encCtResidues hc))).trans
        (Nat.le_add_right_of_le (Nat.le_add_right _ _))⟩)
    (fun x cur op hop ⟨hlen, hb⟩ =>
      let hs := tfheArrayExec_step_bounds (d x) (q x) (k x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (B x) (cbk x) (ksk x) cur op hb
        ((Nat.le_trans (Nat.le_mul_of_pos_left _ two_pos)
          (Nat.le_of_succ_le (length_two_encElem_le_encList encOp hop))).trans
            (Nat.le_add_right_of_le (Nat.le_add_left _ _))) (Nat.le_add_left _ _)
      ⟨hs.1.trans hlen, hs.2⟩)
    (size := fun x => (encList encCtResidues (arr x)).length * (2 * B x + 1)) (by growth_poly)
    (fun x _ ⟨hlen, hb⟩ => length_encList_le_mul encCtResidues
      (hlen.le.trans (Cslib.Encoding.length_le_length_encList encCtResidues (arr x))) hb)).of_enc_eq
    fun x => congrArg (encList encCtResidues) (by
      rw [tfheArrayExecResidues, List.foldl_map]
      exact congrArg (List.foldl · (arr x) (ops x)) (funext fun _ => funext fun op => by
        cases op <;> rfl))

/-! ### 4. Concrete Active, Boundary, and Separation Witnesses -/

-- Non-degenerate active example (`k = 1`, 2 slots, `d = 2, n = 1, q = 17, b_* = 2, ℓ_* = 2`)
-- verifying all `*_eq` theorems and pinning computed outputs via `decide +kernel`.
private example :
    let p (c0 c1 : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![c0, c1]
    let e (c0 c1 : ℕ) : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![c0, c1]
    let S : Negacyclic (ZMod 17) 2 := p 1 3
    let sIn : Fin 1 → Bool := ![true]
    let mkKSK (t a0 a1 : Negacyclic (ZMod 17) 2) (err : Negacyclic ℤ 2) :
        KeySwitchKey 2 17 2 :=
      ⟨fun j =>
        let a := if j.val = 0 then a0 else a1
        ⟨a, a * S + (2 ^ (j.val * 2) : ZMod 17) • t + castPoly err⟩⟩
    let mkPFKS (out : Negacyclic (ZMod 17) 2) : PrivFuncKSKey 2 2 17 2 :=
      { maskKeys := fun i => mkKSK (S.coeffs i • out) (p 1 0) (p 2 1) (e 0 1)
        bodyKey := mkKSK out (p 0 1) (p 1 2) (e 1 0) }
    let cbk : CircuitBootKey 1 2 17 2 2 :=
      { bk := fun _ => ⟨(mkKSK (-S) (p 1 2) (p 3 1) (e 1 0)).entries,
          (mkKSK 1 (p 2 1) (p 1 3) (e 0 1)).entries⟩
        pfksMask := mkPFKS (-S)
        pfksBody := mkPFKS 1 }
    let ksk : LWEKeySwitchKey 2 1 17 2 :=
      ⟨fun j r =>
        let m : Fin 1 → ZMod 17 := fun _ => ((j.val + r.val + 1 : ℕ) : ZMod 17)
        ⟨m, m ⬝ᵥ binarySecret 17 sIn + (2 ^ (r.val * 2) : ZMod 17) * S.coeffs j + 1⟩⟩
    let arr : Vector (Ciphertext 2 17) 2 := #v[⟨p 2 5, p 1 9⟩, ⟨p 3 4, p 7 2⟩]
    let ctIdx : LWECiphertext 1 17 := ⟨![5], 7⟩
    let ctDst : LWECiphertext 1 17 := ⟨![3], 11⟩
    let ctVal : Ciphertext 2 17 := ⟨p 1 6, p 4 8⟩
    let ops : List (ArrayOp 1 2 17) := [.write ctIdx ctVal, .copy ctIdx ctDst]
    let expectedSels := [([([0, 1], [14, 15]), ([11, 3], [5, 13])],
      [([0, 1], [16, 1]), ([11, 3], [5, 13])])]
    let expectedRd := ([5, 16], [7, 13])
    let expectedWr := [([16, 1], [13, 12]), ([11, 4], [15, 5])]
    let expectedEx := [([15, 4], [1, 3]), ([7, 15], [13, 0])]
    (tfheIndexSelectorsResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (lweCtResidues ctIdx) =
        (List.ofFn fun r : Fin 1 =>
          rgswResidues (tfheIndexSelectors 1 2 2 2 2 2 cbk ksk ctIdx)[r.val]) ∧
      tfheIndexSelectorsResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (lweCtResidues ctIdx) = expectedSels) ∧
    (tfheArrayReadResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (List.ofFn fun j : Fin 2 => ctResidues arr[j.val])
        (lweCtResidues ctIdx) =
        ctResidues (tfheArrayRead 1 2 2 2 2 2 cbk ksk arr ctIdx) ∧
      tfheArrayReadResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (List.ofFn fun j : Fin 2 => ctResidues arr[j.val])
        (lweCtResidues ctIdx) = expectedRd) ∧
    (tfheArrayWriteResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (List.ofFn fun j : Fin 2 => ctResidues arr[j.val])
        (lweCtResidues ctIdx) (ctResidues ctVal) =
        (List.ofFn fun j : Fin 2 =>
          ctResidues (tfheArrayWrite 1 2 2 2 2 2 cbk ksk arr ctIdx ctVal)[j.val]) ∧
      tfheArrayWriteResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (List.ofFn fun j : Fin 2 => ctResidues arr[j.val])
        (lweCtResidues ctIdx) (ctResidues ctVal) = expectedWr) ∧
    (tfheArrayExecResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr[j.val]) =
        (List.ofFn fun j : Fin 2 =>
          ctResidues (tfheArrayExec 1 2 2 2 2 2 cbk ksk ops arr)[j.val]) ∧
      tfheArrayExecResidues 2 17 1 2 2 2 2 2 2 2 2 (circuitBootKeyResidues cbk)
        (lweKSKResidues ksk) (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr[j.val]) = expectedEx) := by
  intro p e S sIn mkKSK mkPFKS cbk ksk arr ctIdx ctDst ctVal ops _ _ _ _
  have hodd : Odd 17 := ⟨8, by decide⟩
  exact ⟨⟨tfheIndexSelectorsResidues_eq 1 2 2 2 2 2 (fun _ => by decide)
      (fun _ _ _ _ => hodd) cbk ksk ctIdx, by decide +kernel⟩,
    ⟨tfheArrayReadResidues_eq 1 2 2 2 2 2 (fun _ _ _ => by decide)
      (fun _ _ _ _ _ => hodd) cbk ksk arr ctIdx, by decide +kernel⟩,
    ⟨tfheArrayWriteResidues_eq 1 2 2 2 2 2 (fun _ _ _ => by decide)
      (fun _ _ _ _ _ => hodd) cbk ksk arr ctIdx ctVal, by decide +kernel⟩,
    ⟨tfheArrayExecResidues_eq 1 2 2 2 2 2 cbk ksk ops (fun _ _ _ _ => by decide)
      (fun _ _ _ _ _ _ => hodd) arr, by decide +kernel⟩⟩

-- Boundary agreements (`k = 0`, `ops = []`, `q = 1`, `ℓ_out = 0`, `b_out = 0`) and concrete `≠`
-- separations for `0 < q` at `q = 0`.
private example :
    let zcbk (q ℓ_br ℓ_pf : ℕ) : CircuitBootKey 0 1 q ℓ_br ℓ_pf :=
      ⟨Fin.elim0, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let zksk (q ℓ_ks : ℕ) : LWEKeySwitchKey 1 0 q ℓ_ks := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    let ct0 (q : ℕ) : Ciphertext 1 q := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let ct1 (q : ℕ) : Ciphertext 1 q := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
    let ct2 (q : ℕ) : Ciphertext 1 q := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![2]⟩
    let idx0 (q : ℕ) : LWECiphertext 0 q := ⟨Fin.elim0, 0⟩
    let arr0 : Vector (Ciphertext 1 0) 2 := #v[ct0 0, ct1 0]
    let ops0 : List (ArrayOp 0 1 0) := [.write (idx0 0) (ct2 0)]
    -- Boundary agreements
    (tfheIndexSelectorsResidues 1 0 0 0 0 0 0 0 0 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (lweCtResidues (idx0 0)) =
      List.ofFn fun r : Fin 0 =>
        rgswResidues (tfheIndexSelectors 0 0 0 0 0 0 (zcbk 0 0 0) (zksk 0 0) (idx0 0))[r.val]) ∧
    (tfheArrayExecResidues 1 0 1 0 0 0 0 0 0 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (([] : List (ArrayOp 0 1 0)).map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr0[j.val]) =
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayExec 1 0 0 0 0 0 (zcbk 0 0 0) (zksk 0 0) [] arr0)[j.val]) ∧
    (tfheArrayWriteResidues 1 0 1 0 0 0 0 0 0 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (List.ofFn fun j : Fin 2 => ctResidues arr0[j.val])
        (lweCtResidues (idx0 0)) (ctResidues (ct2 0)) =
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayWrite 1 0 0 0 0 0 (zcbk 0 0 0) (zksk 0 0) arr0 (idx0 0)
          (ct2 0))[j.val]) ∧
    (tfheArrayReadResidues 1 1 1 0 0 1 0 0 1 0 0 (circuitBootKeyResidues (zcbk 1 0 0))
        (lweKSKResidues (zksk 1 0))
        (List.ofFn fun j : Fin 2 => ctResidues (#v[ct0 1, ct0 1])[j.val])
        (lweCtResidues (idx0 1)) =
      ctResidues (tfheArrayRead 1 0 0 1 1 0 (zcbk 1 0 0) (zksk 1 0) #v[ct0 1, ct0 1] (idx0 1))) ∧
    -- `q = 0` separations
    (tfheIndexSelectorsResidues 1 0 1 0 0 0 0 0 0 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (lweCtResidues (idx0 0)) ≠
      List.ofFn fun r : Fin 1 =>
        rgswResidues (tfheIndexSelectors 1 0 0 0 0 0 (zcbk 0 0 0) (zksk 0 0) (idx0 0))[r.val]) ∧
    (tfheArrayReadResidues 1 0 1 0 0 1 0 0 1 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (List.ofFn fun j : Fin 2 => ctResidues arr0[j.val])
        (lweCtResidues (idx0 0)) ≠
      ctResidues (tfheArrayRead 1 0 0 1 1 0 (zcbk 0 0 0) (zksk 0 0) arr0 (idx0 0))) ∧
    (tfheArrayWriteResidues 1 0 1 0 0 1 0 0 1 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (List.ofFn fun j : Fin 2 => ctResidues arr0[j.val])
        (lweCtResidues (idx0 0)) (ctResidues (ct2 0)) ≠
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayWrite 1 0 0 1 1 0 (zcbk 0 0 0) (zksk 0 0) arr0 (idx0 0)
          (ct2 0))[j.val]) ∧
    (tfheArrayExecResidues 1 0 1 0 0 1 0 0 1 0 0 (circuitBootKeyResidues (zcbk 0 0 0))
        (lweKSKResidues (zksk 0 0)) (ops0.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr0[j.val]) ≠
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayExec 1 0 0 1 1 0 (zcbk 0 0 0) (zksk 0 0) ops0 arr0)[j.val]) := by
  intro zcbk zksk ct0 ct1 ct2 idx0 arr0 ops0
  have hodd1 : Odd 1 := ⟨0, by decide⟩
  refine ⟨tfheIndexSelectorsResidues_eq 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h)
      (zcbk 0 0 0) (zksk 0 0) (idx0 0),
    tfheArrayExecResidues_eq 1 0 0 0 0 0 (zcbk 0 0 0) (zksk 0 0) []
      (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) arr0,
    tfheArrayWriteResidues_eq 1 0 0 0 0 0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      (zcbk 0 0 0) (zksk 0 0) arr0 (idx0 0) (ct2 0),
    tfheArrayReadResidues_eq 1 0 0 1 1 0 (fun _ _ _ => by decide) (fun _ _ _ _ _ => hodd1)
      (zcbk 1 0 0) (zksk 1 0) #v[ct0 1, ct0 1] (idx0 1),
    ?_, ?_, ?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp [tfheIndexSelectorsResidues, extractBitsResidues] at hl
  · intro h
    have hl := congrArg (fun p => p.1.length) h
    simp [tfheArrayReadResidues, ctResidues, polyResidues] at hl
  · intro h
    have hl := congrArg (fun l => (l.headD ([], [])).1.length) h
    simp [tfheArrayWriteResidues, ctResidues, polyResidues] at hl
  · intro h
    have hl := congrArg (fun l => (l.headD ([], [])).1.length) h
    simp [tfheArrayExecResidues, ops0, arrayOpResidues, tfheArrayWriteResidues,
      ctResidues, polyResidues] at hl

-- Shared selector witness at even `q = 6` (`(2 : ZMod 6)⁻¹ = 1` vs `(6 + 1) / 2 = 3`).
private theorem q6_sel_eq :
    let zksk : LWEKeySwitchKey 1 0 6 0 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    let idx0 : LWECiphertext 0 6 := ⟨Fin.elim0, 0⟩
    let cbk6 : CircuitBootKey 0 1 6 0 1 :=
      ⟨Fin.elim0, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, Negacyclic.ofCoeffs ![1]⟩⟩⟩⟩
    rgswResidues (tfheIndexSelectors 1 0 2 2 1 0 cbk6 zksk idx0)[0] =
      ([([0], [0])], [([0], [2])]) := by
  intro zksk idx0 cbk6
  have hinv6 : (2 : ZMod 6)⁻¹ = 1 := by
    change (Nat.gcdA 2 6 : ZMod 6) = 1
    exact congrArg Int.cast (show (Nat.xgcd 2 6).1 = 1 by decide +kernel)
  have hms0 (c : ZMod 6) (h0 : lweModSwitchResidues 6 (2 * 1) ([], c.val) = ([], 0)) :
      lweModSwitch (2 * 1) (⟨Fin.elim0, c⟩ : LWECiphertext 0 6) = ⟨Fin.elim0, 0⟩ :=
    LWECiphertext.ext (funext fun i => i.elim0) (ZMod.val_injective (2 * 1) (by
      simpa [lweCtResidues] using congrArg Prod.snd
        ((lweModSwitchResidues_eq (q' := 2 * 1) (⟨Fin.elim0, c⟩ : LWECiphertext 0 6)).symm.trans
          h0)))
  have hbr6 (b : ZMod 2) (tv : Negacyclic (ZMod 6) 1) :
      ctResidues (blindRotate 0 cbk6.bk Fin.elim0 b tv) =
        ctResidues ⟨0, Negacyclic.negacyclicMonomial (2 - b.val) * tv⟩ := by
    rw [← blindRotateResidues_eq]
    change blindRotateResidues 1 6 0 0 [] [] b.val (polyResidues tv.coeffs) = _
    rw [blindRotateResidues, blindRotateAccResidues, blindRotateAccWithResidues,
      ite_eq_right (by decide), List.zip_nil_right, List.foldl_nil,
      ← polyResidues_zero (d := 1) (q := 6), ← Negacyclic.coeffs_zero,
      show (polyResidues (0 : Negacyclic (ZMod 6) 1).coeffs, polyResidues tv.coeffs) =
        ctResidues ⟨0, tv⟩ from rfl, Nat.mod_eq_of_lt (ZMod.val_lt b), ctMonomialMulResidues_eq]
    simp [Ciphertext.mulConst]
  have hbit6 : extractBits 1 0 0 cbk6.bk zksk idx0 0 = ⟨Fin.elim0, 1⟩ :=
    LWECiphertext.ext (funext fun i => i.elim0) (ZMod.val_injective 6 (by
      have hres1 : lweCtResidues (extractBits 1 0 0 cbk6.bk zksk idx0 0) = ([], 1) := by
        change lweCtResidues (extractBitStep 1 0 0 0 cbk6.bk zksk idx0).1 = ([], 1)
        unfold extractBitStep
        dsimp only
        rw [show (2 ^ (1 - 1 - 0) : ZMod 6) • idx0.mask = Fin.elim0 from funext fun i => i.elim0,
          show (2 ^ (1 - 1 - 0) : ZMod 6) • idx0.body = 0 by simp [idx0],
          hms0 (0 - (6 / 4 : ℕ)) (by decide +kernel), ← lweKeySwitchResidues_eq,
          ← sampleExtractResidues_eq, hbr6]
        decide +kernel
      simpa [lweCtResidues, show (1 : ZMod 6).val = 1 by decide] using congrArg Prod.snd hres1))
  rw [show (tfheIndexSelectors 1 0 2 2 1 0 cbk6 zksk idx0)[0] =
      circuitBootstrap 0 2 2 1 cbk6 ⟨Fin.elim0, 1⟩ by
    simp only [tfheIndexSelectors, Vector.getElem_ofFn, materializeLWECt_eq,
      show extractBits 1 0 0 cbk6.bk zksk idx0 ⟨0, by decide⟩ = ⟨Fin.elim0, 1⟩ from hbit6]
    ext j <;> simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn,
      materializeCiphertext_eq] <;>
      exact congrFun (congrArg Negacyclic.coeffs
        (congrArg _ (congrArg _ (Fin.ext (by omega))))) _]
  unfold circuitBootstrap
  dsimp only [rgswResidues]
  have hrow : lweCtResidues
      (let lwe := sampleExtract (blindRotate 0 cbk6.bk Fin.elim0 0 (testPoly (constSignLUT 1 6 1)))
       ⟨lwe.mask, lwe.body + 1⟩) = ([0], 2) := by
    let se := sampleExtract (blindRotate 0 cbk6.bk Fin.elim0 0 (testPoly (constSignLUT 1 6 1)))
    have hse : lweCtResidues se = ([0], 1) := by
      rw [← sampleExtractResidues_eq, hbr6]
      decide +kernel
    rw [show lweCtResidues ⟨se.mask, se.body + 1⟩ =
        ((lweCtResidues se).1, ((lweCtResidues se).2 + (1 : ZMod 6).val) % 6) by
      simp [lweCtResidues, ZMod.val_add], hse]
    decide
  rw [hms0 1 (by decide +kernel)]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.val_zero, zero_mul, pow_zero,
    mul_one, hinv6]
  rw [← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide) cbk6.pfksMask,
    ← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide) cbk6.pfksBody, hrow]
  decide +kernel

-- Concrete `≠` separations for `Odd q` at `q = 6` (`tfheIndexSelectors` and `tfheArrayRead`).
private example :
    let zksk : LWEKeySwitchKey 1 0 6 0 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    let idx0 : LWECiphertext 0 6 := ⟨Fin.elim0, 0⟩
    let cbk6 : CircuitBootKey 0 1 6 0 1 :=
      ⟨Fin.elim0, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, Negacyclic.ofCoeffs ![1]⟩⟩⟩⟩
    let arr6 : Vector (Ciphertext 1 6) 2 :=
      #v[⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![2]⟩,
        ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![3]⟩]
    (tfheIndexSelectorsResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (lweCtResidues idx0) ≠
      List.ofFn fun r : Fin 1 =>
        rgswResidues (tfheIndexSelectors 1 0 2 2 1 0 cbk6 zksk idx0)[r.val]) ∧
    (tfheArrayReadResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val])
        (lweCtResidues idx0) ≠
      ctResidues (tfheArrayRead 1 0 2 2 1 0 cbk6 zksk arr6 idx0)) := by
  intro zksk idx0 cbk6 arr6
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hres : tfheIndexSelectorsResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (lweCtResidues idx0) =
        [([([0], [0])], [([0], [0])])] := by decide +kernel
    rw [hres, List.ofFn_succ, List.ofFn_zero] at h
    simp only [Fin.isValue, Fin.val_zero] at h
    rw [q6_sel_eq] at h
    exact absurd h (by decide)
  · have hres : tfheArrayReadResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val])
        (lweCtResidues idx0) = ([0], [2]) := by decide +kernel
    rw [hres, tfheArrayRead, tfheArrayReadWith, materializeCiphertext_eq, cmuxTree, cmuxTree,
      ← rgswCMuxResidues_eq] at h
    simp only [Fin.isValue, Fin.val_zero] at h
    rw [q6_sel_eq] at h
    exact absurd h (by decide)

-- Concrete `≠` separations for `Odd q` at `q = 6` (`tfheArrayWrite` and `tfheArrayExec`).
private example :
    let zksk : LWEKeySwitchKey 1 0 6 0 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    let ct1 : Ciphertext 1 6 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
    let idx0 : LWECiphertext 0 6 := ⟨Fin.elim0, 0⟩
    let cbk6 : CircuitBootKey 0 1 6 0 1 :=
      ⟨Fin.elim0, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, Negacyclic.ofCoeffs ![1]⟩⟩⟩⟩
    let arr6 : Vector (Ciphertext 1 6) 2 :=
      #v[⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![2]⟩,
        ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![3]⟩]
    let ops6 : List (ArrayOp 0 1 6) := [.write idx0 ct1]
    (tfheArrayWriteResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val])
        (lweCtResidues idx0) (ctResidues ct1) ≠
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayWrite 1 0 2 2 1 0 cbk6 zksk arr6 idx0 ct1)[j.val]) ∧
    (tfheArrayExecResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (ops6.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val]) ≠
      List.ofFn fun j : Fin 2 =>
        ctResidues (tfheArrayExec 1 0 2 2 1 0 cbk6 zksk ops6 arr6)[j.val]) := by
  intro zksk ct1 idx0 cbk6 arr6 ops6
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hres : tfheArrayWriteResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val])
        (lweCtResidues idx0) (ctResidues ct1) =
        [([0], [1]), ([0], [3])] := by decide +kernel
    have h0 := congrArg (fun l => l.headD ([], [])) h
    rw [hres, List.ofFn_succ, List.headD_cons, tfheArrayWrite, tfheArrayWriteWith,
      Vector.getElem_ofFn, tfheSlotCondUpdate, Fin.foldl_succ_last, Fin.foldl_zero] at h0
    simp only [Fin.val_zero, Fin.val_last, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
      materializeCiphertext_eq] at h0
    rw [← rgswCMuxResidues_eq, q6_sel_eq] at h0
    exact absurd h0 (by decide)
  · have hres : tfheArrayExecResidues 1 6 1 0 2 2 0 1 1 0 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues zksk) (ops6.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr6[j.val]) =
        [([0], [1]), ([0], [3])] := by decide +kernel
    have h0 := congrArg (fun l => l.headD ([], [])) h
    rw [hres, List.ofFn_succ, List.headD_cons, tfheArrayExec, tfheArrayExec, tfheArrayWrite,
      tfheArrayWriteWith, Vector.getElem_ofFn, tfheSlotCondUpdate, Fin.foldl_succ_last,
      Fin.foldl_zero] at h0
    simp only [Fin.val_zero, Fin.val_last, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
      materializeCiphertext_eq] at h0
    rw [← rgswCMuxResidues_eq, q6_sel_eq] at h0
    exact absurd h0 (by decide +kernel)

end Cslib.Crypto.RLWE.TFHE
