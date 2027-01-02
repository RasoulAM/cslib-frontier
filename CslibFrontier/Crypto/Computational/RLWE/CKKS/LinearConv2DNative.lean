/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Conv2D
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2DNative
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Native Polytime Packed CKKS BSGS Linear Transforms and 2D Convolution

Composes `RLWE.bsgsDiagResidues` (`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`),
`SlotBatching.slotConv2DResidues`
(`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNative.lean`),
`RLWE.ctModSwitchResidues` (`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`),
and `CKKS.ckksEncryptResidues` / `CKKS.ckksDecryptIntResidues`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`) into eight total residue-list
pipelines for packed CKKS baby-step / giant-step (BSGS) diagonal linear transforms and depth-0
one-sided zero-padded 2D cross-correlation, together with exact semantic equivalences, generalized
`(Δ : ℝ)` `CKKS.decrypt` bridges, end-to-end complex-slot approximate error bounds, and eight
unconditional `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b]):

1. **Named `enc_structure` configuration bundles** (`CKKSBsgsConfigResidues`,
   `CKKSSlotConv2DConfigResidues`): package gadget parameters, evaluation keys, and diagonal or
   mask tables with binary encodings (`encNat`, `encList encKeySwitchKeyResidues`,
   `encList encIntPolyList`) and canonical projections (`ckksBsgsConfigResidues`,
   `ckksSlotConv2DConfigResidues`).
2. **BSGS linear pipelines (4 evaluators)** (`ckksBsgsDiagRescaleResidues`,
   `ckksBsgsDiagDecryptIntResidues`, `ckksBsgsDiagRescaleDecryptIntResidues`,
   `ckksBsgsDiagEncryptEvalDecryptResidues`): exact residue equivalences (unconditional for all
   three rescaled pipelines; guarded by `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` for unrescaled decryption),
   `(Δ : ℝ)` `CKKS.decrypt` bridges, and exact/approximate complex-slot error bounds chaining
   `CKKS.bsgsDiag_phase_and_error_le`, `CKKS.bsgsDiag_approx_phase_and_error_le`,
   `CKKS.rescale_phase_error_le`, `CKKS.abs_coeffs_int_le_of_embedInt`, and
   `CKKS.norm_decode_sub_le`.
3. **2D cross-correlation pipelines (4 evaluators)** (`ckksSlotConv2DRescaleResidues`,
   `ckksSlotConv2DDecryptIntResidues`, `ckksSlotConv2DRescaleDecryptIntResidues`,
   `ckksSlotConv2DEncryptEvalDecryptResidues`): exact residue equivalences (unconditional for all
   three rescaled pipelines; guarded by `slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q` for
   unrescaled decryption), `(Δ : ℝ)` `CKKS.decrypt` bridges, and unrescaled/rescaled complex-slot
   error bounds chaining `CKKS.decrypt_slotConv2D_ckks_error_le` and
   `CKKS.decrypt_rescale_slotConv2D_ckks_error_le`.
4. **Uniform polynomial-time certificates**: eight unconditional `@[fun_prop]`
   `ComputableInPolyTime` theorems encoding only the ring degree `d` in unary (`encUnary`), with
   `q`, `q'`, `b`, `ℓ`, `H`, `W`, keys, diagonals/masks, ciphertexts, secret keys, encryption
   masks, and signed messages/errors all encoded in binary.

## Scope

* All eight native evaluators operate purely on `List ℕ` / `List ℤ` residue representations and
  rely on `CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNative.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean` with no duplicated arithmetic kernels
  or encoding abbreviations.
* The polynomial-time certificates cover residue-list evaluation and **centered integer
  decryption** (`ckksDecryptIntResidues`, outputting `List ℤ` via `encList encIntBin`), NOT
  complex-slot decoding. `CKKS.decode` and `CKKS.encode` are `noncomputable` functions over `ℂ`
  outside the computable word layer; the `decode_*_eq_decrypt` and `decode_*_error_le` theorems
  bridge the native integer output to `CKKS.decrypt`.
* On `q = 0`, `bsgsDiagResidues` followed by `ctModSwitchResidues 0 q'` and
  `slotConv2DResidues` followed by `ctModSwitchResidues 0 q'` both collapse to
  `(List.replicate d 0, List.replicate d 0)`, matching `CKKS.rescale 0 q' ct = ⟨0, 0⟩`. On
  `q' = 0` or `q' = 1`, all rescaled pipelines collapse to zero residues (or `List.replicate d 0`
  after decryption). Unrescaled decryption requires `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (BSGS) or
  `slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q` (2D convolution), and the unrescaled
  `decode_*_eq_decrypt` bridges additionally gate on `1 ≤ m → Δ ≠ 0 →`.
* Concrete non-degenerate and boundary regression witnesses live in
  `CslibFrontierTests.Crypto.CKKS`. No security, sampling, hardness, or
  asymptotic compiled-runtime claim is made.

Registered in `CslibFrontierResults.Entries.CKKSLinearConv2DNative`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSBsgsConfigResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSBsgsConfigResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsConfigResidues`: BSGS gadget, rotation-key, and pre-rotated
  diagonal bundle, its `enc_structure` encoding, and canonical projection.
* `Cslib.Crypto.RLWE.CKKS.CKKSSlotConv2DConfigResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSSlotConv2DConfigResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DConfigResidues`: 2D convolution gadget, grid dimensions,
  rotation-key, and mask bundle, its `enc_structure` encoding, and canonical projection.
* `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagRescaleDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagEncryptEvalDecryptResidues`: four native BSGS linear
  transform pipelines.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DRescaleDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DEncryptEvalDecryptResidues`: four native 2D zero-padded
  cross-correlation pipelines.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagRescaleDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBsgsDiagEncryptEvalDecryptResidues_eq`: exact residue equivalences
  for the four BSGS pipelines.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagDecryptIntResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagRescaleDecryptIntResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagEncryptEvalDecryptResidues_eq_decrypt`: generalized
  `(Δ : ℝ)` `CKKS.decrypt` bridges for BSGS.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagDecryptIntResidues_approx_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBsgsDiagRescaleDecryptIntResidues_approx_error_le`:
  end-to-end complex-slot error bounds for exact, approximate, and rescaled native BSGS linear
  transforms.
* `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DRescaleDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksSlotConv2DEncryptEvalDecryptResidues_eq`: exact residue equivalences
  for the four 2D cross-correlation pipelines.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksSlotConv2DDecryptIntResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksSlotConv2DRescaleDecryptIntResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksSlotConv2DEncryptEvalDecryptResidues_eq_decrypt`: generalized
  `(Δ : ℝ)` `CKKS.decrypt` bridges for 2D cross-correlation.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksSlotConv2DDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksSlotConv2DRescaleDecryptIntResidues_error_le`: end-to-end
  complex-slot error bounds for unrescaled and rescaled native 2D cross-correlation.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBsgsDiagRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBsgsDiagDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBsgsDiagRescaleDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBsgsDiagEncryptEvalDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSlotConv2DRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSlotConv2DDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSlotConv2DRescaleDecryptIntResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSlotConv2DEncryptEvalDecryptResidues`: eight
  unconditional `@[fun_prop]` polynomial-time Turing machine certificates (only `d` unary).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360--384, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409--437, Springer, 2017.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465--482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850--867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Turing.MultiTapeTM
open scoped _root_.Matrix

/-! ### 1. Named Native Configuration Records and `enc_structure` Encodings -/

/-- Native residue-list configuration bundle for BSGS diagonal linear transforms: gadget
parameters `(b, ℓ)`, baby/giant rotation keys, and pre-rotated signed integer diagonals. -/
@[ext] structure CKKSBsgsConfigResidues where
  /-- Base-`2 ^ b` gadget decomposition bit-width. -/
  b : ℕ
  /-- Gadget digit count. -/
  ℓ : ℕ
  /-- Baby-step Galois rotation keys using `kskFamilyResidues`. -/
  babyKeys : List (List (List ℕ × List ℕ))
  /-- Giant-step Galois rotation keys using `kskFamilyResidues`. -/
  giantKeys : List (List (List ℕ × List ℕ))
  /-- Pre-rotated signed integer diagonal polynomials indexed by `(i, j)`. -/
  preDiags : List (List (List ℤ))
  deriving DecidableEq

/-- Binary encoding of `CKKSBsgsConfigResidues` via `enc_structure`. -/
enc_structure encCKKSBsgsConfigResidues : CKKSBsgsConfigResidues where
  b : encNat, ℓ : encNat,
  babyKeys : (encList encKeySwitchKeyResidues),
  giantKeys : (encList encKeySwitchKeyResidues),
  preDiags : (encList encIntPolyList)

/-- Canonical residue projection of BSGS parameters, keys, and pre-rotated integer diagonals. -/
@[expose] def ckksBsgsConfigResidues {d q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey d q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey d q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ d) : CKKSBsgsConfigResidues :=
  ⟨b, ℓ, kskFamilyResidues babyKeys, kskFamilyResidues giantKeys,
    List.ofFn fun i => List.ofFn fun j => List.ofFn (preDiag i j).coeffs⟩

/-- Native residue-list configuration bundle for depth-0 packed 2D zero-padded cross-correlation:
gadget parameters `(b, ℓ)`, grid dimensions `(H, W)`, rotation keys, and signed integer masks. -/
@[ext] structure CKKSSlotConv2DConfigResidues where
  /-- Base-`2 ^ b` gadget decomposition bit-width. -/
  b : ℕ
  /-- Gadget digit count. -/
  ℓ : ℕ
  /-- Image height `H`. -/
  H : ℕ
  /-- Image width `W`. -/
  W : ℕ
  /-- Galois rotation keys indexed by kernel offsets `(dr, dc)`. -/
  rotKeys : List (List (List (List ℕ × List ℕ)))
  /-- Signed integer mask polynomials indexed by kernel offsets `(dr, dc)`. -/
  masks : List (List (List ℤ))
  deriving DecidableEq

/-- Binary encoding of `CKKSSlotConv2DConfigResidues` via `enc_structure`. -/
enc_structure encCKKSSlotConv2DConfigResidues : CKKSSlotConv2DConfigResidues where
  b : encNat, ℓ : encNat, H : encNat, W : encNat,
  rotKeys : (encList (encList encKeySwitchKeyResidues)),
  masks : (encList encIntPolyList)

/-- Canonical residue projection of 2D convolution parameters, rotation keys, and masks. -/
@[expose] def ckksSlotConv2DConfigResidues {d q ℓ kH kW : ℕ} (b H W : ℕ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey d q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ d) : CKKSSlotConv2DConfigResidues :=
  ⟨b, ℓ, H, W,
    List.ofFn fun dr => kskFamilyResidues (rotKeys dr),
    List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs⟩

/-! ### 2. Native BSGS Linear and 2D Cross-Correlation Pipelines -/

/-- Native BSGS diagonal linear transform followed by ciphertext rescaling `q → q'`. -/
@[expose] def ckksBsgsDiagRescaleResidues (d q q' : ℕ) (cfg : CKKSBsgsConfigResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctModSwitchResidues q q'
    (bsgsDiagResidues d q cfg.b cfg.ℓ cfg.babyKeys cfg.giantKeys cfg.preDiags ct)

/-- Native BSGS diagonal linear transform followed by centered integer decryption at modulus `q`. -/
@[expose] def ckksBsgsDiagDecryptIntResidues (d q : ℕ) (cfg : CKKSBsgsConfigResidues)
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℤ :=
  ckksDecryptIntResidues d q s
    (bsgsDiagResidues d q cfg.b cfg.ℓ cfg.babyKeys cfg.giantKeys cfg.preDiags ct)

/-- Native BSGS diagonal linear transform with rescaling `q → q'` and centered integer decryption
at modulus `q'`. -/
@[expose] def ckksBsgsDiagRescaleDecryptIntResidues (d q q' : ℕ) (cfg : CKKSBsgsConfigResidues)
    (sOut : List ℕ) (ct : List ℕ × List ℕ) : List ℤ :=
  ckksDecryptIntResidues d q' sOut (ckksBsgsDiagRescaleResidues d q q' cfg ct)

/-- End-to-end native encrypt, BSGS linear transform, rescale `q → q'`, and centered integer
decryption pipeline. -/
@[expose] def ckksBsgsDiagEncryptEvalDecryptResidues (d q q' : ℕ) (cfg : CKKSBsgsConfigResidues)
    (sIn sOut a : List ℕ) (m e : List ℤ) : List ℤ :=
  ckksBsgsDiagRescaleDecryptIntResidues d q q' cfg sOut (ckksEncryptResidues d q sIn a m e)

/-- Native depth-0 packed 2D zero-padded cross-correlation followed by rescaling `q → q'`. -/
@[expose] def ckksSlotConv2DRescaleResidues (d q q' : ℕ) (cfg : CKKSSlotConv2DConfigResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctModSwitchResidues q q'
    (slotConv2DResidues d q cfg.b cfg.ℓ cfg.H cfg.W cfg.rotKeys cfg.masks ct)

/-- Native depth-0 packed 2D zero-padded cross-correlation followed by centered integer decryption
at modulus `q`. -/
@[expose] def ckksSlotConv2DDecryptIntResidues (d q : ℕ) (cfg : CKKSSlotConv2DConfigResidues)
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℤ :=
  ckksDecryptIntResidues d q s
    (slotConv2DResidues d q cfg.b cfg.ℓ cfg.H cfg.W cfg.rotKeys cfg.masks ct)

/-- Native depth-0 packed 2D zero-padded cross-correlation with rescaling `q → q'` and centered
integer decryption at modulus `q'`. -/
@[expose] def ckksSlotConv2DRescaleDecryptIntResidues (d q q' : ℕ)
    (cfg : CKKSSlotConv2DConfigResidues) (sOut : List ℕ) (ct : List ℕ × List ℕ) : List ℤ :=
  ckksDecryptIntResidues d q' sOut (ckksSlotConv2DRescaleResidues d q q' cfg ct)

/-- End-to-end native encrypt, 2D zero-padded cross-correlation, rescale `q → q'`, and centered
integer decryption pipeline. -/
@[expose] def ckksSlotConv2DEncryptEvalDecryptResidues (d q q' : ℕ)
    (cfg : CKKSSlotConv2DConfigResidues) (sIn sOut a : List ℕ) (m e : List ℤ) : List ℤ :=
  ckksSlotConv2DRescaleDecryptIntResidues d q q' cfg sOut (ckksEncryptResidues d q sIn a m e)

/-! ### 3. Exact Semantic Equivalences and `CKKS.decrypt` Bridges -/

private theorem centerLift_zero_list {d q : ℕ} (s : Negacyclic (ZMod q) d) :
    List.ofFn (centerLiftPoly ((0 : Ciphertext d q).phase s)).coeffs = List.replicate d 0 := by
  refine List.ext_getElem (by simp) fun _ _ _ => ?_
  simp [Ciphertext.phase_zero, coeffs_centerLiftPoly]

/-- `ckksBsgsDiagRescaleResidues` computes `ctResidues (CKKS.rescale q q' (bsgsDiag ...))`
unconditionally for all `m, q, q', b, ℓ, n₁, n₂ : ℕ` (including `q = 0`, `q' = 0`, `q = 1`,
`q' = 1`, `n₁ = 0`, and `n₂ = 0`). -/
theorem ckksBsgsDiagRescaleResidues_eq {m q q' ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    ckksBsgsDiagRescaleResidues (2 ^ m) q q'
        (ckksBsgsConfigResidues b babyKeys giantKeys preDiag) (ctResidues ct) =
      ctResidues (rescale q q' (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlen := bsgsDiagResidues_length (2 ^ m) 0 b ℓ (kskFamilyResidues babyKeys)
      (kskFamilyResidues giantKeys)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (preDiag i j).coeffs) (ctResidues ct)
    rw [ckksBsgsDiagRescaleResidues, ckksBsgsConfigResidues,
      ctModSwitchResidues_zero_collapse _ hlen.1 hlen.2 (Or.inl (Nat.zero_le 1)),
      rescale_eq_zero_of_le_one (Or.inl (by decide))]
    exact (ctResidues_zero (d := 2 ^ m) (q := q')).symm
  · rw [ckksBsgsDiagRescaleResidues, ckksBsgsConfigResidues,
      bsgsDiagResidues_eq b (fun _ _ => Nat.pos_of_ne_zero hq0), ctModSwitchResidues_eq,
      ciphertextModSwitch_eq_rescale]

/-- `ckksBsgsDiagDecryptIntResidues` computes `List.ofFn (centerLiftPoly ((bsgsDiag ...).phase s))`
whenever `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (empty `n₁ = 0` or `n₂ = 0` agree even at `q = 0`). -/
theorem ckksBsgsDiagDecryptIntResidues_eq {m q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    ckksBsgsDiagDecryptIntResidues (2 ^ m) q
        (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
        (polyResidues s.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly
        ((bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct).phase s)).coeffs := by
  by_cases hq0 : q = 0
  · have hn0 : n₁ = 0 ∨ n₂ = 0 := by
      by_contra h
      push Not at h
      exact (hq h.1 h.2).ne' hq0
    subst hq0
    have hbsgs := bsgsDiagResidues_eq b (fun h1 h2 => hn0.elim (absurd · h1) (absurd · h2))
      babyKeys giantKeys preDiag ct
    have hz : bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct = 0 := by
      rcases hn0 with rfl | rfl <;>
        · simp only [bsgsDiag, rotStep, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
            ↓reduceIte, Finset.sum_const_zero]
          rfl
    rw [ckksBsgsDiagDecryptIntResidues, ckksBsgsConfigResidues, hbsgs, hz, ctResidues_zero,
      ckksDecryptIntResidues_zero_pair, centerLift_zero_list]
  · rw [ckksBsgsDiagDecryptIntResidues, ckksBsgsConfigResidues, bsgsDiagResidues_eq b hq,
      ckksDecryptIntResidues_eq (fun _ => hq0)]

/-- `ckksBsgsDiagRescaleDecryptIntResidues` computes the centered integer decryption phase of
`CKKS.rescale q q' (bsgsDiag ...)` unconditionally for all `m, q, q', b, ℓ, n₁, n₂ : ℕ`. -/
theorem ckksBsgsDiagRescaleDecryptIntResidues_eq {m q q' ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (sOut : Negacyclic (ZMod q') (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    ckksBsgsDiagRescaleDecryptIntResidues (2 ^ m) q q'
        (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
        (polyResidues sOut.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly
        ((rescale q q' (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct)).phase sOut)).coeffs := by
  by_cases hq'0 : q' = 0
  · subst hq'0
    rw [ckksBsgsDiagRescaleDecryptIntResidues,
      ckksBsgsDiagRescaleResidues_eq b babyKeys giantKeys preDiag ct,
      rescale_eq_zero_of_le_one (Or.inr (by decide)),
      show (⟨0, 0⟩ : Ciphertext (2 ^ m) 0) = 0 from rfl, ctResidues_zero,
      ckksDecryptIntResidues_zero_pair, centerLift_zero_list]
  · rw [ckksBsgsDiagRescaleDecryptIntResidues,
      ckksBsgsDiagRescaleResidues_eq b babyKeys giantKeys preDiag ct,
      ckksDecryptIntResidues_eq (fun _ => hq'0)]

/-- `ckksBsgsDiagEncryptEvalDecryptResidues` computes the centered integer decryption phase of
`CKKS.rescale q q' (bsgsDiag ... (CKKS.encrypt sIn a msg err))` unconditionally for all
`m, q, q', b, ℓ, n₁, n₂ : ℕ`. -/
theorem ckksBsgsDiagEncryptEvalDecryptResidues_eq {m q q' ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (sIn a : Negacyclic (ZMod q) (2 ^ m)) (sOut : Negacyclic (ZMod q') (2 ^ m))
    (msg err : Negacyclic ℤ (2 ^ m)) :
    ckksBsgsDiagEncryptEvalDecryptResidues (2 ^ m) q q'
        (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
        (polyResidues sIn.coeffs) (polyResidues sOut.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn err.coeffs) =
      List.ofFn (centerLiftPoly ((rescale q q'
        (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag
          (encrypt sIn a msg err))).phase sOut)).coeffs := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlen := bsgsDiagResidues_length (2 ^ m) 0 b ℓ (kskFamilyResidues babyKeys)
      (kskFamilyResidues giantKeys)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (preDiag i j).coeffs)
      (ckksEncryptResidues (2 ^ m) 0 (polyResidues sIn.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn err.coeffs))
    rw [ckksBsgsDiagEncryptEvalDecryptResidues, ckksBsgsDiagRescaleDecryptIntResidues,
      ckksBsgsDiagRescaleResidues, ckksBsgsConfigResidues,
      ctModSwitchResidues_zero_collapse _ hlen.1 hlen.2 (Or.inl (Nat.zero_le 1)),
      ckksDecryptIntResidues_zero_pair, rescale_eq_zero_of_le_one (Or.inl (by decide))]
    exact (centerLift_zero_list sOut).symm
  · rw [ckksBsgsDiagEncryptEvalDecryptResidues, ckksEncryptResidues_eq (fun _ => hq0),
      ckksBsgsDiagRescaleDecryptIntResidues_eq]

/-- Decoding `ckksBsgsDiagDecryptIntResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt` whenever
`1 ≤ m → Δ ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`. -/
theorem decode_ckksBsgsDiagDecryptIntResidues_eq_decrypt {m q ℓ n₁ n₂ : ℕ} (b : ℕ) (Δ : ℝ)
    (hq : 1 ≤ m → Δ ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagDecryptIntResidues (2 ^ m) q
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ s
        (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct) :=
  decode_eq_of_centerLift _ Δ s _ _ fun hd2 hΔ =>
    ckksBsgsDiagDecryptIntResidues_eq b (hq (Nat.le_of_not_lt fun h => by
      have : m = 0 := Nat.lt_one_iff.mp h
      subst this
      omega) hΔ) babyKeys giantKeys preDiag s ct

/-- Decoding `ckksBsgsDiagRescaleDecryptIntResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt`
unconditionally for all `m, q, q', b, ℓ, n₁, n₂ : ℕ`. -/
theorem decode_ckksBsgsDiagRescaleDecryptIntResidues_eq_decrypt {m q q' ℓ n₁ n₂ : ℕ}
    (b : ℕ) (Δ : ℝ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (sOut : Negacyclic (ZMod q') (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagRescaleDecryptIntResidues (2 ^ m) q q'
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues sOut.coeffs) (ctResidues ct)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ sOut
        (rescale q q' (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct)) :=
  decode_eq_of_centerLift _ Δ sOut _ _ fun _ _ =>
    ckksBsgsDiagRescaleDecryptIntResidues_eq b babyKeys giantKeys preDiag sOut ct

/-- Decoding `ckksBsgsDiagEncryptEvalDecryptResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt`
unconditionally for all `m, q, q', b, ℓ, n₁, n₂ : ℕ`. -/
theorem decode_ckksBsgsDiagEncryptEvalDecryptResidues_eq_decrypt {m q q' ℓ n₁ n₂ : ℕ}
    (b : ℕ) (Δ : ℝ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (sIn a : Negacyclic (ZMod q) (2 ^ m)) (sOut : Negacyclic (ZMod q') (2 ^ m))
    (msg err : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagEncryptEvalDecryptResidues (2 ^ m) q q'
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues sIn.coeffs) (polyResidues sOut.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn err.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ sOut
        (rescale q q' (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag
          (encrypt sIn a msg err))) :=
  decode_eq_of_centerLift _ Δ sOut _ _ fun _ _ =>
    ckksBsgsDiagEncryptEvalDecryptResidues_eq b babyKeys giantKeys preDiag sIn a sOut msg err

/-- `ckksSlotConv2DRescaleResidues` computes `ctResidues (CKKS.rescale q q' (slotConv2D ...))`
unconditionally for all `m, q, q', b, ℓ, H, W, kH, kW : ℕ`. -/
theorem ckksSlotConv2DRescaleResidues_eq {m q q' ℓ H W kH kW : ℕ} (b : ℕ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    ckksSlotConv2DRescaleResidues (2 ^ m) q q'
        (ckksSlotConv2DConfigResidues b H W rotKeys mask) (ctResidues ct) =
      ctResidues (rescale q q' (slotConv2D b ℓ H W rotKeys mask ct)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [ckksSlotConv2DRescaleResidues, ckksSlotConv2DConfigResidues, slotConv2DResidues,
      ite_eq_left rfl,
      ctModSwitchResidues_zero_collapse (d := 2 ^ m) _ (by simp) (by simp)
        (Or.inl (Nat.zero_le 1)),
      rescale_eq_zero_of_le_one (Or.inl (by decide))]
    exact (ctResidues_zero (d := 2 ^ m) (q := q')).symm
  · rw [ckksSlotConv2DRescaleResidues, ckksSlotConv2DConfigResidues,
      slotConv2DResidues_eq b (fun _ => Nat.pos_of_ne_zero hq0), ctModSwitchResidues_eq,
      ciphertextModSwitch_eq_rescale]

/-- `ckksSlotConv2DDecryptIntResidues` computes
`List.ofFn (centerLiftPoly ((slotConv2D ...).phase s)).coeffs` whenever
`slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`. -/
theorem ckksSlotConv2DDecryptIntResidues_eq {m q ℓ H W kH kW : ℕ} (b : ℕ)
    (hq : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    ckksSlotConv2DDecryptIntResidues (2 ^ m) q
        (ckksSlotConv2DConfigResidues b H W rotKeys mask)
        (polyResidues s.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly ((slotConv2D b ℓ H W rotKeys mask ct).phase s)).coeffs := by
  by_cases hq0 : q = 0
  · have hact0 : slotConv2DActiveCount H W kH kW = 0 := by_contra fun h => (hq h).ne' hq0
    subst hq0
    rw [ckksSlotConv2DDecryptIntResidues, ckksSlotConv2DConfigResidues,
      slotConv2DResidues_eq b hq, slotConv2D_eq_zero_of_active_zero rotKeys mask ct hact0,
      ctResidues_zero, ckksDecryptIntResidues_zero_pair, centerLift_zero_list]
  · rw [ckksSlotConv2DDecryptIntResidues, ckksSlotConv2DConfigResidues,
      slotConv2DResidues_eq b hq, ckksDecryptIntResidues_eq (fun _ => hq0)]

/-- `ckksSlotConv2DRescaleDecryptIntResidues` computes the centered integer decryption phase of
`CKKS.rescale q q' (slotConv2D ...)` unconditionally for all `m, q, q', b, ℓ, H, W, kH, kW : ℕ`. -/
theorem ckksSlotConv2DRescaleDecryptIntResidues_eq {m q q' ℓ H W kH kW : ℕ} (b : ℕ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (sOut : Negacyclic (ZMod q') (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    ckksSlotConv2DRescaleDecryptIntResidues (2 ^ m) q q'
        (ckksSlotConv2DConfigResidues b H W rotKeys mask)
        (polyResidues sOut.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly
        ((rescale q q' (slotConv2D b ℓ H W rotKeys mask ct)).phase sOut)).coeffs := by
  by_cases hq'0 : q' = 0
  · subst hq'0
    rw [ckksSlotConv2DRescaleDecryptIntResidues,
      ckksSlotConv2DRescaleResidues_eq b rotKeys mask ct,
      rescale_eq_zero_of_le_one (Or.inr (by decide)),
      show (⟨0, 0⟩ : Ciphertext (2 ^ m) 0) = 0 from rfl, ctResidues_zero,
      ckksDecryptIntResidues_zero_pair, centerLift_zero_list]
  · rw [ckksSlotConv2DRescaleDecryptIntResidues,
      ckksSlotConv2DRescaleResidues_eq b rotKeys mask ct,
      ckksDecryptIntResidues_eq (fun _ => hq'0)]

/-- `ckksSlotConv2DEncryptEvalDecryptResidues` computes the centered integer decryption phase of
`CKKS.rescale q q' (slotConv2D ... (CKKS.encrypt sIn a msg err))` unconditionally for all
`m, q, q', b, ℓ, H, W, kH, kW : ℕ`. -/
theorem ckksSlotConv2DEncryptEvalDecryptResidues_eq {m q q' ℓ H W kH kW : ℕ} (b : ℕ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (sIn a : Negacyclic (ZMod q) (2 ^ m)) (sOut : Negacyclic (ZMod q') (2 ^ m))
    (msg err : Negacyclic ℤ (2 ^ m)) :
    ckksSlotConv2DEncryptEvalDecryptResidues (2 ^ m) q q'
        (ckksSlotConv2DConfigResidues b H W rotKeys mask)
        (polyResidues sIn.coeffs) (polyResidues sOut.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn err.coeffs) =
      List.ofFn (centerLiftPoly ((rescale q q'
        (slotConv2D b ℓ H W rotKeys mask (encrypt sIn a msg err))).phase sOut)).coeffs := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [ckksSlotConv2DEncryptEvalDecryptResidues, ckksSlotConv2DRescaleDecryptIntResidues,
      ckksSlotConv2DRescaleResidues, ckksSlotConv2DConfigResidues, slotConv2DResidues,
      ite_eq_left rfl,
      ctModSwitchResidues_zero_collapse (d := 2 ^ m) _ (by simp) (by simp)
        (Or.inl (Nat.zero_le 1)),
      ckksDecryptIntResidues_zero_pair, rescale_eq_zero_of_le_one (Or.inl (by decide))]
    exact (centerLift_zero_list sOut).symm
  · rw [ckksSlotConv2DEncryptEvalDecryptResidues, ckksEncryptResidues_eq (fun _ => hq0),
      ckksSlotConv2DRescaleDecryptIntResidues_eq]

/-- Decoding `ckksSlotConv2DDecryptIntResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt` whenever
`1 ≤ m → Δ ≠ 0 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`. -/
theorem decode_ckksSlotConv2DDecryptIntResidues_eq_decrypt {m q ℓ H W kH kW : ℕ} (b : ℕ) (Δ : ℝ)
    (hq : 1 ≤ m → Δ ≠ 0 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksSlotConv2DDecryptIntResidues (2 ^ m) q
          (ckksSlotConv2DConfigResidues b H W rotKeys mask)
          (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ s
        (slotConv2D b ℓ H W rotKeys mask ct) :=
  decode_eq_of_centerLift _ Δ s _ _ fun hd2 hΔ =>
    ckksSlotConv2DDecryptIntResidues_eq b (hq (Nat.le_of_not_lt fun h => by
      have : m = 0 := Nat.lt_one_iff.mp h
      subst this
      omega) hΔ) rotKeys mask s ct

/-- Decoding `ckksSlotConv2DRescaleDecryptIntResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt`
unconditionally for all `m, q, q', b, ℓ, H, W, kH, kW : ℕ`. -/
theorem decode_ckksSlotConv2DRescaleDecryptIntResidues_eq_decrypt {m q q' ℓ H W kH kW : ℕ}
    (b : ℕ) (Δ : ℝ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (sOut : Negacyclic (ZMod q') (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksSlotConv2DRescaleDecryptIntResidues (2 ^ m) q q'
          (ckksSlotConv2DConfigResidues b H W rotKeys mask)
          (polyResidues sOut.coeffs) (ctResidues ct)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ sOut
        (rescale q q' (slotConv2D b ℓ H W rotKeys mask ct)) :=
  decode_eq_of_centerLift _ Δ sOut _ _ fun _ _ =>
    ckksSlotConv2DRescaleDecryptIntResidues_eq b rotKeys mask sOut ct

/-- Decoding `ckksSlotConv2DEncryptEvalDecryptResidues` at any scale `Δ : ℝ` equals `CKKS.decrypt`
unconditionally for all `m, q, q', b, ℓ, H, W, kH, kW : ℕ`. -/
theorem decode_ckksSlotConv2DEncryptEvalDecryptResidues_eq_decrypt {m q q' ℓ H W kH kW : ℕ}
    (b : ℕ) (Δ : ℝ)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (sIn a : Negacyclic (ZMod q) (2 ^ m)) (sOut : Negacyclic (ZMod q') (2 ^ m))
    (msg err : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksSlotConv2DEncryptEvalDecryptResidues (2 ^ m) q q'
          (ckksSlotConv2DConfigResidues b H W rotKeys mask)
          (polyResidues sIn.coeffs) (polyResidues sOut.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn err.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ sOut
        (rescale q q' (slotConv2D b ℓ H W rotKeys mask (encrypt sIn a msg err))) :=
  decode_eq_of_centerLift _ Δ sOut _ _ fun _ _ =>
    ckksSlotConv2DEncryptEvalDecryptResidues_eq b rotKeys mask sIn a sOut msg err

/-! ### 4. End-to-End Complex-Slot Error Bounds -/

private theorem abs_coeffs_lt_half_of_row_approx {m q : ℕ} (hm : 1 ≤ m)
    (v : Negacyclic ℤ (2 ^ m)) (target : Fin (2 ^ m / 2) → ℂ) (B : Fin (2 ^ m / 2) → ℝ)
    (hE : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) v r - target r‖ ≤ B r)
    (hdec : ∀ r, ‖target r‖ + B r < (q : ℝ) / 2) (i : Fin (2 ^ m)) :
    |(v.coeffs i : ℝ)| < (q : ℝ) / 2 := by
  have hpos : 0 < 2 ^ m / 2 := halfDim_pos hm
  have hmem : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v r‖ < (q : ℝ) / 2 :=
    fun r => by
      have htri : ‖embedInt (pow_ne_zero m two_ne_zero) v r‖ ≤ ‖target r‖ + B r := by
        rw [show embedInt (pow_ne_zero m two_ne_zero) v r =
          target r + (embedInt (pow_ne_zero m two_ne_zero) v r - target r) by ring]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hE r))
      exact htri.trans_lt (hdec r)
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin (2 ^ m / 2) => ‖embedInt (pow_ne_zero m two_ne_zero) v r‖)
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  exact (abs_coeffs_int_le_of_embedInt hm v (fun r => hr₀ r (Finset.mem_univ r)) i).trans_lt
    (hmem r₀)

/-- End-to-end complex-slot error bound for decoding `ckksBsgsDiagDecryptIntResidues` under exact
pre-rotated integer diagonals `preDiag`, deriving `0 < q` directly from `hdec`. -/
theorem decode_ckksBsgsDiagDecryptIntResidues_error_le {m q n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_ksk : ℕ) {Δ B_err : ℝ} (hΔ : 0 < Δ)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, 0 < j.val →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : ∀ i : Fin n₂, 0 < i.val →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s)
        (giantKeys i) (e_giant i))
    (he_baby : ∀ j : Fin n₁, 0 < j.val → ∀ k t, |(e_baby j k).coeffs t| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, 0 < i.val → ∀ k t, |(e_giant i k).coeffs t| ≤ B_ksk)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (t : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) t =
        M (t - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (t + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (msg + err))
    (hBerr : ∀ t : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err t‖ ≤ B_err)
    (hdec : ∀ t : Fin (2 ^ m / 2),
      let B_ks := ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
        ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
      let E := (∑ c : Fin (2 ^ m / 2), ‖M t c‖) * B_err +
        (∑ i : Fin n₂, ∑ j : Fin n₁,
          if j.val = 0 then 0 else ‖M t (t + finCongr hn (finProdFinEquiv (i, j)))‖) * B_ks +
        ((n₂ - 1 : ℕ) : ℝ) * B_ks
      ‖M.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) t‖ + E < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let hd := pow_ne_zero m two_ne_zero
    let B_ks := ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
    ‖decode hd Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagDecryptIntResidues (2 ^ m) q
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) r -
      (Δ : ℂ)⁻¹ * M.mulVec (embedInt hd msg) r‖ ≤
      ((∑ c : Fin (2 ^ m / 2), ‖M r c‖) * B_err +
        (∑ i : Fin n₂, ∑ j : Fin n₁,
          if j.val = 0 then 0 else ‖M r (r + finCongr hn (finProdFinEquiv (i, j)))‖) * B_ks +
        ((n₂ - 1 : ℕ) : ℝ) * B_ks) / Δ := by
  intro hd B_ks
  have hm : 1 ≤ m := one_le_of_fin_half r
  have hBerr_nn : 0 ≤ B_err := (norm_nonneg _).trans (hBerr r)
  have hq_pos : 0 < q := by
    have hE_nn : 0 ≤ (∑ c : Fin (2 ^ m / 2), ‖M r c‖) * B_err +
        (∑ i : Fin n₂, ∑ j : Fin n₁,
          if j.val = 0 then 0 else ‖M r (r + finCongr hn (finProdFinEquiv (i, j)))‖) * B_ks +
        ((n₂ - 1 : ℕ) : ℝ) * B_ks := by
      refine add_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        hBerr_nn) (mul_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)))
        (by positivity)
    exact_mod_cast (by linarith [hdec r, norm_nonneg (M.mulVec (embedInt hd msg) r)] :
      (0 : ℝ) < (q : ℝ))
  rw [decode_ckksBsgsDiagDecryptIntResidues_eq_decrypt b Δ (fun _ _ _ _ => hq_pos)
    babyKeys giantKeys preDiag s ct]
  obtain ⟨msg_out, err_out, hphase, hmsg_eq, herr_bd⟩ := bsgsDiag_phase_and_error_le hn
    b ℓ B_ksk (fun _ h => ⟨hq_pos, hq h⟩) s babyKeys giantKeys e_baby e_giant
    (fun _ => hbaby) (fun _ => hgiant) (fun _ => he_baby) (fun _ => he_giant)
    preDiag M hM ct msg err (fun _ => hph) hBerr
  have hE (t : Fin (2 ^ m / 2)) :
      ‖embedInt hd (msg_out + err_out) t - M.mulVec (embedInt hd msg) t‖ ≤
        (∑ c : Fin (2 ^ m / 2), ‖M t c‖) * B_err +
          (∑ i : Fin n₂, ∑ j : Fin n₁,
            if j.val = 0 then 0 else ‖M t (t + finCongr hn (finProdFinEquiv (i, j)))‖) * B_ks +
          ((n₂ - 1 : ℕ) : ℝ) * B_ks := by
    rw [map_add, Pi.add_apply, hmsg_eq, add_sub_cancel_left]
    exact herr_bd t
  have hnowrap := abs_coeffs_lt_half_of_row_approx hm (msg_out + err_out)
    (M.mulVec (embedInt hd msg)) _ hE hdec
  rw [decrypt_apply, hphase, centerLiftPoly_castPoly_eq_of_real hnowrap]
  exact norm_decode_sub_le hd hΔ (msg_out + err_out)
    (fun t => (Δ : ℂ)⁻¹ * M.mulVec (embedInt hd msg) t) r
    (by simpa [← mul_assoc, Complex.ofReal_ne_zero.mpr hΔ.ne'] using hE r)

private theorem bsgsDiagApproxErrBound_nonneg_of_hyps {m n₁ n₂ : ℕ} (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk : ℕ) (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (msg err : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (t : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) t -
        M (t - ⟨i.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (t + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ t, ‖embedInt (pow_ne_zero m two_ne_zero) msg t‖ ≤ B_msg)
    (hBerr : ∀ t, ‖embedInt (pow_ne_zero m two_ne_zero) err t‖ ≤ B_err) (r : Fin (2 ^ m / 2)) :
    0 ≤ bsgsDiagApproxErrBound hn b ℓ B_ksk M ε_diag B_msg B_err r :=
  have hp : 0 < n₂ * n₁ := hn.symm ▸ halfDim_pos (one_le_of_fin_half r)
  bsgsDiagApproxErrBound_nonneg hn b ℓ B_ksk M (r := r)
    ((norm_nonneg _).trans (happrox ⟨0, Nat.pos_of_mul_pos_right hp⟩
      ⟨0, Nat.pos_of_mul_pos_left hp⟩ r))
    (fun _ => (norm_nonneg _).trans (hmsg r)) (fun _ => (norm_nonneg _).trans (hBerr r))

/-- End-to-end complex-slot error bound for decoding `ckksBsgsDiagDecryptIntResidues` under
approximate pre-rotated integer diagonals `preDiag` approximating `M_target` within `ε_diag`,
deriving `0 < q` directly from `hdec`. -/
theorem decode_ckksBsgsDiagDecryptIntResidues_approx_error_le {m q n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_ksk : ℕ) {Δ ε_diag B_msg B_err : ℝ} (hΔ : 0 < Δ)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, 0 < j.val →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : ∀ i : Fin n₂, 0 < i.val →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s)
        (giantKeys i) (e_giant i))
    (he_baby : ∀ j : Fin n₁, 0 < j.val → ∀ k t, |(e_baby j k).coeffs t| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, 0 < i.val → ∀ k t, |(e_giant i k).coeffs t| ≤ B_ksk)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (t : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) t -
        M_target (t - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (t + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (msg + err))
    (hmsg : ∀ t : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msg t‖ ≤ B_msg)
    (hBerr : ∀ t : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err t‖ ≤ B_err)
    (hdec : ∀ t : Fin (2 ^ m / 2),
      ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) t‖ +
        bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err t < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let hd := pow_ne_zero m two_ne_zero
    ‖decode hd Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagDecryptIntResidues (2 ^ m) q
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) r -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) r‖ ≤
      bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err r / Δ := by
  intro hd
  have hm : 1 ≤ m := one_le_of_fin_half r
  have hE_nn := bsgsDiagApproxErrBound_nonneg_of_hyps hn b ℓ B_ksk preDiag M_target
    msg err happrox hmsg hBerr r
  have hq_pos : 0 < q := by
    exact_mod_cast (by linarith [hdec r, norm_nonneg (M_target.mulVec (embedInt hd msg) r)] :
      (0 : ℝ) < (q : ℝ))
  rw [decode_ckksBsgsDiagDecryptIntResidues_eq_decrypt b Δ (fun _ _ _ _ => hq_pos)
    babyKeys giantKeys preDiag s ct]
  obtain ⟨v_out, hphase, herr_bd⟩ := bsgsDiag_approx_phase_and_error_le hn
    b ℓ B_ksk (fun _ h => ⟨hq_pos, hq h⟩) s babyKeys giantKeys e_baby e_giant
    (fun _ => hbaby) (fun _ => hgiant) (fun _ => he_baby) (fun _ => he_giant)
    preDiag M_target happrox ct msg err (fun _ => hph) hmsg hBerr
  have hnowrap := abs_coeffs_lt_half_of_row_approx hm v_out
    (M_target.mulVec (embedInt hd msg)) _ herr_bd hdec
  rw [decrypt_apply, hphase, centerLiftPoly_castPoly_eq_of_real hnowrap]
  exact norm_decode_sub_le hd hΔ v_out
    (fun t => (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) t) r
    (by simpa [← mul_assoc, Complex.ofReal_ne_zero.mpr hΔ.ne'] using herr_bd r)

/-- End-to-end complex-slot error bound for decoding `ckksBsgsDiagRescaleDecryptIntResidues`
after rescaling `q → q'` at output scale `Δ' = ((q' : ℝ) / (q : ℝ)) * Δ`, chaining
`CKKS.bsgsDiag_approx_phase_and_error_le`, `CKKS.rescale_phase_error_le`,
`CKKS.abs_coeffs_int_le_of_embedInt`, and `CKKS.norm_decode_sub_le` (deriving `0 < q'` directly
from `hdec`). -/
theorem decode_ckksBsgsDiagRescaleDecryptIntResidues_approx_error_le {m q q' n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_ksk : ℕ) {Δ ε_diag B_msg B_err : ℝ} (hΔ : 0 < Δ)
    (hq_pos : 0 < q) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_int : Negacyclic ℤ (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, 0 < j.val →
      IsKSK b (castPoly (q := q) s_int)
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly (q := q) s_int))
        (babyKeys j) (e_baby j))
    (hgiant : ∀ i : Fin n₂, 0 < i.val →
      IsKSK b (castPoly (q := q) s_int)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly (q := q) s_int))
        (giantKeys i) (e_giant i))
    (he_baby : ∀ j : Fin n₁, 0 < j.val → ∀ k t, |(e_baby j k).coeffs t| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, 0 < i.val → ∀ k t, |(e_giant i k).coeffs t| ≤ B_ksk)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (t : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) t -
        M_target (t - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (t + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly (q := q) s_int) = castPoly (msg + err))
    (hmsg : ∀ t : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msg t‖ ≤ B_msg)
    (hBerr : ∀ t : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err t‖ ≤ B_err)
    (hdec : ∀ t : Fin (2 ^ m / 2),
      let E_out := bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err t
      let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
      ((q' : ℝ) / (q : ℝ)) *
          ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) t‖ +
        (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let hd := pow_ne_zero m two_ne_zero
    let E_out := bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err r
    let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
    let Δ' := ((q' : ℝ) / (q : ℝ)) * Δ
    ‖decode hd Δ' (Negacyclic.ofCoeffs fun i =>
        (ckksBsgsDiagRescaleDecryptIntResidues (2 ^ m) q q'
          (ckksBsgsConfigResidues b babyKeys giantKeys preDiag)
          (polyResidues (castPoly (q := q') s_int).coeffs) (ctResidues ct)).getD i.val 0) r -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) r‖ ≤
      (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' := by
  intro hd E_out B_rs Δ'
  have hm : 1 ≤ m := one_le_of_fin_half r
  have hE_nn := bsgsDiagApproxErrBound_nonneg_of_hyps hn b ℓ B_ksk preDiag M_target
    msg err happrox hmsg hBerr r
  have hBrs_nn : 0 ≤ B_rs := mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by norm_num))
  have hratio_nn : 0 ≤ (q' : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq'_pos : 0 < q' := by
    have hlt := hdec r
    dsimp only [B_rs] at hBrs_nn
    dsimp only at hlt
    exact_mod_cast (by
      linarith [hlt, mul_nonneg hratio_nn
        (norm_nonneg (M_target.mulVec (embedInt hd msg) r)),
        mul_nonneg hratio_nn hE_nn, hBrs_nn] : (0 : ℝ) < (q' : ℝ))
  have hΔ'_pos : 0 < Δ' := mul_pos (div_pos (Nat.cast_pos.mpr hq'_pos)
    (Nat.cast_pos.mpr hq_pos)) hΔ
  let : NeZero q := ⟨hq_pos.ne'⟩
  rw [decode_ckksBsgsDiagRescaleDecryptIntResidues_eq_decrypt b Δ'
    babyKeys giantKeys preDiag (castPoly (q := q') s_int) ct]
  obtain ⟨v_out, hphase, herr_out⟩ := bsgsDiag_approx_phase_and_error_le hn
    b ℓ B_ksk (fun _ h => ⟨hq_pos, hq h⟩) (castPoly (q := q) s_int) babyKeys giantKeys
    e_baby e_giant (fun _ => hbaby) (fun _ => hgiant) (fun _ => he_baby) (fun _ => he_giant)
    preDiag M_target happrox ct msg err (fun _ => hph) hmsg hBerr
  obtain ⟨v', e_rs, hph', hv'_eq, _, he_rs_emb⟩ :=
    rescale_phase_error_le hd (q' := q') s_int _ v_out hphase
  let target : Fin (2 ^ m / 2) → ℂ := fun t => (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) t
  have hΔt (t : Fin (2 ^ m / 2)) : (Δ : ℂ) * target t = M_target.mulVec (embedInt hd msg) t := by
    simp [target, Complex.ofReal_ne_zero.mpr hΔ.ne']
  have herr' (t : Fin (2 ^ m / 2)) : ‖embedInt hd v' t - (Δ' : ℂ) * target t‖ ≤
      (q' : ℝ) / (q : ℝ) * bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg B_err t +
        B_rs :=
    norm_embedInt_rescale_sub_le hd v_out v' e_rs target hv'_eq t
      (by simpa [hΔt t] using herr_out t) (he_rs_emb t)
  have hnowrap := abs_coeffs_lt_half_of_row_approx hm v' (fun t => (Δ' : ℂ) * target t) _ herr'
    (fun t => by
      have hnrm : ‖(Δ' : ℂ) * target t‖ =
          ((q' : ℝ) / (q : ℝ)) * ‖M_target.mulVec (embedInt hd msg) t‖ := by
        rw [show (Δ' : ℂ) * target t = (((q' : ℝ) / (q : ℝ) : ℝ) : ℂ) * ((Δ : ℂ) * target t) by
            simp [Δ', Complex.ofReal_mul, mul_assoc],
          hΔt t, norm_mul, Complex.norm_of_nonneg hratio_nn]
      rw [hnrm]
      exact hdec t)
  rw [decrypt_apply, hph', centerLiftPoly_castPoly_eq_of_real hnowrap]
  exact norm_decode_sub_le hd hΔ'_pos v' target r (herr' r)

/-- End-to-end complex-slot error bound for decoding `ckksSlotConv2DDecryptIntResidues`, chaining
`decode_ckksSlotConv2DDecryptIntResidues_eq_decrypt` and `CKKS.decrypt_slotConv2D_ckks_error_le`
(deriving `0 < q` from `hdec` whenever `slotConv2DActiveCount H W kH kW ≠ 0`). -/
theorem decode_ckksSlotConv2DDecryptIntResidues_error_le {m q b ℓ B_ksk B_mask H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in <
        (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) (Negacyclic.ofCoeffs fun i =>
        (ckksSlotConv2DDecryptIntResidues (2 ^ m) q
          (ckksSlotConv2DConfigResidues b H W rotKeys mask)
          (polyResidues s.coeffs) (ctResidues ct)).getD i.val 0) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) := by
  have hq_pos : 1 ≤ m → Δ_m * Δ_x ≠ 0 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q :=
    fun _ _ hact0 => by
      have hpos : 0 < min kH H * min kW W := Nat.pos_of_ne_zero hact0
      have h1 : 0 < min kH H := Nat.pos_of_mul_pos_right hpos
      have h2 : 0 < min kW W := Nat.pos_of_mul_pos_left hpos
      have hB_x : 0 ≤ B_x := (norm_nonneg _).trans
        (himg hact0 ⟨0, lt_of_lt_of_le h1 (min_le_right _ _)⟩
          ⟨0, lt_of_lt_of_le h2 (min_le_right _ _)⟩)
      have hE_m : 0 ≤ E_m := (norm_nonneg _).trans
        (hmask_approx ⟨0, lt_of_lt_of_le h1 (min_le_left _ _)⟩
          ⟨0, lt_of_lt_of_le h2 (min_le_left _ _)⟩
          ⟨lt_of_lt_of_le h1 (min_le_right _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩ j)
      have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hvin hact0 j)
      have hK_nn : 0 ≤ ∑ dr : Fin kH, ∑ dc : Fin kW,
          if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hE_nn := ckksConv2DApproxErrBound_nonneg (2 ^ m) b ℓ B_ksk B_mask H W kernel
        (hΔ_m hact0).le (hΔ_x hact0).le hB_x hE_m hE_in
      exact_mod_cast (by
        linarith [hdec hact0,
          mul_nonneg (mul_pos (hΔ_m hact0) (hΔ_x hact0)).le (mul_nonneg hK_nn hB_x)] :
        (0 : ℝ) < (q : ℝ))
  rw [decode_ckksSlotConv2DDecryptIntResidues_eq_decrypt b (Δ_m * Δ_x) hq_pos rotKeys mask s ct]
  exact decrypt_slotConv2D_ckks_error_le hHW hq s rotKeys e_ksk hksk he_ksk mask hmask_bd
    kernel img hΔ_m hΔ_x hmask_approx ct v_in hph hvin himg hdec j

/-- End-to-end complex-slot error bound for decoding `ckksSlotConv2DRescaleDecryptIntResidues`
after rescaling `q → q'`, chaining `decode_ckksSlotConv2DRescaleDecryptIntResidues_eq_decrypt`
and `CKKS.decrypt_rescale_slotConv2D_ckks_error_le`. -/
theorem decode_ckksSlotConv2DRescaleDecryptIntResidues_error_le
    {m q q' b ℓ B_ksk B_mask H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq_pos : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s_int : Negacyclic ℤ (2 ^ m))
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      IsKSK b (castPoly (q := q) s_int)
        (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (castPoly (q := q) s_int))
        (rotKeys dr dc) (e_ksk dr dc))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ}
    (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 →
      ct.phase (castPoly (q := q) s_int) = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in
      let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
      let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      Δ' * (K_norm * B_x) + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in
    let B_rs := ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2)
    let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
    ‖decode (pow_ne_zero m two_ne_zero) Δ' (Negacyclic.ofCoeffs fun i =>
        (ckksSlotConv2DRescaleDecryptIntResidues (2 ^ m) q q'
          (ckksSlotConv2DConfigResidues b H W rotKeys mask)
          (polyResidues (castPoly (q := q') s_int).coeffs) (ctResidues ct)).getD i.val 0) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' := by
  intro E_out B_rs Δ'
  rw [decode_ckksSlotConv2DRescaleDecryptIntResidues_eq_decrypt b Δ' rotKeys mask
    (castPoly (q := q') s_int) ct]
  exact decrypt_rescale_slotConv2D_ckks_error_le hHW hq_pos hq s_int rotKeys e_ksk hksk he_ksk
    mask hmask_bd kernel img hΔ_m hΔ_x hmask_approx ct v_in hph hvin himg hdec j

/-! ### 5. Eight Unconditional `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksBsgsDiagRescaleResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `q'`, `cfg`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBsgsDiagRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {cfg : α → CKKSBsgsConfigResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSBsgsConfigResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksBsgsDiagRescaleResidues (d x) (q x) (q' x) (cfg x) (ct x))
      enc encCtResidues := by
  unfold ckksBsgsDiagRescaleResidues
  realize_ppt

/-- `ckksBsgsDiagDecryptIntResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `cfg`, `s`, and `ct`, outputting signed binary integers (`encList encIntBin`). -/
@[fun_prop]
theorem computableInPolyTime_ckksBsgsDiagDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {cfg : α → CKKSBsgsConfigResidues}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSBsgsConfigResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksBsgsDiagDecryptIntResidues (d x) (q x) (cfg x) (s x) (ct x))
      enc (encList encIntBin) := by
  unfold ckksBsgsDiagDecryptIntResidues
  realize_ppt

/-- `ckksBsgsDiagRescaleDecryptIntResidues` is computable in uniform polynomial time with unary `d`
and binary `q`, `q'`, `cfg`, `sOut`, and `ct`, outputting signed binary integers. -/
@[fun_prop]
theorem computableInPolyTime_ckksBsgsDiagRescaleDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' : α → ℕ} {cfg : α → CKKSBsgsConfigResidues}
    {sOut : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSBsgsConfigResidues)
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksBsgsDiagRescaleDecryptIntResidues (d x) (q x) (q' x) (cfg x) (sOut x) (ct x))
      enc (encList encIntBin) := by
  unfold ckksBsgsDiagRescaleDecryptIntResidues
  realize_ppt

/-- `ckksBsgsDiagEncryptEvalDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `q`, `q'`, `cfg`, `sIn`, `sOut`, `a`, `m`, and `e`, outputting signed binary integers. -/
@[fun_prop]
theorem computableInPolyTime_ckksBsgsDiagEncryptEvalDecryptResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' : α → ℕ} {cfg : α → CKKSBsgsConfigResidues}
    {sIn sOut a : α → List ℕ} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSBsgsConfigResidues)
    (hsIn : ComputableInPolyTime sIn enc (encList encNat))
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksBsgsDiagEncryptEvalDecryptResidues (d x) (q x) (q' x) (cfg x)
        (sIn x) (sOut x) (a x) (m x) (e x))
      enc (encList encIntBin) := by
  unfold ckksBsgsDiagEncryptEvalDecryptResidues
  realize_ppt

/-- `ckksSlotConv2DRescaleResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `q'`, `cfg`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSlotConv2DRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {cfg : α → CKKSSlotConv2DConfigResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSSlotConv2DConfigResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSlotConv2DRescaleResidues (d x) (q x) (q' x) (cfg x) (ct x))
      enc encCtResidues := by
  unfold ckksSlotConv2DRescaleResidues
  realize_ppt

/-- `ckksSlotConv2DDecryptIntResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `cfg`, `s`, and `ct`, outputting signed binary integers. -/
@[fun_prop]
theorem computableInPolyTime_ckksSlotConv2DDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {cfg : α → CKKSSlotConv2DConfigResidues}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSSlotConv2DConfigResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSlotConv2DDecryptIntResidues (d x) (q x) (cfg x) (s x) (ct x))
      enc (encList encIntBin) := by
  unfold ckksSlotConv2DDecryptIntResidues
  realize_ppt

/-- `ckksSlotConv2DRescaleDecryptIntResidues` is computable in uniform polynomial time with unary
`d` and binary `q`, `q'`, `cfg`, `sOut`, and `ct`, outputting signed binary integers. -/
@[fun_prop]
theorem computableInPolyTime_ckksSlotConv2DRescaleDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' : α → ℕ} {cfg : α → CKKSSlotConv2DConfigResidues}
    {sOut : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSSlotConv2DConfigResidues)
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSlotConv2DRescaleDecryptIntResidues (d x) (q x) (q' x) (cfg x) (sOut x) (ct x))
      enc (encList encIntBin) := by
  unfold ckksSlotConv2DRescaleDecryptIntResidues
  realize_ppt

/-- `ckksSlotConv2DEncryptEvalDecryptResidues` is computable in uniform polynomial time with unary
`d` and binary `q`, `q'`, `cfg`, `sIn`, `sOut`, `a`, `m`, and `e`, outputting signed binary
integers. -/
@[fun_prop]
theorem computableInPolyTime_ckksSlotConv2DEncryptEvalDecryptResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' : α → ℕ} {cfg : α → CKKSSlotConv2DConfigResidues}
    {sIn sOut a : α → List ℕ} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcfg : ComputableInPolyTime cfg enc encCKKSSlotConv2DConfigResidues)
    (hsIn : ComputableInPolyTime sIn enc (encList encNat))
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksSlotConv2DEncryptEvalDecryptResidues (d x) (q x) (q' x) (cfg x)
        (sIn x) (sOut x) (a x) (m x) (e x))
      enc (encList encIntBin) := by
  unfold ckksSlotConv2DEncryptEvalDecryptResidues
  realize_ppt

end Cslib.Crypto.RLWE.CKKS
