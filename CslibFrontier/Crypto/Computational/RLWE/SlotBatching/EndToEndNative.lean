/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BFV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGSNative
public import CslibFrontier.Crypto.Computational.RLWE.BFV.RNSNative
public import CslibFrontier.Crypto.Computational.RLWE.BFVSchemeSwitchNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGSNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.RNSNative
public import CslibFrontier.Crypto.Computational.RLWE.BGVSchemeSwitchNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BenesPermNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2DNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.HoistedLinearNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.MatMulNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.PSINative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.DecryptNative
public import CslibFrontier.Crypto.Computational.RLWE.TotalSumsNative

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-End Native Packed FHE and Comparison Pipelines

Composes sixteen native residue-list RLWE modules into twelve end-to-end Eval-to-Decrypt and
Eval-to-ThresholdDecrypt pipelines with exact semantic equivalences, uniform `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` multi-tape Turing machine witnesses, and closed active,
boundary, and guard-separation witnesses:

1. **BGV and BFV comparison with threshold decryption** (`bgvCompareDecryptResidues`,
   `bfvCompareDecryptResidues`): compose all six operations of
   `CslibFrontier/Crypto/Computational/RLWE/BGV/CompareNative.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNative.lean` (built over
   `CslibFrontier/Crypto/Computational/RLWE/Compare/Native.lean`) with
   `ThresholdFHE.bgvDecryptResidues` and `ThresholdFHE.bfvDecryptResidues`.
2. **Packed BSGS polynomial evaluation and PSI** (`bgvPackedPolyPSIDecryptResidues`,
   `bfvPackedPolyPSIDecryptResidues`): compose `BGV.bgvPolyEvalBSGSResidues` /
   `BFV.bfvPolyEvalBSGSResidues` with `slotPSIBGVResidues` / `slotPSIBFVResidues` and decryption.
3. **Pure-RNS BGV and BFV pipelines** (`bgvRNSMulDecryptResidues`,
   `bfvRNSEncryptMulDecryptResidues`): compose `BGV.bgvRNSMulModSwitchResidues` with
   `BGV.bgvRNSDecryptResidues`, and `BFV.bfvRNSEncryptResidues` with `BFV.bfvRNSMulResidues` and
   `BFV.bfvRNSDecryptResidues`.
4. **Packed linear algebra and slot pipelines** (`bgvSlotPipelineDecryptResidues`,
   `bgvDoubleHoistedDecryptResidues`, `bfvSlotMatMulDecryptResidues`,
   `ckksInnerProductDecryptResidues`): compose `slotConv2DResidues`, `hoistedBsgsDiagResidues`,
   `homBenesPermResidues`, `slotMatMulBGVResidues`, `bgvInnerProductResidues`,
   `doubleHoistedHybridBsgsDiagResidues`, `slotMatMulBFVResidues`, and `ckksInnerProductResidues`
   with their respective decryptors.
5. **Scheme-switched LUT pipelines** (`bfvEvalLUTDecryptResidues`, `bgvEvalLUTDecryptResidues`):
   compose `BFVSchemeSwitch.bfvEvalLUTResidues` and `BGVSchemeSwitch.bgvEvalLUTResidues` with
   decryption.

## Scope

All pipeline parameters are bundled via `enc_structure` records with `lowerCamelCase` field names
(`PackedCompareParams`, `PackedPolyPSIParams`, `PackedBFVRNSParams`, `PackedSlotConvParams`,
`PackedBGVSlotKeys`, `PackedHybridBSGSParams`, `PackedEvalLUTParams`, `PackedEvalLUTKeys`).
Encoding conventions match the underlying native modules (`d`, `t` in comparison pipelines,
`oddTerms`, `kPsi`, `rPsi`, `prec`, and `r` in unary; all other parameters in binary).
`bfvCompareDecryptResidues_eq`, `bfvPackedPolyPSIDecryptResidues_eq`,
`bfvSlotMatMulDecryptResidues_eq`, and `ckksInnerProductDecryptResidues_eq` require no `0 < q` or
`t` guard; `bfvEvalLUTDecryptResidues_eq` requires no `0 < q` guard and gates `Odd q` on
`q ≠ 0 → 2 ≤ t →`; `bgvCompareDecryptResidues_eq`, `bgvDoubleHoistedDecryptResidues_eq`,
`bgvEvalLUTDecryptResidues_eq`, and `bfvRNSEncryptMulDecryptResidues_eq` gate their modulus or
coprimality guards on `t ≠ 1 →` (`2 ≤ t →` for `bgvEvalLUTDecryptResidues_eq`);
`bgvPackedPolyPSIDecryptResidues_eq` gates `0 < q` on `kPsi ≠ 0 → rPsi ≠ 0 →`; and
`bgvRNSMulDecryptResidues_eq` and `bgvSlotPipelineDecryptResidues_eq` retain their inherited
coprimality and `0 < q` guards. No new noise bounds,
failure probabilities, or IND-CPA security reductions are proved. Registered in
`CslibFrontierResults.Entries.PackedFHEEndToEndNative` (`packed-fhe-end-to-end-native`).

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.PackedCompareParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedPolyPSIParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedBFVRNSParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedSlotConvParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedBGVSlotKeys`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedHybridBSGSParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedEvalLUTParams`,
  `Cslib.Crypto.RLWE.SlotBatching.PackedEvalLUTKeys`: parameter and key bundles with
  `enc_structure` encodings.
* `Cslib.Crypto.RLWE.SlotBatching.bgvCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvPackedPolyPSIDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvPackedPolyPSIDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvRNSMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvRNSEncryptMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvSlotPipelineDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvDoubleHoistedDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvSlotMatMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.ckksInnerProductDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvEvalLUTDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvEvalLUTDecryptResidues`: end-to-end native pipelines.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.bgvCompareDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvCompareDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvPackedPolyPSIDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvPackedPolyPSIDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvRNSMulDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvRNSEncryptMulDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvSlotPipelineDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvDoubleHoistedDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvSlotMatMulDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.ckksInnerProductDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfvEvalLUTDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvEvalLUTDecryptResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bfvCompareDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvPackedPolyPSIDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bfvPackedPolyPSIDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvRNSMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bfvRNSEncryptMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvSlotPipelineDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvDoubleHoistedDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bfvSlotMatMulDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_ckksInnerProductDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bfvEvalLUTDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_bgvEvalLUTDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS 7417, pp. 868–886, Springer, 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Bundled Pipeline Parameters and Keys -/

/-- Parameter bundle for BGV and BFV comparison-to-threshold-decryption pipelines. -/
@[ext]
structure PackedCompareParams where
  /-- Ring dimension `d` (encoded in unary). -/
  d : ℕ
  /-- Plaintext modulus `t` (encoded in unary). -/
  t : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Gadget base `b`. -/
  b : ℕ
  /-- Gadget length `ell`. -/
  ell : ℕ
  /-- Binary exponent for the `Pow` branch. -/
  powExp : ℕ
  /-- Number of terms for the `OddSum` branch (encoded in unary). -/
  oddTerms : ℕ

/-- Encoding of `PackedCompareParams`: unary `d`, `t`, and `oddTerms`, binary otherwise. -/
enc_structure encPackedCompareParams : PackedCompareParams where
  d : encUnary, t : encUnary, q : encNat, b : encNat, ell : encNat, powExp : encNat,
    oddTerms : encUnary

/-- Parameter bundle for packed BSGS polynomial-evaluation + PSI pipelines. -/
@[ext]
structure PackedPolyPSIParams where
  /-- Ring dimension `d` (encoded in unary). -/
  d : ℕ
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Primitive `2d`-th root of unity `zeta` modulo `t`. -/
  zeta : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Gadget base `b`. -/
  b : ℕ
  /-- Gadget length `ell`. -/
  ell : ℕ
  /-- PSI baby-step size `kPsi` (encoded in unary). -/
  kPsi : ℕ
  /-- PSI giant-step count `rPsi` (encoded in unary). -/
  rPsi : ℕ

/-- Encoding of `PackedPolyPSIParams`: unary `d`, `kPsi`, and `rPsi`, binary otherwise. -/
enc_structure encPackedPolyPSIParams : PackedPolyPSIParams where
  d : encUnary, t : encNat, zeta : encNat, q : encNat, b : encNat, ell : encNat, kPsi : encUnary,
    rPsi : encUnary

/-- Parameter bundle for pure-RNS BFV encrypt-multiply-decrypt pipelines. -/
@[ext]
structure PackedBFVRNSParams where
  /-- Ring dimension `d` (encoded in unary). -/
  d : ℕ
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Dyadic rounding precision `prec` (encoded in unary). -/
  prec : ℕ
  /-- Auxiliary Bajard-Eynard-Hasan-Zucca modulus `mSk`. -/
  mSk : ℕ
  /-- Base RNS modulus chain `qs`. -/
  qs : List ℕ
  /-- Extended RNS modulus chain `qsExt`. -/
  qsExt : List ℕ

/-- Encoding of `PackedBFVRNSParams`: unary `d` and `prec`, binary otherwise. -/
enc_structure encPackedBFVRNSParams : PackedBFVRNSParams where
  d : encUnary, t : encNat, prec : encUnary, mSk : encNat, qs : (encList encNat),
    qsExt : (encList encNat)

/-- Parameter bundle for the composed BGV slot pipeline (`d = 2 * (r * r)`). -/
@[ext]
structure PackedSlotConvParams where
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Gadget base `b`. -/
  b : ℕ
  /-- Gadget length `ell`. -/
  ell : ℕ
  /-- Square matrix side `r` with `r * r = d / 2` (encoded in unary). -/
  r : ℕ
  /-- Primitive `2d`-th root of unity `zeta` modulo `t`. -/
  zeta : ℕ
  /-- Input image height `height`. -/
  height : ℕ
  /-- Input image width `width`. -/
  width : ℕ

/-- Encoding of `PackedSlotConvParams`: unary `r`, binary otherwise. -/
enc_structure encPackedSlotConvParams : PackedSlotConvParams where
  t : encNat, q : encNat, b : encNat, ell : encNat, r : encUnary, zeta : encNat, height : encNat,
    width : encNat

/-- Key and plaintext mask bundle for the composed BGV slot pipeline. -/
@[ext]
structure PackedBGVSlotKeys where
  /-- 2D convolution rotation keys. -/
  convRotKeys : List (List (List (List ℕ × List ℕ)))
  /-- 2D convolution integer mask polynomials. -/
  convMasks : List (List (List ℤ))
  /-- Hoisted BSGS inverse baby-step keys. -/
  invBabyKeys : List (List (List ℕ × List ℕ))
  /-- Hoisted BSGS giant-step keys. -/
  giantKeys : List (List (List ℕ × List ℕ))
  /-- Hoisted BSGS integer diagonal polynomials. -/
  diagPts : List (List (List ℤ))
  /-- Forward Benes network rotation keys. -/
  rotFwd : List (List (List ℕ × List ℕ))
  /-- Backward Benes network rotation keys. -/
  rotBwd : List (List (List ℕ × List ℕ))
  /-- Encoded Benes network switch layers. -/
  layers : List BenesEncodedLayerResidues
  /-- Matrix-multiplication rotation keys. -/
  mmRotKeys : List (List (List ℕ × List ℕ))
  /-- Relinearization key shared by matrix multiplication and inner product. -/
  rlk : List (List ℕ × List ℕ)
  /-- Inner-product rotation keys. -/
  ipRotKeys : List (List (List ℕ × List ℕ))
  /-- Row-swap key for inner-product total sums. -/
  swapKey : List (List ℕ × List ℕ)

/-- Encoding of `PackedBGVSlotKeys`. -/
enc_structure encPackedBGVSlotKeys : PackedBGVSlotKeys where
  convRotKeys : (encList (encList encKeySwitchKeyResidues)),
    convMasks : (encList encIntPolyList),
    invBabyKeys : (encList encKeySwitchKeyResidues),
    giantKeys : (encList encKeySwitchKeyResidues),
    diagPts : (encList encIntPolyList),
    rotFwd : (encList encKeySwitchKeyResidues),
    rotBwd : (encList encKeySwitchKeyResidues),
    layers : (encList encBenesEncodedLayerResidues),
    mmRotKeys : (encList encKeySwitchKeyResidues),
    rlk : encKeySwitchKeyResidues,
    ipRotKeys : (encList encKeySwitchKeyResidues),
    swapKey : encKeySwitchKeyResidues

/-- Parameter bundle for the double-hoisted hybrid BSGS-to-decrypt pipeline. -/
@[ext]
structure PackedHybridBSGSParams where
  /-- Ring dimension `d` (encoded in unary). -/
  d : ℕ
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Gadget base `b`. -/
  b : ℕ
  /-- Gadget length `ell`. -/
  ell : ℕ
  /-- Auxiliary hybrid key-switching modulus `modP`. -/
  modP : ℕ
  /-- Ciphertext modulus `modQ`. -/
  modQ : ℕ

/-- Encoding of `PackedHybridBSGSParams`: unary `d`, binary otherwise. -/
enc_structure encPackedHybridBSGSParams : PackedHybridBSGSParams where
  d : encUnary, t : encNat, b : encNat, ell : encNat, modP : encNat, modQ : encNat

/-- Parameter bundle for BFV and BGV scheme-switched LUT-to-decrypt pipelines. -/
@[ext]
structure PackedEvalLUTParams where
  /-- Ring dimension `d` (encoded in unary). -/
  d : ℕ
  /-- Plaintext modulus `t` (used by BGV). -/
  t : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Linear transform gadget base `b`. -/
  b : ℕ
  /-- RGSW gadget base `bG`. -/
  bG : ℕ
  /-- LWE key-switch gadget base `bKs`. -/
  bKs : ℕ
  /-- Packing expansion gadget base `bPk`. -/
  bPk : ℕ
  /-- Linear transform gadget length `ell`. -/
  ell : ℕ
  /-- RGSW gadget length `ellG`. -/
  ellG : ℕ
  /-- LWE key-switch gadget length `ellKs`. -/
  ellKs : ℕ
  /-- Packing expansion gadget length `ellPk`. -/
  ellPk : ℕ

/-- Encoding of `PackedEvalLUTParams`: unary `d`, binary otherwise. -/
enc_structure encPackedEvalLUTParams : PackedEvalLUTParams where
  d : encUnary, t : encNat, q : encNat, b : encNat, bG : encNat, bKs : encNat, bPk : encNat,
    ell : encNat, ellG : encNat, ellKs : encNat, ellPk : encNat

/-- Shared key and lookup-table bundle for BFV and BGV scheme-switched LUT pipelines. -/
@[ext]
structure PackedEvalLUTKeys where
  /-- Baby-step rotation keys. -/
  babyKeys : List (List (List ℕ × List ℕ))
  /-- Giant-step rotation keys. -/
  giantKeys : List (List (List ℕ × List ℕ))
  /-- Row-swap key. -/
  swapKey : List (List ℕ × List ℕ)
  /-- Slots-to-coeffs same-row diagonals. -/
  diagSameS2C : List (List (List ℤ))
  /-- Slots-to-coeffs cross-row diagonals. -/
  diagCrossS2C : List (List (List ℤ))
  /-- Blind-rotation RGSW bootstrapping key. -/
  bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
  /-- LWE-to-LWE key-switching key. -/
  ksk : List (List (List ℕ × ℕ))
  /-- Lookup-table test-polynomial residues. -/
  tv : List ℕ
  /-- Coefficient-expansion keys. -/
  expKeys : List (List (List ℕ × List ℕ))
  /-- Coeffs-to-slots same-row diagonals. -/
  diagSameC2S : List (List (List ℤ))
  /-- Coeffs-to-slots cross-row diagonals. -/
  diagCrossC2S : List (List (List ℤ))

/-- Encoding of `PackedEvalLUTKeys`. -/
enc_structure encPackedEvalLUTKeys : PackedEvalLUTKeys where
  babyKeys : (encList encKeySwitchKeyResidues),
    giantKeys : (encList encKeySwitchKeyResidues),
    swapKey : encKeySwitchKeyResidues,
    diagSameS2C : (encList encIntPolyList),
    diagCrossS2C : (encList encIntPolyList),
    bk : TFHE.encBKResidues,
    ksk : TFHE.encLWEKSKResidues,
    tv : (encList encNat),
    expKeys : (encList encKeySwitchKeyResidues),
    diagSameC2S : (encList encIntPolyList),
    diagCrossC2S : (encList encIntPolyList)

/-! ### 2. End-to-End Native Pipelines -/

/-- Native BGV comparison pipeline composing `bgvEqResidues`, `bgvLtResidues`, `bgvPowResidues`,
`bgvOddSumResidues`, `bgvSignResidues`, `bgvSelectResidues`, and
`ThresholdFHE.bgvDecryptResidues` as `select(eq, pow, select(lt, oddSum, sign))` so all three
comparison outcomes (`a = b → pow`, `a < b → oddSum`, `a > b → sign`) are live. -/
@[expose] def bgvCompareDecryptResidues (p : PackedCompareParams)
    (rlk : List (List ℕ × List ℕ)) (c : ℕ → ℕ)
    (ctA ctB : List ℕ × List ℕ) (partials : List (List ℕ)) : List ℕ :=
  let eqCt := BGV.bgvEqResidues p.d p.t p.q p.b p.ell rlk ctA ctB
  let ltCt := BGV.bgvLtResidues p.d p.t p.q p.b p.ell rlk ctA ctB
  let pwCt := BGV.bgvPowResidues p.d p.q p.b p.ell rlk ctA p.powExp
  let osCt := BGV.bgvOddSumResidues p.d p.t p.q p.b p.ell rlk c ctA p.oddTerms
  let sgCt := BGV.bgvSignResidues p.d p.t p.q p.b p.ell rlk ctA
  let sel1 := BGV.bgvSelectResidues p.d p.q p.b p.ell rlk ltCt osCt sgCt
  let sel2 := BGV.bgvSelectResidues p.d p.q p.b p.ell rlk eqCt pwCt sel1
  ThresholdFHE.bgvDecryptResidues p.d p.t p.q sel2 partials

/-- Native BFV comparison pipeline composing `bfvEqResidues`, `bfvLtResidues`, `bfvPowResidues`,
`bfvOddSumResidues`, `bfvSignResidues`, `bfvSelectResidues`, and
`ThresholdFHE.bfvDecryptResidues` as `select(eq, pow, select(lt, oddSum, sign))` so all three
comparison outcomes (`a = b → pow`, `a < b → oddSum`, `a > b → sign`) are live. -/
@[expose] def bfvCompareDecryptResidues (p : PackedCompareParams)
    (rlk : List (List ℕ × List ℕ)) (c : ℕ → ℕ)
    (ctA ctB : List ℕ × List ℕ) (partials : List (List ℕ)) : List ℕ :=
  let eqCt := BFV.bfvEqResidues p.d p.t p.q p.b p.ell rlk ctA ctB
  let ltCt := BFV.bfvLtResidues p.d p.t p.q p.b p.ell rlk ctA ctB
  let pwCt := BFV.bfvPowResidues p.d p.t p.q p.b p.ell rlk ctA p.powExp
  let osCt := BFV.bfvOddSumResidues p.d p.t p.q p.b p.ell rlk c ctA p.oddTerms
  let sgCt := BFV.bfvSignResidues p.d p.t p.q p.b p.ell rlk ctA
  let sel1 := BFV.bfvSelectResidues p.d p.t p.q p.b p.ell rlk ltCt osCt sgCt
  let sel2 := BFV.bfvSelectResidues p.d p.t p.q p.b p.ell rlk eqCt pwCt sel1
  ThresholdFHE.bfvDecryptResidues p.d p.t p.q sel2 partials

/-- Native packed BGV BSGS polynomial-evaluation, PSI, and decryption pipeline. -/
@[expose] def bgvPackedPolyPSIDecryptResidues (p : PackedPolyPSIParams)
    (rlk : List (List ℕ × List ℕ)) (blocks : List (List ℤ))
    (masks : List ℕ × List ℕ) (bins : List (List ℕ) × List (List ℕ))
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ctPoly := BGV.bgvPolyEvalBSGSResidues p.d p.q p.b p.ell rlk blocks ct
  let ctPsi := slotPSIBGVResidues p.t p.zeta p.q p.b p.ell p.kPsi p.rPsi rlk masks bins ctPoly
  BGV.bgvDecryptResidues p.d p.t p.q s ctPsi

/-- Native packed BFV BSGS polynomial-evaluation, PSI, and decryption pipeline. -/
@[expose] def bfvPackedPolyPSIDecryptResidues (p : PackedPolyPSIParams)
    (rlk : List (List ℕ × List ℕ)) (blocks : List (List ℤ))
    (masks : List ℕ × List ℕ) (bins : List (List ℕ) × List (List ℕ))
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ctPoly := BFV.bfvPolyEvalBSGSResidues p.d p.t p.q p.b p.ell rlk blocks ct
  let ctPsi := slotPSIBFVResidues p.t p.zeta p.q p.b p.ell p.kPsi p.rPsi rlk masks bins ctPoly
  BFV.bfvDecryptResidues p.d p.t p.q s ctPsi

/-- Native pure-RNS BGV multiply-and-modulus-switch followed by RNS decryption. -/
@[expose] def bgvRNSMulDecryptResidues (d t : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ))) (s : List (List ℕ))
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List ℕ :=
  let rct := BGV.bgvRNSMulModSwitchResidues d t qs rlk ct₁ ct₂
  BGV.bgvRNSDecryptResidues d t qs.dropLast s.dropLast rct

/-- Native pure-RNS BFV encrypt, multiply, and dyadic RNS decryption pipeline. -/
@[expose] def bfvRNSEncryptMulDecryptResidues (p : PackedBFVRNSParams)
    (rlk : List (List (List ℕ) × List (List ℕ))) (s a : List (List ℕ))
    (v : List ℤ) (m₁ : List ℕ) (ct₂ : List (List ℕ) × List (List ℕ)) : List ℕ :=
  let rct₁ := BFV.bfvRNSEncryptResidues p.d p.t p.qs s a v m₁
  let rctP := BFV.bfvRNSMulResidues p.d p.t p.prec p.mSk p.qs p.qsExt rlk rct₁ ct₂
  BFV.bfvRNSDecryptResidues p.d p.t p.prec p.qs s rctP

/-- Native composed BGV slot pipeline chaining 2D convolution, hoisted BSGS diagonals, Benes
network permutation, depth-1 matrix multiplication, inner product, and decryption. -/
@[expose] def bgvSlotPipelineDecryptResidues (p : PackedSlotConvParams) (keys : PackedBGVSlotKeys)
    (s : List ℕ) (ct ctB ctRef : List ℕ × List ℕ) : List ℕ :=
  let d := 2 * (p.r * p.r)
  let ctConv := slotConv2DResidues d p.q p.b p.ell p.height p.width keys.convRotKeys
    keys.convMasks ct
  let ctLin := hoistedBsgsDiagResidues d p.q p.b p.ell keys.invBabyKeys keys.giantKeys
    keys.diagPts ctConv
  let ctPerm := homBenesPermResidues d p.q p.b p.ell keys.rotFwd keys.rotBwd keys.layers ctLin
  let ctMm := slotMatMulBGVResidues p.t p.q p.b p.ell p.r p.zeta keys.mmRotKeys keys.rlk ctPerm ctB
  let ctIp := bgvInnerProductResidues d p.q p.b p.ell keys.rlk keys.ipRotKeys keys.swapKey
    ctMm ctRef
  BGV.bgvDecryptResidues d p.t p.q s ctIp

/-- Native double-hoisted hybrid BSGS linear transform followed by BGV decryption. -/
@[expose] def bgvDoubleHoistedDecryptResidues (p : PackedHybridBSGSParams)
    (invBabyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (diagPts : List (List (List ℤ))) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ctLin := doubleHoistedHybridBsgsDiagResidues p.d p.t p.b p.ell p.modP p.modQ
    invBabyKeys giantKeys diagPts ct
  BGV.bgvDecryptResidues p.d p.t p.modQ s ctLin

/-- Native depth-1 packed BFV matrix multiplication followed by BFV decryption. -/
@[expose] def bfvSlotMatMulDecryptResidues (t q b ell r zeta : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (rlk : List (List ℕ × List ℕ))
    (s : List ℕ) (ctA ctB : List ℕ × List ℕ) : List ℕ :=
  let ctMm := slotMatMulBFVResidues t q b ell r zeta rotKeys rlk ctA ctB
  BFV.bfvDecryptResidues (2 * (r * r)) t q s ctMm

/-- Native CKKS inner product followed by centered integer phase decryption. -/
@[expose] def ckksInnerProductDecryptResidues (d q q' b ell : ℕ)
    (rlk : List (List ℕ × List ℕ)) (rotKeys : List (List (List ℕ × List ℕ)))
    (s : List ℕ) (ct₁ ct₂ : List ℕ × List ℕ) : List ℤ :=
  let ctIp := ckksInnerProductResidues d q q' b ell rlk rotKeys ct₁ ct₂
  CKKS.ckksDecryptIntResidues d q' s ctIp

/-- Native scheme-switched BFV LUT evaluation followed by BFV decryption. -/
@[expose] def bfvEvalLUTDecryptResidues (p : PackedEvalLUTParams) (keys : PackedEvalLUTKeys)
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ctOut := BFVSchemeSwitch.bfvEvalLUTResidues p.d p.q p.b p.bG p.bKs p.bPk
    p.ell p.ellG p.ellKs p.ellPk keys.babyKeys keys.giantKeys keys.swapKey
    keys.diagSameS2C keys.diagCrossS2C keys.bk keys.ksk keys.tv keys.expKeys
    keys.diagSameC2S keys.diagCrossC2S ct
  BFV.bfvDecryptResidues p.d p.t p.q s ctOut

/-- Native scheme-switched BGV LUT evaluation followed by BGV decryption. -/
@[expose] def bgvEvalLUTDecryptResidues (p : PackedEvalLUTParams) (keys : PackedEvalLUTKeys)
    (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ctOut := BGVSchemeSwitch.bgvEvalLUTResidues p.d p.t p.q p.b p.bG p.bKs p.bPk
    p.ell p.ellG p.ellKs p.ellPk keys.babyKeys keys.giantKeys keys.swapKey
    keys.diagSameS2C keys.diagCrossS2C keys.bk keys.ksk keys.tv keys.expKeys
    keys.diagSameC2S keys.diagCrossC2S ct
  BGV.bgvDecryptResidues p.d p.t p.q s ctOut

/-! ### 3. Exact Semantic Equivalences -/

/-- `bgvCompareDecryptResidues` agrees with the composed BGV comparison and threshold-decryption
spec whenever `d ≠ 0 → t ≠ 1 → 0 < q` and (when `d ≠ 0 ∧ t = 0`) active `oddSum` coefficients
match their signed lifts modulo `q`. -/
theorem bgvCompareDecryptResidues_eq {d t q b ell powExp oddTerms k : ℕ}
    (rlk : KeySwitchKey d q ell) (c : ℕ → ZMod t)
    (ctA ctB : Ciphertext d q) (partials : Fin k → Negacyclic (ZMod q) d)
    (ht : d ≠ 0 → t = 0 → ∀ i < oddTerms, ((c i).val : ZMod q) = ((c i).valMinAbs : ZMod q))
    (hq : d ≠ 0 → t ≠ 1 → 0 < q) :
    bgvCompareDecryptResidues ⟨d, t, q, b, ell, powExp, oddTerms⟩ (kskResidues rlk)
        (fun i => (c i).val) (ctResidues ctA) (ctResidues ctB)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      let eqCt := BGV.bgvEq t b ell rlk ctA ctB
      let ltCt := BGV.bgvLt t b ell rlk ctA ctB
      let pwCt := BGV.bgvPow b ell rlk ctA powExp
      let osCt := BGV.bgvOddSum t b ell rlk c ctA oddTerms
      let sgCt := BGV.bgvSign t b ell rlk ctA
      let sel1 := BGV.bgvSelect b ell rlk ltCt osCt sgCt
      let sel2 := BGV.bgvSelect b ell rlk eqCt pwCt sel1
      polyResidues (ThresholdFHE.bgvDecrypt t Finset.univ sel2 partials).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    dsimp only [bgvCompareDecryptResidues, ThresholdFHE.bgvDecryptResidues]
    rw [BGV.bgvDecryptResidues_t_one]
    exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
  · dsimp only [bgvCompareDecryptResidues]
    rw [BGV.bgvEqResidues_eq rlk ctA ctB (fun hd _ => hq hd ht1),
      BGV.bgvLtResidues_eq rlk ctA ctB (fun hd _ => hq hd ht1),
      BGV.bgvPowResidues_eq rlk ctA powExp (fun hd _ => hq hd ht1),
      BGV.bgvOddSumResidues_eq rlk c ctA oddTerms ht (fun hd _ => hq hd ht1),
      BGV.bgvSignResidues_eq rlk ctA (fun hd _ => hq hd ht1),
      BGV.bgvSelectResidues_eq rlk _ _ _ (fun hd => hq hd ht1),
      BGV.bgvSelectResidues_eq rlk _ _ _ (fun hd => hq hd ht1),
      ThresholdFHE.bgvDecryptResidues_eq (fun hd ht' _ => hq hd ht')]

/-- `bfvCompareDecryptResidues` agrees unconditionally with the composed BFV comparison and
threshold-decryption spec for all `d, t, q, b, ell, powExp, oddTerms, k : ℕ` (including `q = 0`
and `t ≤ 1`, where `BFV.decrypt` and `bfvDecryptResidues` both collapse to zero). -/
theorem bfvCompareDecryptResidues_eq {d t q b ell powExp oddTerms k : ℕ}
    (rlk : KeySwitchKey d q ell) (c : ℕ → ZMod t)
    (ctA ctB : Ciphertext d q) (partials : Fin k → Negacyclic (ZMod q) d) :
    bfvCompareDecryptResidues ⟨d, t, q, b, ell, powExp, oddTerms⟩ (kskResidues rlk)
        (fun i => (c i).val) (ctResidues ctA) (ctResidues ctB)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      let eqCt := BFV.bfvEq t b ell rlk ctA ctB
      let ltCt := BFV.bfvLt t b ell rlk ctA ctB
      let pwCt := BFV.bfvPow t b ell rlk ctA powExp
      let osCt := BFV.bfvOddSum t b ell rlk c ctA oddTerms
      let sgCt := BFV.bfvSign t b ell rlk ctA
      let sel1 := BFV.bfvSelect t b ell rlk ltCt osCt sgCt
      let sel2 := BFV.bfvSelect t b ell rlk eqCt pwCt sel1
      polyResidues (ThresholdFHE.bfvDecrypt t Finset.univ sel2 partials).coeffs := by
  by_cases h : q = 0 ∨ t ≤ 1
  · dsimp only [bfvCompareDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      ThresholdFHE.bfvDecrypt]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (h.imp_left (· ▸ Nat.zero_le 1)),
      BFV.decrypt_eq_zero_of_le_one (h.imp_left (· ▸ Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero (not_or.mp h).1
    dsimp only [bfvCompareDecryptResidues]
    rw [BFV.bfvEqResidues_eq rlk ctA ctB (fun _ _ => hqpos),
      BFV.bfvLtResidues_eq rlk ctA ctB (fun _ _ _ => hqpos),
      BFV.bfvPowResidues_eq, BFV.bfvOddSumResidues_eq, BFV.bfvSignResidues_eq,
      BFV.bfvSelectResidues_eq, BFV.bfvSelectResidues_eq, ThresholdFHE.bfvDecryptResidues_eq]

/-- `bgvPackedPolyPSIDecryptResidues` agrees with the composed BGV BSGS polynomial-evaluation,
PSI, and decryption spec whenever `kPsi ≠ 0 → rPsi ≠ 0 → 0 < q`. -/
theorem bgvPackedPolyPSIDecryptResidues_eq {m t q ell k r kPsi rPsi b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : kPsi ≠ 0 → rPsi ≠ 0 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ell) (cs : ℕ → ℤ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bgvPackedPolyPSIDecryptResidues ⟨2 ^ m, t, ζ.val, q, b, ell, kPsi, rPsi⟩
        (kskResidues rlk) (bsgsCoeffBlocks k r cs) (slotMatrixResidues masks)
        (slotBinsResidues bins) (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (BGV.decrypt t s
        (slotPSIBGV hm ζ hprim b ell rlk kPsi rPsi masks bins
          (BGV.bgvPolyEvalBSGS b ell rlk k r cs ct))).coeffs := by
  by_cases hz : kPsi = 0 ∨ rPsi = 0
  · have hnat : slotPSIBGVResidues t ζ.val q b ell kPsi rPsi (kskResidues rlk)
        (slotMatrixResidues masks) (slotBinsResidues bins)
        (BGV.bgvPolyEvalBSGSResidues (2 ^ m) q b ell (kskResidues rlk)
          (bsgsCoeffBlocks k r cs) (ctResidues ct)) = ctResidues (0 : Ciphertext (2 ^ m) q) := by
      rw [slotPSIBGVResidues_zero_steps _ _ _ _ _ _ _ _ _ _ _ hz, ctResidues_zero]
      simp [slotMatrixResidues, Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.zero_lt_of_lt hm).ne')]
    have hspec : slotPSIBGV hm ζ hprim b ell rlk kPsi rPsi masks bins
        (BGV.bgvPolyEvalBSGS b ell rlk k r cs ct) = 0 := by
      rcases hz with rfl | rfl <;> simp [slotPSIBGV, slotPolyEvalBGV, slotBSGSWith]
    dsimp only [bgvPackedPolyPSIDecryptResidues]
    rw [hnat, hspec, BGV.bgvDecryptResidues_zero_ct]
  · obtain ⟨hk, hr⟩ := not_or.mp hz
    have hqpos : 0 < q := hq hk hr
    let : NeZero q := ⟨hqpos.ne'⟩
    dsimp only [bgvPackedPolyPSIDecryptResidues]
    rw [BGV.bgvPolyEvalBSGSResidues_eq b k r (fun _ _ => hqpos),
      slotPSIBGVResidues_eq hm ζ hprim b kPsi rPsi (fun _ _ => hqpos),
      BGV.bgvDecryptResidues_eq]

/-- `bfvPackedPolyPSIDecryptResidues` agrees unconditionally with the composed BFV BSGS
polynomial-evaluation, PSI, and decryption spec for all `m, t, q, ell, k, r, kPsi, rPsi, b : ℕ`
(at `q = 0`, `BFV.decrypt` and `bfvDecryptResidues` both collapse to zero). -/
theorem bfvPackedPolyPSIDecryptResidues_eq {m t q ell k r kPsi rPsi b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (rlk : KeySwitchKey (2 ^ m) q ell) (cs : ℕ → ℤ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bfvPackedPolyPSIDecryptResidues ⟨2 ^ m, t, ζ.val, q, b, ell, kPsi, rPsi⟩
        (kskResidues rlk) (bsgsCoeffBlocks k r cs) (slotMatrixResidues masks)
        (slotBinsResidues bins) (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (BFV.decrypt t s
        (slotPSIBFV hm ζ hprim b ell rlk kPsi rPsi masks bins
          (BFV.bfvPolyEvalBSGS t b ell rlk k r cs ct))).coeffs := by
  by_cases hqz : q = 0
  · dsimp only [bfvPackedPolyPSIDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (hqz ▸ Nat.zero_le 1)),
      BFV.decrypt_eq_zero_of_le_one (Or.inl (hqz ▸ Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hqz
    dsimp only [bfvPackedPolyPSIDecryptResidues]
    rw [BFV.bfvPolyEvalBSGSResidues_eq b k r (fun _ _ => hqpos),
      slotPSIBFVResidues_eq hm ζ hprim b kPsi rPsi (fun _ _ => hqpos),
      BFV.bfvDecryptResidues_eq]

/-- `bgvRNSMulDecryptResidues` agrees with `BGV.rnsDecrypt ∘ BGV.rnsMulModSwitch` under the
coprimality guard inherited from `BGV.bgvRNSMulModSwitchResidues_eq`. -/
theorem bgvRNSMulDecryptResidues_eq {k d t : ℕ} (B : RNSBasis (k + 1))
    (hcop_t : d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k)))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (s : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    bgvRNSMulDecryptResidues d t (List.ofFn B.q) (rnsRelinKeyResidues B rlk)
        (rnsPolyResidues B s) (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      polyResidues (BGV.rnsDecrypt t B.init (fun i => s i.castSucc)
        (BGV.rnsMulModSwitch t B rlk rct₁ rct₂)).coeffs := by
  have hqs : (List.ofFn B.q).dropLast = List.ofFn B.init.q := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [RNSBasis.init]
  have hs : (rnsPolyResidues B s).dropLast = rnsPolyResidues B.init (fun i => s i.castSucc) := by
    simp only [rnsPolyResidues, List.ofFn_succ', List.concat_eq_append]
    simp only [List.dropLast_concat]
    rfl
  dsimp only [bgvRNSMulDecryptResidues]
  rw [BGV.bgvRNSMulModSwitchResidues_eq B hcop_t, hqs, hs]
  exact BGV.bgvRNSDecryptResidues_eq B.init (fun i => s i.castSucc) _

/-- `bfvRNSEncryptMulDecryptResidues` agrees with `BFV.rnsDecrypt ∘ BFV.rnsMul ∘ BFV.rnsEncrypt`
under the three coprimality guards inherited from `BFV.bfvRNSMulResidues_eq`, each gated on
`t ≠ 1` (since `hpsRNSBFVDecryptDyadicResidues` and `BFV.rnsDecrypt` both collapse to zero at
`t = 1`). -/
theorem bfvRNSEncryptMulDecryptResidues_eq {k k' d t prec mSk : ℕ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : t ≠ 1 → d ≠ 0 → ∀ l : Fin k', ¬ B'.q l ∣ t → Nat.Coprime B.Q (B'.q l))
    (hQsk : t ≠ 1 → d ≠ 0 → ¬ B.Q ∣ B'.Q → ¬ mSk ∣ t → Nat.Coprime B.Q mSk)
    (hPsk : t ≠ 1 → d ≠ 0 → ¬ B.Q ∣ B'.Q → t ≠ 0 → Nat.Coprime B'.Q mSk)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (v : Negacyclic ℤ d) (m₁ : Negacyclic (ZMod t) d)
    (rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bfvRNSEncryptMulDecryptResidues ⟨d, t, prec, mSk, List.ofFn B.q, List.ofFn B'.q⟩
        (rnsRelinKeyResidues B rlk) (rnsPolyResidues B s) (rnsPolyResidues B a)
        (List.ofFn v.coeffs) (polyResidues m₁.coeffs) (rnsCtResidues B rct₂) =
      polyResidues (BFV.rnsDecrypt B t prec s
        (BFV.rnsMul B B' mSk t prec rlk (BFV.rnsEncrypt t B s a v m₁) rct₂)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    refine List.ext_getElem
      (by simp [bfvRNSEncryptMulDecryptResidues, BFV.bfvRNSDecryptResidues,
        hpsRNSBFVDecryptDyadicResidues, polyResidues])
      fun _ _ _ => by
        simp only [bfvRNSEncryptMulDecryptResidues, BFV.bfvRNSDecryptResidues,
          hpsRNSBFVDecryptDyadicResidues, List.getElem_map, Nat.mod_one,
          polyResidues, List.getElem_ofFn]
        exact (congrArg ZMod.val (Subsingleton.elim (_ : ZMod 1) 0)).symm
  · dsimp only [bfvRNSEncryptMulDecryptResidues]
    rw [BFV.bfvRNSEncryptResidues_eq, BFV.bfvRNSMulResidues_eq B B' (hQP ht1) (hQsk ht1) (hPsk ht1),
      BFV.bfvRNSDecryptResidues_eq]

/-- `bgvSlotPipelineDecryptResidues` agrees with the composed 2D-convolution, hoisted BSGS, Benes
network, matrix-multiplication, inner-product, and BGV decryption spec whenever `0 < q`. -/
theorem bgvSlotPipelineDecryptResidues_eq {m t q ell r height width kH kW n₁ n₂ b : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hr : r * r = 2 ^ m / 2) (hq : 0 < q)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (convRotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ell)
    (convMasks : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ell)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ell)
    (diagPts : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ell)
    (layers : List (BenesEncodedLayer m))
    (mmRotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ell)
    (rlk : KeySwitchKey (2 ^ m) q ell)
    (ipRotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ell)
    (swapKey : KeySwitchKey (2 ^ m) q ell)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (ct ctB ctRef : Ciphertext (2 ^ m) q) :
    let keys : PackedBGVSlotKeys := {
      convRotKeys := List.ofFn fun dr => List.ofFn fun dc => kskResidues (convRotKeys dr dc)
      convMasks := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (convMasks dr dc).coeffs
      invBabyKeys := List.ofFn fun j => kskResidues (invBabyKeys j)
      giantKeys := List.ofFn fun i => kskResidues (giantKeys i)
      diagPts := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPts i j).coeffs
      rotFwd := List.ofFn fun i => kskResidues (rotFwd i)
      rotBwd := List.ofFn fun i => kskResidues (rotBwd i)
      layers := layers.map benesEncodedLayerResidues
      mmRotKeys := List.ofFn fun δ => kskResidues (mmRotKeys δ)
      rlk := kskResidues rlk
      ipRotKeys := List.ofFn fun j => kskResidues (ipRotKeys j)
      swapKey := kskResidues swapKey
    }
    bgvSlotPipelineDecryptResidues ⟨t, q, b, ell, r, ζ.val, height, width⟩ keys
        (polyResidues s.coeffs) (ctResidues ct) (ctResidues ctB) (ctResidues ctRef) =
      let ctConv := slotConv2D b ell height width convRotKeys convMasks ct
      let ctLin := hoistedBsgsDiag b ell n₁ n₂ invBabyKeys giantKeys diagPts ctConv
      let ctPerm := homBenesPerm b rotFwd rotBwd layers ctLin
      let ctMm := slotMatMulBGV hm hr ζ hprim b mmRotKeys rlk ctPerm ctB
      let ctIp := bgvInnerProduct b ell rlk ipRotKeys swapKey ctMm ctRef
      polyResidues (BGV.decrypt t s ctIp).coeffs := by
  have hd : 2 * (r * r) = 2 ^ m := by
    rw [hr]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, pow_add, pow_one]
    omega
  let : NeZero q := ⟨hq.ne'⟩
  dsimp only [bgvSlotPipelineDecryptResidues]
  rw [hd, slotConv2DResidues_eq b (fun _ => hq), hoistedBsgsDiagResidues_eq b (fun _ _ => hq),
    homBenesPermResidues_eq b layers (fun _ => hq),
    slotMatMulBGVResidues_eq hm hr hq ζ hprim b,
    bgvInnerProductResidues_eq b hq, BGV.bgvDecryptResidues_eq]

/-- `bgvDoubleHoistedDecryptResidues` agrees with `BGV.decrypt ∘ doubleHoistedHybridBsgsDiag`
whenever `n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 1 → 0 < Q` and the hybrid coprimality guard holds (at `t = 1`,
both sides collapse to zero). -/
theorem bgvDoubleHoistedDecryptResidues_eq {m Q t b ell P n₁ n₂ : ℕ}
    (hQ : n₁ ≠ 0 → n₂ ≠ 0 → t ≠ 1 → 0 < Q)
    (hcop_t : n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → Q ≠ 1 → P ≠ 0 → ell ≠ 0 → b ≠ 0 →
      ¬ Q * P ∣ t → Nat.Coprime t P)
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ell)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ell)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod Q) (2 ^ m)) (ct : Ciphertext (2 ^ m) Q) :
    bgvDoubleHoistedDecryptResidues ⟨2 ^ m, t, b, ell, P, Q⟩
        (List.ofFn fun j => kskResidues (invBabyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (BGV.decrypt t s
        (doubleHoistedHybridBsgsDiag t b ell P n₁ n₂ invBabyKeys giantKeys diagPt ct)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    dsimp only [bgvDoubleHoistedDecryptResidues]
    rw [BGV.bgvDecryptResidues_t_one,
      show BGV.decrypt 1 s _ = 0 from Negacyclic.ext <| funext fun _ => Subsingleton.elim _ 0,
      Negacyclic.coeffs_zero, polyResidues_zero]
  · by_cases h0 : n₁ = 0 ∨ n₂ = 0
    · have hspec : doubleHoistedHybridBsgsDiag t b ell P n₁ n₂ invBabyKeys giantKeys diagPt ct =
          0 := by rcases h0 with rfl | rfl <;> simp [doubleHoistedHybridBsgsDiag]
      have hnat : doubleHoistedHybridBsgsDiagResidues (2 ^ m) t b ell P Q
          (List.ofFn fun j => kskResidues (invBabyKeys j))
          (List.ofFn fun i => kskResidues (giantKeys i))
          (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
          (ctResidues ct) = ctResidues (0 : Ciphertext (2 ^ m) Q) := by
        rcases h0 with rfl | rfl <;>
          simp [doubleHoistedHybridBsgsDiagResidues, ctResidues_zero]
      dsimp only [bgvDoubleHoistedDecryptResidues]
      rw [hnat, hspec, BGV.bgvDecryptResidues_zero_ct]
    · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
      let : NeZero Q := ⟨(hQ hn₁ hn₂ ht1).ne'⟩
      dsimp only [bgvDoubleHoistedDecryptResidues]
      rw [doubleHoistedHybridBsgsDiagResidues_eq (fun h1 h2 => hQ h1 h2 ht1) hcop_t,
        BGV.bgvDecryptResidues_eq]

/-- `bfvSlotMatMulDecryptResidues` agrees unconditionally with `BFV.decrypt ∘ slotMatMulBFV`. -/
theorem bfvSlotMatMulDecryptResidues_eq {m t q ell r : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rotKeys : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ell)
    (rlk : KeySwitchKey (2 ^ m) q ell) (s : Negacyclic (ZMod q) (2 ^ m))
    (ctA ctB : Ciphertext (2 ^ m) q) :
    bfvSlotMatMulDecryptResidues t q b ell r ζ.val
        (List.ofFn fun δ => kskResidues (rotKeys δ)) (kskResidues rlk)
        (polyResidues s.coeffs) (ctResidues ctA) (ctResidues ctB) =
      polyResidues (BFV.decrypt t s
        (slotMatMulBFV hm hr ζ hprim b rotKeys rlk ctA ctB)).coeffs := by
  have hd : 2 * (r * r) = 2 ^ m := by
    rw [hr]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, pow_add, pow_one]
    omega
  dsimp only [bfvSlotMatMulDecryptResidues]
  rw [hd, slotMatMulBFVResidues_eq hm hr ζ hprim b, BFV.bfvDecryptResidues_eq]

/-- `ckksInnerProductDecryptResidues` agrees unconditionally with
`centerLiftPoly ∘ phase ∘ ckksInnerProduct` for all `m, q, q', b, ell : ℕ` (including `q' = 0`,
where `CKKS.rescale` yields `0`). -/
theorem ckksInnerProductDecryptResidues_eq {m q q' ell : ℕ} (b : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ell)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q' ell)
    (s : Negacyclic (ZMod q') (2 ^ m)) (ct₁ ct₂ : Ciphertext (2 ^ m) q) :
    ckksInnerProductDecryptResidues (2 ^ m) q q' b ell (kskResidues rlk)
        (List.ofFn fun r => kskResidues (rotKeys r))
        (polyResidues s.coeffs) (ctResidues ct₁) (ctResidues ct₂) =
      List.ofFn (centerLiftPoly ((ckksInnerProduct b ell rlk rotKeys ct₁ ct₂).phase s)).coeffs := by
  dsimp only [ckksInnerProductDecryptResidues]
  rw [ckksInnerProductResidues_eq b]
  by_cases hq' : q' = 0
  · subst hq'
    have h0 : ckksInnerProduct b ell rlk rotKeys ct₁ ct₂ = 0 := by
      have hres0 := CKKS.rescale_eq_zero_of_le_one (Or.inr (Nat.zero_le 1))
        (mulRelin b ell rlk ct₁ ct₂)
      rw [ckksInnerProduct, materializeCiphertext_eq, hres0]
      exact totalSumsCt_zero_ct b rotKeys
    rw [h0, ctResidues_zero, CKKS.ckksDecryptIntResidues_zero_ct (2 ^ m) 0 _ _
      (fun _ hx => List.eq_of_mem_replicate hx) (fun _ hx => List.eq_of_mem_replicate hx)]
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp [Ciphertext.phase, coeffs_centerLiftPoly]
  · exact CKKS.ckksDecryptIntResidues_eq (fun _ => hq') s _

/-- `bfvEvalLUTDecryptResidues` agrees with `BFV.decrypt ∘ bfvEvalLUT` with no `0 < q` guard and
with `Odd q` gated on `q ≠ 0 → 2 ≤ t →` (at `q = 0` or `t ≤ 1`, both sides collapse to zero). -/
theorem bfvEvalLUTDecryptResidues_eq {m t q ell n₁ n₂ ellG ellKs ellPk n : ℕ}
    (b bG bKs bPk : ℕ)
    (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → q ≠ 0 → 2 ≤ t → Odd q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ell)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ell)
    (swapKey : KeySwitchKey (2 ^ m) q ell)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ellG)
    (ksk : TFHE.LWEKeySwitchKey (2 ^ m) n q ellKs)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : CoeffExpansion.ExpandKey m m q ellPk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    let keys : PackedEvalLUTKeys := {
      babyKeys := List.ofFn fun j => kskResidues (babyKeys j)
      giantKeys := List.ofFn fun i => kskResidues (giantKeys i)
      swapKey := kskResidues swapKey
      diagSameS2C := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameS2C i j).coeffs
      diagCrossS2C := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossS2C i j).coeffs
      bk := TFHE.bkResidues bk
      ksk := TFHE.lweKSKResidues ksk
      tv := polyResidues (TFHE.testPoly f).coeffs
      expKeys := CoeffExpansion.expandKeyResidues expKeys
      diagSameC2S := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs
      diagCrossC2S := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs
    }
    bfvEvalLUTDecryptResidues ⟨2 ^ m, t, q, b, bG, bKs, bPk, ell, ellG, ellKs, ellPk⟩ keys
        (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (BFV.decrypt t s
        (BFVSchemeSwitch.bfvEvalLUT b bG bKs bPk babyKeys giantKeys swapKey
          diagSameS2C diagCrossS2C bk ksk f expKeys diagSameC2S diagCrossC2S ct)).coeffs := by
  by_cases h : q = 0 ∨ t ≤ 1
  · dsimp only [bfvEvalLUTDecryptResidues]
    rw [BFV.bfvDecryptResidues_eq_replicate_zero (h.imp_left (· ▸ Nat.zero_le 1)),
      BFV.decrypt_eq_zero_of_le_one (h.imp_left (· ▸ Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  · obtain ⟨hqz, ht1⟩ := not_or.mp h
    have ht2 : 2 ≤ t := by omega
    dsimp only [bfvEvalLUTDecryptResidues]
    rw [BFVSchemeSwitch.bfvEvalLUTResidues_eq b bG bKs bPk
        (fun _ _ => Nat.pos_of_ne_zero hqz) (fun h1 h2 hm => hodd h1 h2 hm hqz ht2),
      BFV.bfvDecryptResidues_eq]

/-- `bgvEvalLUTDecryptResidues` agrees with `BGV.decrypt ∘ bgvEvalLUT` with `0 < q` and `Odd q`
gated on `2 ≤ t` (when `n₁ = 0 ∨ n₂ = 0 ∨ t ≤ 1`, both sides collapse to zero). -/
theorem bgvEvalLUTDecryptResidues_eq {m t q ell n₁ n₂ ellG ellKs ellPk n : ℕ}
    (b bG bKs bPk : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → 2 ≤ t → 0 < q)
    (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → 2 ≤ t → ¬ q ∣ t → Odd q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ell)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ell)
    (swapKey : KeySwitchKey (2 ^ m) q ell)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ellG)
    (ksk : TFHE.LWEKeySwitchKey (2 ^ m) n q ellKs)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : CoeffExpansion.ExpandKey m m q ellPk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    let keys : PackedEvalLUTKeys := {
      babyKeys := List.ofFn fun j => kskResidues (babyKeys j)
      giantKeys := List.ofFn fun i => kskResidues (giantKeys i)
      swapKey := kskResidues swapKey
      diagSameS2C := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameS2C i j).coeffs
      diagCrossS2C := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossS2C i j).coeffs
      bk := TFHE.bkResidues bk
      ksk := TFHE.lweKSKResidues ksk
      tv := polyResidues (TFHE.testPoly f).coeffs
      expKeys := CoeffExpansion.expandKeyResidues expKeys
      diagSameC2S := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs
      diagCrossC2S := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs
    }
    bgvEvalLUTDecryptResidues ⟨2 ^ m, t, q, b, bG, bKs, bPk, ell, ellG, ellKs, ellPk⟩ keys
        (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (BGV.decrypt t s
        (BGVSchemeSwitch.bgvEvalLUT t b bG bKs bPk babyKeys giantKeys swapKey
          diagSameS2C diagCrossS2C bk ksk f expKeys diagSameC2S diagCrossC2S ct)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    dsimp only [bgvEvalLUTDecryptResidues]
    rw [BGV.bgvDecryptResidues_t_one,
      show BGV.decrypt 1 s _ = 0 from Negacyclic.ext <| funext fun _ => Subsingleton.elim _ 0,
      Negacyclic.coeffs_zero, polyResidues_zero]
  · dsimp only [bgvEvalLUTDecryptResidues]
    rw [BGVSchemeSwitch.bgvEvalLUTResidues_eq b bG bKs bPk
        (fun h1 h2 ht0 => hq h1 h2 (by omega))
        (fun h1 h2 hm hdvd => hodd h1 h2 hm (by
          by_cases ht0 : t = 0
          · subst ht0
            exact absurd (dvd_zero q) hdvd
          · omega) hdvd)]
    by_cases h0 : n₁ = 0 ∨ n₂ = 0 ∨ t = 0
    · rw [BGVSchemeSwitch.bgvEvalLUT_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (h0.imp_right (Or.imp_right (· ▸ dvd_zero q))),
        BGV.bgvDecryptResidues_zero_ct]
    · push Not at h0
      let : NeZero q := ⟨(hq h0.1 h0.2.1 (by omega)).ne'⟩
      exact BGV.bgvDecryptResidues_eq s _

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem compareParams_polyTime {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedCompareParams} (hp : ComputableInPolyTime p enc encPackedCompareParams) :
    ComputableInPolyTime (fun x => (p x).d) enc encUnary ∧
      ComputableInPolyTime (fun x => (p x).t) enc encUnary ∧
      ComputableInPolyTime (fun x => (p x).t) enc encNat ∧
      ComputableInPolyTime (fun x => (p x).q) enc encNat ∧
      ComputableInPolyTime (fun x => (p x).b) enc encNat ∧
      ComputableInPolyTime (fun x => (p x).ell) enc encNat ∧
      ComputableInPolyTime (fun x => (p x).powExp) enc encNat ∧
      ComputableInPolyTime (fun x => (p x).oddTerms) enc encUnary := by
  have htU : ComputableInPolyTime (fun x => (p x).t) enc encUnary := by realize_ppt
  exact ⟨by realize_ppt, htU, ComputableInPolyTime.unary_to_binary.comp htU, by realize_ppt,
    by realize_ppt, by realize_ppt, by realize_ppt, by realize_ppt⟩

/-- `bgvCompareDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvCompareDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedCompareParams} {rlk : α → List (List ℕ × List ℕ)}
    {c : α → ℕ → ℕ} {ctA ctB : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encPackedCompareParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hc : ComputableInPolyTime (fun x : α × ℕ => c x.1 x.2) (encProd enc encUnary) encNat)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (hpart : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => bgvCompareDecryptResidues (p x) (rlk x) (c x) (ctA x) (ctB x) (partials x))
      enc (encList encNat) := by
  obtain ⟨hd, htU, htB, hq, hb, hell, hpow, hodd⟩ := compareParams_polyTime hp
  have heq := BGV.computableInPolyTime_bgvEqResidues hd htB hq hb hell hrlk hA hB
  have hlt := BGV.computableInPolyTime_bgvLtResidues hd htU hq hb hell hrlk hA hB
  have hpw := BGV.computableInPolyTime_bgvPowResidues hd hq hb hell hrlk hA hpow
  have hos := BGV.computableInPolyTime_bgvOddSumResidues hd htB hq hb hell hrlk hc hA hodd
  have hsg := BGV.computableInPolyTime_bgvSignResidues hd htU hq hb hell hrlk hA
  have hsel1 := BGV.computableInPolyTime_bgvSelectResidues hd hq hb hell hrlk hlt hos hsg
  have hsel2 := BGV.computableInPolyTime_bgvSelectResidues hd hq hb hell hrlk heq hpw hsel1
  exact ThresholdFHE.computableInPolyTime_bgvDecryptResidues hd htB hq hsel2 hpart

/-- `bfvCompareDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfvCompareDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedCompareParams} {rlk : α → List (List ℕ × List ℕ)}
    {c : α → ℕ → ℕ} {ctA ctB : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encPackedCompareParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hc : ComputableInPolyTime (fun x : α × ℕ => c x.1 x.2) (encProd enc encUnary) encNat)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues)
    (hpart : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => bfvCompareDecryptResidues (p x) (rlk x) (c x) (ctA x) (ctB x) (partials x))
      enc (encList encNat) := by
  obtain ⟨hd, htU, htB, hq, hb, hell, hpow, hodd⟩ := compareParams_polyTime hp
  have heq := BFV.computableInPolyTime_bfvEqResidues hd htB hq hb hell hrlk hA hB
  have hlt := BFV.computableInPolyTime_bfvLtResidues hd htU hq hb hell hrlk hA hB
  have hpw := BFV.computableInPolyTime_bfvPowResidues hd htB hq hb hell hrlk hA hpow
  have hos := BFV.computableInPolyTime_bfvOddSumResidues hd htB hq hb hell hrlk hc hA hodd
  have hsg := BFV.computableInPolyTime_bfvSignResidues hd htU hq hb hell hrlk hA
  have hsel1 := BFV.computableInPolyTime_bfvSelectResidues hd htB hq hb hell hrlk hlt hos hsg
  have hsel2 := BFV.computableInPolyTime_bfvSelectResidues hd htB hq hb hell hrlk heq hpw hsel1
  exact ThresholdFHE.computableInPolyTime_bfvDecryptResidues hd htB hq hsel2 hpart

/-- `bgvPackedPolyPSIDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvPackedPolyPSIDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedPolyPSIParams} {rlk : α → List (List ℕ × List ℕ)}
    {blocks : α → List (List ℤ)} {masks : α → List ℕ × List ℕ}
    {bins : α → List (List ℕ) × List (List ℕ)}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedPolyPSIParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbl : ComputableInPolyTime blocks enc (encList (encList encIntBin)))
    (hm : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbn : ComputableInPolyTime bins enc encSlotBinsResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvPackedPolyPSIDecryptResidues (p x) (rlk x) (blocks x) (masks x) (bins x)
        (s x) (ct x))
      enc (encList encNat) := by
  have hpoly : ComputableInPolyTime
      (fun x => BGV.bgvPolyEvalBSGSResidues (p x).d (p x).q (p x).b (p x).ell
        (rlk x) (blocks x) (ct x))
      enc encCtResidues := by realize_ppt
  have hpsi : ComputableInPolyTime
      (fun x => slotPSIBGVResidues (p x).t (p x).zeta (p x).q (p x).b (p x).ell
        (p x).kPsi (p x).rPsi (rlk x) (masks x) (bins x)
        (BGV.bgvPolyEvalBSGSResidues (p x).d (p x).q (p x).b (p x).ell
          (rlk x) (blocks x) (ct x)))
      enc encCtResidues := by realize_ppt
  unfold bgvPackedPolyPSIDecryptResidues
  realize_ppt

/-- `bfvPackedPolyPSIDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfvPackedPolyPSIDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedPolyPSIParams} {rlk : α → List (List ℕ × List ℕ)}
    {blocks : α → List (List ℤ)} {masks : α → List ℕ × List ℕ}
    {bins : α → List (List ℕ) × List (List ℕ)}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedPolyPSIParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbl : ComputableInPolyTime blocks enc (encList (encList encIntBin)))
    (hm : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbn : ComputableInPolyTime bins enc encSlotBinsResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvPackedPolyPSIDecryptResidues (p x) (rlk x) (blocks x) (masks x) (bins x)
        (s x) (ct x))
      enc (encList encNat) := by
  have hpoly : ComputableInPolyTime
      (fun x => BFV.bfvPolyEvalBSGSResidues (p x).d (p x).t (p x).q (p x).b (p x).ell
        (rlk x) (blocks x) (ct x))
      enc encCtResidues := by realize_ppt
  have hpsi : ComputableInPolyTime
      (fun x => slotPSIBFVResidues (p x).t (p x).zeta (p x).q (p x).b (p x).ell
        (p x).kPsi (p x).rPsi (rlk x) (masks x) (bins x)
        (BFV.bfvPolyEvalBSGSResidues (p x).d (p x).t (p x).q (p x).b (p x).ell
          (rlk x) (blocks x) (ct x)))
      enc encCtResidues := by realize_ppt
  unfold bfvPackedPolyPSIDecryptResidues
  realize_ppt

/-- `bgvRNSMulDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSMulDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {qs : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))} {s : α → List (List ℕ)}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => bgvRNSMulDecryptResidues (d x) (t x) (qs x) (rlk x) (s x) (ct₁ x) (ct₂ x))
      enc (encList encNat) := by
  have hmul := BGV.computableInPolyTime_bgvRNSMulModSwitchResidues hd ht hqs hrlk h1 h2
  have hqsDrop : ComputableInPolyTime (fun x => (qs x).dropLast) enc (encList encNat) :=
    ComputableInPolyTime.listDropLast hqs
  have hsDrop : ComputableInPolyTime (fun x => (s x).dropLast) enc encPolyVecResidues :=
    ComputableInPolyTime.listDropLast hs
  exact BGV.computableInPolyTime_bgvRNSDecryptResidues hd ht hqsDrop hsDrop hmul

/-- `bfvRNSEncryptMulDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSEncryptMulDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedBFVRNSParams}
    {rlk : α → List (List (List ℕ) × List (List ℕ))} {s a : α → List (List ℕ)}
    {v : α → List ℤ} {m₁ : α → List ℕ} {ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hp : ComputableInPolyTime p enc encPackedBFVRNSParams)
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hv : ComputableInPolyTime v enc (encList encIntBin))
    (hm₁ : ComputableInPolyTime m₁ enc (encList encNat))
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => bfvRNSEncryptMulDecryptResidues (p x) (rlk x) (s x) (a x) (v x) (m₁ x) (ct₂ x))
      enc (encList encNat) := by
  have henc : ComputableInPolyTime
      (fun x => BFV.bfvRNSEncryptResidues (p x).d (p x).t (p x).qs (s x) (a x) (v x) (m₁ x))
      enc encRNSCtResidues := by realize_ppt
  have hmul : ComputableInPolyTime
      (fun x => BFV.bfvRNSMulResidues (p x).d (p x).t (p x).prec (p x).mSk (p x).qs (p x).qsExt
        (rlk x) (BFV.bfvRNSEncryptResidues (p x).d (p x).t (p x).qs (s x) (a x) (v x) (m₁ x))
        (ct₂ x))
      enc encRNSCtResidues := by realize_ppt
  unfold bfvRNSEncryptMulDecryptResidues
  realize_ppt

/-- `bgvSlotPipelineDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvSlotPipelineDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedSlotConvParams} {keys : α → PackedBGVSlotKeys}
    {s : α → List ℕ} {ct ctB ctRef : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedSlotConvParams)
    (hk : ComputableInPolyTime keys enc encPackedBGVSlotKeys)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hctB : ComputableInPolyTime ctB enc encCtResidues)
    (hctRef : ComputableInPolyTime ctRef enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvSlotPipelineDecryptResidues (p x) (keys x) (s x) (ct x) (ctB x) (ctRef x))
      enc (encList encNat) := by
  have hr : ComputableInPolyTime (fun x => (p x).r) enc encUnary := by realize_ppt
  have hd : ComputableInPolyTime (fun x => 2 * ((p x).r * (p x).r)) enc encUnary := by
    have hrr := ComputableInPolyTime.unary_mul.comp (hr.prod hr)
    have h2 : ComputableInPolyTime (fun _ : α => 2) enc encUnary := by realize_ppt
    exact ComputableInPolyTime.unary_mul.comp (h2.prod hrr)
  have hconv : ComputableInPolyTime
      (fun x => slotConv2DResidues (2 * ((p x).r * (p x).r)) (p x).q (p x).b (p x).ell
        (p x).height (p x).width (keys x).convRotKeys (keys x).convMasks (ct x))
      enc encCtResidues := by realize_ppt
  have hlin : ComputableInPolyTime
      (fun x => hoistedBsgsDiagResidues (2 * ((p x).r * (p x).r)) (p x).q (p x).b (p x).ell
        (keys x).invBabyKeys (keys x).giantKeys (keys x).diagPts
        (slotConv2DResidues (2 * ((p x).r * (p x).r)) (p x).q (p x).b (p x).ell
          (p x).height (p x).width (keys x).convRotKeys (keys x).convMasks (ct x)))
      enc encCtResidues := by realize_ppt
  have ht : ComputableInPolyTime (fun x => (p x).t) enc encNat := by realize_ppt
  have hq : ComputableInPolyTime (fun x => (p x).q) enc encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun x => (p x).b) enc encNat := by realize_ppt
  have hell : ComputableInPolyTime (fun x => (p x).ell) enc encNat := by realize_ppt
  have hzeta : ComputableInPolyTime (fun x => (p x).zeta) enc encNat := by realize_ppt
  have hrotFwd : ComputableInPolyTime (fun x => (keys x).rotFwd)
      enc (encList encKeySwitchKeyResidues) := by realize_ppt
  have hrotBwd : ComputableInPolyTime (fun x => (keys x).rotBwd)
      enc (encList encKeySwitchKeyResidues) := by realize_ppt
  have hlayers : ComputableInPolyTime (fun x => (keys x).layers)
      enc (encList encBenesEncodedLayerResidues) := by realize_ppt
  have hmmRot : ComputableInPolyTime (fun x => (keys x).mmRotKeys)
      enc (encList encKeySwitchKeyResidues) := by realize_ppt
  have hrlk : ComputableInPolyTime (fun x => (keys x).rlk) enc encKeySwitchKeyResidues := by
    realize_ppt
  have hipRot : ComputableInPolyTime (fun x => (keys x).ipRotKeys)
      enc (encList encKeySwitchKeyResidues) := by realize_ppt
  have hswap : ComputableInPolyTime (fun x => (keys x).swapKey) enc encKeySwitchKeyResidues := by
    realize_ppt
  have hperm := computableInPolyTime_homBenesPermResidues hd hq hb hell hrotFwd hrotBwd hlayers hlin
  have hmm := computableInPolyTime_slotMatMulBGVResidues ht hq hb hell hr hzeta hmmRot hrlk
    hperm hctB
  have hip := computableInPolyTime_bgvInnerProductResidues hd hq hb hell hrlk hipRot hswap
    hmm hctRef
  exact BGV.computableInPolyTime_bgvDecryptResidues hd ht hq hs hip

/-- `bgvDoubleHoistedDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvDoubleHoistedDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedHybridBSGSParams}
    {invBabyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List (List ℤ))} {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedHybridBSGSParams)
    (hbaby : ComputableInPolyTime invBabyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvDoubleHoistedDecryptResidues (p x) (invBabyKeys x) (giantKeys x) (diagPts x)
        (s x) (ct x))
      enc (encList encNat) := by
  have hlin : ComputableInPolyTime
      (fun x => doubleHoistedHybridBsgsDiagResidues (p x).d (p x).t (p x).b (p x).ell
        (p x).modP (p x).modQ (invBabyKeys x) (giantKeys x) (diagPts x) (ct x))
      enc encCtResidues := by realize_ppt
  unfold bgvDoubleHoistedDecryptResidues
  realize_ppt

/-- `bfvSlotMatMulDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfvSlotMatMulDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {t q b ell r zeta : α → ℕ}
    {rotKeys : α → List (List (List ℕ × List ℕ))} {rlk : α → List (List ℕ × List ℕ)}
    {s : α → List ℕ} {ctA ctB : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hell : ComputableInPolyTime ell enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hzeta : ComputableInPolyTime zeta enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvSlotMatMulDecryptResidues (t x) (q x) (b x) (ell x) (r x) (zeta x)
        (rotKeys x) (rlk x) (s x) (ctA x) (ctB x))
      enc (encList encNat) := by
  have hd : ComputableInPolyTime (fun x => 2 * (r x * r x)) enc encUnary := by
    have hrr := ComputableInPolyTime.unary_mul.comp (hr.prod hr)
    have h2 : ComputableInPolyTime (fun _ : α => 2) enc encUnary := by realize_ppt
    exact ComputableInPolyTime.unary_mul.comp (h2.prod hrr)
  have hmm := computableInPolyTime_slotMatMulBFVResidues ht hq hb hell hr hzeta hrot hrlk hA hB
  exact BFV.computableInPolyTime_bfvDecryptResidues hd ht hq hs hmm

/-- `ckksInnerProductDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ckksInnerProductDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ell : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {rotKeys : α → List (List (List ℕ × List ℕ))}
    {s : α → List ℕ} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hell : ComputableInPolyTime ell enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hs : ComputableInPolyTime s enc (encList encNat))
    (h1 : ComputableInPolyTime ct₁ enc encCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInnerProductDecryptResidues (d x) (q x) (q' x) (b x) (ell x)
        (rlk x) (rotKeys x) (s x) (ct₁ x) (ct₂ x))
      enc (encList encIntBin) := by
  have hip := computableInPolyTime_ckksInnerProductResidues hd hq hq' hb hell hrlk hrot h1 h2
  exact CKKS.computableInPolyTime_ckksDecryptIntResidues hd hq' hs hip

/-- `bfvEvalLUTDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalLUTDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedEvalLUTParams} {keys : α → PackedEvalLUTKeys}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedEvalLUTParams)
    (hk : ComputableInPolyTime keys enc encPackedEvalLUTKeys)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvEvalLUTDecryptResidues (p x) (keys x) (s x) (ct x))
      enc (encList encNat) := by
  have hev : ComputableInPolyTime
      (fun x => BFVSchemeSwitch.bfvEvalLUTResidues (p x).d (p x).q (p x).b (p x).bG (p x).bKs
        (p x).bPk (p x).ell (p x).ellG (p x).ellKs (p x).ellPk (keys x).babyKeys
        (keys x).giantKeys (keys x).swapKey (keys x).diagSameS2C (keys x).diagCrossS2C
        (keys x).bk (keys x).ksk (keys x).tv (keys x).expKeys (keys x).diagSameC2S
        (keys x).diagCrossC2S (ct x))
      enc encCtResidues := by realize_ppt
  unfold bfvEvalLUTDecryptResidues
  realize_ppt

/-- `bgvEvalLUTDecryptResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalLUTDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {p : α → PackedEvalLUTParams} {keys : α → PackedEvalLUTKeys}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encPackedEvalLUTParams)
    (hk : ComputableInPolyTime keys enc encPackedEvalLUTKeys)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvEvalLUTDecryptResidues (p x) (keys x) (s x) (ct x))
      enc (encList encNat) := by
  have hev : ComputableInPolyTime
      (fun x => BGVSchemeSwitch.bgvEvalLUTResidues (p x).d (p x).t (p x).q (p x).b (p x).bG
        (p x).bKs (p x).bPk (p x).ell (p x).ellG (p x).ellKs (p x).ellPk (keys x).babyKeys
        (keys x).giantKeys (keys x).swapKey (keys x).diagSameS2C (keys x).diagCrossS2C
        (keys x).bk (keys x).ksk (keys x).tv (keys x).expKeys (keys x).diagSameC2S
        (keys x).diagCrossC2S (ct x))
      enc encCtResidues := by realize_ppt
  unfold bgvEvalLUTDecryptResidues
  realize_ppt

/-! ### 5. Closed Active, Boundary, and Guard-Separation Witnesses -/

section Witnesses

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem slotSparseDiagPtResidues_5_2_one
    (hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1)) :
    slotSparseDiagPtResidues 5 2 [1] = [1, 0] := by
  have heq := slotSparseDiagPtResidues_eq (m := 1) (t := 5) (by decide) 2 hprim
    (1 : Matrix (Fin (2 ^ 1 / 2)) (Fin (2 ^ 1 / 2)) (ZMod 5)) ⟨0, by decide⟩
  have hinv : (batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim).symm
      (fun _ _ => (1 : ZMod 5)) = 1 :=
    (RingEquiv.symm_apply_eq _).mpr (by
      ext r c
      exact (congrFun (congrFun
        (map_one (batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim)) r) c).symm)
  have hcl : centerLiftPoly (1 : Negacyclic (ZMod 5) 2) = Negacyclic.ofCoeffs ![1, 0] := by
    decide
  have hmat : ∀ j : Fin (2 ^ 1 / 2),
      (1 : Matrix (Fin (2 ^ 1 / 2)) (Fin (2 ^ 1 / 2)) (ZMod 5)) j (j + ⟨0, by decide⟩) = 1 := by
    intro j
    fin_cases j
    rfl
  have h1 : slotSparseDiagPt (m := 1) (t := 5) (by decide) 2 hprim 1 ⟨0, by decide⟩ =
      Negacyclic.ofCoeffs ![1, 0] := by
    simp only [slotSparseDiagPt, hmat, hinv, hcl, materializePoly_eq]
  have hlist : (List.ofFn fun j : Fin (2 ^ 1 / 2) =>
      ((1 : Matrix (Fin (2 ^ 1 / 2)) (Fin (2 ^ 1 / 2)) (ZMod 5)) j (j + ⟨0, by decide⟩)).val) =
      [1] := by
    simp only [hmat, ZMod.val_one]
    rfl
  simpa only [hlist, h1, show (2 : ZMod 5).val = 2 from rfl,
    show List.ofFn (![1, 0] : Fin 2 → ℤ) = [1, 0] by decide] using heq

-- Shared witness fixtures (reused across W1a–W2c).
private def witKsk37Res : List (List ℕ × List ℕ) := [([1, 2], [3, 1]), ([2, 0], [4, 2])]
private def witKsk37 : KeySwitchKey 2 37 2 :=
  ⟨fun j => if j.val = 0 then ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩
    else ⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![4, 2]⟩⟩
private def witCtA37 : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![3, 1]⟩
private def witCtB37 : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![5, 2]⟩
private def witDiag1 : Fin 1 → Fin 1 → Negacyclic ℤ 2 := fun _ _ => Negacyclic.ofCoeffs ![1, 0]
private def witEvalLUTKeys {q n₁ n : ℕ} (inv : Fin n₁ → KeySwitchKey 2 q 2)
    (gia : Fin 1 → KeySwitchKey 2 q 2) (swap : KeySwitchKey 2 q 2)
    (diag : Fin 1 → Fin n₁ → Negacyclic ℤ 2) (bk : Fin n → RGSWCiphertext 2 q 2)
    (ksk : TFHE.LWEKeySwitchKey 2 n q 2) (exp : CoeffExpansion.ExpandKey 1 1 q 2)
    (f : ZMod 4 → ZMod q) : PackedEvalLUTKeys :=
  let ds := List.ofFn fun i => List.ofFn fun j => List.ofFn (diag i j).coeffs
  ⟨List.ofFn fun j => kskResidues (inv j), List.ofFn fun i => kskResidues (gia i),
    kskResidues swap, ds, ds, TFHE.bkResidues bk, TFHE.lweKSKResidues ksk,
    polyResidues (TFHE.testPoly (d := 2) (q := q) f).coeffs,
    CoeffExpansion.expandKeyResidues exp, ds, ds⟩
-- W1a: Active pinned outputs + agreement for BGV/BFV comparison.
private example :
    let c : ℕ → ZMod 5 := fun k => if k = 0 then 1 else 0
    let parts : Fin 1 → Negacyclic (ZMod 37) 2 := fun _ => Negacyclic.ofCoeffs ![10, 1]
    bgvCompareDecryptResidues ⟨2, 5, 37, 3, 2, 2, 1⟩ (kskResidues witKsk37) (fun k => (c k).val)
        (ctResidues witCtA37) (ctResidues witCtB37)
        (List.ofFn fun i => polyResidues (parts i).coeffs) = [4, 3] ∧
      bfvCompareDecryptResidues ⟨2, 5, 37, 3, 2, 2, 1⟩ (kskResidues witKsk37) (fun k => (c k).val)
        (ctResidues witCtA37) (ctResidues witCtB37)
        (List.ofFn fun i => polyResidues (parts i).coeffs) = [4, 0] ∧
      polyResidues (ThresholdFHE.bgvDecrypt 5 Finset.univ
        (BGV.bgvSelect 3 2 witKsk37 (BGV.bgvEq 5 3 2 witKsk37 witCtA37 witCtB37)
          (BGV.bgvPow 3 2 witKsk37 witCtA37 2)
          (BGV.bgvSelect 3 2 witKsk37 (BGV.bgvLt 5 3 2 witKsk37 witCtA37 witCtB37)
            (BGV.bgvOddSum 5 3 2 witKsk37 c witCtA37 1)
            (BGV.bgvSign 5 3 2 witKsk37 witCtA37))) parts).coeffs = [4, 3] ∧
      polyResidues (ThresholdFHE.bfvDecrypt 5 Finset.univ
        (BFV.bfvSelect 5 3 2 witKsk37 (BFV.bfvEq 5 3 2 witKsk37 witCtA37 witCtB37)
          (BFV.bfvPow 5 3 2 witKsk37 witCtA37 2)
          (BFV.bfvSelect 5 3 2 witKsk37 (BFV.bfvLt 5 3 2 witKsk37 witCtA37 witCtB37)
            (BFV.bfvOddSum 5 3 2 witKsk37 c witCtA37 1)
            (BFV.bfvSign 5 3 2 witKsk37 witCtA37))) parts).coeffs = [4, 0] := by
  intro c parts
  have hbgv := bgvCompareDecryptResidues_eq (d := 2) (t := 5) (q := 37) (b := 3) (ell := 2)
    (powExp := 2) (oddTerms := 1) witKsk37 c witCtA37 witCtB37 parts (by decide) (by decide)
  have hbfv := bfvCompareDecryptResidues_eq (d := 2) (t := 5) (q := 37) (b := 3) (ell := 2)
    (powExp := 2) (oddTerms := 1) witKsk37 c witCtA37 witCtB37 parts
  have h1 : bgvCompareDecryptResidues ⟨2, 5, 37, 3, 2, 2, 1⟩ (kskResidues witKsk37)
      (fun k => (c k).val) (ctResidues witCtA37) (ctResidues witCtB37)
      (List.ofFn fun i => polyResidues (parts i).coeffs) = [4, 3] := by decide +kernel
  have h2 : bfvCompareDecryptResidues ⟨2, 5, 37, 3, 2, 2, 1⟩ (kskResidues witKsk37)
      (fun k => (c k).val) (ctResidues witCtA37) (ctResidues witCtB37)
      (List.ofFn fun i => polyResidues (parts i).coeffs) = [4, 0] := by decide +kernel
  exact ⟨h1, h2, hbgv.symm.trans h1, hbfv.symm.trans h2⟩
private theorem witPsiSlotPt_5_2 (hm : 1 ≤ 1) (hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1))
    (masks : Fin 2 → Fin 1 → ZMod 5) (bins : Fin 2 → Fin 1 → List (ZMod 5))
    (hm_eq : masks = fun _ _ => 1) (hb_eq : bins = fun _ _ => [2])
    (idx v : ℕ) (p : Negacyclic ℤ 2)
    (hb : (psiBinCoeffs (1 : ZMod 5) [2])[idx]?.getD 0 = (v : ZMod 5))
    (hcl : centerLiftPoly (v : Negacyclic (ZMod 5) 2) = p) :
    psiSlotPlaintext (m := 1) hm 2 hprim masks bins idx = p := by
  subst hm_eq hb_eq
  have hinv : (batchEquiv hm (2 : ZMod 5) hprim).symm
      (fun _ _ => (v : ZMod 5)) = v := (RingEquiv.symm_apply_eq _).mpr <| by
    ext r c
    exact (congrFun (congrFun (map_natCast (batchEquiv hm (2 : ZMod 5) hprim) v) r) c).symm
  rw [psiSlotPlaintext]
  simp only [List.getD_eq_getElem?_getD, hb]
  exact (congrArg centerLiftPoly hinv).trans hcl
-- W1a': Active pinned output + agreement for packed BGV poly+PSI (`r = rPsi = 2`).
private example :
    let s : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ctP : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![10, 5], Negacyclic.ofCoeffs ![13, 7]⟩
    let masks : Fin 2 → Fin 1 → ZMod 5 := fun _ _ => 1
    let bins : Fin 2 → Fin 1 → List (ZMod 5) := fun _ _ => [2]
    let cs : ℕ → ℤ := fun i => if i = 0 then 1 else 2
    bgvPackedPolyPSIDecryptResidues ⟨2, 5, 2, 37, 3, 2, 1, 2⟩ (kskResidues witKsk37)
        (bsgsCoeffBlocks 1 2 cs) (slotMatrixResidues (m := 1) (t := 5) masks)
        (slotBinsResidues (m := 1) (t := 5) bins) (polyResidues s.coeffs) (ctResidues ctP) =
        [3, 3] := by
  intro s ctP masks bins cs
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hpsiG := bgvPackedPolyPSIDecryptResidues_eq (m := 1) (t := 5) (q := 37) (ell := 2) (k := 1)
    (r := 2) (kPsi := 1) (rPsi := 2) (b := 3) (by decide) 2 hprim (by decide) witKsk37 cs masks
    bins s ctP
  have hpt0 := witPsiSlotPt_5_2 (by decide) hprim masks bins rfl rfl 0 3
    (Negacyclic.ofCoeffs ![-2, 0]) (by decide) (by decide)
  have hpt1 := witPsiSlotPt_5_2 (by decide) hprim masks bins rfl rfl 1 1
    (Negacyclic.ofCoeffs ![1, 0]) (by decide) (by decide)
  let c0 := (0 : Ciphertext 2 37) + slotPlainMul (Negacyclic.ofCoeffs ![-2, 0]) ⟨0, 1⟩
  let c1 := (0 : Ciphertext 2 37) + slotPlainMul (Negacyclic.ofCoeffs ![1, 0]) ⟨0, 1⟩
  refine hpsiG.trans ?_
  simp only [slotPSIBGV, slotPolyEvalBGV, slotBSGSWith, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, or_self, ↓reduceDIte, Fin.foldl_succ, Fin.foldl_zero, Fin.val_zero,
    add_zero, materializeCiphertext_eq, hpt0, hpt1]
  change polyResidues (BGV.decrypt 5 s
    (c0 + mulRelin 3 2 witKsk37 (BGV.bgvPolyEvalBSGS 3 2 witKsk37 1 2 cs ctP) c1)).coeffs = [3, 3]
  rw [← BGV.bgvDecryptResidues_eq, ← ctAddResidues_eq, ← mulRelinResidues_eq,
    ← BGV.bgvPolyEvalBSGSResidues_eq 3 1 2 (by decide),
    show kskResidues witKsk37 = witKsk37Res by decide +kernel,
    show bsgsCoeffBlocks 1 2 cs = [[1], [2], [2], [2]] by decide +kernel,
    show polyResidues s.coeffs = [1, 2] by decide +kernel,
    show ctResidues ctP = ([10, 5], [13, 7]) by decide +kernel,
    show ctResidues c0 = ([0, 0], [35, 0]) by decide +kernel,
    show ctResidues c1 = ([0, 0], [1, 0]) by decide +kernel]
  decide +kernel
-- W1a'': Active pinned output + agreement for packed BFV poly+PSI (`r = rPsi = 2`).
private example :
    let s : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ctP : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![10, 5], Negacyclic.ofCoeffs ![13, 7]⟩
    let masks : Fin 2 → Fin 1 → ZMod 5 := fun _ _ => 1
    let bins : Fin 2 → Fin 1 → List (ZMod 5) := fun _ _ => [2]
    let cs : ℕ → ℤ := fun i => if i = 0 then 1 else 2
    bfvPackedPolyPSIDecryptResidues ⟨2, 5, 2, 37, 3, 2, 1, 2⟩ (kskResidues witKsk37)
        (bsgsCoeffBlocks 1 2 cs) (slotMatrixResidues (m := 1) (t := 5) masks)
        (slotBinsResidues (m := 1) (t := 5) bins) (polyResidues s.coeffs) (ctResidues ctP) =
        [3, 2] := by
  intro s ctP masks bins cs
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hpsiF := bfvPackedPolyPSIDecryptResidues_eq (m := 1) (t := 5) (q := 37) (ell := 2) (k := 1)
    (r := 2) (kPsi := 1) (rPsi := 2) (b := 3) (by decide) 2 hprim witKsk37 cs masks bins s ctP
  have hpt0 := witPsiSlotPt_5_2 (by decide) hprim masks bins rfl rfl 0 3
    (Negacyclic.ofCoeffs ![-2, 0]) (by decide) (by decide)
  have hpt1 := witPsiSlotPt_5_2 (by decide) hprim masks bins rfl rfl 1 1
    (Negacyclic.ofCoeffs ![1, 0]) (by decide) (by decide)
  let c0 : Ciphertext 2 37 := BFV.trivialCt 5 0 +
    slotPlainMul (Negacyclic.ofCoeffs ![-2, 0])
      (BFV.trivialCt 5 (BFV.plainLift (1 : Negacyclic (ZMod 5) 2)))
  let c1 : Ciphertext 2 37 := BFV.trivialCt 5 0 +
    slotPlainMul (Negacyclic.ofCoeffs ![1, 0])
      (BFV.trivialCt 5 (BFV.plainLift (1 : Negacyclic (ZMod 5) 2)))
  refine hpsiF.trans ?_
  simp only [slotPSIBFV, slotPolyEvalBFV, slotBSGSWith, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, or_self, ↓reduceDIte, Fin.foldl_succ, Fin.foldl_zero, Fin.val_zero,
    add_zero, materializeCiphertext_eq, hpt0, hpt1]
  change polyResidues (BFV.decrypt 5 s
    (c0 + BFV.mul 5 3 2 witKsk37 (BFV.bfvPolyEvalBSGS 5 3 2 witKsk37 1 2 cs ctP) c1)).coeffs =
    [3, 2]
  rw [← BFV.bfvDecryptResidues_eq, ← ctAddResidues_eq, ← BFV.bfvMulResidues_eq,
    ← BFV.bfvPolyEvalBSGSResidues_eq 3 1 2 (by decide),
    show kskResidues witKsk37 = witKsk37Res by decide +kernel,
    show bsgsCoeffBlocks 1 2 cs = [[1], [2], [2], [2]] by decide +kernel,
    show polyResidues s.coeffs = [1, 2] by decide +kernel,
    show ctResidues ctP = ([10, 5], [13, 7]) by decide +kernel,
    show ctResidues c0 = ([0, 0], [23, 0]) by decide +kernel,
    show ctResidues c1 = ([0, 0], [7, 0]) by decide +kernel]
  decide +kernel
-- W1b: Active pinned outputs + agreement for RNS BGV/BFV and CKKS inner product.
private example :
    let B2 : RNSBasis 2 := ⟨![5, 7], fun i => by fin_cases i <;> decide,
      fun i j hij => by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
    let p2 (q a b : ℕ) : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![a, b]
    let rlk2 : Fin 2 → ∀ j : Fin 2, Ciphertext 2 (B2.q j) := fun i j => match i.val, j.val with
      | 0, 0 => ⟨p2 _ 1 0, p2 _ 2 1⟩ | 0, _ => ⟨p2 _ 0 1, p2 _ 1 2⟩
      | _, 0 => ⟨p2 _ 0 1, p2 _ 1 3⟩ | _, _ => ⟨p2 _ 1 0, p2 _ 2 1⟩
    let s2 : ∀ i : Fin 2, Negacyclic (ZMod (B2.q i)) 2 := fun i =>
      if i.val = 0 then p2 _ 1 0 else p2 _ 0 1
    let ct1 : ∀ i : Fin 2, Ciphertext 2 (B2.q i) := fun i =>
      if i.val = 0 then ⟨p2 _ 1 2, p2 _ 3 1⟩ else ⟨p2 _ 2 1, p2 _ 4 2⟩
    let ct2 : ∀ i : Fin 2, Ciphertext 2 (B2.q i) := fun i =>
      if i.val = 0 then ⟨p2 _ 2 0, p2 _ 1 4⟩ else ⟨p2 _ 1 3, p2 _ 2 0⟩
    let B5 : RNSBasis 1 := ⟨![5], fun i => Fin.cases (by decide) (fun j => j.elim0) i,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    let B7 : RNSBasis 1 := ⟨![7], fun i => Fin.cases (by decide) (fun j => j.elim0) i,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    let rlk5 : Fin 1 → ∀ j : Fin 1, Ciphertext 2 (B5.q j) := fun _ _ => ⟨p2 _ 1 2, p2 _ 3 1⟩
    let s5 : ∀ i : Fin 1, Negacyclic (ZMod (B5.q i)) 2 := fun _ => p2 _ 1 0
    let a5 : ∀ i : Fin 1, Negacyclic (ZMod (B5.q i)) 2 := fun _ => p2 _ 2 1
    let m1 : Negacyclic (ZMod 3) 2 := p2 3 2 1
    let ct5 : ∀ i : Fin 1, Ciphertext 2 (B5.q i) := fun _ => ⟨p2 _ 1 1, p2 _ 2 3⟩
    let rotCK : Fin 0 → KeySwitchKey 2 7 2 := fun i => Fin.elim0 i
    let rlkCK : KeySwitchKey 2 17 2 := ⟨fun _ => ⟨p2 17 1 0, p2 17 2 1⟩⟩
    let ctC1 : Ciphertext 2 17 := ⟨p2 17 1 1, p2 17 2 3⟩
    let ctC2 : Ciphertext 2 17 := ⟨p2 17 0 1, p2 17 1 2⟩
    bgvRNSMulDecryptResidues 2 3 (List.ofFn B2.q) (rnsRelinKeyResidues B2 rlk2)
        (rnsPolyResidues B2 s2) (rnsCtResidues B2 ct1) (rnsCtResidues B2 ct2) = [1, 2] ∧
      polyResidues (BGV.rnsDecrypt 3 B2.init (fun i => s2 i.castSucc)
        (BGV.rnsMulModSwitch 3 B2 rlk2 ct1 ct2)).coeffs = [1, 2] ∧
      bfvRNSEncryptMulDecryptResidues ⟨2, 3, 4, 11, List.ofFn B5.q, List.ofFn B7.q⟩
        (rnsRelinKeyResidues B5 rlk5) (rnsPolyResidues B5 s5) (rnsPolyResidues B5 a5)
        (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (polyResidues m1.coeffs) (rnsCtResidues B5 ct5) =
        [2, 2] ∧
      polyResidues (BFV.rnsDecrypt B5 3 4 s5
        (BFV.rnsMul B5 B7 11 3 4 rlk5 (BFV.rnsEncrypt 3 B5 s5 a5 0 m1) ct5)).coeffs = [2, 2] ∧
      ckksInnerProductDecryptResidues 2 17 7 3 2 (kskResidues rlkCK)
        (List.ofFn fun r => kskResidues (rotCK r)) (polyResidues (p2 7 1 0).coeffs)
        (ctResidues ctC1) (ctResidues ctC2) = [1, 3] ∧
      List.ofFn (centerLiftPoly
        ((ckksInnerProduct (m := 1) 3 2 rlkCK rotCK ctC1 ctC2).phase (p2 7 1 0))).coeffs =
        [1, 3] := by
  intro B2 p2 rlk2 s2 ct1 ct2 B5 B7 rlk5 s5 a5 m1 ct5 rotCK rlkCK ctC1 ctC2
  have hrnsG := bgvRNSMulDecryptResidues_eq (d := 2) (t := 3) B2 (fun _ _ => by decide)
    rlk2 s2 ct1 ct2
  have hrnsF := bfvRNSEncryptMulDecryptResidues_eq (d := 2) (t := 3) (prec := 4) (mSk := 11)
    B5 B7 (fun _ _ l _ => Fin.cases (by decide) (fun j => j.elim0) l) (fun _ _ _ _ => by decide)
    (fun _ _ _ _ => by decide) rlk5 s5 a5 0 m1 ct5
  have hck := ckksInnerProductDecryptResidues_eq (m := 1) 3 rlkCK rotCK (p2 7 1 0) ctC1 ctC2
  have h1 : bgvRNSMulDecryptResidues 2 3 (List.ofFn B2.q) (rnsRelinKeyResidues B2 rlk2)
      (rnsPolyResidues B2 s2) (rnsCtResidues B2 ct1) (rnsCtResidues B2 ct2) = [1, 2] := by
    decide +kernel
  have h2 : bfvRNSEncryptMulDecryptResidues ⟨2, 3, 4, 11, List.ofFn B5.q, List.ofFn B7.q⟩
      (rnsRelinKeyResidues B5 rlk5) (rnsPolyResidues B5 s5) (rnsPolyResidues B5 a5)
      (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (polyResidues m1.coeffs) (rnsCtResidues B5 ct5) =
      [2, 2] := by decide +kernel
  have h3 : ckksInnerProductDecryptResidues 2 17 7 3 2 (kskResidues rlkCK)
      (List.ofFn fun r => kskResidues (rotCK r)) (polyResidues (p2 7 1 0).coeffs)
      (ctResidues ctC1) (ctResidues ctC2) = [1, 3] := by decide +kernel
  exact ⟨h1, hrnsG.symm.trans h1, h2, hrnsF.symm.trans h2, h3, hck.symm.trans h3⟩
-- W1c: Active pinned outputs + agreement for BGV slot pipeline and double-hoisted BSGS.
private example :
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let ksk35 : KeySwitchKey 2 (7 * 5) 2 :=
      ⟨fun j => if j.val = 0 then ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩
        else ⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![4, 2]⟩⟩
    let ctRef : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![2, 3]⟩
    let s10 : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![1, 0]
    let diagDH : Fin 1 → Fin 2 → Negacyclic ℤ 2 := fun _ j =>
      if j.val = 0 then Negacyclic.ofCoeffs ![1, 0] else Negacyclic.ofCoeffs ![2, 1]
    let ctDH : Ciphertext 2 7 := ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩
    let sDH : Negacyclic (ZMod 7) 2 := Negacyclic.ofCoeffs ![2, 1]
    let rot0 : Fin 0 → KeySwitchKey 2 37 2 := fun i => Fin.elim0 i
    let kL := List.ofFn fun _ : Fin 1 => kskResidues witKsk37
    let dL := List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 => List.ofFn (witDiag1 i j).coeffs
    let zL := List.ofFn fun i : Fin 0 => kskResidues (rot0 i)
    let keys : PackedBGVSlotKeys :=
      ⟨[kL], [List.ofFn fun _ : Fin 1 => List.ofFn (witDiag1 0 0).coeffs], kL, kL, dL, zL, zL, [],
        kL, kskResidues witKsk37, zL, kskResidues witKsk37⟩
    bgvSlotPipelineDecryptResidues ⟨5, 37, 3, 2, 1, 2, 1, 1⟩ keys (polyResidues s10.coeffs)
        (ctResidues witCtA37) (ctResidues witCtB37) (ctResidues ctRef) = [0, 4] ∧
      polyResidues (BGV.decrypt 5 s10
        (bgvInnerProduct 3 2 witKsk37 rot0 witKsk37
          (slotMatMulBGV (m := 1) (r := 1) (by decide) (by decide) 2 hprim 3 (fun _ => witKsk37)
            witKsk37 (homBenesPerm 3 rot0 rot0 []
              (hoistedBsgsDiag 3 2 1 1 (fun _ => witKsk37) (fun _ => witKsk37) witDiag1
                (slotConv2D 3 2 1 1 (fun _ _ => witKsk37) witDiag1 witCtA37))) witCtB37)
          ctRef)).coeffs = [0, 4] ∧
      bgvDoubleHoistedDecryptResidues ⟨2, 3, 3, 2, 5, 7⟩
        (List.ofFn fun _ : Fin 2 => kskResidues ksk35)
        (List.ofFn fun _ : Fin 1 => kskResidues ksk35)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagDH i j).coeffs)
        (polyResidues sDH.coeffs) (ctResidues ctDH) = [1, 0] ∧
      polyResidues (BGV.decrypt 3 sDH
        (doubleHoistedHybridBsgsDiag (m := 1) (Q := 7) 3 3 2 5 2 1 (fun _ => ksk35)
          (fun _ => ksk35) diagDH ctDH)).coeffs = [1, 0] := by
  intro hprim ksk35 ctRef s10 diagDH ctDH sDH rot0 kL dL zL keys
  have hslot := bgvSlotPipelineDecryptResidues_eq (m := 1) (t := 5) (q := 37) (ell := 2) (r := 1)
    (height := 1) (width := 1) (kH := 1) (kW := 1) (n₁ := 1) (n₂ := 1) (b := 3)
    (by decide) (by decide) (by decide) 2 hprim (fun _ _ => witKsk37) witDiag1 (fun _ => witKsk37)
    (fun _ => witKsk37) witDiag1 rot0 rot0 [] (fun _ => witKsk37) witKsk37 rot0 witKsk37 s10
    witCtA37 witCtB37 ctRef
  have hdh := bgvDoubleHoistedDecryptResidues_eq (m := 1) (Q := 7) (t := 3) (b := 3) (ell := 2)
    (P := 5) (n₁ := 2) (n₂ := 1) (fun _ _ _ => by decide)
    (fun _ _ _ _ _ _ _ _ => by decide) (fun _ => ksk35) (fun _ => ksk35) diagDH sDH ctDH
  have hk37 : kskResidues witKsk37 = witKsk37Res := by decide +kernel
  have hsp := slotSparseDiagPtResidues_5_2_one hprim
  have h1 : bgvSlotPipelineDecryptResidues ⟨5, 37, 3, 2, 1, 2, 1, 1⟩ keys
      (polyResidues s10.coeffs) (ctResidues witCtA37) (ctResidues witCtB37) (ctResidues ctRef) =
      [0, 4] := by
    rw [show keys = ⟨[[witKsk37Res]], [[[1, 0]]], [witKsk37Res], [witKsk37Res], [[[1, 0]]],
        [], [], [], [witKsk37Res], witKsk37Res, [], witKsk37Res⟩ by
          simp [keys, kL, dL, zL, hk37, List.ofFn_succ, List.ofFn_zero, witDiag1],
      show polyResidues s10.coeffs = [1, 0] by decide +kernel,
      show ctResidues witCtA37 = ([1, 0], [3, 1]) by decide +kernel,
      show ctResidues witCtB37 = ([2, 1], [5, 2]) by decide +kernel,
      show ctResidues ctRef = ([0, 1], [2, 3]) by decide +kernel]
    simp only [bgvSlotPipelineDecryptResidues, slotMatMulBGVResidues, slotMatMulWithResidues,
      slotMatMulStageResidues, witKsk37Res, Nat.reduceMul, Nat.reduceSub, OfNat.ofNat_ne_zero,
      ↓reduceIte, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, decide_true, hsp]
    decide +kernel
  have h2 : bgvDoubleHoistedDecryptResidues ⟨2, 3, 3, 2, 5, 7⟩
      (List.ofFn fun _ : Fin 2 => kskResidues ksk35)
      (List.ofFn fun _ : Fin 1 => kskResidues ksk35)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagDH i j).coeffs)
      (polyResidues sDH.coeffs) (ctResidues ctDH) = [1, 0] := by decide +kernel
  exact ⟨h1, hslot.symm.trans h1, h2, hdh.symm.trans h2⟩
-- W1d: Active pinned output + agreement for BFV slot matrix multiplication.
private example :
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let s12 : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ctMA : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![10, 5], Negacyclic.ofCoeffs ![13, 7]⟩
    let ctMB : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![11, 6], Negacyclic.ofCoeffs ![17, 3]⟩
    bfvSlotMatMulDecryptResidues 5 37 3 2 1 2 (List.ofFn fun _ : Fin 1 => kskResidues witKsk37)
        (kskResidues witKsk37) (polyResidues s12.coeffs) (ctResidues ctMA) (ctResidues ctMB) =
        [2, 3] ∧
      polyResidues (BFV.decrypt 5 s12
        (slotMatMulBFV (m := 1) (r := 1) (by decide) (by decide) 2 hprim 3
          (fun _ => witKsk37) witKsk37 ctMA ctMB)).coeffs = [2, 3] := by
  intro hprim s12 ctMA ctMB
  have hmm := bfvSlotMatMulDecryptResidues_eq (m := 1) (t := 5) (q := 37) (ell := 2) (r := 1)
    (by decide) (by decide) 2 hprim 3 (fun _ => witKsk37) witKsk37 s12 ctMA ctMB
  have hk37 : kskResidues witKsk37 = witKsk37Res := by decide +kernel
  have hsp := slotSparseDiagPtResidues_5_2_one hprim
  have h3 : bfvSlotMatMulDecryptResidues 5 37 3 2 1 2
      (List.ofFn fun _ : Fin 1 => kskResidues witKsk37) (kskResidues witKsk37)
      (polyResidues s12.coeffs) (ctResidues ctMA) (ctResidues ctMB) = [2, 3] := by
    rw [show List.ofFn (fun _ : Fin 1 => kskResidues witKsk37) = [witKsk37Res] by
          simp [hk37, List.ofFn_succ],
      hk37, show polyResidues s12.coeffs = [1, 2] by decide +kernel,
      show ctResidues ctMA = ([10, 5], [13, 7]) by decide +kernel,
      show ctResidues ctMB = ([11, 6], [17, 3]) by decide +kernel]
    simp only [bfvSlotMatMulDecryptResidues, slotMatMulBFVResidues, slotMatMulWithResidues,
      slotMatMulStageResidues, witKsk37Res, Nat.reduceMul, Nat.reduceSub, OfNat.ofNat_ne_zero,
      ↓reduceIte, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, decide_true, hsp]
    decide +kernel
  exact ⟨h3, hmm.symm.trans h3⟩
-- W1e: Active pinned outputs + agreement for BFV and BGV scheme-switched LUT pipelines.
private example :
    let ksk17 : KeySwitchKey 2 17 2 :=
      ⟨fun j => if j.val = 0 then ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩
        else ⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![4, 2]⟩⟩
    let bk17 : Fin 1 → RGSWCiphertext 2 17 2 := fun _ => ⟨ksk17.entries, ksk17.entries⟩
    let lweKsk17 : TFHE.LWEKeySwitchKey 2 1 17 2 :=
      ⟨fun _ r => if r.val = 0 then ⟨![1], 2⟩ else ⟨![0], 3⟩⟩
    let exp17 : CoeffExpansion.ExpandKey 1 1 17 2 := ⟨fun _ => ksk17⟩
    let fBfv : ZMod 4 → ZMod 17 := fun x => if x.val = 0 then 5 else if x.val = 1 then 11 else 0
    let fBgv : ZMod 4 → ZMod 17 := fun x => if x.val = 0 then 1 else if x.val = 1 then 2 else 0
    let ct17 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![3, 2]⟩
    let s17 : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![1, 1]
    let mkK := witEvalLUTKeys (fun _ => ksk17) (fun _ => ksk17) ksk17 witDiag1 bk17 lweKsk17 exp17
    bfvEvalLUTDecryptResidues ⟨2, 3, 17, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mkK fBfv)
        (polyResidues s17.coeffs) (ctResidues ct17) = [0, 1] ∧
      polyResidues (BFV.decrypt 3 s17
        (BFVSchemeSwitch.bfvEvalLUT 3 3 3 3 (fun _ => ksk17) (fun _ => ksk17) ksk17 witDiag1
          witDiag1 bk17 lweKsk17 fBfv exp17 witDiag1 witDiag1 ct17)).coeffs = [0, 1] ∧
      bgvEvalLUTDecryptResidues ⟨2, 3, 17, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mkK fBgv)
        (polyResidues s17.coeffs) (ctResidues ct17) = [2, 2] ∧
      polyResidues (BGV.decrypt 3 s17
        (BGVSchemeSwitch.bgvEvalLUT 3 3 3 3 3 (fun _ => ksk17) (fun _ => ksk17) ksk17 witDiag1
          witDiag1 bk17 lweKsk17 fBgv exp17 witDiag1 witDiag1 ct17)).coeffs = [2, 2] := by
  intro ksk17 bk17 lweKsk17 exp17 fBfv fBgv ct17 s17 mkK
  have hbfv := bfvEvalLUTDecryptResidues_eq (m := 1) (t := 3) (q := 17) (ell := 2) (n₁ := 1)
    (n₂ := 1) (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 1) 3 3 3 3
    (fun _ _ _ _ _ => by decide) (fun _ => ksk17) (fun _ => ksk17) ksk17 witDiag1 witDiag1
    bk17 lweKsk17 fBfv exp17 witDiag1 witDiag1 s17 ct17
  have hbgv := bgvEvalLUTDecryptResidues_eq (m := 1) (t := 3) (q := 17) (ell := 2) (n₁ := 1)
    (n₂ := 1) (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 1) 3 3 3 3
    (fun _ _ _ => by decide) (fun _ _ _ _ _ => by decide) (fun _ => ksk17) (fun _ => ksk17)
    ksk17 witDiag1 witDiag1 bk17 lweKsk17 fBgv exp17 witDiag1 witDiag1 s17 ct17
  have hmk (f : ZMod 4 → ZMod 17) (tv : List ℕ)
      (htv : polyResidues (TFHE.testPoly (d := 2) (q := 17) f).coeffs = tv) :
      mkK f = ⟨[witKsk37Res], [witKsk37Res], witKsk37Res, [[[1, 0]]], [[[1, 0]]],
        [(witKsk37Res, witKsk37Res)], [[([1], 2), ([0], 3)], [([1], 2), ([0], 3)]], tv,
        [witKsk37Res], [[[1, 0]]], [[[1, 0]]]⟩ := by
    simp [mkK, witEvalLUTKeys, witKsk37Res,
      show kskResidues ksk17 = witKsk37Res by decide +kernel,
      show TFHE.bkResidues bk17 = [(witKsk37Res, witKsk37Res)] by decide +kernel,
      show TFHE.lweKSKResidues lweKsk17 = [[([1], 2), ([0], 3)], [([1], 2), ([0], 3)]]
        by decide +kernel,
      show CoeffExpansion.expandKeyResidues exp17 = [witKsk37Res] by decide +kernel,
      List.ofFn_succ, List.ofFn_zero, witDiag1, htv]
  have h1 : bfvEvalLUTDecryptResidues ⟨2, 3, 17, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mkK fBfv)
      (polyResidues s17.coeffs) (ctResidues ct17) = [0, 1] := by
    rw [hmk fBfv [5, 11] (by decide +kernel),
      show polyResidues s17.coeffs = [1, 1] by decide +kernel,
      show ctResidues ct17 = ([1, 0], [3, 2]) by decide +kernel]
    simp only [witKsk37Res]
    decide +kernel
  have h2 : bgvEvalLUTDecryptResidues ⟨2, 3, 17, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mkK fBgv)
      (polyResidues s17.coeffs) (ctResidues ct17) = [2, 2] := by
    rw [hmk fBgv [1, 2] (by decide +kernel), show polyResidues s17.coeffs = [1, 1]
      by decide +kernel, show ctResidues ct17 = ([1, 0], [3, 2]) by decide +kernel]
    simp only [witKsk37Res]
    decide +kernel
  exact ⟨h1, hbfv.symm.trans h1, h2, hbgv.symm.trans h2⟩
-- W2a: Boundary agreements for comparison, poly+PSI, and RNS (`d=0`, `t=1`, `kPsi=0`, `q=0`).
private example (rlk0 : KeySwitchKey 0 0 0) (rlk1 : KeySwitchKey 1 0 0)
    (rlk2 : KeySwitchKey 2 0 2) (ct0 : Ciphertext 0 0) (ct1 : Ciphertext 1 0)
    (ct2 : Ciphertext 2 0) (s0 : Negacyclic (ZMod 0) 2)
    (masks : Fin 2 → Fin 1 → ZMod 5) (bins : Fin 2 → Fin 1 → List (ZMod 5))
    (p0 : Fin 0 → Negacyclic (ZMod 0) 0) (p1 : Fin 1 → Negacyclic (ZMod 0) 1) :
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let B6 : RNSBasis 1 := ⟨![6], fun i => Fin.cases (by decide) (fun j => j.elim0) i,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    let B10 : RNSBasis 1 := ⟨![10], fun i => Fin.cases (by decide) (fun j => j.elim0) i,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    let rlk6 : Fin 1 → ∀ j : Fin 1, Ciphertext 2 (B6.q j) := fun _ _ => 0
    let s6 : ∀ i : Fin 1, Negacyclic (ZMod (B6.q i)) 2 := fun _ => 0
    let ct6 : ∀ i : Fin 1, Ciphertext 2 (B6.q i) := fun _ => 0
    (bgvCompareDecryptResidues ⟨0, 0, 0, 0, 0, 2, 1⟩ (kskResidues rlk0) (fun _ => 0)
      (ctResidues ct0) (ctResidues ct0) (List.ofFn fun i => polyResidues (p0 i).coeffs) =
      polyResidues (ThresholdFHE.bgvDecrypt 0 Finset.univ (BGV.bgvSelect 0 0 rlk0
        (BGV.bgvEq 0 0 0 rlk0 ct0 ct0) (BGV.bgvPow 0 0 rlk0 ct0 2) (BGV.bgvSelect 0 0 rlk0
          (BGV.bgvLt 0 0 0 rlk0 ct0 ct0) (BGV.bgvOddSum 0 0 0 rlk0 (fun _ => 0) ct0 1)
          (BGV.bgvSign 0 0 0 rlk0 ct0))) p0).coeffs) ∧
    (bgvCompareDecryptResidues ⟨1, 1, 0, 0, 0, 2, 1⟩ (kskResidues rlk1) (fun _ => 0)
      (ctResidues ct1) (ctResidues ct1) (List.ofFn fun i => polyResidues (p1 i).coeffs) =
      polyResidues (ThresholdFHE.bgvDecrypt 1 Finset.univ (BGV.bgvSelect 0 0 rlk1
        (BGV.bgvEq 1 0 0 rlk1 ct1 ct1) (BGV.bgvPow 0 0 rlk1 ct1 2) (BGV.bgvSelect 0 0 rlk1
          (BGV.bgvLt 1 0 0 rlk1 ct1 ct1) (BGV.bgvOddSum 1 0 0 rlk1 (fun _ => 0) ct1 1)
          (BGV.bgvSign 1 0 0 rlk1 ct1))) p1).coeffs) ∧
    (bfvCompareDecryptResidues ⟨1, 5, 0, 0, 0, 2, 1⟩ (kskResidues rlk1) (fun _ => 2)
      (ctResidues ct1) (ctResidues ct1) (List.ofFn fun i => polyResidues (p1 i).coeffs) =
      polyResidues (ThresholdFHE.bfvDecrypt 5 Finset.univ (BFV.bfvSelect 5 0 0 rlk1
        (BFV.bfvEq 5 0 0 rlk1 ct1 ct1) (BFV.bfvPow 5 0 0 rlk1 ct1 2) (BFV.bfvSelect 5 0 0 rlk1
          (BFV.bfvLt 5 0 0 rlk1 ct1 ct1) (BFV.bfvOddSum 5 0 0 rlk1 (fun _ => 2) ct1 1)
          (BFV.bfvSign 5 0 0 rlk1 ct1))) p1).coeffs) ∧
    (bgvPackedPolyPSIDecryptResidues ⟨2, 5, 2, 0, 3, 2, 0, 1⟩ (kskResidues rlk2)
      (bsgsCoeffBlocks 1 1 fun _ => 1) (slotMatrixResidues (m := 1) (t := 5) masks)
      (slotBinsResidues (m := 1) (t := 5) bins) (polyResidues s0.coeffs) (ctResidues ct2) =
      polyResidues (BGV.decrypt 5 s0 (slotPSIBGV (m := 1) (by decide) 2 hprim 3 2 rlk2 0 1 masks
        bins (BGV.bgvPolyEvalBSGS 3 2 rlk2 1 1 (fun _ => 1) ct2))).coeffs) ∧
    (bfvPackedPolyPSIDecryptResidues ⟨2, 5, 2, 0, 3, 2, 0, 1⟩ (kskResidues rlk2)
      (bsgsCoeffBlocks 1 1 fun _ => 1) (slotMatrixResidues (m := 1) (t := 5) masks)
      (slotBinsResidues (m := 1) (t := 5) bins) (polyResidues s0.coeffs) (ctResidues ct2) =
      polyResidues (BFV.decrypt 5 s0 (slotPSIBFV (m := 1) (by decide) 2 hprim 3 2 rlk2 0 1 masks
        bins (BFV.bfvPolyEvalBSGS 5 3 2 rlk2 1 1 (fun _ => 1) ct2))).coeffs) ∧
    (bfvRNSEncryptMulDecryptResidues ⟨2, 1, 4, 12, List.ofFn B6.q, List.ofFn B10.q⟩
      (rnsRelinKeyResidues B6 rlk6) (rnsPolyResidues B6 s6) (rnsPolyResidues B6 s6)
      (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (polyResidues (0 : Negacyclic (ZMod 1) 2).coeffs)
      (rnsCtResidues B6 ct6) = polyResidues (BFV.rnsDecrypt B6 1 4 s6
        (BFV.rnsMul B6 B10 12 1 4 rlk6 (BFV.rnsEncrypt 1 B6 s6 s6 0 0) ct6)).coeffs) := by
  intro hprim B6 B10 rlk6 s6 ct6
  exact ⟨bgvCompareDecryptResidues_eq (d := 0) (t := 0) (q := 0) (b := 0) (ell := 0)
      (powExp := 2) (oddTerms := 1) (c := fun _ => 0) rlk0 ct0 ct0 p0 (by decide) (by decide),
    bgvCompareDecryptResidues_eq (d := 1) (t := 1) (q := 0) (b := 0) (ell := 0)
      (powExp := 2) (oddTerms := 1) (c := fun _ => 0) rlk1 ct1 ct1 p1
      (fun _ ht => absurd ht (by decide)) (fun _ ht => absurd rfl ht),
    bfvCompareDecryptResidues_eq (d := 1) (t := 5) (q := 0) (b := 0) (ell := 0)
      (powExp := 2) (oddTerms := 1) (c := fun _ => 2) rlk1 ct1 ct1 p1,
    bgvPackedPolyPSIDecryptResidues_eq (m := 1) (by decide) 2 hprim (fun h => absurd rfl h)
      rlk2 _ masks bins s0 ct2,
    bfvPackedPolyPSIDecryptResidues_eq (m := 1) (by decide) 2 hprim rlk2 _ masks bins s0 ct2,
    bfvRNSEncryptMulDecryptResidues_eq B6 B10 (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) rlk6 s6 s6 0 0 ct6⟩

-- W2b: Boundary agreements for double-hoisted BSGS, matmul, and CKKS (`n₁=0`, `t=1`, `q=0`).
private example (rlk2 : KeySwitchKey 2 0 2) (ct2 : Ciphertext 2 0) (s0 : Negacyclic (ZMod 0) 2)
    (rot0 : Fin 0 → KeySwitchKey 2 0 2) (rotMM : Fin 1 → KeySwitchKey 2 0 2)
    (inv0 : Fin 0 → KeySwitchKey 2 0 2) (inv1 : Fin 1 → KeySwitchKey 2 0 2)
    (gia1 : Fin 1 → KeySwitchKey 2 0 2)
    (diag0 : Fin 1 → Fin 0 → Negacyclic ℤ 2) (diag1 : Fin 1 → Fin 1 → Negacyclic ℤ 2) :
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    (bgvDoubleHoistedDecryptResidues ⟨2, 3, 3, 2, 5, 0⟩
        (List.ofFn fun j => kskResidues (inv0 j)) (List.ofFn fun i => kskResidues (gia1 i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diag0 i j).coeffs)
        (polyResidues s0.coeffs) (ctResidues ct2) =
        polyResidues (BGV.decrypt 3 s0
          (doubleHoistedHybridBsgsDiag (m := 1) (Q := 0) 3 3 2 5 0 1 inv0 gia1 diag0 ct2)).coeffs) ∧
      (bgvDoubleHoistedDecryptResidues ⟨2, 1, 3, 2, 5, 0⟩
        (List.ofFn fun j => kskResidues (inv1 j)) (List.ofFn fun i => kskResidues (gia1 i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diag1 i j).coeffs)
        (polyResidues s0.coeffs) (ctResidues ct2) =
        polyResidues (BGV.decrypt 1 s0
          (doubleHoistedHybridBsgsDiag (m := 1) (Q := 0) 1 3 2 5 1 1 inv1 gia1 diag1 ct2)).coeffs) ∧
      (bfvSlotMatMulDecryptResidues 5 0 3 2 1 2
        (List.ofFn fun δ => kskResidues (rotMM δ)) (kskResidues rlk2)
        (polyResidues s0.coeffs) (ctResidues ct2) (ctResidues ct2) =
        polyResidues (BFV.decrypt 5 s0
          (slotMatMulBFV (m := 1) (r := 1) (by decide) (by decide) (2 : ZMod 5)
            hprim 3 rotMM rlk2 ct2 ct2)).coeffs) ∧
      (ckksInnerProductDecryptResidues 2 0 0 3 2 (kskResidues rlk2)
        (List.ofFn fun r => kskResidues (rot0 r)) (polyResidues s0.coeffs)
        (ctResidues ct2) (ctResidues ct2) =
        List.ofFn (centerLiftPoly
          ((ckksInnerProduct (m := 1) 3 2 rlk2 rot0 ct2 ct2).phase s0)).coeffs) := by
  intro hprim
  exact ⟨bgvDoubleHoistedDecryptResidues_eq (m := 1) (Q := 0) (t := 3) (b := 3) (ell := 2) (P := 5)
      (n₁ := 0) (n₂ := 1) (fun h => absurd rfl h) (fun h => absurd rfl h) inv0 gia1 diag0 s0 ct2,
    bgvDoubleHoistedDecryptResidues_eq (m := 1) (Q := 0) (t := 1) (b := 3) (ell := 2) (P := 5)
      (n₁ := 1) (n₂ := 1) (fun _ _ h => absurd rfl h) (fun _ _ h => by omega)
      inv1 gia1 diag1 s0 ct2,
    bfvSlotMatMulDecryptResidues_eq (m := 1) (by decide) (by decide) 2 hprim 3 rotMM rlk2
      s0 ct2 ct2,
    ckksInnerProductDecryptResidues_eq (m := 1) (q := 0) (q' := 0) (ell := 2) 3 rlk2 rot0
      s0 ct2 ct2⟩

-- W2c: Boundary agreements for BFV/BGV EvalLUT (`n₁=0, q=0`, `t=1, q=0`, `t=0, q=4`).
private example (ct2 : Ciphertext 2 0) (s0 : Negacyclic (ZMod 0) 2)
    (inv0 : Fin 0 → KeySwitchKey 2 0 2) (inv1 : Fin 1 → KeySwitchKey 2 0 2)
    (gia1 : Fin 1 → KeySwitchKey 2 0 2) (d0 : Fin 1 → Fin 0 → Negacyclic ℤ 2)
    (d1 : Fin 1 → Fin 1 → Negacyclic ℤ 2) (swap0 : KeySwitchKey 2 0 2)
    (bk0 : Fin 0 → RGSWCiphertext 2 0 2) (ksk0 : TFHE.LWEKeySwitchKey 2 0 0 2)
    (exp0 : CoeffExpansion.ExpandKey 1 1 0 2) (f0 : ZMod 4 → ZMod 0)
    (ct4 : Ciphertext 2 4) (s4 : Negacyclic (ZMod 4) 2) (k4 : KeySwitchKey 2 4 2)
    (bk4 : Fin 0 → RGSWCiphertext 2 4 2) (ksk4 : TFHE.LWEKeySwitchKey 2 0 4 2)
    (exp4 : CoeffExpansion.ExpandKey 1 1 4 2) (f4 : ZMod 4 → ZMod 4) :
    let mk0 {n₁} (inv : Fin n₁ → KeySwitchKey 2 0 2) (d : Fin 1 → Fin n₁ → Negacyclic ℤ 2) :=
      witEvalLUTKeys inv gia1 swap0 d bk0 ksk0 exp0 f0
    let mk4 := witEvalLUTKeys (fun _ => k4) (fun _ => k4) k4 d1 bk4 ksk4 exp4 f4
    (bfvEvalLUTDecryptResidues ⟨2, 3, 0, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mk0 inv0 d0)
      (polyResidues s0.coeffs) (ctResidues ct2) = polyResidues (BFV.decrypt 3 s0
        (BFVSchemeSwitch.bfvEvalLUT 3 3 3 3 inv0 gia1 swap0 d0 d0 bk0 ksk0 f0 exp0 d0
          d0 ct2)).coeffs) ∧
    (bfvEvalLUTDecryptResidues ⟨2, 1, 0, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mk0 inv1 d1)
      (polyResidues s0.coeffs) (ctResidues ct2) = polyResidues (BFV.decrypt 1 s0
        (BFVSchemeSwitch.bfvEvalLUT 3 3 3 3 inv1 gia1 swap0 d1 d1 bk0 ksk0 f0 exp0 d1
          d1 ct2)).coeffs) ∧
    (bfvEvalLUTDecryptResidues ⟨2, 0, 4, 3, 3, 3, 3, 2, 2, 2, 2⟩ mk4
      (polyResidues s4.coeffs) (ctResidues ct4) = polyResidues (BFV.decrypt 0 s4
        (BFVSchemeSwitch.bfvEvalLUT 3 3 3 3 (fun _ => k4) (fun _ => k4) k4 d1 d1 bk4 ksk4
          f4 exp4 d1 d1 ct4)).coeffs) ∧
    (bgvEvalLUTDecryptResidues ⟨2, 0, 0, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mk0 inv0 d0)
      (polyResidues s0.coeffs) (ctResidues ct2) = polyResidues (BGV.decrypt 0 s0
        (BGVSchemeSwitch.bgvEvalLUT 0 3 3 3 3 inv0 gia1 swap0 d0 d0 bk0 ksk0 f0 exp0 d0
          d0 ct2)).coeffs) ∧
    (bgvEvalLUTDecryptResidues ⟨2, 1, 0, 3, 3, 3, 3, 2, 2, 2, 2⟩ (mk0 inv1 d1)
      (polyResidues s0.coeffs) (ctResidues ct2) = polyResidues (BGV.decrypt 1 s0
        (BGVSchemeSwitch.bgvEvalLUT 1 3 3 3 3 inv1 gia1 swap0 d1 d1 bk0 ksk0 f0 exp0 d1
          d1 ct2)).coeffs) :=
  ⟨bfvEvalLUTDecryptResidues_eq (m := 1) (t := 3) (q := 0) (ell := 2) (n₁ := 0) (n₂ := 1)
      (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 0) 3 3 3 3 (fun h => absurd rfl h)
      inv0 gia1 swap0 d0 d0 bk0 ksk0 f0 exp0 d0 d0 s0 ct2,
    bfvEvalLUTDecryptResidues_eq (m := 1) (t := 1) (q := 0) (ell := 2) (n₁ := 1) (n₂ := 1)
      (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 0) 3 3 3 3 (fun _ _ _ h => absurd rfl h)
      inv1 gia1 swap0 d1 d1 bk0 ksk0 f0 exp0 d1 d1 s0 ct2,
    bfvEvalLUTDecryptResidues_eq (m := 1) (t := 0) (q := 4) (ell := 2) (n₁ := 1) (n₂ := 1)
      (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 0) 3 3 3 3
      (fun _ _ _ _ ht => absurd ht (by decide)) (fun _ => k4) (fun _ => k4) k4 d1 d1
      bk4 ksk4 f4 exp4 d1 d1 s4 ct4,
    bgvEvalLUTDecryptResidues_eq (m := 1) (t := 0) (q := 0) (ell := 2) (n₁ := 0) (n₂ := 1)
      (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 0) 3 3 3 3 (fun h => absurd rfl h)
      (fun h => absurd rfl h) inv0 gia1 swap0 d0 d0 bk0 ksk0 f0 exp0 d0 d0 s0 ct2,
    bgvEvalLUTDecryptResidues_eq (m := 1) (t := 1) (q := 0) (ell := 2) (n₁ := 1) (n₂ := 1)
      (ellG := 2) (ellKs := 2) (ellPk := 2) (n := 0) 3 3 3 3
      (fun _ _ ht => absurd ht (by decide)) (fun _ _ _ ht => absurd ht (by decide))
      inv1 gia1 swap0 d1 d1 bk0 ksk0 f0 exp0 d1 d1 s0 ct2⟩

-- W3a: `≠` separation showing `bgvCompareDecryptResidues_eq` needs `0 < q` at `t = 5`.
private example :
    let rlk1 : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    let ct0 : Ciphertext 1 0 := 0
    let parts : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 0
    bgvCompareDecryptResidues ⟨1, 5, 0, 0, 0, 0, 0⟩ (kskResidues rlk1) (fun _ => 0)
        (ctResidues ct1) (ctResidues ct0) (List.ofFn fun i => polyResidues (parts i).coeffs) ≠
        polyResidues (ThresholdFHE.bgvDecrypt 5 Finset.univ
          (BGV.bgvSelect 0 0 rlk1 (BGV.bgvEq 5 0 0 rlk1 ct1 ct0) (BGV.bgvPow 0 0 rlk1 ct1 0)
            (BGV.bgvSelect 0 0 rlk1 (BGV.bgvLt 5 0 0 rlk1 ct1 ct0)
              (BGV.bgvOddSum 5 0 0 rlk1 (fun _ => 0) ct1 0)
              (BGV.bgvSign 5 0 0 rlk1 ct1))) parts).coeffs := by
  intro rlk1 ct1 ct0 parts h
  have hm (x y : Ciphertext 1 0) (hx : x.mask = 0) (hy : y.mask = 0) :
      mulRelin 0 0 rlk1 x y = ⟨0, x.body * y.body⟩ :=
    Ciphertext.ext (by simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul, hx, hy])
      (by simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul, hx, hy])
  have hm1 : mulRelin 0 0 rlk1 ct1 ct1 = ct1 := by simpa [ct1] using hm ct1 ct1 rfl rfl
  have hmN : mulRelin 0 0 rlk1 (-ct1) (-ct1) = ct1 := by
    simpa [ct1] using hm (-ct1) (-ct1) (by simp [ct1]) (by simp [ct1])
  have hm1N : mulRelin 0 0 rlk1 ct1 (-ct1) = -ct1 :=
    (hm ct1 (-ct1) rfl (by simp [ct1])).trans (by ext <;> simp [ct1])
  have hp4 (x : Ciphertext 1 0) (hx : mulRelin 0 0 rlk1 x x = ct1) :
      BGV.bgvPow 0 0 rlk1 x 4 = ct1 := by
    rw [BGV.bgvPow, show (2 + 2) % 2 = 0 from rfl, show (2 + 2) / 2 = 2 from rfl, BGV.bgvPow,
      show (0 + 2) % 2 = 0 from rfl, show (0 + 2) / 2 = 1 from rfl, BGV.bgvPow.eq_2]
    simp [materializeCiphertext_eq, hx, hm1]
  have hsg (x : Ciphertext 1 0) (h1 : mulRelin 0 0 rlk1 x x = ct1)
      (h2 : mulRelin 0 0 rlk1 ct1 x = x) (hm0 : x.mask = 0) (hb : x.body = 1 ∨ x.body = -1) :
      BGV.bgvSign 5 0 0 rlk1 x = x := by
    rw [BGV.bgvSign, BGV.bgvOddSum, BGV.bgvOddSum, BGV.bgvOddSum, BGV.bgvPow.eq_2,
      show BGV.bgvPow 0 0 rlk1 x 3 = x by
        rw [BGV.bgvPow, BGV.bgvPow.eq_2]
        simp [materializeCiphertext_eq, h1, h2]]
    simp only [show Cslib.ForMathlib.Polynomial.FiniteFieldCompare.signPolyCoeff 5 0 = 2 by decide,
      show Cslib.ForMathlib.Polynomial.FiniteFieldCompare.signPolyCoeff 5 1 = 4 by decide,
      show (2 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide, BGV.bgvScalarMul,
      materializeCiphertext_eq, ↓reduceIte]
    exact Ciphertext.ext (by simp [hm0]) (by
      simp only [Ciphertext.body_add, Ciphertext.body_zero, Ciphertext.body_smul, zero_add]
      rcases hb with hbx | hbx <;> rw [hbx] <;> decide)
  have h0m (x : Ciphertext 1 0) : mulRelin 0 0 rlk1 0 x = 0 := by
    ext <;> simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul]
  have h0 := congrArg (fun l : List ℕ => l[0]?) h
  rw [show (bgvCompareDecryptResidues ⟨1, 5, 0, 0, 0, 0, 0⟩ (kskResidues rlk1) (fun _ => 0)
      (ctResidues ct1) (ctResidues ct0) (List.ofFn fun i => polyResidues (parts i).coeffs))[0]? =
      some 2 by decide +kernel,
    show BGV.bgvEq 5 0 0 rlk1 ct1 ct0 = 0 by
      dsimp only [BGV.bgvEq]
      rw [materializeCiphertext_eq, materializeCiphertext_eq,
        show ct1 - ct0 = ct1 from Ciphertext.ext (sub_zero _) (sub_zero _),
        show (5 : ℕ) - 1 = 4 from rfl, hp4 ct1 hm1]
      exact Ciphertext.ext (by simp [ct1]) (by simp [ct1]),
    show BGV.bgvLt 5 0 0 rlk1 ct1 ct0 = 0 by
      dsimp only [BGV.bgvLt]
      rw [materializeCiphertext_eq, materializeCiphertext_eq,
        show ct0 - ct1 = -ct1 from Ciphertext.ext (zero_sub _) (zero_sub _),
        show (5 : ℕ) - 1 = 4 from rfl, hsg (-ct1) hmN hm1N (by simp [ct1]) (Or.inr rfl),
        hp4 (-ct1) hmN, BGV.bgvScalarMul, materializeCiphertext_eq,
        show -ct1 + ct1 = 0 from Ciphertext.ext (neg_add_cancel _) (neg_add_cancel _)]
      exact Ciphertext.ext (by simp) (by simp),
    hsg ct1 hm1 hm1 rfl (Or.inl rfl)] at h0
  simp only [BGV.bgvSelect, materializeCiphertext_eq, h0m] at h0
  rw [show (ct1 + 0 + 0 : Ciphertext 1 0) = ct1 from Ciphertext.ext (by simp) (by simp)] at h0
  have hrhs : (polyResidues (ThresholdFHE.bgvDecrypt 5 Finset.univ ct1 parts).coeffs)[0]? =
      some 1 := by
    simp only [ThresholdFHE.bgvDecrypt, Finset.univ_unique, parts, ct1, polyResidues]
    decide +kernel
  exact absurd (h0.trans hrhs) (by decide)

-- W3b: `≠` separation showing `bgvDoubleHoistedDecryptResidues_eq` needs `0 < Q`.
private example :
    let inv1 : Fin 1 → KeySwitchKey 2 0 0 := fun _ => ⟨fun j => Fin.elim0 j⟩
    let gia1 : Fin 1 → KeySwitchKey 2 0 0 := fun _ => ⟨fun j => Fin.elim0 j⟩
    let diag1 : Fin 1 → Fin 1 → Negacyclic ℤ 2 := fun _ _ => -1
    let s2 : Negacyclic (ZMod 0) 2 := 0
    let ct2 : Ciphertext 2 0 := ⟨0, 1⟩
    bgvDoubleHoistedDecryptResidues ⟨2, 3, 0, 0, 5, 0⟩
        (List.ofFn fun j => kskResidues (inv1 j)) (List.ofFn fun i => kskResidues (gia1 i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diag1 i j).coeffs)
        (polyResidues s2.coeffs) (ctResidues ct2) ≠
        polyResidues (BGV.decrypt 3 s2
          (doubleHoistedHybridBsgsDiag (m := 1) (Q := 0) 3 0 0 5 1 1
            inv1 gia1 diag1 ct2)).coeffs := by
  intro inv1 gia1 diag1 s2 ct2 h
  have h0 := congrArg (fun l : List ℕ => l[0]?) h
  rw [show (bgvDoubleHoistedDecryptResidues ⟨2, 3, 0, 0, 5, 0⟩
      (List.ofFn fun j => kskResidues (inv1 j)) (List.ofFn fun i => kskResidues (gia1 i))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diag1 i j).coeffs)
      (polyResidues s2.coeffs) (ctResidues ct2))[0]? = some 0 by decide +kernel] at h0
  have hrhs : (polyResidues (BGV.decrypt 3 s2
      (doubleHoistedHybridBsgsDiag (m := 1) (Q := 0) 3 0 0 5 1 1 inv1 gia1 diag1 ct2)).coeffs)[0]? =
      some 2 := by
    simp only [doubleHoistedHybridBsgsDiag, BGV.decrypt, Ciphertext.phase, s2, ct2, diag1,
      polyResidues]
    decide +kernel
  exact absurd (h0.trans hrhs) (by decide)

end Witnesses

end Cslib.Crypto.RLWE.SlotBatching
