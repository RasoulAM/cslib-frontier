/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMulNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FHEWBlindRotateNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiBitPBSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSmanyLUTNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PublicFuncKSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TernaryPBSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TreePBSNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.VerticalPackingNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphicNative

import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-End Native TFHE Bootstrapping Suite Pipelines

Composes eleven native TFHE bootstrapping and packing modules into verified
evaluation-followed-by-phase pipelines with named `enc_structure` parameter bundles (reusing
`TFHEPBSParams` and `TFHECircuitBootParams` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/NativeParams.lean`), exact semantic
equivalences, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses, and
active/boundary/separation witnesses (background: [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017], [DucasMicciancio2015], [GentrySahaiWaters2013],
[MicciancioPolyakov2021]):

1. **Approximate-multiplication PBS** (`approxPBSPhaseResidues`): composes `approxPBSResidues`
   from `CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMulNative.lean` with `lwePhaseResidues`.
2. **Batched PBS** (`batchPBSPhaseResidues`): composes `batchPBSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/BatchedPBSNative.lean` with `lwePhaseResidues`.
3. **FHEW/AP blind-rotation PBS** (`apPBSPhaseResidues`): composes `apPBSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/FHEWBlindRotateNative.lean` with
   `lwePhaseResidues`.
4. **Multi-bit PBS** (`multiBitPBSPhaseResidues`): composes `multiBitPBSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/MultiBitPBSNative.lean` with `lwePhaseResidues`.
5. **PBSmanyLUT** (`pbsManyLUTPhaseResidues`): composes `pbsManyLUTResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/PBSmanyLUTNative.lean` with `lwePhaseResidues`.
6. **Slot-packing public functional key switching** (`lwePackSlotsPubFuncKSPhaseResidues`):
   composes `lwePackSlotsPubFuncKSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/PublicFuncKSNative.lean` with
   `sampleExtractResidues` and `lwePhaseResidues`, targeting coefficient `0` of the RLWE phase.
7. **Approximate signed PBS** (`approxSignedPBSPhaseResidues`): composes `approxSignedPBSResidues`
   from `CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedPBSNative.lean` with
   `lwePhaseResidues`.
8. **Ternary-key PBS** (`ternaryPBSPhaseResidues`): composes `ternaryPBSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/TernaryPBSNative.lean` with `lwePhaseResidues`.
9. **Recursive `B`-ary tree PBS** (`treePBSPhaseResidues`): composes `treePBSResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/TreePBSNative.lean` with `lwePhaseResidues`.
10. **Vertically packed WoP-PBS** (`wopPBSVerticalPhaseResidues`): composes
    `wopPBSVerticalResidues` from
    `CslibFrontier/Crypto/Computational/RLWE/TFHE/VerticalPackingNative.lean` with
    `lwePhaseResidues`.
11. **Windowed automorphic PBS** (`windowedAutPBSPhaseResidues`): composes
    `windowedAutPBSResidues` from
    `CslibFrontier/Crypto/Computational/RLWE/TFHE/WindowedAutomorphicNative.lean` with
    `lwePhaseResidues`.

## Scope

Composes existing native residue evaluators with `sampleExtractResidues` and `lwePhaseResidues`
without proving new noise bounds, bootstrapping failure probabilities, or IND-CPA security
reductions. Modulus guards on the semantic equivalences are as follows:
`batchPBSPhaseResidues_eq` and `treePBSPhaseResidues_eq` guard `0 < q` on `k ≠ 0 →`,
`pbsManyLUTPhaseResidues_eq` guards `0 < q` on `0 < κ → κ ≤ d → κ ∣ d →`,
`wopPBSVerticalPhaseResidues_eq` requires no standalone `0 < q` guard (retaining only the
`Odd q` guard `k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`), and the
remaining seven theorems (`approxPBSPhaseResidues_eq`, `apPBSPhaseResidues_eq`,
`multiBitPBSPhaseResidues_eq`, `lwePackSlotsPubFuncKSPhaseResidues_eq`,
`approxSignedPBSPhaseResidues_eq`, `ternaryPBSPhaseResidues_eq`, and
`windowedAutPBSPhaseResidues_eq`) guard `0 < q` unconditionally (at `q = 0`, the six native
blind-rotation evaluators `approxBlindRotateResidues`, `approxSignedBlindRotateResidues`,
`apBlindRotateAccResidues`, `multiBitBlindRotateAccResidues`, `ternaryBlindRotateResidues`, and
`windowedAutBlindRotateResidues` return `([], [])` while the algebraic `ZMod 0` evaluators keep
nonzero LUT bodies, and `lwePackSlotsPubFuncKSResidues` clamps negative `slotBasisPolyResidues`
entries via `(z % (0 : ℤ)).toNat`, so the underlying evaluators already diverge at `q = 0` even at
zero mask). `approxPBSPhaseResidues` takes a fixed caller-supplied integer multiplier `mulRes`,
assuming `hmul` agreement for `ℓ ≠ 0`, `n ≠ 0` in `approxPBSPhaseResidues_eq` and
`ComputableInPolyTime` on `encIntPolyPair` to `encList encIntBin` in
`computableInPolyTime_approxPBSPhaseResidues`.
On the uniform polynomial-time witnesses, all scalar parameters use binary `encNat` except for `d`
(encoded in unary across all eleven pipelines) and `TFHECircuitBootParams.ellOut` (encoded in unary
on `wopPBSVerticalPhaseResidues`). Headline theorems are collected in the result registry entry
`tfhe-bootstrap-suite-native` (`CslibFrontierResults.Entries.TFHEBootstrapSuiteNative`).

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.TFHEAPParams`, `Cslib.Crypto.RLWE.TFHE.encTFHEAPParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHEMultiBitParams`, `Cslib.Crypto.RLWE.TFHE.encTFHEMultiBitParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHESignedPBSParams`, `Cslib.Crypto.RLWE.TFHE.encTFHESignedPBSParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHETreePBSParams`, `Cslib.Crypto.RLWE.TFHE.encTFHETreePBSParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHEWindowedAutParams`,
  `Cslib.Crypto.RLWE.TFHE.encTFHEWindowedAutParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHEPubFuncKSParams`, `Cslib.Crypto.RLWE.TFHE.encTFHEPubFuncKSParams`:
  named parameter records with `enc_structure` encodings.
* `Cslib.Crypto.RLWE.TFHE.approxPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.batchPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.apPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.multiBitPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.pbsManyLUTPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.ternaryPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.treePBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.wopPBSVerticalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutPBSPhaseResidues`: end-to-end native Eval→Phase pipelines.

## Main results

* `Cslib.Crypto.RLWE.TFHE.approxPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.batchPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.apPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.multiBitPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.pbsManyLUTPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.ternaryPBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.treePBSPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.wopPBSVerticalPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutPBSPhaseResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_batchPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_apPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_multiBitPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_pbsManyLUTPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lwePackSlotsPubFuncKSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxSignedPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_ternaryPBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treePBSPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_wopPBSVerticalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_windowedAutPBSPhaseResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances
  in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017.
* [L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption in Less Than a
  Second*][DucasMicciancio2015], EUROCRYPT 2015, Part I, LNCS 9056, pp. 617–640, Springer, 2015.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021, pp. 17–28, ACM, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Named Parameter Records -/

/-- Binary gadget and radix parameters for FHEW/AP blind-rotation PBS. -/
@[ext] structure TFHEAPParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  /-- AP digit decomposition radix `B_r`. -/
  bRad : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEAPParams` via `enc_structure`. -/
enc_structure encTFHEAPParams : TFHEAPParams where
  bG : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat, bRad : encNat

/-- Binary gadget and grouping parameters for multi-bit PBS. -/
@[ext] structure TFHEMultiBitParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  /-- Grouping factor `β`. -/
  beta : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEMultiBitParams` via `enc_structure`. -/
enc_structure encTFHEMultiBitParams : TFHEMultiBitParams where
  bG : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat, beta : encNat

/-- Binary gadget and shift parameters for approximate signed PBS. -/
@[ext] structure TFHESignedPBSParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Approximate signed digit shift parameter. -/
  shift : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHESignedPBSParams` via `enc_structure`. -/
enc_structure encTFHESignedPBSParams : TFHESignedPBSParams where
  bG : encNat, shift : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat

/-- Binary gadget parameters for recursive `B`-ary tree PBS. -/
@[ext] structure TFHETreePBSParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Private functional key-switching gadget bit-width. -/
  bPf : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  /-- Private functional key-switching gadget digit count. -/
  ellPf : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHETreePBSParams` via `enc_structure`. -/
enc_structure encTFHETreePBSParams : TFHETreePBSParams where
  bG : encNat, bKs : encNat, bPf : encNat, ellBr : encNat, ellKs : encNat, ellPf : encNat

/-- Binary gadget parameters for windowed automorphic PBS. -/
@[ext] structure TFHEWindowedAutParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Automorphism key-switching gadget bit-width. -/
  bAk : ℕ
  /-- LWE key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellG : ℕ
  /-- Automorphism key-switching gadget digit count. -/
  ellAk : ℕ
  /-- LWE key-switching gadget digit count. -/
  ellKs : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEWindowedAutParams` via `enc_structure`. -/
enc_structure encTFHEWindowedAutParams : TFHEWindowedAutParams where
  bG : encNat, bAk : encNat, bKs : encNat, ellG : encNat, ellAk : encNat, ellKs : encNat

/-- Binary ring/slot and gadget parameters for slot-packing public functional key switching. -/
@[ext] structure TFHEPubFuncKSParams where
  /-- Plaintext slot modulus `t`. -/
  t : ℕ
  /-- Primitive `2 * d`-th root of unity modulo `t`. -/
  zeta : ℕ
  /-- Input LWE dimension `n`. -/
  n : ℕ
  /-- Key-switching gadget bit-width. -/
  b : ℕ
  /-- Key-switching gadget digit count. -/
  ell : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEPubFuncKSParams` via `enc_structure`. -/
enc_structure encTFHEPubFuncKSParams : TFHEPubFuncKSParams where
  t : encNat, zeta : encNat, n : encNat, b : encNat, ell : encNat

/-! ### 2. End-to-End Native Eval→Phase Pipelines -/

/-- Native approximate-multiplication PBS followed by `lwePhaseResidues`. -/
@[expose] def approxPBSPhaseResidues (d q : ℕ) (p : TFHEPBSParams)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (approxPBSResidues d q p.bG p.bKs p.ellBr p.ellKs mulRes bk ksk lut ct)

/-- Native batched PBS followed by per-ciphertext `lwePhaseResidues`. -/
@[expose] def batchPBSPhaseResidues (d q : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (fs : List (List ℕ))
    (cts : List (List ℕ × ℕ)) (s : List ℕ) : List ℕ :=
  (batchPBSResidues d q p.bG p.bKs p.ellBr p.ellKs bk ksk fs cts).map (lwePhaseResidues q s)

/-- Native FHEW/AP blind-rotation PBS followed by `lwePhaseResidues`. -/
@[expose] def apPBSPhaseResidues (d q : ℕ) (p : TFHEAPParams)
    (bk : List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct_in : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s (apPBSResidues d q p.bG p.bKs p.ellBr p.ellKs p.bRad bk ksk tv ct_in)

/-- Native multi-bit PBS followed by `lwePhaseResidues`. -/
@[expose] def multiBitPBSPhaseResidues (d q : ℕ) (p : TFHEMultiBitParams)
    (bk : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (multiBitPBSResidues d q p.bG p.bKs p.ellBr p.ellKs p.beta bk ksk lut ct)

/-- Native `PBSmanyLUT` followed by per-output `lwePhaseResidues`. -/
@[expose] def pbsManyLUTPhaseResidues (d q : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (fs : List (List ℕ))
    (ct_in : List ℕ × ℕ) (s : List ℕ) : List ℕ :=
  (pbsManyLUTResidues d q p.bG p.bKs p.ellBr p.ellKs bk ksk fs ct_in).map (lwePhaseResidues q s)

/-- Native slot-packing public functional key switching followed by `sampleExtractResidues` and
`lwePhaseResidues` (coefficient `0` of the packed RLWE phase). -/
@[expose] def lwePackSlotsPubFuncKSPhaseResidues (d q : ℕ) (p : TFHEPubFuncKSParams)
    (pksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (sampleExtractResidues d q
      (lwePackSlotsPubFuncKSResidues d p.t p.zeta p.n q p.b p.ell pksk cts))

/-- Native approximate signed PBS followed by `lwePhaseResidues`. -/
@[expose] def approxSignedPBSPhaseResidues (d q : ℕ) (p : TFHESignedPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (approxSignedPBSResidues d q p.bG p.shift p.bKs p.ellBr p.ellKs bk ksk tv ct)

/-- Native ternary-key PBS followed by `lwePhaseResidues`. -/
@[expose] def ternaryPBSPhaseResidues (d q : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s (ternaryPBSResidues d q p.bG p.bKs p.ellBr p.ellKs bk ksk lut ct)

/-- Native recursive `B`-ary tree PBS followed by `lwePhaseResidues`. -/
@[expose] def treePBSPhaseResidues (d q : ℕ) (p : TFHETreePBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (digits : List (List ℕ × ℕ)) (table : List ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (treePBSResidues d q p.bG p.bKs p.bPf p.ellBr p.ellKs p.ellPf bk ksk pfks digits table)

/-- Native vertically packed without-padding PBS followed by `lwePhaseResidues`. -/
@[expose] def wopPBSVerticalPhaseResidues (d q k_hi k_lo : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (table : List ℕ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (wopPBSVerticalResidues d q k_hi k_lo p.bBr p.bPf p.bOut p.ellBr p.ellPf p.ellOut
      p.bKs p.ellKs cbk ksk table ct)

/-- Native windowed automorphic PBS followed by `lwePhaseResidues`. -/
@[expose] def windowedAutPBSPhaseResidues (d q : ℕ) (p : TFHEWindowedAutParams)
    (wbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct_in : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (windowedAutPBSResidues d q p.bG p.bAk p.bKs p.ellG p.ellAk p.ellKs wbk ksk tv ct_in)

/-! ### 3. Exact End-to-End Semantic Equivalences -/

/-- `approxPBSPhaseResidues` agrees with the exact phase of `approxPBS` for `0 < q` and a fixed
caller-supplied `mulRes` satisfying `hmul` for `ℓ ≠ 0`, `n ≠ 0`. -/
theorem approxPBSPhaseResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : ℓ ≠ 0 → n ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    approxPBSPhaseResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks⟩ mulRes (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) (polyResidues s) =
      ((approxPBS b_g b_ks mul bk ksk f ct).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [approxPBSPhaseResidues, approxPBSResidues_eq hq b_g b_ks mulRes mul hmul, lwePhaseResidues_eq]

/-- `batchPBSPhaseResidues` agrees with the exact phases of `batchPBS` whenever `k ≠ 0 → 0 < q`
(including `k = 0` at `q = 0`). -/
theorem batchPBSPhaseResidues_eq {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq : k ≠ 0 → 0 < q)
    (b_g b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin k → ZMod (2 * d) → ZMod q) (cts : Fin k → LWECiphertext n q) (s : Fin n → ZMod q) :
    batchPBSPhaseResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks⟩ (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun r => polyResidues (testPoly (fs r)).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) (polyResidues s) =
      List.ofFn fun r => ((batchPBS b_g b_ks bk ksk fs cts r).phase s).val := by
  by_cases hk : k = 0
  · subst hk
    simp [batchPBSPhaseResidues, batchPBSResidues]
  · have : NeZero q := ⟨(hq hk).ne'⟩
    rw [batchPBSPhaseResidues, batchPBSResidues_eq hq b_g b_ks bk ksk fs cts, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun _ => lwePhaseResidues_eq s _

/-- `apPBSPhaseResidues` agrees with the exact phase of `apPBS` for `0 < q`. -/
theorem apPBSPhaseResidues_eq {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (bk : APBootKey n d q ℓ_br B_r r) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) (s : Fin n → ZMod q) :
    apPBSPhaseResidues d q ⟨b_g, b_ks, ℓ_br, ℓ_ks, B_r⟩ (apBootKeyResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) (polyResidues s) =
      ((apPBS b_g b_ks bk ksk f ct_in).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [apPBSPhaseResidues, apPBSResidues_eq b_g b_ks bk ksk f ct_in, lwePhaseResidues_eq]

/-- `multiBitPBSPhaseResidues` agrees with the exact phase of `multiBitPBS` for `0 < q`. -/
theorem multiBitPBSPhaseResidues_eq {d q ℓ ℓ_ks k β : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext (k * β) q) (s : Fin (k * β) → ZMod q) :
    multiBitPBSPhaseResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks, β⟩ (multiBitBKResidues bk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct)
        (polyResidues s) =
      ((multiBitPBS b_g b_ks bk ksk f ct).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [multiBitPBSPhaseResidues, multiBitPBSResidues_eq b_g b_ks bk ksk f ct, lwePhaseResidues_eq]

/-- `pbsManyLUTPhaseResidues` agrees with the exact per-slot phases of `pbsManyLUT` whenever
`0 < κ → κ ≤ d → κ ∣ d → 0 < q` (including `q = 0` when `¬ (0 < κ ∧ κ ≤ d ∧ κ ∣ d)`). -/
theorem pbsManyLUTPhaseResidues_eq {d q ℓ ℓ_ks n κ : ℕ} (b_g b_ks : ℕ)
    (hq : 0 < κ → κ ≤ d → κ ∣ d → 0 < q)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (ct_in : LWECiphertext n q) (s : Fin n → ZMod q) :
    pbsManyLUTPhaseResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks⟩ (bkResidues bk) (lweKSKResidues ksk)
        (manyLUTTablesResidues fs) (lweCtResidues ct_in) (polyResidues s) =
      (pbsManyLUT b_g b_ks κ bk ksk fs ct_in).toList.map fun ct => (ct.phase s).val := by
  rw [pbsManyLUTPhaseResidues, pbsManyLUTResidues_eq b_g b_ks hq bk ksk fs ct_in, List.map_map]
  by_cases h : 0 < κ ∧ κ ≤ d ∧ κ ∣ d
  · have : NeZero q := ⟨(hq h.1 h.2.1 h.2.2).ne'⟩
    refine List.map_congr_left fun ct _ => ?_
    exact lwePhaseResidues_eq s ct
  · simp only [pbsManyLUT, h, ↓reduceDIte, Vector.toList_ofFn, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun _ => lwePhaseResidues_eq_of_mask_eq_zero s _ fun _ => rfl

/-- `lwePackSlotsPubFuncKSPhaseResidues` agrees with coefficient `0` of the packed RLWE phase of
`lwePackSlotsPubFuncKS` for `0 < q`. -/
theorem lwePackSlotsPubFuncKSPhaseResidues_eq {m n t q ℓ : ℕ} [Fact t.Prime] (hq : 0 < q)
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (pksk : PubFuncKSKey n (2 ^ m) q ℓ)
    (cts : Fin 2 → Fin (2 ^ m / 2) → LWECiphertext n q) (S : Negacyclic (ZMod q) (2 ^ m)) :
    lwePackSlotsPubFuncKSPhaseResidues (2 ^ m) q ⟨t, ζ.val, n, b, ℓ⟩ (pubFuncKSKResidues pksk)
        (slotLWECtsResidues cts) (polyResidues S.coeffs) =
      (((lwePackSlotsPubFuncKS hm ζ hprim b pksk cts).phase S).coeffs 0).val := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  rw [lwePackSlotsPubFuncKSPhaseResidues,
    lwePackSlotsPubFuncKSResidues_eq hm ζ hprim b pksk cts,
    sampleExtractResidues_eq, lwePhaseResidues_eq, phase_sampleExtract]

/-- `approxSignedPBSPhaseResidues` agrees with the exact phase of `approxSignedPBS` for `0 < q`. -/
theorem approxSignedPBSPhaseResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q)
    (b_g shift b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    approxSignedPBSPhaseResidues d q ⟨b_g, shift, b_ks, ℓ, ℓ_ks⟩ (bkResidues bk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct)
        (polyResidues s) =
      ((approxSignedPBS b_g shift b_ks bk ksk f ct).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [approxSignedPBSPhaseResidues, approxSignedPBSResidues_eq b_g shift b_ks bk ksk f ct,
    lwePhaseResidues_eq]

/-- `ternaryPBSPhaseResidues` agrees with the exact phase of `ternaryPBS` for `0 < q`. -/
theorem ternaryPBSPhaseResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (bk : TernaryBootKey d q ℓ n) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    ternaryPBSPhaseResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks⟩ (ternaryBootKeyResidues bk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct)
        (polyResidues s) =
      ((ternaryPBS b_g b_ks bk ksk f ct).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ternaryPBSPhaseResidues, ternaryPBSResidues_eq hq b_g b_ks bk ksk f ct, lwePhaseResidues_eq]

/-- `treePBSPhaseResidues` agrees with the exact phase of `treePBS` whenever `k ≠ 0 → 0 < q`
(including `k = 0` at `q = 0`). -/
theorem treePBSPhaseResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d] (hq : k ≠ 0 → 0 < q)
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) (digits : Fin k → LWECiphertext n q)
    (table : (Fin k → Fin B) → ZMod q) (s : Fin n → ZMod q) :
    treePBSPhaseResidues d q ⟨b_g, b_ks, b_pf, ℓ_br, ℓ_ks, ℓ_pf⟩ (bkResidues bk)
        (lweKSKResidues ksk) (treePFKSKeyResidues pfks)
        (List.ofFn fun i => lweCtResidues (digits i)) (treeTableResidues table) (polyResidues s) =
      ((treePBS b_g b_ks b_pf bk ksk pfks digits table).phase s).val := by
  rw [treePBSPhaseResidues, treePBSResidues_eq b_g b_ks b_pf hq bk ksk pfks digits table]
  cases k with
  | zero => exact lwePhaseResidues_eq_of_mask_eq_zero s _ fun _ => rfl
  | succ k' =>
    have : NeZero q := ⟨(hq (Nat.succ_ne_zero k')).ne'⟩
    exact lwePhaseResidues_eq s _

/-- `wopPBSVerticalPhaseResidues` agrees with the exact phase of `wopPBSVertical` whenever the
vertical-packing `Odd q` guard holds (including `q = 0` and even `q` on the skipped corners). -/
theorem wopPBSVerticalPhaseResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hodd : k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    wopPBSVerticalPhaseResidues d q k_hi k_lo ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun idx => (table idx).val) (lweCtResidues ct) (polyResidues s) =
      ((wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase s).val := by
  have heq := wopPBSVerticalResidues_eq k_hi k_lo b_br b_pf b_out ℓ_out b_ks hodd cbk ksk table ct
  rw [wopPBSVerticalPhaseResidues, heq]
  by_cases hskip : k_hi + k_lo = 0 ∨ ℓ_out = 0 ∨ b_out = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0
  · have hmin (a b : ℕ) : min a (2 ^ (a + b)) = a :=
      Nat.min_eq_left
        ((Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_right two_pos (by omega)))
    have hcond : (decide (k_hi + k_lo = 0) || decide (ℓ_out = 0) || decide (b_out = 0) ||
        decide (ℓ_pf = 0) || decide (b_pf = 0)) = true := by
      rcases hskip with h | h | h | h | h <;> simp [h]
    have hfst := congrArg Prod.fst heq
    rw [wopPBSVerticalResidues] at hfst
    dsimp only at hfst
    rw [List.length_ofFn, hmin k_hi k_lo, show min k_lo (2 ^ (k_hi + k_lo)) = k_lo by
        rw [Nat.add_comm]
        exact hmin k_lo k_hi,
      ite_eq_right (NeZero.ne d), ite_eq_left hcond] at hfst
    refine lwePhaseResidues_eq_of_mask_eq_zero s
      (wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct) fun hq0 => by
        subst hq0
        funext i
        have hi := congrArg (fun l => l.getD i.val 0) hfst
        have hlen : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
        simpa [hlen, lweCtResidues, polyResidues, List.getD_eq_getElem?_getD, i.isLt] using hi.symm
  · push Not at hskip
    rcases hskip with ⟨h1, h2, h3, h4, h5⟩
    have : NeZero q := ⟨(hodd h1 h2 h3 h4 h5).pos.ne'⟩
    exact lwePhaseResidues_eq s _

/-- `windowedAutPBSPhaseResidues` agrees with the exact phase of `windowedAutPBS` for `0 < q`. -/
theorem windowedAutPBSPhaseResidues_eq {w m q ℓ_g ℓ_ak ℓ_ks n : ℕ} (hq : 0 < q)
    (b_g b_ak b_ks : ℕ) (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (ct_in : LWECiphertext n q) (s : Fin n → ZMod q) :
    windowedAutPBSPhaseResidues (2 ^ m) q ⟨b_g, b_ak, b_ks, ℓ_g, ℓ_ak, ℓ_ks⟩
        (windowedAutBootKeyResidues wbk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) (polyResidues s) =
      ((windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in).phase s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [windowedAutPBSPhaseResidues, windowedAutPBSResidues_eq b_g b_ak b_ks hq wbk ksk f ct_in,
    lwePhaseResidues_eq]

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `approxPBSPhaseResidues` is computable in uniform polynomial time with unary `d` for any fixed
polynomial-time integer polynomial multiplier `mulRes` on `encIntPolyPair → encList encIntBin`. -/
@[fun_prop]
theorem computableInPolyTime_approxPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPBSParams} {mulRes : List ℤ → List ℤ → List ℤ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ}
    {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hmul : ComputableInPolyTime (fun z : List ℤ × List ℤ => mulRes z.1 z.2)
      encIntPolyPair (encList encIntBin))
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => approxPBSPhaseResidues (d x) (q x) (p x) mulRes (bk x) (ksk x) (lut x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_approxPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) hmul hbk hksk hlut hct)

/-- `batchPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_batchPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {fs : α → List (List ℕ)}
    {cts : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => batchPBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (fs x) (cts x) (s x))
      enc (encList encNat) := by
  have _ := computableInPolyTime_batchPBSResidues (b_g := fun x => (p x).bG)
    (b_ks := fun x => (p x).bKs) (ℓ := fun x => (p x).ellBr) (ℓ_ks := fun x => (p x).ellKs)
    hd hq (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk hfs hcts
  realize_ppt [batchPBSPhaseResidues]

/-- `apPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_apPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEAPParams}
    {bk : α → List (List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {ct_in : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEAPParams)
    (hbk : ComputableInPolyTime bk enc encAPBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct_in : ComputableInPolyTime ct_in enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => apPBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (tv x) (ct_in x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_apPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk htv hct_in)

/-- `multiBitPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_multiBitPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEMultiBitParams}
    {bk : α → List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ}
    {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEMultiBitParams)
    (hbk : ComputableInPolyTime bk enc encMultiBitBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => multiBitPBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (lut x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_multiBitPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk hlut hct)

/-- `pbsManyLUTPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_pbsManyLUTPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {fs : α → List (List ℕ)}
    {ct_in : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues)
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => pbsManyLUTPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (fs x) (ct_in x) (s x))
      enc (encList encNat) := by
  have _ := computableInPolyTime_pbsManyLUTResidues (b_g := fun x => (p x).bG)
    (b_ks := fun x => (p x).bKs) (ℓ := fun x => (p x).ellBr) (ℓ_ks := fun x => (p x).ellKs)
    hd hq (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk hfs hct
  realize_ppt [pbsManyLUTPhaseResidues]

/-- `lwePackSlotsPubFuncKSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_lwePackSlotsPubFuncKSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPubFuncKSParams}
    {pksk : α → List (List (List ℕ × List ℕ))} {cts : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPubFuncKSParams)
    (hpksk : ComputableInPolyTime pksk enc encPubFuncKSKResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => lwePackSlotsPubFuncKSPhaseResidues (d x) (q x) (p x) (pksk x) (cts x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_sampleExtractResidues hd hq
      (computableInPolyTime_lwePackSlotsPubFuncKSResidues hd (by realize_ppt) (by realize_ppt)
        (by realize_ppt) hq (by realize_ppt) (by realize_ppt) hpksk hcts))

/-- `approxSignedPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHESignedPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHESignedPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => approxSignedPBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (tv x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_approxSignedPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk htv hct)

/-- `ternaryPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_ternaryPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ}
    {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encTernaryBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => ternaryPBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (lut x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_ternaryPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) hbk hksk hlut hct)

/-- `treePBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_treePBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHETreePBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {pfks : α → List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {digits : α → List (List ℕ × ℕ)} {table : α → List ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHETreePBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hpfks : ComputableInPolyTime pfks enc encTreePFKSKeyResidues)
    (hdigits : ComputableInPolyTime digits enc (encList encLWECtResidues))
    (htable : ComputableInPolyTime table enc (encList encNat))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => treePBSPhaseResidues (d x) (q x) (p x) (bk x) (ksk x) (pfks x) (digits x)
        (table x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_treePBSResidues hd hq (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hbk hksk hpfks hdigits htable)

/-- `wopPBSVerticalPhaseResidues` is computable in uniform polynomial time with unary `d` and
`TFHECircuitBootParams.ellOut`. -/
@[fun_prop]
theorem computableInPolyTime_wopPBSVerticalPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q k_hi k_lo : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {table : α → List ℕ}
    {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk_hi : ComputableInPolyTime k_hi enc encNat) (hk_lo : ComputableInPolyTime k_lo enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htable : ComputableInPolyTime table enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => wopPBSVerticalPhaseResidues (d x) (q x) (k_hi x) (k_lo x) (p x) (cbk x) (ksk x)
        (table x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_wopPBSVerticalResidues hd hq hk_hi hk_lo (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hcbk hksk htable hct)

/-- `windowedAutPBSPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_windowedAutPBSPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEWindowedAutParams}
    {wbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {ct_in : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEWindowedAutParams)
    (hwbk : ComputableInPolyTime wbk enc encWindowedAutBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct_in : ComputableInPolyTime ct_in enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => windowedAutPBSPhaseResidues (d x) (q x) (p x) (wbk x) (ksk x) (tv x) (ct_in x)
        (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_windowedAutPBSResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hwbk hksk htv hct_in)

/-! ### 5. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def bsPoly (a b : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![a, b]
private def bsRGSW : RGSWCiphertext 2 17 1 :=
  ⟨![⟨bsPoly 1 2, bsPoly 3 1⟩], ![⟨bsPoly 3 1, bsPoly 1 2⟩]⟩
private def bsKSK : LWEKeySwitchKey 2 1 17 1 := ⟨![![⟨![1], 2⟩], ![⟨![3], 4⟩]]⟩
private def bsCBK : CircuitBootKey 1 2 17 1 1 :=
  let a := bsPoly 1 2
  let b := bsPoly 3 1
  { bk := ![bsRGSW]
    pfksMask := ⟨![⟨![⟨a, b⟩]⟩, ⟨![⟨b, b⟩]⟩], ⟨![⟨b, a⟩]⟩⟩
    pfksBody := ⟨![⟨![⟨b, a⟩]⟩, ⟨![⟨a, a⟩]⟩], ⟨![⟨a, b⟩]⟩⟩ }
private def bsAPBK : APBootKey 1 2 17 1 2 1 := ⟨fun _ _ _ => bsRGSW⟩
private def bsMBBK : Fin 1 → (Fin 1 → Bool) → RGSWCiphertext 2 17 1 := fun _ _ => bsRGSW
private def bsTernBK : TernaryBootKey 2 17 1 1 := ⟨![bsRGSW], ![bsRGSW]⟩
private def bsTreePFKS : TreePFKSKey 1 2 17 1 2 :=
  ⟨by decide, fun _ => ⟨![⟨![⟨bsPoly 1 2, bsPoly 3 1⟩]⟩], ⟨![⟨bsPoly 3 1, bsPoly 1 2⟩]⟩⟩⟩
private def bsPubKSK : PubFuncKSKey 1 2 17 1 := ⟨![⟨![⟨bsPoly 1 2, bsPoly 3 1⟩]⟩]⟩
private def bsWinBK : WindowedAutBootKey 1 1 17 1 1 1 :=
  ⟨![bsRGSW], ![⟨![⟨bsPoly 2 1, bsPoly 1 3⟩]⟩], ⟨![⟨bsPoly 1 0, bsPoly 0 2⟩]⟩⟩
private def bsF (x : ZMod (2 * 2)) : ZMod 17 := (x.val : ZMod 17) + 1
private def bsCt : LWECiphertext 1 17 := ⟨![3], 5⟩
private def bsSec1 : Fin 1 → ZMod 17 := ![3]
private def bsSec2 : Negacyclic (ZMod 17) 2 := bsPoly 2 5
private def bsPBSParams : TFHEPBSParams := ⟨3, 3, 1, 1⟩
private def bsCBParams : TFHECircuitBootParams := ⟨3, 3, 3, 3, 1, 1, 1, 1⟩
private def bsTreeTbl : (Fin 1 → Fin 2) → ZMod 17 := fun i => ((i 0).val : ZMod 17) + 2
private def bsWopTbl : Fin 2 → ZMod 17 := ![4, 9]

-- Witness 1: Active end-to-end execution across all 11 pipelines at `d = 2, n = 1, q = 17`
-- (`m = 1, t = 5, ζ = 2` for `lwePackSlotsPubFuncKS`; exact `(· * ·)` / `negacyclicMulIntResidues`
-- for `approxPBS`), linking each to its `*_eq` theorem.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let bkR := bkResidues ![bsRGSW]
    let kskR := lweKSKResidues bsKSK
    let tvR := polyResidues (testPoly bsF).coeffs
    let ctR := lweCtResidues bsCt
    let sR := polyResidues bsSec1
    let sc : Fin 2 → Fin (2 ^ 1 / 2) → LWECiphertext 1 17 :=
      fun r _ => if r = 0 then bsCt else ⟨![1], 6⟩
    approxPBSPhaseResidues 2 17 bsPBSParams (negacyclicMulIntResidues 2) bkR kskR tvR ctR sR =
      ((approxPBS 3 3 (· * ·) ![bsRGSW] bsKSK bsF bsCt).phase bsSec1).val ∧
    batchPBSPhaseResidues 2 17 bsPBSParams bkR kskR [tvR] [ctR] sR =
      [((batchPBS 3 3 ![bsRGSW] bsKSK ![bsF] ![bsCt] 0).phase bsSec1).val] ∧
    apPBSPhaseResidues 2 17 ⟨3, 3, 1, 1, 2⟩ (apBootKeyResidues bsAPBK) kskR tvR ctR sR =
      ((apPBS 3 3 bsAPBK bsKSK bsF bsCt).phase bsSec1).val ∧
    multiBitPBSPhaseResidues 2 17 ⟨3, 3, 1, 1, 1⟩ (multiBitBKResidues bsMBBK) kskR tvR ctR sR =
      ((multiBitPBS 3 3 bsMBBK bsKSK bsF bsCt).phase bsSec1).val ∧
    pbsManyLUTPhaseResidues 2 17 bsPBSParams bkR kskR
        (manyLUTTablesResidues (d := 2) (κ := 1) ![bsF]) ctR sR =
      ((pbsManyLUT 3 3 1 ![bsRGSW] bsKSK ![bsF] bsCt).toList.map fun ct =>
        (ct.phase bsSec1).val) ∧
    lwePackSlotsPubFuncKSPhaseResidues 2 17 ⟨5, 2, 1, 3, 1⟩ (pubFuncKSKResidues bsPubKSK)
        (slotLWECtsResidues sc) (polyResidues bsSec2.coeffs) =
      (((lwePackSlotsPubFuncKS (m := 1) (by decide) (2 : ZMod 5) hprim 3 bsPubKSK
        sc).phase bsSec2).coeffs 0).val ∧
    approxSignedPBSPhaseResidues 2 17 ⟨3, 1, 3, 1, 1⟩ bkR kskR tvR ctR sR =
      ((approxSignedPBS 3 1 3 ![bsRGSW] bsKSK bsF bsCt).phase bsSec1).val ∧
    ternaryPBSPhaseResidues 2 17 bsPBSParams (ternaryBootKeyResidues bsTernBK) kskR tvR ctR sR =
      ((ternaryPBS 3 3 bsTernBK bsKSK bsF bsCt).phase bsSec1).val ∧
    treePBSPhaseResidues 2 17 ⟨3, 3, 3, 1, 1, 1⟩ bkR kskR (treePFKSKeyResidues bsTreePFKS)
        [ctR] (treeTableResidues bsTreeTbl) sR =
      ((treePBS 3 3 3 ![bsRGSW] bsKSK bsTreePFKS ![bsCt] bsTreeTbl).phase bsSec1).val ∧
    wopPBSVerticalPhaseResidues 2 17 1 0 bsCBParams (circuitBootKeyResidues bsCBK) kskR
        (List.ofFn fun idx => (bsWopTbl idx).val) ctR sR =
      ((wopPBSVertical 1 0 3 3 3 1 3 bsCBK bsKSK bsWopTbl bsCt).phase bsSec1).val ∧
    windowedAutPBSPhaseResidues 2 17 ⟨3, 3, 3, 1, 1, 1⟩ (windowedAutBootKeyResidues bsWinBK)
        kskR tvR ctR sR =
      ((windowedAutPBS 3 3 3 bsWinBK bsKSK bsF bsCt).phase bsSec1).val := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hmul : ∀ x y : Negacyclic ℤ 2,
      negacyclicMulIntResidues 2 (List.ofFn x.coeffs) (List.ofFn y.coeffs) =
        List.ofFn (x * y).coeffs := fun x y => negacyclicMulIntResidues_ofFn x.coeffs y.coeffs
  exact ⟨approxPBSPhaseResidues_eq (by decide) 3 3 _ _ (fun _ _ => hmul) _ _ _ _ _,
    by simpa [List.ofFn_succ, List.ofFn_zero, bsPBSParams] using
      batchPBSPhaseResidues_eq (k := 1) (q := 17) (fun _ => by decide) 3 3
        ![bsRGSW] bsKSK ![bsF] ![bsCt] bsSec1,
    apPBSPhaseResidues_eq (by decide) 3 3 bsAPBK bsKSK bsF bsCt bsSec1,
    multiBitPBSPhaseResidues_eq (by decide) 3 3 bsMBBK bsKSK bsF bsCt bsSec1,
    pbsManyLUTPhaseResidues_eq (κ := 1) 3 3 (fun _ _ _ => by decide) ![bsRGSW] bsKSK
      ![bsF] bsCt bsSec1,
    lwePackSlotsPubFuncKSPhaseResidues_eq (m := 1) (by decide) (by decide) (2 : ZMod 5) hprim 3
      bsPubKSK (fun r _ => if r = 0 then bsCt else ⟨![1], 6⟩) bsSec2,
    approxSignedPBSPhaseResidues_eq (by decide) 3 1 3 ![bsRGSW] bsKSK bsF bsCt bsSec1,
    ternaryPBSPhaseResidues_eq (by decide) 3 3 bsTernBK bsKSK bsF bsCt bsSec1,
    by simpa [List.ofFn_succ, List.ofFn_zero] using
      treePBSPhaseResidues_eq (k := 1) (q := 17) (fun _ => by decide) 3 3 3 ![bsRGSW] bsKSK
        bsTreePFKS ![bsCt] bsTreeTbl bsSec1,
    wopPBSVerticalPhaseResidues_eq 1 0 3 3 3 1 3
      (fun _ _ _ _ _ => by decide) bsCBK bsKSK bsWopTbl bsCt bsSec1,
    windowedAutPBSPhaseResidues_eq (by decide) 3 3 3 bsWinBK bsKSK bsF bsCt bsSec1⟩

-- Witness 2a: `q = 0` boundary agreements (`batchPBS` `k = 0`, `pbsManyLUT` `κ = 0` or
-- `κ = 3, d = 2`, `treePBS` `k = 0`, and `wopPBSVertical` `k_hi = k_lo = 0`).
private example :
    let ksk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ksk20 : LWEKeySwitchKey 2 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
    let cbk0 : CircuitBootKey 0 1 0 0 0 :=
      { bk := Fin.elim0
        pfksMask := ⟨![⟨Fin.elim0⟩], ⟨Fin.elim0⟩⟩
        pfksBody := ⟨![⟨Fin.elim0⟩], ⟨Fin.elim0⟩⟩ }
    let pfks0 : TreePFKSKey 0 1 0 0 1 := ⟨Nat.one_dvd 1, fun _ => ⟨Fin.elim0, ⟨Fin.elim0⟩⟩⟩
    batchPBSPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ [] (lweKSKResidues ksk0) [] [] [] = [] ∧
    pbsManyLUTPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ [] (lweKSKResidues ksk0) [] ([], 0) [] = [] ∧
    pbsManyLUTPhaseResidues 2 0 ⟨0, 0, 0, 0⟩ [] (lweKSKResidues ksk20) [[], [], []] ([], 0) [] =
      [0, 0, 0] ∧
    treePBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 0, 0⟩ [] (lweKSKResidues ksk0)
        (treePFKSKeyResidues pfks0) []
        (treeTableResidues (B := 1) (k := 0) fun _ => (-1 : ZMod 0)) [] = 1 ∧
    wopPBSVerticalPhaseResidues 1 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) [(-1 : ZMod 0).val] (lweCtResidues ct0) [] = 1 := by
  intro ksk0 ksk20 ct0 cbk0 pfks0
  let bk0 : Fin 0 → RGSWCiphertext 1 0 0 := Fin.elim0
  have hb := batchPBSPhaseResidues_eq (d := 1) (q := 0) (ℓ := 0) (ℓ_ks := 0) (n := 0) (k := 0)
    (fun h => absurd rfl h) 0 0 bk0 ksk0 Fin.elim0 Fin.elim0 Fin.elim0
  have hm0 := pbsManyLUTPhaseResidues_eq (d := 1) (q := 0) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 0)
    0 0 (fun h => absurd h (by decide)) bk0 ksk0 Fin.elim0 ct0 Fin.elim0
  have hm3 := pbsManyLUTPhaseResidues_eq (d := 2) (q := 0) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 3)
    0 0 (fun _ hle => absurd hle (by decide)) (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 0) ksk20
    (fun _ _ => 0) ct0 Fin.elim0
  have ht := treePBSPhaseResidues_eq (d := 1) (q := 0) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0)
    (n := 0) (B := 1) (k := 0) (fun h => absurd rfl h) 0 0 0 bk0 ksk0 pfks0 Fin.elim0
    (fun _ => (-1 : ZMod 0)) Fin.elim0
  have hw := wopPBSVerticalPhaseResidues_eq (d := 1) (q := 0) (ℓ_br := 0) (ℓ_pf := 0) (ℓ_ks := 0)
    (n := 0) 0 0 0 0 0 0 0 (fun h => absurd rfl h) cbk0 ksk0 (fun _ => (-1 : ZMod 0)) ct0 Fin.elim0
  exact ⟨by simpa [bk0, bkResidues, polyResidues] using hb,
    by simpa [bk0, bkResidues, pbsManyLUT, manyLUTTablesResidues, lweCtResidues, polyResidues,
        ct0, Vector.toList_ofFn, List.ofFn_zero] using hm0,
    by simpa [bkResidues, pbsManyLUT, manyLUTTablesResidues, manyLUTTestPoly, lweCtResidues,
        polyResidues, ct0, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
        LWECiphertext.phase, dotProduct] using hm3,
    by simpa [bk0, bkResidues, polyResidues, treePBS, LWECiphertext.phase, dotProduct] using ht,
    by
      have hval : ((wopPBSVertical 0 0 0 0 0 0 0 cbk0 ksk0 (fun _ => (-1 : ZMod 0)) ct0).phase
          Fin.elim0).val = 1 := by
        simp only [wopPBSVertical, verticalPack, cmuxTree, packLUTPoly, blindRotateAcc_eq,
          lweKeySwitch_body, sampleExtract_body, LWECiphertext.phase, dotProduct,
          Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Nat.add_zero, Fin.foldl_zero,
          ZMod.val_zero, Nat.sub_zero, Ciphertext.mulConst]
        rw [show (2 : ℕ) = 2 * 1 from rfl, Negacyclic.negacyclicMonomial_eq_pow,
          Negacyclic.negacyclicX_pow_two_mul_d, one_mul]
        decide
      rw [hval] at hw
      simpa [cbk0, circuitBootKeyResidues, bkResidues, lweCtResidues, polyResidues, ct0] using hw⟩

-- Witness 2b: `q = 0` `≠` separations backing `0 < q` on the first five pipelines.
private example :
    let bk0 : Fin 0 → RGSWCiphertext 1 0 0 := Fin.elim0
    let ksk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
    let fNeg : ZMod (2 * 1) → ZMod 0 := fun _ => -1
    let s0 : Fin 0 → ZMod 0 := Fin.elim0
    let ap0 : APBootKey 0 1 0 0 1 0 := ⟨Fin.elim0⟩
    let mb0 : Fin 0 → (Fin 1 → Bool) → RGSWCiphertext 1 0 0 := Fin.elim0
    approxPBSPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ (fun _ _ => []) [] (lweKSKResidues ksk0)
        (polyResidues (testPoly fNeg).coeffs) (lweCtResidues ct0) [] ≠
      ((approxPBS 0 0 (· * ·) bk0 ksk0 fNeg ct0).phase s0).val ∧
    batchPBSPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ [] (lweKSKResidues ksk0)
        [polyResidues (testPoly fNeg).coeffs] [lweCtResidues ct0] [] ≠
      List.ofFn (fun r : Fin 1 =>
        ((batchPBS 0 0 bk0 ksk0 ![fNeg] ![ct0] r).phase s0).val) ∧
    apPBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 1⟩ (apBootKeyResidues ap0) (lweKSKResidues ksk0)
        (polyResidues (testPoly fNeg).coeffs) (lweCtResidues ct0) [] ≠
      ((apPBS 0 0 ap0 ksk0 fNeg ct0).phase s0).val ∧
    multiBitPBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 1⟩ (multiBitBKResidues mb0) (lweKSKResidues ksk0)
        (polyResidues (testPoly fNeg).coeffs) (lweCtResidues ct0) [] ≠
      ((multiBitPBS 0 0 mb0 ksk0 fNeg ct0).phase s0).val ∧
    pbsManyLUTPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ [] (lweKSKResidues ksk0)
        (manyLUTTablesResidues (d := 1) (κ := 1) ![fNeg]) (lweCtResidues ct0) [] ≠
      ((pbsManyLUT 0 0 1 bk0 ksk0 ![fNeg] ct0).toList.map fun ct => (ct.phase s0).val) := by
  intro bk0 ksk0 ct0 fNeg s0 ap0 mb0
  have hmon : (Negacyclic.negacyclicMonomial (R := ZMod 0) (d := 1) (2 * 1)) = 1 := by
    rw [Negacyclic.negacyclicMonomial_eq_pow, Negacyclic.negacyclicX_pow_two_mul_d]
  have hms : (lweModSwitch (2 * 1) ct0).body = 0 := by
    rw [lweModSwitch_body]
    simp [ct0, ZMod.modulusSwitch]
  exact ⟨by
      simp [approxPBSPhaseResidues, approxPBSResidues, approxBlindRotateResidues,
        blindRotateAccWithResidues, sampleExtractResidues, sampleExtractAtResidues, approxPBS,
        approxBlindRotate, blindRotateAccWith_eq, lweKeySwitchResidues, lweCtResidues,
        lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body, sampleExtract_body,
        hms, hmon, Ciphertext.mulConst, testPoly, fNeg, s0],
    by
      simp [batchPBSPhaseResidues, batchPBSResidues, batchPBS, pbs_eq, pbsResidues,
        blindRotate_eq, blindRotateResidues, blindRotateAccResidues, blindRotateAccWithResidues,
        sampleExtractResidues, sampleExtractAtResidues, lweKeySwitchResidues, lweCtResidues,
        lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body, sampleExtract_body,
        hms, hmon, Ciphertext.mulConst, testPoly, fNeg, s0],
    by
      simp [apPBSPhaseResidues, apPBSResidues, apBlindRotateResidues, apBlindRotateAccResidues,
        sampleExtractResidues, sampleExtractAtResidues, apPBS, apBlindRotate, apBlindRotateAcc,
        lweKeySwitchResidues, lweCtResidues, lwePhaseResidues, LWECiphertext.phase, dotProduct,
        lweKeySwitch_body, materializeLWECt_eq, materializeCiphertext_eq, sampleExtract_body,
        hms, hmon, Ciphertext.mulConst, testPoly, fNeg, s0],
    by
      simp [multiBitPBSPhaseResidues, multiBitPBSResidues, multiBitBlindRotateResidues,
        multiBitBlindRotateAccResidues, sampleExtractResidues, sampleExtractAtResidues,
        multiBitPBS_eq, multiBitBlindRotate_eq, multiBitBlindRotateAcc_eq, lweKeySwitchResidues,
        lweCtResidues, lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body,
        materializeLWECt_eq, materializeCiphertext_eq, sampleExtract_body, hms, hmon,
        Ciphertext.mulConst, testPoly, fNeg, s0],
    by
      simp [pbsManyLUTPhaseResidues, pbsManyLUTResidues, pbsManyLUT, blindRotate_eq,
        blindRotateResidues, blindRotateAccResidues, blindRotateAccWithResidues,
        manyLUTTablesResidues, sampleExtractAtResidues, lweKeySwitchResidues, lweCtResidues,
        lwePhaseResidues, polyResidues, LWECiphertext.phase, dotProduct, materializeLWECt_eq,
        materializeCiphertext_eq, materializePoly_eq, manyLUTTestPoly, hms, hmon,
        Ciphertext.mulConst, fNeg, s0, ct0, Vector.toList_ofFn, lweKeySwitch_body]⟩

private theorem slotBasisPoly_2_5_2 (hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1))
    (r : Fin 2) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (slotBasisPoly (m := 1) (by decide) (2 : ZMod 5) hprim r ⟨0, by decide⟩).coeffs 0 = -2 ∧
      slotBasisPolyResidues 2 5 2 r.val 0 = [-2, if r = 0 then -1 else 1] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
  let qPoly : Negacyclic (ZMod 5) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => if i.val = 0 then 3 else if r = 0 then 4 else 1
  have hq : (SlotBatching.batchEquiv (m := 1) (by decide) (2 : ZMod 5) hprim).symm
      (fun r' c' => if r' = r ∧ c' = c0 then 1 else 0) = qPoly := by
    rw [RingEquiv.symm_apply_eq]
    funext r' c'
    simp only [SlotBatching.batchEquiv_apply, negacyclicCRTEquiv_apply, SlotBatching.slotIndex_val,
      qPoly]
    fin_cases r <;> fin_cases r' <;> fin_cases c' <;> decide
  have hres := slotBasisPolyResidues_eq (m := 1) (by decide) (2 : ZMod 5) hprim r c0
  change slotBasisPolyResidues 2 5 2 r.val 0 =
    List.ofFn (slotBasisPoly (m := 1) (by decide) (2 : ZMod 5) hprim r c0).coeffs at hres
  have hcoeff : slotBasisPoly (m := 1) (by decide) (2 : ZMod 5) hprim r c0 =
      centerLiftPoly qPoly := by
    simp only [slotBasisPoly, materializePoly_eq]
    exact congrArg centerLiftPoly (by convert hq)
  change (slotBasisPoly (m := 1) (by decide) (2 : ZMod 5) hprim r c0).coeffs 0 = -2 ∧ _
  rw [hcoeff] at hres ⊢
  refine ⟨by
      change (3 : ZMod 5).valMinAbs = -2
      decide, ?_⟩
  rw [hres, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  fin_cases r <;>
    simp only [qPoly, Nat.reducePow, Fin.isValue, coeffs_centerLiftPoly, Fin.succ_zero_eq_one,
      Int.reduceNeg, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, List.cons.injEq,
      and_true] <;> decide

-- Witness 2b': `q = 0` `≠` separation backing `0 < q` on `lwePackSlotsPubFuncKS`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let S0 : Negacyclic (ZMod 0) 2 := 0
    let pub0 : PubFuncKSKey 0 2 0 0 := ⟨Fin.elim0⟩
    let ctsNeg : Fin 2 → Fin (2 ^ 1 / 2) → LWECiphertext 0 0 := fun _ _ => ⟨Fin.elim0, -1⟩
    lwePackSlotsPubFuncKSPhaseResidues 2 0 ⟨5, 2, 0, 0, 0⟩ (pubFuncKSKResidues pub0)
        (slotLWECtsResidues ctsNeg) (polyResidues S0.coeffs) ≠
      (((lwePackSlotsPubFuncKS (m := 1) (by decide) (2 : ZMod 5) hprim 0 pub0
        ctsNeg).phase S0).coeffs 0).val := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim S0 pub0 ctsNeg
  let c0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
  have h0 : lwePackSlotsPubFuncKSPhaseResidues 2 0 ⟨5, 2, 0, 0, 0⟩ (pubFuncKSKResidues pub0)
      (slotLWECtsResidues ctsNeg) (polyResidues S0.coeffs) = 0 := by
    have hs0 : slotBasisPolyResidues 2 5 2 0 0 = [-2, -1] := (slotBasisPoly_2_5_2 hprim 0).2
    have hs1 : slotBasisPolyResidues 2 5 2 1 0 = [-2, 1] := (slotBasisPoly_2_5_2 hprim 1).2
    simp [lwePackSlotsPubFuncKSPhaseResidues, lwePackSlotsPubFuncKSResidues,
      pubFuncKeySwitchResidues, slotLWECtsResidues, sampleExtractResidues, sampleExtractAtResidues,
      lwePhaseResidues, lweCtResidues, polyResidues, hs0, hs1, ctsNeg, pub0, S0]
  have hph : ((lwePackSlotsPubFuncKS (m := 1) (by decide) (2 : ZMod 5) hprim 0 pub0
      ctsNeg).phase S0).coeffs 0 = 4 := by
    have hget {α : Type} {k : ℕ} (g : Fin k → α) (i : Fin k) : (Vector.ofFn g).get i = g i := by
      simp [Vector.get, Fin.cast]
    have hrc (rc : Fin 2 × Fin (2 ^ 1 / 2)) :
        (slotBasisPoly (m := 1) (by decide) (2 : ZMod 5) hprim rc.1 rc.2).coeffs 0 = -2 := by
      rw [show rc.2 = c0 from Fin.ext (Nat.lt_one_iff.mp rc.2.isLt)]
      exact (slotBasisPoly_2_5_2 hprim rc.1).1
    simp only [lwePackSlotsPubFuncKS, pubFuncKeySwitch, Fin.foldl_zero, Ciphertext.phase, S0,
      mul_zero, sub_zero, materializePoly_eq, materializeLWECt_eq, hget, ctsNeg,
      Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, castPoly, Negacyclic.coeffs_mapPoly, hrc, Int.coe_castRingHom,
      Int.cast_neg, Int.cast_ofNat, mul_neg, neg_mul, neg_neg, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    decide
  rw [h0, hph]
  decide

-- Witness 2c: `q = 0` `≠` separations backing `0 < q` (and `hodd`) on the remaining five.
private example :
    let bk0 : Fin 0 → RGSWCiphertext 1 0 0 := Fin.elim0
    let ksk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
    let fNeg : ZMod (2 * 1) → ZMod 0 := fun _ => -1
    let fNeg0 : ZMod (2 * 2 ^ 0) → ZMod 0 := fun _ => -1
    let s0 : Fin 0 → ZMod 0 := Fin.elim0
    let cbk1 : CircuitBootKey 0 1 0 1 1 :=
      { bk := Fin.elim0
        pfksMask := ⟨![⟨![⟨0, 0⟩]⟩], ⟨![⟨0, 0⟩]⟩⟩
        pfksBody := ⟨![⟨![⟨0, 0⟩]⟩], ⟨![⟨0, 0⟩]⟩⟩ }
    let pfks0 : TreePFKSKey 0 1 0 0 1 := ⟨Nat.one_dvd 1, fun _ => ⟨Fin.elim0, ⟨Fin.elim0⟩⟩⟩
    let tern0 : TernaryBootKey 1 0 0 0 := ⟨Fin.elim0, Fin.elim0⟩
    let win0 : WindowedAutBootKey 0 0 0 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
    let tblNeg : Fin (2 ^ (1 + 0)) → ZMod 0 := fun _ => -1
    approxSignedPBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 0⟩ [] (lweKSKResidues ksk0)
        (polyResidues (testPoly fNeg).coeffs) (lweCtResidues ct0) [] ≠
      ((approxSignedPBS 0 0 0 bk0 ksk0 fNeg ct0).phase s0).val ∧
    ternaryPBSPhaseResidues 1 0 ⟨0, 0, 0, 0⟩ (ternaryBootKeyResidues tern0) (lweKSKResidues ksk0)
        (polyResidues (testPoly fNeg).coeffs) (lweCtResidues ct0) [] ≠
      ((ternaryPBS 0 0 tern0 ksk0 fNeg ct0).phase s0).val ∧
    treePBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 0, 0⟩ [] (lweKSKResidues ksk0)
        (treePFKSKeyResidues pfks0) [lweCtResidues ct0]
        (treeTableResidues (B := 1) (k := 1) fun _ => (-1 : ZMod 0)) [] ≠
      ((treePBS 0 0 0 bk0 ksk0 pfks0 ![ct0] fun _ => (-1 : ZMod 0)).phase s0).val ∧
    wopPBSVerticalPhaseResidues 1 0 1 0 ⟨0, 0, 1, 1, 1, 0, 1, 1⟩ (circuitBootKeyResidues cbk1)
        (lweKSKResidues ksk0) (List.ofFn fun idx => (tblNeg idx).val) (lweCtResidues ct0) [] ≠
      ((wopPBSVertical 1 0 0 1 1 1 0 cbk1 ksk0 tblNeg ct0).phase s0).val ∧
    windowedAutPBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 0, 0⟩ (windowedAutBootKeyResidues win0)
        (lweKSKResidues ksk0) (polyResidues (testPoly fNeg0).coeffs) (lweCtResidues ct0) [] ≠
      ((windowedAutPBS 0 0 0 win0 ksk0 fNeg0 ct0).phase s0).val := by
  intro bk0 ksk0 ct0 fNeg fNeg0 s0 cbk1 pfks0 tern0 win0 tblNeg
  have hmon : (Negacyclic.negacyclicMonomial (R := ZMod 0) (d := 1) (2 * 1)) = 1 := by
    rw [Negacyclic.negacyclicMonomial_eq_pow, Negacyclic.negacyclicX_pow_two_mul_d]
  have hms : (lweModSwitch (2 * 1) ct0).body = 0 := by
    rw [lweModSwitch_body]
    simp [ct0, ZMod.modulusSwitch]
  have hmsO : (lweModSwitchOdd (2 * 2 ^ 0) ct0).body = 0 := by
    simp [lweModSwitchOdd, ct0, ZMod.modulusSwitch]
  have hact : ∀ t, activeIndices (lweModSwitchOdd (2 * 2 ^ 0) ct0).mask t = [] := fun _ => by
    simp [activeIndices]
  exact ⟨by
      simp [approxSignedPBSPhaseResidues, approxSignedPBSResidues, approxSignedBlindRotateResidues,
        blindRotateAccWithResidues, sampleExtractResidues, sampleExtractAtResidues,
        approxSignedPBS, approxSignedBlindRotate, blindRotateAccWith_eq, lweKeySwitchResidues,
        lweCtResidues, lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body,
        sampleExtract_body, hms, hmon, Ciphertext.mulConst, testPoly, fNeg, s0],
    by
      simp [ternaryPBSPhaseResidues, ternaryPBSResidues, ternaryBlindRotateResidues,
        sampleExtractResidues, sampleExtractAtResidues, ternaryPBS, ternaryBlindRotate,
        lweKeySwitchResidues, lweCtResidues, lwePhaseResidues, LWECiphertext.phase, dotProduct,
        lweKeySwitch_body, materializeLWECt_eq, materializeCiphertext_eq, sampleExtract_body,
        hms, hmon, testPoly, fNeg, s0],
    by
      simp [treePBSPhaseResidues, treePBSResidues, treePBSWithCountResidues, treePBS, pbs_eq,
        blindRotate_eq, lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body,
        materializeLWECt_eq, sampleExtract_body, treeLeafLUT, hms, hmon, Ciphertext.mulConst, s0],
    by
      simp [wopPBSVerticalPhaseResidues, wopPBSVerticalResidues, wopPBSVertical, verticalPack,
        cmuxTree, packLUTPoly, blindRotateAcc_eq, rgswCMux_eq, rgswExternalProduct_eq, sub_self,
        lwePhaseResidues, LWECiphertext.phase, dotProduct, lweKeySwitch_body, sampleExtract_body,
        hmon, Ciphertext.mulConst, tblNeg, s0],
    by
      have hl : windowedAutPBSPhaseResidues 1 0 ⟨0, 0, 0, 0, 0, 0⟩
          (windowedAutBootKeyResidues win0) (lweKSKResidues ksk0)
          (polyResidues (testPoly fNeg0).coeffs) (lweCtResidues ct0) [] = 0 := by
        simp [windowedAutPBSPhaseResidues, windowedAutPBSResidues, windowedAutBlindRotateResidues,
          sampleExtractResidues, sampleExtractAtResidues, lweKeySwitchResidues, lweCtResidues,
          lwePhaseResidues]
      rw [hl]
      simp only [windowedAutPBS_eq, windowedAutBlindRotate_eq, LWECiphertext.phase, dotProduct,
        Finset.univ_eq_empty, Finset.sum_empty, sub_zero, lweKeySwitch_body, sampleExtract_body,
        hmsO, hact, ZMod.val_zero, Nat.sub_zero, Ciphertext.mulConst]
      rw [show 2 * 1 * (2 * 1) ^ 0 = 2 * 1 from rfl, hmon, one_mul]
      simp [testPoly, fNeg0]⟩

-- Witness 3: Pinned nonzero active outputs across all 11 pipelines via kernel reduction at
-- `bsCt = ⟨![3], 5⟩` (so `lweModSwitchResidues 17 4 (lweCtResidues bsCt) = ([1], 1)` and
-- `pbsResidues` mask is `[11] ≠ [0]`, exercising CMux, `mulRes`, `bsKSK`, and `bsSec1`).
private example :
    let bkR := bkResidues ![bsRGSW]
    let kskR := lweKSKResidues bsKSK
    let tvR := polyResidues (testPoly bsF).coeffs
    let ctR := lweCtResidues bsCt
    let sR := polyResidues bsSec1
    let sc : Fin 2 → Fin (2 ^ 1 / 2) → LWECiphertext 1 17 :=
      fun r _ => if r = 0 then bsCt else ⟨![1], 6⟩
    lweModSwitchResidues 17 4 ctR = ([1], 1) ∧
    approxPBSResidues 2 17 3 3 1 1 (negacyclicMulIntResidues 2) bkR kskR tvR ctR = ([11], 1) ∧
    approxPBSPhaseResidues 2 17 bsPBSParams (negacyclicMulIntResidues 2) bkR kskR tvR ctR sR = 2 ∧
    batchPBSPhaseResidues 2 17 bsPBSParams bkR kskR [tvR] [ctR] sR = [2] ∧
    apPBSPhaseResidues 2 17 ⟨3, 3, 1, 1, 2⟩ (apBootKeyResidues bsAPBK) kskR tvR ctR sR = 9 ∧
    multiBitPBSPhaseResidues 2 17 ⟨3, 3, 1, 1, 1⟩ (multiBitBKResidues bsMBBK) kskR tvR ctR sR =
      7 ∧
    pbsManyLUTPhaseResidues 2 17 bsPBSParams bkR kskR
        (manyLUTTablesResidues (d := 2) (κ := 1) ![bsF]) ctR sR = [2] ∧
    lwePackSlotsPubFuncKSPhaseResidues 2 17 ⟨5, 2, 1, 3, 1⟩ (pubFuncKSKResidues bsPubKSK)
        (slotLWECtsResidues sc) (polyResidues bsSec2.coeffs) = 13 ∧
    approxSignedPBSPhaseResidues 2 17 ⟨3, 1, 3, 1, 1⟩ bkR kskR tvR ctR sR = 5 ∧
    ternaryPBSPhaseResidues 2 17 bsPBSParams (ternaryBootKeyResidues bsTernBK) kskR tvR ctR sR =
      2 ∧
    treePBSPhaseResidues 2 17 ⟨3, 3, 3, 1, 1, 1⟩ bkR kskR (treePFKSKeyResidues bsTreePFKS)
        [ctR] (treeTableResidues bsTreeTbl) sR = 7 ∧
    wopPBSVerticalPhaseResidues 2 17 1 0 bsCBParams (circuitBootKeyResidues bsCBK) kskR
        (List.ofFn fun idx => (bsWopTbl idx).val) ctR sR = 8 ∧
    windowedAutPBSPhaseResidues 2 17 ⟨3, 3, 3, 1, 1, 1⟩ (windowedAutBootKeyResidues bsWinBK)
        kskR tvR ctR sR = 16 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hs0 : slotBasisPolyResidues 2 5 2 0 0 = [-2, -1] := (slotBasisPoly_2_5_2 hprim 0).2
  have hs1 : slotBasisPolyResidues 2 5 2 1 0 = [-2, 1] := (slotBasisPoly_2_5_2 hprim 1).2
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [lwePackSlotsPubFuncKSPhaseResidues, lwePackSlotsPubFuncKSResidues,
    show 2 / 2 = 1 from rfl, List.range_one, List.map_cons, List.map_nil, hs0, hs1]
  decide +kernel

end Cslib.Crypto.RLWE.TFHE
