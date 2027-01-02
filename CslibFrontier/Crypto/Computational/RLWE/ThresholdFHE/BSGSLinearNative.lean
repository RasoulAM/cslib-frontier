/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Threshold Collective-AutKey BSGS Linear Maps and Total Sums

Provides full-input uniform polynomial-time native `List ℕ` realizations, exact semantic
equivalences under zero-collapse guards, and `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses composing 1-round collective Galois
automorphism key aggregation (`ThresholdFHE.collectiveAutKey`) with baby-step / giant-step
packed diagonal linear transforms (`SlotBatching.bsgsDiag` / `bsgsDiag`) and packed
rotate-and-sum aggregations (`SlotBatching.totalSum`), followed by additive `n`-of-`n` or
`(k + 1)`-of-`n` Shamir 1-round threshold decryption (corresponding to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinear.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/TotalSums.lean`; background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [Shamir1979],
[Shoup2000Threshold]):

1. **Key-family helper (`collectiveAutKeyFamilyResidues`)**: linearly zips CRS mask vectors with
   per-party automorphism-key share tables into `kskFamilyResidues` tables via
   `collectiveAutKeyResidues` (reusing `ThresholdFHE.additivePartialsZip` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean` to zip additive secret
   shares with signed smudging noise lists).
2. **Threshold BSGS linear pipelines (`thresholdBsgsDiagCombineResidues`,
   `thresholdBsgsDiagBFVDecryptResidues`, `thresholdBsgsDiagBGVDecryptResidues`,
   `shamirBsgsDiagBFVDecryptResidues`, `shamirBsgsDiagBGVDecryptResidues`)**: assembles collective
   baby/giant rotation keys, evaluates `bsgsDiagResidues`, and runs additive or Shamir distributed
   decryption (covering generic `scale`-scaled / CKKS combination, BFV, and BGV).
3. **Threshold total-sum pipelines (`thresholdTotalSumCombineResidues`,
   `thresholdTotalSumBFVDecryptResidues`, `thresholdTotalSumBGVDecryptResidues`,
   `shamirTotalSumBFVDecryptResidues`, `shamirTotalSumBGVDecryptResidues`)**: assembles collective
   power-of-two rotation keys and the row-swap key, evaluates `totalSumResidues`, and runs additive
   or Shamir distributed decryption.

## Scope

* Reuses `ThresholdFHE.collectiveAutKeyResidues`, `KeySwitch.kskFamilyResidues`,
  `bsgsDiagResidues`, `SlotBatching.totalSumResidues`, `ThresholdFHE.partialScaledResidues`,
  `ThresholdFHE.additivePartialsZip`, `ThresholdFHE.combineResidues`,
  `ThresholdFHE.bfvDecryptResidues`, `ThresholdFHE.bgvDecryptResidues`,
  `ThresholdFHE.shamirPartialsZip`, `ThresholdFHE.shamirBfvDecryptResidues`,
  `ThresholdFHE.shamirBgvDecryptResidues`, `BFV.bfvDecryptResidues_eq_replicate_zero`,
  `BGV.bgvDecryptResidues_t_one`, `BGV.bgvDecryptResidues_zero_ct`, `subResidues_replicate_zero`,
  and `encIntPolyList`. Bundles multi-party key inputs in documented `@[ext]` structures
  (`CollectiveBsgsKeysResidues`, `CollectiveTotalSumKeysResidues`) with `enc_structure` binary
  encodings.
* **Encoding boundaries:** on `collectiveAutKeyFamilyResidues` and all six additive pipelines,
  only ring degree `d` uses unary `encUnary`; party counts `n`, step counts `n₁`, `n₂`, `m - 1`,
  moduli `q`, `t`, scale `scale`, gadget parameters `b`, `ℓ`, keys, shares, diagonals,
  ciphertexts, and smudging errors all use binary encodings (with counts derived from list
  lengths). On all four Shamir pipelines, only `d` and `n` use `encUnary` (as required by
  `ThresholdRSA.lagrangeIntList`), while `coalition` remains binary via `min i n`.
* **Semantic guards** (each retained guard is separated by a concrete `≠` witness below):
  - `collectiveAutKeyFamilyResidues_eq`: `d ≠ 0 → ℓ ≠ 0 → 1 < n → k ≠ 0 → 0 < q`.
  - `thresholdBsgsDiagCombineResidues_eq`: `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ scale ≠ 0)) → 0 < q`.
  - `thresholdBsgsDiagBFVDecryptResidues_eq`, `shamirBsgsDiagBFVDecryptResidues_eq`,
    `thresholdTotalSumBFVDecryptResidues_eq`, `shamirTotalSumBFVDecryptResidues_eq`: no modulus
    guards (Shamir variants carry `hcop : Nat.Coprime (Nat.factorial n) t` and gate coalition
    guards on `1 < t → 1 < q`, with `S.Nonempty` on `hnodup`/`hbound`).
  - `thresholdBsgsDiagBGVDecryptResidues_eq`: `t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (at
    `n₁ = 0 ∨ n₂ = 0` and `q = 0`, all shares are multiples of `t`, so both sides collapse to `0`).
  - `shamirBsgsDiagBGVDecryptResidues_eq`: `hcop`, `t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`, and
    coalition guards gated on `t ≠ 1 → 1 < q` (with `S.Nonempty` on `hnodup`/`hbound`, and unused
    when `t = 0 ∧ (n₁ = 0 ∨ n₂ = 0)`).
  - `thresholdTotalSumCombineResidues_eq`: `(m ≠ 0 ∨ n ≠ 0) → 0 < q`.
  - `thresholdTotalSumBGVDecryptResidues_eq`: `t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q`.
  - `shamirTotalSumBGVDecryptResidues_eq`: `hcop`,
    `t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q`, and coalition guards gated on `t ≠ 1 → 1 < q`
    (with `S.Nonempty` on `hnodup`/`hbound`).
* All definitions are computable. Deterministic noise bounds, CRT slot batching, smudging
  simulation, distributed key generation, and computational security reductions belong to
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinear.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/TotalSums.lean`.
* Registered under `threshold-bsgs-linear-native` in
  `CslibFrontierResults.Entries.ThresholdBSGSLinearNative`.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveBsgsKeysResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encCollectiveBsgsKeysResidues`: bundled collective baby/giant
  automorphism-key shares and binary encoding.
* `Cslib.Crypto.RLWE.ThresholdFHE.CollectiveTotalSumKeysResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encCollectiveTotalSumKeysResidues`: bundled collective rotation
  and row-swap automorphism-key shares and binary encoding.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyFamilyResidues`: native collective key-family
  assembly.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBGVDecryptResidues`: end-to-end additive and Shamir
  collective-key BSGS linear-transform pipelines.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumBGVDecryptResidues`: end-to-end additive and Shamir
  collective-key total-sum pipelines.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bsgsDiag_eq_zero_of`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bsgsDiagResidues_collective_zero`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyFamilyResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumCombineResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumBGVDecryptResidues_eq`: exact semantic equivalences
  on canonical residue lists.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_collectiveAutKeyFamilyResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdBsgsDiagCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdBsgsDiagBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBsgsDiagBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdTotalSumCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdTotalSumBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirTotalSumBGVDecryptResidues`:
  unconditional uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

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
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.Crypto.ThresholdRSA Turing.MultiTapeTM

/-! ### 1. Native Records, Key-Family Assembly, and Pipeline Definitions -/

/-- Bundled CRS masks and per-party collective automorphism-key share tables for BSGS baby and
giant steps. -/
@[ext] structure CollectiveBsgsKeysResidues where
  /-- Baby-step CRS mask vectors `a_baby j`. -/
  aBaby : List (List (List ℕ))
  /-- Per-party baby-step key-switching shares `babyShares j i`. -/
  babyShares : List (List (List (List ℕ × List ℕ)))
  /-- Giant-step CRS mask vectors `a_giant j`. -/
  aGiant : List (List (List ℕ))
  /-- Per-party giant-step key-switching shares `giantShares j i`. -/
  giantShares : List (List (List (List ℕ × List ℕ)))

/-- Binary encoding of `CollectiveBsgsKeysResidues` via `enc_structure`. -/
enc_structure encCollectiveBsgsKeysResidues : CollectiveBsgsKeysResidues where
  aBaby : (encList encPolyVecResidues),
  babyShares : (encList (encList encKeySwitchKeyResidues)),
  aGiant : (encList encPolyVecResidues),
  giantShares : (encList (encList encKeySwitchKeyResidues))

/-- Bundled CRS masks and per-party collective automorphism-key share tables for `totalSum`
(power-of-two rotations and row swap). -/
@[ext] structure CollectiveTotalSumKeysResidues where
  /-- Power-of-two rotation CRS mask vectors `a_rot r`. -/
  aRot : List (List (List ℕ))
  /-- Per-party power-of-two rotation key-switching shares `rotShares r i`. -/
  rotShares : List (List (List (List ℕ × List ℕ)))
  /-- Row-swap CRS mask vector `a_swap`. -/
  aSwap : List (List ℕ)
  /-- Per-party row-swap key-switching shares `swapShares i`. -/
  swapShares : List (List (List ℕ × List ℕ))

/-- Binary encoding of `CollectiveTotalSumKeysResidues` via `enc_structure`. -/
enc_structure encCollectiveTotalSumKeysResidues : CollectiveTotalSumKeysResidues where
  aRot : (encList encPolyVecResidues),
  rotShares : (encList (encList encKeySwitchKeyResidues)),
  aSwap : encPolyVecResidues,
  swapShares : (encList encKeySwitchKeyResidues)

/-- Linearly assembles a family of collective Galois automorphism keys by zipping each CRS mask
vector `a_j` with its per-party share table via `collectiveAutKeyResidues`. -/
@[expose] def collectiveAutKeyFamilyResidues (d q : ℕ)
    (aList : List (List (List ℕ)))
    (sharesList : List (List (List (List ℕ × List ℕ)))) :
    List (List (List ℕ × List ℕ)) :=
  (aList.zip sharesList).map fun p => collectiveAutKeyResidues d q p.1 p.2

/-- End-to-end additive `n`-of-`n` collective-key BSGS linear transform followed by `scale`-scaled
partial decryption and combination (covering CKKS / generic scaled outputs). -/
@[expose] def thresholdBsgsDiagCombineResidues (d q b ℓ : ℕ) (scale : ℤ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  combineResidues d q ctOut (additivePartialsZip d q scale ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key BSGS linear transform followed by threshold BFV
decryption. -/
@[expose] def thresholdBsgsDiagBFVDecryptResidues (d t q b ℓ : ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  bfvDecryptResidues d t q ctOut (additivePartialsZip d q 1 ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key BSGS linear transform followed by threshold BGV
decryption. -/
@[expose] def thresholdBsgsDiagBGVDecryptResidues (d t q b ℓ : ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  bgvDecryptResidues d t q ctOut (additivePartialsZip d q (t : ℤ) ctOut shares eSm)

/-- End-to-end Shamir `(k + 1)`-of-`n` collective-key BSGS linear transform followed by threshold
BFV decryption (binary `coalition` capped with `min · n`). -/
@[expose] def shamirBsgsDiagBFVDecryptResidues (d t q n b ℓ : ℕ) (coalition : List ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  shamirBfvDecryptResidues d t q n coalition ctOut (shamirPartialsZip d q n 1 ctOut shares eSm)

/-- End-to-end Shamir `(k + 1)`-of-`n` collective-key BSGS linear transform followed by threshold
BGV decryption (binary `coalition` capped with `min · n`). -/
@[expose] def shamirBsgsDiagBGVDecryptResidues (d t q n b ℓ : ℕ) (coalition : List ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  shamirBgvDecryptResidues d t q n coalition ctOut
    (shamirPartialsZip d q n (t : ℤ) ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key `totalSum` followed by `scale`-scaled partial
decryption and combination (covering CKKS / generic scaled outputs). -/
@[expose] def thresholdTotalSumCombineResidues (d q b ℓ : ℕ) (scale : ℤ)
    (ks : CollectiveTotalSumKeysResidues) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := totalSumResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aRot ks.rotShares)
    (collectiveAutKeyResidues d q ks.aSwap ks.swapShares) ct
  combineResidues d q ctOut (additivePartialsZip d q scale ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key `totalSum` followed by threshold BFV
decryption. -/
@[expose] def thresholdTotalSumBFVDecryptResidues (d t q b ℓ : ℕ)
    (ks : CollectiveTotalSumKeysResidues) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := totalSumResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aRot ks.rotShares)
    (collectiveAutKeyResidues d q ks.aSwap ks.swapShares) ct
  bfvDecryptResidues d t q ctOut (additivePartialsZip d q 1 ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key `totalSum` followed by threshold BGV
decryption. -/
@[expose] def thresholdTotalSumBGVDecryptResidues (d t q b ℓ : ℕ)
    (ks : CollectiveTotalSumKeysResidues) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := totalSumResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aRot ks.rotShares)
    (collectiveAutKeyResidues d q ks.aSwap ks.swapShares) ct
  bgvDecryptResidues d t q ctOut (additivePartialsZip d q (t : ℤ) ctOut shares eSm)

/-- End-to-end Shamir `(k + 1)`-of-`n` collective-key `totalSum` followed by threshold BFV
decryption (binary `coalition` capped with `min · n`). -/
@[expose] def shamirTotalSumBFVDecryptResidues (d t q n b ℓ : ℕ) (coalition : List ℕ)
    (ks : CollectiveTotalSumKeysResidues) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := totalSumResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aRot ks.rotShares)
    (collectiveAutKeyResidues d q ks.aSwap ks.swapShares) ct
  shamirBfvDecryptResidues d t q n coalition ctOut (shamirPartialsZip d q n 1 ctOut shares eSm)

/-- End-to-end Shamir `(k + 1)`-of-`n` collective-key `totalSum` followed by threshold BGV
decryption (binary `coalition` capped with `min · n`). -/
@[expose] def shamirTotalSumBGVDecryptResidues (d t q n b ℓ : ℕ) (coalition : List ℕ)
    (ks : CollectiveTotalSumKeysResidues) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℕ :=
  let ctOut := totalSumResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aRot ks.rotShares)
    (collectiveAutKeyResidues d q ks.aSwap ks.swapShares) ct
  shamirBgvDecryptResidues d t q n coalition ctOut
    (shamirPartialsZip d q n (t : ℤ) ctOut shares eSm)

/-! ### 2. Shared Private Helpers -/

private theorem bsgsDiagResidues_eq_zero_of {d q b ℓ : ℕ}
    {bk gk : List (List (List ℕ × List ℕ))} (h : bk = [] ∨ gk = [])
    (dp : List (List (List ℤ))) (ct : List ℕ × List ℕ) :
    bsgsDiagResidues d q b ℓ bk gk dp ct = (List.replicate d 0, List.replicate d 0) := by
  rcases h with rfl | rfl
  · simp only [bsgsDiagResidues, List.length_nil, List.range_zero, List.map_nil, List.foldl_nil,
      List.map_map]
    exact Prod.ext
      (foldl_addResidues_replicate_zero d q _ fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        simp [rotStepResidues])
      (foldl_addResidues_replicate_zero d q _ fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        simp [rotStepResidues])
  · simp [bsgsDiagResidues]

/-- `bsgsDiag` collapses to `0` whenever either baby-step or giant-step count is `0`. -/
theorem bsgsDiag_eq_zero_of {m q b ℓ n₁ n₂ : ℕ} (h : n₁ = 0 ∨ n₂ = 0)
    (bk : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ) (gk : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (dp : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bsgsDiag b ℓ n₁ n₂ bk gk dp ct = 0 := by
  rcases h with rfl | rfl <;> exact Ciphertext.ext (by simp [bsgsDiag]) (by simp [bsgsDiag])

private theorem bgvDecryptResidues_sub_zero_left (d t : ℕ) (r : List ℕ) :
    BGV.bgvDecryptResidues d t 0 (List.replicate d 0)
      (List.replicate d 0, subResidues 0 (List.replicate d 0) r) = List.replicate d 0 := by
  have hpad : padResidues d 0 (subResidues 0 (List.replicate d 0) r) = List.replicate d 0 :=
    padResidues_eq_replicate_zero d 0 _ fun v hv => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hv
      rw [List.eq_of_mem_replicate (List.of_mem_zip hab).1]
      simp
  have hz := BGV.bgvDecryptResidues_zero_ct (d := d) (t := t) (q := 0) 0
  rw [show polyResidues (0 : Negacyclic (ZMod 0) d).coeffs = List.replicate d 0 from
      polyResidues_zero, ctResidues_zero] at hz
  have heq : BGV.bgvDecryptResidues d t 0 (List.replicate d 0)
      (List.replicate d 0, subResidues 0 (List.replicate d 0) r) =
    BGV.bgvDecryptResidues d t 0 (List.replicate d 0)
      (List.replicate d 0, List.replicate d 0) := by
    simp only [BGV.bgvDecryptResidues, hpad,
      padResidues_eq_replicate_zero d 0 (List.replicate d 0) fun _ => List.eq_of_mem_replicate]
  rw [heq, hz]
  exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
    cases t <;> simp [BGV.decrypt, Ciphertext.phase, polyResidues, ZMod.val_zero]
    rfl

private theorem bgvDecrypt_castPoly_smul_zero {d t : ℕ} (p : Negacyclic ℤ d) :
    BGV.decrypt t 0 (⟨0, castPoly (q := 0) ((t : ℤ) • p)⟩ : Ciphertext d 0) = 0 := by
  ext i
  simp only [BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero, Negacyclic.coeffs_zero,
    Pi.zero_apply, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, castPoly,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  change (ZMod.valMinAbs (Int.cast ((t : ℤ) * p.coeffs i) : ZMod 0) : ZMod t) = 0
  have hv : ZMod.valMinAbs (Int.cast ((t : ℤ) * p.coeffs i) : ZMod 0) = (t : ℤ) * p.coeffs i :=
    rfl
  rw [hv,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private theorem totalSum_m0_n0_body {q b ℓ : ℕ}
    (aRot : Fin (0 - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ 0))
    (rotSh : Fin (0 - 1) → Fin 0 → KeySwitchKey (2 ^ 0) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ 0))
    (swapSh : Fin 0 → KeySwitchKey (2 ^ 0) q ℓ)
    (ct : Ciphertext (2 ^ 0) q) :
    (totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotSh r))
      (collectiveAutKey aSwap swapSh) ct).body = ct.body + ct.body := by
  simp [totalSum, rowSum, automorphKeySwitch, keySwitch, keySwitchWith, collectiveAutKey,
    Ciphertext.mapAut, galoisAutomorph_one]

private theorem totalSumResidues_m0_n0_body {b ℓ : ℕ}
    (aRot : List (List (List ℕ))) (rotSh : List (List (List (List ℕ × List ℕ))))
    (aSwap : List (List ℕ)) (ct : Ciphertext (2 ^ 0) 0) :
    (totalSumResidues (2 ^ 0) 0 b ℓ (collectiveAutKeyFamilyResidues (2 ^ 0) 0 aRot rotSh)
      (collectiveAutKeyResidues (2 ^ 0) 0 aSwap []) (ctResidues ct)).2 =
      [(ct.body.coeffs 0).val + (ct.body.coeffs 0).val] := by
  have hks : (collectiveAutKeyResidues 1 0 aSwap []).map Prod.snd =
      List.replicate aSwap.length [0] :=
    List.ext_getElem (by simp [collectiveAutKeyResidues]) fun _ _ _ => by
      simp [collectiveAutKeyResidues]
  have hgal : ∀ x : ℕ, galoisAutomorphResidues 1 0 1 [x] = [x] := fun x => by
    simp [galoisAutomorphResidues]
  have hinner : ∀ x : ℕ, negacyclicInnerResidues 1 0
      (polyDecompResidues 1 0 b (min (collectiveAutKeyResidues (2 ^ 0) 0 aSwap []).length ℓ) [x])
      ((collectiveAutKeyResidues (2 ^ 0) 0 aSwap []).map Prod.snd) = [0] := fun x => by
    change negacyclicInnerResidues 1 0 _ ((collectiveAutKeyResidues 1 0 aSwap []).map Prod.snd) = _
    rw [hks]
    simp only [negacyclicInnerResidues, List.range_one, List.map_cons, List.map_nil, Nat.mod_zero]
    exact congrArg (· :: []) (List.sum_eq_zero fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hp2 : p.2 = [0] := List.eq_of_mem_replicate (List.of_mem_zip hp).2
      rw [hp2, negacyclicMulResidues_zero_of_or 1 0 p.1 [0]
        (Or.inr fun _ h => List.mem_singleton.mp h)]
      rfl)
  change (totalSumResidues 1 0 b ℓ _ _ _).2 = _
  simp only [totalSumResidues, totalSumsCtResidues, ↓reduceIte, automorphKeySwitchResidues,
    show (1 : ℕ) ≠ 0 by decide, show (2 * 1 - 1) % (2 * 1) = 1 by decide,
    keySwitchResidues, keySwitchWithResidues, ctAddResidues,
    ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue, hgal, hinner]
  simp only [subResidues, addResidues, padResidues, List.range_one, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.zip_cons_cons, List.zip_nil_right, Nat.mod_zero,
    Int.emod_zero, Int.toNat_natCast, sub_zero, Nat.cast_zero]

/-- `bsgsDiagResidues` over collective automorphism-key families collapses to zero residue lists
whenever either baby-step or giant-step count is `0`. -/
theorem bsgsDiagResidues_collective_zero {m q b ℓ n n₁ n₂ : ℕ} (h12 : n₁ = 0 ∨ n₂ = 0)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bsgsDiagResidues (2 ^ m) q b ℓ
      (collectiveAutKeyFamilyResidues (2 ^ m) q
        (List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (babyShares j)))
      (collectiveAutKeyFamilyResidues (2 ^ m) q
        (List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (giantShares j)))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs) (ctResidues ct) =
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) :=
  bsgsDiagResidues_eq_zero_of (by
    rcases h12 with rfl | rfl
    · exact Or.inl (List.eq_nil_of_length_eq_zero (by simp [collectiveAutKeyFamilyResidues]))
    · exact Or.inr (List.eq_nil_of_length_eq_zero (by simp [collectiveAutKeyFamilyResidues]))) _ _

private theorem bgvDecryptResidues_m0_zero_mask {t : ℕ} (ht : t = 0 ∨ t = 2)
    (ct : Ciphertext (2 ^ 0) 0) :
    BGV.bgvDecryptResidues (2 ^ 0) t 0 (List.replicate (2 ^ 0) 0)
      (List.replicate (2 ^ 0) 0,
        subResidues 0 (padResidues (2 ^ 0) 0 [(ct.body.coeffs 0).val + (ct.body.coeffs 0).val])
          [0]) =
      polyResidues (BGV.decrypt t 0 ⟨0, ct.body + ct.body⟩).coeffs := by
  have hm0 : negacyclicMulResidues 1 0 [0] [0] = [0] := rfl
  have hdup : ∀ z : ℤ, (z + z).natAbs = z.natAbs + z.natAbs := fun z => by omega
  have htwo : ∀ z : ℤ, ((z + z : ℤ) : ZMod 2) = 0 := fun z => by
    rw [← two_mul, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  rcases ht with rfl | rfl
  · simp [BGV.bgvDecryptResidues, BGV.decrypt, valMinAbsResidue, subResidues, padResidues,
      polyResidues, Ciphertext.phase, List.ofFn_succ, List.ofFn_zero, hm0,
      show (ct.body.coeffs 0 + ct.body.coeffs 0).val =
        (ct.body.coeffs 0).val + (ct.body.coeffs 0).val from hdup (ct.body.coeffs 0)]
  · simp only [BGV.bgvDecryptResidues, BGV.decrypt, valMinAbsResidue, subResidues,
      padResidues, polyResidues, Ciphertext.phase, List.ofFn_succ, List.ofFn_zero,
      hm0, pow_zero, List.replicate_one, Nat.pow_zero, Fin.isValue, Nat.cast_ofNat,
      List.map_cons, List.map_nil, List.range_one, List.getD_cons_zero, Nat.mod_zero,
      mul_zero, sub_zero, List.zip_cons_cons, List.zip_nil_right, Nat.cast_zero,
      Int.emod_zero, Int.toNat_natCast, ↓reduceIte, OfNat.ofNat_ne_zero,
      List.cons.injEq, and_true]
    have hr : (castPoly (q := 2) (centerLiftPoly (ct.body + ct.body))).coeffs
        (Fin.cast (Nat.pow_zero 2).symm 0) = 0 := by
      change (Int.cast (ct.body.coeffs 0 + ct.body.coeffs 0) : ZMod 2) = 0
      exact htwo (ct.body.coeffs 0)
    rw [hr, ZMod.val_zero]
    omega

private theorem shamirCombine_zero_q0 {m t n n₁ n₂ ℓ b : ℕ} {S : Finset (Fin n)}
    (h12 : n₁ = 0 ∨ n₂ = 0)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod 0) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) 0 ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod 0) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) 0 ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) 0)
    (shares : Fin n → Negacyclic (ZMod 0) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    shamirCombine S ctOut (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (eSm i)) =
      castPoly (q := 0)
        ((t : ℤ) • (-∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • eSm i)) := by
  intro ctOut
  have hctA : ctOut = 0 := bsgsDiag_eq_zero_of h12 _ _ _ _
  simp only [shamirCombine, combine, hctA, shamirPartial, partialScaled,
    Ciphertext.mask_zero, Ciphertext.body_zero, smul_zero, zero_sub, zero_mul, zero_add,
    map_neg, map_sum, map_mul, Finset.mul_sum, zsmul_eq_mul, Int.cast_natCast, mul_neg]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_smul_comm]
  congr 1
  change (Protocols.ThresholdRSA.lagrangeInt n S x) •
      mapPoly (Int.castRingHom (ZMod 0)) (eSm x) =
    mapPoly (Int.castRingHom (ZMod 0)) (Protocols.ThresholdRSA.lagrangeInt n S x) *
      mapPoly (Int.castRingHom (ZMod 0)) (eSm x)
  rw [← map_zsmul, zsmul_eq_mul, map_mul]

/-! ### 3. Exact Semantic Equivalences -/

/-- `collectiveAutKeyFamilyResidues` agrees with `kskFamilyResidues` of pointwise
`collectiveAutKey` whenever `d ≠ 0 → ℓ ≠ 0 → 1 < n → k ≠ 0 → 0 < q`. -/
theorem collectiveAutKeyFamilyResidues_eq {d q ℓ n k : ℕ}
    (hq : d ≠ 0 → ℓ ≠ 0 → 1 < n → k ≠ 0 → 0 < q)
    (a : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (shares : Fin k → Fin n → KeySwitchKey d q ℓ) :
    collectiveAutKeyFamilyResidues d q
        (List.ofFn fun j => List.ofFn fun r => polyResidues (a j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (shares j)) =
      kskFamilyResidues fun j => collectiveAutKey (a j) (shares j) := by
  dsimp only [collectiveAutKeyFamilyResidues]
  refine List.ext_getElem (by simp [kskFamilyResidues]) fun j hj _ => ?_
  have hjk : j < k := by simpa [kskFamilyResidues] using hj
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, kskFamilyResidues]
  exact collectiveAutKeyResidues_eq
    (fun hd hℓ hn => hq hd hℓ hn (by omega)) (a ⟨j, hjk⟩) (shares ⟨j, hjk⟩)

private theorem bsgsDiagResidues_collective_eq {m q b ℓ n n₁ n₂ : ℕ} (hq : 0 < q)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bsgsDiagResidues (2 ^ m) q b ℓ
      (collectiveAutKeyFamilyResidues (2 ^ m) q
        (List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (babyShares j)))
      (collectiveAutKeyFamilyResidues (2 ^ m) q
        (List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (giantShares j)))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs) (ctResidues ct) =
      ctResidues (bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
        (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct) := by
  rw [collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hq),
    collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hq),
    bsgsDiagResidues_eq b (fun _ _ => hq)]

private theorem totalSumResidues_collective_eq {m q b ℓ n : ℕ} (hq : 0 < q)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    totalSumResidues (2 ^ m) q b ℓ
      (collectiveAutKeyFamilyResidues (2 ^ m) q
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rotShares r)))
      (collectiveAutKeyResidues (2 ^ m) q
        (List.ofFn fun j => polyResidues (aSwap j).coeffs) (kskFamilyResidues swapShares))
      (ctResidues ct) =
      ctResidues (totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
        (collectiveAutKey aSwap swapShares) ct) := by
  rw [collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hq),
    collectiveAutKeyResidues_eq (fun _ _ _ => hq),
    totalSumResidues_eq b hq]

private theorem pos_of_not_m0_n0_t02 {m n q t : ℕ} (ht1 : t ≠ 1)
    (hq : m ≠ 0 ∨ n ≠ 0 ∨ 2 < t → 0 < q)
    (h0 : ¬ (m = 0 ∧ n = 0 ∧ q = 0 ∧ (t = 0 ∨ t = 2))) : 0 < q := by
  by_cases hc : m ≠ 0 ∨ n ≠ 0 ∨ 2 < t
  · exact hq hc
  · push Not at hc
    exact Nat.pos_of_ne_zero fun hqz => h0 ⟨hc.1, hc.2.1, hqz, by omega⟩

private theorem thresholdBFVDecrypt_of_ct_eq {m t q n : ℕ}
    (ctR : List ℕ × List ℕ) (ctOut : Ciphertext (2 ^ m) q)
    (hct : 0 < q → ctR = ctResidues ctOut)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    bfvDecryptResidues (2 ^ m) t q ctR
        (additivePartialsZip (2 ^ m) q 1 ctR
          (List.ofFn fun i => polyResidues (shares i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)) =
      polyResidues (bfvDecrypt t Finset.univ ctOut
        (fun i => bfvPartial ctOut (shares i) (eSm i))).coeffs := by
  dsimp only [bfvDecryptResidues, bfvDecrypt]
  by_cases hqt : q ≤ 1 ∨ t ≤ 1
  · rw [BFV.bfvDecryptResidues_eq_replicate_zero hqt, BFV.decrypt_eq_zero_of_le_one hqt,
      Negacyclic.coeffs_zero, polyResidues_zero]
  · push Not at hqt
    have hpos : 0 < q := by omega
    rw [hct hpos, additivePartialsZip_eq 1 (fun _ _ _ => hpos) ctOut shares eSm]
    simpa only [bfvPartial, partialScaled, one_smul, bfvDecryptResidues, bfvDecrypt] using
      bfvDecryptResidues_eq (t := t) ctOut (fun i => partialScaled 1 ctOut (shares i) (eSm i))

private theorem shamirBFVDecrypt_of_ct_eq {m t q n : ℕ}
    {coalition : List ℕ} {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ctR : List ℕ × List ℕ) (ctOut : Ciphertext (2 ^ m) q)
    (hct : 0 < q → ctR = ctResidues ctOut)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    shamirBfvDecryptResidues (2 ^ m) t q n coalition ctR
        (shamirPartialsZip (2 ^ m) q n 1 ctR
          (List.ofFn fun i => polyResidues (shares i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)) =
      polyResidues (shamirBfvDecrypt t hcop S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i))).coeffs := by
  dsimp only [shamirBfvDecryptResidues, shamirBfvDecrypt]
  by_cases hqt : q ≤ 1 ∨ t ≤ 1
  · rw [BFV.bfvDecryptResidues_eq_replicate_zero hqt, BFV.decrypt_eq_zero_of_le_one hqt,
      smul_zero, Negacyclic.coeffs_zero, polyResidues_zero]
    exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
  · push Not at hqt
    have hpos : 0 < q := by omega
    rw [hct hpos, shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ctOut shares eSm]
    exact shamirBfvDecryptResidues_eq hcop (fun _ => hnodup) (fun _ => hbound) (fun _ => hS)
      ctOut (fun i => shamirPartial n 1 ctOut (shares i) (eSm i))

/-- `thresholdBsgsDiagCombineResidues` agrees with `combine Finset.univ` over collective-key
`bsgsDiag` and `partialScaled` whenever `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ scale ≠ 0)) → 0 < q`. -/
theorem thresholdBsgsDiagCombineResidues_eq {m q n n₁ n₂ ℓ : ℕ} (b : ℕ) (scale : ℤ)
    (hq : ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ scale ≠ 0)) → 0 < q)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    thresholdBsgsDiagCombineResidues (2 ^ m) q b ℓ scale ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (combine Finset.univ ctOut
        (fun i => partialScaled scale ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [thresholdBsgsDiagCombineResidues, ks]
  by_cases h12 : n₁ = 0 ∨ n₂ = 0
  · have hctR := bsgsDiagResidues_collective_zero (b := b) h12 aBaby babyShares aGiant
      giantShares diagPt ct
    have hctA : ctOut = 0 := bsgsDiag_eq_zero_of h12 _ _ _ _
    rw [hctR, show (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) = ctResidues ctOut by
        rw [hctA]
        exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm]
    by_cases hns : n = 0 ∨ scale = 0
    · rcases hns with rfl | rfl
      · simpa [additivePartialsZip] using combineResidues_eq (fun _ h => absurd rfl h) ctOut
          (fun i => partialScaled scale ctOut (shares i) (eSm i))
      · have hp0 : additivePartialsZip (2 ^ m) q 0 (ctResidues ctOut)
            (List.ofFn fun i => polyResidues (shares i).coeffs)
            (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
            List.replicate n (List.replicate (2 ^ m) 0) :=
          List.ext_getElem (by simp [additivePartialsZip]) fun i hi _ => by
            have hin : i < n := by simpa [additivePartialsZip] using hi
            simp only [additivePartialsZip, List.length_ofFn, Nat.sub_self, List.replicate_zero,
              List.append_nil, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
              List.getElem_replicate, partialScaledResidues, hctA, ctResidues,
              show (0 : Ciphertext (2 ^ m) q).mask = 0 from rfl, Negacyclic.coeffs_zero,
              polyResidues_zero]
            have hpd := padResidues_eq_replicate_zero (2 ^ m) q (List.replicate (2 ^ m) 0)
              fun _ => List.eq_of_mem_replicate
            simp only [hpd, negacyclicMulResidues_zero_of_or (2 ^ m) q _ _
              (Or.inl fun _ => List.eq_of_mem_replicate)]
            exact List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]
        have hcomb0 : combine Finset.univ ctOut (fun i => partialScaled 0 ctOut (shares i) (eSm i))
            = 0 := by
          simp [combine, hctA, partialScaled]
        rw [hp0, hcomb0, hctA, ctResidues,
          show (0 : Ciphertext (2 ^ m) q).body = 0 from rfl, Negacyclic.coeffs_zero,
          polyResidues_zero, combineResidues,
          padResidues_eq_replicate_zero _ _ _ fun _ => List.eq_of_mem_replicate,
          foldl_addResidues_replicate_zero _ _ _ fun _ => List.eq_of_mem_replicate]
        exact subResidues_replicate_zero (2 ^ m) q
    · obtain ⟨hn0, hs0⟩ := not_or.mp hns
      have hpos : 0 < q := hq (Or.inr ⟨hn0, hs0⟩)
      rw [additivePartialsZip_eq scale (fun _ _ _ => hpos) ctOut shares eSm,
        combineResidues_eq (fun _ _ => hpos)]
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h12
    have hpos : 0 < q := hq (Or.inl ⟨hn₁, hn₂⟩)
    rw [bsgsDiagResidues_collective_eq hpos,
      additivePartialsZip_eq scale (fun _ _ _ => hpos) ctOut shares eSm,
      combineResidues_eq (fun _ _ => hpos)]

/-- Unconditional agreement between `thresholdBsgsDiagBFVDecryptResidues` and `bfvDecrypt` over
collective-key `bsgsDiag` and `bfvPartial` (including `q ∈ {0, 1}`, `t ∈ {0, 1}`, `n = 0`, and
`n₁ = 0 ∨ n₂ = 0`). -/
theorem thresholdBsgsDiagBFVDecryptResidues_eq {m t q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    thresholdBsgsDiagBFVDecryptResidues (2 ^ m) t q b ℓ ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bfvDecrypt t Finset.univ ctOut
        (fun i => bfvPartial ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  exact thresholdBFVDecrypt_of_ct_eq _ ctOut
    (fun hpos => bsgsDiagResidues_collective_eq hpos aBaby babyShares aGiant giantShares diagPt ct)
    shares eSm

/-- `thresholdBsgsDiagBGVDecryptResidues` agrees with `bgvDecrypt` over collective-key `bsgsDiag`
and `bgvPartial t` whenever `t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (at `n₁ = 0 ∨ n₂ = 0` and `q = 0`,
all partial shares are multiples of `t` and both sides collapse to `0`). -/
theorem thresholdBsgsDiagBGVDecryptResidues_eq {m t q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    (hq : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    thresholdBsgsDiagBGVDecryptResidues (2 ^ m) t q b ℓ ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bgvDecrypt t Finset.univ ctOut
        (fun i => bgvPartial t ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [thresholdBsgsDiagBGVDecryptResidues, bgvDecryptResidues, bgvDecrypt, ks]
  by_cases ht1 : t = 1
  · subst ht1
    rw [BGV.bgvDecryptResidues_t_one, show BGV.decrypt 1 0 _ = 0 by
      ext i
      exact Subsingleton.elim _ _, Negacyclic.coeffs_zero, polyResidues_zero]
  · by_cases h0 : (n₁ = 0 ∨ n₂ = 0) ∧ q = 0
    · rcases h0 with ⟨h12, rfl⟩
      have hctR := bsgsDiagResidues_collective_zero (b := b) h12 aBaby babyShares aGiant
        giantShares diagPt ct
      have hctA : ctOut = 0 := bsgsDiag_eq_zero_of h12 _ _ _ _
      have hcombA : combine Finset.univ ctOut (fun i => bgvPartial t ctOut (shares i) (eSm i)) =
          castPoly (q := 0) ((t : ℤ) • (-∑ i : Fin n, eSm i)) := by
        simp [combine, hctA, bgvPartial, map_neg, map_sum, Finset.smul_sum]
      rw [hctR, hcombA, bgvDecrypt_castPoly_smul_zero, Negacyclic.coeffs_zero,
        polyResidues_zero]
      dsimp only [combineResidues]
      rw [padResidues_eq_replicate_zero (2 ^ m) 0 _ fun _ => List.eq_of_mem_replicate]
      exact bgvDecryptResidues_sub_zero_left (2 ^ m) t _
    · have hpos : 0 < q := by
        by_cases h12 : n₁ = 0 ∨ n₂ = 0
        · exact Nat.pos_of_ne_zero fun hqz => h0 ⟨h12, hqz⟩
        · obtain ⟨hn₁, hn₂⟩ := not_or.mp h12
          exact hq ht1 hn₁ hn₂
      rw [bsgsDiagResidues_collective_eq hpos,
        additivePartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut shares eSm]
      simpa only [bgvPartial, partialScaled, bgvDecryptResidues, bgvDecrypt] using
        bgvDecryptResidues_eq (t := t) (fun _ _ _ => hpos) ctOut
          (fun i => partialScaled (t : ℤ) ctOut (shares i) (eSm i))

/-- No-modulus-guard agreement between `shamirBsgsDiagBFVDecryptResidues` and `shamirBfvDecrypt`
over collective-key `bsgsDiag` and `shamirPartial n 1`, with coalition hypotheses gated on
`1 < t → 1 < q`. -/
theorem shamirBsgsDiagBFVDecryptResidues_eq {m t q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    shamirBsgsDiagBFVDecryptResidues (2 ^ m) t q n b ℓ coalition ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  exact shamirBFVDecrypt_of_ct_eq hcop hnodup hbound hS _ ctOut
    (fun hpos => bsgsDiagResidues_collective_eq hpos aBaby babyShares aGiant giantShares diagPt ct)
    shares eSm

/-- `shamirBsgsDiagBGVDecryptResidues` agrees with `shamirBgvDecrypt` over collective-key `bsgsDiag`
and `shamirPartial n t` whenever `t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`, with coalition guards gated on
`t ≠ 1 → 1 < q` (at `n₁ = 0 ∨ n₂ = 0` and `q = 0`, all shares are multiples of `t` and both sides
collapse to `0`). -/
theorem shamirBsgsDiagBGVDecryptResidues_eq {m t q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (hnodup : t ≠ 1 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : t ≠ 1 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : t ≠ 1 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aBaby j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aGiant j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aBaby j) (babyShares j))
      (fun j => collectiveAutKey (aGiant j) (giantShares j)) diagPt ct
    shamirBsgsDiagBGVDecryptResidues (2 ^ m) t q n b ℓ coalition ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ctOut
        (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [shamirBsgsDiagBGVDecryptResidues, shamirBgvDecryptResidues, shamirBgvDecrypt, ks]
  by_cases ht1 : t = 1
  · subst ht1
    rw [BGV.bgvDecryptResidues_t_one, show BGV.decrypt 1 0 _ = 0 by
      ext i
      exact Subsingleton.elim _ _, smul_zero, Negacyclic.coeffs_zero, polyResidues_zero]
    exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
  · by_cases hq0 : q = 0
    · by_cases h12 : n₁ = 0 ∨ n₂ = 0
      · subst hq0
        have hctR := bsgsDiagResidues_collective_zero (b := b) h12 aBaby babyShares aGiant
          giantShares diagPt ct
        have hcombA := shamirCombine_zero_q0 (S := S) (t := t) (b := b) h12 aBaby babyShares
          aGiant giantShares diagPt ct shares eSm
        dsimp only [shamirCombineResidues, combineResidues]
        have hsc0 : padResidues (2 ^ m) 0
            (scaleResidues 0 (Nat.factorial n ^ 2 % 0)
              (padResidues (2 ^ m) 0 (List.replicate (2 ^ m) 0))) =
            List.replicate (2 ^ m) 0 :=
          padResidues_eq_replicate_zero (2 ^ m) 0 _ fun x hx => by
            dsimp only [scaleResidues] at hx
            obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx
            rw [padResidues_eq_replicate_zero (2 ^ m) 0 _ fun _ => List.eq_of_mem_replicate] at hy
            rw [List.eq_of_mem_replicate hy, mul_zero, Nat.zero_mod]
        rw [hctR, hcombA, bgvDecrypt_castPoly_smul_zero, smul_zero, Negacyclic.coeffs_zero,
          polyResidues_zero, hsc0, bgvDecryptResidues_sub_zero_left (2 ^ m) t _]
        exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
      · obtain ⟨hn₁, hn₂⟩ := not_or.mp h12
        exact absurd hq0 (hq ht1 hn₁ hn₂).ne'
    · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
      rw [bsgsDiagResidues_collective_eq hpos,
        shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut shares eSm]
      exact shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
        (fun _ _ hgt1 hne => hnodup ht1 hgt1 hne)
        (fun _ _ hgt1 hne => hbound ht1 hgt1 hne)
        (fun _ _ hq1 => hS ht1 (by omega)) ctOut
        (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (eSm i))

/-- `thresholdTotalSumCombineResidues` agrees with `combine Finset.univ` over collective-key
`totalSum` and `partialScaled` whenever `(m ≠ 0 ∨ n ≠ 0) → 0 < q`. -/
theorem thresholdTotalSumCombineResidues_eq {m q n ℓ : ℕ} (b : ℕ) (scale : ℤ)
    (hq : (m ≠ 0 ∨ n ≠ 0) → 0 < q)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveTotalSumKeysResidues :=
      ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs,
       List.ofFn fun r => kskFamilyResidues (rotShares r),
       List.ofFn fun j => polyResidues (aSwap j).coeffs,
       kskFamilyResidues swapShares⟩
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
      (collectiveAutKey aSwap swapShares) ct
    thresholdTotalSumCombineResidues (2 ^ m) q b ℓ scale ks (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (combine Finset.univ ctOut
        (fun i => partialScaled scale ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [thresholdTotalSumCombineResidues, ks]
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    by_cases hq0 : q = 0
    · subst hq0
      dsimp only [combineResidues, additivePartialsZip]
      simp only [kskFamilyResidues, List.ofFn_zero]
      rw [totalSumResidues_m0_n0_body,
        show combine Finset.univ ctOut _ = ctOut.body by simp [combine],
        totalSum_m0_n0_body]
      simp [subResidues, padResidues, polyResidues, List.ofFn_succ, List.ofFn_zero,
        show (ct.body.coeffs 0 + ct.body.coeffs 0).val =
          (ct.body.coeffs 0).val + (ct.body.coeffs 0).val from
          (fun z : ℤ => by omega : ∀ z : ℤ, (z + z).natAbs = z.natAbs + z.natAbs)
            (ct.body.coeffs 0)]
    · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
      rw [totalSumResidues_collective_eq hpos,
        additivePartialsZip_eq scale (fun _ _ _ => hpos) ctOut shares eSm,
        combineResidues_eq (fun _ _ => hpos)]
  · have hpos : 0 < q := hq (not_and_or.mp hmn)
    rw [totalSumResidues_collective_eq hpos,
      additivePartialsZip_eq scale (fun _ _ _ => hpos) ctOut shares eSm,
      combineResidues_eq (fun _ _ => hpos)]

/-- Unconditional agreement between `thresholdTotalSumBFVDecryptResidues` and `bfvDecrypt` over
collective-key `totalSum` and `bfvPartial` (including `q ∈ {0, 1}`, `t ∈ {0, 1}`, `m = 0`, and
`n = 0`). -/
theorem thresholdTotalSumBFVDecryptResidues_eq {m t q n ℓ : ℕ} (b : ℕ)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveTotalSumKeysResidues :=
      ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs,
       List.ofFn fun r => kskFamilyResidues (rotShares r),
       List.ofFn fun j => polyResidues (aSwap j).coeffs,
       kskFamilyResidues swapShares⟩
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
      (collectiveAutKey aSwap swapShares) ct
    thresholdTotalSumBFVDecryptResidues (2 ^ m) t q b ℓ ks (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bfvDecrypt t Finset.univ ctOut
        (fun i => bfvPartial ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  exact thresholdBFVDecrypt_of_ct_eq _ ctOut
    (fun hpos => totalSumResidues_collective_eq hpos aRot rotShares aSwap swapShares ct)
    shares eSm

/-- `thresholdTotalSumBGVDecryptResidues` agrees with `bgvDecrypt` over collective-key `totalSum`
and `bgvPartial t` whenever `t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q`. -/
theorem thresholdTotalSumBGVDecryptResidues_eq {m t q n ℓ : ℕ} (b : ℕ)
    (hq : t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveTotalSumKeysResidues :=
      ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs,
       List.ofFn fun r => kskFamilyResidues (rotShares r),
       List.ofFn fun j => polyResidues (aSwap j).coeffs,
       kskFamilyResidues swapShares⟩
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
      (collectiveAutKey aSwap swapShares) ct
    thresholdTotalSumBGVDecryptResidues (2 ^ m) t q b ℓ ks (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (bgvDecrypt t Finset.univ ctOut
        (fun i => bgvPartial t ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [thresholdTotalSumBGVDecryptResidues, bgvDecryptResidues, bgvDecrypt, ks]
  by_cases ht1 : t = 1
  · subst ht1
    rw [BGV.bgvDecryptResidues_t_one, show BGV.decrypt 1 0 _ = 0 by
      ext i
      exact Subsingleton.elim _ _, Negacyclic.coeffs_zero, polyResidues_zero]
  · by_cases h0 : m = 0 ∧ n = 0 ∧ q = 0 ∧ (t = 0 ∨ t = 2)
    · rcases h0 with ⟨rfl, rfl, rfl, ht02⟩
      have hbodyA := totalSum_m0_n0_body (b := b) (ℓ := ℓ) aRot rotShares aSwap swapShares ct
      dsimp only [combineResidues, additivePartialsZip]
      simp only [kskFamilyResidues, List.ofFn_zero]
      rw [totalSumResidues_m0_n0_body,
        show combine Finset.univ ctOut _ = ctOut.body by simp [combine], hbodyA]
      rw [show List.foldl (addResidues 0) (List.replicate (2 ^ 0) 0)
          (List.map _ ([].zip ([] ++ List.replicate ([].length - [].length) []))) = [0] from rfl]
      exact bgvDecryptResidues_m0_zero_mask ht02 ct
    · have hpos : 0 < q := pos_of_not_m0_n0_t02 ht1 (hq ht1) h0
      rw [totalSumResidues_collective_eq hpos,
        additivePartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut shares eSm]
      simpa only [bgvPartial, partialScaled, bgvDecryptResidues, bgvDecrypt] using
        bgvDecryptResidues_eq (t := t) (fun _ _ _ => hpos) ctOut
          (fun i => partialScaled (t : ℤ) ctOut (shares i) (eSm i))

/-- No-modulus-guard agreement between `shamirTotalSumBFVDecryptResidues` and `shamirBfvDecrypt`
over collective-key `totalSum` and `shamirPartial n 1`, with coalition hypotheses gated on
`1 < t → 1 < q`. -/
theorem shamirTotalSumBFVDecryptResidues_eq {m t q n ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveTotalSumKeysResidues :=
      ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs,
       List.ofFn fun r => kskFamilyResidues (rotShares r),
       List.ofFn fun j => polyResidues (aSwap j).coeffs,
       kskFamilyResidues swapShares⟩
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
      (collectiveAutKey aSwap swapShares) ct
    shamirTotalSumBFVDecryptResidues (2 ^ m) t q n b ℓ coalition ks (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  exact shamirBFVDecrypt_of_ct_eq hcop hnodup hbound hS _ ctOut
    (fun hpos => totalSumResidues_collective_eq hpos aRot rotShares aSwap swapShares ct)
    shares eSm

/-- `shamirTotalSumBGVDecryptResidues` agrees with `shamirBgvDecrypt` over collective-key
`totalSum` and `shamirPartial n t` whenever `t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q`, with
coalition guards gated on `t ≠ 1 → 1 < q`. -/
theorem shamirTotalSumBGVDecryptResidues_eq {m t q n ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q)
    (hnodup : t ≠ 1 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : t ≠ 1 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : t ≠ 1 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (aSwap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ks : CollectiveTotalSumKeysResidues :=
      ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs,
       List.ofFn fun r => kskFamilyResidues (rotShares r),
       List.ofFn fun j => polyResidues (aSwap j).coeffs,
       kskFamilyResidues swapShares⟩
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r))
      (collectiveAutKey aSwap swapShares) ct
    shamirTotalSumBGVDecryptResidues (2 ^ m) t q n b ℓ coalition ks (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ctOut
        (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (eSm i))).coeffs := by
  intro ks ctOut
  dsimp only [shamirTotalSumBGVDecryptResidues, shamirBgvDecryptResidues, shamirBgvDecrypt, ks]
  by_cases ht1 : t = 1
  · subst ht1
    rw [BGV.bgvDecryptResidues_t_one, show BGV.decrypt 1 0 _ = 0 by
      ext i
      exact Subsingleton.elim _ _, smul_zero, Negacyclic.coeffs_zero, polyResidues_zero]
    exact List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
  · by_cases h0 : m = 0 ∧ n = 0 ∧ q = 0 ∧ (t = 0 ∨ t = 2)
    · rcases h0 with ⟨rfl, rfl, rfl, ht02⟩
      have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
      have hlag0 : lagrangeSumResidues (2 ^ 0) 0 0 coalition [] = [0] := by
        have hfold0 : ∀ cs : List ℕ, (cs.map fun _ => [0]).foldl (addResidues 0) [0] = [0] :=
          fun cs => List.recOn cs rfl fun _ _ ih => ih
        simpa only [lagrangeSumResidues, List.getD_nil, padResidues, Nat.pow_zero, List.range_one,
          List.map_cons, List.map_nil, Nat.mod_zero, scaleResidues, mul_zero, List.replicate_one]
          using hfold0 coalition
      have hinv : (if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial 0 ^ 2 % t) t) = 1 := by
        rcases ht02 with rfl | rfl
        · rfl
        · rw [ite_eq_right (by decide), Nat.factorial_zero, one_pow, Nat.mod_succ,
            BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide), Nat.cast_one, inv_one]
          rfl
      have hsc1 : ∀ p : Negacyclic (ZMod t) (2 ^ 0),
          scaleResidues t 1 (polyResidues p.coeffs) = polyResidues p.coeffs := fun p =>
        List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by
          rcases ht02 with rfl | rfl
          · simp [scaleResidues, polyResidues]
          · simp [scaleResidues, polyResidues, Nat.mod_eq_of_lt (p.coeffs _).val_lt]
      have hunit1 : ∀ h : (1 : ℕ).Coprime t, (↑(ZMod.unitOfCoprime 1 h)⁻¹ : ZMod t) = 1 :=
        fun h => by
          have hu : ZMod.unitOfCoprime 1 h = (1 : (ZMod t)ˣ) :=
            Units.ext (by simp [ZMod.unitOfCoprime])
          simp [hu]
      dsimp only [shamirCombineResidues, shamirPartialsZip]
      simp only [kskFamilyResidues, List.ofFn_zero, List.zip_nil_left, List.map_nil]
      rw [hlag0, totalSumResidues_m0_n0_body, hSe,
        show shamirCombine ∅ ctOut _ = ctOut.body by simp [shamirCombine, combine],
        totalSum_m0_n0_body (b := b) (ℓ := ℓ) aRot rotShares aSwap swapShares ct, hinv]
      simp only [Nat.factorial_zero, one_pow, Nat.mod_zero, hunit1, one_smul]
      rw [show combineResidues (2 ^ 0) 0 ([], scaleResidues 0 1 (padResidues (2 ^ 0) 0
            [(ct.body.coeffs 0).val + (ct.body.coeffs 0).val])) [[0]] =
          subResidues 0 (padResidues (2 ^ 0) 0 [(ct.body.coeffs 0).val + (ct.body.coeffs 0).val])
            [0] by simp [combineResidues, scaleResidues, padResidues, addResidues],
        bgvDecryptResidues_m0_zero_mask ht02 ct]
      exact hsc1 _
    · have hpos : 0 < q := pos_of_not_m0_n0_t02 ht1 (hq ht1) h0
      rw [totalSumResidues_collective_eq hpos,
        shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ctOut shares eSm]
      exact shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
        (fun _ _ hgt1 hne => hnodup ht1 hgt1 hne)
        (fun _ _ hgt1 hne => hbound ht1 hgt1 hne)
        (fun _ _ hq1 => hS ht1 (by omega)) ctOut
        (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (eSm i))

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

/-- `collectiveAutKeyFamilyResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `aList`, and `sharesList`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveAutKeyFamilyResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {aList : α → List (List (List ℕ))}
    {sharesList : α → List (List (List (List ℕ × List ℕ)))}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aList enc (encList encPolyVecResidues))
    (hsh : ComputableInPolyTime sharesList enc (encList (encList encKeySwitchKeyResidues))) :
    ComputableInPolyTime
      (fun x => collectiveAutKeyFamilyResidues (d x) (q x) (aList x) (sharesList x))
      enc (encList encKeySwitchKeyResidues) := by
  unfold collectiveAutKeyFamilyResidues
  realize_ppt

/-- `thresholdBsgsDiagCombineResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b`, `ℓ`, `scale`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdBsgsDiagCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {scale : α → ℤ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdBsgsDiagCombineResidues (d x) (q x) (b x) (ℓ x) (scale x) (ks x)
        (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdBsgsDiagCombineResidues
  realize_ppt

/-- `thresholdBsgsDiagBFVDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `q`, `b`, `ℓ`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdBsgsDiagBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdBsgsDiagBFVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (ks x)
        (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdBsgsDiagBFVDecryptResidues
  realize_ppt

/-- `thresholdBsgsDiagBGVDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `q`, `b`, `ℓ`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdBsgsDiagBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdBsgsDiagBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (ks x)
        (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdBsgsDiagBGVDecryptResidues
  realize_ppt

/-- `shamirBsgsDiagBFVDecryptResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t`, `q`, `b`, `ℓ`, `coalition`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBsgsDiagBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n b ℓ : α → ℕ} {coalition : α → List ℕ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBsgsDiagBFVDecryptResidues (d x) (t x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (ks x) (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold shamirBsgsDiagBFVDecryptResidues
  realize_ppt

/-- `shamirBsgsDiagBGVDecryptResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t`, `q`, `b`, `ℓ`, `coalition`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBsgsDiagBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n b ℓ : α → ℕ} {coalition : α → List ℕ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBsgsDiagBGVDecryptResidues (d x) (t x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (ks x) (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold shamirBsgsDiagBGVDecryptResidues
  realize_ppt

/-- `thresholdTotalSumCombineResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b`, `ℓ`, `scale`, `ks`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdTotalSumCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {scale : α → ℤ} {ks : α → CollectiveTotalSumKeysResidues}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hks : ComputableInPolyTime ks enc encCollectiveTotalSumKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdTotalSumCombineResidues (d x) (q x) (b x) (ℓ x) (scale x) (ks x)
        (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdTotalSumCombineResidues
  realize_ppt

/-- `thresholdTotalSumBFVDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `q`, `b`, `ℓ`, `ks`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdTotalSumBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {ks : α → CollectiveTotalSumKeysResidues}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hks : ComputableInPolyTime ks enc encCollectiveTotalSumKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdTotalSumBFVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (ks x)
        (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdTotalSumBFVDecryptResidues
  realize_ppt

/-- `thresholdTotalSumBGVDecryptResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `q`, `b`, `ℓ`, `ks`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdTotalSumBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {ks : α → CollectiveTotalSumKeysResidues}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hks : ComputableInPolyTime ks enc encCollectiveTotalSumKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdTotalSumBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (ks x)
        (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold thresholdTotalSumBGVDecryptResidues
  realize_ppt

/-- `shamirTotalSumBFVDecryptResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t`, `q`, `b`, `ℓ`, `coalition`, `ks`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirTotalSumBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n b ℓ : α → ℕ} {coalition : α → List ℕ} {ks : α → CollectiveTotalSumKeysResidues}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hks : ComputableInPolyTime ks enc encCollectiveTotalSumKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirTotalSumBFVDecryptResidues (d x) (t x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (ks x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold shamirTotalSumBFVDecryptResidues
  realize_ppt

/-- `shamirTotalSumBGVDecryptResidues` is computable in uniform polynomial time with unary `d, n`
and binary `t`, `q`, `b`, `ℓ`, `coalition`, `ks`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirTotalSumBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n b ℓ : α → ℕ} {coalition : α → List ℕ} {ks : α → CollectiveTotalSumKeysResidues}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hks : ComputableInPolyTime ks enc encCollectiveTotalSumKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirTotalSumBGVDecryptResidues (d x) (t x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (ks x) (ct x) (shares x) (eSm x))
      enc (encList encNat) := by
  unfold shamirTotalSumBGVDecryptResidues
  realize_ppt

/-! ### 5. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def mkKsk2 (a₀ a₁ b₀ b₁ : List ℕ) : KeySwitchKey (2 ^ 2) 37 2 :=
  ⟨fun r => match r with
    | ⟨0, _⟩ => ⟨⟨fun i => (a₀.getD i.val 0 : ZMod 37)⟩, ⟨fun i => (b₀.getD i.val 0 : ZMod 37)⟩⟩
    | ⟨1, _⟩ => ⟨⟨fun i => (a₁.getD i.val 0 : ZMod 37)⟩, ⟨fun i => (b₁.getD i.val 0 : ZMod 37)⟩⟩⟩

private def mkPoly4Z (v : List ℤ) : Negacyclic ℤ (2 ^ 2) := ⟨fun i => v.getD i.val 0⟩
private def mkPoly4Q (v : List ℕ) : Negacyclic (ZMod 37) (2 ^ 2) :=
  ⟨fun i => (v.getD i.val 0 : ZMod 37)⟩
private def mkCt4Q (u v : List ℕ) : Ciphertext (2 ^ 2) 37 := ⟨mkPoly4Q u, mkPoly4Q v⟩

private def wABaby : Fin 2 → Fin 2 → Negacyclic (ZMod 37) (2 ^ 2)
  | ⟨0, _⟩, ⟨0, _⟩ => mkPoly4Q [1, 2, 0, 1]
  | ⟨0, _⟩, ⟨1, _⟩ => mkPoly4Q [3, 0, 1, 2]
  | ⟨1, _⟩, ⟨0, _⟩ => mkPoly4Q [2, 1, 3, 0]
  | ⟨1, _⟩, ⟨1, _⟩ => mkPoly4Q [0, 3, 2, 1]

private def wAGiant : Fin 2 → Fin 2 → Negacyclic (ZMod 37) (2 ^ 2)
  | ⟨0, _⟩, ⟨0, _⟩ => mkPoly4Q [2, 0, 1, 3]
  | ⟨0, _⟩, ⟨1, _⟩ => mkPoly4Q [1, 3, 0, 2]
  | ⟨1, _⟩, ⟨0, _⟩ => mkPoly4Q [0, 2, 3, 1]
  | ⟨1, _⟩, ⟨1, _⟩ => mkPoly4Q [3, 1, 2, 0]

private def wBSh2 : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 37 2
  | ⟨0, _⟩, ⟨0, _⟩ => mkKsk2 [1, 0, 0, 0] [0, 1, 0, 0] [2, 1, 0, 3] [1, 2, 3, 0]
  | ⟨0, _⟩, ⟨1, _⟩ => mkKsk2 [1, 0, 0, 0] [0, 1, 0, 0] [0, 3, 1, 2] [2, 0, 1, 1]
  | ⟨1, _⟩, ⟨0, _⟩ => mkKsk2 [0, 1, 0, 0] [1, 0, 0, 0] [3, 0, 2, 1] [1, 1, 0, 2]
  | ⟨1, _⟩, ⟨1, _⟩ => mkKsk2 [0, 1, 0, 0] [1, 0, 0, 0] [1, 2, 0, 3] [0, 3, 2, 1]

private def wGSh2 : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 37 2
  | ⟨0, _⟩, ⟨0, _⟩ => mkKsk2 [1, 0, 0, 0] [0, 1, 0, 0] [1, 3, 2, 0] [2, 1, 0, 1]
  | ⟨0, _⟩, ⟨1, _⟩ => mkKsk2 [1, 0, 0, 0] [0, 1, 0, 0] [2, 0, 1, 3] [0, 2, 3, 1]
  | ⟨1, _⟩, ⟨0, _⟩ => mkKsk2 [0, 1, 0, 0] [1, 0, 0, 0] [0, 2, 3, 1] [3, 1, 0, 2]
  | ⟨1, _⟩, ⟨1, _⟩ => mkKsk2 [0, 1, 0, 0] [1, 0, 0, 0] [3, 1, 0, 2] [1, 0, 2, 3]

private def wSwapA : Fin 2 → Negacyclic (ZMod 37) (2 ^ 2)
  | ⟨0, _⟩ => mkPoly4Q [2, 1, 0, 3]
  | ⟨1, _⟩ => mkPoly4Q [1, 0, 3, 2]

private def wSwapSh2 : Fin 2 → KeySwitchKey (2 ^ 2) 37 2
  | ⟨0, _⟩ => mkKsk2 [0, 0, 1, 0] [0, 0, 0, 1] [1, 2, 0, 3] [2, 0, 1, 1]
  | ⟨1, _⟩ => mkKsk2 [0, 0, 1, 0] [0, 0, 0, 1] [3, 1, 2, 0] [0, 3, 2, 1]

private def wDiag : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2)
  | ⟨0, _⟩, ⟨0, _⟩ => mkPoly4Z [1, 0, -1, 2]
  | ⟨0, _⟩, ⟨1, _⟩ => mkPoly4Z [0, 2, 1, 0]
  | ⟨1, _⟩, ⟨0, _⟩ => mkPoly4Z [-1, 1, 0, 1]
  | ⟨1, _⟩, ⟨1, _⟩ => mkPoly4Z [2, -1, 0, 0]

private def wCt4 : Ciphertext (2 ^ 2) 37 := mkCt4Q [3, 1, 2, 4] [5, 2, 6, 1]

private def wSh2 : Fin 2 → Negacyclic (ZMod 37) (2 ^ 2)
  | ⟨0, _⟩ => mkPoly4Q [1, 2, 0, 3]
  | ⟨1, _⟩ => mkPoly4Q [2, 1, 3, 0]

private def wE2 : Fin 2 → Negacyclic ℤ (2 ^ 2)
  | ⟨0, _⟩ => mkPoly4Z [1, -1, 0, 2]
  | ⟨1, _⟩ => mkPoly4Z [-1, 0, 1, 0]

private def wBSh3 : Fin 2 → Fin 3 → KeySwitchKey (2 ^ 2) 37 2
  | j, ⟨0, _⟩ => wBSh2 j 0
  | j, ⟨1, _⟩ => wBSh2 j 1
  | _, ⟨2, _⟩ => mkKsk2 [0, 0, 0, 1] [1, 0, 0, 0] [2, 2, 1, 0] [0, 1, 2, 1]

private def wGSh3 : Fin 2 → Fin 3 → KeySwitchKey (2 ^ 2) 37 2
  | j, ⟨0, _⟩ => wGSh2 j 0
  | j, ⟨1, _⟩ => wGSh2 j 1
  | _, ⟨2, _⟩ => mkKsk2 [1, 0, 0, 0] [0, 0, 1, 0] [1, 0, 2, 2] [2, 1, 0, 1]

private def wSwapSh3 : Fin 3 → KeySwitchKey (2 ^ 2) 37 2
  | ⟨0, _⟩ => wSwapSh2 0
  | ⟨1, _⟩ => wSwapSh2 1
  | ⟨2, _⟩ => mkKsk2 [0, 1, 0, 0] [0, 0, 0, 1] [1, 1, 2, 0] [2, 0, 1, 2]

private def wSh3 : Fin 3 → Negacyclic (ZMod 37) (2 ^ 2)
  | ⟨0, _⟩ => wSh2 0
  | ⟨1, _⟩ => wSh2 1
  | ⟨2, _⟩ => mkPoly4Q [3, 0, 2, 1]

private def wE3 : Fin 3 → Negacyclic ℤ (2 ^ 2)
  | ⟨0, _⟩ => wE2 0
  | ⟨1, _⟩ => wE2 1
  | ⟨2, _⟩ => mkPoly4Z [0, 1, -1, 1]

private def wBsgsKs2 : CollectiveBsgsKeysResidues :=
  ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (wABaby j r).coeffs,
   List.ofFn fun j => kskFamilyResidues (wBSh2 j),
   List.ofFn fun j => List.ofFn fun r => polyResidues (wAGiant j r).coeffs,
   List.ofFn fun j => kskFamilyResidues (wGSh2 j)⟩

private abbrev wRA : Fin 1 → Fin 2 → Negacyclic (ZMod 37) (2 ^ 2) := fun _ => wABaby 0
private abbrev wRS2 : Fin 1 → Fin 2 → KeySwitchKey (2 ^ 2) 37 2 := fun _ => wBSh2 0
private abbrev wRS3 : Fin 1 → Fin 3 → KeySwitchKey (2 ^ 2) 37 2 := fun _ => wBSh3 0
private def wTsKs2 : CollectiveTotalSumKeysResidues :=
  ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (wRA r j).coeffs,
   List.ofFn fun r => kskFamilyResidues (wRS2 r),
   List.ofFn fun j => polyResidues (wSwapA j).coeffs, kskFamilyResidues wSwapSh2⟩
private def wBsgsKs3 : CollectiveBsgsKeysResidues :=
  ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (wABaby j r).coeffs,
   List.ofFn fun j => kskFamilyResidues (wBSh3 j),
   List.ofFn fun j => List.ofFn fun r => polyResidues (wAGiant j r).coeffs,
   List.ofFn fun j => kskFamilyResidues (wGSh3 j)⟩
private def wTsKs3 : CollectiveTotalSumKeysResidues :=
  ⟨List.ofFn fun r => List.ofFn fun j => polyResidues (wRA r j).coeffs,
   List.ofFn fun r => kskFamilyResidues (wRS3 r),
   List.ofFn fun j => polyResidues (wSwapA j).coeffs, kskFamilyResidues wSwapSh3⟩

private def wS23 : Finset (Fin 3) := {0, 2}

-- Active `n = 2` key-family witness (nonzero mask) chained through `*_eq`.
private example :
    collectiveAutKeyFamilyResidues (2 ^ 2) 37
      (List.ofFn fun j => List.ofFn fun r => polyResidues (wABaby j r).coeffs)
      (List.ofFn fun j => kskFamilyResidues (wBSh2 j)) =
      [[([1, 2, 0, 1], [2, 4, 1, 5]), ([3, 0, 1, 2], [3, 2, 4, 1])],
       [([2, 1, 3, 0], [4, 2, 2, 4]), ([0, 3, 2, 1], [1, 4, 2, 3])]] := by decide +kernel

private example :
    kskFamilyResidues (fun j => collectiveAutKey (wABaby j) (wBSh2 j)) =
      [[([1, 2, 0, 1], [2, 4, 1, 5]), ([3, 0, 1, 2], [3, 2, 4, 1])],
       [([2, 1, 3, 0], [4, 2, 2, 4]), ([0, 3, 2, 1], [1, 4, 2, 3])]] := by
  rw [← collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => by decide)]
  decide +kernel

-- Active `n = 2, m = 2, d = 4, t = 11, q = 37` additive BSGS and TotalSum witnesses chained
-- through `*_eq` (with length and nonzero checks on `w*Lit`).
private abbrev wDP := List.ofFn fun i => List.ofFn fun j => List.ofFn (wDiag i j).coeffs
private abbrev wSR2 := List.ofFn fun i => polyResidues (wSh2 i).coeffs
private abbrev wER2 := List.ofFn fun i => List.ofFn (wE2 i).coeffs
private abbrev wSR3 := List.ofFn fun i => polyResidues (wSh3 i).coeffs
private abbrev wER3 := List.ofFn fun i => List.ofFn (wE3 i).coeffs
private def wBsgsCombLit : List ℕ :=
  thresholdBsgsDiagCombineResidues (2 ^ 2) 37 2 2 5 wBsgsKs2 wDP (ctResidues wCt4) wSR2 wER2
private def wBsgsBfvLit : List ℕ :=
  thresholdBsgsDiagBFVDecryptResidues (2 ^ 2) 11 37 2 2 wBsgsKs2 wDP (ctResidues wCt4) wSR2 wER2
private def wBsgsBgvLit : List ℕ :=
  thresholdBsgsDiagBGVDecryptResidues (2 ^ 2) 11 37 2 2 wBsgsKs2 wDP (ctResidues wCt4) wSR2 wER2
private def wTsCombLit : List ℕ :=
  thresholdTotalSumCombineResidues (2 ^ 2) 37 2 2 5 wTsKs2 (ctResidues wCt4) wSR2 wER2
private def wTsBfvLit : List ℕ :=
  thresholdTotalSumBFVDecryptResidues (2 ^ 2) 11 37 2 2 wTsKs2 (ctResidues wCt4) wSR2 wER2
private def wTsBgvLit : List ℕ :=
  thresholdTotalSumBGVDecryptResidues (2 ^ 2) 11 37 2 2 wTsKs2 (ctResidues wCt4) wSR2 wER2

private example :
    let ctOut := bsgsDiag 2 2 2 2 (fun j => collectiveAutKey (wABaby j) (wBSh2 j))
      (fun j => collectiveAutKey (wAGiant j) (wGSh2 j)) wDiag wCt4
    polyResidues (combine Finset.univ ctOut
      (fun i => partialScaled 5 ctOut (wSh2 i) (wE2 i))).coeffs = wBsgsCombLit ∧
      wBsgsCombLit.length = 4 ∧ wBsgsCombLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdBsgsDiagCombineResidues_eq (m := 2) 2 5 (fun _ => by decide)
    wABaby wBSh2 wAGiant wGSh2 wDiag wCt4 wSh2 wE2).symm, by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := bsgsDiag 2 2 2 2 (fun j => collectiveAutKey (wABaby j) (wBSh2 j))
      (fun j => collectiveAutKey (wAGiant j) (wGSh2 j)) wDiag wCt4
    polyResidues (bfvDecrypt 11 Finset.univ ctOut
      (fun i => bfvPartial ctOut (wSh2 i) (wE2 i))).coeffs = wBsgsBfvLit ∧
      wBsgsBfvLit.length = 4 ∧ wBsgsBfvLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdBsgsDiagBFVDecryptResidues_eq (m := 2) (t := 11) 2
    wABaby wBSh2 wAGiant wGSh2 wDiag wCt4 wSh2 wE2).symm, by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := bsgsDiag 2 2 2 2 (fun j => collectiveAutKey (wABaby j) (wBSh2 j))
      (fun j => collectiveAutKey (wAGiant j) (wGSh2 j)) wDiag wCt4
    polyResidues (bgvDecrypt 11 Finset.univ ctOut
      (fun i => bgvPartial 11 ctOut (wSh2 i) (wE2 i))).coeffs = wBsgsBgvLit ∧
      wBsgsBgvLit.length = 4 ∧ wBsgsBgvLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdBsgsDiagBGVDecryptResidues_eq (m := 2) (t := 11) 2 (fun _ _ _ => by decide)
    wABaby wBSh2 wAGiant wGSh2 wDiag wCt4 wSh2 wE2).symm, by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := totalSum 2 2 (fun r => collectiveAutKey (wRA r) (wRS2 r))
      (collectiveAutKey wSwapA wSwapSh2) wCt4
    polyResidues (combine Finset.univ ctOut
      (fun i => partialScaled 5 ctOut (wSh2 i) (wE2 i))).coeffs = wTsCombLit ∧
      wTsCombLit.length = 4 ∧ wTsCombLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdTotalSumCombineResidues_eq (m := 2) 2 5 (fun _ => by decide)
    wRA wRS2 wSwapA wSwapSh2 wCt4 wSh2 wE2).symm,
    by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := totalSum 2 2 (fun r => collectiveAutKey (wRA r) (wRS2 r))
      (collectiveAutKey wSwapA wSwapSh2) wCt4
    polyResidues (bfvDecrypt 11 Finset.univ ctOut
      (fun i => bfvPartial ctOut (wSh2 i) (wE2 i))).coeffs = wTsBfvLit ∧
      wTsBfvLit.length = 4 ∧ wTsBfvLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdTotalSumBFVDecryptResidues_eq (m := 2) (t := 11) 2
    wRA wRS2 wSwapA wSwapSh2 wCt4 wSh2 wE2).symm,
    by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := totalSum 2 2 (fun r => collectiveAutKey (wRA r) (wRS2 r))
      (collectiveAutKey wSwapA wSwapSh2) wCt4
    polyResidues (bgvDecrypt 11 Finset.univ ctOut
      (fun i => bgvPartial 11 ctOut (wSh2 i) (wE2 i))).coeffs = wTsBgvLit ∧
      wTsBgvLit.length = 4 ∧ wTsBgvLit ≠ List.replicate 4 0 := by
  refine ⟨(thresholdTotalSumBGVDecryptResidues_eq (m := 2) (t := 11) 2 (fun _ _ => by decide)
    wRA wRS2 wSwapA wSwapSh2 wCt4 wSh2 wE2).symm,
    by decide +kernel, by decide +kernel⟩

-- Active 2-of-3 Shamir witnesses (`n = 3, S = {0, 2}, coal = [0, 2], t = 11, q = 37`, where
-- `n!^2 % 11 = 3` and `modInv 3 11 = 4`) chained via `*_eq`.
private def wShBsgsBfvLit : List ℕ :=
  shamirBsgsDiagBFVDecryptResidues (2 ^ 2) 11 37 3 2 2 [0, 2] wBsgsKs3 wDP (ctResidues wCt4)
    wSR3 wER3
private def wShBsgsBgvLit : List ℕ :=
  shamirBsgsDiagBGVDecryptResidues (2 ^ 2) 11 37 3 2 2 [0, 2] wBsgsKs3 wDP (ctResidues wCt4)
    wSR3 wER3
private def wShTsBfvLit : List ℕ :=
  shamirTotalSumBFVDecryptResidues (2 ^ 2) 11 37 3 2 2 [0, 2] wTsKs3 (ctResidues wCt4) wSR3 wER3
private def wShTsBgvLit : List ℕ :=
  shamirTotalSumBGVDecryptResidues (2 ^ 2) 11 37 3 2 2 [0, 2] wTsKs3 (ctResidues wCt4) wSR3 wER3

private example :
    let ctOut := bsgsDiag 2 2 2 2 (fun j => collectiveAutKey (wABaby j) (wBSh3 j))
      (fun j => collectiveAutKey (wAGiant j) (wGSh3 j)) wDiag wCt4
    polyResidues (shamirBfvDecrypt 11 (by decide : Nat.Coprime (Nat.factorial 3) 11) wS23 ctOut
      (fun i => shamirPartial 3 1 ctOut (wSh3 i) (wE3 i))).coeffs = wShBsgsBfvLit ∧
      wShBsgsBfvLit.length = 4 ∧ wShBsgsBfvLit ≠ List.replicate 4 0 := by
  refine ⟨(shamirBsgsDiagBFVDecryptResidues_eq (m := 2) (t := 11) (S := wS23)
    (coalition := [0, 2]) 2 (by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ i => by fin_cases i <;> simp [wS23])
    wABaby wBSh3 wAGiant wGSh3 wDiag wCt4 wSh3 wE3).symm, by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := bsgsDiag 2 2 2 2 (fun j => collectiveAutKey (wABaby j) (wBSh3 j))
      (fun j => collectiveAutKey (wAGiant j) (wGSh3 j)) wDiag wCt4
    polyResidues (shamirBgvDecrypt 11 (by decide : Nat.Coprime (Nat.factorial 3) 11) wS23 ctOut
      (fun i => shamirPartial 3 11 ctOut (wSh3 i) (wE3 i))).coeffs = wShBsgsBgvLit ∧
      wShBsgsBgvLit.length = 4 ∧ wShBsgsBgvLit ≠ List.replicate 4 0 := by
  refine ⟨(shamirBsgsDiagBGVDecryptResidues_eq (m := 2) (t := 11) (S := wS23)
    (coalition := [0, 2]) 2 (by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ i => by fin_cases i <;> simp [wS23])
    wABaby wBSh3 wAGiant wGSh3 wDiag wCt4 wSh3 wE3).symm, by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := totalSum 2 2 (fun r => collectiveAutKey (wRA r) (wRS3 r))
      (collectiveAutKey wSwapA wSwapSh3) wCt4
    polyResidues (shamirBfvDecrypt 11 (by decide : Nat.Coprime (Nat.factorial 3) 11) wS23 ctOut
      (fun i => shamirPartial 3 1 ctOut (wSh3 i) (wE3 i))).coeffs = wShTsBfvLit ∧
      wShTsBfvLit.length = 4 ∧ wShTsBfvLit ≠ List.replicate 4 0 := by
  refine ⟨(shamirTotalSumBFVDecryptResidues_eq (m := 2) (t := 11) (S := wS23)
    (coalition := [0, 2]) 2 (by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ i => by fin_cases i <;> simp [wS23])
    wRA wRS3 wSwapA wSwapSh3 wCt4 wSh3 wE3).symm,
    by decide +kernel, by decide +kernel⟩

private example :
    let ctOut := totalSum 2 2 (fun r => collectiveAutKey (wRA r) (wRS3 r))
      (collectiveAutKey wSwapA wSwapSh3) wCt4
    polyResidues (shamirBgvDecrypt 11 (by decide : Nat.Coprime (Nat.factorial 3) 11) wS23 ctOut
      (fun i => shamirPartial 3 11 ctOut (wSh3 i) (wE3 i))).coeffs = wShTsBgvLit ∧
      wShTsBgvLit.length = 4 ∧ wShTsBgvLit ≠ List.replicate 4 0 := by
  refine ⟨(shamirTotalSumBGVDecryptResidues_eq (m := 2) (t := 11) (S := wS23)
    (coalition := [0, 2]) 2 (by decide) (fun _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ i => by fin_cases i <;> simp [wS23])
    wRA wRS3 wSwapA wSwapSh3 wCt4 wSh3 wE3).symm,
    by decide +kernel, by decide +kernel⟩

-- Boundary witnesses (`d = 0`, `ℓ = 0`, `n = 0`, `n = 1`, `n₁ = 0`, `n₂ = 0`, `m = 0`,
-- `q ∈ {0, 1}`, `t ∈ {0, 1, 2}`, `b = 0`, `S = ∅`, `S = {0}`), linked via `*_eq`.
private example :
    let a : Fin 1 → Fin 0 → Negacyclic (ZMod 0) 0 := fun _ => Fin.elim0
    let sh : Fin 1 → Fin 1 → KeySwitchKey 0 0 0 := fun _ _ => ⟨Fin.elim0⟩
    collectiveAutKeyFamilyResidues 0 0 [[]] [[]] = [[]] ∧
    kskFamilyResidues (fun j => collectiveAutKey (a j) (sh j)) = [[]] := by
  intro a sh
  refine ⟨by decide +kernel, ?_⟩
  have h := collectiveAutKeyFamilyResidues_eq (fun hd => absurd rfl hd) a sh
  exact h.symm.trans (by decide +kernel)

private example :
    let aB : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 1) := fun i => i.elim0
    let bS : Fin 0 → Fin 1 → KeySwitchKey (2 ^ 1) 0 0 := fun i => i.elim0
    let dp : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 1) := fun i => i.elim0
    let ct0 : Ciphertext (2 ^ 1) 0 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 1 → Negacyclic (ZMod 0) (2 ^ 1) := fun _ => ⟨fun i => if i.val = 0 then 1 else 0⟩
    let e : Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ => ⟨fun i => if i.val = 0 then 1 else 0⟩
    let ctOut := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct0
    polyResidues (bgvDecrypt 3 Finset.univ ctOut
      (fun i => bgvPartial 3 ctOut (sh i) (e i))).coeffs = [0, 0] ∧
    polyResidues (shamirBgvDecrypt 3 (by decide) {0} ctOut
      (fun i => shamirPartial 1 3 ctOut (sh i) (e i))).coeffs = [0, 0] := by
  intro aB bS dp ct0 sh e ctOut
  have h1 := thresholdBsgsDiagBGVDecryptResidues_eq (m := 1) (t := 3) 0
    (fun _ h => absurd rfl h) aB bS aB bS dp ct0 sh e
  have h2 := shamirBsgsDiagBGVDecryptResidues_eq (m := 1) (t := 3) (S := {0}) (coalition := [0]) 0
    (by decide) (fun _ h => absurd rfl h) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)) aB bS aB bS dp ct0 sh e
  exact ⟨h1.symm.trans (by decide +kernel), h2.symm.trans (by decide +kernel)⟩

private example :
    let aR : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let rS : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let aS : Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let sS : Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let ct1 : Ciphertext (2 ^ 0) 0 := ⟨⟨fun _ => 1⟩, ⟨fun _ => 3⟩⟩
    let ctOut := totalSum 0 0 (fun r => collectiveAutKey (aR r) (rS r))
      (collectiveAutKey aS sS) ct1
    polyResidues (combine Finset.univ ctOut
      (fun i : Fin 0 => partialScaled 0 ctOut i.elim0 i.elim0)).coeffs = [6] ∧
    polyResidues (bgvDecrypt 0 Finset.univ ctOut
      (fun i : Fin 0 => bgvPartial 0 ctOut i.elim0 i.elim0)).coeffs = [6] ∧
    polyResidues (bgvDecrypt 2 Finset.univ ctOut
      (fun i : Fin 0 => bgvPartial 2 ctOut i.elim0 i.elim0)).coeffs = [0] ∧
    polyResidues (shamirBgvDecrypt 0 (by decide) ∅ ctOut
      (fun i : Fin 0 => shamirPartial 0 0 ctOut i.elim0 i.elim0)).coeffs = [6] ∧
    polyResidues (shamirBgvDecrypt 2 (by decide) ∅ ctOut
      (fun i : Fin 0 => shamirPartial 0 2 ctOut i.elim0 i.elim0)).coeffs = [0] := by
  intro aR rS aS sS ct1 ctOut
  have h1 := thresholdTotalSumCombineResidues_eq (m := 0) 0 0 (by simp) aR rS aS sS ct1
    Fin.elim0 Fin.elim0
  have h2 := thresholdTotalSumBGVDecryptResidues_eq (m := 0) (t := 0) 0 (by simp) aR rS aS sS ct1
    Fin.elim0 Fin.elim0
  have h3 := thresholdTotalSumBGVDecryptResidues_eq (m := 0) (t := 2) 0 (by simp) aR rS aS sS ct1
    Fin.elim0 Fin.elim0
  have h4 := shamirTotalSumBGVDecryptResidues_eq (m := 0) (t := 0) (S := ∅) (coalition := []) 0
    (by decide) (by simp) (by simp) (by simp) (by simp) aR rS aS sS ct1 Fin.elim0 Fin.elim0
  have h5 := shamirTotalSumBGVDecryptResidues_eq (m := 0) (t := 2) (S := ∅) (coalition := []) 0
    (by decide) (by simp) (by simp) (by simp) (by simp) aR rS aS sS ct1 Fin.elim0 Fin.elim0
  exact ⟨h1.symm.trans (by decide +kernel), h2.symm.trans (by decide +kernel),
    h3.symm.trans (by decide +kernel), h4.symm.trans (by decide +kernel),
    h5.symm.trans (by decide +kernel)⟩

private example :
    let aB0 : Fin 0 → Fin 0 → Negacyclic (ZMod 1) (2 ^ 0) := fun i => i.elim0
    let bS0 : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 0) 1 0 := fun i => i.elim0
    let bS1 : Fin 0 → Fin 1 → KeySwitchKey (2 ^ 0) 1 0 := fun i => i.elim0
    let aB37 : Fin 0 → Fin 0 → Negacyclic (ZMod 37) (2 ^ 0) := fun i => i.elim0
    let bS37 : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 0) 37 0 := fun i => i.elim0
    let dp1 : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun i => i.elim0
    let ct0 : Ciphertext (2 ^ 0) 1 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let ct37 : Ciphertext (2 ^ 0) 37 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh1 : Fin 1 → Negacyclic (ZMod 1) (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let e1 : Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let aR0 : Fin 0 → Fin 0 → Negacyclic (ZMod 1) (2 ^ 0) := fun i => i.elim0
    let sS0 : Fin 0 → KeySwitchKey (2 ^ 0) 1 0 := fun i => i.elim0
    let sS1 : Fin 1 → KeySwitchKey (2 ^ 0) 1 0 := fun _ => ⟨Fin.elim0⟩
    let cB0 := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB0 j) (bS0 j))
      (fun j => collectiveAutKey (aB0 j) (bS0 j)) dp1 ct0
    let cB37 := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB37 j) (bS37 j))
      (fun j => collectiveAutKey (aB37 j) (bS37 j)) dp1 ct37
    let cB1 := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB0 j) (bS1 j))
      (fun j => collectiveAutKey (aB0 j) (bS1 j)) dp1 ct0
    let cT0 := totalSum 0 0 (fun r => collectiveAutKey (aR0 r) (bS0 r))
      (collectiveAutKey Fin.elim0 sS0) ct0
    let cT1 := totalSum 0 0 (fun r => collectiveAutKey (aR0 r) (bS1 r))
      (collectiveAutKey Fin.elim0 sS1) ct0
    polyResidues (bfvDecrypt 0 Finset.univ cB0
      (fun i : Fin 0 => bfvPartial cB0 i.elim0 i.elim0)).coeffs = [0] ∧
    polyResidues (bfvDecrypt 1 Finset.univ cB37
      (fun i : Fin 0 => bfvPartial cB37 i.elim0 i.elim0)).coeffs = [0] ∧
    polyResidues (shamirBfvDecrypt 1 (by decide) {0} cB1
      (fun i => shamirPartial 1 1 cB1 (sh1 i) (e1 i))).coeffs = [0] ∧
    polyResidues (bfvDecrypt 0 Finset.univ cT0
      (fun i : Fin 0 => bfvPartial cT0 i.elim0 i.elim0)).coeffs = [0] ∧
    polyResidues (shamirBfvDecrypt 1 (by decide) {0} cT1
      (fun i => shamirPartial 1 1 cT1 (sh1 i) (e1 i))).coeffs = [0] := by
  intro aB0 bS0 bS1 aB37 bS37 dp1 ct0 ct37 sh1 e1 aR0 sS0 sS1 cB0 cB37 cB1 cT0 cT1
  have h1 := thresholdBsgsDiagBFVDecryptResidues_eq (m := 0) (t := 0) 0 aB0 bS0 aB0 bS0 dp1 ct0
    Fin.elim0 Fin.elim0
  have h2 := thresholdBsgsDiagBFVDecryptResidues_eq (m := 0) (t := 1) 0 aB37 bS37 aB37 bS37 dp1
    ct37 Fin.elim0 Fin.elim0
  have h3 := shamirBsgsDiagBFVDecryptResidues_eq (m := 0) (t := 1) (S := {0}) (coalition := [0]) 0
    (by decide) (by simp) (by simp) (by simp) aB0 bS1 aB0 bS1 dp1 ct0 sh1 e1
  have h4 := thresholdTotalSumBFVDecryptResidues_eq (m := 0) (t := 0) 0 aR0 bS0 Fin.elim0 sS0 ct0
    Fin.elim0 Fin.elim0
  have h5 := shamirTotalSumBFVDecryptResidues_eq (m := 0) (t := 1) (S := {0}) (coalition := [0]) 0
    (by decide) (by simp) (by simp) (by simp) aR0 bS1 Fin.elim0 sS1 ct0 sh1 e1
  exact ⟨h1.symm.trans (by decide +kernel), h2.symm.trans (by decide +kernel),
    h3.symm.trans (by decide +kernel), h4.symm.trans (by decide +kernel),
    h5.symm.trans (by decide +kernel)⟩

-- Isolated `≠` separations for every retained guard disjunct.
private theorem ne_of_getD0 {l r : List ℕ} (h : l.getD 0 0 ≠ r.getD 0 0) : l ≠ r :=
  fun heq => h (congrArg (fun x => x.getD 0 0) heq)

private theorem unit_fact_one_inv {t : ℕ} (h : Nat.Coprime (Nat.factorial 1 ^ 2) t) :
    (((ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) h)⁻¹ : (ZMod t)ˣ) : ZMod t) = 1 := by
  have hu : ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) h = (1 : (ZMod t)ˣ) :=
    Units.ext (by
      simp only [ZMod.coe_unitOfCoprime, Nat.factorial_one, one_pow, Nat.cast_one, Units.val_one])
  rw [hu, inv_one, Units.val_one]

private example : -- `collectiveAutKeyFamilyResidues_eq`: `q = 0` at `d = 1, ℓ = 1, n = 2, k = 1`
    let a : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := fun _ _ => ⟨fun _ => 0⟩
    let sh : Fin 1 → Fin 2 → KeySwitchKey 1 0 1 := fun _ i =>
      ⟨fun _ => if i.val = 0 then ⟨⟨fun _ => 0⟩, ⟨fun _ => 1⟩⟩
        else ⟨⟨fun _ => 0⟩, ⟨fun _ => -1⟩⟩⟩
    collectiveAutKeyFamilyResidues 1 0
        (List.ofFn fun j => List.ofFn fun r => polyResidues (a j r).coeffs)
        (List.ofFn fun j => kskFamilyResidues (sh j)) ≠
      kskFamilyResidues fun j => collectiveAutKey (a j) (sh j) := by
  dsimp only
  intro h
  have := congrArg (fun l => (((l.getD 0 []).getD 0 ([], [])).2.getD 0 0)) h
  revert this
  decide +kernel

private example : -- `thresholdBsgsDiagCombine`/`BGV`/`shamirBsgsDiagBGV`: `n₁ = 1, n₂ = 1, q = 0`
    let aB : Fin 1 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 1) := fun _ => Fin.elim0
    let bS : Fin 1 → Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := fun _ => Fin.elim0
    let dp : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ _ =>
      ⟨fun i => if i.val = 1 then 1 else 0⟩
    let ct : Ciphertext (2 ^ 1) 0 := ⟨⟨fun _ => 0⟩, ⟨fun i => if i.val = 1 then 1 else 0⟩⟩
    let ks : CollectiveBsgsKeysResidues := ⟨[[]], [[]], [[]], [[]]⟩
    let ctOut := bsgsDiag 0 0 1 1 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    thresholdBsgsDiagCombineResidues (2 ^ 1) 0 0 0 0 ks [[[0, 1]]] (ctResidues ct) [] [] ≠
      polyResidues (combine Finset.univ ctOut
        (fun i : Fin 0 => partialScaled 0 ctOut i.elim0 i.elim0)).coeffs ∧
    thresholdBsgsDiagBGVDecryptResidues (2 ^ 1) 0 0 0 0 ks [[[0, 1]]] (ctResidues ct) [] [] ≠
      polyResidues (bgvDecrypt 0 Finset.univ ctOut
        (fun i : Fin 0 => bgvPartial 0 ctOut i.elim0 i.elim0)).coeffs ∧
    shamirBsgsDiagBGVDecryptResidues (2 ^ 1) 0 0 0 0 0 [] ks [[[0, 1]]] (ctResidues ct) [] [] ≠
      polyResidues (shamirBgvDecrypt 0 (by decide) ∅ ctOut
        (fun i : Fin 0 => shamirPartial 0 0 ctOut i.elim0 i.elim0)).coeffs := by
  exact ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
    ne_of_getD0 (by decide +kernel)⟩

private example : -- `thresholdBsgsDiagCombine`: `n = 1, scale = 1, q = 0` (`n₁ = 0`)
    let aB : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let bS : Fin 0 → Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let dp : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun i => i.elim0
    let ct : Ciphertext (2 ^ 0) 0 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let e : Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ => ⟨fun _ => -1⟩
    let ks : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ctOut := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    thresholdBsgsDiagCombineResidues (2 ^ 0) 0 0 0 1 ks [] (ctResidues ct) [[0]] [[-1]] ≠
      polyResidues (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (sh i) (e i))).coeffs :=
  ne_of_getD0 (by decide +kernel)

private example : -- `thresholdBsgsDiagBGV`/`shamirBsgsDiagBGV`: `t = 2, n₁ = 1, n₂ = 1, q = 0`
    let aB : Fin 1 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 1) := fun _ => Fin.elim0
    let bS : Fin 1 → Fin 1 → KeySwitchKey (2 ^ 1) 0 0 := fun _ _ => ⟨Fin.elim0⟩
    let dp : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ _ =>
      ⟨fun i => if i.val = 0 then 1 else 0⟩
    let ct : Ciphertext (2 ^ 1) 0 := ⟨⟨fun i => if i.val = 0 then 1 else 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 1 → Negacyclic (ZMod 0) (2 ^ 1) := fun _ => ⟨fun i => if i.val = 0 then 1 else 0⟩
    let e : Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ => ⟨fun _ => 0⟩
    let ks : CollectiveBsgsKeysResidues := ⟨[[]], [[[]]], [[]], [[[]]]⟩
    let ctOut := bsgsDiag 0 0 1 1 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    thresholdBsgsDiagBGVDecryptResidues (2 ^ 1) 2 0 0 0 ks [[[1, 0]]] (ctResidues ct) [[1, 0]]
        [[0, 0]] ≠
      polyResidues (bgvDecrypt 2 Finset.univ ctOut
        (fun i => bgvPartial 2 ctOut (sh i) (e i))).coeffs ∧
    shamirBsgsDiagBGVDecryptResidues (2 ^ 1) 2 0 1 0 0 [0] ks [[[1, 0]]] (ctResidues ct)
        [[1, 0]] [[0, 0]] ≠
      polyResidues (shamirBgvDecrypt 2 (by decide) {0} ctOut
        (fun i => shamirPartial 1 2 ctOut (sh i) (e i))).coeffs :=
  ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

private example : -- Isolated `hnodup` (`n=2, S={0}, coal=[0,0]`) on all 4 Shamir thms (`t=3, q=5`)
    let aB : Fin 0 → Fin 0 → Negacyclic (ZMod 5) (2 ^ 0) := fun i => i.elim0
    let bS : Fin 0 → Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun i => i.elim0
    let dp : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun i => i.elim0
    let sS : Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun _ => ⟨Fin.elim0⟩
    let ct : Ciphertext (2 ^ 0) 5 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 2 → Negacyclic (ZMod 5) (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let e : Fin 2 → Negacyclic ℤ (2 ^ 0) := fun _ => ⟨fun _ => 1⟩
    let ksB : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ksT : CollectiveTotalSumKeysResidues := ⟨[], [], [], [[], []]⟩
    let cB := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    let cT := totalSum 0 0 (fun r => collectiveAutKey (aB r) (bS r))
      (collectiveAutKey Fin.elim0 sS) ct
    shamirBsgsDiagBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 0] ksB [] (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 1 cB (sh i) (e i))).coeffs ∧
    shamirBsgsDiagBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 0] ksB [] (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 3 cB (sh i) (e i))).coeffs ∧
    shamirTotalSumBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 0] ksT (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 1 cT (sh i) (e i))).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 0] ksT (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 3 cT (sh i) (e i))).coeffs :=
  ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

private example : -- Isolated `hbound` (`n=2, S={0}, coal=[0,2]`) on all 4 Shamir thms (`t=3, q=5`)
    let aB : Fin 0 → Fin 0 → Negacyclic (ZMod 5) (2 ^ 0) := fun i => i.elim0
    let bS : Fin 0 → Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun i => i.elim0
    let dp : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun i => i.elim0
    let sS : Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun _ => ⟨Fin.elim0⟩
    let ct : Ciphertext (2 ^ 0) 5 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 2 → Negacyclic (ZMod 5) (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let e : Fin 2 → Negacyclic ℤ (2 ^ 0) := fun _ => ⟨fun _ => 1⟩
    let ksB : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ksT : CollectiveTotalSumKeysResidues := ⟨[], [], [], [[], []]⟩
    let cB := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    let cT := totalSum 0 0 (fun r => collectiveAutKey (aB r) (bS r))
      (collectiveAutKey Fin.elim0 sS) ct
    shamirBsgsDiagBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 2] ksB [] (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 1 cB (sh i) (e i))).coeffs ∧
    shamirBsgsDiagBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 2] ksB [] (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 3 cB (sh i) (e i))).coeffs ∧
    shamirTotalSumBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 2] ksT (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 1 cT (sh i) (e i))).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 2] ksT (ctResidues ct)
        [[0], [0]] [[1], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 3 cT (sh i) (e i))).coeffs :=
  ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

private example : -- Isolated `hS` (`n=2, S={0}, coal=[0,1]`) on all 4 Shamir thms (`t=3, q=5`)
    let aB : Fin 0 → Fin 0 → Negacyclic (ZMod 5) (2 ^ 0) := fun i => i.elim0
    let bS : Fin 0 → Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun i => i.elim0
    let dp : Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun i => i.elim0
    let sS : Fin 2 → KeySwitchKey (2 ^ 0) 5 0 := fun _ => ⟨Fin.elim0⟩
    let ct : Ciphertext (2 ^ 0) 5 := ⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 2 → Negacyclic (ZMod 5) (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let e : Fin 2 → Negacyclic ℤ (2 ^ 0) := fun i => ⟨fun _ => if i.val = 1 then 1 else 0⟩
    let ksB : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ksT : CollectiveTotalSumKeysResidues := ⟨[], [], [], [[], []]⟩
    let cB := bsgsDiag 0 0 0 0 (fun j => collectiveAutKey (aB j) (bS j))
      (fun j => collectiveAutKey (aB j) (bS j)) dp ct
    let cT := totalSum 0 0 (fun r => collectiveAutKey (aB r) (bS r))
      (collectiveAutKey Fin.elim0 sS) ct
    shamirBsgsDiagBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 1] ksB [] (ctResidues ct)
        [[0], [0]] [[0], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 1 cB (sh i) (e i))).coeffs ∧
    shamirBsgsDiagBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 1] ksB [] (ctResidues ct)
        [[0], [0]] [[0], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cB
        (fun i => shamirPartial 2 3 cB (sh i) (e i))).coeffs ∧
    shamirTotalSumBFVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 1] ksT (ctResidues ct)
        [[0], [0]] [[0], [1]] ≠
      polyResidues (shamirBfvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 1 cT (sh i) (e i))).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 3 5 2 0 0 [0, 1] ksT (ctResidues ct)
        [[0], [0]] [[0], [1]] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) {0} cT
        (fun i => shamirPartial 2 3 cT (sh i) (e i))).coeffs :=
  ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
   ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

private example : -- `TotalSum` `m = 1, n = 0, q = 0` separations (`Combine`, `BGV`, `Shamir BGV`)
    let aR : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 1) := fun i => i.elim0
    let rS : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := fun i => i.elim0
    let aS : Fin 0 → Negacyclic (ZMod 0) (2 ^ 1) := fun i => i.elim0
    let sS : Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := fun i => i.elim0
    let ct : Ciphertext (2 ^ 1) 0 := ⟨⟨fun _ => 0⟩, ⟨fun i => if i.val = 1 then 1 else 0⟩⟩
    let ks : CollectiveTotalSumKeysResidues := ⟨[], [], [], []⟩
    let ctOut := totalSum 0 0 (fun r => collectiveAutKey (aR r) (rS r))
      (collectiveAutKey aS sS) ct
    thresholdTotalSumCombineResidues (2 ^ 1) 0 0 0 0 ks (ctResidues ct) [] [] ≠
      polyResidues (combine Finset.univ ctOut
        (fun i : Fin 0 => partialScaled 0 ctOut i.elim0 i.elim0)).coeffs ∧
    thresholdTotalSumBGVDecryptResidues (2 ^ 1) 0 0 0 0 ks (ctResidues ct) [] [] ≠
      polyResidues (bgvDecrypt 0 Finset.univ ctOut
        (fun i : Fin 0 => bgvPartial 0 ctOut i.elim0 i.elim0)).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 1) 0 0 0 0 0 [] ks (ctResidues ct) [] [] ≠
      polyResidues (shamirBgvDecrypt 0 (by decide) ∅ ctOut
        (fun i : Fin 0 => shamirPartial 0 0 ctOut i.elim0 i.elim0)).coeffs := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun l => l.getD 1 0) h
    revert this
    decide +kernel
  · have := congrArg (fun l => l.getD 1 0) h
    revert this
    decide +kernel
  · have := congrArg (fun l => l.getD 1 0) h
    revert this
    decide +kernel

private example : -- `TotalSum` `n = 1, q = 0` (`Combine`, `BGV t = 2`, `Shamir BGV t ∈ {0, 2}`)
    let aR : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let rS : Fin 0 → Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let aS : Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let sS : Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let ct : Ciphertext (2 ^ 0) 0 := ⟨⟨fun _ => 1⟩, ⟨fun _ => 0⟩⟩
    let sh : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := fun _ => ⟨fun _ => 1⟩
    let e : Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ => ⟨fun _ => 0⟩
    let ks : CollectiveTotalSumKeysResidues := ⟨[], [], [], [[]]⟩
    let ctOut := totalSum 0 0 (fun r => collectiveAutKey (aR r) (rS r))
      (collectiveAutKey aS sS) ct
    thresholdTotalSumCombineResidues (2 ^ 0) 0 0 0 0 ks (ctResidues ct) [[1]] [[0]] ≠
      polyResidues (combine Finset.univ ctOut
        (fun i => partialScaled 0 ctOut (sh i) (e i))).coeffs ∧
    thresholdTotalSumBGVDecryptResidues (2 ^ 0) 2 0 0 0 ks (ctResidues ct) [[1]] [[0]] ≠
      polyResidues (bgvDecrypt 2 Finset.univ ctOut
        (fun i => bgvPartial 2 ctOut (sh i) (e i))).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 0 0 1 0 0 [0] ks (ctResidues ct) [[1]] [[0]] ≠
      polyResidues (shamirBgvDecrypt 0 (by decide) {0} ctOut
        (fun i => shamirPartial 1 0 ctOut (sh i) (e i))).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 2 0 1 0 0 [0] ks (ctResidues ct) [[1]] [[0]] ≠
      polyResidues (shamirBgvDecrypt 2 (by decide) {0} ctOut
        (fun i => shamirPartial 1 2 ctOut (sh i) (e i))).coeffs := by
  simp only [shamirBgvDecrypt, unit_fact_one_inv, one_smul]
  exact ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel),
    ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

private example : -- `TotalSum BGV` / `Shamir BGV`: `t = 3, m = 0, n = 0, q = 0`
    let aR : Fin 0 → Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let rS : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let aS : Fin 0 → Negacyclic (ZMod 0) (2 ^ 0) := fun i => i.elim0
    let sS : Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun i => i.elim0
    let ct : Ciphertext (2 ^ 0) 0 := ⟨⟨fun _ => 0⟩, ⟨fun _ => -1⟩⟩
    let ks : CollectiveTotalSumKeysResidues := ⟨[], [], [], []⟩
    let ctOut := totalSum 0 0 (fun r => collectiveAutKey (aR r) (rS r))
      (collectiveAutKey aS sS) ct
    thresholdTotalSumBGVDecryptResidues (2 ^ 0) 3 0 0 0 ks (ctResidues ct) [] [] ≠
      polyResidues (bgvDecrypt 3 Finset.univ ctOut
        (fun i : Fin 0 => bgvPartial 3 ctOut i.elim0 i.elim0)).coeffs ∧
    shamirTotalSumBGVDecryptResidues (2 ^ 0) 3 0 0 0 0 [] ks (ctResidues ct) [] [] ≠
      polyResidues (shamirBgvDecrypt 3 (by decide) ∅ ctOut
        (fun i : Fin 0 => shamirPartial 0 3 ctOut i.elim0 i.elim0)).coeffs :=
  ⟨ne_of_getD0 (by decide +kernel), ne_of_getD0 (by decide +kernel)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
