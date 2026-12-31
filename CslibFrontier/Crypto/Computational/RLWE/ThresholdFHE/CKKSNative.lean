/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinearNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.TotalSums
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Threshold and Shamir CKKS Approximate Decryption, Linear Maps, and RKG Multiply-Rescale

Provides full-input uniform polynomial-time native `List ℤ` realizations, exact integer-phase
semantic equivalences, direct `CKKS.decode` bridges, end-to-end approximate decryption error
bounds, and unconditional `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for
additive `n`-of-`n` and `(k + 1)`-of-`n` Shamir threshold CKKS decryption, collective-key BSGS
diagonal linear transforms, collective-key `totalSumsCt` aggregations, and collective-RKG fused
multiplication-rescaling (corresponding to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinear.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/TotalSums.lean`; background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [CheonKimKimSong2017],
[GentryHaleviSmart2012], [Shamir1979]):

1. **Threshold and Shamir CKKS approximate decryption (`thresholdCkksDecryptIntResidues`,
   `shamirCkksDecryptIntResidues`)**: applies `valMinAbsResidue q` to `combineResidues` and
   `shamirCombineResidues` to recover centered integer decryption phases, with `CKKS.decode` bridges
   to `ckksDecrypt` and `ckksShamirDecrypt` (scale `(n!) ^ 2 * Δ`) and error bounds chaining
   `ckks_decrypt_approx_error_of_sum` and `ckks_shamir_decrypt_approx_error_le`.
2. **Threshold and Shamir BSGS diagonal linear transforms**
   (`thresholdBsgsDiagCKKSDecryptIntResidues`,
   `shamirBsgsDiagCKKSDecryptIntResidues`): reuses `thresholdBsgsDiagCombineResidues` (at
   `scale = 1`) and composes `collectiveAutKeyFamilyResidues`, `bsgsDiagResidues`, and
   `shamirPartialsZip` with `shamirCkksDecryptIntResidues`, chaining
   `threshold_bsgsDiag_ckksDecrypt_error_le` and `shamir_bsgsDiag_ckksDecrypt_error_le`.
3. **Threshold and Shamir `totalSumsCt` aggregations (`thresholdTotalSumCKKSDecryptIntResidues`,
   `shamirTotalSumCKKSDecryptIntResidues`)**: composes `collectiveAutKeyFamilyResidues` and
   `totalSumsCtResidues` with additive or Shamir CKKS approximate decryption, chaining
   `threshold_ckksTotalSums_decrypt_error_le` and `shamir_ckksTotalSums_decrypt_error_le`.
4. **Collective-RKG fused multiply-rescale (`thresholdRkgCkksMulRescaleDecryptIntResidues`,
   `shamirRkgCkksMulRescaleDecryptIntResidues`)**: reuses `collectiveRkgKeyResidues` (at `η = 1`)
   and `CKKS.ckksMulRescaleResidues` (mod `q` to mod `q'`), then decrypts using independent mod-`q'`
   `sOutShares` or `shamirShares` (separate from the mod-`q` additive key-generation shares in
   `CollectiveRkgShares`).

## Scope

* Reuses `combineResidues`, `additivePartialsZip`, `shamirCombineResidues`, `shamirPartialsZip`,
  `collectiveAutKeyFamilyResidues`, `thresholdBsgsDiagCombineResidues`, `bsgsDiagResidues`,
  `bsgsDiag_eq_zero_of`, `bsgsDiagResidues_collective_zero`, `totalSumsCtResidues`,
  `collectiveRkgKeyResidues`, `CKKS.ckksMulRescaleResidues`, `CKKS.rescale_eq_zero_of_le_one`,
  `valMinAbsResidue`, `CollectiveBsgsKeysResidues`, `encCollectiveBsgsKeysResidues`,
  `CollectiveRkgShares`, `encCollectiveRkgShares`, `encCtResidues`, `encPolyVecResidues`, and
  `encIntPolyList` (no new encoding abbreviations or duplicate records). Reuses
  `CollectiveRkgShares` and `collectiveRkgKeyResidues` from `ThresholdFHE.CollectiveNative`
  (transitively imported via `ThresholdFHE.BSGSLinearNative`).
* All six composite pipelines (`thresholdBsgsDiag*`, `shamirBsgsDiag*`, `thresholdTotalSum*`,
  `shamirTotalSum*`, `thresholdRkg*`, `shamirRkg*`) are single-machine evaluators taking all
  parties' shares and smudging errors `eSm` together (not interactive multiparty protocols).
* **Encoding boundaries:** on all four additive pipelines, only ring degree `d` uses unary
  `encUnary`; on all four Shamir pipelines, only `d` and party count `n` use `encUnary` (for
  `ThresholdRSA.lagrangeIntList`), while `coalition` remains binary via `min i n`; both
  collective-RKG pipelines additionally take unary gadget count `ℓ` (as required by
  `collectiveRkgKeyResidues`). Moduli `q, q'`, gadget parameters `b` and non-RKG `ℓ`, keys,
  shares, diagonals, ciphertexts, and smudging errors `eSm` all use binary encodings (`n₁`, `n₂`,
  step count `m - 1`, and party counts are derived from list lengths).
* **Semantic guards** (each kept guard is separated by a concrete `≠` witness below):
  - `thresholdCkksDecryptIntResidues_eq`: `d ≠ 0 → 0 < q`; decode bridge:
    `2 ≤ d → Δ ≠ 0 → 0 < q`.
  - `shamirCkksDecryptIntResidues_eq`: `d ≠ 0 → 0 < q`, with `hnodup`/`hbound` gated on
    `d ≠ 0 → 1 < q → S.Nonempty →` and `hS` gated on `d ≠ 0 → 1 < q →`; decode bridge adds
    `2 ≤ d → Δ ≠ 0 →`.
  - `thresholdBsgsDiagCKKSDecryptIntResidues_eq`: `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q`; decode
    bridge adds `m ≠ 0 → Δ ≠ 0 →`.
  - `shamirBsgsDiagCKKSDecryptIntResidues_eq`: `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ S.Nonempty) → 0 < q`,
    with `hnodup`/`hbound` gated on `1 < q → S.Nonempty →` and `hS` gated on `1 < q →`; decode
    bridge adds `m ≠ 0 → Δ ≠ 0 →`.
  - `thresholdTotalSumCKKSDecryptIntResidues_eq`: `0 < q`; decode bridge:
    `m ≠ 0 → Δ ≠ 0 → 0 < q`.
  - `shamirTotalSumCKKSDecryptIntResidues_eq`: `0 < q`, with `hnodup`/`hbound` gated on
    `1 < q → S.Nonempty →` and `hS` gated on `1 < q →`; decode bridge adds `m ≠ 0 → Δ ≠ 0 →`.
  - `thresholdRkgCkksMulRescaleDecryptIntResidues_eq`: `d ≠ 0 → n ≠ 0 → 0 < q'` (no `q` guard,
    since `q = 0` collapses `ckksMulRescaleResidues` and `CKKS.rescale` to `0`); decode bridge:
    `2 ≤ d → Δ ≠ 0 → n ≠ 0 → 0 < q'`.
  - `shamirRkgCkksMulRescaleDecryptIntResidues_eq`: `d ≠ 0 → S.Nonempty → 0 < q'` (no `q` guard),
    with `hnodup`/`hbound` gated on `d ≠ 0 → 1 < q' → S.Nonempty →` and `hS` gated on
    `d ≠ 0 → 1 < q' →`; decode bridge adds `2 ≤ d → Δ ≠ 0 →`.
  - The six `decode_*_error_le` corollaries inherit their spec noise budgets and wrap-around bounds
    (deriving `0 < q` from `hnowrap` on additive bounds; `hkn`/`hnq` on Shamir bounds type the
    Shamir randomness parameter `r`).
* `CKKS.decode` operates over `ℂ` outside the computable word layer; all eight `*_Residues`
  definitions are computable, and all eight `ComputableInPolyTime` witnesses are unconditional.
  On the collective-RKG pipelines, `sOutShares` and `shamirShares` are independent mod-`q'`
  decryption shares (distinct from the mod-`q` additive key-generation shares inside
  `CollectiveRkgShares`), and no post-`mulRescale` noise bound is proved here. Statistical
  flooding, `IND-CPA^D` games, and distributed key-generation security belong to separate modules.
* Registered under `threshold-ckks-native` in `CslibFrontierResults.Entries.ThresholdCKKSNative`.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdCkksDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirCkksDecryptIntResidues`: native centered integer phase
  outputs for additive and Shamir threshold CKKS decryption.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagCKKSDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagCKKSDecryptIntResidues`: native additive and Shamir
  collective-key BSGS diagonal linear transform and CKKS decryption pipelines.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumCKKSDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumCKKSDecryptIntResidues`: native additive and Shamir
  collective-key `totalSumsCt` and CKKS decryption pipelines.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgCkksMulRescaleDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRkgCkksMulRescaleDecryptIntResidues`: native additive and
  Shamir collective-RKG fused multiply-rescale and CKKS decryption pipelines.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdCkksDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirCkksDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdBsgsDiagCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdTotalSumCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTotalSumCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgCkksMulRescaleDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRkgCkksMulRescaleDecryptIntResidues_eq`: exact centered
  integer-phase semantic equivalences.
* `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdCkksDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirCkksDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdBsgsDiagCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirBsgsDiagCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdTotalSumCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirTotalSumCKKSDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdRkgCkksMulRescaleDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirRkgCkksMulRescaleDecryptIntResidues_eq`: direct
  `CKKS.decode` bridges to `ckksDecrypt` and `ckksShamirDecrypt`.
* `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdCkksDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirCkksDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdBsgsDiagCKKSDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirBsgsDiagCKKSDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_thresholdTotalSumCKKSDecryptIntResidues_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decode_shamirTotalSumCKKSDecryptIntResidues_error_le`: end-to-end
  approximate decode error bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdCkksDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirCkksDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdBsgsDiagCKKSDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBsgsDiagCKKSDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdTotalSumCKKSDecryptIntResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirTotalSumCKKSDecryptIntResidues`:
  unconditional uniform `@[fun_prop]` polynomial-time Turing machine witnesses.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_thresholdRkgCkksMulRescaleDecryptIntResidues`
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirRkgCkksMulRescaleDecryptIntResidues`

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
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM

/-! ### 1. Native Threshold and Shamir CKKS Pipelines -/

/-- Native centered integer phase output for additive `n`-of-`n` threshold CKKS decryption,
applying `valMinAbsResidue q` to `combineResidues`. -/
@[expose] def thresholdCkksDecryptIntResidues (d q : ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℤ :=
  (combineResidues d q ct partials).map (valMinAbsResidue q)

/-- Native centered integer phase output for `(k + 1)`-of-`n` Shamir threshold CKKS decryption,
applying `valMinAbsResidue q` to `shamirCombineResidues` (binary `coalition` capped via
`min · n`). -/
@[expose] def shamirCkksDecryptIntResidues (d q n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (partials : List (List ℕ)) : List ℤ :=
  (shamirCombineResidues d q n coalition ct partials).map (valMinAbsResidue q)

/-- End-to-end additive `n`-of-`n` collective-key BSGS diagonal linear transform and centered
integer CKKS decryption phase, reusing `thresholdBsgsDiagCombineResidues` at `scale = 1`. -/
@[expose] def thresholdBsgsDiagCKKSDecryptIntResidues (d q b ℓ : ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  (thresholdBsgsDiagCombineResidues d q b ℓ 1 ks diagPts ct shares eSm).map (valMinAbsResidue q)

/-- End-to-end `(k + 1)`-of-`n` Shamir collective-key BSGS diagonal linear transform and centered
integer CKKS decryption phase (binary `coalition` capped via `min · n`). -/
@[expose] def shamirBsgsDiagCKKSDecryptIntResidues (d q n b ℓ : ℕ) (coalition : List ℕ)
    (ks : CollectiveBsgsKeysResidues) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  let ctOut := bsgsDiagResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q ks.aBaby ks.babyShares)
    (collectiveAutKeyFamilyResidues d q ks.aGiant ks.giantShares) diagPts ct
  shamirCkksDecryptIntResidues d q n coalition ctOut (shamirPartialsZip d q n 1 ctOut shares eSm)

/-- End-to-end additive `n`-of-`n` collective-key `totalSumsCt` aggregation and centered integer
CKKS decryption phase (reusing `collectiveAutKeyFamilyResidues` and `totalSumsCtResidues`). -/
@[expose] def thresholdTotalSumCKKSDecryptIntResidues (d q b ℓ : ℕ)
    (aRot : List (List (List ℕ))) (rotShares : List (List (List (List ℕ × List ℕ))))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  let ctOut := totalSumsCtResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q aRot rotShares) ct
  thresholdCkksDecryptIntResidues d q ctOut (additivePartialsZip d q 1 ctOut shares eSm)

/-- End-to-end `(k + 1)`-of-`n` Shamir collective-key `totalSumsCt` aggregation and centered
integer CKKS decryption phase (binary `coalition` capped via `min · n`). -/
@[expose] def shamirTotalSumCKKSDecryptIntResidues (d q n b ℓ : ℕ) (coalition : List ℕ)
    (aRot : List (List (List ℕ))) (rotShares : List (List (List (List ℕ × List ℕ))))
    (ct : List ℕ × List ℕ) (shares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  let ctOut := totalSumsCtResidues d q b ℓ
    (collectiveAutKeyFamilyResidues d q aRot rotShares) ct
  shamirCkksDecryptIntResidues d q n coalition ctOut (shamirPartialsZip d q n 1 ctOut shares eSm)

/-- End-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`),
`CKKS.ckksMulRescaleResidues` (mod `q` to mod `q'`), and additive `n`-of-`n` centered integer CKKS
decryption using independent mod-`q'` `sOutShares`. -/
@[expose] def thresholdRkgCkksMulRescaleDecryptIntResidues (d q q' ℓ b : ℕ)
    (shares : CollectiveRkgShares) (ct₁ ct₂ : List ℕ × List ℕ)
    (sOutShares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ctOut := CKKS.ckksMulRescaleResidues d q q' b ℓ rlk ct₁ ct₂
  thresholdCkksDecryptIntResidues d q' ctOut (additivePartialsZip d q' 1 ctOut sOutShares eSm)

/-- End-to-end 1-round `collectivePK`, 2-round collective `RKG` (`η = 1`),
`CKKS.ckksMulRescaleResidues` (mod `q` to mod `q'`), and `(k + 1)`-of-`n` Shamir centered integer
CKKS decryption using independent mod-`q'` `shamirShares` (binary `coalition` capped via
`min · n`). -/
@[expose] def shamirRkgCkksMulRescaleDecryptIntResidues (d q q' ℓ b n : ℕ) (coalition : List ℕ)
    (shares : CollectiveRkgShares) (ct₁ ct₂ : List ℕ × List ℕ)
    (shamirShares : List (List ℕ)) (eSm : List (List ℤ)) : List ℤ :=
  let rlk := collectiveRkgKeyResidues d q ℓ 1 b shares
  let ctOut := CKKS.ckksMulRescaleResidues d q q' b ℓ rlk ct₁ ct₂
  shamirCkksDecryptIntResidues d q' n coalition ctOut
    (shamirPartialsZip d q' n 1 ctOut shamirShares eSm)

/-! ### 2. Shared Private Helpers -/

private theorem map_valMinAbsResidue_polyResidues {d q : ℕ} [NeZero q]
    (p : Negacyclic (ZMod q) d) :
    (polyResidues p.coeffs).map (valMinAbsResidue q) = List.ofFn (centerLiftPoly p).coeffs := by
  rw [polyResidues, List.map_ofFn]
  exact congrArg List.ofFn <| funext fun i => by
    simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]

private theorem map_valMinAbsResidue_one (d : ℕ) :
    (List.replicate d 0).map (valMinAbsResidue 1) = List.replicate d 0 := by
  simp [valMinAbsResidue]

private theorem map_valMinAbsResidue_zero (d q : ℕ) :
    (List.replicate d 0).map (valMinAbsResidue q) =
      List.ofFn (centerLiftPoly (0 : Negacyclic (ZMod q) d)).coeffs :=
  List.ext_getElem (by simp) fun _ _ _ => by
    cases q <;> simp [valMinAbsResidue, coeffs_centerLiftPoly]

private theorem centerLiftPoly_mod_one {d : ℕ} (p : Negacyclic (ZMod 1) d) :
    List.replicate d 0 = List.ofFn (centerLiftPoly p).coeffs :=
  List.ext_getElem (by simp) fun _ _ _ => by
    simp [coeffs_centerLiftPoly, Subsingleton.elim _ (0 : ZMod 1)]

private theorem decode_of_intResidues_eq {d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (l : List ℤ) (p : Negacyclic ℤ d)
    (h : 2 ≤ d → Δ ≠ 0 → l = List.ofFn p.coeffs) :
    CKKS.decode hd Δ (Negacyclic.ofCoeffs fun i => l.getD i.val 0) = CKKS.decode hd Δ p := by
  by_cases hd2 : 2 ≤ d
  · by_cases hΔ : Δ = 0
    · subst hΔ
      funext j
      simp [CKKS.decode_apply]
    · have heq : (Negacyclic.ofCoeffs fun i => l.getD i.val 0) = p := by
        rw [h hd2 hΔ]
        ext i
        simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [heq]
  · funext j
    have hlt : d / 2 = 0 := by omega
    exact Fin.elim0 (hlt ▸ j)

private theorem ckksMulRescale_collective_eq {d q q' ℓ nR : ℕ} (b : ℕ)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin nR → Ciphertext d q)
    (s : Fin nR → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin nR → Fin ℓ → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    CKKS.ckksMulRescaleResidues d q q' b ℓ
      (collectiveRkgKeyResidues d q ℓ 1 b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃))
      (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)) := by
  intro pk h0 rlk
  cases q with
  | zero =>
    rw [CKKS.ckksMulRescaleResidues_zero_q,
      CKKS.rescale_eq_zero_of_le_one (Or.inl (Nat.zero_le 1))]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  | succ q0 =>
    rw [collectiveRkgKeyResidues_eq (fun _ _ _ => Nat.succ_pos q0) 1 b,
      CKKS.ckksMulRescaleResidues_eq]

private theorem shamirCombineResidues_q0_zero_body (d n : ℕ) (coalition : List ℕ)
    (partials : List (List ℕ)) :
    shamirCombineResidues d 0 n coalition (List.replicate d 0, List.replicate d 0) partials =
      List.replicate d 0 := by
  have hlsLen : (lagrangeSumResidues d 0 n coalition partials).length = d :=
    length_foldl_addResidues 0 d _ _ (by simp) fun l hl => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      simp [scaleResidues, padResidues]
  have hpad : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
    padResidues_eq_replicate_zero d 0 _ fun _ => List.eq_of_mem_replicate
  have hsc : scaleResidues 0 (Nat.factorial n ^ 2 % 0) (List.replicate d 0) =
      List.replicate d 0 :=
    List.ext_getElem (by simp [scaleResidues]) fun _ _ _ => by simp [scaleResidues]
  have hlen := length_foldl_addResidues 0 d [lagrangeSumResidues d 0 n coalition partials]
    (List.replicate d 0) (by simp) (by simpa using hlsLen)
  rw [shamirCombineResidues, hpad, hsc, combineResidues, hpad]
  refine List.ext_getElem (by
    rw [subResidues, List.length_map, List.length_zip, List.length_replicate, hlen, min_self])
    fun _ _ _ => ?_
  simp only [subResidues, List.getElem_map, List.getElem_zip, List.getElem_replicate,
    Nat.cast_zero, Int.emod_zero, zero_sub]
  exact Int.toNat_of_nonpos (by omega)

/-! ### 3. Exact Centered Integer-Phase Semantic Equivalences -/

/-- `thresholdCkksDecryptIntResidues` agrees with `List.ofFn (centerLiftPoly (combine ...)).coeffs`
over `Finset.univ` whenever `d ≠ 0 → 0 < q`. -/
theorem thresholdCkksDecryptIntResidues_eq {d q k : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct : Ciphertext d q) (partials : Fin k → Negacyclic (ZMod q) d) :
    thresholdCkksDecryptIntResidues d q (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ct partials)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [thresholdCkksDecryptIntResidues, combineResidues, subResidues, padResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    rw [thresholdCkksDecryptIntResidues, combineResidues_eq (fun _ _ => hq hd),
      map_valMinAbsResidue_polyResidues]

/-- `shamirCkksDecryptIntResidues` agrees with
`List.ofFn (centerLiftPoly (shamirCombine S ct partials)).coeffs` whenever `d ≠ 0 → 0 < q`, with
`hnodup`/`hbound` gated on `d ≠ 0 → 1 < q → S.Nonempty →` and `hS` gated on `d ≠ 0 → 1 < q →`. -/
theorem shamirCkksDecryptIntResidues_eq {d q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hq : d ≠ 0 → 0 < q)
    (hnodup : d ≠ 0 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    shamirCkksDecryptIntResidues d q n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine S ct partials)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirCkksDecryptIntResidues, shamirCombineResidues, combineResidues, subResidues,
      padResidues]
  · by_cases hq1 : q = 1
    · subst hq1
      rw [shamirCkksDecryptIntResidues, shamirCombineResidues_q1, map_valMinAbsResidue_one]
      exact centerLiftPoly_mod_one _
    · have hpos : 0 < q := hq hd
      have h1q : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hpos.ne', hq1⟩
      have : NeZero q := ⟨hpos.ne'⟩
      rw [shamirCkksDecryptIntResidues,
        shamirCombineResidues_eq (fun hd' _ => hq hd') hnodup hbound (fun hd' _ => hS hd' h1q),
        map_valMinAbsResidue_polyResidues]

/-- `thresholdBsgsDiagCKKSDecryptIntResidues` agrees with centered `combine Finset.univ` over
collective-key `bsgsDiag` and `partialScaled 1` whenever `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q`. -/
theorem thresholdBsgsDiagCKKSDecryptIntResidues_eq {m q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    (hq : ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q)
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
    thresholdBsgsDiagCKKSDecryptIntResidues (2 ^ m) q b ℓ ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (shares i) (eSm i)))).coeffs := by
  intro ks ctOut
  by_cases h0 : (n₁ = 0 ∨ n₂ = 0) ∧ n = 0
  · rcases h0 with ⟨h12, rfl⟩
    have hctR := bsgsDiagResidues_collective_zero (b := b) h12 aBaby babyShares aGiant
      giantShares diagPt ct
    have hctA : ctOut = 0 := bsgsDiag_eq_zero_of h12 _ _ _ _
    dsimp only [thresholdBsgsDiagCKKSDecryptIntResidues, thresholdBsgsDiagCombineResidues,
      combineResidues, additivePartialsZip, ks]
    rw [hctR, padResidues_eq_replicate_zero _ _ _ fun _ => List.eq_of_mem_replicate,
      List.ofFn_zero, List.zip_nil_left, List.map_nil, List.foldl_nil, subResidues_replicate_zero]
    simpa [hctA, combine] using map_valMinAbsResidue_zero (2 ^ m) q
  · have hpos : 0 < q := hq (by
      by_cases h12 : n₁ = 0 ∨ n₂ = 0
      · exact Or.inr fun hn => h0 ⟨h12, hn⟩
      · push Not at h12
        exact Or.inl h12)
    have : NeZero q := ⟨hpos.ne'⟩
    rw [thresholdBsgsDiagCKKSDecryptIntResidues,
      thresholdBsgsDiagCombineResidues_eq b 1 (fun _ => hpos),
      map_valMinAbsResidue_polyResidues]

/-- `shamirBsgsDiagCKKSDecryptIntResidues` agrees with centered `shamirCombine S` over
collective-key `bsgsDiag` and `shamirPartial n 1` whenever `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ S.Nonempty) →
0 < q`, with `hnodup`/`hbound` gated on `1 < q → S.Nonempty →` and `hS` gated on `1 < q →`. -/
theorem shamirBsgsDiagCKKSDecryptIntResidues_eq {m q n n₁ n₂ ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hq : ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ S.Nonempty) → 0 < q)
    (hnodup : 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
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
    shamirBsgsDiagCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition ks
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i)))).coeffs := by
  intro ks ctOut
  by_cases hq1 : q = 1
  · subst hq1
    dsimp only [shamirBsgsDiagCKKSDecryptIntResidues, shamirCkksDecryptIntResidues]
    rw [shamirCombineResidues_q1, map_valMinAbsResidue_one]
    exact centerLiftPoly_mod_one _
  · by_cases hq0 : q = 0
    · subst hq0
      by_cases h0 : (n₁ = 0 ∨ n₂ = 0) ∧ ¬ S.Nonempty
      · rcases h0 with ⟨h12, hne⟩
        obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
        have hctR := bsgsDiagResidues_collective_zero (b := b) h12 aBaby babyShares aGiant
          giantShares diagPt ct
        have hctA : ctOut = 0 := bsgsDiag_eq_zero_of h12 _ _ _ _
        dsimp only [shamirBsgsDiagCKKSDecryptIntResidues, shamirCkksDecryptIntResidues, ks]
        rw [hctR, shamirCombineResidues_q0_zero_body]
        simpa [hctA, shamirCombine, combine] using map_valMinAbsResidue_zero (2 ^ m) 0
      · exfalso
        have hpos : 0 < 0 := hq (by
          by_cases h12 : n₁ = 0 ∨ n₂ = 0
          · exact Or.inr (not_not.mp fun hne => h0 ⟨h12, hne⟩)
          · push Not at h12
            exact Or.inl h12)
        exact Nat.lt_irrefl 0 hpos
    · have hpos : 0 < q := Nat.pos_of_ne_zero hq0
      have h1q : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
      dsimp only [shamirBsgsDiagCKKSDecryptIntResidues, ks]
      rw [collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hpos),
        collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hpos),
        bsgsDiagResidues_eq b (fun _ _ => hpos),
        shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ctOut shares eSm]
      exact shamirCkksDecryptIntResidues_eq (fun _ => hpos) (fun _ => hnodup)
        (fun _ => hbound) (fun _ _ => hS h1q) ctOut _

/-- `thresholdTotalSumCKKSDecryptIntResidues` agrees with centered `combine Finset.univ` over
collective-key `totalSumsCt` and `partialScaled 1` whenever `0 < q`. -/
theorem thresholdTotalSumCKKSDecryptIntResidues_eq {m q n ℓ : ℕ} (b : ℕ) (hq : 0 < q)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctOut := totalSumsCt b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r)) ct
    thresholdTotalSumCKKSDecryptIntResidues (2 ^ m) q b ℓ
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rotShares r))
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (shares i) (eSm i)))).coeffs := by
  intro ctOut
  dsimp only [thresholdTotalSumCKKSDecryptIntResidues]
  rw [collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hq),
    totalSumsCtResidues_eq b (fun _ => hq),
    additivePartialsZip_eq 1 (fun _ _ _ => hq) ctOut shares eSm]
  exact thresholdCkksDecryptIntResidues_eq (fun _ => hq) ctOut _

/-- `shamirTotalSumCKKSDecryptIntResidues` agrees with centered `shamirCombine S` over
collective-key `totalSumsCt` and `shamirPartial n 1` whenever `0 < q`, with
`hnodup`/`hbound` gated on `1 < q → S.Nonempty →` and `hS` gated on `1 < q →`. -/
theorem shamirTotalSumCKKSDecryptIntResidues_eq {m q n ℓ : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hq : 0 < q)
    (hnodup : 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctOut := totalSumsCt b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r)) ct
    shamirTotalSumCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rotShares r))
        (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i)))).coeffs := by
  intro ctOut
  by_cases hq1 : q = 1
  · subst hq1
    dsimp only [shamirTotalSumCKKSDecryptIntResidues, shamirCkksDecryptIntResidues]
    rw [shamirCombineResidues_q1, map_valMinAbsResidue_one]
    exact centerLiftPoly_mod_one _
  · have h1q : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq.ne', hq1⟩
    dsimp only [shamirTotalSumCKKSDecryptIntResidues]
    rw [collectiveAutKeyFamilyResidues_eq (fun _ _ _ _ => hq),
      totalSumsCtResidues_eq b (fun _ => hq),
      shamirPartialsZip_eq 1 (fun _ _ _ => hq) ctOut shares eSm]
    exact shamirCkksDecryptIntResidues_eq (fun _ => hq) (fun _ => hnodup)
      (fun _ => hbound) (fun _ _ => hS h1q) ctOut _

/-- `thresholdRkgCkksMulRescaleDecryptIntResidues` agrees with centered `combine Finset.univ` over
collective-RKG `CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)` and independent mod-`q'` `sOut`
shares whenever `d ≠ 0 → n ≠ 0 → 0 < q'` (no `q` guard, since `q = 0` collapses both sides to
`0`). -/
theorem thresholdRkgCkksMulRescaleDecryptIntResidues_eq {d q q' ℓ nR n : ℕ} (b : ℕ)
    (hq' : d ≠ 0 → n ≠ 0 → 0 < q')
    (a : Negacyclic (ZMod q) d) (pkShares : Fin nR → Ciphertext d q)
    (s : Fin nR → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin nR → Fin ℓ → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q)
    (sOut : Fin n → Negacyclic (ZMod q') d) (eSm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)
    thresholdRkgCkksMulRescaleDecryptIntResidues d q q' ℓ b
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (ctResidues ct₁) (ctResidues ct₂)
        (List.ofFn fun i => polyResidues (sOut i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (sOut i) (eSm i)))).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hd : d = 0
  · subst hd
    simp [thresholdRkgCkksMulRescaleDecryptIntResidues, thresholdCkksDecryptIntResidues,
      combineResidues, subResidues, padResidues]
  · by_cases h0 : q' = 0 ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩
      dsimp only [thresholdRkgCkksMulRescaleDecryptIntResidues, thresholdCkksDecryptIntResidues,
        combineResidues, additivePartialsZip, ctOut]
      rw [ckksMulRescale_collective_eq b a pkShares s u e₀ e₁ rr e₂ e₃ ct₁ ct₂,
        CKKS.rescale_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)),
        show (⟨0, 0⟩ : Ciphertext d 0) = 0 from rfl, ctResidues_zero,
        padResidues_eq_replicate_zero d 0 _ fun _ => List.eq_of_mem_replicate,
        List.ofFn_zero, List.zip_nil_left, List.map_nil, List.foldl_nil, subResidues_replicate_zero]
      simpa [combine] using map_valMinAbsResidue_zero d 0
    · have hpos' : 0 < q' := by
        by_cases hn : n = 0
        · exact Nat.pos_of_ne_zero fun hq0 => h0 ⟨hq0, hn⟩
        · exact hq' hd hn
      dsimp only [thresholdRkgCkksMulRescaleDecryptIntResidues]
      rw [ckksMulRescale_collective_eq b a pkShares s u e₀ e₁ rr e₂ e₃ ct₁ ct₂,
        additivePartialsZip_eq 1 (fun _ _ _ => hpos') ctOut sOut eSm]
      exact thresholdCkksDecryptIntResidues_eq (fun _ => hpos') ctOut _

/-- `shamirRkgCkksMulRescaleDecryptIntResidues` agrees with centered `shamirCombine S` over
collective-RKG `CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)` and independent mod-`q'` `sh`
shares whenever `d ≠ 0 → S.Nonempty → 0 < q'` (no `q` guard), with `hnodup`/`hbound` gated on
`d ≠ 0 → 1 < q' → S.Nonempty →` and `hS` gated on `d ≠ 0 → 1 < q' →`. -/
theorem shamirRkgCkksMulRescaleDecryptIntResidues_eq {d q q' ℓ nR n : ℕ} (b : ℕ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hq' : d ≠ 0 → S.Nonempty → 0 < q')
    (hnodup : d ≠ 0 → 1 < q' → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < q' → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < q' → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin nR → Ciphertext d q)
    (s : Fin nR → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin nR → Fin ℓ → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q)
    (sh : Fin n → Negacyclic (ZMod q') d) (eSm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)
    shamirRkgCkksMulRescaleDecryptIntResidues d q q' ℓ b n coalition
        (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
        (ctResidues ct₁) (ctResidues ct₂)
        (List.ofFn fun i => polyResidues (sh i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine S ctOut
        (fun i => shamirPartial n 1 ctOut (sh i) (eSm i)))).coeffs := by
  intro pk h0 rlk ctOut
  by_cases hd : d = 0
  · subst hd
    simp [shamirRkgCkksMulRescaleDecryptIntResidues, shamirCkksDecryptIntResidues,
      shamirCombineResidues, combineResidues, subResidues, padResidues]
  · by_cases hq1 : q' = 1
    · subst hq1
      dsimp only [shamirRkgCkksMulRescaleDecryptIntResidues, shamirCkksDecryptIntResidues]
      rw [shamirCombineResidues_q1, map_valMinAbsResidue_one]
      exact centerLiftPoly_mod_one _
    · by_cases hq0 : q' = 0
      · subst hq0
        by_cases hne : S.Nonempty
        · exact absurd (hq' hd hne) (Nat.lt_irrefl 0)
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
          dsimp only [shamirRkgCkksMulRescaleDecryptIntResidues, shamirCkksDecryptIntResidues,
            ctOut]
          rw [ckksMulRescale_collective_eq b a pkShares s u e₀ e₁ rr e₂ e₃ ct₁ ct₂,
            CKKS.rescale_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)),
            show (⟨0, 0⟩ : Ciphertext d 0) = 0 from rfl, ctResidues_zero,
            shamirCombineResidues_q0_zero_body]
          simpa [shamirCombine, combine] using map_valMinAbsResidue_zero d 0
      · have hpos' : 0 < q' := Nat.pos_of_ne_zero hq0
        have h1q' : 1 < q' := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
        dsimp only [shamirRkgCkksMulRescaleDecryptIntResidues]
        rw [ckksMulRescale_collective_eq b a pkShares s u e₀ e₁ rr e₂ e₃ ct₁ ct₂,
          shamirPartialsZip_eq 1 (fun _ _ _ => hpos') ctOut sh eSm]
        exact shamirCkksDecryptIntResidues_eq (fun _ => hpos') hnodup hbound
          (fun hd' _ => hS hd' h1q') ctOut _

/-! ### 4. Direct `CKKS.decode` Bridges -/

/-- Applying `CKKS.decode` to `thresholdCkksDecryptIntResidues` recovers `ckksDecrypt` exactly
whenever `2 ≤ d → Δ ≠ 0 → 0 < q`. -/
theorem decode_thresholdCkksDecryptIntResidues_eq {d q k : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (hq : 2 ≤ d → Δ ≠ 0 → 0 < q) (ct : Ciphertext d q)
    (partials : Fin k → Negacyclic (ZMod q) d) :
    CKKS.decode hd Δ (Negacyclic.ofCoeffs fun i =>
        (thresholdCkksDecryptIntResidues d q (ctResidues ct)
          (List.ofFn fun i => polyResidues (partials i).coeffs)).getD i.val 0) =
      ckksDecrypt hd Δ Finset.univ ct partials := by
  rw [ckksDecrypt_eq]
  exact decode_of_intResidues_eq hd Δ _ _ fun hd2 hΔ =>
    thresholdCkksDecryptIntResidues_eq (fun _ => hq hd2 hΔ) ct partials

/-- Applying `CKKS.decode` at scale `(n!) ^ 2 * Δ` to `shamirCkksDecryptIntResidues` recovers
`ckksShamirDecrypt` exactly whenever `2 ≤ d → Δ ≠ 0 → 0 < q`, with coalition guards gated on
`2 ≤ d → Δ ≠ 0 → 1 < q →`. -/
theorem decode_shamirCkksDecryptIntResidues_eq {d q n : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hq : 2 ≤ d → Δ ≠ 0 → 0 < q)
    (hnodup : 2 ≤ d → Δ ≠ 0 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : 2 ≤ d → Δ ≠ 0 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 2 ≤ d → Δ ≠ 0 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) (Negacyclic.ofCoeffs fun i =>
        (shamirCkksDecryptIntResidues d q n coalition (ctResidues ct)
          (List.ofFn fun i => polyResidues (partials i).coeffs)).getD i.val 0) =
      ckksShamirDecrypt hd Δ S ct partials := by
  rw [ckksShamirDecrypt_eq]
  exact decode_of_intResidues_eq hd _ _ _ fun hd2 hΔ' =>
    have hΔ : Δ ≠ 0 := right_ne_zero_of_mul hΔ'
    shamirCkksDecryptIntResidues_eq (fun _ => hq hd2 hΔ) (fun _ => hnodup hd2 hΔ)
      (fun _ => hbound hd2 hΔ) (fun _ => hS hd2 hΔ) ct partials

/-- Applying `CKKS.decode` to `thresholdBsgsDiagCKKSDecryptIntResidues` recovers `ckksDecrypt` over
collective-key `bsgsDiag` whenever `m ≠ 0 → Δ ≠ 0 → ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q`. -/
theorem decode_thresholdBsgsDiagCKKSDecryptIntResidues_eq {m q n n₁ n₂ ℓ : ℕ} (b : ℕ) (Δ : ℝ)
    (hq : m ≠ 0 → Δ ≠ 0 → ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q)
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
    CKKS.decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (thresholdBsgsDiagCKKSDecryptIntResidues (2 ^ m) q b ℓ ks
          (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
          (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (shares i) (eSm i)) := by
  intro ks ctOut
  rw [ckksDecrypt_eq]
  refine decode_of_intResidues_eq _ Δ _ _ fun hd2 hΔ => ?_
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hd2
  exact thresholdBsgsDiagCKKSDecryptIntResidues_eq b (hq hm hΔ) aBaby babyShares aGiant
    giantShares diagPt ct shares eSm

/-- Applying `CKKS.decode` at scale `(n!) ^ 2 * Δ` to `shamirBsgsDiagCKKSDecryptIntResidues`
recovers `ckksShamirDecrypt` over collective-key `bsgsDiag`, with guards gated on
`m ≠ 0 → Δ ≠ 0 →`. -/
theorem decode_shamirBsgsDiagCKKSDecryptIntResidues_eq {m q n n₁ n₂ ℓ : ℕ} (b : ℕ) (Δ : ℝ)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hq : m ≠ 0 → Δ ≠ 0 → ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ S.Nonempty) → 0 < q)
    (hnodup : m ≠ 0 → Δ ≠ 0 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : m ≠ 0 → Δ ≠ 0 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : m ≠ 0 → Δ ≠ 0 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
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
    CKKS.decode (pow_ne_zero m two_ne_zero) (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (Negacyclic.ofCoeffs fun i =>
          (shamirBsgsDiagCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition ks
            (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
            (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
            (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i)) := by
  intro ks ctOut
  rw [ckksShamirDecrypt_eq]
  refine decode_of_intResidues_eq _ _ _ _ fun hd2 hΔ' => ?_
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hd2
  have hΔ : Δ ≠ 0 := right_ne_zero_of_mul hΔ'
  exact shamirBsgsDiagCKKSDecryptIntResidues_eq b (hq hm hΔ) (hnodup hm hΔ) (hbound hm hΔ)
    (hS hm hΔ) aBaby babyShares aGiant giantShares diagPt ct shares eSm

/-- Applying `CKKS.decode` to `thresholdTotalSumCKKSDecryptIntResidues` recovers `ckksDecrypt` over
collective-key `totalSumsCt` whenever `m ≠ 0 → Δ ≠ 0 → 0 < q`. -/
theorem decode_thresholdTotalSumCKKSDecryptIntResidues_eq {m q n ℓ : ℕ} (b : ℕ) (Δ : ℝ)
    (hq : m ≠ 0 → Δ ≠ 0 → 0 < q)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctOut := totalSumsCt b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r)) ct
    CKKS.decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (thresholdTotalSumCKKSDecryptIntResidues (2 ^ m) q b ℓ
          (List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs)
          (List.ofFn fun r => kskFamilyResidues (rotShares r))
          (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (shares i) (eSm i)) := by
  intro ctOut
  rw [ckksDecrypt_eq]
  refine decode_of_intResidues_eq _ Δ _ _ fun hd2 hΔ => ?_
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hd2
  exact thresholdTotalSumCKKSDecryptIntResidues_eq b (hq hm hΔ) aRot rotShares ct shares eSm

/-- Applying `CKKS.decode` at scale `(n!) ^ 2 * Δ` to `shamirTotalSumCKKSDecryptIntResidues`
recovers `ckksShamirDecrypt` over collective-key `totalSumsCt`, with guards gated on
`m ≠ 0 → Δ ≠ 0 →`. -/
theorem decode_shamirTotalSumCKKSDecryptIntResidues_eq {m q n ℓ : ℕ} (b : ℕ) (Δ : ℝ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hq : m ≠ 0 → Δ ≠ 0 → 0 < q)
    (hnodup : m ≠ 0 → Δ ≠ 0 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : m ≠ 0 → Δ ≠ 0 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : m ≠ 0 → Δ ≠ 0 → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q)
    (shares : Fin n → Negacyclic (ZMod q) (2 ^ m)) (eSm : Fin n → Negacyclic ℤ (2 ^ m)) :
    let ctOut := totalSumsCt b ℓ (fun r => collectiveAutKey (aRot r) (rotShares r)) ct
    CKKS.decode (pow_ne_zero m two_ne_zero) (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (Negacyclic.ofCoeffs fun i =>
          (shamirTotalSumCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition
            (List.ofFn fun r => List.ofFn fun j => polyResidues (aRot r j).coeffs)
            (List.ofFn fun r => kskFamilyResidues (rotShares r))
            (ctResidues ct) (List.ofFn fun i => polyResidues (shares i).coeffs)
            (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (eSm i)) := by
  intro ctOut
  rw [ckksShamirDecrypt_eq]
  refine decode_of_intResidues_eq _ _ _ _ fun hd2 hΔ' => ?_
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hd2
  have hΔ : Δ ≠ 0 := right_ne_zero_of_mul hΔ'
  exact shamirTotalSumCKKSDecryptIntResidues_eq b (hq hm hΔ) (hnodup hm hΔ) (hbound hm hΔ)
    (hS hm hΔ) aRot rotShares ct shares eSm

/-- Applying `CKKS.decode` to `thresholdRkgCkksMulRescaleDecryptIntResidues` recovers `ckksDecrypt`
over collective-RKG `CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)` whenever
`2 ≤ d → Δ ≠ 0 → n ≠ 0 → 0 < q'` (no `q` guard). -/
theorem decode_thresholdRkgCkksMulRescaleDecryptIntResidues_eq {d q q' ℓ nR n : ℕ}
    (hd : d ≠ 0) (b : ℕ) (Δ : ℝ) (hq' : 2 ≤ d → Δ ≠ 0 → n ≠ 0 → 0 < q')
    (a : Negacyclic (ZMod q) d) (pkShares : Fin nR → Ciphertext d q)
    (s : Fin nR → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin nR → Fin ℓ → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q)
    (sOut : Fin n → Negacyclic (ZMod q') d) (eSm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)
    CKKS.decode hd Δ (Negacyclic.ofCoeffs fun i =>
        (thresholdRkgCkksMulRescaleDecryptIntResidues d q q' ℓ b
          (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
          (ctResidues ct₁) (ctResidues ct₂)
          (List.ofFn fun i => polyResidues (sOut i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksDecrypt hd Δ Finset.univ ctOut (fun i => partialScaled 1 ctOut (sOut i) (eSm i)) := by
  intro pk h0 rlk ctOut
  rw [ckksDecrypt_eq]
  exact decode_of_intResidues_eq hd Δ _ _ fun hd2 hΔ =>
    thresholdRkgCkksMulRescaleDecryptIntResidues_eq b (fun _ => hq' hd2 hΔ) a pkShares s u e₀ e₁
      rr e₂ e₃ ct₁ ct₂ sOut eSm

/-- Applying `CKKS.decode` at scale `(n!) ^ 2 * Δ` to `shamirRkgCkksMulRescaleDecryptIntResidues`
recovers `ckksShamirDecrypt` over collective-RKG `CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)`
whenever `2 ≤ d → Δ ≠ 0 → S.Nonempty → 0 < q'` (no `q` guard), with coalition guards gated on
`2 ≤ d → Δ ≠ 0 → 1 < q' →`. -/
theorem decode_shamirRkgCkksMulRescaleDecryptIntResidues_eq {d q q' ℓ nR n : ℕ}
    (hd : d ≠ 0) (b : ℕ) (Δ : ℝ) {coalition : List ℕ} {S : Finset (Fin n)}
    (hq' : 2 ≤ d → Δ ≠ 0 → S.Nonempty → 0 < q')
    (hnodup : 2 ≤ d → Δ ≠ 0 → 1 < q' → S.Nonempty → coalition.Nodup)
    (hbound : 2 ≤ d → Δ ≠ 0 → 1 < q' → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : 2 ≤ d → Δ ≠ 0 → 1 < q' → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin nR → Ciphertext d q)
    (s : Fin nR → Negacyclic (ZMod q) d)
    (u e₀ e₁ rr e₂ e₃ : Fin nR → Fin ℓ → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q)
    (sh : Fin n → Negacyclic (ZMod q') d) (eSm : Fin n → Negacyclic ℤ d) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound1Share 1 b pk (s i) (u i) (e₀ i) (e₁ i)
    let rlk := sumKeySwitchKeys fun i : Fin nR =>
      rkgRound2Share 1 pk h0 (s i) (rr i) (e₂ i) (e₃ i)
    let ctOut := CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)
    CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) (Negacyclic.ofCoeffs fun i =>
        (shamirRkgCkksMulRescaleDecryptIntResidues d q q' ℓ b n coalition
          (collectiveRkgSharesResidues a pkShares s u e₀ e₁ rr e₂ e₃)
          (ctResidues ct₁) (ctResidues ct₂)
          (List.ofFn fun i => polyResidues (sh i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD i.val 0) =
      ckksShamirDecrypt hd Δ S ctOut (fun i => shamirPartial n 1 ctOut (sh i) (eSm i)) := by
  intro pk h0 rlk ctOut
  rw [ckksShamirDecrypt_eq]
  exact decode_of_intResidues_eq hd _ _ _ fun hd2 hΔ' =>
    have hΔ : Δ ≠ 0 := right_ne_zero_of_mul hΔ'
    shamirRkgCkksMulRescaleDecryptIntResidues_eq b (fun _ => hq' hd2 hΔ) (fun _ => hnodup hd2 hΔ)
      (fun _ => hbound hd2 hΔ) (fun _ => hS hd2 hΔ) a pkShares s u e₀ e₁ rr e₂ e₃ ct₁ ct₂ sh eSm

/-! ### 5. End-to-End Approximate Decode Error Bounds -/

/-- End-to-end approximate decode error bound for `thresholdCkksDecryptIntResidues` over
`Finset.univ` (`0 < q` follows from `hnowrap`). -/
theorem decode_thresholdCkksDecryptIntResidues_error_le {d q n B_e B_sm : ℕ}
    (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hnowrap : ∀ r : Fin d, |((m + e - ∑ i : Fin n, e_sm i).coeffs r : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let partials := fun i => partialScaled 1 ct (s_share i) (e_sm i)
    ‖CKKS.decode hd Δ (Negacyclic.ofCoeffs fun r =>
        (thresholdCkksDecryptIntResidues d q (ctResidues ct)
          (List.ofFn fun i => polyResidues (partials i).coeffs)).getD r.val 0) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ := by
  intro partials
  have hq : 0 < q := by
    have h0 := (abs_nonneg _).trans_lt (hnowrap ⟨0, Nat.pos_of_ne_zero hd⟩)
    exact_mod_cast (by linarith : (0 : ℝ) < q)
  rw [congrFun (decode_thresholdCkksDecryptIntResidues_eq hd Δ (fun _ _ => hq) ct partials) j]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    ckks_decrypt_approx_error_of_sum hd hΔ Finset.univ s s_share hs ct m e e_sm target hphase
      hm he (fun i _ r => hsm i r) hnowrap j

/-- End-to-end `(n!) ^ 2`-canceled approximate decode error bound for
`shamirCkksDecryptIntResidues` (`S.Nonempty` follows from `hS_card`; `2 ≤ d` follows from `j`). -/
theorem decode_shamirCkksDecryptIntResidues_error_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    {coalition : List ℕ} {S : Finset (Fin n)} (hS_card : k + 1 ≤ S.card)
    (hnodup : coalition.Nodup) (hbound : ∀ i ∈ coalition, i < n)
    (hS_mem : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let partials := fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)
    ‖CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) (Negacyclic.ofCoeffs fun l =>
        (shamirCkksDecryptIntResidues d q n coalition (ctResidues ct)
          (List.ofFn fun i => polyResidues (partials i).coeffs)).getD l.val 0) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  intro partials
  have hq : 0 < q := (Fact.out : q.Prime).pos
  rw [congrFun (decode_shamirCkksDecryptIntResidues_eq hd Δ (fun _ _ => hq)
    (fun _ _ _ _ => hnodup) (fun _ _ _ _ => hbound) (fun _ _ _ => hS_mem) ct partials) j]
  exact ckks_shamir_decrypt_approx_error_le hkn hnq hd hΔ S hS_card r s ct m e e_sm target
    hphase hm he hsm hnowrap j

/-- End-to-end approximate decode error bound for `thresholdBsgsDiagCKKSDecryptIntResidues`
chaining `threshold_bsgsDiag_ckksDecrypt_error_le` (`0 < q` follows from `hnowrap`). -/
theorem decode_thresholdBsgsDiagCKKSDecryptIntResidues_error_le {m q n n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (b ℓ B_e B_sm : ℕ) (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (eBaby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (aBaby j) (s_share i) (fun k => castPoly (eBaby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(eBaby i j k).coeffs l| ≤ (B_e : ℤ))
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (eGiant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (aGiant j) (s_share i) (fun k => castPoly (eGiant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(eGiant i j k).coeffs l| ≤ (B_e : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (eSm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly (msg + err))
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err)
    (hsm : ∀ i : Fin n, ∀ l : Fin (2 ^ m), |(eSm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2),
      (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err j +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun k => polyResidues (aBaby j k).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun k => polyResidues (aGiant j k).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    ‖CKKS.decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun l =>
        (thresholdBsgsDiagCKKSDecryptIntResidues (2 ^ m) q b ℓ ks
          (List.ofFn fun i => List.ofFn fun j => List.ofFn (preDiag i j).coeffs)
          (ctResidues ct) (List.ofFn fun i => polyResidues (s_share i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD l.val 0) r -
      M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) r‖ ≤
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err r +
        ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ks
  have hm : 1 ≤ m := by
    by_contra h0
    have : 2 ^ m / 2 = 0 := by
      have : m = 0 := by omega
      simp [this]
    exact Fin.elim0 (this ▸ r)
  have ⟨hn₁, hn₂⟩ : 0 < n₁ ∧ 0 < n₂ :=
    ⟨Nat.pos_of_mul_pos_left (hn ▸ Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)),
      Nat.pos_of_mul_pos_right (hn ▸ Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide))⟩
  have hq_pos : 0 < q := by
    have hbd_nn := CKKS.bsgsDiagApproxErrBound_nonneg hn b ℓ (n * B_e) M_target
      (r := r) ((norm_nonneg _).trans (happrox ⟨0, hn₂⟩ ⟨0, hn₁⟩ r))
      (fun _ => (norm_nonneg _).trans (hmsg r)) (fun _ => (norm_nonneg _).trans (hBerr r))
    have hsum_nn : 0 ≤ (∑ c : Fin (2 ^ m / 2), ‖M_target r c‖) * B_msg :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hmsg r))
    have hsm_nn : (0 : ℝ) ≤ (n : ℝ) * (B_sm : ℝ) := by positivity
    exact_mod_cast (by linarith [hnowrap r, hbd_nn, hsum_nn, hsm_nn] : (0 : ℝ) < q)
  rw [congrFun (decode_thresholdBsgsDiagCKKSDecryptIntResidues_eq b Δ (fun _ _ _ => hq_pos)
    aBaby babyShares aGiant giantShares preDiag ct s_share eSm) r]
  exact threshold_bsgsDiag_ckksDecrypt_error_le hn hΔ b ℓ B_e B_sm hq s_share aBaby babyShares
    eBaby hshares_baby he_baby aGiant giantShares eGiant hshares_giant he_giant preDiag M_target
    happrox ct msg err eSm hph hmsg hBerr hsm hnowrap r

/-- End-to-end approximate decode error bound for `shamirBsgsDiagCKKSDecryptIntResidues`
chaining `shamir_bsgsDiag_ckksDecrypt_error_le`. -/
theorem decode_shamirBsgsDiagCKKSDecryptIntResidues_error_le {m q k n n₁ n₂ : ℕ} [Fact q.Prime]
    (hn : n₂ * n₁ = 2 ^ m / 2) (hkn : k < n) (hnq : n < q)
    {Δ : ℝ} (hΔ : 0 < Δ) {coalition : List ℕ} {S : Finset (Fin n)} (hS : k + 1 ≤ S.card)
    (hnodup : coalition.Nodup) (hbound : ∀ i ∈ coalition, i < n)
    (hS_mem : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (r_sh : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (b ℓ B_e B_sm : ℕ) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (aBaby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (eBaby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (aBaby j) (s_share i) (fun l => castPoly (eBaby i j l)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ l idx, |(eBaby i j l).coeffs idx| ≤ (B_e : ℤ))
    (aGiant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (eGiant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (aGiant j) (s_share i) (fun l => castPoly (eGiant i j l)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ l idx, |(eGiant i j l).coeffs idx| ≤ (B_e : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) idx -
        M_target (idx - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (idx + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (eSm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly (msg + err))
    (hmsg : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg idx‖ ≤ B_msg)
    (hBerr : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err idx‖ ≤ B_err)
    (hsm : ∀ i ∈ S, ∀ l : Fin (2 ^ m), |(eSm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2),
      ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err j) +
        ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (idx : Fin (2 ^ m / 2)) :
    let ks : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun l => polyResidues (aBaby j l).coeffs,
       List.ofFn fun j => kskFamilyResidues (babyShares j),
       List.ofFn fun j => List.ofFn fun l => polyResidues (aGiant j l).coeffs,
       List.ofFn fun j => kskFamilyResidues (giantShares j)⟩
    let sh := shamirShare hkn hnq r_sh (∑ j, s_share j)
    ‖CKKS.decode (pow_ne_zero m two_ne_zero) (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (Negacyclic.ofCoeffs fun l =>
          (shamirBsgsDiagCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition ks
            (List.ofFn fun i => List.ofFn fun j => List.ofFn (preDiag i j).coeffs)
            (ctResidues ct) (List.ofFn fun i => polyResidues (sh i).coeffs)
            (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD l.val 0) idx -
      M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) idx‖ ≤
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err idx +
        ((2 ^ m : ℕ) : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ks sh
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  rw [congrFun (decode_shamirBsgsDiagCKKSDecryptIntResidues_eq b Δ
    (fun _ _ _ => hq_pos) (fun _ _ _ _ => hnodup) (fun _ _ _ _ => hbound) (fun _ _ _ => hS_mem)
    aBaby babyShares aGiant giantShares preDiag ct sh eSm) idx]
  exact shamir_bsgsDiag_ckksDecrypt_error_le hn hkn hnq hΔ S hS r_sh b ℓ B_e B_sm hq s_share
    aBaby babyShares eBaby hshares_baby he_baby aGiant giantShares eGiant hshares_giant he_giant
    preDiag M_target happrox ct msg err eSm hph hmsg hBerr hsm hnowrap idx

/-- End-to-end approximate decode error bound for `thresholdTotalSumCKKSDecryptIntResidues`
chaining `threshold_ckksTotalSums_decrypt_error_le` (`0 < q` follows from `hnowrap`). -/
theorem decode_thresholdTotalSumCKKSDecryptIntResidues_error_le {m q n b ℓ B_e B_sm : ℕ}
    {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (eRot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare 1 b
      (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val))
      (aRot r) (s i) (fun j => castPoly (eRot r i j)))
    (he_rot : ∀ r i j idx, |(eRot r i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (eSm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in)
    (hsm : ∀ i idx, |(eSm i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in + ((n * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖CKKS.decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun idx =>
        (thresholdTotalSumCKKSDecryptIntResidues (2 ^ m) q b ℓ
          (List.ofFn fun r => List.ofFn fun l => polyResidues (aRot r l).coeffs)
          (List.ofFn fun r => kskFamilyResidues (rotShares r))
          (ctResidues ct) (List.ofFn fun i => polyResidues (s i).coeffs)
          (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD idx.val 0) j -
        ∑ r : Fin (2 ^ m / 2), z r‖ ≤
      (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in +
        (2 ^ m : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ := by
  have hq_pos : 0 < q := by
    have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hE j)
    have herr : 0 ≤ ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in := by
      unfold ckksTotalSumsErr
      positivity
    have : (0 : ℝ) < (q : ℝ) / 2 := lt_of_le_of_lt (by positivity) hnowrap
    exact_mod_cast (by linarith : (0 : ℝ) < q)
  rw [congrFun (decode_thresholdTotalSumCKKSDecryptIntResidues_eq b Δ (fun _ _ => hq_pos)
    aRot rotShares ct s eSm) j]
  exact threshold_ckksTotalSums_decrypt_error_le hΔ hq s aRot eRot rotShares hrot he_rot ct v_in z
    eSm hph hE hsm hnowrap j

/-- End-to-end approximate decode error bound for `shamirTotalSumCKKSDecryptIntResidues`
chaining `shamir_ckksTotalSums_decrypt_error_le`. -/
theorem decode_shamirTotalSumCKKSDecryptIntResidues_error_le {m q k n b ℓ B_e B_sm : ℕ}
    [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    {coalition : List ℕ} {S : Finset (Fin n)} (hS : k + 1 ≤ S.card)
    (hnodup : coalition.Nodup) (hbound : ∀ i ∈ coalition, i < n)
    (hS_mem : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (aRot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (eRot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ j' i, rotShares j' i = collectiveAutKeyShare 1 b
      (Nat.powMod 5 (2 ^ j'.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ j'.val))
      (aRot j') (s i) (fun l => castPoly (eRot j' i l)))
    (he_rot : ∀ j' i l idx, |(eRot j' i l).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (eSm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v_in)
    (hE : ∀ j', ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j' - (Δ : ℂ) * z j'‖ ≤ E_in)
    (hsm : ∀ i ∈ S, ∀ idx, |(eSm i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        (Δ * ‖∑ r' : Fin (2 ^ m / 2), z r'‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in) +
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let sh := shamirShare hkn hnq r (∑ i : Fin n, s i)
    ‖CKKS.decode (pow_ne_zero m two_ne_zero) (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (Negacyclic.ofCoeffs fun idx =>
          (shamirTotalSumCKKSDecryptIntResidues (2 ^ m) q n b ℓ coalition
            (List.ofFn fun j' => List.ofFn fun l => polyResidues (aRot j' l).coeffs)
            (List.ofFn fun j' => kskFamilyResidues (rotShares j'))
            (ctResidues ct) (List.ofFn fun i => polyResidues (sh i).coeffs)
            (List.ofFn fun i => List.ofFn (eSm i).coeffs)).getD idx.val 0) j -
        ∑ r' : Fin (2 ^ m / 2), z r'‖ ≤
      (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in +
        (2 ^ m : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  intro sh
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  rw [congrFun (decode_shamirTotalSumCKKSDecryptIntResidues_eq b Δ
    (fun _ _ => hq_pos) (fun _ _ _ _ => hnodup) (fun _ _ _ _ => hbound) (fun _ _ _ => hS_mem)
    aRot rotShares ct sh eSm) j]
  exact shamir_ckksTotalSums_decrypt_error_le hkn hnq hΔ hq s r S hS aRot eRot rotShares hrot
    he_rot ct v_in z eSm hph hE hsm hnowrap j

/-! ### 6. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

/-- `thresholdCkksDecryptIntResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdCkksDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ} {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => thresholdCkksDecryptIntResidues (d x) (q x) (ct x) (partials x))
      enc (encList encIntBin) := by
  unfold thresholdCkksDecryptIntResidues
  realize_ppt

/-- `shamirCkksDecryptIntResidues` is computable in uniform polynomial time with unary `d, n` and
binary `q`, `coalition`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_shamirCkksDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirCkksDecryptIntResidues (d x) (q x) (n x) (coalition x) (ct x) (partials x))
      enc (encList encIntBin) := by
  unfold shamirCkksDecryptIntResidues
  realize_ppt

/-- `thresholdBsgsDiagCKKSDecryptIntResidues` is computable in uniform polynomial time with unary
`d` and binary `q`, `b`, `ℓ`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdBsgsDiagCKKSDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q b ℓ : α → ℕ} {ks : α → CollectiveBsgsKeysResidues}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdBsgsDiagCKKSDecryptIntResidues (d x) (q x) (b x) (ℓ x) (ks x)
        (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encIntBin) := by
  unfold thresholdBsgsDiagCKKSDecryptIntResidues
  realize_ppt

/-- `shamirBsgsDiagCKKSDecryptIntResidues` is computable in uniform polynomial time with unary
`d, n` and binary `q`, `b`, `ℓ`, `coalition`, `ks`, `diagPts`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBsgsDiagCKKSDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q n b ℓ : α → ℕ} {coalition : α → List ℕ}
    {ks : α → CollectiveBsgsKeysResidues} {diagPts : α → List (List (List ℤ))}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hks : ComputableInPolyTime ks enc encCollectiveBsgsKeysResidues)
    (hdp : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBsgsDiagCKKSDecryptIntResidues (d x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (ks x) (diagPts x) (ct x) (shares x) (eSm x))
      enc (encList encIntBin) := by
  unfold shamirBsgsDiagCKKSDecryptIntResidues
  realize_ppt

/-- `thresholdTotalSumCKKSDecryptIntResidues` is computable in uniform polynomial time with unary
`d` and binary `q`, `b`, `ℓ`, `aRot`, `rotShares`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdTotalSumCKKSDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q b ℓ : α → ℕ}
    {aRot : α → List (List (List ℕ))} {rotShares : α → List (List (List (List ℕ × List ℕ)))}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha : ComputableInPolyTime aRot enc (encList encPolyVecResidues))
    (hrs : ComputableInPolyTime rotShares enc (encList (encList encKeySwitchKeyResidues)))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdTotalSumCKKSDecryptIntResidues (d x) (q x) (b x) (ℓ x) (aRot x)
        (rotShares x) (ct x) (shares x) (eSm x))
      enc (encList encIntBin) := by
  unfold thresholdTotalSumCKKSDecryptIntResidues
  realize_ppt

/-- `shamirTotalSumCKKSDecryptIntResidues` is computable in uniform polynomial time with unary
`d, n` and binary `q`, `b`, `ℓ`, `coalition`, `aRot`, `rotShares`, `ct`, `shares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirTotalSumCKKSDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q n b ℓ : α → ℕ} {coalition : α → List ℕ}
    {aRot : α → List (List (List ℕ))} {rotShares : α → List (List (List (List ℕ × List ℕ)))}
    {ct : α → List ℕ × List ℕ} {shares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (ha : ComputableInPolyTime aRot enc (encList encPolyVecResidues))
    (hrs : ComputableInPolyTime rotShares enc (encList (encList encKeySwitchKeyResidues)))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirTotalSumCKKSDecryptIntResidues (d x) (q x) (n x) (b x) (ℓ x)
        (coalition x) (aRot x) (rotShares x) (ct x) (shares x) (eSm x))
      enc (encList encIntBin) := by
  unfold shamirTotalSumCKKSDecryptIntResidues
  realize_ppt

/-- `thresholdRkgCkksMulRescaleDecryptIntResidues` is computable in uniform polynomial time with
unary `d` and `ℓ` (as required by `collectiveRkgKeyResidues`), and binary `q`, `q'`, `b`, `shares`,
`ct₁`, `ct₂`, `sOutShares`, and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdRkgCkksMulRescaleDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' ℓ b : α → ℕ} {shares : α → CollectiveRkgShares}
    {ct₁ ct₂ : α → List ℕ × List ℕ} {sOutShares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat)
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hct₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (hct₂ : ComputableInPolyTime ct₂ enc encCtResidues)
    (hsOut : ComputableInPolyTime sOutShares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => thresholdRkgCkksMulRescaleDecryptIntResidues (d x) (q x) (q' x) (ℓ x) (b x)
        (shares x) (ct₁ x) (ct₂ x) (sOutShares x) (eSm x))
      enc (encList encIntBin) := by
  unfold thresholdRkgCkksMulRescaleDecryptIntResidues
  realize_ppt

/-- `shamirRkgCkksMulRescaleDecryptIntResidues` is computable in uniform polynomial time with unary
`d`, `ℓ`, and `n`, and binary `q`, `q'`, `b`, `coalition`, `shares`, `ct₁`, `ct₂`, `shamirShares`,
and `eSm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirRkgCkksMulRescaleDecryptIntResidues {α : Type}
    {enc : α ↪ List Bool} {d q q' ℓ b n : α → ℕ} {coalition : α → List ℕ}
    {shares : α → CollectiveRkgShares} {ct₁ ct₂ : α → List ℕ × List ℕ}
    {shamirShares : α → List (List ℕ)} {eSm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc encCollectiveRkgShares)
    (hct₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (hct₂ : ComputableInPolyTime ct₂ enc encCtResidues)
    (hshOut : ComputableInPolyTime shamirShares enc encPolyVecResidues)
    (he : ComputableInPolyTime eSm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirRkgCkksMulRescaleDecryptIntResidues (d x) (q x) (q' x) (ℓ x) (b x) (n x)
        (coalition x) (shares x) (ct₁ x) (ct₂ x) (shamirShares x) (eSm x))
      enc (encList encIntBin) := by
  unfold shamirRkgCkksMulRescaleDecryptIntResidues
  realize_ppt

/-! ### 7. Closed Active, Boundary, and Guard-Separation Witnesses -/

private abbrev ckksCt2 : Ciphertext 2 17 :=
  ⟨Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![11, 2]⟩

private abbrev ckksS2 : Fin 2 → Negacyclic (ZMod 17) 2 :=
  ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 1]]

private abbrev ckksS3 : Fin 3 → Negacyclic (ZMod 17) 2 :=
  ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 0], Negacyclic.ofCoeffs ![2, 1]]

private abbrev ckksE2 : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]

private abbrev ckksE3 : Fin 3 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], 0, Negacyclic.ofCoeffs ![0, -1]]

-- Active additive and Shamir CKKS decrypt linked through `*_eq` with nonzero mask and `eSm`.
private example :
    let p2 := fun i => partialScaled 1 ckksCt2 (ckksS2 i) (ckksE2 i)
    let p3 := fun i => shamirPartial 3 1 ckksCt2 (ckksS3 i) (ckksE3 i)
    thresholdCkksDecryptIntResidues 2 17 (ctResidues ckksCt2)
        (List.ofFn fun i => polyResidues (p2 i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ckksCt2 p2)).coeffs ∧
    shamirCkksDecryptIntResidues 2 17 3 [0, 2] (ctResidues ckksCt2)
        (List.ofFn fun i => polyResidues (p3 i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ckksCt2 p3)).coeffs :=
  ⟨thresholdCkksDecryptIntResidues_eq (fun _ => by decide) ckksCt2 _,
    shamirCkksDecryptIntResidues_eq (fun _ => by decide) (fun _ _ _ => by decide)
      (fun _ _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide) ckksCt2 _⟩

-- Active additive and Shamir BSGS linear (`m = 2, d = 4, q = 17, n₁ = 1, n₂ = 2, ℓ = 2, b = 3`).
private example :
    let aB : Fin 1 → Fin 2 → Negacyclic (ZMod 17) 4 :=
      fun _ j => if j.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else 0
    let aG : Fin 2 → Fin 2 → Negacyclic (ZMod 17) 4 :=
      fun i j => if i.val = 1 ∧ j.val = 0 then Negacyclic.ofCoeffs ![2, 1, 0, 0] else 0
    let bSh2 : Fin 1 → Fin 2 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let gSh2 : Fin 2 → Fin 2 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let bSh3 : Fin 1 → Fin 3 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let gSh3 : Fin 2 → Fin 3 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let dp : Fin 2 → Fin 1 → Negacyclic ℤ 4 :=
      fun i _ => if i.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0]
        else Negacyclic.ofCoeffs ![2, 0, 0, 0]
    let ct : Ciphertext 4 17 :=
      ⟨Negacyclic.ofCoeffs ![1, 2, 0, 0], Negacyclic.ofCoeffs ![5, 3, 1, 0]⟩
    let s2 : Fin 2 → Negacyclic (ZMod 17) 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], Negacyclic.ofCoeffs ![0, 1, 0, 0]]
    let s3 : Fin 3 → Negacyclic (ZMod 17) 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0, Negacyclic.ofCoeffs ![0, 1, 0, 0]]
    let e2 : Fin 2 → Negacyclic ℤ 4 := ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0]
    let e3 : Fin 3 → Negacyclic ℤ 4 := ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0, 0]
    let ks2 : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aB j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (bSh2 j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aG j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (gSh2 j)⟩
    let ks3 : CollectiveBsgsKeysResidues :=
      ⟨List.ofFn fun j => List.ofFn fun r => polyResidues (aB j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (bSh3 j),
       List.ofFn fun j => List.ofFn fun r => polyResidues (aG j r).coeffs,
       List.ofFn fun j => kskFamilyResidues (gSh3 j)⟩
    let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (dp i j).coeffs
    let ctOut2 := bsgsDiag (m := 2) 3 2 1 2 (fun j => collectiveAutKey (aB j) (bSh2 j))
      (fun j => collectiveAutKey (aG j) (gSh2 j)) dp ct
    let ctOut3 := bsgsDiag (m := 2) 3 2 1 2 (fun j => collectiveAutKey (aB j) (bSh3 j))
      (fun j => collectiveAutKey (aG j) (gSh3 j)) dp ct
    thresholdBsgsDiagCKKSDecryptIntResidues 4 17 3 2 ks2 dpL (ctResidues ct)
        (List.ofFn fun i => polyResidues (s2 i).coeffs)
        (List.ofFn fun i => List.ofFn (e2 i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut2
        (fun i => partialScaled 1 ctOut2 (s2 i) (e2 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (combine Finset.univ ctOut2
        (fun i => partialScaled 1 ctOut2 (s2 i) (e2 i)))).coeffs = [0, -7, 1, 5] ∧
    shamirBsgsDiagCKKSDecryptIntResidues 4 17 3 3 2 [0, 2] ks3 dpL (ctResidues ct)
        (List.ofFn fun i => polyResidues (s3 i).coeffs)
        (List.ofFn fun i => List.ofFn (e3 i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut3
        (fun i => shamirPartial 3 1 ctOut3 (s3 i) (e3 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut3
        (fun i => shamirPartial 3 1 ctOut3 (s3 i) (e3 i)))).coeffs = [-4, 4, -6, -5] := by
  intro aB aG bSh2 gSh2 bSh3 gSh3 dp ct s2 s3 e2 e3 ks2 ks3 dpL ctOut2 ctOut3
  have h1 := thresholdBsgsDiagCKKSDecryptIntResidues_eq (m := 2) 3 (fun _ => by decide)
    aB bSh2 aG gSh2 dp ct s2 e2
  have h2 := shamirBsgsDiagCKKSDecryptIntResidues_eq (m := 2) (coalition := [0, 2])
    (S := ({0, 2} : Finset (Fin 3))) 3 (fun _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ i => by fin_cases i <;> decide)
    aB bSh3 aG gSh3 dp ct s3 e3
  exact ⟨h1, h1.symm.trans (by decide +kernel), h2, h2.symm.trans (by decide +kernel)⟩

-- Active additive and Shamir `totalSumsCt` (`m = 2, d = 4, q = 17, ℓ = 2, b = 3`).
private example :
    let aR : Fin 1 → Fin 2 → Negacyclic (ZMod 17) 4 :=
      fun _ j => if j.val = 0 then Negacyclic.ofCoeffs ![1, 2, 0, 0] else 0
    let rSh2 : Fin 1 → Fin 2 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let rSh3 : Fin 1 → Fin 3 → KeySwitchKey 4 17 2 := fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let ct : Ciphertext 4 17 :=
      ⟨Negacyclic.ofCoeffs ![2, 1, 0, 0], Negacyclic.ofCoeffs ![7, 3, 2, 1]⟩
    let s2 : Fin 2 → Negacyclic (ZMod 17) 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], Negacyclic.ofCoeffs ![0, 1, 0, 0]]
    let s3 : Fin 3 → Negacyclic (ZMod 17) 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0, Negacyclic.ofCoeffs ![0, 1, 0, 0]]
    let e2 : Fin 2 → Negacyclic ℤ 4 := ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0]
    let e3 : Fin 3 → Negacyclic ℤ 4 := ![Negacyclic.ofCoeffs ![1, 0, 0, 0], 0, 0]
    let ctOut2 := totalSumsCt (m := 2) 3 2 (fun r => collectiveAutKey (aR r) (rSh2 r)) ct
    let ctOut3 := totalSumsCt (m := 2) 3 2 (fun r => collectiveAutKey (aR r) (rSh3 r)) ct
    thresholdTotalSumCKKSDecryptIntResidues 4 17 3 2
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aR r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rSh2 r)) (ctResidues ct)
        (List.ofFn fun i => polyResidues (s2 i).coeffs)
        (List.ofFn fun i => List.ofFn (e2 i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut2
        (fun i => partialScaled 1 ctOut2 (s2 i) (e2 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (combine Finset.univ ctOut2
        (fun i => partialScaled 1 ctOut2 (s2 i) (e2 i)))).coeffs = [-4, 3, 7, 0] ∧
    shamirTotalSumCKKSDecryptIntResidues 4 17 3 3 2 [0, 2]
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aR r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rSh3 r)) (ctResidues ct)
        (List.ofFn fun i => polyResidues (s3 i).coeffs)
        (List.ofFn fun i => List.ofFn (e3 i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut3
        (fun i => shamirPartial 3 1 ctOut3 (s3 i) (e3 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut3
        (fun i => shamirPartial 3 1 ctOut3 (s3 i) (e3 i)))).coeffs = [2, -8, 5, 0] := by
  intro aR rSh2 rSh3 ct s2 s3 e2 e3 ctOut2 ctOut3
  have h1 := thresholdTotalSumCKKSDecryptIntResidues_eq (m := 2) 3 (by decide) aR rSh2 ct s2 e2
  have h2 := shamirTotalSumCKKSDecryptIntResidues_eq (m := 2) (coalition := [0, 2])
    (S := ({0, 2} : Finset (Fin 3))) 3 (by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ i => by fin_cases i <;> decide) aR rSh3 ct s3 e3
  exact ⟨h1, h1.symm.trans (by decide +kernel), h2, h2.symm.trans (by decide +kernel)⟩

-- Active additive and Shamir collective-RKG `mulRescale` (`d = 2, q = 37, q' = 17, ℓ = 2, b = 3`)
-- with independent mod-`17` `sOut` and `sh` shares (distinct from mod-`37` keygen shares).
private example :
    let a : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![3, 2]
    let pkSh : Fin 2 → Ciphertext 2 37 :=
      ![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![5, 1]⟩,
        ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![4, 3]⟩]
    let sR : Fin 2 → Negacyclic (ZMod 37) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]
    let z : Fin 2 → Fin 2 → Negacyclic (ZMod 37) 2 := fun _ _ => 0
    let ct1 : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![9, 4]⟩
    let ct2 : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![1, 5], Negacyclic.ofCoeffs ![7, 2]⟩
    let pk := collectivePK a pkSh
    let h0 := sumKeySwitchKeys fun i : Fin 2 => rkgRound1Share 1 3 pk (sR i) (z i) (z i) (z i)
    let rlk := sumKeySwitchKeys fun i : Fin 2 => rkgRound2Share 1 pk h0 (sR i) (z i) (z i) (z i)
    let ctOut := CKKS.rescale 37 17 (mulRelin 3 2 rlk ct1 ct2)
    thresholdRkgCkksMulRescaleDecryptIntResidues 2 37 17 2 3
        (collectiveRkgSharesResidues a pkSh sR z z z z z z) (ctResidues ct1) (ctResidues ct2)
        (List.ofFn fun i => polyResidues (ckksS2 i).coeffs)
        (List.ofFn fun i => List.ofFn (ckksE2 i).coeffs) =
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (ckksS2 i) (ckksE2 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (combine Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (ckksS2 i) (ckksE2 i)))).coeffs = [-6, -7] ∧
    shamirRkgCkksMulRescaleDecryptIntResidues 2 37 17 2 3 3 [0, 2]
        (collectiveRkgSharesResidues a pkSh sR z z z z z z) (ctResidues ct1) (ctResidues ct2)
        (List.ofFn fun i => polyResidues (ckksS3 i).coeffs)
        (List.ofFn fun i => List.ofFn (ckksE3 i).coeffs) =
      List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut
        (fun i => shamirPartial 3 1 ctOut (ckksS3 i) (ckksE3 i)))).coeffs ∧
    List.ofFn (centerLiftPoly (shamirCombine ({0, 2} : Finset (Fin 3)) ctOut
        (fun i => shamirPartial 3 1 ctOut (ckksS3 i) (ckksE3 i)))).coeffs = [-7, -3] := by
  intro a pkSh sR z ct1 ct2 pk h0 rlk ctOut
  have h1 := thresholdRkgCkksMulRescaleDecryptIntResidues_eq 3 (fun _ _ => by decide)
    a pkSh sR z z z z z z ct1 ct2 ckksS2 ckksE2
  have h2 := shamirRkgCkksMulRescaleDecryptIntResidues_eq (coalition := [0, 2])
    (S := ({0, 2} : Finset (Fin 3))) 3 (fun _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide)
    a pkSh sR z z z z z z ct1 ct2 ckksS3 ckksE3
  exact ⟨h1, h1.symm.trans (by decide +kernel), h2, h2.symm.trans (by decide +kernel)⟩

-- Pinned nonzero outputs linked through `*_eq` and share-sensitivity checks on base decrypt ops.
private example :
    let p2 := fun i => partialScaled 1 ckksCt2 (ckksS2 i) (ckksE2 i)
    let p3 := fun i => shamirPartial 3 1 ckksCt2 (ckksS3 i) (ckksE3 i)
    thresholdCkksDecryptIntResidues 2 17 ([3, 5], [11, 2]) [[1, 0], [0, 1]] = [-7, 1] ∧
    thresholdCkksDecryptIntResidues 2 17 ([3, 5], [11, 2]) [[1, 0], [0, 0]] ≠
      thresholdCkksDecryptIntResidues 2 17 ([3, 5], [11, 2]) [[1, 0], [0, 1]] ∧
    shamirCkksDecryptIntResidues 2 17 3 [0, 2] ([3, 5], [11, 2])
      [[1, 0], [0, 0], [0, 1]] = [-4, 7] ∧
    shamirCkksDecryptIntResidues 2 17 3 [0, 2] ([3, 5], [11, 2])
      [[1, 0], [0, 0], [0, 0]] ≠
      shamirCkksDecryptIntResidues 2 17 3 [0, 2] ([3, 5], [11, 2])
        [[1, 0], [0, 0], [0, 1]] ∧
    thresholdCkksDecryptIntResidues 2 17 (ctResidues ckksCt2)
        (List.ofFn fun i => polyResidues (p2 i).coeffs) = [-1, -4] ∧
    shamirCkksDecryptIntResidues 2 17 3 [0, 2] (ctResidues ckksCt2)
        (List.ofFn fun i => polyResidues (p3 i).coeffs) = [1, -2] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (thresholdCkksDecryptIntResidues_eq (fun _ => by decide) ckksCt2 _).trans
      (by decide +kernel)
  · exact (shamirCkksDecryptIntResidues_eq (S := ({0, 2} : Finset (Fin 3)))
      (fun _ => by decide) (fun _ _ _ => by decide)
      (fun _ _ _ => by decide) (fun _ _ i => by fin_cases i <;> decide) ckksCt2 _).trans
      (by decide +kernel)

-- Concrete `≠` separations for base decrypt guards (`q = 0`, `hnodup`, `hbound`, `hS`) and
-- additive `totalSumsCt` / `bsgsDiag` / `RKG` guards (`q = q' = 0`).
private example :
    let ct0 : Ciphertext 1 0 := ⟨0, Negacyclic.ofCoeffs ![-1]⟩
    let p0 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 0
    let e0 : Fin 1 → Negacyclic ℤ 1 := fun _ => Negacyclic.ofCoeffs ![-1]
    let ks0 : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ct1 : Ciphertext 1 17 := ⟨0, Negacyclic.ofCoeffs ![5]⟩
    let p1 : Fin 1 → Negacyclic (ZMod 17) 1 := fun _ => Negacyclic.ofCoeffs ![1]
    let aR0 : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rSh0 : Fin 0 → Fin 1 → KeySwitchKey 1 0 0 := Fin.elim0
    let z0 : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rkg0 := collectiveRkgSharesResidues (ℓ := 0) (0 : Negacyclic (ZMod 0) 1)
      (Fin.elim0 : Fin 0 → Ciphertext 1 0) (Fin.elim0 : Fin 0 → Negacyclic (ZMod 0) 1)
      z0 z0 z0 z0 z0 z0
    let ctR0 : Ciphertext 1 0 := ⟨0, 0⟩
    thresholdCkksDecryptIntResidues 1 0 (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (combine Finset.univ ct0 p0)).coeffs ∧
    shamirCkksDecryptIntResidues 1 0 1 [] (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine (∅ : Finset (Fin 1)) ct0 p0)).coeffs ∧
    shamirCkksDecryptIntResidues 1 17 1 [0, 0] (ctResidues ct1)
        (List.ofFn fun i => polyResidues (p1 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine ({0} : Finset (Fin 1)) ct1 p1)).coeffs ∧
    shamirCkksDecryptIntResidues 1 17 1 [0, 99] (ctResidues ct1)
        (List.ofFn fun i => polyResidues (p1 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine ({0} : Finset (Fin 1)) ct1 p1)).coeffs ∧
    shamirCkksDecryptIntResidues 1 17 1 [0] (ctResidues ct1)
        (List.ofFn fun i => polyResidues (p1 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine (∅ : Finset (Fin 1)) ct1 p1)).coeffs ∧
    thresholdBsgsDiagCKKSDecryptIntResidues 1 0 0 0 ks0 [] (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (combine Finset.univ (0 : Ciphertext 1 0)
        (fun i => partialScaled 1 0 (p0 i) (e0 i)))).coeffs ∧
    thresholdTotalSumCKKSDecryptIntResidues 1 0 0 0 [] [] (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun _ : Fin 1 => ([0] : List ℤ)) ≠
      List.ofFn (centerLiftPoly (combine Finset.univ
        (totalSumsCt (m := 0) 0 0 (fun r => collectiveAutKey (aR0 r) (rSh0 r)) ct0)
        (fun i => partialScaled 1 ct0 (p0 i) 0))).coeffs ∧
    thresholdRkgCkksMulRescaleDecryptIntResidues 1 0 0 0 0 rkg0
        (ctResidues ctR0) (ctResidues ctR0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (combine Finset.univ (0 : Ciphertext 1 0)
        (fun i => partialScaled 1 0 (p0 i) (e0 i)))).coeffs := by
  dsimp only [thresholdRkgCkksMulRescaleDecryptIntResidues]
  rw [CKKS.ckksMulRescaleResidues_zero_q]
  decide +kernel

-- Concrete `≠` separations for Shamir BSGS / `totalSumsCt` / `RKG` guards (`q = 0`, `q' = 0`)
-- and the `n₁ = n₂ = 1` disjunct of both BSGS `hq` guards (`n = 0` and `S = ∅`).
private example :
    let ct0 : Ciphertext 1 0 := ⟨0, Negacyclic.ofCoeffs ![-1]⟩
    let p0 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 0
    let e0 : Fin 1 → Negacyclic ℤ 1 := fun _ => Negacyclic.ofCoeffs ![-1]
    let ks0 : CollectiveBsgsKeysResidues := ⟨[], [], [], []⟩
    let ks1 : CollectiveBsgsKeysResidues := ⟨[[[0]]], [[]], [[[0]]], [[]]⟩
    let a1 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := fun _ _ => 0
    let sh1 : Fin 1 → Fin 0 → KeySwitchKey 1 0 1 := fun _ => Fin.elim0
    let dp1 : Fin 1 → Fin 1 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![1]
    let aR0 : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rSh0 : Fin 0 → Fin 1 → KeySwitchKey 1 0 0 := Fin.elim0
    let z0 : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rkg0 := collectiveRkgSharesResidues (ℓ := 0) (0 : Negacyclic (ZMod 0) 1)
      (Fin.elim0 : Fin 0 → Ciphertext 1 0) (Fin.elim0 : Fin 0 → Negacyclic (ZMod 0) 1)
      z0 z0 z0 z0 z0 z0
    let ctR0 : Ciphertext 1 0 := ⟨0, 0⟩
    let ctOut1 := bsgsDiag (m := 0) 0 1 1 1 (fun j => collectiveAutKey (a1 j) (sh1 j))
      (fun j => collectiveAutKey (a1 j) (sh1 j)) dp1 ct0
    shamirBsgsDiagCKKSDecryptIntResidues 1 0 1 0 0 [0] ks0 [] (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine ({0} : Finset (Fin 1)) (0 : Ciphertext 1 0)
        (fun i => shamirPartial 1 1 0 (p0 i) (e0 i)))).coeffs ∧
    shamirTotalSumCKKSDecryptIntResidues 1 0 1 0 0 [] [] [] (ctResidues ct0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun _ : Fin 1 => ([0] : List ℤ)) ≠
      List.ofFn (centerLiftPoly (shamirCombine (∅ : Finset (Fin 1))
        (totalSumsCt (m := 0) 0 0 (fun r => collectiveAutKey (aR0 r) (rSh0 r)) ct0)
        (fun i => shamirPartial 1 1 ct0 (p0 i) 0))).coeffs ∧
    shamirRkgCkksMulRescaleDecryptIntResidues 1 0 0 0 0 1 [0] rkg0
        (ctResidues ctR0) (ctResidues ctR0)
        (List.ofFn fun i => polyResidues (p0 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      List.ofFn (centerLiftPoly (shamirCombine ({0} : Finset (Fin 1)) (0 : Ciphertext 1 0)
        (fun i => shamirPartial 1 1 0 (p0 i) (e0 i)))).coeffs ∧
    thresholdBsgsDiagCKKSDecryptIntResidues 1 0 0 1 ks1 [[[1]]] (ctResidues ct0) [] [] ≠
      List.ofFn (centerLiftPoly (combine Finset.univ ctOut1
        (fun i : Fin 0 => partialScaled 1 ctOut1 i.elim0 i.elim0))).coeffs ∧
    shamirBsgsDiagCKKSDecryptIntResidues 1 0 0 0 1 [] ks1 [[[1]]] (ctResidues ct0) [] [] ≠
      List.ofFn (centerLiftPoly (shamirCombine (∅ : Finset (Fin 0)) ctOut1
        (fun i : Fin 0 => shamirPartial 0 1 ctOut1 i.elim0 i.elim0))).coeffs := by
  decide +kernel

-- Boundary agreements (`d = 0`, `d = 1`, `q = 1`, `q' = 1`, `Δ = 0`, `n = 0`, `S = ∅`,
-- and `q = 0, q' = 17` on collective-RKG `mulRescale`).
private example :
    let ct0 : Ciphertext 0 0 := ⟨0, 0⟩
    let ct1 : Ciphertext 1 1 := ⟨0, 0⟩
    let p1 : Fin 1 → Negacyclic (ZMod 1) 1 := fun _ => 0
    let ctD1 : Ciphertext 1 0 := ⟨0, Negacyclic.ofCoeffs ![-1]⟩
    let pD1 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 0
    let aR0 : Fin 0 → Fin 0 → Negacyclic (ZMod 17) 2 := Fin.elim0
    let rSh0 : Fin 0 → Fin 0 → KeySwitchKey 2 17 0 := Fin.elim0
    let z0 : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 2 := Fin.elim0
    let rkg0 := collectiveRkgSharesResidues (ℓ := 0) (0 : Negacyclic (ZMod 0) 2)
      (Fin.elim0 : Fin 0 → Ciphertext 2 0) (Fin.elim0 : Fin 0 → Negacyclic (ZMod 0) 2)
      z0 z0 z0 z0 z0 z0
    thresholdCkksDecryptIntResidues 0 0 (ctResidues ct0) [] = [] ∧
    shamirCkksDecryptIntResidues 1 1 1 [99] (ctResidues ct1)
        (List.ofFn fun i => polyResidues (p1 i).coeffs) = [0] ∧
    CKKS.decode (by decide : (1 : ℕ) ≠ 0) 1 (Negacyclic.ofCoeffs fun i =>
        (thresholdCkksDecryptIntResidues 1 0 (ctResidues ctD1)
          (List.ofFn fun i => polyResidues (pD1 i).coeffs)).getD i.val 0) =
      ckksDecrypt (by decide : (1 : ℕ) ≠ 0) 1 Finset.univ ctD1 pD1 ∧
    CKKS.decode (by decide : (2 : ℕ) ≠ 0) 0 (Negacyclic.ofCoeffs fun i =>
        (thresholdCkksDecryptIntResidues 2 0 (ctResidues (0 : Ciphertext 2 0)) []).getD i.val 0) =
      ckksDecrypt (by decide : (2 : ℕ) ≠ 0) 0 Finset.univ (0 : Ciphertext 2 0)
        (Fin.elim0 : Fin 0 → Negacyclic (ZMod 0) 2) ∧
    thresholdBsgsDiagCKKSDecryptIntResidues 2 0 0 0 ⟨[], [], [], []⟩ []
        (ctResidues (0 : Ciphertext 2 0)) [] [] = [0, 0] ∧
    thresholdTotalSumCKKSDecryptIntResidues 2 17 0 0
        (List.ofFn fun r => List.ofFn fun j => polyResidues (aR0 r j).coeffs)
        (List.ofFn fun r => kskFamilyResidues (rSh0 r))
        (ctResidues (0 : Ciphertext 2 17)) [] [] = [0, 0] ∧
    thresholdRkgCkksMulRescaleDecryptIntResidues 2 0 17 0 0 rkg0
        (ctResidues (0 : Ciphertext 2 0)) (ctResidues (0 : Ciphertext 2 0))
        [[1, 0]] [[0, 1]] = [0, -1] := by
  intro ct0 ct1 p1 ctD1 pD1 aR0 rSh0 z0 rkg0
  refine ⟨thresholdCkksDecryptIntResidues_eq (k := 0) (fun h => absurd rfl h) ct0 Fin.elim0,
    by
      have h := shamirCkksDecryptIntResidues_eq (d := 1) (q := 1) (n := 1) (coalition := [99])
        (S := ∅) (fun _ => by decide) (fun _ h => by omega) (fun _ h => by omega)
        (fun _ h => by omega) ct1 p1
      refine h.trans ?_
      rw [← centerLiftPoly_mod_one]
      rfl,
    decode_thresholdCkksDecryptIntResidues_eq (by decide) 1 (fun h => by omega) ctD1 pD1,
    decode_thresholdCkksDecryptIntResidues_eq (d := 2) (q := 0) (k := 0) (by decide) 0
      (fun _ h => absurd rfl h) (0 : Ciphertext 2 0) Fin.elim0,
    by
      have h := thresholdBsgsDiagCKKSDecryptIntResidues_eq (m := 1) (n := 0) (n₁ := 0) (n₂ := 0)
        (ℓ := 0) 0 (fun h => by simp at h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (0 : Ciphertext 2 0) Fin.elim0 Fin.elim0
      refine h.trans ?_
      rw [bsgsDiag_eq_zero_of (Or.inl rfl)]
      have h0 : combine Finset.univ (0 : Ciphertext 2 0)
          (fun i : Fin 0 => partialScaled 1 0 i.elim0 i.elim0) = 0 := by simp [combine]
      rw [h0]
      exact (map_valMinAbsResidue_zero 2 0).symm,
    by
      simpa [combine] using thresholdTotalSumCKKSDecryptIntResidues_eq (m := 1) (n := 0) (ℓ := 0) 0
        (by decide) Fin.elim0 Fin.elim0 (0 : Ciphertext 2 17) Fin.elim0 Fin.elim0,
    by
      let sO : Fin 1 → Negacyclic (ZMod 17) 2 := ![Negacyclic.ofCoeffs ![1, 0]]
      let eO : Fin 1 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1]]
      have h := thresholdRkgCkksMulRescaleDecryptIntResidues_eq (d := 2) (q := 0) (q' := 17)
        (ℓ := 0) (nR := 0) (n := 1) 0 (fun _ _ => by decide) 0 Fin.elim0 Fin.elim0 z0 z0 z0 z0 z0
        z0 0 0 sO eO
      refine h.trans ?_
      rw [CKKS.rescale_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)),
        show (⟨0, 0⟩ : Ciphertext 2 17) = 0 from rfl]
      decide +kernel⟩

-- Linked `q' = 0` (`n = 0` / `S = ∅`) and `q = 0, S = ∅, n₁ = n₂ = 0` collapse witnesses.
private example :
    let z17 : Fin 0 → Fin 0 → Negacyclic (ZMod 17) 2 := Fin.elim0
    let rkg17 := collectiveRkgSharesResidues (ℓ := 0) (0 : Negacyclic (ZMod 17) 2)
      (Fin.elim0 : Fin 0 → Ciphertext 2 17) (Fin.elim0 : Fin 0 → Negacyclic (ZMod 17) 2)
      z17 z17 z17 z17 z17 z17
    thresholdRkgCkksMulRescaleDecryptIntResidues 2 17 0 0 0 rkg17
        (ctResidues (0 : Ciphertext 2 17)) (ctResidues (0 : Ciphertext 2 17)) [] [] = [0, 0] ∧
    shamirRkgCkksMulRescaleDecryptIntResidues 2 17 0 0 0 1 [0] rkg17
        (ctResidues (0 : Ciphertext 2 17)) (ctResidues (0 : Ciphertext 2 17))
        [[1, 0]] [[0, 1]] = [0, 0] ∧
    shamirBsgsDiagCKKSDecryptIntResidues 2 0 1 0 0 [0] ⟨[], [], [], []⟩ []
        (ctResidues (0 : Ciphertext 2 0)) [[1, 0]] [[0, 1]] = [0, 0] := by
  intro z17 rkg17
  let sO : Fin 1 → Negacyclic (ZMod 0) 2 := ![Negacyclic.ofCoeffs ![1, 0]]
  let eO : Fin 1 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1]]
  refine ⟨?_, ?_, ?_⟩
  · have h := thresholdRkgCkksMulRescaleDecryptIntResidues_eq (d := 2) (q := 17) (q' := 0)
      (ℓ := 0) (nR := 0) (n := 0) 0 (fun _ h => absurd rfl h) 0 Fin.elim0 Fin.elim0 z17 z17 z17
      z17 z17 z17 0 0 Fin.elim0 Fin.elim0
    refine h.trans ?_
    rw [CKKS.rescale_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)),
      show (⟨0, 0⟩ : Ciphertext 2 0) = 0 from rfl]
    have h0 : combine Finset.univ (0 : Ciphertext 2 0)
        (fun i : Fin 0 => partialScaled 1 0 i.elim0 i.elim0) = 0 := by simp [combine]
    rw [h0]
    exact (map_valMinAbsResidue_zero 2 0).symm
  · have h := shamirRkgCkksMulRescaleDecryptIntResidues_eq (d := 2) (q := 17) (q' := 0)
      (ℓ := 0) (nR := 0) (n := 1) (coalition := [0]) (S := ∅) 0
      (fun _ h => absurd h (Finset.not_nonempty_empty)) (fun _ h => by omega) (fun _ h => by omega)
      (fun _ h => by omega) 0 Fin.elim0 Fin.elim0 z17 z17 z17 z17 z17 z17 0 0 sO eO
    refine h.trans ?_
    rw [CKKS.rescale_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)),
      show (⟨0, 0⟩ : Ciphertext 2 0) = 0 from rfl]
    have h0 : shamirCombine (∅ : Finset (Fin 1)) (0 : Ciphertext 2 0)
        (fun i => shamirPartial 1 1 0 (sO i) (eO i)) = 0 := by simp [shamirCombine, combine]
    rw [h0]
    exact (map_valMinAbsResidue_zero 2 0).symm
  · have h := shamirBsgsDiagCKKSDecryptIntResidues_eq (m := 1) (q := 0) (n := 1) (n₁ := 0)
      (n₂ := 0) (ℓ := 0) (coalition := [0]) (S := ∅) 0 (fun h => by simp at h)
      (fun h => by omega) (fun h => by omega) (fun h => by omega)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (0 : Ciphertext 2 0) sO eO
    refine h.trans ?_
    rw [bsgsDiag_eq_zero_of (Or.inl rfl)]
    have h0 : shamirCombine (∅ : Finset (Fin 1)) (0 : Ciphertext 2 0)
        (fun i => shamirPartial 1 1 0 (sO i) (eO i)) = 0 := by simp [shamirCombine, combine]
    rw [h0]
    exact (map_valMinAbsResidue_zero 2 0).symm

end Cslib.Crypto.RLWE.ThresholdFHE
