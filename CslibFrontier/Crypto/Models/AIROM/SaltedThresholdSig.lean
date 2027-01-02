/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Separation

/-!
# Salted Random-Oracle `t`-out-of-`n` Threshold Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted `t`-out-of-`n` threshold BLS / threshold full-domain-hash
signature formalization over a finite field `F`, Shamir parameters `params : Shamir.Params F Party`
(quorum size `t = params.threshold + 1`, `< t` static corrupt signers `I.card <= params.threshold`),
and bilinear pairing `pair : G0 ->_l[F] G1 ->_l[F] Gt`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs`: partial signing, Lagrange coalition
  aggregation (`saltedThreshCombine`), pairing verification, exact correctness
  (`verifyPartial_partialSign`, `verify_combine_partialSign`), unconditional robustness
  (`verify_combine_of_verifyPartial`), cross-coalition signature uniqueness
  (`combine_eq_of_verifyPartial_two`), adaptive `q`-partial-signing-query `EUF-CMA` and key-only
  `EUF-KOA` experiments/games, query-count bounds, and trapdoor-free Bellare-Rogaway co-CDH target
  games (`saltedThreshCDHGame`, `saltedThreshKoaCDHGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.ZeroQuery`: unconditional zero-RO-query
  (`T = 0`) `BF-ROM` blind-MAC bound (`bfrom_saltedThresh_zero_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Reduction`: zero-loss Shamir/Feldman
  threshold-to-FDH reduction and concrete `(P, T)`-`BF-ROM` bounds (`bfrom_saltedThresh_le`,
  `bfrom_saltedThreshKoa_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Bounds`: concrete `(S, T)`-`AI-ROM`
  presampling reduction steps, junk-free `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually`
  `Negligible` lifts conditioned on the proof-built co-CDH target games (standalone computational
  co-CDH threshold security remains open).
* `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing forgery adversaries and concrete 2-out-of-3 `ZMod 17` salted-vs-
  unsalted separation witness (`salted_vs_unsalted_threshold_sig_separation`).
-/
