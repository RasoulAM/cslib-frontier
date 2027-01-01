/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Separation

/-!
# Salted Random-Oracle Winternitz Hash-Chain One-Time Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the unconditional information-theoretic salted WOTS formalization:

* `CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs`: step-indexed hash chain `wotsChain`,
  `wotsPk`, `wotsSign`, `wotsVerify`, completeness `wotsVerify_sign`, concrete base-`w` Winternitz
  checksum encoding (`wotsEnc`, `wotsEnc_incomparable`), oracle evaluators, and adaptive
  EUF-1-CMA experiments and `AI-ROM` games (`wots1CmaExp`, `wots1SignCmaExp`, `wots1CmaGame`,
  `wots1SignCmaGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Bounds`: unconditional `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM` (general, standard-regime, and balanced square-root), junk-free `S = 0`
  pure-ROM, and asymptotic `Negligible` EUF-1-CMA bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Separation`: zero-RO-query preprocessing break
  against unsalted (`Salt = Unit`) 1-bit Winternitz WOTS and concrete separation witness
  (`salted_vs_unsalted_wots_separation`).
-/
