/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Engine
public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Separation

/-!
# Salted Random-Oracle Symmetric KDF-Chain (Key Ratchet) Security in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs`: domain-separated salted KDF-chain
  definitions (`RatchetDomain`, `ratchetEval`, `ratchetChainKey`, `ratchetEvalM`), forward-secure
  real and ideal experiments and `AI-ROM` games, query bounds (`2 * L + T`), and the exact `L = 0`
  zero-advantage edge case.
* `CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Engine`: concrete `(P, T)`-`BF-ROM`,
  junk-free pure-`ROM` and `S = 0` `AI-ROM`, general and balanced square-root `(S, T)`-`AI-ROM`
  bounds (via `SaltedSlice.bfrom_slice_avg_le` and `SaltedSlice.airom_sqrt_of_exp_le`), and the
  asymptotic `Negligible` corollary (`negligible_airom_saltedRatchet`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing distinguisher, its `1 - 1 / |K|` advantage lower bound, the
  concrete separation witness `salted_vs_unsalted_ratchet_separation`, and non-vacuity examples.
-/
