/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Separation

/-!
# Salted Domain-Separated Keyed Sponge / KMAC in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs`: domain-separated keyed-sponge / KMAC input
  `KmacInput`, bounded variable-length messages `KmacMsg Block L`, pure and oracle-query
  evaluation (`absorbList`, `kmacEval`, `kmacEvalM`), adaptive PRF and EUF-CMA experiments and
  `AI-ROM` games, exact query-budget bounds, and the zero-query edge case.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.PRF`: adaptive `q`-query PRF distinguishing
  bounds in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` (including balanced square-root and pure-ROM
  `S = 0` forms) and asymptotic `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.MAC`: adaptive `q`-signing-query EUF-CMA forgery
  bounds in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` (including factor-2 and pure-ROM `S = 0` forms)
  derived via PRF-to-MAC reduction, and asymptotic `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Separation`: zero-RO-query preprocessing attacks
  on unsalted (`Salt = Unit`) KMAC for both PRF and EUF-CMA, concrete numerical separation witness,
  and closed non-vacuity and boundary examples.

The internal sponge-table, sponge-collision, and blind keyed-sponge PRF helpers live in
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeTable`,
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision`, and
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongePRF` (not re-exported).
-/
