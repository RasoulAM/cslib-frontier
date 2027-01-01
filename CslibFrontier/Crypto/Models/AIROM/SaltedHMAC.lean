/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Separation

/-!
# Salted Nested Domain-Separated HMAC in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs`: construction, PRF and EUF-CMA experiments
  and `AI-ROM` games, and query-budget bounds for single-key domain-separated salted HMAC
  `H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m)))`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.PRF`: adaptive `q`-query PRF distinguishing bounds
  in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`, balanced square-root bound, and asymptotic
  `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.MAC`: adaptive `q`-signing-query EUF-CMA forgery
  bounds in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` derived via PRF-to-MAC reduction, and
  asymptotic `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Separation`: zero-RO-query preprocessing attacks
  on unsalted (`Salt = Unit`) HMAC for both PRF and EUF-CMA, concrete numerical separation witness,
  and closed non-vacuity examples.
-/
