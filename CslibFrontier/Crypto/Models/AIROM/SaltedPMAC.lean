/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Separation

/-!
# Salted Random-Oracle PMAC in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs`: construction, PRF and EUF-CMA experiments
  and `AI-ROM` games, and query-budget bounds for bounded-length domain-separated salted RO PMAC
  `H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, m_i))))`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.PRF`: adaptive `q`-query PRF distinguishing bounds
  in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`, balanced square-root bound, and asymptotic
  `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.MAC`: adaptive `q`-signing-query EUF-CMA forgery
  bounds in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` derived via PRF-to-MAC reduction, and
  asymptotic `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Separation`: zero-RO-query preprocessing attacks
  on unsalted (`Salt = Unit`) PMAC for both PRF and EUF-CMA, concrete numerical separation witness,
  and closed non-vacuity examples.

Shared adaptive-loop, PRF-to-MAC, and composition lemmas live in
`CslibFrontier.Crypto.Models.AIROM.AdaptivePRF` and
`CslibFrontier.Crypto.Models.AIROM.Composition`.
-/
