/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Separation

/-!
# Salted Carter-Wegman-Shoup MAC in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs`: construction
  `MAC_h^H(a, k, m) = (H (a, Sum.inr (k, h (H (a, Sum.inl k)).1 m))).2`, adaptive PRF and EUF-CMA
  experiments and `AI-ROM` games (reusing `Cslib.Crypto.AIROM.AdaptivePRF`), and query-budget
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.PRF`: adaptive `q`-query PRF distinguishing
  bounds for any `eps`-almost-universal hash family `h` (hence any `eps`-AXU family via
  `IsDeltaUniversalHash.isUniversalHash`) in `(P, T)`-`BF-ROM`, `(S, T)`-`AI-ROM`, junk-free
  `S = 0` pure-ROM (reusing `airomGame_zero_advice_eq_bfromGame`), balanced square-root form, and
  sharp asymptotic `Negligible` security. Reuses `Cslib.Crypto.AIROM.advantage_compose_le` and
  `Cslib.Crypto.AIROM.AdaptivePRF.compilePrfLoop_spec`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.MAC`: adaptive `q`-signing-query EUF-CMA forgery
  bounds in `(P, T)`-`BF-ROM` (reusing `AdaptivePRF.bfrom_mac_of_prf_le`), `(S, T)`-`AI-ROM`,
  multiplicative-factor-2 regime (reusing `AdaptivePRF.airom_search_le_two_of_le`), junk-free
  `S = 0` pure-ROM, and sharp asymptotic `Negligible` security.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Separation`: zero-RO-query preprocessing attacks
  on unsalted (`Salt = Unit`) Carter-Wegman-Shoup MAC (reusing
  `SaltedSlice` helpers), `1 / 37`-AXU witness over `ZMod 37`, concrete separation witness, and
  closed non-vacuity examples (including `T = 1` with `RHS < 1`).
-/
