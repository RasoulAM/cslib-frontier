/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Blind
public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Separation

/-!
# Salted Random-Oracle Nonce-Based UMAC in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Defs`: construction
  `tag = h (H (a, hashKey k)).1 m + (H (a, tagPad (k, nonce))).2` in an additive
  group `Tag`, exact verification correctness, two-query oracle evaluation, and explicit
  nonce-respecting multi-query EUF-CMA experiments and `AI-ROM` games.
* `CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Blind`: information-theoretic ideal-pad
  Wegman-Carter-Shoup / UMAC forgery bound `<= max eps (1 / |Tag|)` for arbitrary message types
  `M` with `[DecidableEq M]`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.MAC`: concrete `(P, T)`-`BF-ROM` and
  `(S, T)`-`AI-ROM` nonce-respecting EUF-CMA bounds (including the factor-2 regime, junk-free
  `S = 0` pure-ROM corollary, and sharp `Filter.Eventually` `Negligible` security).
* `CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Separation`: zero-RO-query preprocessing attacks
  on unsalted (`Salt = Unit`) UMAC, concrete `BitString 5` unsalted-vs-salted separation,
  `eps_uhf`-vs-`eps_axu` separation against `SaltedCWMAC` using `polyHash` over `ZMod 37`, and
  closed `T = 1` / `S = 0` / asymptotic `Negligible` non-vacuity examples.
-/
