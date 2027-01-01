/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Separation

/-!
# Salted Random-Oracle HORS Few-Time Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the unconditional, information-theoretic salted HORS
(`pk i = H(a, i, sk i)`, `sig j = sk (S m j)`) `EUF-r-CMA` formalization:

* `CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs`: scheme definitions (`horsPk`, `horsSign`,
  `horsVerify`, `horsVerify_sign`), uncovered-index and `r`-subset-resilience predicates, and
  adaptive `r`-signing-query `EUF-r-CMA` experiments and `AI-ROM` games.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction`: unconditional `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |K|) + ((r + 1) * T + 1) / |K| + P / (|Salt| * |R|) + ((r + 1) * T + 1) / |R|`
  valid at all boundaries (`t = 0, k = 0, r = 0, P = 0, T = 0`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Bounds`: concrete `(S_adv, T)`-`AI-ROM` bounds
  (exponential, regime-2, balanced square-root via `SaltedSlice.airom_sqrt_of_two_mul_le` and
  `SaltedSlice.airom_sqrt_of_exp_le`, and junk-free `S_adv = 0` pure-ROM corollaries) plus
  asymptotic `Negligible` lifts without redundant salt-size lower bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Separation`: zero-query unsalted (`Salt = Unit`)
  preprocessing attack (`= 1`), concrete few-time separation (`= 1` vs `< 1 / 4`), and closed
  non-vacuity and boundary witnesses.
-/
