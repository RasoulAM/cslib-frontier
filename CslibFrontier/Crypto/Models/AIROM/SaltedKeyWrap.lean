/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Separation

/-!
# Salted Random-Oracle Deterministic Authenticated Key Wrapping in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted deterministic SIV key-wrapping specialization of
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs`: single-`BitString kLen` random-oracle
  key-wrapping primitives (`WrappedKey`, `saltedKeyWrap`, `saltedKeyUnwrap`), correctness,
  tidiness, injectivity, two-query oracle programs, adaptive `INT-CTXT`, `IND-CCA` (nonce-free
  DAE), and wrap-only `IND$-CPA` games, and query bounds (including tight `(qw + qu + 1) * T` for
  the ideal experiment).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Security`: `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM`, and asymptotic `Negligible` security bounds for `INT-CTXT`, `IND-CCA`, and
  wrap-only `IND$-CPA`, derived via a private oracle-projection bridge from `SaltedSIV`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Separation`: zero-RO-query preprocessing
  attacks on the unsalted (`Salt = Unit`) scheme (including the `qw = 1`, `kLen * 2 ^ kLen`-advice
  wrap-only `IND$-CPA` break), the concrete separation witness
  `salted_vs_unsalted_keyWrap_separation` (`>= 1/2` unsalted vs `< 1/4` salted across all three
  notions), and closed `T = 1`, boundary, and `S = 2 ^ n` witnesses.
-/
