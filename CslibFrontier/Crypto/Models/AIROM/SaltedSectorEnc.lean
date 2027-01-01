/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Separation

/-!
# Salted Random-Oracle Sector-Tweakable Stream Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs`: domain-separated salted RO
  sector-tweakable stream encryption (`encrypt`, `decrypt`, `decrypt_encrypt`), `L`-query mask
  evaluation (`querySectorM`), parameterized sector loops and experiments, adaptive distinct-tweak
  `q`-sector `IND$-CPA` and left-vs-right `IND-CPA` experiments and `AI-ROM` games, and query
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Security`: concrete `(P, T)`-`BF-ROM` and
  `(S, T)`-`AI-ROM` bounds (`bfrom_realRand_le`, `bfrom_lr_le`, `airom_realRand_le`,
  `airom_realRand_le_sqrt`, `airom_lr_le`, `airom_lr_le_sqrt`) and asymptotic `Negligible`
  corollaries (`negligible_airom_realRand`, `negligible_airom_lr`) obtained without `hSalt` or
  `PolynomiallyBounded L` by currying sector blocks.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Separation`: zero-RO-query one-sector-query
  indicator-table break on the unsalted (`Salt = Unit`) scheme, the concrete separation witness
  `salted_vs_unsalted_sectorEnc_separation`, and non-vacuity examples exercising `T >= 1`.
-/
