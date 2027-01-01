/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Separation

/-!
# Salted Binary-Tree GGM Puncturable PRF in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Defs`: depth-`d` salted binary-tree GGM PPRF
  definitions, puncturing correctness (`evalPunctured_eq_of_ne`), selective punctured
  pseudorandomness experiments/games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Security`: concrete `BF-ROM` bound
  (`bfrom_saltedPprf_le`), linear and balanced square-root `AI-ROM` bounds (`airom_saltedPprf_le`,
  `airom_saltedPprf_le_sqrt`), and asymptotic `Negligible` corollary
  (`negligible_airom_saltedPprf`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Separation`: zero-RO-query unsalted lookup-table
  attack (`unsaltedPprfTableAdversary`, `advantage_unsaltedPprfTableAdversary_ge`) and concrete
  separation witness (`salted_vs_unsalted_pprf_separation`).

The internal module `CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Hybrid` defines the two-sided
path hybrid and proves the adjacent-hop `BF-ROM` bound (`eval_pprfHybridExp_step_le`) used by
`Security`, and is not re-exported by this umbrella module.
-/
