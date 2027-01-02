/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Engine
public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Separation

/-!
# Salted Random-Oracle GGM Tree PRF Security in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Defs`: pure and oracle-query evaluation of the
  depth-`d` salted GGM tree (`ggmEval`, `ggmEvalM`), adaptive multi-query PRF experiments and
  `AI-ROM` games, query bounds, and exact zero-advantage edge cases (`d = 0`, `q = 0`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Engine`: `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`
  concrete distinguishing bounds (`bfrom_saltedGgm_le`, `airom_saltedGgm_le`,
  `airom_saltedGgm_sqrt_le`) and the asymptotic `Negligible` corollary
  (`negligible_airom_saltedGgm`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Separation`: zero-RO-query two-PRF-query unsalted
  (`Salt = Unit`) preprocessing distinguisher, its `1 - 1 / |Seed|` advantage lower bound, the
  concrete separation witness `salted_vs_unsalted_ggm_separation`, and non-vacuity examples.
-/
