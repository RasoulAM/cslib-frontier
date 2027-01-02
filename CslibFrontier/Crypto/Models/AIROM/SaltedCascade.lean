/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.OuterStage
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Coupling
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Separation

/-!
# Salted Variable-Length Cascade / NMAC PRF Security in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs`: bounded block messages (`BlockMsg`), pure
  and oracle-query Cascade / NMAC evaluation (`cascadeState`, `nmacEval`, `cascadeStateM`,
  `nmacEvalM`), adaptive multi-query real and ideal PRF experiments and `AI-ROM` games, query
  bounds, and the exact zero-advantage edge case at `q = 0`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.OuterStage`: intermediate hybrid
  `saltedCascadeHybridExp` and the outer-key slice-planting `BF-ROM` bound
  `bfrom_saltedCascade_outer_le`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Coupling`: lazy-table coupling and
  inner-cascade collision-avoidance `BF-ROM` bound `bfrom_saltedCascade_inner_le`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Security`: combined `(P, T)`-`BF-ROM` bound
  (`bfrom_saltedCascade_le`), general and balanced square-root `(S, T)`-`AI-ROM` bounds
  (`airom_saltedCascade_le`, `airom_saltedCascade_sqrt_le`), and the asymptotic `Negligible` lift
  (`negligible_airom_saltedCascade`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Separation`: zero-RO-query three-PRF-query
  unsalted (`Salt = Unit`) preprocessing distinguisher, its `1 - 1 / |K|` advantage lower bound,
  the concrete separation witness `salted_vs_unsalted_cascade_separation`, and non-vacuity
  examples.
-/
