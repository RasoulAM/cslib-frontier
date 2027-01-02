/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Preimage
public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Separation

/-!
# Salted Sponge Security in the `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Defs`: salted sponge hash over rate `R`,
  capacity `C`, and salt `Salt` (reusing `Cslib.Crypto.Sponge.absorbStep` and
  `Cslib.Crypto.Sponge.squeeze`), oracle programs, collision/preimage games, and the generalized
  deterministic Claim 7.8 lemma.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Collision`: `BF-ROM`, `AI-ROM`, and asymptotic
  `Negligible` collision bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Preimage`: `BF-ROM`, `AI-ROM`, and asymptotic
  `Negligible` random-target preimage bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Separation`: zero-query unsalted attacks,
  concrete `salted_vs_unsalted_sponge_separation` witness, and non-vacuity witnesses.
-/
