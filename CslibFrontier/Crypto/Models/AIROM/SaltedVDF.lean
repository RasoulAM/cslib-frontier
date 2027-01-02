/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Separation

/-!
# Salted Random-Oracle Wesolowski VDF in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle Wesolowski-style Verifiable Delay Function
formalization over an abstract commutative group `G` built on `Cslib.Crypto.Protocols.PietrzakVDF`
and `Cslib.Crypto.Protocols.WesolowskiVDF`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs`: structured statement/claim records,
  salted completeness (`saltedVdfVerify_prove`), adaptive soundness and prime-divisor hitting
  experiments/games, two-stage adaptive-root extraction game (`saltedVdfAdaptiveRootGame`),
  and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional`: unconditional `(P, T)`-`BF-ROM`
  sticky-latch bad-challenge bound (`bfrom_saltedVdfAnyBad_le`), prime-challenge order-divisor
  bounds (`bfrom_saltedVdfDivisorHit_le`, `bfrom_saltedVdfDivisorHit_le_of_prime_card`), and
  zero-RO-query group soundness bound (`bfrom_saltedVdfSoundness_zero_queries_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction`: concrete `(P, T)`-`BF-ROM` adaptive
  root-extraction reduction (`bfrom_saltedVdfSoundness_le`, backed by the target-planting coupling
  in `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM`: concrete `(S, T)`-`AI-ROM`, balanced
  square-root, junk-free `S = 0` pure-`ROM`, and sharp `Filter.Eventually` asymptotic `Negligible`
  lifts for both unconditional prime-divisor hitting and conditional adaptive-root soundness
  reduction steps.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  preprocessing break (`succProbability_unsaltedVdfCheatAdversary_eq_one`), concrete separation
  witness (`salted_vs_unsalted_vdf_separation`: `= 1` unsalted vs `< 1 / 4` salted at `T = 0` and
  `T = 1`), closed `T = 1` non-vacuity examples, and a low-order group counterexample.
-/
