/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Separation

/-!
# Salted Random-Oracle Public-Key VRF in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted random-oracle public-key Verifiable Random Function
(VRF) definitions, completeness and strong public-key uniqueness theorems, adaptive pre- and
post-challenge `q`-evaluation-query `BF-ROM` and `AI-ROM` pseudorandomness reductions (concrete and
asymptotic `Negligible` via the polynomial-factor bit-fixing budget family), and the unsalted
preprocessing table-lookup attack and concrete separation witness from
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.{Defs,BFROM,AIROM,Separation}`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVRFDomain`, `Cslib.Crypto.AIROM.SaltedVRFSpec`,
  `Cslib.Crypto.AIROM.saltedVrfEval`, `Cslib.Crypto.AIROM.saltedVrfVerify`: public-key unique-proof
  salted VRF construction with secret-key evaluation and public-key-only verification.
* `Cslib.Crypto.AIROM.SaltedVRFAction`, `Cslib.Crypto.AIROM.SaltedVRFInput`,
  `Cslib.Crypto.AIROM.SaltedVRFOnline`, `Cslib.Crypto.AIROM.SaltedVRFAdversary`: adaptive pre- and
  post-challenge evaluation and challenge-distinguishing adversary interface.
* `Cslib.Crypto.AIROM.saltedVrfRealExperiment`, `Cslib.Crypto.AIROM.saltedVrfIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedVrfHitExperiment`, `Cslib.Crypto.AIROM.saltedVrfForgeExperiment`,
  `Cslib.Crypto.AIROM.saltedVrfRealGame`, `Cslib.Crypto.AIROM.saltedVrfIdealGame`: adaptive
  `q`-query pseudorandomness, proof-hitting, and proof-extraction experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.keyedBitStringVRFSpec`, `Cslib.Crypto.AIROM.unsaltedVrfTableAdversary`:
  concrete keyed unique-proof VRF specification and unsalted preprocessing attack.

## Main results

* `Cslib.Crypto.AIROM.saltedVrfVerify_eval`, `Cslib.Crypto.AIROM.saltedVrfVerify_unique`:
  completeness and strong (output and proof) public-key uniqueness.
* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_pkProb`, `Cslib.Crypto.AIROM.bfrom_saltedVrf_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_injective`,
  `Cslib.Crypto.AIROM.bfrom_saltedVrfHit_eq_forge`,
  `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge`,
  `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge_of_injective`: concrete `(P, T)`-`BF-ROM` adaptive
  pseudorandomness reductions to proof-hitting and publicly verifiable proof extraction.
* `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_pkProb`, `Cslib.Crypto.AIROM.airom_saltedVrf_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_injective`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_forge`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_forge_of_injective`: concrete `(S, T)`-`AI-ROM` bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedVrf`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_injective`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge_injective`: asymptotic `AI-ROM`
  adaptive pseudorandomness theorems.
* `Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_eq`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation`: unsalted preprocessing attack and
  concrete salted-vs-unsalted separation (`3 / 4` vs `< 1 / 4`).
-/
