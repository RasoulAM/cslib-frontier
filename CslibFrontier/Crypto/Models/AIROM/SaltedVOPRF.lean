/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.DLEQ
public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Separation

/-!
# Salted Random-Oracle Verifiable Oblivious PRF in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted RFC 9497-style Diffie-Hellman Verifiable Oblivious PRF
(VOPRF) from `CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.{Defs,BFROM,AIROM,DLEQ,Separation}`:
the blind-evaluate-unblind protocol with exact correctness and perfect client blindness, the salted
Chaum-Pedersen DLEQ proof with completeness, special soundness, and concrete and asymptotic
`BF-ROM` / `AI-ROM` soundness against malicious servers, adaptive pseudorandomness reduced (via an
explicit simulator) to the salted VRF bounds of `CslibFrontier.Crypto.Models.AIROM.SaltedVRF`
with conditional `AI-ROM` reduction steps, and an unsalted preprocessing DLEQ forgery with a
concrete salted-vs-unsalted separation.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVOPRFDomain`, `Cslib.Crypto.AIROM.saltedVoprfEval`,
  `Cslib.Crypto.AIROM.saltedVoprfBlind`, `Cslib.Crypto.AIROM.saltedVoprfEvaluate`,
  `Cslib.Crypto.AIROM.saltedVoprfUnblind`, `Cslib.Crypto.AIROM.saltedVoprfFinalize`,
  `Cslib.Crypto.AIROM.saltedVoprfBlindSample`: PRF and blind-evaluate-unblind protocol.
* `Cslib.Crypto.AIROM.DleqRel`, `Cslib.Crypto.AIROM.DleqProof`, `Cslib.Crypto.AIROM.dleqProve`,
  `Cslib.Crypto.AIROM.dleqVerify`, `Cslib.Crypto.AIROM.DleqForgery`,
  `Cslib.Crypto.AIROM.dleqSoundExperiment`, `Cslib.Crypto.AIROM.dleqSoundGame`: salted DLEQ proofs
  and their soundness experiment.
* `Cslib.Crypto.AIROM.saltedVoprfRealExperiment`, `Cslib.Crypto.AIROM.saltedVoprfIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedVoprfHitExperiment`, `Cslib.Crypto.AIROM.saltedVoprfRealGame`,
  `Cslib.Crypto.AIROM.saltedVoprfIdealGame`: adaptive pseudorandomness experiments and games.
* `Cslib.Crypto.AIROM.saltedVoprfVrfSpec`, `Cslib.Crypto.AIROM.saltedVoprfToVrf`: the explicit
  VOPRF-to-VRF reduction.
* `Cslib.Crypto.AIROM.unsaltedDleqAdversary`: unsalted preprocessing DLEQ forger.

## Main results

* `Cslib.Crypto.AIROM.saltedVoprf_finalize_eq_eval`,
  `Cslib.Crypto.AIROM.eval_saltedVoprfBlindSample_eq`, `Cslib.Crypto.AIROM.dleqVerify_prove`,
  `Cslib.Crypto.AIROM.dleq_challenge_unique`: correctness, blindness, DLEQ completeness and special
  soundness.
* `Cslib.Crypto.AIROM.bfrom_dleqSound_le`, `Cslib.Crypto.AIROM.airom_dleqSound_le`,
  `Cslib.Crypto.AIROM.airom_dleqSound_le_two`,
  `Cslib.Crypto.AIROM.airom_dleqSound_le_of_zero_advice`, `Cslib.Crypto.AIROM.negligible_dleqSound`:
  DLEQ soundness.
* `Cslib.Crypto.AIROM.bfrom_saltedVoprf_le`, `Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVoprf_of_hit_le`: `BF-ROM` pseudorandomness and
  conditional `AI-ROM` reduction steps.
* `Cslib.Crypto.AIROM.succProbability_unsaltedDleqAdversary_eq`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_dleq_separation`: unsalted forgery and separation.
-/
