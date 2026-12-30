/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT

/-!
# Collected results: execution-capped computational adaptive UC for the sampled erasing DH-OTP
channel
-/

register_result "uc-adaptive-otp-erasing-execcut" where
  title := "Execution-capped computational adaptive UC emulation for the sampled erasing DH-OTP \
    channel (single-session pull-only snapshot word-port model, AdaptiveProfile.execCut)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_emulatesOn_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_witness_of_ddh,
    Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_dummy_witness_of_ddh,
    Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_witness_of_nonempty,
    Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_concrete_ddh,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_bhOTPChannelSampled
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-two-party (Fin 2), single-session, single-message, pull-only, snapshot erasing \
    adaptive-corruption, uniform strict-PPT word-port UC model (BeaverHaber1992, BonehShoup2023, \
    and Canetti2020 are cited in module docstrings as background/assumption context only; no \
    equivalence to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing storage and coin \
    exposure is claimed). \
    Establishes standalone CorruptionMode.adaptive Computational.AdaptiveEmulatesOn and explicit \
    Computational.AdaptiveWitness (via bhOTPSimSampled and compAdaptiveSim) for the fair-coin \
    sampled erasing DH-OTP channel bhOTPChannelSampled against fsmtGroupAdaptive between matched \
    Computational.AdaptiveProfile.execCut profiles over every control port, with no \
    AdaptiveAdversary.IsSteady or request-cost restriction on the adversary, assuming a \
    polynomial-time computable deterministic group-description schedule d : Nat -> F.Desc over a \
    DecodablePrimeOrderGroupFamily and PrimeOrderGroupFamily.DDH for fun n => PMF.pure (d n). \
    Also includes the DDH-free AdaptiveWitness when A.initial is always nonempty, the concrete \
    DDH + 5 / 2 ^ kappa reduction lemma bhOTPChannelSampled_execCut_concrete_ddh for fixed and \
    sampled auxiliary input reusing explicit strict-PPT bhDDHDistinguisher and \
    bhDDHDistinguisherSampled, and the DDH-free closed uniform strict-PPT output law \
    (IsPPT encBool) for untruncated adaptiveExec of bhOTPChannelSampled in every CorruptionMode. \
    Targets AdaptiveProfile.execCut (requiring polynomial-time computable initial corruption \
    schedules and AdaptiveExecCap, excluding control-port echo-doubling pairs), NOT static \
    Computational.Realizes, NOT static Computational.BoundedEmulation, and NOT \
    Computational.AdaptiveBoundedEmulation (see uc-adaptive-otp-fsmt-execcut-ppt). \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers (not \
    non-uniform advice). Authenticated slots are inlined (not composed over fauth), emulation \
    holds in .adaptive mode only (not .static), and no concrete runtime-indexed DDH transfer, \
    multi-message or multi-session channel, or non-erasing security is claimed."

register_result "uc-adaptive-otp-fsmt-execcut-ppt" where
  title := "Strict-PPT inner machine, closed execution law, and AdaptiveProtocol.IsPPT \
    obstruction for fsmtGroupAdaptive (single-session pull-only snapshot word-port model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.fsmtGroupAdaptive_machine_isPPT,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_fsmtGroupAdaptive,
    Cslib.Crypto.Protocols.UC.not_isPPT_fsmtGroupAdaptive
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-two-party (Fin 2), single-session, single-message, pull-only, snapshot erasing \
    adaptive-corruption, uniform strict-PPT word-port UC model (no equivalence to Canetti's ITM UC \
    model is claimed). \
    For a polynomial-time computable deterministic schedule d : Nat -> F.Desc over a \
    DecodablePrimeOrderGroupFamily, proves that the inner machine of fsmtGroupAdaptive is uniform \
    strict PPT and that its untruncated adaptiveExec output law is closed IsPPT encBool (without \
    DDH) in every CorruptionMode for every strict-PPT ideal adversary with polynomial-time \
    computable initial corruption schedule and every strict-PPT environment satisfying \
    AdaptiveAdversaryCap. Conversely, not_isPPT_fsmtGroupAdaptive proves unconditionally (for any \
    d) that fsmtGroupAdaptive fails AdaptiveProtocol.IsPPT because fsmtGroupReveal exposes \
    s.smt.msg unsanitized on unreachable AdaptiveSmtState values, violating the state-independent \
    AdaptiveProtocol.PPTCertificate.view_le bound; consequently \
    Computational.AdaptiveBoundedEmulation does not hold for fsmtGroupAdaptive as defined, and \
    the companion emulation results target AdaptiveProfile.execCut rather than static \
    Computational.Realizes or Computational.BoundedEmulation."

register_result "uc-adaptive-otp-erasing-execcut-composition" where
  title := "Execution-capped single-session erasing adaptive UC composition for the sampled \
    erasing DH-OTP channel (pull-only snapshot word-port model, AdaptiveProfile.execCut)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_emulatesOn_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_witness_of_ddh,
    Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_ddh,
    Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_witness_of_nonempty,
    Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_composeAdaptive_bhOTPChannelSampled,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_composeAdaptive_fsmtGroupAdaptive_bhOTPSimSampled
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-two-party (Fin 2), single-session, single-message, pull-only, snapshot erasing \
    adaptive-corruption, uniform strict-PPT word-port UC model (no equivalence to Canetti's ITM UC \
    model, Theorem 3, or Section 7.1.1 non-erasing storage is claimed). \
    Lifts standalone bhOTPChannelSampled emulation against fsmtGroupAdaptive through \
    single-session composeAdaptive under any .erasing, strict-PPT, \
    AdaptiveHybridProtocol.IsReachableReplyBounded outer caller rho with polynomial-time \
    party-index decoding, using exact ideal-world regrouping for unmodified bhOTPSimSampled with \
    no all-states CorruptSync or call-bound hypothesis. \
    Covers: matched AdaptiveProfile.execCut dummy-adversary and general-adversary \
    AdaptiveWitness and AdaptiveEmulatesOn over every control port in CorruptionMode.adaptive \
    with no AdaptiveAdversary.IsSteady or request-cost restriction on the outer adversary (reusing \
    isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled from ErasingSamplingComposition) \
    under PrimeOrderGroupFamily.DDH for fun n => PMF.pure (d n) and polynomial-time computable d; \
    DDH-free matched execCut AdaptiveWitness when A.initial is always nonempty (requiring neither \
    rho.IsPPT nor polynomial-time party-index decoding); concrete \
    DDH + 5 / 2 ^ kappa reduction lemma on adaptiveInnerTester (fixed and sampled auxiliary input, \
    reusing explicit strict-PPT bhDDHDistinguisher and bhDDHDistinguisherSampled); and DDH-free, \
    steadiness-free closed IsPPT encBool output laws for both untruncated composed executions \
    (real in every CorruptionMode, ideal in .adaptive mode with bhOTPSimSampled). \
    Targets AdaptiveProfile.execCut (not static Computational.Realizes, \
    Computational.BoundedEmulation, or Computational.AdaptiveBoundedEmulation); \
    Computational.Close uses uniform strict-PPT auxiliary-input samplers (not non-uniform advice), \
    and no concrete runtime-indexed DDH transfer, multi-session composition, or non-erasing \
    security is claimed."
