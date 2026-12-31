/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TwoParty

/-!
# Collected results: broadcast-free two-party multi-round reactive SFE over malicious GMW hybrids
-/

register_result "uc-reactive-sfe-twoparty" where
  title := "Synchronous-barrier intermediate step: broadcast-free two-party multi-round reactive \
    SFE emulation over local bit OT and commitment hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_reactiveSFE2_emulatesOn_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfBitOT_concreteEmulates_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFE2OfHComAnd_compSim_eq
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier
  ]
  review := .recorded
  scope := "Original library composition (original := true, sources := []; synchronous-barrier \
    intermediate step; neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation) in this library's fixed two-party (n = 2), single-session, \
    static-corruption (all four sets empty, {0}, {1}, {0, 1}), pull-based, uniform strict-PPT \
    word-port UC model with zero computational hardness assumptions relative to the local ideal \
    subroutines. Cites BrassardCrepeauRobert1987, Canetti2020, Goldreich2004, and \
    GoldreichMicaliWigderson1987 only as background context; no equivalence with interactive \
    Turing machine UC is claimed. Composes reactiveSFEHybrid 2 for deterministic polynomial-time \
    transitions with all three broadcast-free two-party authenticated-GMW word-state protocols \
    targeting fAuthGMWWord 2 (reactiveSFECap 2 cfg C) (specializing to fReactiveSFECircuitFamily \
    via reactiveSFECircuitFamily_eval_eq, and compiling F once in \
    exists_reactiveSFE2_emulatesOn_of_syncBarrier): (1) reactiveSFE2ProtocolOfBitOT over local \
    ideal 1-out-of-2 bit OT fot Bool alone (including party-swapped (fot Bool).embedPair 1 0 _; \
    no OT reversal, no fMultiBCWord, no fMultiHComWord, and no shared broadcast transcript, \
    unlike ReactiveSFE.OfBitOT which retains implicit broadcast transcripts even at n = 2); \
    (2) computable reactiveSFE2ProtocolOfHCom2 over local ideal fHCom2Word and fMulOTWord; and \
    (3) computable reactiveSFE2ProtocolOfHComAnd over local ideal fHComAndWord and fMulOTWord, \
    achieving exact zero-error ProbComp.eval equality whenever both parties share corruption \
    status (empty or {0, 1}). All three endpoints retain the monolithic synchronous \
    AGMWNetQ.finalizeWire barrier and Finset.Nonempty-gated AGMWNetQ.abort inherited from \
    authGMW2HybridWord, model point-to-point authenticated channels inline in the underlying \
    commitment/OT/committed-AND layers, and accept adversary-supplied challenge bit lists in the \
    committed-AND and committed-multiplication layers. Negligibility requires \
    PolynomiallyBounded (reactiveSFECap 2 cfg C) (plus PolynomiallyBounded q for \
    reactiveSFE2OfBitOTErr). Source profiles restrict general adversaries to \
    SteadyAdversaryAdmissible (dummyAdversary is eligible with a direct Profile.execCut \
    witness). Profile.execCut targets pair with HasPolyRequestCost environments (discharging the \
    Cset = {1} call bound of reactiveSFE2ProtocolOfBitOT with no call-count predicate in the \
    profile), whereas call-indexed reactiveSFECallTarget imposes no Computational.ExecCap. \
    ConcreteProfile.ofRuntime bounds only (Z, draw) with reply-cap floor 0, and \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers. For OfHCom2 \
    and OfHComAnd, protocol IsPPT, real ExecCap, and closed real IsPPT require only binary-output \
    cfg.maxRounds (admitting exponential round schedules such as 2^kappa; OfBitOT inherits unary \
    cfg.maxRounds) and no steadiness; closed ideal IsPPT likewise requires no steadiness and no \
    separate F computability premise."
