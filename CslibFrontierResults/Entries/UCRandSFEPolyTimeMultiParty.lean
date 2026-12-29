/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeMultiParty

/-!
# Collected results: multi-party randomized polynomial-time SFE over malicious GMW hybrids
-/

register_result "uc-randsfe-polytime-multiparty" where
  title := "Synchronous-barrier intermediate step: randomized polynomial-time multi-party SFE \
    emulation over malicious GMW hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_randSFEOfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_randSFEOfHCom2OT_emulatesOn_fsfeRandPolyTime_of_syncBarrier
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212 and #5285 (supporting #5293, #10521, and \
    #11047), with no computational hardness assumptions, in this library's constant-party \
    (n >= 1), single-session, static-corruption, pull-based uniform strict-PPT word-port UC model. \
    Emulates circuit-free fsfeRandPolyTime over three hybrids of local ideal subroutines: explicit \
    broadcast fMultiBCWord with fMultiHComWord and pairwise fHComMulWord; pairwise fHCom2Word and \
    fHComMulWord; and pairwise fHCom2Word with bit OT fot Bool. The last two keep implicit \
    authenticated broadcast transcripts, the bit-OT protocol keeps inline authenticated channels, \
    and all three keep the synchronous finalizeWire and abort barriers of the underlying \
    protocols. Emulation and concrete witnesses require SteadyAdversaryAdmissible adversaries, \
    execution-cut profiles require HasPolyRequestCost environments, the uncapped bit-OT profile \
    requires a polynomial call bound unless Cset is downward closed, and \
    Computational.ConcreteProfile.ofRuntime bounds only the environment and sampler with \
    reply-cap floor 0. Computational.Realizes, Computational.BoundedEmulation, and equivalence \
    with interactive Turing machine UC are not claimed."
