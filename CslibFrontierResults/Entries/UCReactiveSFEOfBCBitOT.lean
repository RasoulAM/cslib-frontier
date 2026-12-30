/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBCBitOT

/-!
# Collected results: synchronous-barrier reactive `n`-party SFE over explicit broadcast and bit OT
-/

register_result "uc-reactive-sfe-of-bc-bitot" where
  title := "Synchronous-barrier multi-round reactive n-party SFE over explicit broadcast and bit \
    OT (intermediate step)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_reactiveSFEOfBCBitOT_emulatesOn_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBCBitOT_concreteEmulates_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfBCBitOT_compSim_le,
    Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFEOfBCBitOT_eq_of_le_one,
    Cslib.Crypto.Protocols.UC.negligible_reactiveSFEOfBCBitOTErr
  ]
  review := .recorded
  scope := "Library-original intermediate composition step toward #1212, #5285, and #10521 \
    (no claim of historical novelty or external textbook endpoint; background context in \
    Canetti2020, GoldreichMicaliWigderson1987, Goldreich2004, and BrassardCrepeauRobert1987). \
    Composes reactiveSFEHybrid with authGMWWordProtocolOfBCBitOT at reactiveSFECap to emulate \
    fReactiveSFE n cfg F (and fReactiveSFECircuitFamily n cfg C via \
    reactiveSFECircuitFamily_eval_eq) with zero computational hardness assumptions and no \
    corruption threshold, using only two separate local (non-global, simulator-emulated, not \
    joint-state-merged) 1-bit-payload instances of explicit ideal broadcast fMultiBCWord and \
    local bidirectional 1-out-of-2 bit OT fot Bool in nested dynamic-SID sessions (no shared \
    broadcast transcript, no OT reversal, broadcast not realized from point-to-point channels, \
    inline authenticated point-to-point channels). Constant fixed party count n (not n(κ)), \
    single session, static corruption, deterministic transitions, write-once round-prefix-gated \
    inputs, corruption-gated abort, pull-based monolithic-state uniform strict-PPT word-port UC \
    model; neither unrestricted Computational.Realizes, nor Computational.BoundedEmulation, nor \
    equivalence with interactive Turing machine UC is claimed. Retains the synchronous \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort barriers \
    inherited from authGMWWordProtocolOfBCBitOT. Pointwise bounds (external-call-indexed via \
    ProbOracleComp.IsQueryBounded, private coins uncharged), exact n ≤ 1 simulation, and \
    negligibility hold for all n : ℕ (including n = 0) and arbitrary circuit families; for n ≥ 2 \
    exact simulation is not claimed at Cset = ∅ or Cset = Finset.univ. Emulation, strict-PPT, and \
    execution-cap theorems require [NeZero n], unary-to-unary polynomial-time maxRounds, wState, \
    and wIn (plus wOut and F for the existential compiler theorem), SteadyAdversaryAdmissible \
    adversaries (#5293; dummyAdversary is eligible with a direct witness), HasPolyRequestCost \
    environments over all reply sequences for Profile.execCut and reactiveSFEExecCutCallTarget \
    (#10521; reactiveSFECallTarget is uncapped), and uniform strict-PPT auxiliary-input samplers \
    in Computational.Close. Issues #1212, #5285, #5293, and #10521 remain open."
