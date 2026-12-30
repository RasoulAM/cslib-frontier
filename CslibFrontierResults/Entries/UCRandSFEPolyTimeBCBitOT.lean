/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeBCBitOT

/-!
# Collected results: randomized polynomial-time SFE over explicit broadcast and bit OT
-/

register_result "uc-randsfe-polytime-bc-bitot" where
  title := "Synchronous-barrier intermediate step: randomized polynomial-time SFE over explicit \
    broadcast and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_randSFEOfBCBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212 and #5285 (supporting #5293, #10521, and \
    #11047), with zero computational hardness assumptions, in this library's constant-party \
    (fixed n >= 1), single-session, static-corruption (no threshold), pull-based uniform \
    strict-PPT word-port UC model. Lifts randSFEProtocolOfBCBitOT directly to circuit-free \
    fsfeRandPolyTime for one-shot deterministic polynomial-time functions of (1^kappa, x_0 || ... \
    || x_{n-1} || r) with a single uniform polynomial-length random tape wRand kappa and \
    unary-computable widths wIn, wRand, and wOut (no reactive functionalities or non-dyadic \
    distributions), over two separate local (non-global, simulator-emulated, not \
    joint-state-merged) instances of explicit broadcast fMultiBCWord (1-bit payload caps) and \
    local bidirectional 1-out-of-2 bit OT fot Bool (nested dynamic sessions beneath each \
    unordered pair, no OT reversal), with inline authenticated point-to-point channels and \
    adversary-supplied challenge bit lists. Retains monolithic synchronous barriers inherited from \
    AuthGMWWordOfBCBitOT (AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated AuthGMWNetQ.abort, and \
    slot-1 Finset.Nonempty-gated MultiHComNetQ.abort). Proves Computational.EmulatesOn into both \
    maliciousGMWCircuitFamilyTarget (gating only on Z.IsPPT) and Computational.Profile.execCut \
    (gating on Z.IsPPT and ExecCap), requiring SteadyAdversaryAdmissible adversaries; source \
    profile randSFEOfBCBitOTExecCutSource requires HasPolyRequestCost (excluding reply-feedback \
    environments), while randSFEOfBCBitOTSource imposes a polynomial external-call bound after \
    absorbing the adversary unless Cset is downward closed. Closed untruncated strict-PPT output \
    laws drop steadiness and still require AdversaryRequestCostBounded and HasPolyRequestCost. \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers. Neither \
    Computational.Realizes, Computational.BoundedEmulation, nor equivalence with interactive \
    Turing machine UC is claimed."
