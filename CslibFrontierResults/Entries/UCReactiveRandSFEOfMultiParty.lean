/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfMultiParty

/-!
# Collected results: randomized multi-round reactive SFE over multiparty malicious GMW hybrids
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-rand-sfe-of-multiparty" where
  title := "Synchronous-barrier intermediate step: randomized multi-round reactive n-party SFE \
    emulation over multiparty malicious GMW hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_reactiveRandSFEOfMultiParty_emulatesOn_of_syncBarrier,
    reactiveRandOfBC_concreteWitness_of_syncBarrier,
    reactiveRandOfHCom2_concreteWitness_of_syncBarrier,
    reactiveRandOfHCom2OT_concreteWitness_of_syncBarrier,
    advantage_reactiveRandOfHCom2OT_compSim_le
  ]
  review := .recorded
  scope := "Original library composition (intermediate step toward #1212 and #5285) in \
    this library's constant-party, single-session, static-corruption, pull-based, uniform \
    strict-PPT word-port UC model, with no computational hardness assumptions relative to the \
    local (non-global) ideal subroutines. Neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation nor equivalence with interactive Turing machine UC is claimed. \
    Realizes the randomized reactive functionality fReactiveRandSFE n cfg wRand F by running the \
    coin-sharing hybrid on top of three deterministic protocols: over explicit broadcast \
    fMultiBCWord with fMultiHComWord and pairwise fHComMulWord; over pairwise fHCom2Word and \
    fHComMulWord; and over pairwise fHCom2Word and bit OT fot Bool. The last two keep implicit \
    authenticated broadcast transcripts, the bit-OT protocol also keeps inline authenticated \
    channels and calls fot Bool in one direction only, and all three keep the monolithic \
    synchronous finalizeWire and the corruption-gated abort barriers of the underlying protocols. \
    F is a polynomial-time transition with unary-computable round count and widths, compiled once \
    into one circuit family for all three protocols; each completed round draws a fresh uniform \
    tape of wRand bits, and other distributions are not treated. Emulation and concrete witnesses \
    need fixed n >= 1 and SteadyAdversaryAdmissible adversaries. Execution-cut targets need \
    HasPolyRequestCost environments; the uncapped targets admit every strict-PPT environment, \
    except that the bit-OT protocol needs a polynomial bound on external calls unless the \
    corruption set is downward closed. Runtime budgets bound only the environment and sampler, \
    with reply-cap floor 0. Pointwise advantage bounds and exact simulation under full corruption \
    hold for every n (including 0) and arbitrary adversaries and environments. Execution caps and \
    closed strict-PPT real and ideal output laws need only strict-PPT adversaries with \
    AdversaryRequestCostBounded and HasPolyRequestCost environments."

register_result "uc-reactive-rand-sfe-compose" where
  title := "Shared coin-sharing composition infrastructure for randomized multi-round reactive \
    n-party SFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_reactiveRandCompose_eq,
    reactiveRandCompose_execCut_witness
  ]
  review := .recorded
  scope := "Original shared composition infrastructure in this library's constant-party, \
    single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model. \
    Neither unrestricted Computational.Realizes nor Computational.BoundedEmulation nor \
    equivalence with interactive Turing machine UC is claimed. Composes reactiveRandHybrid with \
    any deterministic reactive SFE protocol pi and simulator S for reactiveRandDetF n cfg wRand F, \
    transferring exact simulation (for every n including 0, and unconditionally under full \
    corruption) and execution-cut witnesses (for fixed n >= 1, SteadyAdversaryAdmissible \
    adversaries, HasPolyRequestCost environments, and unary-computable widths) with zero extra \
    external-call overhead."

end
