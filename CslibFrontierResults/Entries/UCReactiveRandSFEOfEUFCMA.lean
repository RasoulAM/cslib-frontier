/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfEUFCMA

/-!
# Collected results: randomized multi-round reactive SFE from EUF-CMA signatures and bit OT

Independent-formulation registry entry for the terminal public theorems of
`reactiveRandProtocolOfEUFCMA` in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. Background literature cited
in the defining module is Boneh–Shoup (2023), Brassard–Crépeau–Robert (1987), Canetti (2020),
Dolev–Strong (1983), Goldreich (2004), Goldreich–Micali–Wigderson (1987), and
Goldwasser–Micali–Rivest (1988); no historical novelty or external source-endpoint coverage is
claimed.
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-rand-sfe-of-eufcma" where
  title := "Synchronous-barrier intermediate step: randomized multi-round reactive \
    polynomial-time n-party SFE from EUF-CMA signatures, local fMultiSyncNet, and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_reactiveRandOfEUFCMA_eq_of_univ,
    advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add,
    advantage_reactiveRandOfEUFCMA_compSim_le_eufCma,
    reactiveRandProtocolOfEUFCMA_isPPT,
    reactiveRandSimOfEUFCMA_isPPT,
    reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma,
    reactiveRandOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma,
    reactiveRandOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma,
    execCap_reactiveRandProtocolOfEUFCMA_of_cost,
    isPPT_real_exec_reactiveRandOfEUFCMA_of_cost,
    isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost,
    exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's constant-party, \
    single-session, static-corruption, pull-based, monolithic-state, uniform strict-PPT word-port \
    UC model. Composes reactiveRandHybrid with reactiveSFEProtocolOfEUFCMA on \
    reactiveRandDetCfg cfg wRand for stateful randomized multi-round reactive SFE with abort \
    (fReactiveRandSFE n cfg wRand F, exact per-round uniform tapes BitString.uniformBits \
    (wRand κ); non-dyadic distributions are not treated). Fixed constants n and t : ℕ (not \
    functions of κ). Remaining ideal subroutines are strictly local: two separate fMultiSyncNet \
    instances (per-session round-0 first-write-wins, rogue-key-capable PKI, t + 1 rounds, \
    independent honest n-party key tables, no joint-state merging, 1-bit payload caps) and local \
    bidirectional fot Bool (nested dynamic-SID sessions per unordered pair, no OT reversal, \
    inline authenticated point-to-point channels); no fMultiBCWord, shared broadcast transcript, \
    fMultiSyncSigWord, or fHCom2Word remains. Retained monolithic synchronous barriers: \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort (marked by \
    _of_syncBarrier). Assumption-free theorems (no S.EUFCMA): \
    eval_exec_reactiveRandOfEUFCMA_eq_of_univ (exact ProbComp.eval equality at Finset.univ, all \
    n, t), advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add and \
    advantage_reactiveRandOfEUFCMA_compSim_le_eufCma (pointwise two-forger authGMWEufCmaErr \
    bounds for Cset.card ≤ t ∨ Cset = Finset.univ, all n, t, unbounded A and Z, zero extra \
    external-call overhead from reactiveRandHybrid), protocol/simulator strict-PPT certificates \
    (n ≥ 1), execCap_reactiveRandProtocolOfEUFCMA_of_cost, and both closed IsPPT encBool output \
    laws (n ≥ 1, no steadiness or Cset.card ≤ t threshold; real ExecCap omits Z.IsPPT; ideal law \
    takes hF and omits hCeval and wOut). Under WordSignatureScheme.EUFCMA (standard \
    unrestricted-message EUF-CMA against uniform strict oracle-PPT forgers), for n ≥ 1, fixed t, \
    unary-to-unary polynomial-time maxRounds, wState, wIn, and wRand, proves explicit-simulator \
    and direct dummy-adversary Computational.Witness, Computational.EmulatesOn from \
    reactiveRandOfEUFCMAThresholdSource n t ctl (SteadyAdversaryAdmissible adversaries, \
    HasPolyRequestCost environments, static corruption Cset.card ≤ t ∨ Cset = Finset.univ) into \
    reactiveRandExecCutTarget (Profile.execCut; Computational.Close over uniform strict-PPT \
    auxiliary-input samplers), and \
    exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma \
    compiling reactiveRandDetF once (adding unary wOut and hF). Neither Computational.Realizes, \
    nor Computational.BoundedEmulation, nor Computational.ConcreteEmulates, nor a PKI-free or \
    OT-only realization, nor equivalence with interactive Turing machine UC (Canetti2020) is \
    claimed."

end
