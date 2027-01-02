/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation

/-!
# Collected results: randomized multi-round reactive polynomial-time SFE over ideal bit OT
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-rand-sfe-functionality" where
  title := "Ideal randomized multi-round reactive SFE: PPT, reply cap, and zero-tape recovery"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    fReactiveRandSFE_isPPT,
    fReactiveRandSFE_replyCap,
    execCap_fReactiveRandSFE_of_cost,
    eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero,
    witness_fReactiveRandSFE_fReactiveSFE_of_wRand_eq_zero
  ]
  review := .recorded
  scope := "Library-original ideal functionality fReactiveRandSFE n cfg wRand F in this library's \
    constant-party, single-session, static-corruption, pull-based binary word-port UC model \
    (not interactive Turing machine UC). Each completed round r < cfg.maxRounds κ independently \
    samples a fresh exact fixed-length uniform tape BitString.uniformBits (wRand κ); non-dyadic \
    distributions outside fixed-length uniform tapes are not treated. Uniform strict PPT and \
    reply-cap certificates require fixed n ≥ 1 (NeZero n), ideal-side ExecCap requires n ≥ 1, \
    PolynomiallyBounded cfg.wOut, and HasPolyRequestCost, and zero-tape execution recovery \
    holds for all n : ℕ (including n = 0) and arbitrary adversaries and environments."

register_result "uc-reactive-rand-sfe-exact-simulation" where
  title := "Exact zero-error multi-round XOR coin-sharing simulation for randomized reactive SFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_reactiveRandHonestSim_eq,
    eval_exec_reactiveRandSim_eq,
    eval_exec_reactiveRand_compSim_eq
  ]
  review := .recorded
  scope := "Library-original exact (zero-error) multi-round product-PMF tape-share coupling \
    showing that reactiveRandProtocol over ideal deterministic fReactiveSFE emulates \
    fReactiveRandSFE with exact ProbComp.eval equality for every constant party count n : ℕ \
    (including n = 0), every static corruption set Cset (including ∅ and Finset.univ), every \
    transition function F, every adversary, and every unbounded environment in this library's \
    single-session pull-based UC model (not ITM UC)."

register_result "uc-reactive-rand-sfe-polytime-of-bit-ot" where
  title := "Synchronous-barrier intermediate step: randomized multi-round reactive \
    polynomial-time n-party SFE emulation over local ideal bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_reactiveRandSFEOfBitOT_emulatesOn_of_syncBarrier,
    reactiveRand_emulatesOn_execCut,
    reactiveRand_execCut_concreteWitness,
    reactiveRand_execCut_dummy_witness,
    reactiveRandOfBitOT_emulatesOn_execCut_of_syncBarrier,
    reactiveRandOfBitOT_execCut_dummy_witness_of_syncBarrier,
    reactiveRandOfBitOT_execCut_admissible_witness_of_syncBarrier,
    reactiveRandOfBitOT_concreteWitness_of_syncBarrier,
    advantage_reactiveRandOfBitOT_compSim_le,
    advantage_reactiveRandOfBitOT_compSim_le_of_exact,
    negligible_reactiveRandOfBitOTErr,
    execCap_reactiveRandProtocol_of_cost,
    execCap_reactiveRandProtocolOfBitOT_of_cost,
    isPPT_real_exec_reactiveRand_of_cost,
    isPPT_ideal_exec_reactiveRand_of_cost,
    isPPT_real_exec_reactiveRandOfBitOT_of_cost,
    isPPT_ideal_exec_reactiveRandOfBitOT_of_cost,
    reactiveRandProtocolOfBitOT_isPPT,
    reactiveRandSimOfBitOT_isPPT
  ]
  review := .recorded
  scope := "Library-original unconditional (zero computational hardness assumptions) UC emulation \
    for stateful randomized multi-round reactive polynomial-time n-party SFE with abort, both \
    over ideal deterministic fReactiveSFE (error 0) and end-to-end over local ideal pairwise bit \
    OT fot Bool alone (_of_syncBarrier). Constant party count n ≥ 1 (all n : ℕ for pointwise \
    advantage bounds and negligibility), single session, static corruption, exact per-round \
    uniform tapes BitString.uniformBits (wRand κ), SteadyAdversaryAdmissible adversaries and \
    HasPolyRequestCost environments for Profile.execCut (steadiness-free closed strict-PPT output \
    laws and ExecCap under AdversaryRequestCostBounded), uniform strict-PPT auxiliary-input \
    samplers. The bit-OT theorems inherit the synchronous-barrier, Finset.Nonempty-gated abort, \
    corruption-set branching, implicit non-equivocating broadcast via shared transcripts, inline \
    authenticated channels, and bidirectional nested dynamic-SID local fot Bool stand-ins of \
    ReactiveSFE.OfBitOT. Neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation nor equivalence with ITM UC is claimed."

end
