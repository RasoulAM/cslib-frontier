/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.TypedPush

/-!
# Collected results: statically typed push-semantics realization of Hashed-DH UC OPRF
-/

register_result "uc-typedpush-oprf" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) realization of \
    fixed-party static-corruption Hashed-DH (`2HashDH`) UC OPRF with explicit fuel/query budgets \
    and timeout sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
  Cslib.Crypto.Protocols.UC.OPRF.oprfSim_extQueryBounded,
  Cslib.Crypto.Protocols.UC.OPRF.compSim_oprfSim_extQueryBounded,
  Cslib.Crypto.Protocols.UC.OPRF.compSim_oprfSimSampled_extQueryBounded,
  Cslib.Crypto.Protocols.UC.OPRF.oprfReal_isBounded,
  Cslib.Crypto.Protocols.UC.OPRF.eval_run_ucTypedPushSystem_foprf_compSim_none_eq_zero,
  Cslib.Crypto.Protocols.UC.OPRF.eval_run_ucTypedPushSystem_foprf_compSimSampled_none_eq_zero,
  Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_run_ucTypedPushSystem_oprfReal,
  Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_run_ucTypedPushSystem_foprf_compSim,
  Cslib.Crypto.Protocols.UC.OPRF.oprfHonestAgreeEnv_isQueryBounded,
  Cslib.Crypto.Protocols.UC.OPRF.eval_exec_ucTypedPushSystem_oprfReal_honestAgree,
  Cslib.Crypto.Protocols.UC.OPRF.eval_exec_ucTypedPushSystem_oprfRealSampled_honestAgree,
  Cslib.Crypto.Protocols.UC.OPRF.eval_exec_ucTypedPushSystem_oprfReal_of_serverCorrupt,
  Cslib.Crypto.Protocols.UC.OPRF.closeTo_ucTypedPushSystem_oprfRealSampled_of_serverCorrupt,
  Cslib.Crypto.Protocols.UC.OPRF.advantage_ucTypedPushSystem_oprfReal_all_corruptions,
  Cslib.Crypto.Protocols.UC.OPRF.advantage_ucTypedPushSystem_oprfRealSampled_all_corruptions,
  Cslib.Crypto.Protocols.UC.OPRF.ucTypedPushGame_oprfReal_preDeliver_dummy_indistinguishableWithin,
  Cslib.Crypto.Protocols.UC.OPRF.close_ucTypedPushSystem_oprfReal_of_gapCDH,
  Cslib.Crypto.Protocols.UC.OPRF.close_ucTypedPushSystem_oprfRealSampled_execCut_of_serverCorrupt,
  Cslib.Crypto.Protocols.UC.OPRF.ucTypedPushSystem_oprfReal_fuel_sharpness,
  Cslib.Crypto.Protocols.UC.OPRF.ucTypedPushSystem_oprfRealSampled_fuel_sharpness
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting exact-sampling \
    `oprfReal` (against `foprf` / `oprfSim`) and fair-coin dyadic `oprfRealSampled` (against \
    `foprf` / `oprfSimSampled`) into the statically typed three-role pull-to-push bridge \
    embedding `UC.TypedPush.ucTypedPushSystem` (not Canetti's cumulative-import ITM UC model and \
    not arbitrary native `PushComponent` or `EnvComponent` adversaries/environments). Retains the \
    fixed-party (`Fin 2`), single-session, static-corruption (`C : Finset (Fin 2)`), local \
    programmable-RO (`oprfRO` / `oprfROSampled`) pull-based model of `UCOPRF`. All completion, \
    sampling-budget, honest-run agreement, corrupted-server equality/closeness, concrete \
    all-corruption and pre-delivery `Game.IndistinguishableWithin`, and asymptotic \
    `UC.Computational.Close` theorems carry explicit scheduler fuel (`ucPullBridgeFuel`) and \
    external-query/sampling budgets (`bZ`, `tA`, `B`, `tZ`). Covers: (1) `2`-query external-query \
    budgets for `oprfSim`, `2 * tA` for `compSim oprfSim A` and `compSim oprfSimSampled A`, and \
    `2 * B + 7` total-call budget for `oprfReal`; (2) zero-timeout completion and reachable-run \
    sampling budgets for `oprfReal` and `(foprf, compSim oprfSim A)`; (3) exact probability-`1` \
    honest-run completion and `serverEval` agreement on `oprfHonestAgreeEnv` at \
    `ucPullBridgeFuel 8 1 = 33` for both `oprfReal` and `oprfRealSampled`; (4) corrupted-server \
    (`0 ∈ C`) exact `PMF Bool` equality (`oprfReal`) and `(5 * q + 1) / 2 ^ κ` statistical \
    closeness (`oprfRealSampled`); (5) concrete all-corruption advantage transfers (with explicit \
    `GapCDH` / `OneMoreGapDH` game terms, no assumption hypothesis) and pre-`deliverToServer` \
    `qH2 / M κ` `Game.IndistinguishableWithin` transfer; (6) asymptotic `UC.Computational.Close` \
    under standard `DecodablePrimeOrderGroupFamily.GapCDH` (`C = ∅` or `0 ∈ C`) and unconditional \
    corrupted-server `Profile.execCut` lift (the `OneMoreGapDH`-conditional lift \
    `close_ucTypedPushSystem_oprfRealSampled_execCut_of_oneMoreGapDH` stays documented in \
    `UCOPRF/TypedPush.lean` rather than listed here because `OneMoreGapDH` is \
    classified novel in `assumptions.md`); and (7) exact fuel-timeout sharpness on \
    `oprfROProbeEnv F i` (`bZ = 1`, `tA = 1`, `ucPullBridgeFuel 1 1 = 5`) witnessing timeout \
    probability `1` and real-vs-ideal advantage `1` at `fuel = 4` for any honest `i ∉ C`."
