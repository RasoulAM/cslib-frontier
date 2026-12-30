/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) lift of language-membership UC Sigma zero-knowledge
-/

section
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-sigma-zk" where
  title := "Embedded UC.TypedPush pull-bridge lift of commit-challenge-first language-membership \
    UC Sigma zero-knowledge with tight budgets, ExecCut lifts, and fuel-timeout sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    sigmaZKHybrid_isExtQueryBounded,
    sigmaZKSim_isExtQueryBounded,
    sigmaZKSim_isExtQueryBounded_iff,
    compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver,
    compSim_sigmaZKSim_isExtQueryBounded,
    compSim_sigmaZKSim_hybridSim_isExtQueryBounded,
    eval_exec_sigmaZK_corruptBoth_typedPush_eq,
    closeTo_run_sigmaZK_dummy_typedPush,
    closeTo_run_sigmaZK_typedPush,
    sigmaZK_typedPush_indistinguishableWithin,
    sigmaZK_compose_typedPush_indistinguishableWithin,
    eval_run_sigmaZKHonestEnv_typedPush,
    sigmaZK_typedPush_close,
    sigmaZK_typedPush_dummy_execCut,
    sigmaZK_typedPush_execCut,
    sigmaZK_typedPush_probe_fuel_sharpness,
    sigmaZK_typedPush_ideal_corruptProver_fuel_sharpness
  ]
  review := .recorded
  scope := "Library-original independent formulation (original := true, sources := []; no external \
    theorem correspondence claimed and no computational hardness assumption) lifting the \
    commit-challenge-first Sigma-protocol construction sigmaZKProtocol realizing the \
    language-membership functionality fzkMembership (via sigmaZKSim and compSim) into the \
    statically typed three-role pull-to-push bridge ucTypedPushSystem. Quantifies strictly over \
    embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native \
    PushComponent adversaries or EnvComponent environments; no equivalence with interactive Turing \
    machine UC (Canetti 2020, Canetti-Fischlin 2001) is claimed. Inherits the fixed two-party, \
    single-session, static-corruption (C : Finset (Fin 2)) model, built-in authenticated 0-to-1 \
    channel, ideal fcomVal 1 E hybrid, and language-membership-only fzkMembership (classically \
    checking existence of a witness on corruptProve, not straight-line witness extraction). \
    Covers: (1) unconditional per-activation external-query bound 2 for sigmaZKHybrid, exact \
    per-activation external-query characterization of sigmaZKSim (0 at {0, 1}, 1 at empty and {1}, \
    2 at {0} given an accepting transcript, independent of kappa and private coin costs), \
    one-shot saturation of compSim at sigmaZKSimExtQueries C for 0 in C (even for query-unbounded \
    A) yielding sigmaZKCompSimExtQueries C tA, and subroutine-simulator-independent external-query \
    bound sigmaZKSimExtQueries C for compSim with hybridSim S_com; (2) exact zero-error PMF \
    equality at C = {0, 1} without SigmaZKSecurity, pointwise-at-kappa CloseTo bounds on \
    TypedPush.run with per-corruption-set sigmaZKPushError and guarded premises (bare sigmaZKSim \
    and compSim), concrete Game.IndistinguishableWithin lift under external-query bounds, pure \
    external-query vertical fcomVal 1 E composition (factor 2, no private-coin bounds and no bound \
    on S_com), and honest-run completeness at ucPullBridgeFuel 9 1 = 37; (3) statistical \
    Computational.Close (no PPT, decoder, or admissibility premises) and Profile.execCut-hardened \
    dummy and admissible-adversary lifts (retaining SigmaZKAdversaryAdmissible and \
    sigmaZKExecCutSource's unary-polytime requestCost budget, not BoundedEmulation); and (4) exact \
    single-step fuel-timeout sharpness and advantage-1 truncation separations at bZ = 1 (all kappa \
    and z) on the real side (ucPullBridgeFuel 1 1 = 5 vs 4, all C), ideal zero-query probe \
    (ucPullBridgeFuel 1 0 = 3 vs 2, all C, exact at {0, 1}), and corrupted-prover compSim \
    (ucPullBridgeFuel 1 2 = 7 vs 6 at C = {0}, tA = 4, real fuel >= ucPullBridgeFuel 1 4 = 11; \
    from idle state, bare sigmaZKSim needs two zero-query setup calls, so for 0 not in C \
    ucPullBridgeFuel bZ 1 carries constant setup slack and for bZ >= 2 at {0} ucPullBridgeFuel \
    bZ 2 is sufficient rather than tight)."

end
