/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushOfBC

/-!
# Collected results: typed-push lift of reactive SFE over explicit-broadcast GMW
-/

open Cslib.Crypto.Protocols.UC

register_result "uc-typedpush-otc-reactivesfe-of-bc-budgets" where
  title := "Constant-in-kappa query and call budgets, single-party budget exactness, one-query \
    ideal fuel sharpness, and latch-environment cost bounds for reactiveSFEProtocolOfBC and \
    reactiveSFESimOfBC in pull-embedded UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveSFEProtocolOfBC_isBounded,
    authGMWSimWordOfBC_isExtQueryBounded,
    reactiveSFESimOfBC_isExtQueryBounded,
    reactiveSFESimOfBC_isBounded,
    isQueryBounded_run_fReactiveSFE_compSim_ofBC_typedPush,
    not_isExtQueryBounded_two_reactiveSFESimOfBC_one,
    reactiveSFEOfBC_one_startOpen_ideal_fuel_sharpness,
    reactiveSFEOfBC_univ_ideal_fuel_sharpness,
    isCostBounded_reactiveSFEOfBCLatch1Env,
    isQueryBounded_reactiveSFEOfBCLatch1Env,
    hasMinDummySteps_reactiveSFEOfBCLatch1Env
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) for the fixed-n, single-session, static-corruption, pull-embedded UC.TypedPush model \
    (ucTypedPushSystem only; native push components, adaptive corruptions, and interactive Turing \
    machine UC are out of scope). Zero computational hardness assumptions. Covers: (1) sufficient \
    kappa/cfg/C-independent total-call budget authGMWBCProtocolBudget n for \
    reactiveSFEProtocolOfBC (not claimed minimal); (2) linear, kappa-independent per-activation \
    external-query budgets authGMWSimWordOfBCExtBudget n Cset and reactiveSFESimOfBCExtBudget n \
    Cset (0 at Cset = Finset.univ, 3 at n = 1 and Cset = empty, 2 at n >= 2 and Cset = empty, \
    max 3 (Cset.card + 1) otherwise) plus total-call budget reactiveSFESimOfBCCallBudget n Cset \
    (adding 1 at Cset = Finset.univ, n >= 2 for an off-image pairwise-state unifBool draw) and \
    the simplified ideal-side reachable-run sampling budget under compSim at arbitrary fuel; \
    (3) all-state exactness of reactiveSFESimOfBCExtBudget 1 empty = 3 when 0 < cfg.maxRounds \
    kappa (for n >= 2 and Cset != Finset.univ the simulator budgets are sufficient upper bounds \
    only); (4) one-query ideal-side scheduler-timeout sharpness (not a protocol attack, valid for \
    every F without hCeval) reusing pushProbeEnv: exact ideal fuel 3 vs. real 5 at Cset = \
    Finset.univ (all n, including n = 0; advantage 1 for fuelR < 5 and fuelI >= 3), and exact \
    idle-state ideal fuel 7 vs. real 5 on startOpen 0 0 0 at n = 1, Cset = empty when \
    0 < cfg.maxRounds kappa (advantage 1 for fuelR >= 5 and fuelI < 7; 9 = ucPullBridgeFuel 1 3 \
    remains sufficient from the idle state because the third query requires zeroCommitted = true \
    and wire 0 ready); (5) weighted per-query cost bound 4 * cP + 43 * cA, 47-call total-query \
    bound (0 private coins), and 180-step dummy-adversary lower bound (HasMinDummySteps) for the \
    single-party 2-round stateful 1-bit latch environment reactiveSFEOfBCLatch1Env. Shared \
    weighted-cost infrastructure (Machine.isCostBounded_runFrom in UC/LinkingConcrete.lean, and \
    isCostBounded_foldlM_corrupt, AuthGMWSimWordState.QueryWeights, and \
    AuthGMWSimWordState.QueryWeights.isCostBounded_authGMWSimWord in \
    AuthGMWSimWordState/QueryBounds.lean) is reused by both ReactiveSFE/TypedPushOfBC/Budgets.lean \
    and RandSFE/TypedPushOfBitOT/Budgets.lean. Generic \
    one-query real-side 4-vs-5 sharpness is reused from and recorded separately in \
    uc-typedpush-pullbridge-fuel-sharpness."

register_result "uc-typedpush-otc-reactivesfe-of-bc" where
  title := "Synchronous-barrier typed-push lift of multi-round reactive SFE over local \
    explicit-broadcast GMW in the pull-embedded UC.TypedPush model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_reactiveSFEOfBC_typedPush_eq_authGMWWordOfBC,
    advantage_reactiveSFEOfBC_typedPush_dummy_le_of_syncBarrier,
    advantage_reactiveSFEOfBC_typedPush_compSim_le_of_syncBarrier,
    eval_exec_reactiveSFEOfBC_typedPush_dummy_eq_of_empty_or_univ,
    eval_exec_reactiveSFEOfBC_typedPush_eq_of_empty_or_univ,
    reactiveSFEOfBC_typedPush_dummy_indistinguishableWithin_of_syncBarrier,
    reactiveSFEOfBC_typedPush_indistinguishableWithin_of_syncBarrier,
    close_reactiveSFEOfBC_typedPush_dummy_of_syncBarrier,
    close_reactiveSFEOfBC_typedPush_of_syncBarrier,
    isPPT_real_exec_reactiveSFEOfBC_typedPush_of_cost,
    isPPT_ideal_exec_reactiveSFEOfBC_typedPush_of_cost,
    isPPT_ideal_exec_reactiveSFEOfBC_dummy_typedPush_of_cost,
    reactiveSFEOfBC_typedPush_runtime_dummy_of_syncBarrier,
    reactiveSFEOfBC_typedPush_runtime_of_syncBarrier,
    reactiveSFEOfBC_typedPush_execCut_dummy_of_syncBarrier,
    reactiveSFEOfBC_typedPush_execCut_of_syncBarrier,
    eval_exec_reactiveSFEOfBCLatch1_eq_true,
    eval_run_reactiveSFEOfBCLatch1_honest_complete,
    advantage_reactiveSFEOfBCLatch1_mismatch_eq_one
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed), intermediate synchronous-barrier step lifting reactiveSFEProtocolOfBC and \
    reactiveSFESimOfBC into the fixed-n, single-session, static-corruption, pull-embedded \
    UC.TypedPush model (ucTypedPushSystem wrappers only; native push components, adaptive \
    corruptions, multi-session execution, and equivalence with interactive Turing machine UC are \
    out of scope). Retains the monolithic synchronous AuthGMWNetQ.finalizeWire and \
    Finset.Nonempty-gated AuthGMWNetQ.abort barriers over local (non-global) ideal fMultiBCWord, \
    fMultiHComWord, and pairwise fHComMulWord, with zero computational hardness assumptions; \
    neither unrestricted Computational.Realizes nor Computational.BoundedEmulation is proved. \
    Covers: (1) all-n (including n = 0) hybrid-hop advantage equality to authGMWWordProtocolOfBC, \
    pointwise dummy and compSim advantage bounds, exact PMF Bool equality at Cset = empty or \
    Finset.univ, concrete Game.IndistinguishableWithin in ucTypedPushGame, and standalone \
    Computational.Close (requiring PolynomiallyBounded capacity only when Cset is neither empty \
    nor Finset.univ, with no PPT or steadiness premise); (2) fixed n >= 1 ([NeZero n]) \
    RuntimeBudget lifts (uncapped, reply-cap floor 0, bounding only (Z, draw), query and fuel \
    bounds on (draw kappa).eval.support only), Profile.execCut lifts (SteadyAdversaryAdmissible \
    adversaries, direct dummyAdversary witness, HasPolyRequestCost environments, with target-test \
    carry independent of adversary and environment query bounds), and closed \
    strict-PPT IsPPT encBool output laws without steadiness (binary cfg.maxRounds on the real \
    side; unary on the ideal side with no separate F computability premise), transferred \
    distributionally via isPPT_typedPush_of_eq (wrapping IsPPT.congr) rather than a Turing-machine \
    compilation of the scheduler; \
    (3) single-party (n = 1, Cset = empty) 2-round stateful 1-bit latch pull-model and typed-push \
    honest completion for all kappa, b0, b1, z with exact real weighted fuel threshold 181 and \
    sufficient ideal weighted threshold 353 (47 queries; does not cover general n >= 2 multiparty \
    circuits), plus advantage 1 against every simulator (unbounded) and every ideal fuel when F \
    disagrees on round 0 or round 1 output and fuelR >= 181. Companion budgets, latch-environment \
    definitions and cost bounds, and one-query ideal fuel sharpness are recorded in \
    uc-typedpush-otc-reactivesfe-of-bc-budgets; generic one-query real-side 4-vs-5 sharpness is \
    recorded in uc-typedpush-pullbridge-fuel-sharpness."
