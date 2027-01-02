/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.TypedPush

/-!
# Collected results: statically typed push-semantics lift of the UC one-time-pad secure channel
-/

register_result "uc-typedpush-otp-secure-channel" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) lift of the \
    fixed-two-party single-message static-corruption `(fke, fauth)`-hybrid UC one-time-pad secure \
    channel with exact per-corruption simulator query budgets and fuel-sharpness witnesses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.padSimWith_isExtQueryBounded_iff,
    Cslib.Crypto.Protocols.UC.padSimCleanWith_isExtQueryBounded_iff,
    Cslib.Crypto.Protocols.UC.eval_exec_pad_typedPush_eq,
    Cslib.Crypto.Protocols.UC.eval_exec_pad_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.padHybrid_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.padComposeSim_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.padCompose_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.isPPT_exec_pad_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.isPPT_exec_pad_dummy_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.pad_execCut_trans_typedPush_close,
    Cslib.Crypto.Protocols.UC.succProbability_padHybrid_honestDeliver_typedPush_eq_one,
    Cslib.Crypto.Protocols.UC.pad_typedPush_real_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.pad_typedPush_ideal_corruptBoth_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.pad_typedPush_ideal_corruptSender_fuel_sharpness
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting \
    `padHybridProtocol P` realizing `(fsmt P.msgDom).toProtocol` via `padSim P` and the sanitized \
    `padSimClean P` into the statically typed three-role pull-to-push bridge embedding \
    `UC.TypedPush.ucTypedPushSystem` (not Canetti's cumulative-import ITM UC model and not \
    arbitrary native `PushComponent` or `EnvComponent` adversaries/environments). Retains the \
    fixed-two-party (`Fin 2`), single-session, single-message, static-corruption \
    (`C : Finset (Fin 2)`), fixed-per-`κ`-domain, queried-backdoor `(fke, fauth)`-hybrid model of \
    `OTPSecureChannel` and `OTPSecureChannel.ExecCut` (no multi-message, dynamic-session, or \
    adaptive-corruption claims). Standalone realization relies solely on `PadScheme.secrecy` with \
    no computational hardness assumption. Covers: (1) exact per-corruption external-query \
    characterizations `padSimExtBound C` (`3` for `∅`, `4` for `{0}` and `{1}`, `1` for `{0, 1}`) \
    for both `padSimWith` and `padSimCleanWith` with no call bound on `gen`; (2) exact `PMF Bool` \
    output-law equalities for both `padSim P` and `padSimClean P` (general adversary via `compSim` \
    and dummy adversary directly; `Computational.Close` follows via \
    `Computational.Close.of_eval_eq`, and zero-timeout completion and sampling budgets follow \
    directly from `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero` and \
    `TypedPush.isQueryBounded_run_ucTypedPushSystem`) and zero-error \
    `Game.IndistinguishableWithin` under `ProbOracleComp.IsQueryBounded` and \
    `Machine.IsExtQueryBounded` at `ucPullBridgeFuel`; (3) tight composed-simulator \
    external-query bound `tS * padSimExtBound C` and modular `(fke, fauth)` composition with unit \
    per-session query scaling `max (tA κ r) 1 * bZ κ r` and no call bounds on `π`, `P.keyGen`, or \
    `P.ctGen` (noting `ProbOracleComp.IsQueryBounded` leaves local computation unbounded); \
    (4) `Profile.execCut` closed `IsPPT encBool` output-law lifts (certified via `IsPPT.congr` \
    from untruncated pull `UC.exec`, not a Turing machine executing `TypedPush`, with explicit \
    external-query bounds and no PPT requirement on `P.keyGen` or computability bound on fuel) and \
    asymptotic `Computational.Close` chaining for any lower-layer `Computational.Witness` into \
    `padExecCutSource`; (5) honest-run completeness at sufficient fuel \
    `ucPullBridgeFuel 6 1 = 25` (not claimed minimal since three of the six queries are party \
    queries); and (6) single-step fuel-timeout sharpness and advantage-`1` truncation \
    separations for both `padSim P` and `padSimClean P`: exact \
    `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` on the real side (real lags ideal on \
    `[2 * bZ + 1, 4 * bZ + 1)`), exact `ucPullBridgeFuel bZ (padSimExtBound {0, 1}) = 4 * bZ + 1` \
    at `C = {0, 1}`, and exact `10 * r + 13` on `3 + r` queries at `C = {0}` (ideal lags real on \
    `[4 * r + 13, 10 * r + 13)`, refuting `ucPullBridgeFuel (3 + r) 3` for all `r ≥ 7`; \
    `ucPullBridgeFuel bZ 3` and \
    `ucPullBridgeFuel bZ 4` are not claimed tight at `bZ = 1` from initialization)."
