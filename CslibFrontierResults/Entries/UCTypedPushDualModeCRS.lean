/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS.TypedPush

/-!
# Collected results: statically typed push-semantics lift of the dual-mode DDH CRS
-/

register_result "uc-typedpush-dual-mode-crs" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) lift of fixed-party \
    single-session static-corruption local dual-mode DDH CRS mode-switching with explicit fuel \
    and query budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_dualModeDDHCRS_typedPush,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_dualModeMessyCRS_typedPush,
    Cslib.Crypto.Protocols.UC.closeTo_run_dualModeDDHCRS_typedPush_uniform,
    Cslib.Crypto.Protocols.UC.closeTo_run_dualModeMessyCRS_typedPush_uniform,
    Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_typedPush_le,
    Cslib.Crypto.Protocols.UC.close_dualModeCRS_typedPush_of_ddh,
    Cslib.Crypto.Protocols.UC.dualModeCRS_execCutSource_typedPush_of_ddh,
    Cslib.Crypto.Protocols.UC.dualModeCRSSep_typedPush_advantage_ge,
    Cslib.Crypto.Protocols.UC.dualModeCRSSep_typedPush_not_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.dualModeZero_typedPush_advantage_ge,
    Cslib.Crypto.Protocols.UC.dualModeZero_typedPush_not_close,
    Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_party_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_not_close_of_fuel_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting \
    `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol` (built on local eager-initialization \
    `fcrs` over `CRSTriple`) into the statically typed three-role single-token push runtime \
    `UC.TypedPush` (not Canetti's cumulative-import ITM UC model). Except for the two fuel-free \
    exact-uniform `CloseTo` theorems (`2 / 2 ^ κ` and `3 / 2 ^ κ` on full `Option Bool` \
    `TypedPush.run` laws, including timeout mass `none`), which hold for arbitrary native \
    `PushComponent` adversaries and `EnvComponent` environments in `TypedPush.execSystem`, all \
    theorems quantify over embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) \
    inside `TypedPush.ucTypedPushSystem`. Retains the fixed-party (`Fin n`, `[NeZero n]` only \
    where word ports or a nonempty party set are needed), single-session, static-corruption \
    (`C : Finset (Fin n)`), local (non-global) `fcrs` model with approximate exponent sampling \
    (`PrimeOrderGroupFamily.sampleExp`), deterministic setup `fun k => PMF.pure (d k)`, and \
    uniform strict-PPT auxiliary-input samplers (not non-uniform advice). Covers: (1) tight \
    eager-initialization reachable-run sampling-call budgets paying CRS sampling once in `init` \
    rather than per scheduler step; (2) fuel-free exact-uniform `CloseTo` bounds; (3) sampled \
    pointwise DDH advantage reduction (`+ 5 / 2 ^ κ`, identity simulator `S = A`, separate real \
    and ideal fuel schedules, support-only `ProbOracleComp.IsQueryBounded` on `Z`, and \
    `Machine.IsExtQueryBounded` on `A`, via `dualModeCRSDistinguisher`); (4) asymptotic \
    `Computational.Close` from standard `PrimeOrderGroupFamily.DDH` (no growth or \
    computability assumption on `d`) and a `dualModeCRSExecCutSource` lift carrying both \
    `Computational.Profile.execCut` targets and extracting a `(Z, tA)`-dependent unary \
    polynomial-time fuel threshold without a separate environment query bound (closed uniform \
    strict-PPT `IsPPT` output laws without DDH follow directly from \
    `isPPT_exec_dualModeDDHCRS_execCut` and `isPPT_exec_dualModeMessyCRS_execCut` via \
    `IsPPT.congr` and `TypedPush.eval_exec_ucTypedPushSystem`); (5) honest-party (`i ∉ C`) \
    statistical (`dualModeCRSSepEnv`, refuting `ucWithinCalls` and hence external-query-bounded \
    `Game.IndistinguishableWithin` on `ucTypedPushGame`) and constant-group strict-PPT \
    (`dualModeZeroEnv`, refuting `Computational.Close`) separations at `fuelR ≥ 3` against every \
    unbounded simulator `S` and arbitrary `fuelI`; and (6) exact single-step fuel-timeout \
    sharpness at `fuel = 3` for single-party-query environments, at `ucPullBridgeFuel 1 1 = 5` \
    via `TypedPush.pushProbeEnv (.inr ())` (`bZ = 1`) and `dummyAdversary` on both DDH and messy \
    modes (pull-vs-push and asymmetric-fuel advantage `1` at `fuel = 4` vs. `5`), and asymptotic \
    `¬ Computational.Close` when either side is under-fueled on an admitted \
    `dualModeCRSExecCutSource` test. No pre-adversary `RuntimeBudget`-to-`ControlProfile` \
    concrete bound is claimed."
