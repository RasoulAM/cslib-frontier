/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBCBitOTHonest

/-!
# Collected results: `UC.TypedPush` pull-bridge lift of `RandSFE/OfBCBitOT`
-/

register_result "uc-typedpush-otc-randsfe-bc-bitot-budgets" where
  title := "External-query budget of `randSFESimOfBCBitOT` and total-call bound of \
    `fsfeRandCircuitFamily` for the `UC.TypedPush` lift of `RandSFE/OfBCBitOT` (synchronous \
    barriers retained)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_isBounded,
    Cslib.Crypto.Protocols.UC.randSFESimOfBCBitOT_isExtQueryBounded
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := [], 0 novel assumptions) \
    supporting #1212 and #5285, proving the total-call bound `1` for `fsfeRandCircuitFamily` and \
    the `κ`-, width-, and circuit-independent per-activation external-query budget \
    `randSFESimOfBCBitOTExtBudget Cset` (`Machine.IsExtQueryBounded`, private coin draws cost `0`) \
    for the verbatim word-state simulator `randSFESimOfBCBitOT` (all `n` including `0`, arbitrary \
    widths and circuit families, no hardness assumptions). Uses subroutine-query collapse \
    (`authGMWWordTailSimOfBCBitOT` keeps `.sub` inside `.sub`, `authGMWSimWordOfBC` answers slot \
    `0` purely and forwards `j.succ` to `AuthGMWSimWordState.simSubWord`, which makes `0` external \
    queries) without unfolding or editing lower-layer simulators, and reuses \
    `randSFESimOfBitOTExtBound`, `isExtQueryBounded_randSFESimOfBitOT`, and \
    `randSFEOfBitOT_honest_handle_outer` from `RandSFE.TypedPushOfBitOT.Budgets` for outer \
    `AuthGMWNetQ` steps: `0` when `Cset = Finset.univ`, `3` when `n = 1` and `Cset = ∅` (from \
    `AuthGMWBCRelay.relay1OpenReady`), `2` when `n ≥ 2` and `Cset = ∅`, and `2 * |Cset| + 4` for \
    nonempty proper `Cset`. Upper bound only (sharpness and total sampling-call \
    `Machine.IsBounded` bounds for `randSFESimOfBCBitOT` are not proved). Full model boundary \
    appears in `uc-typedpush-otc-randsfe-bc-bitot`."

register_result "uc-typedpush-otc-randsfe-bc-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge push-semantics \
    (`UC.TypedPush`) lift of randomized circuit-family SFE over local explicit broadcast and bit \
    OT (`randSFEProtocolOfBCBitOT`)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le_of_exact_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le_of_empty_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_eq_of_univ,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_eq_of_le_one,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_fsfeRandCircuitFamily_typedPush,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indist_of_exact_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indist_of_empty_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indist_of_univ_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_source_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_execCut_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_randSFEOfBCBitOT_typedPush_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_randSFEOfBCBitOT_typedPush_of_cost,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_univ_fuel_separation
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212, #5285, and #5293 (original := true, \
    sources := [], 0 novel assumptions, no computational hardness assumptions) lifting \
    `randSFEProtocolOfBCBitOT` and its verbatim five-layer word-state simulator \
    `randSFESimOfBCBitOT` into the statically typed three-role pull-to-push bridge embedding \
    `UC.TypedPush.ucTypedPushSystem` (`ucEnvComp`, `ucAdvComp`, `ucProtoComp` only; not arbitrary \
    native `PushComponent` or `EnvComponent` programs, not adaptive corruptions, not \
    `Computational.Realizes` or `Computational.BoundedEmulation`, and not interactive Turing \
    machine UC [Canetti2020]). Retains all stand-ins from `RandSFE/OfBCBitOT`: monolithic \
    synchronous barriers `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` \
    `MultiHComNetQ.abort` branching on the corruption set; two separate local ideal explicit \
    broadcast `fMultiBCWord` instances (not realized from point-to-point channels); inline \
    authenticated point-to-point channels; local dynamic bidirectional bit OT `fot Bool` (no OT \
    reversal); fixed party count `n`, single session, and static corruption without threshold. \
    Covers pointwise, concrete `Game.IndistinguishableWithin`, and exact-case (`Finset.univ` at \
    ideal fuel `ucPullBridgeFuel bZ 0`, `n ≤ 1`, downward-closed, and empty `Cset`) pull-to-push \
    transfers at ideal fuel `ucPullBridgeFuel bZ (tA * randSFESimOfBCBitOTExtBudget Cset)`; \
    reachable-run sampling budget for `fsfeRandCircuitFamily` against `dummyAdversary`; for \
    `n ≥ 1` and uniform `wIn`, `wRand`, and circuit code, full asymptotic profile witnesses for \
    `randSFEOfBCBitOTSource` (to `maliciousGMWCircuitFamilyTarget`) and \
    `randSFEOfBCBitOTExecCutSource` (to `randSFEExecCutTarget`, with `HasPolyRequestCost` over all \
    reply sequences and pull-model `Computational.ExecCap` on the ideal execution), where both \
    require `SteadyAdversaryAdmissible` (#5293) via source `Eligible`, fix \
    `compSim (randSFESimOfBCBitOT …) A` before `Cset` and `Z`, certify target `Eligible` and \
    `Tests` without query-bound or fuel premises, and gate only `Computational.Close` (over \
    uniform strict-PPT samplers) on per-run `bZ`, per-activation `tA`, and separate fuel bounds; \
    steadiness-free closed `IsPPT encBool` output laws transferred distributionally via \
    `isPPT_typedPush_of_eq` (certifying output distributions, not a TM compilation of the \
    `TypedPush` scheduler); and full-corruption ideal-vs-real fuel separation (`3` vs. `4`/`5`, \
    advantage `1` at `(4, 3)` and `(4, 4)`, `0` at `(5, 3)`), reusing `pushProbeEnv`, \
    `eval_run_typedPush_pushProbeEnv_four`, and `eval_run_typedPush_pushProbeEnv_five` from \
    `UC/TypedPush/Concrete.lean` (general 1-query 4-vs-5 scheduler sharpness is registered \
    separately in `uc-typedpush-pullbridge-fuel-sharpness`)."

register_result "uc-typedpush-otc-randsfe-bc-bitot-honest" where
  title := "Honest pending-state completion, full-delivery completion, and multi-query fuel \
    sharpness for the ideal `fsfeRandCircuitFamily`, and an honest pending-state lower bound for \
    the real `randSFEProtocolOfBCBitOT`, inside `UC.TypedPush`"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandCircuitFamily_typedPush_honest_pending,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_honest_pending_ge,
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_honest_party_fuel_sharp,
    Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandCircuitFamily_typedPush_deliver_complete,
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_deliver_fuel_sharp
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := [], 0 novel assumptions) \
    supporting #1212 and #5285. All results are at `Cset = ∅` inside \
    `UC.TypedPush.ucTypedPushSystem`. For the ideal functionality `fsfeRandCircuitFamily`: honest \
    `n`-party pending-state completion (`honestRandSFEEnv`, which submits inputs and checks that \
    undelivered polls return `none`) and exact `(4 * n)`-vs-`(4 * n + 1)` multi-query party-port \
    fuel sharpness for arbitrary input tuples `x` (no input-length premise; wrong-length inputs \
    are ignored without aborting or delivering), plus full-delivery completion \
    (`fsfeRandDeliverEnv` against `dummyAdversary`) and exact `(8 * n)`-vs-`(8 * n + 1)` \
    full-delivery fuel sharpness for valid-length inputs (`∀ i, (x i).length = wIn κ`); tape \
    sampling, `SFEBackdoor.deliver`, and `length_randCircuitEval` are exercised when `n ≥ 1`. For \
    the real protocol `randSFEProtocolOfBCBitOT` (retaining the synchronous-barrier and \
    local-subroutine stand-ins of `RandSFE/OfBCBitOT`, #1212): only the pending-state acceptance \
    lower bound `1 - pairCount n * mulExtCap * 2⁻¹ ^ κ` on `honestRandSFEEnv` for arbitrary input \
    tuples `x`, against every adversary (no external-query bound required, once \
    `ucPullBridgeFuel (2 * n) 0 ≤ fuelR`). Full-delivery \
    completion is proved only for the ideal `fsfeRandCircuitFamily`, not for \
    `randSFEProtocolOfBCBitOT`. Full model boundary appears in \
    `uc-typedpush-otc-randsfe-bc-bitot`; general 1-query 4-vs-5 scheduler sharpness is registered \
    separately in `uc-typedpush-pullbridge-fuel-sharpness`."
