/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.TypedPush

/-!
# Collected results: statically typed push-semantics realization of UC platform quote-signing
-/

register_result "uc-typedpush-attestation" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) realization of \
    two-party static-corruption UC platform quote-signing (`piPlatQuote`) over an idealized \
    plaintext storage ledger, with explicit fuel and query budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_isBounded_of_bounded,
    Cslib.Crypto.Protocols.UC.Attestation.isQueryBounded_run_fplatQuote_compSim_typedPush,
    Cslib.Crypto.Protocols.UC.Attestation.eval_exec_piPlatQuote_typedPush_eq_of_mem,
    Cslib.Crypto.Protocols.UC.Attestation.eval_exec_piPlatQuote_typedPush_honest_complete,
    Cslib.Crypto.Protocols.UC.Attestation.closeTo_exec_piPlatQuote_typedPush_of_notMem,
    Cslib.Crypto.Protocols.UC.Attestation.advantage_piPlatQuote_typedPush_le_quoteForge,
    Cslib.Crypto.Protocols.UC.Attestation.advantage_piPlatQuote_typedPush_le_eufCma_add_collision,
    Cslib.Crypto.Protocols.UC.Attestation.close_piPlatQuote_typedPush_of_protocolCap,
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.Attestation.isPPT_real_exec_piPlatQuote_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.Attestation.isPPT_ideal_exec_piPlatQuote_typedPush_execCut
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting `piPlatQuote S H` \
    realizing `fplatQuote.toProtocol` via `compSim (attestSim S H) A` into the statically typed \
    three-role pull-to-push bridge embedding `UC.TypedPush.ucTypedPushSystem` (not Canetti's \
    cumulative-import PPT ITM UC model, not arbitrary native `PushComponent` or `EnvComponent` \
    adversaries/environments, and not Pass-Shi-Tramer's global attested-execution setup `G_att`). \
    Retains the local, two-party (`Fin 2`, party 0 platform, party 1 verifier), single-session, \
    static-corruption, non-executing word-port model of `UCAttestation` and \
    `UCAttestation.ExecCut`: `prog` is an uninterpreted write-once tag with caller-supplied \
    `(inp, out)`; `(pk, hk)` are explicitly provisioned via `keyGen`/`tickKeyGen`/`pollParams` and \
    supplied by party 1 on `verify`; `(pk, hk, sk)` are sampled honestly at `init` (`0 ∈ C` \
    exposes `keys.sk` via `getSecretKey` without rogue key choice or coin exposure, while party \
    0's I/O still runs `AttestSlots.onHost true`); and `sealState`/`unsealState` remain an \
    idealized, plaintext, in-memory, epoch-bound storage ledger shared verbatim by both worlds (no \
    AEAD/MAC sealed storage). All bridge theorems carry separate explicit `ucPullBridgeFuel` \
    thresholds (`ucPullBridgeFuel bZ tA` real, `ucPullBridgeFuel bZ (2 * tA)` ideal) with \
    `ProbOracleComp.IsQueryBounded` on environments and `Machine.IsExtQueryBounded` on adversaries \
    (required only on supported auxiliary inputs in the sampled advantage bounds). Covers: (1) \
    tight `max (qKG + κ) qSign` total-call budget for `piPlatQuote` and simplified ideal \
    reachable-run sampling budget via `ucCompSimBound` (counting sampling/oracle calls, not \
    machine runtime); (2) unconditional exact `PMF Bool` equality when `0 ∈ C` and single-session \
    honest-run completeness (`C = ∅`, 15-query thresholds 61 and 91); (3) unconditional cap-free \
    pointwise `CloseTo` bound for `0 ∉ C`, sampled `quoteForgeGame` advantage bound under \
    `RepliesFitOn` for `0 ∉ C`, and sampled all-`C` advantage bound (0 when `0 ∈ C`, \
    `S.eufCmaGame` plus `collisionGame` on `quoteSigForger` and `quoteCollisionFinder` of \
    `attestCutForger` when `0 ∉ C`, with `RepliesFitOn` and signature-length bound guarded by \
    `0 ∉ C`); (4) asymptotic `UC.Computational.Close` from standard `WordSignatureScheme.EUFCMA` \
    and `CollisionResistant` (with polynomial-time `H`), both under `ProtocolCap` (without \
    steadiness or request-cost premises) and lifting `piPlatQuote_execCut_witness` from \
    `attestExecCutSource` (retaining `SteadyAdversaryAdmissible` and `HasPolyRequestCost`) into \
    `attestExecCutTarget` (`Profile.execCut`); and (5) unconditional steadiness-free closed \
    `IsPPT encBool` output laws for real and ideal fueled executions, transferred distributionally \
    via `IsPPT.congr` (certifying the output distribution, not a Turing-machine compilation of the \
    `TypedPush` scheduler)."

register_result "uc-typedpush-attestation-transfer-step" where
  title := "Conditional pull-bridge push-semantics (`UC.TypedPush`) concrete transfer step for \
    two-party static-corruption UC platform quote-signing (assuming caller-supplied reduction \
    admissibility)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_typedPush_indistinguishableWithin_of_transfer
  ]
  review := .recorded
  scope := "Conditional transfer step only (original := true, sources := []), not a \
    self-contained concrete reduction and not a cited source endpoint. Shares the embedded \
    `ucTypedPushSystem` wrapper-only, local, two-party, single-session, static-corruption, \
    non-executing, idealized-plaintext-ledger boundary of `uc-typedpush-attestation`. Takes \
    arbitrary caller-supplied resource predicates (no fixed efficient adversary class), assumes \
    `Game.SuccWithin` bounds `εSig` on `S.eufCmaGame` and `εCR` on \
    `collisionGame H (fun _ _ => true)`, and directly assumes (when `0 ∉ C`) a signature-length \
    bound, `RepliesFitOn`, and that `quoteSigForger` and `quoteCollisionFinder` applied to \
    `attestCutForger` satisfy the caller's target admissibility predicates; no resource or \
    running-time bound on those reductions is proved here. Given per-activation \
    `Machine.IsExtQueryBounded` on `A` and per-sample `ProbOracleComp.IsQueryBounded` plus \
    separate `ucPullBridgeFuel` bounds on supported auxiliary inputs, yields \
    `Game.IndistinguishableWithin` for sampled `ucTypedPushSystem` executions with error `0` when \
    `0 ∈ C` and `εSig κ (mapSig κ r) + εCR κ (mapCR κ r)` otherwise."

register_result "uc-typedpush-attestation-separations" where
  title := "Exact single-step fuel-timeout sharpness and broken-verifier separations for \
    `UC.TypedPush` pull-bridge UC platform quote-signing (`piPlatQuote`)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_typedPush_real_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_typedPush_ideal_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.Attestation.not_indistinguishableWithin_piPlatQuote_of_fuel_lt,
    Cslib.Crypto.Protocols.UC.Attestation.advantage_piPlatQuote_typedPush_acceptAllSig_eq_one
  ]
  review := .recorded
  scope := "Original unconditional separations (original := true, sources := []) in the same \
    embedded `ucTypedPushSystem` wrapper-only, two-party, single-session, static-corruption \
    `UCAttestation` model (with `dummyAdversary` on the real side and \
    `compSim (attestSim S H) dummyAdversary` on the ideal side for the fuel-sharpness theorems). \
    Covers: (1) `piPlatQuote_typedPush_real_fuel_sharpness`, showing for all `S`, `H`, `C`, `bZ`, \
    `κ`, and `z` that `attestGetSecretKeyEnv bZ` flips from `PMF.pure none` to \
    `PMF.pure (some true)` at exact `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` on the real side and \
    `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` on the ideal side, giving distinguishing advantage `1` \
    whenever `fuelR < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI` (including equal \
    fuel `4 * bZ` for all `bZ ≥ 1`, even when `0 ∈ C`); (2) \
    `piPlatQuote_typedPush_ideal_fuel_sharpness`, showing for all `S`, `H`, `C`, `κ`, and `z` that \
    the 2-query `attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))` flips at `rFuel` on the real side \
    and `rFuel + 2` on the ideal side (`rFuel = 9 = ucPullBridgeFuel 2 1` when `0 ∈ C`, `7` when \
    `0 ∉ C`), giving advantage `1` whenever `rFuel ≤ fuelR` and `fuelI < rFuel + 2` (so when \
    `0 ∈ C`, equal fuels `9` and `10` fail and the ideal simulator factor `2` cannot be lowered to \
    `1`; `ucPullBridgeFuel bZ 2` itself is sufficient rather than attained from the idle initial \
    state because arming a pending slot requires a 1-hop party input); (3) \
    `not_indistinguishableWithin_piPlatQuote_of_fuel_lt`, refuting sampled \
    `Game.IndistinguishableWithin` at any `ε κ q < 1` for any fixed sampler `draw` (over \
    `ProbOracleComp.IsQueryBounded` environments paired with `draw`) whenever either under-fueled \
    regime holds on `(draw κ).eval.support`; and (4) \
    `advantage_piPlatQuote_typedPush_acceptAllSig_eq_one`, showing exact advantage `1` for \
    `piPlatQuote acceptAllSig H` against `fplatQuote.toProtocol` on `forgeQuoteEnv` (`0 ∉ C`, \
    `1 ∉ C`) for every `tS`-external-query-bounded simulator `Sim` (with no restriction on `tS`), \
    every `fuelR ≥ ucPullBridgeFuel 6 1` (25, sufficient rather than claimed minimal), and every \
    ideal fuel `fuelI : ℕ` (including 0 and `fuelI < ucPullBridgeFuel 6 tS`)."
