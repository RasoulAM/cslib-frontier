/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic.ExecCut
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic.Separations

/-!
# Collected results: adaptive-to-static transfers and separations in `UC.TypedPush.Adaptive`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-to-static" where
  title := "Adaptive-to-static UC emulation transfers in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPushGame_eq_adaptiveWorld,
    adaptiveTypedPushAdvantage_static_clampStatic_le,
    adaptiveTypedPush_static_of_adaptive_of_queryBounded,
    adaptiveEmulatesWithin_to_adaptiveTypedPush_static_game,
    adaptiveEmulatesWithin_to_ucTypedPush_game,
    adaptiveEmulatesWithin_to_ucTypedPush_of_unitErasing
  ]
  corollaries := [
    adaptiveTypedPushGame_ofStatic_eq_ucTypedPushGame,
    adaptiveTypedPushGame_static_eq_adaptive_of_noCorrupt,
    adaptiveTypedPushGame_indistinguishableWithin_adaptiveWorld
  ]
  review := .recorded
  scope := "Library-original infrastructure in the statistical, unbounded-local-computation, \
    call-bounded, fixed-n, single-session, snapshot adaptive-corruption UC model (UC.Adaptive) \
    embedded as wrapper-only pull components (adaptiveEnvComp, adaptiveAdvComp) inside \
    adaptiveTypedPushSystem, reusing StaticBridge.lean for unconditional all-fuel mode \
    independence and static-bridge agreement. Separates real and ideal scheduler fuels. Snapshot \
    .static mode differs from plain static UC (which agrees only on lifted static adversaries and \
    status-free environments, or for Unit-view .erasing ideal protocols via toStaticUnit). Not \
    Canetti's PPT ITM UC model and not a native-push realization."

register_result "uc-typedpush-adaptive-to-static-separations" where
  title := "Concrete adaptive-vs-static UC separations in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq,
    eval_run_ucTypedPushSystem_adaptLeak_eq,
    eval_run_adaptiveTypedPushSystem_adaptLeak_real,
    eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal,
    adaptiveTypedPush_adaptLeak_advantage_eq_one,
    ucTypedPush_static_and_not_adaptive_adaptLeak,
    adaptiveTypedPush_sepAdapt_advantage_eq_half
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original concrete separations in adaptiveTypedPushSystem vs. ucTypedPushSystem \
    (wrapper-only embedded pull components, fixed-n, single-session, snapshot \
    adaptive-corruption model, not Canetti's PPT ITM UC model or a native-push realization). The \
    2-party Unit-view .erasing = 1 separation (adaptLeakReal vs. adaptLeakIdeal) uses shared \
    protocol state updated by onCorrupt, not isolated per-party local states; it refutes every \
    unbounded simulator and every ideal fuel at real fuel >= 9 (exact threshold; 8 times out to \
    none). The 1-party Bool-view 1/2 separation separates real and ideal scheduler fuels."

register_result "uc-typedpush-adaptive-to-static-exec-cut" where
  title :=
    "Execution-capped adaptive-to-static transfers, separations, and sharpness in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPushSampled_eq_sampled,
    isPPT_adaptiveTypedPush_of_eq,
    sampled_advantage_adaptiveTypedPush_static_clampStatic_le,
    adaptiveTypedPush_static_clampStatic_of_adaptive_witness,
    adaptiveTypedPush_static_execCut_of_adaptive,
    adaptiveTypedPush_static_steadyExecCut_of_adaptive,
    adaptiveTypedPush_static_execCut_to_adversaryCap,
    adaptiveTypedPush_execCut_sep_bool,
    adaptiveTypedPush_execCut_sep_unit,
    exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure
  ]
  corollaries := [
    adaptiveTypedPushSampled_ofStatic_eq_ucTypedPushSampled,
    adaptiveTypedPushSampled_static_eq_adaptive_of_noCorrupt
  ]
  review := .recorded
  scope := "Library-original execution-capped computational static-from-adaptive transfers in \
    adaptiveTypedPushSystem (wrapper-only embedded pull components, fixed-n, single-session, \
    snapshot adaptive-corruption model, not Canetti's PPT ITM UC model or a native-push \
    realization). Pairs UC.Computational.Close on adaptiveTypedPushSystem with closed IsPPT \
    encBool output-distribution laws once external query bounds meet ucPullBridgeFuel (both \
    endpoints except adaptiveTypedPush_static_execCut_to_adversaryCap, which certifies the real \
    endpoint only; does not certify a PPT push scheduler). Existential execCut/steadyExecCut lifts \
    require withExtQueryBound profiles and expose explicit simulator external-query bounds tS. \
    Separates real and ideal fuels. Lifts \
    the 1-party Bool-view 1/2 separation, the 2-party shared-state Unit-view .erasing = 1 \
    separation (against every unbounded simulator and every ideal fuel at real fuel >= 9, plus \
    0-error static ucTypedPushGame equality at every fuel), and the clampStatic protocol-cap \
    sharpness witness (exposing IsQueryBounded Z1 1, not AdaptiveProtocolCap .static, and \
    adaptiveTypedPushSystem .static equality at 5 <= fuel; the explicit 2^(kappa + 1) + 2 <= L \
    lower bound is internal to the upstream witness)."
