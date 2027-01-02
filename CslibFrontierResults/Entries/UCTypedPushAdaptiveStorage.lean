/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage

/-!
# Collected results: write-once storage and coin-exposure separation in `UC.TypedPush.Adaptive`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-storage-budgets" where
  title := "Write-once storage preservation and budgets in UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix
  ]
  corollaries := [
    isQueryBounded_run_adaptiveTypedPushSystem_withWriteOnce
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). Per-party write-once tapes are supplied by \
    UC.AdaptiveProtocol.withWriteOnce rather than enforced on unwrapped protocols; shared init \
    draws are not attributed to per-party tapes, and under .nonErasing the outer adaptiveRouter \
    still appends global snapshot history. Tape monotonicity covers arbitrary native push \
    adversaries and environments; the budget theorems apply to embedded \
    pull-model wrappers (not Canetti's PPT ITM UC model)."

register_result "uc-typedpush-adaptive-storage-equiv" where
  title := "Unconditional all-fuel ComponentSim equivalences for withWriteOnce in \
    UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_withWriteOnce_project,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt
  ]
  corollaries := [
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_project,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing_eq,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_noCorrupt
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). Per-party write-once tapes are supplied by \
    UC.AdaptiveProtocol.withWriteOnce rather than enforced on unwrapped protocols; under \
    .nonErasing the outer adaptiveRouter still appends global snapshot history. These \
    ComponentSim equivalences hold unconditionally at every fuel for embedded pull-model wrappers \
    (not Canetti's PPT ITM UC model)."

register_result "uc-typedpush-adaptive-storage-realsep" where
  title := "Exact 11-step real fuel threshold for otpSepEnv under non-erasing withWriteOnce"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_otpSep_real
  ]
  corollaries := [
    succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one,
    succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). Establishes the exact 11-step real execution law and sharpness \
    threshold of otpReal.withWriteOnce .nonErasing against otpSepEnv for embedded pull-model \
    wrappers (not Canetti's PPT ITM UC model)."

register_result "uc-typedpush-adaptive-storage-separation" where
  title := "Unconditional coin-exposure separation under non-erasing withWriteOnce in \
    UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half,
    advantage_adaptiveTypedPushSystem_otpSep_ge_half
  ]
  corollaries := [
    not_pushEmulatesWithin_otpReal_withWriteOnce,
    not_pushEmulates_otpReal_withWriteOnce
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). The .nonErasing >= 1/2 separation holds against all simulators \
    (no query or polynomial bound) and all ideal scheduler fuels for embedded pull-model wrappers \
    (not Canetti's PPT ITM UC model); not_pushEmulatesWithin_otpReal_withWriteOnce and \
    not_pushEmulates_otpReal_withWriteOnce extend this to native push adversaries and \
    environments."

register_result "uc-typedpush-adaptive-storage" where
  title := "Unconditional 0-error erasing OTP emulation in UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    otpReal_withWriteOnce_erasing_pushEmulatesWithin,
    eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal,
    eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq
  ]
  corollaries := [
    eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal,
    eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq,
    advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). The .erasing 0-error result yields native PushEmulatesWithin for \
    otpReal.withWriteOnce .erasing; the remaining adaptiveTypedPushSystem theorems apply to \
    embedded pull-model wrappers (not Canetti's PPT ITM UC model)."
