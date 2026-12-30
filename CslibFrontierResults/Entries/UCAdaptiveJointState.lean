/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState

/-!
# Collected results: adaptive joint-state UC composition in the snapshot call-bounded model
-/

register_result "uc-adaptive-joint-state-budgets" where
  title := "Adaptive joint-state UC call-budget preservation for multi-session functionalities and \
    eager multi-session composition"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isBounded,
    Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_polyBounded,
    Cslib.Crypto.Protocols.UC.composeMultiAdaptive_isBounded,
    Cslib.Crypto.Protocols.UC.composeMultiAdaptive_polyBounded
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) certifying pointwise and \
    polynomial call-budget preservation in cslib-frontier's snapshot, call-bounded, fixed-n-party, \
    fixed-m-session adaptive UC model. \
    Covers: 2 * t and 2 * pF call-budget bounds (independent of session count) for the lazy \
    multi-session lifting AdaptiveIdealFunctionality.multiSession, and pointwise and polynomial \
    call-budget preservation for the eager m-session adaptive composition composeMultiAdaptive. \
    Model boundary: oracle-call-bounded machines (not strict-PPT runtime or execCut bounds)."

register_result "uc-adaptive-joint-state-composition" where
  title := "Adaptive joint-state UC composition (lazy-vs-eager execution equivalence, \
    factor-1 concrete emulation, and asymptotic transfer)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_run_adaptiveRouter_compose_toJoint_multiSession,
    Cslib.Crypto.Protocols.UC.eval_adaptiveExec_compose_toJoint_multiSession,
    Cslib.Crypto.Protocols.UC.eval_adaptiveExec_composeMultiAdaptive_toJoint,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.toJoint_multiSession,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.multiSession_toJoint,
    Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_dummy_indistinguishableWithin_of_corruptSync,
    Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_indistinguishableWithin_of_corruptSync,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.compose_toJoint,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.compose_toJoint,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toJoint,
    Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toJoint_trans
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) formalizing a step toward \
    [CanettiRabin2003] Theorem 1 under adaptive corruptions in cslib-frontier's snapshot, \
    call-bounded, fixed-n-party, fixed-m-session adaptive UC framework. \
    Covers: (1) AdaptiveIdealFunctionality, its lazy multi-session lifting \
    (AdaptiveIdealFunctionality.multiSession) storing a chronological corruption log so uninvoked \
    sub-sessions replay F.onCorrupt in exact corruption order on first touch without requiring \
    F.onCorrupt to commute, and its eager multi-session composition composeMultiAdaptive tracking \
    activated sub-sessions, (2) exact router-level and execution-level lazy-vs-eager equivalence \
    (eval_run_adaptiveRouter_compose_toJoint_multiSession, \
    eval_adaptiveExec_compose_toJoint_multiSession, \
    eval_adaptiveExec_composeMultiAdaptive_toJoint) across both CorruptionModes, arbitrary \
    probabilistic F.init, arbitrary F.onCorrupt, and erasing/non-erasing outer protocols, \
    (3) zero-error bidirectional AdaptiveEmulatesWithin steps via adaptiveJointDemux and \
    adaptiveJointMux, (4) factor-1 (no m factor) concrete adaptive JUC composition under \
    Game.IndistinguishableWithin with AdaptiveEnvWithin (both unconditional via .status checks \
    and sharper under CorruptSync), for dummy and arbitrary bounded adversaries, and \
    (5) polynomial AdaptiveEmulatesDummyWithin / AdaptiveEmulatesWithin and asymptotic \
    AdaptiveEmulates composition and transitivity. \
    Model boundaries: oracle-call-bounded machines (not strict-PPT runtime or execCut), fixed \
    finite n parties and m sub-sessions (not unbounded dynamic session creation), snapshot-based \
    corruption reports where unactivated sub-sessions return none until first touched, and \
    compositional theorems require ViewStableOnCorrupt on the outer hybrid protocol and joint \
    realization."
