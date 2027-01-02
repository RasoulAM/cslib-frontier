/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Budgets
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy

/-!
# Collected results: push-semantics UC emulation, combinator budgets, and dummy-adversary lemma
-/

register_result "uc-typedpush-uc-compose-preorder" where
  title := "Preorder and concrete-to-asymptotic transfer for push-semantics UC emulation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.mono,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.refl,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.trans,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.pushEmulates,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulates.refl,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulates.trans
  ]
  review := .recorded
  scope := "Library-original independent formulation (no external theorem correspondence claimed) \
    in the statistical, unbounded-local-computation, call-bounded, single-token typed-push \
    runtime (not Canetti's PPT ITM UC model). Establishes monotonicity, reflexivity, \
    transitivity (via fuel stabilization at the intermediate simulator's pushExecFuel threshold), \
    and concrete-to-asymptotic transfer for PushEmulatesWithin and PushEmulates. Budgets restrict \
    only per-activation sampling calls, adversary reply-cascade rounds, and environment emissions; \
    local computation, state size, and message sizes are unbounded, with fixed static wiring and \
    no cumulative import tokens or dynamic ITI spawning."

register_result "uc-typedpush-uc-compose-budgets" where
  title := "Collapse, simulator-composition, and adversary-absorption budgets for push-semantics UC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_collapse,
    Cslib.Crypto.Protocols.UC.TypedPush.compPushSim_polyBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.absorbPushAdv_polyBounded
  ]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token typed-push runtime (not Canetti's PPT \
    ITM UC model). Proves per-activation sampling-call budget preservation for SubSystem.collapse, \
    and polynomial sampling/cascade/emission budget preservation for compPushSim and \
    absorbPushAdv. Bounds count only sampling calls, reply-cascade rounds, and environment \
    emissions, not Turing-machine or Word-RAM runtime, state size, or message length."

register_result "uc-typedpush-dummy-adversary" where
  title := "Dummy-adversary completeness in call-bounded statistical push-semantics UC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_eq_dummy_absorb,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_compPushSim_eq_absorb,
    Cslib.Crypto.Protocols.UC.TypedPush.pushAdvantage_compPushSim,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesDummyWithin.pushEmulatesWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.pushEmulatesDummyWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.pushEmulates_iff_pushEmulatesDummy
  ]
  review := .recorded
  scope := "Library-original independent formulation (no correspondence to Canetti's PPT ITM \
    Claim 11 claimed) in the statistical, unbounded-local-computation, call-bounded, single-token \
    typed-push runtime with fixed static wiring. Gives exact execution-law and advantage \
    identities for absorbing any cascade-bounded PushAdversary into any emission-bounded \
    PushEnvironment via absorbPushAdv and composing a dummy-adversary simulator via compPushSim, \
    concrete bidirectional transfer between PushEmulatesWithin and PushEmulatesDummyWithin \
    (overhead pushCompSimPoly, environment budget pushAbsorbAdvPoly), and exact asymptotic \
    equivalence PushEmulates ↔ PushEmulatesDummy. Local computation, state size, and message \
    sizes are unbounded; there are no import tokens or dynamic ITI spawning."
