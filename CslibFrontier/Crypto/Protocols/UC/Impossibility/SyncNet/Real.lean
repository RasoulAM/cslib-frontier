/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Real

/-!
# Real-World Execution Laws for Plain-Model `fSyncNet` Impossibility

This module specializes the polymorphic real-world execution laws of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Real.lean` to
`PlainSyncNetProtocol` and `SyncNetScenario` (`honestEnv`, `forgeEnv`, and two-session `mitmEnv`).

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_honestEnv`: exact real-world
  equality between `honestEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_forgeEnv`: exact real-world
  equality between `forgeEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_mitmEnv`: exact real-world
  independent-product law of `mitmEnv` when `sender != target`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.succProbability_exec_real_mitmEnv`: exact
  real-world acceptance probability `P.acceptProb (scA k) * P.acceptProb (scB k)` for `mitmEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability
open scoped NNReal

/-- Exact real-world execution law of `honestEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`. -/
public theorem eval_exec_real_honestEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (honestEnv Msg sc) κ z).eval =
      P.acceptGame κ (sc κ) :=
  MultiPartyPlain.eval_exec_real_honestEnv P (fun κ => (sc κ).toPlain) κ z

/-- Exact real-world execution law of `forgeEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`: identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (forgeEnv P sc) κ z).eval =
      P.acceptGame κ (sc κ) :=
  MultiPartyPlain.eval_exec_real_forgeEnv P (fun κ => (sc κ).toPlain) κ z

/-- Exact real-world execution law of `mitmEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty` when `sender != target`: exact independent product of `acceptGame (scA k)` and
`acceptGame (scB k)`. -/
public theorem eval_exec_real_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) {sender target : Fin n} (hne : sender ≠ target)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P sender target scA scB) κ z).eval =
      (P.acceptGame κ (scA κ)).bind fun a =>
        (P.acceptGame κ (scB κ)).bind fun b => PMF.pure (a && b) :=
  MultiPartyPlain.eval_exec_real_mitmEnv P hne
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) κ z

/-- Real-world acceptance probability of `mitmEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty` when `sender != target` equals `P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem succProbability_exec_real_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) {sender target : Fin n} (hne : sender ≠ target)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P sender target scA scB) κ z).eval =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) :=
  MultiPartyPlain.succProbability_exec_real_mitmEnv P hne
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) κ z

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
