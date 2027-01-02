/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs

/-!
# Definitions for Plain-Model Unauthenticated-Network `fAuthGMW` Impossibility

This module specializes the `(In Out : Type)`-polymorphic plain-model `n`-party impossibility
engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Defs.lean`) to
`fAuthGMW n cap` (`In := AuthGMWInput n`, `Out := AuthGMWOutput`), defining the `fAuthGMW`
acceptance predicates (`hasWireReady`, `hasOpenedBit`) and wire-commitment constraint
(`WireCommittedTo`) supporting `CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.PlainAuthGMWProtocol`, `PlainAuthGMWNetQ`,
  `AuthGMWScenario`: `fAuthGMW`-specialized abbreviations for `MultiPartyPlain.PlainNetProtocol`,
  `PlainNetQ`, and `PlainNetScenario` (with arbitrary final `poll : AuthGMWInput n`).
* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.hasWireReady`, `hasOpenedBit`,
  `WireCommittedTo`: wire-readiness/opened-bit acceptance predicates and wire-commitment input
  constraints.
-/

namespace Cslib.Crypto.Protocols.UC.AuthGMWImpossibility

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain

/-- Plain-model `n`-party protocol over an unauthenticated point-to-point network matching the
`(AuthGMWInput n, AuthGMWOutput)` party-port interface. -/
public abbrev PlainAuthGMWProtocol (n : ℕ) (S Msg : Type) : Type :=
  PlainNetProtocol n (AuthGMWInput n) AuthGMWOutput S Msg

/-- Unauthenticated point-to-point network queries for `PlainAuthGMWProtocol`. -/
public abbrev PlainAuthGMWNetQ (n : ℕ) (Msg : Type) : Type :=
  PlainNetQ n Msg

/-- Plain-model `fAuthGMW` execution scenario with arbitrary final poll `poll : AuthGMWInput n`. -/
public abbrev AuthGMWScenario (n : ℕ) : Type :=
  PlainNetScenario n (AuthGMWInput n) AuthGMWOutput

/-- Acceptance predicate checking whether a `queryWire` output equals `some .wireReady`. -/
@[expose] public def hasWireReady : Option AuthGMWOutput → Bool
  | some .wireReady => true
  | _ => false

/-- Acceptance predicate checking whether a `queryOpen` output equals `some (.opened b)`. -/
@[expose] public def hasOpenedBit (b : Bool) : Option AuthGMWOutput → Bool
  | some (.opened b') => decide (b' = b)
  | _ => false

/-- Predicate constraining an input `x` issued by `owner` so that it never commits wire `w` to any
operation other than `.input owner` with bit `b0`. -/
@[expose] public def WireCommittedTo {n : ℕ} (w : ℕ) (owner : Fin n) (b₀ : Bool) :
    AuthGMWInput n → Prop
  | .commitInput w' owner' b' => w' = w → owner' = owner ∧ b' = b₀
  | .gate w' _ => w' ≠ w
  | .openTo _ _ | .queryWire _ | .queryOpen _ => True

end Cslib.Crypto.Protocols.UC.AuthGMWImpossibility
