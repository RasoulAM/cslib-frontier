/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS

/-!
# Shifted-Key Dual-Mode DDH 1-out-of-2 OT Protocol and Simulator

Defines the network and state types, the exact-unit/ideal-CRS local
$\mathcal{F}_{\mathrm{crs}}$-hybrid protocol `pvwOTHybridIdeal` / `pvwOTProtocolIdeal`, the
fair-coin (`sampleNonzeroExp` / `sampleExp`) sanitized protocol `pvwOTHybrid` / `pvwOTProtocol`
sharing the single-activation handler `pvwStep`, the unified straight-line simulators
`pvwOTSimIdeal` and `pvwOTSim`, and the fixed-CRS closed execution machines `pvwFixedCRSMachine`
and `pvwFixedCRSMachineSampled` for a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008] (Sections 3-5; locator not verified) in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Modelling notes

* **Nonzero party exponents (`pvwUnifNonzeroExp` / `sampleNonzeroExp`) and fair-coin sanitized
  protocol/simulator**:
  Honest receiver `1` and honest sender `0` draw exponents from `{1, ..., q - 1}`
  (`pvwUnifNonzeroExp` in `*Ideal` / `pvwFixedCRSMachine`, and
  `PrimeOrderGroupFamily.sampleNonzeroExp` in `pvwStep` / `pvwSampleEncPairSampled`) and encrypt
  branches via `pvwEncryptPairNonzero` (defined in `DualMode.lean`) so neither receiver randomness
  `r = 0` nor identity ciphertext first components `c = encode 0` occur in honest support (for
  every prime order `q ≥ 2`, including `q = 2`). CRS setup and simulator state sanitization use
  `pvwCRS` / `sampleExp`, `sanitizePVWState`, and `sanitizePVWSimState`; strict-PPT certificates
  and `UC.Computational.EmulatesOn` composition are proved in `SimStep.lean`, `Certificates.lean`,
  and `Realize.lean` (#8377 / #5293).
* **Authenticated channels and wire validation**: Honest `1 → 0` (`deliverPK`) and `0 → 1`
  (`deliverCT`) messages are authenticated. Corrupted-receiver public keys (`1 ∈ C`) are validated
  via `pvwValidRecvMsg` (`DecodablePrimeOrderGroupFamily.isElem` on both words), and
  corrupted-sender ciphertexts (`0 ∈ C`) are validated via `pvwValidSendMsg` (`isElem` on all four
  words and non-identity `c != encode 0` on both branches) in both the protocol and the simulator.
* **Explicit abort**: `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.
* **Unified static simulator**: `pvwOTSimIdeal` receives `C` at init: decryption mode with dual
  trapdoor `(w, w - y)` when `0 ∈ C`, messy mode with trapdoor `α` when `C = {1}`, and decryption
  mode with random key `(w₁ • g, w₂ • g)` (both branches messy when `w₂ ≠ α * w₁`) when `C = ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWNetQ`, `Cslib.Crypto.Protocols.UC.PVWNetR`,
  `Cslib.Crypto.Protocols.UC.PVWFullNetQ`, `Cslib.Crypto.Protocols.UC.PVWFullNetR`,
  `Cslib.Crypto.Protocols.UC.PVWExecSpec`, `Cslib.Crypto.Protocols.UC.PVWEnvironment`,
  `Cslib.Crypto.Protocols.UC.PVWAdversary`, `Cslib.Crypto.Protocols.UC.PVWRecvChoice`,
  `Cslib.Crypto.Protocols.UC.PVWState`, `Cslib.Crypto.Protocols.UC.PVWSimPK`,
  `Cslib.Crypto.Protocols.UC.PVWSimState`.
* `Cslib.Crypto.Protocols.UC.pvwOTHybridAtIdeal`, `Cslib.Crypto.Protocols.UC.pvwOTHybridIdeal`,
  `Cslib.Crypto.Protocols.UC.pvwOTProtocolIdeal`, `Cslib.Crypto.Protocols.UC.pvwOTSimAtIdeal`,
  `Cslib.Crypto.Protocols.UC.pvwOTSimIdeal`, `Cslib.Crypto.Protocols.UC.pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.sanitizePVWState`, `Cslib.Crypto.Protocols.UC.sanitizePVWSimState`,
  `Cslib.Crypto.Protocols.UC.pvwStep`, `Cslib.Crypto.Protocols.UC.pvwOTHybridAt`,
  `Cslib.Crypto.Protocols.UC.pvwOTHybrid`, `Cslib.Crypto.Protocols.UC.pvwOTProtocol`,
  `Cslib.Crypto.Protocols.UC.pvwOTSimAt`, `Cslib.Crypto.Protocols.UC.pvwOTSim`,
  `Cslib.Crypto.Protocols.UC.pvwFixedCRSMachineSampled`.

Also provides `sanitizePVWState_idem` and `sanitizePVWSimState_idem` (idempotence).

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3-5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability

/-! ### Network, environment, and machine state types -/

/-- Direct network queries for the `fcrs`-hybrid PVW08 OT protocol. -/
inductive PVWNetQ : Type
  | readPK
  | deliverPK (pk : PVWRecvMsg)
  | readCT
  | deliverCT (ct : PVWSendMsg)
  | abort
  deriving DecidableEq, Repr

/-- Direct network replies for the `fcrs`-hybrid PVW08 OT protocol. -/
inductive PVWNetR : Type
  | pk (msg : Option PVWRecvMsg)
  | ct (msg : Option PVWSendMsg)
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `pvwOTProtocolIdeal` (OT channel plus routed `fcrs` port). -/
abbrev PVWFullNetQ : Type := PVWNetQ ⊕ RoutedNetQ 2 Unit Unit

/-- Full network reply type of `pvwOTProtocolIdeal` (OT channel plus routed `fcrs` port). -/
abbrev PVWFullNetR : Type := PVWNetR ⊕ RoutedNetR CRSTriple CRSTriple

/-- Environment oracle specification for dummy-adversary `pvwOTProtocolIdeal` executions. -/
abbrev PVWExecSpec :=
  execSpec 2 (OTInput Bool) (OTOutput Bool)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Environment type for dummy-adversary `pvwOTProtocolIdeal` executions. -/
abbrev PVWEnvironment : Type :=
  Environment 2 (OTInput Bool) (OTOutput Bool)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Ideal-world adversary type against `fot Bool` exposing the dummy-adversary PVW08 interface. -/
abbrev PVWAdversary : Type 1 :=
  ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Recorded choice, randomness exponent, and posted key of honest receiver `1`. -/
structure PVWRecvChoice : Type where
  /-- Receiver's choice bit `b`. -/
  bit : Bool
  /-- Receiver's discrete-log randomness `r < q`. -/
  rand : ℕ
  /-- Receiver's posted message `(A, B)`. -/
  pk : PVWRecvMsg
  deriving DecidableEq, Repr

/-- Joint party state of `pvwOTHybridAtIdeal` and `pvwFixedCRSMachine`. -/
structure PVWState : Type where
  /-- Honest sender `0`'s message pair, write-once. -/
  senderMsgs : Option (OTMessages Bool) := none
  /-- Honest sender `0`'s generated ciphertext pair, write-once. -/
  senderCT : Option PVWSendMsg := none
  /-- Honest receiver `1`'s choice, randomness, and posted key, write-once. -/
  recvChoice : Option PVWRecvChoice := none
  /-- Honest receiver `1`'s delivered or aborted output, write-once. -/
  recvOut : Option (OTOutput Bool) := none
  deriving DecidableEq, Repr

/-- Lazily sampled simulated receiver key stored by `pvwOTSimIdeal`. -/
structure PVWSimPK : Type where
  /-- Simulated key `(A, B)`. -/
  pk : PVWRecvMsg
  /-- Trapdoor exponent `w` when `C = {0}` (`0` when `C = ∅`). -/
  trap : ℕ
  deriving DecidableEq, Repr

/-- Internal state of the unified straight-line simulator `pvwOTSimIdeal`. -/
structure PVWSimState : Type where
  /-- Simulated CRS triple `(h, u, v)`. -/
  crs : CRSTriple
  /-- First CRS exponent `α` (`h = α • g`). -/
  alpha : ℕ := 0
  /-- Second CRS exponent `y` (`u = y • g`). -/
  y : ℕ := 0
  /-- Lazily sampled simulated receiver key (`1 ∉ C`). -/
  simPK : Option PVWSimPK := none
  /-- Simulated sender ciphertext pair (`0 ∉ C`). -/
  simCT : Option PVWSendMsg := none
  /-- Whether honest receiver `1` has delivered or aborted (`1 ∉ C`). -/
  recDone : Bool := false
  deriving DecidableEq, Repr

/-! ### `F_crs`-hybrid protocol, unified simulator, and fixed-CRS machine -/

/-- Ideal-sampling dual-mode DDH 1-out-of-2 OT hybrid protocol at a fixed group description
`desc`. -/
@[expose] def pvwOTHybridAtIdeal (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit CRSTriple)
      (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR) where
  State := PVWState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b => match st.recvChoice with
          | none => do
            match ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ()) with
            | some crs =>
              let r ← ProbOracleComp.sample (pvwUnifNonzeroExp (F.order desc))
              let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r
              pure (none, { st with recvChoice := some ⟨b, r, pk⟩ })
            | none => pure (none, st)
          | some _ => pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr .readPK, st =>
      pure (.pk (if (1 : Fin 2) ∈ C then none else st.recvChoice.map (·.pk)), st)
    | .inr (.deliverPK pk), st =>
      if (0 : Fin 2) ∈ C then pure (.ack, st)
      else match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        let ok : Bool := if (1 : Fin 2) ∈ C then pvwValidRecvMsg F desc pk
          else st.recvChoice.map (·.pk) == some pk
        if ok then do
          match ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (0, ()) with
          | some crs =>
            let ct ← ProbOracleComp.sample
              (pvwSampleEncPairNonzero F.toPrimeOrderGroupFamily desc crs pk msgs)
            pure (.ack, { st with senderCT := some ct })
          | none => pure (.ack, st)
        else pure (.ack, st)
      | _, _ => pure (.ack, st)
    | .inr .readCT, st => pure (.ct (if (0 : Fin 2) ∈ C then none else st.senderCT), st)
    | .inr (.deliverCT ct), st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.recvOut, st.recvChoice with
      | none, some rc =>
        let ok : Bool := if (0 : Fin 2) ∈ C then pvwValidSendMsg F desc ct
          else st.senderCT == some ct
        if ok then
          let m := pvwDecrypt F.toPrimeOrderGroupFamily desc rc.bit rc.rand ct
          pure (.ack, { st with recvOut := some (.delivered m) })
        else pure (.ack, st)
      | _, _ => pure (.ack, st)
    | .inr .abort, st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.recvOut with
      | none => pure (.ack, { st with recvOut := some .aborted })
      | some _ => pure (.ack, st)

/-- Ideal-sampling `fcrs`-hybrid PVW08 OT protocol over parameter family `d : ℕ → F.Desc`. -/
@[expose] def pvwOTHybridIdeal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    HybridProtocol 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR Unit CRSTriple :=
  fun κ C => pvwOTHybridAtIdeal F (d κ) C

/-- Full composed ideal-sampling `fcrs`-hybrid PVW08 1-out-of-2 OT protocol (draws exact nonzero
party exponents via `pvwUnifNonzeroExp` and CRS exponents via `pvwUnifExp`). -/
@[expose] def pvwOTProtocolIdeal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    Protocol 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR :=
  compose (pvwOTHybridIdeal F d) (fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol

/-- Unified straight-line ideal-sampling dummy-adversary simulator at fixed group description
`desc`. -/
@[expose] def pvwOTSimAtIdeal (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :
    Machine
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (netSpec (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) where
  State := PVWSimState
  init :=
    let wg := F.encode desc (F.generator desc)
    if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then do
      let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
      let z ← pvwUnifExp (F.order desc)
      return { crs := { h := F.smul (desc, α, wg), u := F.smul (desc, y, wg),
                        v := F.smul (desc, z, wg) }, alpha := α, y := y }
    else do
      let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
      let wh := F.smul (desc, α, wg)
      return { crs := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) },
               alpha := α, y := y }
  handle qIn st :=
    let q := F.order desc; let wg := F.encode desc (F.generator desc)
    match qIn with
    | .inl _ => pure (.inl none, st)
    | .inr (.inr (.inl (i, ()))) =>
      pure (.inr (.inr (.inl (if i ∈ C then some st.crs else none))), st)
    | .inr (.inr (.inr ())) => pure (.inr (.inr (.inr st.crs)), st)
    | .inr (.inl .readPK) =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl (.pk none)), st)
      else match st.simPK with
      | some sp => pure (.inr (.inl (.pk (some sp.pk))), st)
      | none => do
        match ← queryNet (.inr .query) with
        | .inr (.status s) =>
          if s.receiverReady then
            if (0 : Fin 2) ∈ C then do
              let w ← ProbOracleComp.sample (pvwUnifExp q)
              let pk : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, st.crs.h) }
              pure (.inr (.inl (.pk (some pk))), { st with simPK := some ⟨pk, w⟩ })
            else do
              let w₁ ← ProbOracleComp.sample (pvwUnifExp q)
              let w₂ ← ProbOracleComp.sample (pvwUnifExp q)
              let pk : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
              pure (.inr (.inl (.pk (some pk))), { st with simPK := some ⟨pk, 0⟩ })
          else pure (.inr (.inl (.pk none)), st)
        | _ => pure (.inr (.inl (.pk none)), st)
    | .inr (.inl (.deliverPK pk)) =>
      if (0 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.simCT with
      | some _ => pure (.inr (.inl .ack), st)
      | none =>
        if (1 : Fin 2) ∈ C then
          if pvwValidRecvMsg F desc pk then do
            match ← queryNet (.inr .query) with
            | .inr (.status s) =>
              if s.senderReady then do
                let b := pvwExtractChoice F.toPrimeOrderGroupFamily desc st.alpha pk
                let _ ← queryNet (.inl (1, .choose b)); let _ ← queryNet (.inr .deliver)
                let m := match ← queryNet (.inl (1, .query)) with
                  | .inl (some (.delivered bit)) => bit | _ => false
                let msgs : OTMessages Bool := if b then ⟨false, m⟩ else ⟨m, false⟩
                let ct ← ProbOracleComp.sample
                  (pvwSampleEncPairNonzero F.toPrimeOrderGroupFamily desc st.crs pk msgs)
                pure (.inr (.inl .ack), { st with simCT := some ct })
              else pure (.inr (.inl .ack), st)
            | _ => pure (.inr (.inl .ack), st)
          else pure (.inr (.inl .ack), st)
        else do
          match ← queryNet (.inr .query) with
          | .inr (.status s) =>
            if s.senderReady && s.receiverReady then do
              let (pk₀, st1) ← match st.simPK with
                | some sp => pure (sp.pk, st)
                | none => do
                  let w₁ ← ProbOracleComp.sample (pvwUnifExp q)
                  let w₂ ← ProbOracleComp.sample (pvwUnifExp q)
                  let p : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
                  pure (p, { st with simPK := some ⟨p, 0⟩ })
              if pk = pk₀ then do
                let ct ← ProbOracleComp.sample
                  (pvwSampleEncPairNonzero F.toPrimeOrderGroupFamily desc st.crs pk₀ ⟨false, false⟩)
                pure (.inr (.inl .ack), { st1 with simCT := some ct })
              else pure (.inr (.inl .ack), st1)
            else pure (.inr (.inl .ack), st)
          | _ => pure (.inr (.inl .ack), st)
    | .inr (.inl .readCT) =>
      pure (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.simCT))), st)
    | .inr (.inl (.deliverCT ct)) =>
      if (1 : Fin 2) ∈ C || st.recDone then pure (.inr (.inl .ack), st)
      else if (0 : Fin 2) ∈ C then
        if pvwValidSendMsg F desc ct then do
          match ← queryNet (.inr .query) with
          | .inr (.status s) =>
            if s.receiverReady then do
              let (w, st1) ← match st.simPK with
                | some sp => pure (sp.trap, st)
                | none => do
                  let w ← ProbOracleComp.sample (pvwUnifExp q)
                  let p : PVWRecvMsg :=
                    { a := F.smul (desc, w, wg), b := F.smul (desc, w, st.crs.h) }
                  pure (w, { st with simPK := some ⟨p, w⟩ })
              let m₀ := pvwDecrypt F.toPrimeOrderGroupFamily desc false w ct
              let m₁ := pvwDecrypt F.toPrimeOrderGroupFamily desc true ((w + q - st.y) % q) ct
              let _ ← queryNet (.inl (0, .send ⟨m₀, m₁⟩)); let _ ← queryNet (.inr .deliver)
              pure (.inr (.inl .ack), { st1 with recDone := true })
            else pure (.inr (.inl .ack), st)
          | _ => pure (.inr (.inl .ack), st)
        else pure (.inr (.inl .ack), st)
      else if st.simCT == some ct then do
        let _ ← queryNet (.inr .deliver)
        pure (.inr (.inl .ack), { st with recDone := true })
      else pure (.inr (.inl .ack), st)
    | .inr (.inl .abort) =>
      if (1 : Fin 2) ∈ C || st.recDone then pure (.inr (.inl .ack), st)
      else do let _ ← queryNet (.inr .abort); pure (.inr (.inl .ack), { st with recDone := true })

/-- Unified straight-line ideal-sampling dummy-adversary simulator for `pvwOTProtocolIdeal` against
`fot Bool`. -/
@[expose] def pvwOTSimIdeal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) : PVWAdversary :=
  fun κ C => pvwOTSimAtIdeal F (d κ) C

/-- Closed execution machine for `pvwOTProtocolIdeal` with a fixed `crs : CRSTriple`. -/
@[expose] def pvwFixedCRSMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b => match st.recvChoice with
          | none => do
            let r ← ProbOracleComp.sample (pvwUnifNonzeroExp (F.order desc))
            let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r
            pure (none, { st with recvChoice := some ⟨b, r, pk⟩ })
          | some _ => pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if (1 : Fin 2) ∈ C then none else st.recvChoice.map (·.pk)))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      if (0 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        let ok : Bool := if (1 : Fin 2) ∈ C then pvwValidRecvMsg F desc pk
          else st.recvChoice.map (·.pk) == some pk
        if ok then do
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPairNonzero F.toPrimeOrderGroupFamily desc crs pk msgs)
          pure (.inr (.inl .ack), { st with senderCT := some ct })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st =>
      pure (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.senderCT))), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.recvOut, st.recvChoice with
      | none, some rc =>
        let ok : Bool := if (0 : Fin 2) ∈ C then pvwValidSendMsg F desc ct
          else st.senderCT == some ct
        if ok then
          let m := pvwDecrypt F.toPrimeOrderGroupFamily desc rc.bit rc.rand ct
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered m) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, ())))), st =>
      pure (.inr (.inr (.inl (if i ∈ C then some crs else none))), st)
    | .inr (.inr (.inr (.inr ()))), st => pure (.inr (.inr (.inr crs)), st)

/-! ### State sanitization and fair-coin (`sampleNonzeroExp` / `sampleExp`) sanitized protocol -/

/-- Sanitize `PVWState` by clamping stored words to `B` and reducing the receiver exponent mod `q`.
For `B := F.toPrimeOrderGroupFamily.elemLenBound desc` and positive `q := F.order desc`, this is
the identity on reachable protocol states and bounds post-activation state and reply sizes
(arbitrary `B, q` do not preserve arbitrary words or bound exponents when `q = 0`). -/
@[expose] def sanitizePVWState (B q : ℕ) (st : PVWState) : PVWState where
  senderMsgs := st.senderMsgs
  senderCT := st.senderCT.map (pvwClampSendMsg B)
  recvChoice := st.recvChoice.map fun rc =>
    { bit := rc.bit, rand := rc.rand % q, pk := pvwClampRecvMsg B rc.pk }
  recvOut := st.recvOut

/-- `sanitizePVWState` is idempotent. -/
theorem sanitizePVWState_idem (B q : ℕ) (st : PVWState) :
    sanitizePVWState B q (sanitizePVWState B q st) = sanitizePVWState B q st := by
  cases st with
  | mk sm ct rc ro =>
    cases ct <;> cases rc <;>
      simp [sanitizePVWState, pvwClampSendMsg_idem, pvwClampRecvMsg_idem]

/-- Shared fair-coin (`F.sampleNonzeroExp`) sanitized single-activation step for both the
`fcrs`-hybrid protocol `pvwOTHybridAt` and the fixed-CRS closed machine
`pvwFixedCRSMachineSampled`. -/
@[expose] noncomputable def pvwStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (ocrs : Option CRSTriple)
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (stRaw : PVWState) :
    ProbComp (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState) :=
  let Fp := F.toPrimeOrderGroupFamily
  let B := Fp.elemLenBound desc
  let qOrd := F.order desc
  let st := sanitizePVWState B qOrd stRaw
  Prod.map id (sanitizePVWState B qOrd) <$>
    match q with
    | .inl (i, x) =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b => match st.recvChoice, ocrs with
          | none, some crs => do
            let r ← Fp.sampleNonzeroExp κ desc
            let r' := r % qOrd
            let pk := pvwChoosePK Fp desc (clampCRS B crs) b r'
            pure (none, { st with recvChoice := some ⟨b, r', pk⟩ })
          | _, _ => pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr nq =>
      match nq with
      | .readPK => pure (.pk (if (1 : Fin 2) ∈ C then none else st.recvChoice.map (·.pk)), st)
      | .deliverPK pk =>
        if (0 : Fin 2) ∈ C then pure (.ack, st)
        else match st.senderMsgs, st.senderCT, ocrs with
        | some msgs, none, some crs =>
          let ok : Bool := if (1 : Fin 2) ∈ C then pvwValidRecvMsg F desc pk
            else st.recvChoice.map (·.pk) == some pk
          if ok then do
            let ct ← pvwSampleEncPairSampled Fp desc κ (clampCRS B crs) (pvwClampRecvMsg B pk) msgs
            pure (.ack, { st with senderCT := some ct })
          else pure (.ack, st)
        | _, _, _ => pure (.ack, st)
      | .readCT => pure (.ct (if (0 : Fin 2) ∈ C then none else st.senderCT), st)
      | .deliverCT ct =>
        if (1 : Fin 2) ∈ C then pure (.ack, st)
        else match st.recvOut, st.recvChoice with
        | none, some rc =>
          let ok : Bool := if (0 : Fin 2) ∈ C then pvwValidSendMsg F desc ct
            else st.senderCT == some ct
          if ok then
            let m := pvwDecrypt Fp desc rc.bit rc.rand ct
            pure (.ack, { st with recvOut := some (.delivered m) })
          else pure (.ack, st)
        | _, _ => pure (.ack, st)
      | .abort =>
        if (1 : Fin 2) ∈ C then pure (.ack, st)
        else match st.recvOut with
        | none => pure (.ack, { st with recvOut := some .aborted })
        | some _ => pure (.ack, st)

/-- Fair-coin (`F.sampleNonzeroExp`) sanitized dual-mode DDH 1-out-of-2 OT hybrid protocol at
`(desc, κ)`. On `deliverPK`, queries `fcrs` at `(0, ())` whenever `0 ∉ C`, `senderMsgs.isSome`,
and `senderCT.isNone` before checking `ok` (observationally identical against stateless `fcrs`,
at most `1` query per activation). -/
@[expose] noncomputable def pvwOTHybridAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit CRSTriple)
      (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR) where
  State := PVWState
  init := pure {}
  handle q stRaw :=
    let st := sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) stRaw
    match q with
    | .inl (i, x) =>
      match x with
      | .choose b =>
        if decide (i ∈ C) || decide (i = 0) || st.recvChoice.isSome then
          ProbOracleComp.sample (pvwStep F desc κ C none (.inl (i, .choose b)) stRaw)
        else do
          let ocrs ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
          ProbOracleComp.sample (pvwStep F desc κ C ocrs (.inl (i, .choose b)) stRaw)
      | x => ProbOracleComp.sample (pvwStep F desc κ C none (.inl (i, x)) stRaw)
    | .inr nq =>
      match nq with
      | .deliverPK pk =>
        if decide ((0 : Fin 2) ∈ C) || st.senderMsgs.isNone || st.senderCT.isSome then
          ProbOracleComp.sample (pvwStep F desc κ C none (.inr (.deliverPK pk)) stRaw)
        else do
          let ocrs ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (0, ())
          ProbOracleComp.sample (pvwStep F desc κ C ocrs (.inr (.deliverPK pk)) stRaw)
      | nq => ProbOracleComp.sample (pvwStep F desc κ C none (.inr nq) stRaw)

/-- Fair-coin (`F.sampleNonzeroExp`) sanitized `fcrs`-hybrid PVW08 OT hybrid protocol over parameter
family `d : ℕ → F.Desc`. -/
@[expose] noncomputable def pvwOTHybrid (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    HybridProtocol 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR Unit CRSTriple :=
  fun κ C => pvwOTHybridAt F (d κ) κ C

/-- Full composed fair-coin (`sampleNonzeroExp` / `sampleExp`) sanitized `fcrs`-hybrid PVW08
1-out-of-2 OT protocol. -/
@[expose] noncomputable def pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    Protocol 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR :=
  compose (pvwOTHybrid F d) (fcrs 2 (pvwCRS F.toPrimeOrderGroupFamily d)).toProtocol

/-- Fair-coin (`F.sampleNonzeroExp`) sanitized closed execution machine for `pvwOTProtocol` with
fixed `crs`. -/
@[expose] noncomputable def pvwFixedCRSMachineSampled (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWState
  init := pure {}
  handle q stRaw :=
    let B := F.toPrimeOrderGroupFamily.elemLenBound desc
    let st := sanitizePVWState B (F.order desc) stRaw
    match q with
    | .inl (i, x) =>
      ProbOracleComp.sample (pvwStep F desc κ C (some crs) (.inl (i, x)) stRaw)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl nq)) =>
      ProbOracleComp.sample
        ((fun p => (.inr (.inl p.1), p.2)) <$>
          pvwStep F desc κ C (some crs) (.inr nq) stRaw)
    | .inr (.inr (.inr (.inl (i, ())))) =>
      pure (.inr (.inr (.inl (if i ∈ C then some (clampCRS B crs) else none))), st)
    | .inr (.inr (.inr (.inr ()))) => pure (.inr (.inr (.inr (clampCRS B crs))), st)

/-! ### Sanitized fair-coin simulator -/

/-- Sanitize `PVWSimState` by clamping stored words to `B` and reducing stored exponents modulo `q`.
On reachable canonical states of `pvwOTSim`, this is the identity; the word-model state and reply
size certificates of `pvwOTSim` rest on it (#8377). -/
@[expose] def sanitizePVWSimState (B q : ℕ) (st : PVWSimState) : PVWSimState where
  crs := clampCRS B st.crs
  alpha := st.alpha % q
  y := st.y % q
  simPK := st.simPK.map fun sp => { pk := pvwClampRecvMsg B sp.pk, trap := sp.trap % q }
  simCT := st.simCT.map (pvwClampSendMsg B)
  recDone := st.recDone

/-- `sanitizePVWSimState` is idempotent. -/
theorem sanitizePVWSimState_idem (B q : ℕ) (st : PVWSimState) :
    sanitizePVWSimState B q (sanitizePVWSimState B q st) = sanitizePVWSimState B q st := by
  cases st with
  | mk crs a y sp sct rd =>
    cases sp <;> cases sct <;>
      simp [sanitizePVWSimState, clampCRS, clampWord_clampWord, pvwClampRecvMsg_idem,
        pvwClampSendMsg_idem]

/-- Unified straight-line fair-coin (`sampleNonzeroExp` / `sampleExp`) sanitized dummy-adversary
simulator at fixed group description `desc` and security parameter `κ`. Every activation sanitizes
its state on entry and exit via `sanitizePVWSimState`. -/
@[expose] noncomputable def pvwOTSimAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    Machine
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (netSpec (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) where
  State := PVWSimState
  init :=
    let Fp := F.toPrimeOrderGroupFamily
    let q := F.order desc; let wg := F.encode desc (F.generator desc)
    if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then do
      let α ← Fp.sampleExp κ desc; let y ← Fp.sampleExp κ desc; let z ← Fp.sampleExp κ desc
      return { crs := { h := F.smul (desc, α % q, wg), u := F.smul (desc, y % q, wg),
                        v := F.smul (desc, z % q, wg) }, alpha := α % q, y := y % q }
    else do
      let α ← Fp.sampleExp κ desc; let y ← Fp.sampleExp κ desc
      let wh := F.smul (desc, α % q, wg)
      return { crs := { h := wh, u := F.smul (desc, y % q, wg), v := F.smul (desc, y % q, wh) },
               alpha := α % q, y := y % q }
  handle qIn stRaw :=
    let Fp := F.toPrimeOrderGroupFamily
    let B := Fp.elemLenBound desc
    let q := F.order desc; let wg := F.encode desc (F.generator desc)
    let st := sanitizePVWSimState B q stRaw
    let ret (r : RoutedNetR (OTOutput Bool) PVWFullNetR) (st' : PVWSimState) :=
      pure (r, sanitizePVWSimState B q st')
    match qIn with
    | .inl _ => ret (.inl none) st
    | .inr (.inr (.inl (i, ()))) =>
      ret (.inr (.inr (.inl (if i ∈ C then some st.crs else none)))) st
    | .inr (.inr (.inr ())) => ret (.inr (.inr (.inr st.crs))) st
    | .inr (.inl .readPK) =>
      if (1 : Fin 2) ∈ C then ret (.inr (.inl (.pk none))) st
      else match st.simPK with
      | some sp => ret (.inr (.inl (.pk (some sp.pk)))) st
      | none => do
        match ← queryNet (.inr .query) with
        | .inr (.status s) =>
          if s.receiverReady then
            if (0 : Fin 2) ∈ C then do
              let w ← ProbOracleComp.sample (Fp.sampleExp κ desc)
              let w' := w % q
              let pk : PVWRecvMsg :=
                { a := F.smul (desc, w', wg), b := F.smul (desc, (w' * st.alpha) % q, wg) }
              ret (.inr (.inl (.pk (some pk)))) { st with simPK := some ⟨pk, w'⟩ }
            else do
              let w₁ ← ProbOracleComp.sample (Fp.sampleExp κ desc)
              let w₂ ← ProbOracleComp.sample (Fp.sampleExp κ desc)
              let pk : PVWRecvMsg :=
                { a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) }
              ret (.inr (.inl (.pk (some pk)))) { st with simPK := some ⟨pk, 0⟩ }
          else ret (.inr (.inl (.pk none))) st
        | _ => ret (.inr (.inl (.pk none))) st
    | .inr (.inl (.deliverPK pk)) =>
      if (0 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st
      else match st.simCT with
      | some _ => ret (.inr (.inl .ack)) st
      | none =>
        if (1 : Fin 2) ∈ C then
          if pvwValidRecvMsg F desc pk then do
            match ← queryNet (.inr .query) with
            | .inr (.status s) =>
              if s.senderReady then do
                let b := pvwExtractChoice Fp desc st.alpha pk
                let _ ← queryNet (.inl (1, .choose b)); let _ ← queryNet (.inr .deliver)
                let m := match ← queryNet (.inl (1, .query)) with
                  | .inl (some (.delivered bit)) => bit | _ => false
                let msgs : OTMessages Bool := if b then ⟨false, m⟩ else ⟨m, false⟩
                let ct ← ProbOracleComp.sample (pvwSampleEncPairSampled Fp desc κ st.crs pk msgs)
                ret (.inr (.inl .ack)) { st with simCT := some ct }
              else ret (.inr (.inl .ack)) st
            | _ => ret (.inr (.inl .ack)) st
          else ret (.inr (.inl .ack)) st
        else do
          match ← queryNet (.inr .query) with
          | .inr (.status s) =>
            if s.senderReady && s.receiverReady then do
              let (pk₀, st1) ← match st.simPK with
                | some sp => pure (sp.pk, st)
                | none => do
                  let w₁ ← ProbOracleComp.sample (Fp.sampleExp κ desc)
                  let w₂ ← ProbOracleComp.sample (Fp.sampleExp κ desc)
                  let p : PVWRecvMsg :=
                    { a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) }
                  pure (p, { st with simPK := some ⟨p, 0⟩ })
              if pk = pk₀ then do
                let ct ← ProbOracleComp.sample
                  (pvwSampleEncPairSampled Fp desc κ st.crs pk₀ ⟨false, false⟩)
                ret (.inr (.inl .ack)) { st1 with simCT := some ct }
              else ret (.inr (.inl .ack)) st1
            else ret (.inr (.inl .ack)) st
          | _ => ret (.inr (.inl .ack)) st
    | .inr (.inl .readCT) =>
      ret (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.simCT)))) st
    | .inr (.inl (.deliverCT ct)) =>
      if (1 : Fin 2) ∈ C || st.recDone then ret (.inr (.inl .ack)) st
      else if (0 : Fin 2) ∈ C then
        if pvwValidSendMsg F desc ct then do
          match ← queryNet (.inr .query) with
          | .inr (.status s) =>
            if s.receiverReady then do
              let (w, st1) ← match st.simPK with
                | some sp => pure (sp.trap, st)
                | none => do
                  let w ← ProbOracleComp.sample (Fp.sampleExp κ desc)
                  let w' := w % q
                  let p : PVWRecvMsg :=
                    { a := F.smul (desc, w', wg), b := F.smul (desc, (w' * st.alpha) % q, wg) }
                  pure (w', { st with simPK := some ⟨p, w'⟩ })
              let m₀ := pvwDecrypt Fp desc false w ct
              let m₁ := pvwDecrypt Fp desc true ((w + q - st.y) % q) ct
              let _ ← queryNet (.inl (0, .send ⟨m₀, m₁⟩)); let _ ← queryNet (.inr .deliver)
              ret (.inr (.inl .ack)) { st1 with recDone := true }
            else ret (.inr (.inl .ack)) st
          | _ => ret (.inr (.inl .ack)) st
        else ret (.inr (.inl .ack)) st
      else if st.simCT == some ct then do
        let _ ← queryNet (.inr .deliver)
        ret (.inr (.inl .ack)) { st with recDone := true }
      else ret (.inr (.inl .ack)) st
    | .inr (.inl .abort) =>
      if (1 : Fin 2) ∈ C || st.recDone then ret (.inr (.inl .ack)) st
      else do
        let _ ← queryNet (.inr .abort)
        ret (.inr (.inl .ack)) { st with recDone := true }

/-- Unified straight-line fair-coin (`sampleNonzeroExp` / `sampleExp`) sanitized dummy-adversary
simulator for `pvwOTProtocol` against `fot Bool`. -/
@[expose] noncomputable def pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    PVWAdversary :=
  fun κ C => pvwOTSimAt F (d κ) κ C

end Cslib.Crypto.Protocols.UC
