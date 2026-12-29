/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-coin sampled Beaver–Haber erasing adaptive DH-OTP channel and simulator

Original formalization in this library's pull-only, snapshot, erasing adaptive UC word model
(not a cited theorem and not Canetti's ITM UC model [Canetti2020]; part of `#8377`, `#10559`,
`#10521`). Replaces every exact non-dyadic `ProbComp.unifFin (F.order (d κ) - 1)` draw in
`bhOTPChannel` and `bhOTPSim` with `PrimeOrderGroupFamily.sampleExp κ (d κ)` (fair-coin modular
reduction via `ProbComp.sampleModNat (κ + (encNat (F.order (d κ))).length) (F.order (d κ))`,
each draw within statistical distance `1 / 2 ^ κ` of uniform on `{0, ..., F.order (d κ) - 1}`),
rewrites group-element decoding and arithmetic using the polynomial-time word primitives
`DecodablePrimeOrderGroupFamily.isElem`, `PrimeOrderGroupFamily.smul`, `PrimeOrderGroupFamily.add`,
and `PrimeOrderGroupFamily.wordSub`, and sanitizes `BHState`
on entry so every reachable state is unchanged while every unreachable state is clamped to valid
group elements and canonical `< F.order (d κ)` exponents.

Statistical closeness, honest-run completeness, and chained DDH realization bounds live in
`UCAdaptiveOTPChannel.ErasingSamplingRealize`; global reply-length bounds and uniform strict-PPT
certificates live in `UCAdaptiveOTPChannel.ErasingSamplingPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhSanitizeOpt`, `Cslib.Crypto.Protocols.UC.bhSanitizeState`:
  canonical-element and modulo-order state sanitization (identity on reachable states).
* `Cslib.Crypto.Protocols.UC.bhWordSubOpt`, `Cslib.Crypto.Protocols.UC.bhFinishSenderWord`,
  `Cslib.Crypto.Protocols.UC.bhDeliverCWord`: guarded optional word subtraction and word-level
  deterministic group arithmetic matching `bhFinishSender` and `bhDeliverC`.
* `Cslib.Crypto.Protocols.UC.bhRecvDeriveSampled`, `Cslib.Crypto.Protocols.UC.bhSenderStepSampled`,
  `Cslib.Crypto.Protocols.UC.bhRecvStepSampled`, `Cslib.Crypto.Protocols.UC.bhDeliverASampled`,
  `Cslib.Crypto.Protocols.UC.bhNetStepSampled`, `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled`:
  fair-coin erasing adaptive DH-OTP protocol and step functions.
* `Cslib.Crypto.Protocols.UC.bhSimSyncSenderSampled`,
  `Cslib.Crypto.Protocols.UC.bhSimSyncRecvSampled`,
  `Cslib.Crypto.Protocols.UC.bhSimSyncDeliverSampled`,
  `Cslib.Crypto.Protocols.UC.bhSimSyncSampled`,
  `Cslib.Crypto.Protocols.UC.bhSimDeliverCSampled`,
  `Cslib.Crypto.Protocols.UC.bhSimBodySampled`,
  `Cslib.Crypto.Protocols.UC.bhOTPSimSampled`: fair-coin adaptive simulator and subroutines.

## Main results

* `Cslib.Crypto.Protocols.UC.bhSanitizeOpt_idemp`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeOpt_some_of_isElem`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_idemp`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_empty`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_iff`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_with`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_withFlags`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_setDeliveredA`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_setPendingMsg`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_setLazyPubC`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_senderInit`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_recvDerive`: idempotence and preservation lemmas for
  `bhSanitizeState`.
* `Cslib.Crypto.Protocols.UC.isElem_of_decode_eq_some`,
  `Cslib.Crypto.Protocols.UC.isElem_of_decode_eq_none`: shared decode-to-membership bridges for
  `DecodablePrimeOrderGroupFamily.isElem` (reused by `UCAdaptiveOTPChannel.ErasingSamplingRealize`).
* `Cslib.Crypto.Protocols.UC.bhWordSubOpt_eq`,
  `Cslib.Crypto.Protocols.UC.bhWordSubOpt_san`,
  `Cslib.Crypto.Protocols.UC.bhFinishSenderWord_eq`,
  `Cslib.Crypto.Protocols.UC.bhDeliverCWord_eq`: pointwise agreement of word-level group steps with
  `DecodablePrimeOrderGroupFamily.decode`-based arithmetic and sanitization of `bhWordSubOpt`.
* `Cslib.Crypto.Protocols.UC.applyInitialCorruptions_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhFinishSenderWord`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhDeliverB`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhDeliverCWord`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhSenderStepSampled`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhRecvDeriveSampled`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhRecvStepSampled`,
  `Cslib.Crypto.Protocols.UC.bhSanitizeState_bhDeliverASampled`: initial-corruption evaluation and
  step-level preservation of sanitized states.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1 and 7.2 (context only; not claimed equivalent to this pull-only word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability

/-! ### Sanitization and word-level group steps -/

/-- Retain an optional bitstring only when `F.isElem (desc, w)` holds. -/
@[expose] def bhSanitizeOpt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    Option (List Bool) → Option (List Bool)
  | some w => if F.isElem (desc, w) then some w else none
  | none => none

/-- Sanitize `BHState` by dropping non-canonical group words and reducing `senderExp` modulo
`F.order desc`. -/
@[expose] def bhSanitizeState (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) : BHState :=
  { s with
    pubA := bhSanitizeOpt F desc s.pubA
    deliveredA := bhSanitizeOpt F desc s.deliveredA
    pubB := bhSanitizeOpt F desc s.pubB
    deliveredB := bhSanitizeOpt F desc s.deliveredB
    pubC := bhSanitizeOpt F desc s.pubC
    senderExp := s.senderExp.map (· % F.order desc)
    pendingMsg := bhSanitizeOpt F desc s.pendingMsg
    recvKey := bhSanitizeOpt F desc s.recvKey
    delivered := bhSanitizeOpt F desc s.delivered }

/-- Word-level sender finalization matching `bhFinishSender` via `F.isElem`, `F.smul`, `F.add`. -/
@[expose] def bhFinishSenderWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) : BHState :=
  if !s.senderSent then
    match s.senderExp, s.pendingMsg, s.deliveredB with
    | some a, some wM, some wB =>
      if F.isElem (desc, wM) && F.isElem (desc, wB) then
        let wK := F.smul (desc, a, wB)
        let wC := F.add (desc, wM, wK)
        { s with senderExp := none, pendingMsg := none, senderSent := true, pubC := some wC }
      else s
    | _, _, _ => s
  else s

/-- Guarded word-level optional subtraction: returns `some (wordSub desc w₁ w₂)` when both inputs
are present and pass `F.isElem`, and `none` otherwise. -/
@[expose] def bhWordSubOpt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    Option (List Bool) → Option (List Bool) → Option (List Bool)
  | some w₁, some w₂ =>
    if F.isElem (desc, w₁) && F.isElem (desc, w₂) then
      some (F.toPrimeOrderGroupFamily.wordSub desc w₁ w₂)
    else none
  | _, _ => none

/-- Word-level ciphertext delivery matching `bhDeliverC` via `bhWordSubOpt`. -/
@[expose] def bhDeliverCWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (s : BHState) : BHState :=
  if s.delivered.isNone &&
      (decide (s.pubC = some w) || (s.pubC.isNone && decide ((0 : Fin 2) ∈ s.corrupted))) then
    match bhWordSubOpt F desc (some w) s.recvKey with
    | some wM => { s with recvKey := none, delivered := some wM }
    | none => s
  else s

/-! ### Fair-coin sampled protocol `bhOTPChannelSampled` -/

/-- Fair-coin receiver key derivation: draws `b ← F.sampleExp κ desc`, computes
`B = b • g` and `K = b • A` via `F.smul`, and immediately discards `b`. -/
@[expose] noncomputable def bhRecvDeriveSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (wA : List Bool) (s : BHState) : ProbComp BHState := do
  let b ← F.toPrimeOrderGroupFamily.sampleExp κ desc
  let wB := F.smul (desc, b, F.encode desc (F.generator desc))
  let wK := F.smul (desc, b, wA)
  pure { s with pubB := some wB, recvKey := some wK }

/-- Fair-coin sender step mirroring `bhSenderStep` with `F.sampleExp κ desc` and
`bhFinishSenderWord`. -/
@[expose] noncomputable def bhSenderStepSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (x : SmtInput) (s : BHState) :
    ProbComp (Option (List Bool) × BHState) :=
  match x with
  | .send w =>
    if s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w) then do
      let a ← F.toPrimeOrderGroupFamily.sampleExp κ desc
      let wA := F.smul (desc, a, F.encode desc (F.generator desc))
      let s₁ : BHState := { s with pubA := some wA, senderExp := some a, pendingMsg := some w }
      pure (none, bhFinishSenderWord F desc s₁)
    else pure (none, bhFinishSenderWord F desc s)
  | .recv => pure (none, bhFinishSenderWord F desc s)

/-- Fair-coin receiver step mirroring `bhRecvStep` with `bhRecvDeriveSampled`. -/
@[expose] noncomputable def bhRecvStepSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (s : BHState) : ProbComp (Option (List Bool) × BHState) :=
  let s₁ := { s with recvActive := true }
  if s₁.pubB.isNone then
    match s₁.deliveredA with
    | some wA =>
      if F.isElem (desc, wA) then do
        let s₂ ← bhRecvDeriveSampled F κ desc wA s₁
        pure (s₂.delivered, s₂)
      else pure (s₁.delivered, s₁)
    | none => pure (s₁.delivered, s₁)
  else pure (s₁.delivered, s₁)

/-- Fair-coin authenticated `deliverA` step mirroring `bhDeliverA`. -/
@[expose] noncomputable def bhDeliverASampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (w : List Bool) (s : BHState) : ProbComp (BHNetR × BHState) :=
  if s.deliveredA.isNone &&
      (decide (s.pubA = some w) || (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted))) then
    if F.isElem (desc, w) then
      let s₁ := { s with deliveredA := some w }
      if s₁.recvActive && decide ((1 : Fin 2) ∉ s₁.corrupted) && s₁.pubB.isNone then do
        let s₂ ← bhRecvDeriveSampled F κ desc w s₁
        pure (.ack, s₂)
      else pure (.ack, s₁)
    else pure (.ack, s)
  else pure (.ack, s)

/-- Fair-coin network-port handler mirroring `bhNetStep` (reusing `bhDeliverB`). -/
@[expose] noncomputable def bhNetStepSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (q : BHNetQ) (s : BHState) : ProbComp (BHNetR × BHState) :=
  match q with
  | .leakA => pure (.leak s.pubA, s)
  | .deliverA w => bhDeliverASampled F κ desc w s
  | .leakB => pure (.leak s.pubB, s)
  | .deliverB w => pure (.ack, bhDeliverB F desc w s)
  | .leakC => pure (.leak s.pubC, s)
  | .deliverC w => pure (.ack, bhDeliverCWord F desc w s)

/-- Fair-coin, entry-sanitized erasing Beaver–Haber DH-OTP protocol matching `bhOTPChannel` up to
statistical distance `2 / 2 ^ κ`. -/
@[expose] noncomputable def bhOTPChannelSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) : AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView where
  machine κ := {
    State := BHState
    init := pure {}
    handle q := StateT.mk fun s =>
      let s₀ := bhSanitizeState F (d κ) s
      match q with
      | .inl (i, x) => ProbOracleComp.sample <|
          if i = 0 then bhSenderStepSampled F κ (d κ) x s₀ else bhRecvStepSampled F κ (d κ) s₀
      | .inr nq => ProbOracleComp.sample (bhNetStepSampled F κ (d κ) nq s₀) }
  view κ i s := bhViewOf i (bhSanitizeState F (d κ) s)
  onCorrupt κ i s := { bhSanitizeState F (d κ) s with corrupted := insert i s.corrupted }
  memory := .erasing

/-! ### Fair-coin sampled simulator `bhOTPSimSampled` -/

/-- Fair-coin sender-submission synchronization mirroring `bhSimSyncSender`. -/
@[expose] noncomputable def bhSimSyncSenderSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (sm : SmtStatus) (bh : BHState) : ProbOracleComp FsmtNetSpec BHState :=
  if (0 : Fin 2) ∉ bh.corrupted && sm.submitted && bh.pubA.isNone then do
    let a ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ desc)
    let wA := F.smul (desc, a, F.encode desc (F.generator desc))
    pure { bh with pubA := some wA, senderExp := some a }
  else pure bh

/-- Fair-coin receiver-activation synchronization mirroring `bhSimSyncRecv` by sampling the state
projection of `bhRecvStepSampled`. -/
@[expose] noncomputable def bhSimSyncRecvSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (sm : SmtStatus) (bh : BHState) : ProbOracleComp FsmtNetSpec BHState :=
  if (1 : Fin 2) ∉ bh.corrupted && sm.receiverActive then
    ProbOracleComp.sample (Prod.snd <$> bhRecvStepSampled F κ desc bh)
  else pure bh

/-- Fair-coin honest-sender ciphertext simulation or corrupt-receiver completion mirroring
`bhSimSyncDeliver`. -/
@[expose] noncomputable def bhSimSyncDeliverSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (sm : SmtStatus) (st : BHSimState) (bh : BHState) :
    ProbOracleComp FsmtNetSpec BHSimState :=
  if (0 : Fin 2) ∉ bh.corrupted && sm.live && !bh.senderSent then
    if (1 : Fin 2) ∉ bh.corrupted then do
      let z ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ desc)
      let wC := F.smul (desc, z, F.encode desc (F.generator desc))
      pure { st with
        bh := { bh with senderExp := none, pendingMsg := none,
                        senderSent := true, pubC := some wC, recvKey := none }
        lazyRecvKey := true }
    else do
      let _ ← queryNet (.net .deliver)
      let rM ← queryNet (.party 1 .recv)
      let bh' := bhFinishSenderWord F desc
        { bh with pendingMsg := bhSanitizeOpt F desc (fsmtPartyOutOf rM) }
      pure { st with bh := bh' }
  else pure { st with bh := bh }

/-- Fair-coin simulator state synchronization mirroring `bhSimSync`. -/
@[expose] noncomputable def bhSimSyncSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (st : BHSimState) : ProbOracleComp FsmtNetSpec BHSimState := do
  let rSt ← queryNet (.net .status)
  let sm : SmtStatus := match rSt with
    | .net sm => sm
    | _ => { submitted := false, live := false, receiverActive := false }
  let bh₁ ← bhSimSyncSenderSampled F κ desc sm st.bh
  let bh₂ ← bhSimSyncRecvSampled F κ desc sm bh₁
  bhSimSyncDeliverSampled F κ desc sm st bh₂

/-- Word-level simulator handler for `.net (.deliverC w)` mirroring `bhSimDeliverC`. -/
@[expose] def bhSimDeliverCSampled (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (st : BHSimState) :
    ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) :=
  if st.simDelivered then pure (.net .ack, st)
  else if st.lazyRecvKey then
    if st.bh.delivered.isNone && decide (st.bh.pubC = some w) then do
      let _ ← queryNet (.net .deliver)
      pure (.net .ack, { st with lazyRecvKey := false, simDelivered := true })
    else pure (.net .ack, st)
  else
    let bh' := bhDeliverCWord F desc w st.bh
    if st.bh.delivered.isNone && decide ((1 : Fin 2) ∉ st.bh.corrupted) then
      match bh'.delivered with
      | some wM' =>
        if (0 : Fin 2) ∈ st.bh.corrupted then do
          let _ ← queryNet (.party 0 (.send wM'))
          let _ ← queryNet (.net .arm)
          let _ ← queryNet (.party 0 .recv)
          let _ ← queryNet (.net .deliver)
          pure (.net .ack, { st with bh := bh' })
        else do
          let _ ← queryNet (.net .deliver)
          pure (.net .ack, { st with bh := bh' })
      | none => pure (.net .ack, { st with bh := bh' })
    else pure (.net .ack, { st with bh := bh' })

/-- Post-sync fair-coin body of `bhOTPSimSampled` mirroring `bhSimBody`. -/
@[expose] noncomputable def bhSimBodySampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) :=
  match q with
  | .party i x =>
    if i ∈ st.bh.corrupted then do
      let p ← ProbOracleComp.sample <|
        if i = 0 then bhSenderStepSampled F κ desc x st.bh
        else bhRecvStepSampled F κ desc st.bh
      pure (.party p.1, { st with bh := p.2 })
    else pure (.party none, st)
  | .corrupt i =>
    if i ∈ st.bh.corrupted then
      pure (.corrupt (some { current := bhViewOf i st.bh, history := none }), st)
    else do
      let rC ← queryNet (.corrupt i)
      let rev := bhSanitizeOpt F desc (fsmtCorruptMsgOf rC)
      let bh₁ := { st.bh with corrupted := insert i st.bh.corrupted }
      if i = 0 then
        let bh₂ := if !bh₁.senderSent then { bh₁ with pendingMsg := rev } else bh₁
        pure (.corrupt (some { current := bhViewOf 0 bh₂, history := none }), { st with bh := bh₂ })
      else if st.lazyRecvKey then do
        let _ ← queryNet (.net .deliver)
        let rM ← queryNet (.party 1 .recv)
        let rk := bhWordSubOpt F desc bh₁.pubC (fsmtPartyOutOf rM)
        let bh₂ := { bh₁ with recvKey := rk }
        pure (.corrupt (some { current := bhViewOf 1 bh₂, history := none }),
          { st with bh := bh₂, lazyRecvKey := false })
      else if st.simDelivered then
        let bh₂ := { bh₁ with delivered := rev }
        pure (.corrupt (some { current := bhViewOf 1 bh₂, history := none }),
          { st with bh := bh₂, simDelivered := false })
      else
        pure (.corrupt (some { current := bhViewOf 1 bh₁, history := none }), { st with bh := bh₁ })
  | .net nq =>
    match nq with
    | .leakA => pure (.net (.leak st.bh.pubA), st)
    | .leakB => pure (.net (.leak st.bh.pubB), st)
    | .leakC => pure (.net (.leak st.bh.pubC), st)
    | .deliverA w => do
      let p ← ProbOracleComp.sample (bhDeliverASampled F κ desc w st.bh)
      pure (.net p.1, { st with bh := p.2 })
    | .deliverB w =>
      let bh' := bhDeliverB F desc w st.bh
      if st.bh.deliveredB.isNone && bh'.deliveredB.isSome then do
        let _ ← queryNet (.net .arm)
        pure (.net .ack, { st with bh := bh' })
      else pure (.net .ack, { st with bh := bh' })
    | .deliverC w => bhSimDeliverCSampled F desc w st

/-- Fair-coin, entry-sanitized adaptive simulator for `bhOTPChannelSampled` against
`fsmtGroupAdaptive`, matching `bhOTPSim` up to statistical distance `3 / 2 ^ κ` (`2 / 2 ^ κ` when
`C₀ κ ≠ ∅`). -/
@[expose] noncomputable def bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2)) :
    AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) where
  initial := C₀
  machine κ := {
    State := BHSimState
    init := pure { bh := { corrupted := C₀ κ } }
    handle q := StateT.mk fun st => do
      let st₀ : BHSimState := { st with bh := bhSanitizeState F (d κ) st.bh }
      let st₁ ← bhSimSyncSampled F κ (d κ) st₀
      bhSimBodySampled F κ (d κ) q st₁ }

/-! ### Sanitization invariants and word-level equivalence lemmas -/

/-- `bhSanitizeOpt` is idempotent. -/
theorem bhSanitizeOpt_idemp (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (o : Option (List Bool)) :
    bhSanitizeOpt F desc (bhSanitizeOpt F desc o) = bhSanitizeOpt F desc o := by
  cases o with
  | none => rfl
  | some w =>
    dsimp only [bhSanitizeOpt]
    split_ifs with h <;> simp [h]

/-- `bhSanitizeOpt` preserves `some w` when `F.isElem (desc, w)` holds. -/
theorem bhSanitizeOpt_some_of_isElem {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {w : List Bool} (hw : F.isElem (desc, w) = true) :
    bhSanitizeOpt F desc (some w) = some w := by
  simp [bhSanitizeOpt, hw]

/-- `bhSanitizeState` is idempotent. -/
theorem bhSanitizeState_idemp (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (s : BHState) :
    bhSanitizeState F desc (bhSanitizeState F desc s) = bhSanitizeState F desc s := by
  refine BHState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ rfl
  all_goals first
    | exact bhSanitizeOpt_idemp F desc _
    | (dsimp only [bhSanitizeState]
       cases s.senderExp <;> simp)

/-- `bhSanitizeState` preserves the empty-slot state `{ corrupted := C }`. -/
theorem bhSanitizeState_empty (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :
    bhSanitizeState F desc { corrupted := C } = { corrupted := C } := rfl

/-- Fieldwise characterization of `bhSanitizeState F desc s = s`. -/
theorem bhSanitizeState_iff {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} : bhSanitizeState F desc s = s ↔
      bhSanitizeOpt F desc s.pubA = s.pubA ∧ bhSanitizeOpt F desc s.deliveredA = s.deliveredA ∧
      bhSanitizeOpt F desc s.pubB = s.pubB ∧ bhSanitizeOpt F desc s.deliveredB = s.deliveredB ∧
      bhSanitizeOpt F desc s.pubC = s.pubC ∧ s.senderExp.map (· % F.order desc) = s.senderExp ∧
      bhSanitizeOpt F desc s.pendingMsg = s.pendingMsg ∧
      bhSanitizeOpt F desc s.recvKey = s.recvKey ∧
      bhSanitizeOpt F desc s.delivered = s.delivered :=
  ⟨fun h => ⟨congrArg BHState.pubA h, congrArg BHState.deliveredA h, congrArg BHState.pubB h,
      congrArg BHState.deliveredB h, congrArg BHState.pubC h, congrArg BHState.senderExp h,
      congrArg BHState.pendingMsg h, congrArg BHState.recvKey h, congrArg BHState.delivered h⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      BHState.ext h1 h2 h3 h4 h5 h6 h7 rfl rfl h8 h9 rfl⟩

private theorem isElem_smul_gen (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (a : ℕ) :
    F.isElem (desc, F.smul (desc, a, F.encode desc (F.generator desc))) = true :=
  F.isElem_smul_of_isElem a (F.isElem_encode desc _)

/-- A word that decodes to `some x` passes `F.isElem`. -/
theorem isElem_of_decode_eq_some {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {w : List Bool} {x : F.Carrier desc} (h : F.decode desc w = some x) :
    F.isElem (desc, w) = true := by
  simp [DecodablePrimeOrderGroupFamily.isElem, h]

/-- A word that decodes to `none` fails `F.isElem`. -/
theorem isElem_of_decode_eq_none {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {w : List Bool} (h : F.decode desc w = none) :
    F.isElem (desc, w) = false := by
  simp [DecodablePrimeOrderGroupFamily.isElem, h]

/-- `bhWordSubOpt` matches decoded group subtraction via `F.decode`. -/
theorem bhWordSubOpt_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (o₁ o₂ : Option (List Bool)) :
    bhWordSubOpt F desc o₁ o₂ =
      match o₁.bind (F.decode desc), o₂.bind (F.decode desc) with
      | some x₁, some x₂ => some (F.encode desc (x₁ - x₂))
      | _, _ => none := by
  cases o₁ with
  | none => rfl
  | some w₁ =>
    cases o₂ with
    | none => simp [bhWordSubOpt]
    | some w₂ =>
      simp only [bhWordSubOpt, Option.bind_some]
      cases h₁ : F.decode desc w₁ with
      | none => simp [isElem_of_decode_eq_none h₁]
      | some x₁ =>
        cases h₂ : F.decode desc w₂ with
        | none => simp [isElem_of_decode_eq_none h₂]
        | some x₂ =>
          rw [F.encode_eq_of_decode_eq_some h₁, F.encode_eq_of_decode_eq_some h₂]
          simp [F.isElem_encode, PrimeOrderGroupFamily.wordSub_encode]

/-- `bhWordSubOpt` always returns a sanitized optional group word. -/
theorem bhWordSubOpt_san (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (o₁ o₂ : Option (List Bool)) :
    bhSanitizeOpt F desc (bhWordSubOpt F desc o₁ o₂) = bhWordSubOpt F desc o₁ o₂ := by
  rw [bhWordSubOpt_eq]
  cases o₁.bind (F.decode desc) <;> cases o₂.bind (F.decode desc) <;>
    simp [bhSanitizeOpt]

/-- `bhFinishSenderWord` agrees pointwise with `bhFinishSender`. -/
theorem bhFinishSenderWord_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) : bhFinishSenderWord F desc s = bhFinishSender F desc s := by
  dsimp only [bhFinishSenderWord, bhFinishSender]
  cases s.senderSent <;> cases s.senderExp <;> cases s.pendingMsg <;>
    cases s.deliveredB <;> try rfl
  rename_i a wM wB
  simp only [Bool.not_false, ↓reduceIte]
  cases hM : F.decode desc wM with
  | none => simp [isElem_of_decode_eq_none hM]
  | some m =>
    cases hB : F.decode desc wB with
    | none => simp [isElem_of_decode_eq_none hB]
    | some b =>
      rw [F.encode_eq_of_decode_eq_some hM, F.encode_eq_of_decode_eq_some hB]
      simp [F.isElem_encode, F.smul_encode, F.add_encode]

/-- `bhDeliverCWord` agrees pointwise with `bhDeliverC`. -/
theorem bhDeliverCWord_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (s : BHState) : bhDeliverCWord F desc w s = bhDeliverC F desc w s := by
  dsimp only [bhDeliverCWord, bhDeliverC]
  split_ifs
  · rw [bhWordSubOpt_eq, Option.bind_some]
    cases F.decode desc w <;> cases s.recvKey.bind (F.decode desc) <;> rfl
  · rfl

/-- Constructor form for `bhSanitizeState F desc s = s`. -/
theorem bhSanitizeState_with {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {pA dA pB dB pC pm rk del : Option (List Bool)} {se : Option ℕ}
    {ss ra : Bool} {cor : Finset (Fin 2)}
    (hpA : bhSanitizeOpt F desc pA = pA) (hdA : bhSanitizeOpt F desc dA = dA)
    (hpB : bhSanitizeOpt F desc pB = pB) (hdB : bhSanitizeOpt F desc dB = dB)
    (hpC : bhSanitizeOpt F desc pC = pC) (hse : se.map (· % F.order desc) = se)
    (hpm : bhSanitizeOpt F desc pm = pm) (hrk : bhSanitizeOpt F desc rk = rk)
    (hdel : bhSanitizeOpt F desc del = del) :
    bhSanitizeState F desc ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩ =
      ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩ :=
  BHState.ext hpA hdA hpB hdB hpC hse hpm rfl rfl hrk hdel rfl

/-- Updating `recvActive` and `corrupted` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_withFlags {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) (ra : Bool) (C : Finset (Fin 2)) :
    bhSanitizeState F desc { s with recvActive := ra, corrupted := C } =
      { s with recvActive := ra, corrupted := C } := by
  simpa only [bhSanitizeState_iff] using hs

/-- Setting `deliveredA := some w` for a valid element `w` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_setDeliveredA {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) {w : List Bool}
    (hw : F.isElem (desc, w) = true) :
    bhSanitizeState F desc { s with deliveredA := some w } = { s with deliveredA := some w } := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with h1 (bhSanitizeOpt_some_of_isElem hw) h3 h4 h5 h6 h7 h8 h9

/-- Setting `pendingMsg := pm` for a sanitized `pm` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_setPendingMsg {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) {pm : Option (List Bool)}
    (hpm : bhSanitizeOpt F desc pm = pm) :
    bhSanitizeState F desc { s with pendingMsg := pm } = { s with pendingMsg := pm } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with h1 h2 h3 h4 h5 h6 hpm h8 h9

/-- Publishing a sanitized lazy ciphertext `some wC` while erasing `senderExp`, `pendingMsg`, and
`recvKey` and setting `senderSent := true` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_setLazyPubC {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) {wC : List Bool}
    (hwC : bhSanitizeOpt F desc (some wC) = some wC) :
    bhSanitizeState F desc { s with
        senderExp := none, pendingMsg := none, senderSent := true, pubC := some wC,
        recvKey := none } =
      { s with
        senderExp := none, pendingMsg := none, senderSent := true, pubC := some wC,
        recvKey := none } := by
  obtain ⟨h1, h2, h3, h4, _, _, _, _, h9⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with h1 h2 h3 h4 hwC rfl rfl rfl h9

/-- Recording `(a • g, a, w)` for `a < F.order desc` and sanitized `w` preserves
`bhSanitizeState`. -/
theorem bhSanitizeState_senderInit {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) {a : ℕ} (ha : a < F.order desc)
    {w : Option (List Bool)} (hw : bhSanitizeOpt F desc w = w) :
    bhSanitizeState F desc { s with
      pubA := some (F.smul (desc, a, F.encode desc (F.generator desc)))
      senderExp := some a, pendingMsg := w } =
      { s with
        pubA := some (F.smul (desc, a, F.encode desc (F.generator desc)))
        senderExp := some a, pendingMsg := w } := by
  obtain ⟨_, h2, h3, h4, h5, _, _, h8, h9⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with (bhSanitizeOpt_some_of_isElem (isElem_smul_gen F desc a))
    h2 h3 h4 h5 (by simp [Nat.mod_eq_of_lt ha]) hw h8 h9

/-- Recording `(b • g, b • wA)` for valid `wA` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_recvDerive {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) {wA : List Bool}
    (hwA : F.isElem (desc, wA) = true) (b : ℕ) :
    bhSanitizeState F desc { s with
      pubB := some (F.smul (desc, b, F.encode desc (F.generator desc)))
      recvKey := some (F.smul (desc, b, wA)) } =
      { s with
        pubB := some (F.smul (desc, b, F.encode desc (F.generator desc)))
        recvKey := some (F.smul (desc, b, wA)) } := by
  obtain ⟨h1, h2, _, h4, h5, h6, h7, _, h9⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with h1 h2 (bhSanitizeOpt_some_of_isElem (isElem_smul_gen F desc b))
    h4 h5 h6 h7 (bhSanitizeOpt_some_of_isElem (F.isElem_smul_of_isElem b hwA)) h9

/-- `bhFinishSenderWord` preserves sanitized states. -/
theorem bhSanitizeState_bhFinishSenderWord {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {s : BHState} (hs : bhSanitizeState F desc s = s) :
    bhSanitizeState F desc (bhFinishSenderWord F desc s) = bhFinishSenderWord F desc s := by
  obtain ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ := bhSanitizeState_iff.mp hs
  rcases s with ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩
  rw [bhFinishSenderWord_eq]
  dsimp only [bhFinishSender]
  split_ifs <;> try exact hs
  rcases se with _ | a <;> rcases pm with _ | wM <;> rcases dB with _ | wB <;> try exact hs
  dsimp only
  cases F.decode desc wM <;> cases F.decode desc wB <;> try exact hs
  exact bhSanitizeState_with h1 h2 h3 h4
    (bhSanitizeOpt_some_of_isElem (F.isElem_encode _ _)) rfl rfl h8 h9

/-- `bhDeliverB` preserves sanitized states. -/
theorem bhSanitizeState_bhDeliverB {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    (w : List Bool) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    bhSanitizeState F desc (bhDeliverB F desc w s) = bhDeliverB F desc w s := by
  dsimp only [bhDeliverB]
  split_ifs with h
  · have hw := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ := bhSanitizeState_iff.mp hs
    exact bhSanitizeState_with h1 h2 h3 (bhSanitizeOpt_some_of_isElem hw) h5 h6 h7 h8 h9
  · exact hs

/-- `bhDeliverCWord` preserves sanitized states. -/
theorem bhSanitizeState_bhDeliverCWord {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    (w : List Bool) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    bhSanitizeState F desc (bhDeliverCWord F desc w s) = bhDeliverCWord F desc w s := by
  rw [bhDeliverCWord_eq]
  dsimp only [bhDeliverC]
  split_ifs <;> try exact hs
  cases s.recvKey.bind (F.decode desc) <;> cases F.decode desc w <;> try exact hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := bhSanitizeState_iff.mp hs
  exact bhSanitizeState_with h1 h2 h3 h4 h5 h6 h7 rfl
    (bhSanitizeOpt_some_of_isElem (F.isElem_encode _ _))

/-- Applying `bhOTPChannelSampled`'s initial corruptions yields `{ corrupted := C₀ }`, reusing
`applyInitialCorruptions_bhOTPChannel` since `onCorrupt` matches `bhOTPChannel` on empty-slot
states. -/
theorem applyInitialCorruptions_bhOTPChannelSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) :
    (bhOTPChannelSampled F d).applyInitialCorruptions κ C₀ {} = { corrupted := C₀ } := by
  have hfold (l : List (Fin 2)) (C : Finset (Fin 2)) :
      l.foldl (fun acc i => if i ∈ C₀ then (bhOTPChannelSampled F d).onCorrupt κ i acc else acc)
        { corrupted := C } =
      l.foldl (fun acc i => if i ∈ C₀ then (bhOTPChannel F d).onCorrupt κ i acc else acc)
        { corrupted := C } := by
    induction l generalizing C with
    | nil => rfl
    | cons i _ ih =>
      by_cases hi : i ∈ C₀ <;>
        simpa only [List.foldl_cons, hi, ↓reduceIte, bhOTPChannelSampled, bhOTPChannel,
          bhSanitizeState_empty] using ih (if i ∈ C₀ then insert i C else C)
  exact (hfold (List.finRange 2) ∅).trans (applyInitialCorruptions_bhOTPChannel F d κ C₀)

/-- Every state in the support of `bhSenderStepSampled` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_bhSenderStepSampled {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {x : SmtInput} {s : BHState} (hs : bhSanitizeState F desc s = s)
    {p : Option (List Bool) × BHState}
    (hp : p ∈ (bhSenderStepSampled F κ desc x s).eval.support) :
    bhSanitizeState F desc p.2 = p.2 := by
  cases x with
  | recv =>
    supp_cases hp [bhSenderStepSampled]
    exact bhSanitizeState_bhFinishSenderWord hs
  | send w =>
    dsimp only [bhSenderStepSampled] at hp
    split_ifs at hp with h
    · supp_cases hp with ⟨a, ha, rfl⟩
      have hw := (Bool.and_eq_true _ _ |>.mp h).2
      exact bhSanitizeState_bhFinishSenderWord (bhSanitizeState_senderInit hs
        (F.lt_order_of_mem_support_sampleExp ha) (bhSanitizeOpt_some_of_isElem hw))
    · supp_cases hp
      exact bhSanitizeState_bhFinishSenderWord hs

/-- Every state in the support of `bhRecvDeriveSampled` preserves `bhSanitizeState` when `wA` is a
valid group element. -/
theorem bhSanitizeState_bhRecvDeriveSampled {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {wA : List Bool} {s s' : BHState} (hs : bhSanitizeState F desc s = s)
    (hwA : F.isElem (desc, wA) = true)
    (hp : s' ∈ (bhRecvDeriveSampled F κ desc wA s).eval.support) :
    bhSanitizeState F desc s' = s' := by
  supp_cases hp [bhRecvDeriveSampled] with ⟨b, -, rfl⟩
  exact bhSanitizeState_recvDerive hs hwA b

/-- Every state in the support of `bhRecvStepSampled` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_bhRecvStepSampled {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {s : BHState} (hs : bhSanitizeState F desc s = s)
    {p : Option (List Bool) × BHState}
    (hp : p ∈ (bhRecvStepSampled F κ desc s).eval.support) :
    bhSanitizeState F desc p.2 = p.2 := by
  have hs₁ := bhSanitizeState_withFlags hs true s.corrupted
  rcases s with ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩
  dsimp only [bhRecvStepSampled] at hp
  by_cases hB : pB.isNone = true
  · simp only [hB, ↓reduceIte] at hp
    cases dA with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
      exact hp ▸ hs₁
    | some wA =>
      by_cases hwA : F.isElem (desc, wA) = true
      · simp only [hwA, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
        obtain ⟨s₂, hs₂, rfl⟩ := hp
        exact bhSanitizeState_bhRecvDeriveSampled hs₁ hwA hs₂
      · simp only [hwA, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hp
        exact hp ▸ hs₁
  · simp only [hB, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hp
    exact hp ▸ hs₁

/-- Every state in the support of `bhDeliverASampled` preserves `bhSanitizeState`. -/
theorem bhSanitizeState_bhDeliverASampled {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {desc : F.Desc} {w : List Bool} {s : BHState} (hs : bhSanitizeState F desc s = s)
    {p : BHNetR × BHState} (hp : p ∈ (bhDeliverASampled F κ desc w s).eval.support) :
    bhSanitizeState F desc p.2 = p.2 := by
  dsimp only [bhDeliverASampled] at hp
  split_ifs at hp with _ hw _
  · supp_cases hp with ⟨s₂, hs₂, rfl⟩
    exact bhSanitizeState_bhRecvDeriveSampled (bhSanitizeState_setDeliveredA hs hw) hw hs₂
  · supp_cases hp
    exact bhSanitizeState_setDeliveredA hs hw
  · supp_cases hp
    exact hs
  · supp_cases hp
    exact hs

end Cslib.Crypto.Protocols.UC
