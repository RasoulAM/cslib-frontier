/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Broadcast Keys and Transcript Views for `authGMWHybridWordOfBC`

Polynomial-time certificates for the pure functions of `AuthGMWWordOfBC.Keys` and
`AuthGMWWordOfBC.Hybrid`: the session-index cap `authGMWBCCap`, broadcast-key constructors,
eliminators, session identifiers, and validity checks, local `AuthGMWWordState.PubState` view
operations, and scheduling-query projections (#1212).

Following `AuthGMWWordState.StateCodec` (whose `AuthGMWWordState.computable_authGMWPairCap`,
`AuthGMWWordState.computable_ps_mask`, `AuthGMWWordState.computable_ps_share`, and
`AuthGMWWordState.computable_syncKey_valid` are reused directly), the security parameter `κ` is
encoded in unary (`encUnary`) and wire capacities `c` in binary (`encNat`). Payload-bit reading and
slot-`0` broadcast-input framing are reused directly from Functionality.Broadcast.MultiAgreedBit
(`computable_multiBCReadBit`, `computable_multiBCInput`) without duplication. All public names
carry an `"authGMW"` prefix.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_authGMWBCCap`: `authGMWBCCap n cap` is polynomial-time
  computable from unary `κ` to binary `encNat` whenever `cap` is.
* `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_elim`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_syncChallenge`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_syncResponse`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_openReady`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_sender`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_bcSid`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWBCKey_valid`: broadcast-key operations.
* `Cslib.Crypto.Protocols.UC.computable_authGMWView_get`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWView_ready`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWView_record`: local transcript-view operations.
* `Cslib.Crypto.Protocols.UC.computable_authGMWNetQ_actor?`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWNetQ_bcKey`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWNetQ_syncChallenge`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWNetQ_syncRespond`,
  `Cslib.Crypto.Protocols.UC.computable_authGMWNetQ_startOpen`: scheduling-query projections and
  broadcasting-query constructors.
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_of_authGMWBCNetQ_snd`,
  `Cslib.Crypto.Protocols.UC.isOraclePPTOn_of_authGMWBCKey_snd`: oracle-PPT case splits.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState

/-- `authGMWBCCap n cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_authGMWBCCap (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (authGMWBCCap n cap) encUnary encNat := by
  have hp := computable_authGMWPairCap hcap
  have hmul : ComputableInPolyTime (fun c : ℕ => 3 * (c * n)) encNat encNat := by realize_ppt
  exact hmul.comp hp

variable {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}

/-! ### Broadcast keys -/

/-- Polynomial-time case analysis on a computed `AuthGMWBCKey n`. -/
theorem computable_authGMWBCKey_elim {δ : Type} {ed : δ ↪ List Bool}
    {key : γ → AuthGMWBCKey n} {f : γ → AuthGMWBCKey n → δ}
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n))
    (hch : ComputableInPolyTime (fun p : γ × AuthGMWSyncKey n => f p.1 (.syncChallenge p.2))
      (encProd enc (encAuthGMWSyncKey n)) ed)
    (hresp : ComputableInPolyTime (fun p : γ × AuthGMWSyncKey n => f p.1 (.syncResponse p.2))
      (encProd enc (encAuthGMWSyncKey n)) ed)
    (hopen : ComputableInPolyTime
      (fun p : γ × (Fin n × ℕ × Fin n) => f p.1 (.openReady p.2.1 p.2.2.1 p.2.2.2))
      (encProd enc (encAuthGMWOpenReady n)) ed) :
    ComputableInPolyTime (fun x => f x (key x)) enc ed := by
  have hto : ComputableInPolyTime (fun x => authGMWBCKeyEquiv n (key x)) enc
      (encAuthGMWBCKeyPayload n) := hkey.of_enc_eq fun _ => rfl
  have htail := ComputableInPolyTime.sumElimSnd
    (left := fun x sk => f x (.syncResponse sk))
    (right := fun x (t : Fin n × ℕ × Fin n) => f x (.openReady t.1 t.2.1 t.2.2)) hresp hopen
  refine (ComputableInPolyTime.sumElimWithInput
    (left := fun x sk => f x (.syncChallenge sk))
    (right := fun x (r : AuthGMWSyncKey n ⊕ (Fin n × ℕ × Fin n)) =>
      r.elim (fun sk => f x (.syncResponse sk)) fun t => f x (.openReady t.1 t.2.1 t.2.2))
    hto hch htail).of_enc_eq fun x => ?_
  cases key x <;> rfl

/-- `AuthGMWBCKey.syncChallenge` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWBCKey_syncChallenge {sk : γ → AuthGMWSyncKey n}
    (h : ComputableInPolyTime sk enc (encAuthGMWSyncKey n)) :
    ComputableInPolyTime (fun x => AuthGMWBCKey.syncChallenge (sk x)) enc (encAuthGMWBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (sk x) : AuthGMWBCKeyPayload n)) enc
    (encAuthGMWBCKeyPayload n)).of_enc_eq fun _ => rfl

/-- `AuthGMWBCKey.syncResponse` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWBCKey_syncResponse {sk : γ → AuthGMWSyncKey n}
    (h : ComputableInPolyTime sk enc (encAuthGMWSyncKey n)) :
    ComputableInPolyTime (fun x => AuthGMWBCKey.syncResponse (sk x)) enc (encAuthGMWBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (sk x)) : AuthGMWBCKeyPayload n)) enc
    (encAuthGMWBCKeyPayload n)).of_enc_eq fun _ => rfl

/-- `AuthGMWBCKey.openReady` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWBCKey_openReady {i r : γ → Fin n} {w : γ → ℕ}
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w enc encNat)
    (hr : ComputableInPolyTime r enc (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun x => AuthGMWBCKey.openReady (i x) (w x) (r x)) enc
      (encAuthGMWBCKey n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (i x, w x, r x)) : AuthGMWBCKeyPayload n)) enc
    (encAuthGMWBCKeyPayload n)).of_enc_eq fun _ => rfl

section Keys

variable {key : γ → AuthGMWBCKey n} (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n))

include hkey

/-- The broadcaster of an `AuthGMWBCKey n` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWBCKey_sender :
    ComputableInPolyTime (fun x => (key x).sender) enc (encFinEnum (Fin n)) :=
  computable_authGMWBCKey_elim (f := fun _ k => k.sender) hkey
    (by realize_ppt [AuthGMWBCKey.sender]) (by realize_ppt [AuthGMWBCKey.sender])
    (by realize_ppt [AuthGMWBCKey.sender])

private theorem computable_authGMWBCKey_peer :
    ComputableInPolyTime (fun x => (key x).peer) enc (encFinEnum (Fin n)) :=
  computable_authGMWBCKey_elim (f := fun _ k => k.peer) hkey
    (by realize_ppt [AuthGMWBCKey.peer]) (by realize_ppt [AuthGMWBCKey.peer])
    (by realize_ppt [AuthGMWBCKey.peer])

private theorem computable_authGMWBCKey_phase :
    ComputableInPolyTime (fun x => (key x).phase) enc encNat :=
  computable_authGMWBCKey_elim (f := fun _ k => k.phase) hkey
    (.const 0) (.const 1) (.const 2)

end Keys

private theorem computable_authGMWBCKey_slot {κ : γ → ℕ} {key : γ → AuthGMWBCKey n}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => mpGMWPairSlot (κ x) (key x).wire (key x).pairSlot)
      enc encNat :=
  computable_authGMWBCKey_elim (f := fun x k => mpGMWPairSlot (κ x) k.wire k.pairSlot) hkey
    (by realize_ppt [AuthGMWBCKey.wire, AuthGMWBCKey.pairSlot])
    (by realize_ppt [AuthGMWBCKey.wire, AuthGMWBCKey.pairSlot])
    (by realize_ppt [AuthGMWBCKey.wire, AuthGMWBCKey.pairSlot])

/-- The `fMultiBCWord` session of an `AuthGMWBCKey n` is computable in polynomial time from unary
`κ`. -/
@[fun_prop]
theorem computable_authGMWBCKey_bcSid {κ : γ → ℕ} {key : γ → AuthGMWBCKey n}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (key x).bcSid (κ x)) enc (encMultiBCSid n) := by
  have hph := computable_authGMWBCKey_phase hkey
  have hpr := computable_authGMWBCKey_peer hkey
  have hsd := computable_authGMWBCKey_sender hkey
  have hsl := computable_authGMWBCKey_slot hκ hkey
  have hpv : ComputableInPolyTime (fun x => (key x).peer.val) enc encNat := by realize_ppt
  have hidx : ComputableInPolyTime (fun x => (key x).index (κ x)) enc encNat := by
    dsimp only [AuthGMWBCKey.index]
    realize_ppt
  exact (hidx.prod hsd).of_enc_eq fun _ => rfl

/-- Validity of an `AuthGMWBCKey n` is decidable in polynomial time for unary `κ` and binary `c`. -/
@[fun_prop]
theorem computable_authGMWBCKey_valid {κ c : γ → ℕ} {key : γ → AuthGMWBCKey n}
    (hκ : ComputableInPolyTime κ enc encUnary) (hc : ComputableInPolyTime c enc encNat)
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (key x).valid (κ x) (c x)) enc encBool :=
  computable_authGMWBCKey_elim (f := fun x k => k.valid (κ x) (c x)) hkey
    (by realize_ppt [AuthGMWBCKey.valid]) (by realize_ppt [AuthGMWBCKey.valid])
    (by realize_ppt [AuthGMWBCKey.valid])

private theorem computable_authGMWBCKey_admits {b : γ → Bool} {key : γ → AuthGMWBCKey n}
    (hb : ComputableInPolyTime b enc encBool)
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (key x).admits (b x)) enc encBool :=
  computable_authGMWBCKey_elim (f := fun x k => k.admits (b x)) hkey
    (.const true) (.const true) (by realize_ppt [AuthGMWBCKey.admits])

/-! ### Local transcript views -/

section Views

variable {pub : γ → PubState n} (hpub : ComputableInPolyTime pub enc (encPubState n))

include hpub

/-- Reading a local `AuthGMWWordState.PubState` view is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWView_get {key : γ → AuthGMWBCKey n}
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (pub x).get (key x)) enc (encSilentOption encBool) :=
  computable_authGMWBCKey_elim (f := fun x k => (pub x).get k) hkey
    (by realize_ppt [PubState.get]) (by realize_ppt [PubState.get])
    (by realize_ppt [PubState.get])

/-- The causal-ordering check on a local `AuthGMWWordState.PubState` view is computable in
polynomial time. -/
@[fun_prop]
theorem computable_authGMWView_ready {key : γ → AuthGMWBCKey n}
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n)) :
    ComputableInPolyTime (fun x => (pub x).ready (key x)) enc encBool :=
  computable_authGMWBCKey_elim (f := fun x k => (pub x).ready k) hkey
    (.const true) (by realize_ppt [PubState.ready]) (.const true)

/-- Recording a message in a local `AuthGMWWordState.PubState` view is computable in polynomial
time for unary `κ` and binary `c`. -/
@[fun_prop]
theorem computable_authGMWView_record {κ c : γ → ℕ} {key : γ → AuthGMWBCKey n} {b : γ → Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hc : ComputableInPolyTime c enc encNat)
    (hkey : ComputableInPolyTime key enc (encAuthGMWBCKey n))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => (pub x).record (κ x) (c x) (key x) (b x)) enc
      (encPubState n) := by
  have hins : ComputableInPolyTime (fun x => (pub x).insert (key x) (b x)) enc (encPubState n) :=
    computable_authGMWBCKey_elim (f := fun x k => (pub x).insert k (b x)) hkey
      (by realize_ppt [PubState.insert]) (by realize_ppt [PubState.insert])
      (by realize_ppt [PubState.insert])
  have hadm := computable_authGMWBCKey_admits hb hkey
  have hget := computable_authGMWView_get hpub hkey
  have hready := computable_authGMWView_ready hpub hkey
  have hvalid := computable_authGMWBCKey_valid hκ hc hkey
  dsimp only [PubState.record]
  realize_ppt

end Views

/-! ### Scheduling queries -/

/-- The optional acting party of an `AuthGMWNetQ n` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWNetQ_actor? {q : γ → AuthGMWNetQ n}
    (hq : ComputableInPolyTime q enc (encAuthGMWNetQ n)) :
    ComputableInPolyTime (fun x => (q x).actor?) enc (encSilentOption (encFinEnum (Fin n))) := by
  have hwire : ComputableInPolyTime
      (Sum.elim (fun i => some i) <| Sum.elim (fun p => some p.1) <|
        Sum.elim (fun p => some p.1) fun p => some p.1)
      (encAuthGMWNetQWirePayload n) (encSilentOption (encFinEnum (Fin n))) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hsac : ComputableInPolyTime (fun p : AuthGMWNetQSacPayload n => some p.2.1)
      (encAuthGMWNetQSacPayload n) (encSilentOption (encFinEnum (Fin n))) := by realize_ppt
  have hsync : ComputableInPolyTime
      (Sum.elim (fun sk => some sk.sender) <| Sum.elim (fun p => some p.1.verifier) <|
        Sum.elim (fun p => some p.1.sender) fun sk => some sk.verifier)
      (encAuthGMWNetQSyncPayload n) (encSilentOption (encFinEnum (Fin n))) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have htail : ComputableInPolyTime
      (Sum.elim (fun _ => none) <| Sum.elim (fun p => some p.1) <|
        Sum.elim (fun p => some p.1) <| Sum.elim (fun p => some p.2) fun _ => none)
      (encAuthGMWNetQTailPayload n) (encSilentOption (encFinEnum (Fin n))) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    exact .const none
  have hpay := hwire.sumElim (hsac.sumElim (hsync.sumElim htail))
  have hto : ComputableInPolyTime (fun x => authGMWNetQEquiv n (q x)) enc
      (encAuthGMWNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases q x <;> rfl

/-- The optional broadcast key of an `AuthGMWNetQ n` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWNetQ_bcKey {q : γ → AuthGMWNetQ n}
    (hq : ComputableInPolyTime q enc (encAuthGMWNetQ n)) :
    ComputableInPolyTime (fun x => (q x).bcKey) enc (encSilentOption (encAuthGMWBCKey n)) := by
  have hsync : ComputableInPolyTime
      (Sum.elim (fun _ => none) <|
        Sum.elim (fun p => some (AuthGMWBCKey.syncChallenge p.1)) <|
        Sum.elim (fun p => some (AuthGMWBCKey.syncResponse p.1)) fun _ => none)
      (encAuthGMWNetQSyncPayload n) (encSilentOption (encAuthGMWBCKey n)) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    exact .const none
  have htail : ComputableInPolyTime
      (Sum.elim (fun _ => none) <|
        Sum.elim (fun p => some (AuthGMWBCKey.openReady p.1 p.2.1 p.2.2)) fun _ => none)
      (encAuthGMWNetQTailPayload n) (encSilentOption (encAuthGMWBCKey n)) :=
    (ComputableInPolyTime.const none).sumElim
      ((by realize_ppt : ComputableInPolyTime
        (fun p : Fin n × ℕ × Fin n => some (AuthGMWBCKey.openReady p.1 p.2.1 p.2.2))
        (encAuthGMWOpenReady n) (encSilentOption (encAuthGMWBCKey n))).sumElim (.const none))
  have hpay : ComputableInPolyTime _ (encAuthGMWNetQPayload n)
      (encSilentOption (encAuthGMWBCKey n)) :=
    (ComputableInPolyTime.const none).sumElim
      ((ComputableInPolyTime.const none).sumElim (hsync.sumElim htail))
  have hto : ComputableInPolyTime (fun x => authGMWNetQEquiv n (q x)) enc
      (encAuthGMWNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases q x <;> rfl

/-- Case analysis on an `AuthGMWBCNetQ n` as the second input of an oracle-PPT program. -/
theorem isOraclePPTOn_of_authGMWBCNetQ_snd {Op δ : Type} [DecidableEq Op] {ed : δ ↪ List Bool}
    {f : γ × AuthGMWBCNetQ n → FunctionOracleComp Op δ}
    (hstep : IsOraclePPTOn (encProd enc (encAuthGMWNetQ n)) ed fun p => f (p.1, .step p.2))
    (hrecv : IsOraclePPTOn (encProd enc (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))) ed
      fun p => f (p.1, .recv p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd enc (encAuthGMWBCNetQ n)) ed f :=
  .transport_snd (authGMWBCNetQEquiv n) (.of_eq fun _ => rfl) (.of_sum_snd hstep hrecv)

/-- Case analysis on an `AuthGMWBCKey n` as the second input of an oracle-PPT program. -/
theorem isOraclePPTOn_of_authGMWBCKey_snd {Op δ : Type} [DecidableEq Op] {ed : δ ↪ List Bool}
    {f : γ × AuthGMWBCKey n → FunctionOracleComp Op δ}
    (hch : IsOraclePPTOn (encProd enc (encAuthGMWSyncKey n)) ed
      fun p => f (p.1, .syncChallenge p.2))
    (hresp : IsOraclePPTOn (encProd enc (encAuthGMWSyncKey n)) ed
      fun p => f (p.1, .syncResponse p.2))
    (hopen : IsOraclePPTOn (encProd enc (encAuthGMWOpenReady n)) ed
      fun p => f (p.1, .openReady p.2.1 p.2.2.1 p.2.2.2)) :
    IsOraclePPTOn (encProd enc (encAuthGMWBCKey n)) ed f :=
  .transport_snd (authGMWBCKeyEquiv n) (.of_eq fun _ => rfl) (.of_sum_snd hch
    (.of_sum_snd (f := fun x : γ × (AuthGMWSyncKey n ⊕ (Fin n × ℕ × Fin n)) =>
      f (x.1, (authGMWBCKeyEquiv n).symm (.inr x.2))) hresp hopen))

/-- `AuthGMWNetQ.syncChallenge` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWNetQ_syncChallenge {sk : γ → AuthGMWSyncKey n} {b : γ → Bool}
    (hsk : ComputableInPolyTime sk enc (encAuthGMWSyncKey n))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => AuthGMWNetQ.syncChallenge (sk x) (b x)) enc
      (encAuthGMWNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inl (.inr (.inl (sk x, b x))))) : AuthGMWNetQPayload n)) enc
    (encAuthGMWNetQPayload n)).of_enc_eq fun _ => rfl

/-- `AuthGMWNetQ.syncRespond` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWNetQ_syncRespond {sk : γ → AuthGMWSyncKey n} {b : γ → Bool}
    (hsk : ComputableInPolyTime sk enc (encAuthGMWSyncKey n))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => AuthGMWNetQ.syncRespond (sk x) (b x)) enc
      (encAuthGMWNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inl (.inr (.inr (.inl (sk x, b x)))))) : AuthGMWNetQPayload n)) enc
    (encAuthGMWNetQPayload n)).of_enc_eq fun _ => rfl

/-- `AuthGMWNetQ.startOpen` is computable in polynomial time. -/
@[fun_prop]
theorem computable_authGMWNetQ_startOpen {i r : γ → Fin n} {w : γ → ℕ}
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w enc encNat)
    (hr : ComputableInPolyTime r enc (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun x => AuthGMWNetQ.startOpen (i x) (w x) (r x)) enc
      (encAuthGMWNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inr (.inr (.inl (i x, w x, r x))))) : AuthGMWNetQPayload n)) enc
    (encAuthGMWNetQPayload n)).of_enc_eq fun _ => rfl

end Cslib.Crypto.Protocols.UC

end
