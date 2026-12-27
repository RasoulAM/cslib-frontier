/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Broadcast Keys and Transcript Views

Polynomial-time certificates for the pure functions of `MultiHComWordOfBC.Keys` and
`MultiHComWordOfBC.Hybrid`: session indices of broadcast keys, the session cap of the `fMultiBCWord`
slot, and reading and extending a party's transcript view (#1212). They serve the strict-PPT
certificates of the protocol and of machines that simulate its broadcasts. The security parameter is
encoded in binary (`encNat`) unless stated otherwise; round indices are bounded by `κ + 1`, so
enumerating them needs it in unary.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_multiHComBCCap`: the session cap is polynomial-time
  computable from unary `κ` whenever `cap` is.
* `Cslib.Crypto.Protocols.UC.computable_multiHComBCKey_elim`: case analysis on broadcast keys.
* `Cslib.Crypto.Protocols.UC.computable_bcSid`, `Cslib.Crypto.Protocols.UC.computable_view_get`,
  `Cslib.Crypto.Protocols.UC.computable_view_ready`,
  `Cslib.Crypto.Protocols.UC.computable_view_record`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComBCReadBit`: session keys and view operations.
* `Cslib.Crypto.Protocols.UC.computable_multiHComNetQ_actor`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComNetQ_bcKey`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComNetQ_deliverTarget?`: projections of scheduling
  queries.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability MultiHComProtocolWord

/-- `multiHComBCCap n cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_multiHComBCCap (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (multiHComBCCap n cap) encUnary encNat := by
  have hp := computable_multiHComPairCap n hcap
  have hmul : ComputableInPolyTime (fun c : ℕ => 4 * (c * n)) encNat encNat := by realize_ppt
  exact hmul.comp hp

variable {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}

/-! ### Broadcast keys -/

/-- Polynomial-time case analysis on a computed broadcast key. -/
theorem computable_multiHComBCKey_elim {δ : Type} {ed : δ ↪ List Bool}
    {key : γ → MultiHComBCKey n} {f : γ → MultiHComBCKey n → δ}
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n))
    (hack : ComputableInPolyTime (fun p : γ × VerKey n => f p.1 (.ackMask p.2))
      (encProd enc (encVerKey n)) ed)
    (hch : ComputableInPolyTime (fun p : γ × CheckKey n => f p.1 (.challenge p.2))
      (encProd enc (encCheckKey n)) ed)
    (hresp : ComputableInPolyTime (fun p : γ × CheckKey n => f p.1 (.response p.2))
      (encProd enc (encCheckKey n)) ed)
    (hver : ComputableInPolyTime (fun p : γ × VerKey n => f p.1 (.pubVer p.2))
      (encProd enc (encVerKey n)) ed) :
    ComputableInPolyTime (fun x => f x (key x)) enc ed := by
  have hto : ComputableInPolyTime (fun x => multiHComBCKeyEquiv n (key x)) enc
      (encMultiHComBCKeyPayload n) := hkey.of_enc_eq fun _ => rfl
  have htail := ComputableInPolyTime.sumElimSnd (left := fun x ck => f x (.challenge ck))
    (right := fun x (r : CheckKey n ⊕ VerKey n) =>
      r.elim (fun ck => f x (.response ck)) fun vk => f x (.pubVer vk)) hch
    (ComputableInPolyTime.sumElimSnd (left := fun x ck => f x (.response ck))
      (right := fun x vk => f x (.pubVer vk)) hresp hver)
  refine (ComputableInPolyTime.sumElimWithInput (left := fun x vk => f x (.ackMask vk))
    (right := fun x (r : CheckKey n ⊕ (CheckKey n ⊕ VerKey n)) =>
      r.elim (fun ck => f x (.challenge ck)) fun r =>
        r.elim (fun ck => f x (.response ck)) fun vk => f x (.pubVer vk))
    hto hack htail).of_enc_eq fun x => ?_
  cases key x <;> rfl

/-- `MultiHComBCKey.ackMask` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComBCKey_ackMask {vk : γ → VerKey n}
    (h : ComputableInPolyTime vk enc (encVerKey n)) :
    ComputableInPolyTime (fun x => MultiHComBCKey.ackMask (vk x)) enc (encMultiHComBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (vk x) :
    VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)))) enc
      (encMultiHComBCKeyPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComBCKey.challenge` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComBCKey_challenge {ck : γ → CheckKey n}
    (h : ComputableInPolyTime ck enc (encCheckKey n)) :
    ComputableInPolyTime (fun x => MultiHComBCKey.challenge (ck x)) enc (encMultiHComBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (ck x)) :
    VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)))) enc
      (encMultiHComBCKeyPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComBCKey.response` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComBCKey_response {ck : γ → CheckKey n}
    (h : ComputableInPolyTime ck enc (encCheckKey n)) :
    ComputableInPolyTime (fun x => MultiHComBCKey.response (ck x)) enc (encMultiHComBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (ck x))) :
    VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)))) enc
      (encMultiHComBCKeyPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComBCKey.pubVer` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComBCKey_pubVer {vk : γ → VerKey n}
    (h : ComputableInPolyTime vk enc (encVerKey n)) :
    ComputableInPolyTime (fun x => MultiHComBCKey.pubVer (vk x)) enc (encMultiHComBCKey n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inr (vk x))) :
    VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)))) enc
      (encMultiHComBCKeyPayload n)).of_enc_eq fun _ => rfl

section Keys

variable {key : γ → MultiHComBCKey n} (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n))

include hkey

/-- The broadcaster of a key is computable in polynomial time. -/
@[fun_prop]
theorem computable_bcKey_sender :
    ComputableInPolyTime (fun x => (key x).sender) enc (encFinEnum (Fin n)) :=
  computable_multiHComBCKey_elim (f := fun _ k => k.sender) hkey
    (by realize_ppt [MultiHComBCKey.sender]) (by realize_ppt [MultiHComBCKey.sender])
    (by realize_ppt [MultiHComBCKey.sender]) (by realize_ppt [MultiHComBCKey.sender])

/-- The round of a key is computable in polynomial time. -/
@[fun_prop]
theorem computable_bcKey_check :
    ComputableInPolyTime (fun x => (key x).check) enc (encCheckKey n) :=
  computable_multiHComBCKey_elim (f := fun _ k => k.check) hkey
    (by realize_ppt [MultiHComBCKey.check]) (by realize_ppt [MultiHComBCKey.check])
    (by realize_ppt [MultiHComBCKey.check]) (by realize_ppt [MultiHComBCKey.check])

private theorem computable_bcKey_phase :
    ComputableInPolyTime (fun x => (key x).phase) enc encNat :=
  computable_multiHComBCKey_elim (f := fun _ k => k.phase) hkey
    (.const 0) (.const 1) (.const 2) (.const 3)

end Keys

/-- The `fMultiBCWord` session of a key is computable in polynomial time. -/
@[fun_prop]
theorem computable_bcSid {κ : γ → ℕ} {key : γ → MultiHComBCKey n}
    (hκ : ComputableInPolyTime κ enc encNat)
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun x => (key x).bcSid (κ x)) enc (encMultiBCSid n) := by
  have hph := computable_bcKey_phase hkey
  have hck := computable_bcKey_check hkey
  have hsd := computable_bcKey_sender hkey
  have hsv : ComputableInPolyTime (fun x => (key x).check.sender.val) enc encNat := by realize_ppt
  have hidx : ComputableInPolyTime (fun x => (key x).index (κ x)) enc encNat := by
    dsimp only [MultiHComBCKey.index]
    realize_ppt
  exact (hidx.prod hsd).of_enc_eq fun _ => rfl

/-- Validity of a key is decidable in polynomial time. -/
@[fun_prop]
theorem computable_bcKey_valid {κ c : γ → ℕ} {key : γ → MultiHComBCKey n}
    (hκ : ComputableInPolyTime κ enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun x => (key x).valid (κ x) (c x)) enc encBool := by
  have hck := computable_bcKey_check hkey
  have h1 : ComputableInPolyTime (fun x => (key x).check.valid (κ x) (c x)) enc encBool := by
    realize_ppt [CheckKey.valid]
  have h2 : ComputableInPolyTime (fun x => match key x with
      | .ackMask vk | .pubVer vk => decide (vk.verifier ≠ vk.check.sender)
      | .challenge _ | .response _ => true) enc encBool :=
    computable_multiHComBCKey_elim (f := fun _ k => match k with
      | .ackMask vk | .pubVer vk => decide (vk.verifier ≠ vk.check.sender)
      | .challenge _ | .response _ => true) hkey
      (by realize_ppt) (.const true) (.const true) (by realize_ppt)
  exact (by realize_ppt : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
    (encProd encBool encBool) encBool).comp (h1.prod h2)

private theorem computable_bcKey_admits {b : γ → Bool} {key : γ → MultiHComBCKey n}
    (hb : ComputableInPolyTime b enc encBool)
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun x => (key x).admits (b x)) enc encBool :=
  computable_multiHComBCKey_elim (f := fun x k => k.admits (b x)) hkey
    (by realize_ppt [MultiHComBCKey.admits]) (.const true) (.const true)
    (by realize_ppt [MultiHComBCKey.admits])

/-! ### Transcript views -/

section Views

variable {pub : γ → MultiHComPubWordState n}
  (hpub : ComputableInPolyTime pub enc (encMultiHComPubWordState n))

include hpub

/-- Reading a view is computable in polynomial time. -/
@[fun_prop]
theorem computable_view_get {key : γ → MultiHComBCKey n}
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun x => (pub x).get (key x)) enc (encSilentOption encBool) :=
  computable_multiHComBCKey_elim (f := fun x k => (pub x).get k) hkey
    (by realize_ppt [MultiHComPubWordState.get]) (by realize_ppt [MultiHComPubWordState.get])
    (by realize_ppt [MultiHComPubWordState.get]) (by realize_ppt [MultiHComPubWordState.get])

/-- The ordering check on a view is computable in polynomial time. -/
@[fun_prop]
theorem computable_view_ready {key : γ → MultiHComBCKey n}
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun x => (pub x).ready (key x)) enc encBool :=
  computable_multiHComBCKey_elim (f := fun x k => (pub x).ready k) hkey
    (.const true) (by realize_ppt [MultiHComPubWordState.ready])
    (by realize_ppt [MultiHComPubWordState.ready]) (by realize_ppt [MultiHComPubWordState.ready])

/-- Recording a message in a view is computable in polynomial time. -/
@[fun_prop]
theorem computable_view_record {κ c : γ → ℕ} {key : γ → MultiHComBCKey n} {b : γ → Bool}
    (hκ : ComputableInPolyTime κ enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hkey : ComputableInPolyTime key enc (encMultiHComBCKey n))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => (pub x).record (κ x) (c x) (key x) (b x)) enc
      (encMultiHComPubWordState n) := by
  have hins : ComputableInPolyTime (fun x => (pub x).insert (key x) (b x)) enc
      (encMultiHComPubWordState n) :=
    computable_multiHComBCKey_elim (f := fun x k => (pub x).insert k (b x)) hkey
      (by realize_ppt [MultiHComPubWordState.insert])
      (by realize_ppt [MultiHComPubWordState.insert])
      (by realize_ppt [MultiHComPubWordState.insert])
      (by realize_ppt [MultiHComPubWordState.insert])
  have hadm := computable_bcKey_admits hb hkey
  have hget := computable_view_get hpub hkey
  have hready := computable_view_ready hpub hkey
  have hvalid := computable_bcKey_valid hκ hc hkey
  dsimp only [MultiHComPubWordState.record]
  realize_ppt

end Views

/-- The bit read from a broadcast reply is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComBCReadBit {r : γ → Option (BroadcastOutput (List Bool))}
    [NeZero n] (hr : ComputableInPolyTime r enc (multiBCPartyPort n).reply) :
    ComputableInPolyTime (fun x => multiHComBCReadBit (r x)) enc (encSilentOption encBool) := by
  have hbody : ComputableInPolyTime
      (fun p : γ × BroadcastOutput (List Bool) => BroadcastOutput.equivOption (List Bool) p.2)
      (encProd enc (multiBCInputPort n).reply) (encSilentOption encBits) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl
  have hflat := ComputableInPolyTime.optionElimWithInput
    (body := fun _ o => BroadcastOutput.equivOption (List Bool) o) hr (.const none) hbody
  have hbit : ComputableInPolyTime (fun p : γ × List Bool =>
      if p.2 = [true] then some true else if p.2 = [false] then some false else none)
      (encProd enc encBits) (encSilentOption encBool) := by realize_ppt
  refine (ComputableInPolyTime.optionElimWithInput (body := fun _ m =>
    if m = [true] then some true else if m = [false] then some false else none)
    hflat (.const none) hbit).of_enc_eq fun x => ?_
  rcases r x with _ | ⟨_ | ⟨_ | ⟨_ | _, _ | _⟩⟩⟩ <;> rfl

/-- Addressing a broadcast session with a poll (`none`) or a payload (`some m`) is computable in
polynomial time. -/
theorem computable_bcInput [NeZero n] {i : γ → Fin n} {sid : γ → MultiBCSid n}
    {x : γ → Option (List Bool)} (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hsid : ComputableInPolyTime sid enc (encMultiBCSid n))
    (hx : ComputableInPolyTime x enc (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun a => (i a, (sid a, (BroadcastInput.equivOption (List Bool)).symm (x a)))) enc
      (multiBCPartyPort n).query := by
  have hx' : ComputableInPolyTime
      (fun a => (BroadcastInput.equivOption (List Bool)).symm (x a)) enc
      (broadcastInputPort Decoder.bits).query := hx.of_enc_eq fun a => by cases x a <;> rfl
  exact (hi.prod (hsid.prod hx')).of_enc_eq fun _ => rfl

/-! ### Scheduling queries -/

/-- The acting party of a scheduling query is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_actor {q : γ → MultiHComNetQ n}
    (hq : ComputableInPolyTime q enc (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun x => (q x).actor) enc (encFinEnum (Fin n)) := by
  have hpay : ComputableInPolyTime
      (Sum.elim (fun p => p.1) <| Sum.elim (fun ck => ck.sender) <| Sum.elim (fun vk => vk.verifier)
        <| Sum.elim (fun p => p.1.challenger) <| Sum.elim (fun p => p.1.sender) <|
        Sum.elim (fun vk => vk.verifier) <| Sum.elim (fun p => p.1) <| Sum.elim (fun p => p.1) <|
        Sum.elim (fun p => p.1) id) (encMultiHComNetQPayload n) (encFinEnum (Fin n)) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hto : ComputableInPolyTime (fun x => multiHComNetQEquiv n (q x)) enc
      (encMultiHComNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases q x <;> rfl

/-- The broadcast key of a scheduling query is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_bcKey {q : γ → MultiHComNetQ n}
    (hq : ComputableInPolyTime q enc (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun x => (q x).bcKey) enc
      (encSilentOption (encMultiHComBCKey n)) := by
  have hpay : ComputableInPolyTime
      (Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <|
        Sum.elim (fun vk => some (MultiHComBCKey.ackMask vk)) <|
        Sum.elim (fun p => some (MultiHComBCKey.challenge p.1)) <|
        Sum.elim (fun p => some (MultiHComBCKey.response p.1)) <|
        Sum.elim (fun vk => some (MultiHComBCKey.pubVer vk)) <|
        Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <| Sum.elim (fun _ => none)
          fun _ => none) (encMultiHComNetQPayload n) (encSilentOption (encMultiHComBCKey n)) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hto : ComputableInPolyTime (fun x => multiHComNetQEquiv n (q x)) enc
      (encMultiHComNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases q x <;> rfl

/-- `MultiHComNetQ.deliverTarget?` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_deliverTarget? {q : γ → MultiHComNetQ n}
    (hq : ComputableInPolyTime q enc (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun x => (q x).deliverTarget?) enc
      (encSilentOption (encProd (encFinEnum (Fin n)) encNat)) := by
  have hpay : ComputableInPolyTime
      (Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <|
        Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <|
        Sum.elim (fun p => some p.2) <| Sum.elim (fun _ => none) <| Sum.elim (fun _ => none)
          fun _ => none) (encMultiHComNetQPayload n)
      (encSilentOption (encProd (encFinEnum (Fin n)) encNat)) := by
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hto : ComputableInPolyTime (fun x => multiHComNetQEquiv n (q x)) enc
      (encMultiHComNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases q x <;> rfl

/-- Case analysis on a scheduling query as second input of an oracle-PPT program. -/
theorem isOraclePPTOn_of_multiHComBCNetQ_snd {Op δ : Type} [DecidableEq Op] {ed : δ ↪ List Bool}
    {f : γ × MultiHComBCNetQ n → FunctionOracleComp Op δ}
    (hstep : IsOraclePPTOn (encProd enc (encMultiHComNetQ n)) ed fun p => f (p.1, .step p.2))
    (hrecv : IsOraclePPTOn (encProd enc (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))) ed
      fun p => f (p.1, .recv p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd enc (encMultiHComBCNetQ n)) ed f :=
  .transport_snd (multiHComBCNetQEquiv n) (.of_eq fun _ => rfl) (.of_sum_snd hstep hrecv)

/-- Case analysis on a broadcast key as second input of an oracle-PPT program. -/
theorem isOraclePPTOn_of_multiHComBCKey_snd {Op δ : Type} [DecidableEq Op] {ed : δ ↪ List Bool}
    {f : γ × MultiHComBCKey n → FunctionOracleComp Op δ}
    (hack : IsOraclePPTOn (encProd enc (encVerKey n)) ed fun p => f (p.1, .ackMask p.2))
    (hch : IsOraclePPTOn (encProd enc (encCheckKey n)) ed fun p => f (p.1, .challenge p.2))
    (hresp : IsOraclePPTOn (encProd enc (encCheckKey n)) ed fun p => f (p.1, .response p.2))
    (hver : IsOraclePPTOn (encProd enc (encVerKey n)) ed fun p => f (p.1, .pubVer p.2)) :
    IsOraclePPTOn (encProd enc (encMultiHComBCKey n)) ed f :=
  .transport_snd (multiHComBCKeyEquiv n) (.of_eq fun _ => rfl) (.of_sum_snd hack
    (.of_sum_snd (f := fun x : γ × (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)) =>
      f (x.1, (multiHComBCKeyEquiv n).symm (.inr x.2))) hch
      (.of_sum_snd (f := fun x : γ × (CheckKey n ⊕ VerKey n) =>
        f (x.1, (multiHComBCKeyEquiv n).symm (.inr (.inr x.2)))) hresp hver)))

private abbrev NetQSum (n : ℕ) : Type :=
  (Fin n × ℕ) ⊕ (CheckKey n ⊕ (VerKey n ⊕ ((CheckKey n × Bool) ⊕ ((CheckKey n × Bool) ⊕
    (VerKey n ⊕ ((Fin n × Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
      ((Fin n × Fin n × List ℕ) ⊕ Fin n))))))))

/-- `MultiHComNetQ.ackMask` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_ackMask {vk : γ → VerKey n}
    (h : ComputableInPolyTime vk enc (encVerKey n)) :
    ComputableInPolyTime (fun x => MultiHComNetQ.ackMask (vk x)) enc (encMultiHComNetQ n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (vk x))) : NetQSum n)) enc
    (encMultiHComNetQPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComNetQ.sampleChallenge` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_sampleChallenge {ck : γ → CheckKey n} {b : γ → Bool}
    (h : ComputableInPolyTime ck enc (encCheckKey n)) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => MultiHComNetQ.sampleChallenge (ck x) (b x)) enc
      (encMultiHComNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inr (.inl (ck x, b x)))) : NetQSum n)) enc
    (encMultiHComNetQPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComNetQ.respondCheck` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_respondCheck {ck : γ → CheckKey n} {b : γ → Bool}
    (h : ComputableInPolyTime ck enc (encCheckKey n)) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => MultiHComNetQ.respondCheck (ck x) (b x)) enc
      (encMultiHComNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inr (.inr (.inl (ck x, b x))))) : NetQSum n)) enc
    (encMultiHComNetQPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComNetQ.verifyCheck` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComNetQ_verifyCheck {vk : γ → VerKey n}
    (h : ComputableInPolyTime vk enc (encVerKey n)) :
    ComputableInPolyTime (fun x => MultiHComNetQ.verifyCheck (vk x)) enc (encMultiHComNetQ n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inr (.inr (.inr (.inl (vk x)))))) : NetQSum n)) enc
    (encMultiHComNetQPayload n)).of_enc_eq fun _ => rfl

end Cslib.Crypto.Protocols.UC

end
