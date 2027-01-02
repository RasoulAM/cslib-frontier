/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Invariant
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT simulator certificates for the authenticated channel over signatures

This module certifies the simulator `authChannelSim D` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean` in the uniform
strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#1212, #5293, #8377) at the
ports of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean`
(`authIdealNetPort` to `authChannelRealNetPort`).

Because `authChannelSim D` pairs an `AuthChanState` (embedding key-registration `fauth D.key`) with
a shared `SigState` copy of `fsig`, arbitrary off-invariant pre-states can store unbounded accepted
words that transitions copy across components (`p.pending` into `fsig.sign`, `p.reg.slot.msg` into
`fsig.verifyTable`, or `fsig.vk` into `p.reg`), and `fsig` returns stored table entries uncut. Under
`AuthChanDomains.Efficient` (polynomial-time decidability and a polynomial per-`κ` length bound on
`D.msg`, `D.key`, `D.sig`), `AuthChanState.clean` clamps every protocol-state word to polynomial
length in `κ`, giving:

* a strict-PPT theorem `isPPT_authChannelSim` for `authChannelSim D` under `hD : D.Efficient`
  (without `SteadyAdversaryAdmissible` or cryptographic hardness assumptions); and
* uniform strict PPT of the composed simulator `compSim (authChannelSim D) A` for every
  `SteadyAdversaryAdmissible authChannelRealNetPort control A` via
  `PPTCertificate.isPPT_comp_of_steady` (`isPPT_compSim_authChannelSim`).

## Model boundary

All certificates hold in this library's two-party, single-message, static-corruption, pull-based
uniform strict-PPT word model; no equivalence to the interactive Turing machine formulation of
[Canetti2020] or [Canetti2004] is claimed. Neither theorem certifies `HybridProtocol.IsPPT` for
`authChannelProtocol D` or `fsig.IsPPT`, and `isPPT_authChannelSim` still requires `D.Efficient`.
Removing the `SteadyAdversaryAdmissible` condition on general adversaries in
`isPPT_compSim_authChannelSim` is tracked in #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthChanDomains.Efficient`: uniform polynomial-time and polynomial
  word-length conditions for `AuthChanDomains`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_authChanClean`,
  `Cslib.Crypto.Protocols.UC.computable_authRegSend`,
  `Cslib.Crypto.Protocols.UC.length_encAuthChanState_of_isClean`: polynomial-time normalization and
  key-registration helpers and the normalized `AuthChanState` encoding-length bound shared with
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/HybridCert.lean`.
* `Cslib.Crypto.Protocols.UC.authChanObserve_bounds`,
  `Cslib.Crypto.Protocols.UC.authWireStep_sig_le`, `Cslib.Crypto.Protocols.UC.authWireReply_le`:
  per-step normalization, `fsig`-state growth, and reply-length bounds shared with
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/ExecCut.lean`.
* `Cslib.Crypto.Protocols.UC.isPPT_authChannelSim`: `authChannelSim D` is uniform strict PPT from
  `authIdealNetPort` to `authChannelRealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_authChannelSim`: `compSim (authChannelSim D) A` is
  uniform strict PPT for every `SteadyAdversaryAdmissible` adversary `A`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): authenticated channel over signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: polynomial time in the UC
  framework. The word-port strict-PPT model here is a library construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Domain efficiency hypothesis -/

/-- Uniform polynomial-time decidability and polynomial word-length bounds for `AuthChanDomains`
(`msg`, `key`, and `sig`), used to certify `authChannelSim D` under `encAuthChanSimState` in the
uniform strict-PPT word model (#1212, #5293). -/
structure AuthChanDomains.Efficient (D : AuthChanDomains) : Prop where
  /-- The message-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  msg_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.msg x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- The key-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  key_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.key x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- The signature-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  sig_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.sig x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- Every admitted message, key, or signature at security parameter `κ` has length at most
  `ℓ.eval κ`. -/
  dom_length : ∃ ℓ : Polynomial ℕ,
    ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ

/-! ### Polynomial-time helpers for `authChannelSim` -/

section PolyTimeHelpers

private abbrev PTime {α β : Type} (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ComputableInPolyTime f ea eb

private abbrev F2 := Finset (Fin 2)
private noncomputable abbrev encF2 : F2 ↪ List Bool := encFinite F2
private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2
private abbrev encOB : Option (List Bool) ↪ List Bool := encSilentOption encBits

private abbrev authChanSimCodec : WordCodec AuthChanSimState :=
  WordCodec.ofDecoder authChanSimStateDecoder

@[local fun_prop]
private theorem computable_fsigOnInput_at {γ : Type} {encIn : γ ↪ List Bool}
    (i : Fin 2) {q : γ → SigInput} {e : γ → SigState}
    (hq : PTime q encIn encSigInput) (he : PTime e encIn encSigState) :
    PTime (fun a => fsigOnInput i (q a) (e a)) encIn
      (encProd (encSilentOption sigIOPort.reply) encSigState) := by
  have h := computable_fsigOnInput
  have hq' : PTime q encIn sigIOPort.query := hq.of_enc_eq fun _ => rfl
  exact h.comp (g := fun a => ((i, q a), e a)) (by realize_ppt [sigPartyPort, WordPort.party])

@[local fun_prop]
private theorem computable_authInputSend :
    PTime AuthInput.send encBits authIn.query :=
  (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl

/-- Normalizing an `AuthChanState` via `AuthChanState.clean` is computable in polynomial time
whenever the three domain predicates of `D` are. -/
theorem computable_authChanClean {D : AuthChanDomains}
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => D.msg x.1 x.2)
      (encProd encUnary encBits) encBool)
    (hkey : ComputableInPolyTime (fun x : ℕ × List Bool => D.key x.1 x.2)
      (encProd encUnary encBits) encBool)
    (hsig : ComputableInPolyTime (fun x : ℕ × List Bool => D.sig x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (fun x : ℕ × AuthChanState => x.2.clean D x.1)
      (encProd encUnary encAuthChanState) encAuthChanState := by
  refine (by realize_ppt :
      PTime (fun x : ℕ × AuthChanState =>
        ({ reg := { secParam := x.1
                    slot := if x.2.reg.slot.msg.elim true (D.key x.1) then x.2.reg.slot else {} }
           pending := x.2.pending.elim none fun m => if D.msg x.1 m then some m else none
           keyed := x.2.keyed
           wire := x.2.wire.elim none fun w =>
             if D.msg x.1 w.1 && D.sig x.1 w.2 then some w else none
           candidate := x.2.candidate.elim none fun m => if D.msg x.1 m then some m else none
           latched := x.2.latched.elim none fun m =>
             if D.msg x.1 m then some m else none } : AuthChanState))
        (encProd encUnary encAuthChanState) encAuthChanState).of_enc_eq fun ⟨κ, s⟩ => ?_
  dsimp only [AuthChanState.clean]
  rcases s with ⟨⟨_, ⟨mk, _⟩⟩, p, _, w, c, l⟩
  cases mk <;> cases p <;> cases w <;> cases c <;> cases l <;> rfl

private theorem authChanObserve_eq (D : AuthChanDomains) (κ : ℕ) (C : F2)
    (w : Option (List Bool)) (p : AuthChanState) (e : SigState) :
    authChanObserve D κ C w (p, e) =
      let p₁ := p.clean D κ
      match w with
      | none => (p₁, e)
      | some m =>
        if (0 : Fin 2) ∈ C then (p₁, e)
        else if p₁.pending.isNone && D.msg κ m then
          ({ p₁ with pending := some m }, (fsigOnInput 0 .keyGen e).2)
        else (p₁, e) := by
  cases w with
  | none => rfl
  | some m =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [authChanObserve, h0, ↓reduceIte, authChanSend_eq, AuthChanState.fresh]
    cases (p.clean D κ).pending <;> cases D.msg κ m <;> rfl

private theorem computable_authChanObserve {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × Option (List Bool) × AuthChanSimState =>
        authChanObserve D x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encF2) (encProd encOB encAuthChanSimState))
      encAuthChanSimState := by
  have _ := computable_authChanClean hD.msg_poly hD.key_poly hD.sig_poly
  have _ := hD.msg_poly
  refine (by realize_ppt [encAuthChanSimState] :
      PTime (fun x : (ℕ × F2) × Option (List Bool) × AuthChanSimState =>
        let p₁ := x.2.2.1.clean D x.1.1
        match x.2.1 with
        | none => (p₁, x.2.2.2)
        | some m =>
          if (0 : Fin 2) ∈ x.1.2 then (p₁, x.2.2.2)
          else if p₁.pending.isNone && D.msg x.1.1 m then
            ({ p₁ with pending := some m }, (fsigOnInput 0 .keyGen x.2.2.2).2)
          else (p₁, x.2.2.2))
        (encProd (encProd encUnary encF2) (encProd encOB encAuthChanSimState))
        encAuthChanSimState).of_enc_eq fun ⟨⟨κ, C⟩, w, ⟨p, e⟩⟩ => by
      dsimp only
      rw [authChanObserve_eq]

private def wireDeliverB (D : AuthChanDomains) (κ : ℕ) (C : F2)
    (p : AuthChanState) (e : SigState) (m σ : List Bool) : AuthChanSimState :=
  if (1 : Fin 2) ∈ C then (p, e)
  else match p.reg.slot.read with
    | some pk =>
      if p.latched.isNone && p.candidate.isNone && D.msg κ m then
        ({ p with candidate := some m }, (fsigOnInput 1 (.verify pk m σ) e).2)
      else (p, e)
    | none => (p, e)

private def wireTickSenderB (D : AuthChanDomains) (κ : ℕ) (C : F2)
    (p : AuthChanState) (e : SigState) : AuthChanSimState :=
  if (0 : Fin 2) ∈ C then (p, e)
  else match p.pending with
    | none => (p, e)
    | some m =>
      if p.keyed then
        if p.wire.isNone then
          match e.sigOut with
          | some σ => (if D.sig κ σ then { p with wire := some (m, σ) } else p, e)
          | none => (p, e)
        else (p, e)
      else
        match e.vk with
        | some pk => (p.register D pk, (fsigOnInput 0 (.sign m) e).2)
        | none => (p, e)

private def wireTickReceiverB (C : F2) (p : AuthChanState) (e : SigState) : AuthChanSimState :=
  if (1 : Fin 2) ∈ C then (p, e)
  else match p.candidate with
    | none => (p, e)
    | some m =>
      if p.latched.isNone then
        match e.verifyOut with
        | some b =>
          (if b then { p with latched := some m, candidate := none }
            else { p with candidate := none }, e)
        | none => (p, e)
      else (p, e)

private theorem authWireStep_eq (D : AuthChanDomains) (κ : ℕ) (C : F2) (w : AuthWireQ)
    (p : AuthChanState) (e : SigState) :
    authWireStep D κ C w (p, e) =
      (AuthWireQ.equivSum w).elim (fun _ => (p, e))
        (Sum.elim (fun ms => wireDeliverB D κ C p e ms.1 ms.2)
          (Sum.elim (fun _ => wireTickSenderB D κ C p e)
            (fun _ => wireTickReceiverB C p e))) := by
  cases w with
  | read =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire,
      AuthWireQ.equivSum, Equiv.coe_fn_mk, SigScript.run]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, Sum.elim_inl]
  | deliver m σ =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.onDeliver,
      wireDeliverB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    cases p.reg.slot.read with
    | none => rfl
    | some pk => split_ifs <;> rfl
  | tickSender =>
    obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, sp, vt⟩ := e
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.senderTick,
      wireTickSenderB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    cases p.pending with
    | none => rfl
    | some m =>
      split_ifs
      · cases so <;> rfl
      · rfl
      · cases vk <;> rfl
  | tickReceiver =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.receiverTick,
      wireTickReceiverB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    cases p.candidate with
    | none => rfl
    | some m =>
      split_ifs
      · cases hvo : e.verifyOut with
        | none => simp [fsigOnInput_one, SigSlots.onVerifier, SigScript.run, hvo]
        | some b => cases b <;> simp [fsigOnInput_one, SigSlots.onVerifier, SigScript.run, hvo]
      · rfl

private theorem computable_wireDeliverB {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × AuthChanSimState × (List Bool × List Bool) =>
        wireDeliverB D x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      (encProd (encProd encUnary encF2) (encProd encAuthChanSimState encWirePair))
      encAuthChanSimState := by
  have _ := hD.msg_poly
  have _ := computable_authSlot_read
  realize_ppt [wireDeliverB, encAuthChanSimState]

/-- Submitting a word as sender `0` to an `AuthState` is computable in polynomial time whenever the
domain predicate `dom` is. -/
@[local fun_prop]
theorem computable_authRegSend {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (fun x : List Bool × AuthState =>
        (AuthState.input dom 0 (.send x.1) x.2).2)
      (encProd encBits encAuthState) encAuthState := by
  have harg : PTime (fun x : List Bool × AuthState => (((0 : Fin 2), AuthInput.send x.1), x.2))
      (encProd encBits encAuthState) (encProd authPartyPort.query encAuthState) := by
    unfold authPartyPort WordPort.party
    realize_ppt
  exact (ComputableInPolyTime.snd _ _).comp ((computable_authState_input hdom).comp harg)

private theorem computable_wireTickSenderB {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × AuthChanSimState =>
        wireTickSenderB D x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encF2) encAuthChanSimState) encAuthChanSimState := by
  have _ := hD.sig_poly
  have _ := computable_authRegSend hD.key_poly
  realize_ppt [wireTickSenderB, AuthChanState.register, encAuthChanSimState]

private theorem computable_wireTickReceiverB :
    PTime (fun x : F2 × AuthChanSimState => wireTickReceiverB x.1 x.2.1 x.2.2)
      (encProd encF2 encAuthChanSimState) encAuthChanSimState := by
  realize_ppt [wireTickReceiverB, encAuthChanSimState]

private def wireStepOut (D : AuthChanDomains) (κ : ℕ) (C : F2) (wq : AuthWireQ)
    (s : AuthChanSimState) : Option (List Bool × List Bool) × AuthChanSimState :=
  (s.1.wireReply wq, authWireStep D κ C wq s)

private theorem computable_wireStepOut {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : ((ℕ × F2) × AuthChanSimState) × AuthWireQ =>
        wireStepOut D x.1.1.1 x.1.1.2 x.2 x.1.2)
      (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authWirePort.query)
      (encProd authWirePort.reply encAuthChanSimState) := by
  have _ := computable_wireDeliverB hD
  have _ := computable_wireTickSenderB hD
  have _ := computable_wireTickReceiverB
  have _ : PTime AuthWireQ.equivSum
      authWirePort.query (encSum encUnit (encSum encWirePair (encSum encUnit encUnit))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (by realize_ppt [authWirePort, WordPort.ofDecoder] :
      PTime (fun x : ((ℕ × F2) × AuthChanSimState) × AuthWireQ =>
        ((AuthWireQ.equivSum x.2).elim (fun _ => x.1.2.1.wire)
          (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun _ => none)),
         (AuthWireQ.equivSum x.2).elim (fun _ => x.1.2)
          (Sum.elim (fun ms => wireDeliverB D x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 ms.1 ms.2)
            (Sum.elim (fun _ => wireTickSenderB D x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)
              (fun _ => wireTickReceiverB x.1.1.2 x.1.2.1 x.1.2.2)))))
        (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authWirePort.query)
        (encProd authWirePort.reply encAuthChanSimState)).of_enc_eq fun ⟨⟨⟨κ, C⟩, ⟨p, e⟩⟩, w⟩ => ?_
  dsimp only [wireStepOut]
  rw [authWireStep_eq]
  cases w <;> rfl

private theorem computable_authChanStep {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : ((ℕ × F2) × AuthChanSimState) ×
        (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) =>
        authChanStep D x.1.1.1 x.1.1.2 x.2 x.1.2)
      (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authChanSubPort.query)
      (encProd authChanSubPort.reply encAuthChanSimState) := by
  have _ := computable_authChanClean hD.msg_poly hD.key_poly hD.sig_poly
  have _ := computable_authRouted hD.key_poly
  have _ := computable_sigRoutedNetWith
  have _ := computable_wireStepOut hD
  refine (by realize_ppt [authChanSubPort, authChanRawPort, WordPort.sum, encAuthChanSimState] :
      PTime (fun x : ((ℕ × F2) × AuthChanSimState) ×
          (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) =>
        x.2.elim
          (fun rawQ =>
            let pc := x.1.2.1.clean D x.1.1.1
            rawQ.elim
              (fun aq =>
                let res := authRouted D.key x.1.1.2 aq pc.reg
                (.inl (.inl res.1), ({ pc with reg := res.2 }, x.1.2.2)))
              (fun wq =>
                let res := wireStepOut D x.1.1.1 x.1.1.2 wq (pc, x.1.2.2)
                (.inl (.inr res.1), res.2)))
          (fun sq =>
            let res := sigRoutedNet x.1.1.2 sq x.1.2.2
            (.inr res.1, (x.1.2.1, res.2))))
        (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authChanSubPort.query)
        (encProd authChanSubPort.reply encAuthChanSimState)).of_enc_eq
      fun ⟨⟨⟨κ, C⟩, ⟨p, e⟩⟩, q⟩ => by
    rcases q with (_ | _) | _ <;> rfl

private theorem computable_authLeaked :
    PTime authLeaked authIdealNetPort.reply encOB := by
  unfold authIdealNetPort WordPort.sum
  realize_ppt [authLeaked]

private theorem isOraclePPTOn_authChanFlush :
    IsOraclePPTOn (Operation := Unit) (encProd encP encAuthChanSimState) encUnit
      (fun x => ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) x.1.replyBound
        (queryNetAll (authChanFlush x.1.corrupted x.2))) := by
  have hrel := authIdealNetPort.lowerWith_queryPure (ea := encProd encP encBits) (ec := encUnit)
    (lim := fun x : PPTParam 2 × List Bool => x.1.replyBound)
    (q := fun _ => Sum.inr AuthBackdoor.release) (by realize_ppt)
    (by
      unfold authIdealNetPort authBack WordPort.sum WordPort.ofDecoder
      realize_ppt)
    (.const ())
  have hsendRel := authIdealNetPort.lowerWith_bind
    (k := fun _ _ => queryNet (Sum.inr AuthBackdoor.release) >>= fun _ => pure ())
    (authIdealNetPort.isOraclePPTOn_netCall (input := encProd encP encBits)
      (limit := fun x : PPTParam 2 × List Bool => x.1.replyBound)
      (q := fun x : PPTParam 2 × List Bool => Sum.inl ((0 : Fin 2), AuthInput.send x.2)) (by
        unfold authIdealNetPort authPartyPort WordPort.party WordPort.sum
        realize_ppt) (by realize_ppt))
    (hrel.preprocess (ComputableInPolyTime.fst (encProd encP encBits) authIdealNetPort.reply))
  have hpure := authIdealNetPort.lowerWith_pure (ea := encProd encP encBits) (eb := encUnit)
    (lim := fun x : PPTParam 2 × List Bool => x.1.replyBound) (.const ())
  let body (p : PPTParam 2) (m : List Bool) :
      ProbOracleComp (netSpec (RoutedNetQ 2 AuthInput AuthBackdoor)
        (RoutedNetR (List Bool) (Option (List Bool)))) Unit :=
    if (1 : Fin 2) ∈ p.corrupted then pure ()
    else if (0 : Fin 2) ∈ p.corrupted then
      queryNet (Sum.inl ((0 : Fin 2), AuthInput.send m)) >>= fun _ =>
        queryNet (Sum.inr AuthBackdoor.release) >>= fun _ => pure ()
    else queryNet (Sum.inr AuthBackdoor.release) >>= fun _ => pure ()
  have hbody := authIdealNetPort.lowerWith_ite
    (c := fun x : PPTParam 2 × List Bool => (1 : Fin 2) ∈ x.1.corrupted) (by realize_ppt) hpure
    (authIdealNetPort.lowerWith_ite
      (c := fun x : PPTParam 2 × List Bool => (0 : Fin 2) ∈ x.1.corrupted)
      (by realize_ppt) hsendRel hrel)
  refine (IsOraclePPTOn.optionElim
      (payload := encBits) (opt := fun x : PPTParam 2 × AuthChanSimState => x.2.1.latched)
      (onSome := fun x m =>
        ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) x.1.replyBound (body x.1 m))
      (by realize_ppt [encAuthChanSimState])
      (authIdealNetPort.lowerWith_pure (ea := encProd encP encAuthChanSimState)
        (lim := fun x : PPTParam 2 × AuthChanSimState => x.1.replyBound) (.const ()))
      (hbody.preprocess
        (input := encProd (encProd encP encAuthChanSimState) encBits)
        (prepare := fun p : (PPTParam 2 × AuthChanSimState) × List Bool => (p.1.1, p.2))
        (by realize_ppt))).congr fun ⟨p, ⟨s, e⟩⟩ _ o t => ?_
  cases hs : s.latched with
  | none => simp only [hs, Option.elim_none, authChanFlush, queryNetAll, List.foldlM_nil]
  | some m =>
    dsimp only [Option.elim_some, body]
    refine congrArg (fun prog => ProbOracleComp.runWith o
      (ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound prog) t) ?_
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [authChanFlush, hs, h1, ↓reduceIte, queryNetAll, List.foldlM_nil]
    · by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [authChanFlush, hs, h1, h0, ↓reduceIte, queryNetAll, List.foldlM_cons,
          List.foldlM_nil, pure_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      · simp only [authChanFlush, hs, h1, h0, ↓reduceIte, queryNetAll, List.foldlM_cons,
          List.foldlM_nil, pure_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

private theorem isPPTOn_authChannelSim_init (D : AuthChanDomains) :
    IsPPTOn encP encBits
      (fun p => authChanSimCodec.enc <$> (authChannelSim D p.secParam p.corrupted).init) := by
  have hinit : PTime (fun p : PPTParam 2 => encAuthChanSimState
      ({ reg := { secParam := p.secParam } },
        { signerCorrupt := decide ((0 : Fin 2) ∈ p.corrupted) }))
      encP encBits := by
    realize_ppt [encAuthChanSimState]
  exact hinit.isPPTOn.congr fun p => by
    simp only [authChannelSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem isOraclePPTOn_authChannelSim_handle {D : AuthChanDomains} (hD : D.Efficient) :
    IsOraclePPTOn (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits)
      (fun x => wordHandle (authChannelSim D) (WordInterface.net authIdealNetPort)
        (WordInterface.net authChannelRealNetPort) (fun _ _ => authChanSimCodec)
        x.1 x.2.1 x.2.2) := by
  have _ := computable_authLeaked
  have _ := computable_authChanObserve hD
  have _ := computable_authChanStep hD
  have _ := isOraclePPTOn_authChanFlush
  have _ : PTime authChanSimCodec.decode encBits encAuthChanSimState :=
    authChanSimStateDecoder.computableInPolyTime.of_enc_eq fun _ => rfl
  have _ : PTime authChanSimCodec.enc encAuthChanSimState encBits := .of_eq fun _ => rfl
  have _ : IsOraclePPTOn (Operation := Unit) encP authIdealNetPort.reply
      (fun p => ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound
        (queryNet (.inr .leak))) :=
    authIdealNetPort.isOraclePPTOn_netCall (by
      unfold authIdealNetPort authBack WordPort.sum WordPort.ofDecoder
      realize_ppt) (by realize_ppt)
  have _ : PTime (fun w : List Bool => authChannelRealNetPort.queryDecoder.decode w)
      encBits (encSum authPartyPort.query authChanSubPort.query) :=
    authChannelRealNetPort.queryDecoder.computableInPolyTime.of_enc_eq fun _ => rfl
  refine (by realize_ppt [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
        encHandlerCall] :
      IsOraclePPTOn (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits)
        fun x =>
          let s := authChanSimCodec.decode x.2.2
          (authChannelRealNetPort.queryDecoder.decode x.2.1.2).elim
            (fun _ => pure (authChannelRealNetPort.reply (.inl none), authChanSimCodec.enc s))
            (fun a => do
              let w ← authLeaked <$> ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort)
                x.1.replyBound (queryNet (.inr .leak))
              let y := authChanStep D x.1.secParam x.1.corrupted a
                (authChanObserve D x.1.secParam x.1.corrupted w s)
              let _ ← ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) x.1.replyBound
                (queryNetAll (authChanFlush x.1.corrupted y.2))
              pure (authChannelRealNetPort.reply (.inr y.1),
                authChanSimCodec.enc y.2))).of_eq fun ⟨p, ⟨_, req⟩, sw⟩ => ?_
  dsimp only [wordHandle, WordInterface.net, authChannelSim]
  cases hq : authChannelRealNetPort.queryDecoder.decode req with
  | inl i =>
    simp only [Sum.elim_inl]
    rfl
  | inr a =>
    dsimp only [ProbOracleComp.lowerWith, StateT.run]
    simp only [Sum.elim_inr, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_pure, map_bind, map_pure]
    rfl

end PolyTimeHelpers

/-! ### Encoded state-growth and reply-length bounds -/

section LengthBounds

private theorem length_encAuthChanSimState (p : AuthChanState) (e : SigState) :
    (encAuthChanSimState (p, e)).length =
      2 * (encAuthChanState p).length + (encSigState e).length + 1 := by
  enc_len [encAuthChanSimState]

/-- Every `AuthChanState` in normal form for `D` at security parameter `κ` encodes in at most
`4 * κ + 15 * ℓ.eval κ + 26` bits when `ℓ` bounds all admitted domain words. -/
theorem length_encAuthChanState_of_isClean {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {p : AuthChanState} (hp : p.IsClean D κ) :
    (encAuthChanState p).length ≤ 4 * κ + 15 * ℓ.eval κ + 26 := by
  have optLe : ∀ {o : Option (List Bool)}, (∀ w, o = some w → w.length ≤ ℓ.eval κ) →
      (encSilentOption encBits o).length ≤ ℓ.eval κ + 1 := fun {o} ho => by
    cases o with
    | none => exact Nat.zero_le _
    | some w => exact Nat.succ_le_succ (ho w rfl)
  have h1 := optLe fun w hw => hℓ κ w (.inr (.inl (hp.key w hw)))
  have h2 := optLe fun w hw => hℓ κ w (.inl (hp.pending w hw))
  have h3 : (encSilentOption encWirePair p.wire).length ≤ 3 * ℓ.eval κ + 2 := by
    cases hw : p.wire with
    | none => exact Nat.zero_le _
    | some w =>
      obtain ⟨hm, hs⟩ := hp.wire w.1 w.2 hw
      have hL := hℓ κ w.1 (.inl hm)
      have hR := hℓ κ w.2 (.inr (.inr hs))
      enc_len [encWirePair]
  have h4 := optLe fun w hw => hℓ κ w (.inl (hp.candidate w hw))
  have h5 := optLe fun w hw => hℓ κ w (.inl (hp.latched w hw))
  rw [length_encAuthChanState, length_encAuthState, hp.param]
  omega

/-- Observing the leaked word `w` leaves the simulated protocol state normalized for `D` and
lengthens the encoded `fsig` state by at most `12`. -/
theorem authChanObserve_bounds {D : AuthChanDomains} (κ : ℕ) (C : Finset (Fin 2))
    (w : Option (List Bool)) (p : AuthChanState) (e : SigState) :
    let res := authChanObserve D κ C w (p, e)
    res.1.IsClean D κ ∧ (encSigState res.2).length ≤ (encSigState e).length + 12 := by
  have hclean := AuthChanState.clean_isClean D κ p
  rw [authChanObserve_eq]
  cases w with
  | none => exact ⟨hclean, Nat.le_add_right _ _⟩
  | some m =>
    dsimp only
    split_ifs with h0 hfresh
    · exact ⟨hclean, Nat.le_add_right _ _⟩
    · have hs := length_encSigState_fsigOnInput_le 0 .keyGen e
      have hsz : sigInputWordSize .keyGen = 0 := rfl
      refine ⟨⟨hclean.param, hclean.key, fun _ hm =>
        Option.some.inj hm ▸ (Bool.and_eq_true _ _ |>.mp hfresh).2,
        hclean.wire, hclean.candidate, hclean.latched⟩, ?_⟩
      dsimp only
      omega
    · exact ⟨hclean, Nat.le_add_right _ _⟩

private theorem sigScript_run_sig_le {σ : Type} {i : Fin 2} {t : SigScript σ} {e : SigState}
    {B : ℕ} (hB : match t with
      | .done _ => True
      | .call x k => 8 * sigInputWordSize x + 12 ≤ B ∧
          ∀ r, match k r with
            | .done _ => True
            | .call y k' => 8 * sigInputWordSize x + 8 * sigInputWordSize y + 24 ≤ B ∧
                ∀ r', ∃ s', k' r' = .done s') :
    (encSigState (t.run i e).2).length ≤ (encSigState e).length + B := by
  cases t with
  | done _ => exact Nat.le_add_right _ _
  | call x k =>
    have hx := length_encSigState_fsigOnInput_le i x e
    cases hk : k (fsigOnInput i x e).1 with
    | done _ =>
      simp only [SigScript.run, hk]
      have := hB.1
      omega
    | call y k' =>
      have hy := length_encSigState_fsigOnInput_le i y (fsigOnInput i x e).2
      have h2 := hB.2 (fsigOnInput i x e).1
      rw [hk] at h2
      obtain ⟨s', hs'⟩ := h2.2 (fsigOnInput i y (fsigOnInput i x e).2).1
      simp only [SigScript.run, hk, hs']
      have := h2.1
      omega

/-- Whenever any key in `p.reg.slot.msg` and any message in `p.pending` have length at most `L`,
one wire activation from `p.clean D κ` lengthens the encoded `fsig` state by at most `8 * L + 24`
plus eight times the encoded query length (no bound on `D.sig` needed). -/
theorem authWireStep_sig_le (D : AuthChanDomains) {L κ : ℕ}
    (C : Finset (Fin 2)) (wq : AuthWireQ) (p : AuthChanState) (e : SigState)
    (hreg : ∀ pk, p.reg.slot.msg = some pk → pk.length ≤ L)
    (hpend : ∀ m, p.pending = some m → m.length ≤ L) :
    (encSigState (authWireStep D κ C wq (p.clean D κ, e)).2).length ≤
      (encSigState e).length + 8 * L +
        8 * (authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length + 24 := by
  dsimp only [authWireStep]
  rw [Nat.add_assoc, Nat.add_assoc]
  split_ifs
  · exact Nat.le_add_right _ _
  · refine sigScript_run_sig_le ?_
    cases wq with
    | read => trivial
    | deliver m σ =>
      dsimp only [AuthChanState.onWire, AuthChanState.onDeliver]
      rcases hclReg : (p.clean D κ).reg.slot.read with _ | pk <;> try trivial
      split_ifs <;> try trivial
      have h1 : (p.clean D κ).reg.slot.msg = some pk :=
        congrArg AuthSlot.msg (AuthSlot.eq_of_read hclReg)
      dsimp only [AuthChanState.clean] at h1
      split_ifs at h1
      have hpk := hreg pk h1
      have hq : m.length + σ.length ≤
          (authChannelRealNetPort.query (.inr (.inl (.inr (.deliver m σ))))).length := by
        enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
          authChanRawPort, authWirePort, WordPort.ofDecoder, AuthWireQ.equivSum,
          Equiv.coe_fn_mk, Equiv.coe_toEmbedding, Function.Embedding.trans_apply, encWirePair]
      exact ⟨by dsimp only [sigInputWordSize]
                omega, fun _ => trivial⟩
    | tickSender =>
      dsimp only [AuthChanState.onWire, AuthChanState.senderTick]
      rcases hpm : (p.clean D κ).pending with _ | m <;> try trivial
      split_ifs
      · exact ⟨show 8 * 0 + 12 ≤ _ from by omega,
          fun r => by rcases r with _ | (_ | _ | _) <;> trivial⟩
      · trivial
      · have hm := hpend m (Option.filter_eq_some_iff.mp hpm).1
        refine ⟨by dsimp only [sigInputWordSize]
                   omega, fun r => ?_⟩
        rcases r with _ | (pk | _ | _) <;> try trivial
        exact ⟨by dsimp only [sigInputWordSize]
                  omega, fun _ => ⟨_, rfl⟩⟩
    | tickReceiver =>
      dsimp only [AuthChanState.onWire, AuthChanState.receiverTick]
      cases (p.clean D κ).candidate <;> try trivial
      split_ifs <;> try trivial
      exact ⟨by dsimp only [sigInputWordSize]
                omega, fun r => by rcases r with _ | (_ | _ | (_ | _)) <;> trivial⟩

/-- Whenever any pair `(m, σ)` in `p.wire` satisfies `m.length ≤ L` and `σ.length ≤ L`, the encoded
reply to a wire activation from `p.clean D κ` has length at most `3 * L + 6` (no bound on `D.key`
needed). -/
theorem authWireReply_le (D : AuthChanDomains) {L κ : ℕ}
    (wq : AuthWireQ) (p : AuthChanState)
    (hwire : ∀ m σ, p.wire = some (m, σ) → m.length ≤ L ∧ σ.length ≤ L) :
    (authChannelRealNetPort.reply (.inr (.inl (.inr ((p.clean D κ).wireReply wq))))).length ≤
      3 * L + 6 := by
  cases wq with
  | deliver _ _ | tickSender | tickReceiver =>
    enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, authChanRawPort,
      authWirePort, WordPort.ofDecoder, AuthChanState.wireReply]
  | read =>
    cases hwr : (p.clean D κ).wire with
    | none => enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
        authChanRawPort, authWirePort, WordPort.ofDecoder, AuthChanState.wireReply, hwr]
    | some pr =>
      obtain ⟨hmL, hsL⟩ := hwire pr.1 pr.2 (Option.filter_eq_some_iff.mp hwr).1
      enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
        authChanRawPort, authWirePort, WordPort.ofDecoder, AuthChanState.wireReply, hwr]

private theorem authChanSim_step_epilogue {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {κ qlen M C₀ : ℕ} {s₀ s₁ y₂ : AuthChanSimState}
    {rep : AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR}
    (hp' : y₂.1.IsClean D κ)
    (he1 : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12)
    (he2 : (encSigState y₂.2).length ≤ (encSigState s₁.2).length + M * qlen + C₀)
    (hC₀ : C₀ ≤ 8 * ℓ.eval κ + 24)
    (hMK : M ≤ 8 * κ + 38 * ℓ.eval κ + 89)
    (hr : (authChannelRealNetPort.reply (.inr rep)).length ≤
      (encSigState s₀.2).length + 8 * κ + 38 * ℓ.eval κ + 89) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    (authChannelRealNetPort.reply (.inr rep)).length ≤
        (encAuthChanSimState s₀).length + K * (qlen + 1) ∧
      (encAuthChanSimState y₂).length ≤
        (encAuthChanSimState s₀).length + K * (qlen + 1) := by
  intro K
  have hpLen := length_encAuthChanState_of_isClean hℓ hp'
  have hKm : K ≤ K * (qlen + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have hMq : M * qlen ≤ K * qlen := Nat.mul_le_mul_right qlen hMK
  rcases s₀ with ⟨ps, es⟩
  rcases y₂ with ⟨p', e'⟩
  rw [length_encAuthChanSimState, length_encAuthChanSimState]
  simp only [Nat.mul_add, Nat.mul_one] at *
  exact ⟨by omega, by omega⟩

private theorem authChanSim_step_auth_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (aq : RoutedNetQ 2 AuthInput AuthBackdoor)
    (s₀ s₁ : AuthChanSimState)
    (hp' : (authChanStep D κ C (.inl (.inl aq)) s₁).2.1.IsClean D κ)
    (he1 : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inl (.inl aq)) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inl aq)))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inl aq)))).length + 1) := by
  have hcl := AuthChanState.clean_isClean D κ s₁.1
  have hrep := length_authIdealNetPort_reply_authRouted_le D.key C aq (s₁.1.clean D κ).reg
    fun pk hpk => hℓ κ pk (.inr (.inl (hcl.key pk hpk)))
  have hrepL : (authChannelRealNetPort.reply (.inr (.inl (.inl
      (authRouted D.key C aq (s₁.1.clean D κ).reg).1)))).length ≤ ℓ.eval κ + 7 := by
    enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, authChanRawPort]
  refine authChanSim_step_epilogue hℓ hp' he1 (M := 0) (C₀ := 0) (Nat.le_add_right _ _)
    (Nat.zero_le _) (Nat.zero_le _) ?_
  dsimp only [authChanStep]
  omega

private theorem authChanSim_step_wire_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (wq : AuthWireQ) (s₀ s₁ : AuthChanSimState)
    (hp1 : s₁.1.IsClean D κ)
    (hp' : (authChanStep D κ C (.inl (.inr wq)) s₁).2.1.IsClean D κ)
    (he1 : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inl (.inr wq)) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length + 1) := by
  have he2 := authWireStep_sig_le D (κ := κ) C wq s₁.1 s₁.2
    (fun pk h => hℓ κ pk (.inr (.inl (hp1.key pk h))))
    (fun m h => hℓ κ m (.inl (hp1.pending m h)))
  have hrepL := authWireReply_le D (κ := κ) wq s₁.1 fun m σ h =>
    ⟨hℓ κ m (.inl (hp1.wire m σ h).1), hℓ κ σ (.inr (.inr (hp1.wire m σ h).2))⟩
  refine authChanSim_step_epilogue hℓ hp' he1 (M := 8) (C₀ := 8 * ℓ.eval κ + 24)
    ?_ le_rfl (by omega) ?_
  · dsimp only [authChanStep]
    omega
  · dsimp only [authChanStep]
    omega

private theorem authChanSim_step_sig_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (sq : RoutedNetQ 2 SigInput SigBackQ) (s₀ s₁ : AuthChanSimState)
    (hp' : (authChanStep D κ C (.inr sq) s₁).2.1.IsClean D κ)
    (he1 : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inr sq) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inr sq))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inr sq))).length + 1) := by
  have hsig := length_sigIdealNetPort_sigRoutedNet_le C sq s₁.2
  have hq : (sigIdealNetPort.query sq).length ≤
      (authChannelRealNetPort.query (.inr (.inr sq))).length := by
    enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum]
  have hrep : (authChannelRealNetPort.reply (.inr (.inr (sigRoutedNet C sq s₁.2).1))).length ≤
      (sigIdealNetPort.reply (sigRoutedNet C sq s₁.2).1).length + 2 := by
    enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum]
  refine authChanSim_step_epilogue hℓ hp' he1 (M := 12) (C₀ := 12)
    ?_ (by omega) (by omega) ?_
  · dsimp only [authChanStep]
    have := Nat.mul_le_mul_left 12 hq
    omega
  · dsimp only [authChanStep]
    omega

private theorem authChannelSim_step_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (p : PPTParam 2) (q : AuthChanRealQ) (s : AuthChanSimState)
    (y : AuthChanRealR × AuthChanSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort)
      p.replyBound (((authChannelSim D p.secParam p.corrupted).handle q).run s))) :
    let K := 8 * p.secParam + 38 * ℓ.eval p.secParam + 89
    (authChannelRealNetPort.reply y.1).length ≤
        (encAuthChanSimState s).length + K * ((authChannelRealNetPort.query q).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s).length + K * ((authChannelRealNetPort.query q).length + 1) := by
  intro K
  rcases q with i | a
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hrepL : (authChannelRealNetPort.reply (.inl (none : Option (List Bool)))).length = 1 := rfl
    have hKm : 1 ≤ K * ((authChannelRealNetPort.query (.inl i)).length + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right K (Nat.succ_pos _))
    dsimp only
    omega
  · simp only [authChannelSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure] at hy
    supp_cases hy with ⟨w, -, -, -, rfl⟩
    obtain ⟨hp1, he1⟩ := authChanObserve_bounds p.secParam p.corrupted w s.1 s.2
    have hp' := AuthMove.isClean hp1 (authChanStep_move (D := D) (κ := p.secParam)
      (C := p.corrupted) a hp1 (authChanObserve D p.secParam p.corrupted w (s.1, s.2)).2)
    rcases a with (aq | wq) | sq
    · exact authChanSim_step_auth_bounds D hℓ p.secParam p.corrupted aq s _ hp' he1
    · exact authChanSim_step_wire_bounds D hℓ p.secParam p.corrupted wq s _ hp1 hp' he1
    · exact authChanSim_step_sig_bounds D hℓ p.secParam p.corrupted sq s _ hp' he1

end LengthBounds

/-! ### Simulator certificates -/

private theorem polyBounded_authChannelSim_rate (ℓ : Polynomial ℕ) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => 8 * p.secParam + 38 * ℓ.eval p.secParam + 89) := by
  have hell : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => ℓ.eval p.secParam) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
      (by growth_poly)
  growth_poly [hell]

private noncomputable def authChannelSimCertificate (D : AuthChanDomains) (hD : D.Efficient) :
    PPTCertificate (authChannelSim D)
      (WordInterface.net authIdealNetPort) (WordInterface.net authChannelRealNetPort) :=
  let ℓ := Classical.choose hD.dom_length
  let rate (p : PPTParam 2) := 8 * p.secParam + 38 * ℓ.eval p.secParam + 89
  let qlen (w : List Bool) :=
    (authChannelRealNetPort.query (authChannelRealNetPort.queryDecoder.decode w)).length + 1
  have hrate : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) rate :=
    polyBounded_authChannelSim_rate ℓ
  have hqlen : PolyBounded List.length qlen :=
    authChannelRealNetPort.queryDecoder.computableInPolyTime.encoding_comp.polyBounded_length.add
      (.const 1)
  { codec _ _ := authChanSimCodec
    init := isPPTOn_authChannelSim_init D
    handle := isOraclePPTOn_authChannelSim_handle hD
    normalize := WordCodec.computable_normalize_ofDecoder authChanSimStateDecoder
    growth p w := rate p * qlen w
    growth_poly := (hrate.comp (by growth_poly)).mul (hqlen.comp (by growth_poly))
    preserve p req s result hresult := by
      unfold wordHandle at hresult
      dsimp only at hresult
      obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      let s₀ : AuthChanSimState := s
      have hy : y ∈ OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound
            (((authChannelSim D p.secParam p.corrupted).handle
              (authChannelRealNetPort.queryDecoder.decode req.2)).run s₀)) :=
        (authChanSimCodec.decode_enc s₀) ▸ hy0
      exact (authChannelSim_step_bounds D (Classical.choose_spec hD.dom_length) p
        (authChannelRealNetPort.queryDecoder.decode req.2) s₀ y hy).2 }

/-- Library infrastructure (no cited result): `authChannelSim D` is uniform strict PPT over
`authIdealNetPort` and `authChannelRealNetPort` under `AuthChanDomains.Efficient D` (#1212, #5293,
#8377). -/
theorem isPPT_authChannelSim (D : AuthChanDomains) (hD : D.Efficient) :
    (authChannelSim D).IsPPT authIdealNetPort authChannelRealNetPort :=
  ⟨authChannelSimCertificate D hD⟩

/-- Library infrastructure (no cited result): composing `authChannelSim D` with any
`SteadyAdversaryAdmissible authChannelRealNetPort control` adversary `A` yields a uniform strict-PPT
ideal adversary `compSim (authChannelSim D) A` over `authIdealNetPort` and `control` via
`PPTCertificate.isPPT_comp_of_steady` (#1212, #5293, #8377). -/
theorem isPPT_compSim_authChannelSim (D : AuthChanDomains) (hD : D.Efficient) {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : SteadyAdversaryAdmissible authChannelRealNetPort control A) :
    (compSim (authChannelSim D) A).IsPPT authIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hD.dom_length
  obtain ⟨c, d, hcd⟩ := (polyBounded_authChannelSim_rate ℓ).exists_le
  let K (p : PPTParam 2) := c * ((encPPTParam 2 p).length + 1) ^ d
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by polytime
  refine a.isPPT_comp_of_steady (authChannelSimCertificate D hD) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  have h := authChannelSim_step_bounds D hℓ p q s y hy
  have hmul := Nat.mul_le_mul_right ((authChannelRealNetPort.query q).length + 1) (hcd p)
  exact ⟨h.1.trans (Nat.add_le_add_left hmul _), h.2.trans (Nat.add_le_add_left hmul _)⟩

end Cslib.Crypto.Protocols.UC
