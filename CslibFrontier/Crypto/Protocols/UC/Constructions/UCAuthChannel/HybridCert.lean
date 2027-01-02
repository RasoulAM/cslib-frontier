/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT, request-cost, and call-budget certificates for `authChannelProtocol`

This module certifies the hybrid protocol `authChannelProtocol D`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean`) in the uniform
strict-PPT word model (`HybridProtocol.IsPPT`), bounds its per-activation outgoing
`WordInterface.requestCost` (`Machine.IsRequestCostBounded`) toward `sigPartyPort`, and proves the
pull-model total-call and external-query budgets for `authChannelProtocol D` composed with
`sigProtocol S` and its simulator `compSim (authChannelSim D) (hybridSim (sigSim S))`, reusing the
domain-normalization and state-length lemmas of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Certificates.lean` (`#5293`).
All results are original library infrastructure consumed by
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/TypedPush.lean`.

## Model boundary

Two fixed parties, one message, static corruption, pull-based uniform strict-PPT word model with
embedded non-replaceable key registration `fauth D.key`; no equivalence to interactive Turing
machine UC ([Canetti2004], [Canetti2020]) is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_authChannelProtocol`: `authChannelProtocol D` is uniform strict
  PPT over `authPartyPort`, `authChanRawPort`, and `sigPartyPort` under `D.Efficient`.
* `Cslib.Crypto.Protocols.UC.isRequestCostBounded_authChannelProtocol`: every activation of
  `authChannelProtocol D` has polynomially bounded `WordInterface.requestCost` into `sigPartyPort`
  under a polynomial message- and key-domain word-length bound.
* `Cslib.Crypto.Protocols.UC.isBounded_compose_authChannel`: composing `authChannelProtocol D` with
  a subroutine protocol whose party activations use `0` calls preserves its `t`-call budget.
* `Cslib.Crypto.Protocols.UC.isBounded_authChannelSigProtocol`,
  `Cslib.Crypto.Protocols.UC.isBounded_authChannelSigSim`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_authChannelSigSim`: concrete total-call and
  external-query budgets for `compose (authChannelProtocol D) (sigProtocol S)` and
  `compSim (authChannelSim D) (hybridSim (sigSim S))`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239, August 15, 2004 revision): background context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section Cert

private abbrev authChanCodec : WordCodec AuthChanState :=
  WordCodec.ofDecoder authChanStateDecoder

private abbrev AuthHybI := WordInterface.protocol authPartyPort authChanRawPort

private structure AuthHybArg where
  param : PPTParam 2
  channel : Unit ⊕ Unit
  word : List Bool
  state : List Bool

noncomputable section

private enc_structure encAuthHybArg : AuthHybArg where
  param : (encPPTParam 2),
  channel : (encFinite (Unit ⊕ Unit)),
  word : encBits,
  state : encBits

end

attribute [local fun_prop] encAuthHybArg_param_polyTime encAuthHybArg_channel_polyTime
  encAuthHybArg_word_polyTime encAuthHybArg_state_polyTime encAuthHybArg_mk_polyTime

private def authNetTag : AuthChanNetQ → Fin 5 :=
  Sum.elim (fun _ => 0) fun w =>
    (AuthWireQ.equivSum w).elim (fun _ => 1)
      (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 4)))

private def authNetReg : AuthChanNetQ → RoutedNetQ 2 AuthInput AuthBackdoor :=
  Sum.elim id fun _ => .inr .leak

private def authNetPair : AuthChanNetQ → List Bool × List Bool :=
  Sum.elim (fun _ => ([], [])) fun w =>
    (AuthWireQ.equivSum w).elim (fun _ => ([], [])) (Sum.elim id fun _ => ([], []))

private def sigOutKey (r : Option SigOutput) : Option (List Bool) :=
  r.elim none encSigOutput_key_payload?

private def sigOutSig (r : Option SigOutput) : Option (List Bool) :=
  r.elim none encSigOutput_signature_payload?

private def sigOutVer (r : Option SigOutput) : Option Bool :=
  r.elim none encSigOutput_verified_payload?

@[local fun_prop]
private theorem computable_authWireEquiv :
    ComputableInPolyTime AuthWireQ.equivSum authWirePort.query
      (encSum encUnit (encSum encWirePair (encSum encUnit encUnit))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_authInputEquiv :
    ComputableInPolyTime AuthInput.equivOption authIn.query (encSilentOption encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_sigOutKey :
    ComputableInPolyTime sigOutKey sigPartyPort.reply (encSilentOption encBits) := by
  realize_ppt [sigOutKey, sigPartyPort, WordPort.party, sigIOPort, WordPort.ofDecoder]

@[local fun_prop]
private theorem computable_sigOutSig :
    ComputableInPolyTime sigOutSig sigPartyPort.reply (encSilentOption encBits) := by
  realize_ppt [sigOutSig, sigPartyPort, WordPort.party, sigIOPort, WordPort.ofDecoder]

@[local fun_prop]
private theorem computable_sigOutVer :
    ComputableInPolyTime sigOutVer sigPartyPort.reply (encSilentOption encBool) := by
  realize_ppt [sigOutVer, sigPartyPort, WordPort.party, sigIOPort, WordPort.ofDecoder]

@[local fun_prop]
private theorem computable_authNetTag :
    ComputableInPolyTime authNetTag authChanRawPort.query (encFinite (Fin 5)) := by
  realize_ppt [authNetTag, authChanRawPort, WordPort.sum]

@[local fun_prop]
private theorem computable_authNetReg :
    ComputableInPolyTime authNetReg authChanRawPort.query authIdealNetPort.query := by
  realize_ppt [authNetReg, authChanRawPort, WordPort.sum]

@[local fun_prop]
private theorem computable_authNetPair :
    ComputableInPolyTime authNetPair authChanRawPort.query encWirePair := by
  realize_ppt [authNetPair, authChanRawPort, WordPort.sum, encWirePair]

@[local fun_prop]
private theorem computable_authChanRawReply_inl :
    ComputableInPolyTime (Sum.inl : _ → AuthChanNetR)
      authIdealNetPort.reply authChanRawPort.reply := by
  realize_ppt [authChanRawPort, WordPort.sum]

@[local fun_prop]
private theorem computable_authChanRawReply_inr :
    ComputableInPolyTime (Sum.inr : _ → AuthChanNetR)
      authWirePort.reply authChanRawPort.reply := by
  realize_ppt [authChanRawPort, WordPort.sum]

private abbrev sigCall (lim : ℕ) (q : Fin 2 × SigInput) :=
  ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) lim (queryNet q)

private def authHybPartyProg (D : AuthChanDomains) (x : AuthHybArg) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let q := authPartyPort.queryDecoder.decode x.word
  let s := authChanCodec.decode x.state
  let pc := s.clean D x.param.secParam
  let u := AuthInput.equivOption q.2
  if q.1 ∈ x.param.corrupted then pure (authPartyPort.reply none, authChanCodec.enc s)
  else if q.1 == 0 then
    if u.isSome && pc.pending.isNone && D.msg x.param.secParam (u.getD []) then do
      let _ ← sigCall x.param.replyBound ((0 : Fin 2), .keyGen)
      pure (authPartyPort.reply none, authChanCodec.enc { pc with pending := some (u.getD []) })
    else pure (authPartyPort.reply none, authChanCodec.enc pc)
  else pure (authPartyPort.reply (if u.isSome then none else pc.latched), authChanCodec.enc pc)

private def authHybNetProg (D : AuthChanDomains) (t : Fin 5) (x : AuthHybArg) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let pc := (authChanCodec.decode x.state).clean D x.param.secParam
  let nq := authChanRawPort.queryDecoder.decode x.word
  let rNone := authChanRawPort.reply (.inr none)
  match t with
  | 0 =>
    let res := authRouted D.key x.param.corrupted (authNetReg nq) pc.reg
    pure (authChanRawPort.reply (.inl res.1), authChanCodec.enc { pc with reg := res.2 })
  | 1 => pure (authChanRawPort.reply (.inr pc.wire), authChanCodec.enc pc)
  | 2 =>
    let ms := authNetPair nq
    let pk := pc.reg.slot.read
    if (1 : Fin 2) ∈ x.param.corrupted then pure (rNone, authChanCodec.enc pc)
    else if pk.isSome && pc.latched.isNone && pc.candidate.isNone &&
        D.msg x.param.secParam ms.1 then do
      let _ ← sigCall x.param.replyBound ((1 : Fin 2), .verify (pk.getD []) ms.1 ms.2)
      pure (rNone, authChanCodec.enc { pc with candidate := some ms.1 })
    else pure (rNone, authChanCodec.enc pc)
  | 3 =>
    let m := pc.pending.getD []
    if (0 : Fin 2) ∈ x.param.corrupted then pure (rNone, authChanCodec.enc pc)
    else if pc.pending.isSome then
      if pc.keyed then
        if pc.wire.isNone then do
          let r ← sigCall x.param.replyBound ((0 : Fin 2), .pollSign)
          let s' := (sigOutSig r).elim pc fun σ =>
            if D.sig x.param.secParam σ then { pc with wire := some (m, σ) } else pc
          pure (rNone, authChanCodec.enc s')
        else pure (rNone, authChanCodec.enc pc)
      else do
        let r ← sigCall x.param.replyBound ((0 : Fin 2), .pollKey)
        if (sigOutKey r).isSome then do
          let _ ← sigCall x.param.replyBound ((0 : Fin 2), .sign m)
          pure (rNone, authChanCodec.enc (pc.register D ((sigOutKey r).getD [])))
        else pure (rNone, authChanCodec.enc pc)
    else pure (rNone, authChanCodec.enc pc)
  | 4 =>
    if (1 : Fin 2) ∈ x.param.corrupted then pure (rNone, authChanCodec.enc pc)
    else if pc.candidate.isSome && pc.latched.isNone then do
      let r ← sigCall x.param.replyBound ((1 : Fin 2), .pollVerify)
      let s' := (sigOutVer r).elim pc fun b =>
        if b then { pc with latched := some (pc.candidate.getD []), candidate := none }
        else { pc with candidate := none }
      pure (rNone, authChanCodec.enc s')
    else pure (rNone, authChanCodec.enc pc)

private theorem isOraclePPTOn_authHybPartyProg {D : AuthChanDomains} (hD : D.Efficient) :
    IsOraclePPTOn encAuthHybArg (encProd encBits encBits) (authHybPartyProg D) := by
  have _ := computable_authChanClean hD.msg_poly hD.key_poly hD.sig_poly
  have _ := hD.msg_poly
  realize_ppt [authHybPartyProg, sigCall, authPartyPort, WordPort.party]

private theorem isOraclePPTOn_authHybNetProg {D : AuthChanDomains} (hD : D.Efficient) (t : Fin 5) :
    IsOraclePPTOn encAuthHybArg (encProd encBits encBits) (authHybNetProg D t) := by
  have _ := computable_authChanClean hD.msg_poly hD.key_poly hD.sig_poly
  have _ := hD.msg_poly
  have _ := hD.sig_poly
  have _ := computable_authRouted hD.key_poly
  have _ := computable_authSlot_read
  have _ := computable_authRegSend hD.key_poly
  fin_cases t
  · realize_ppt [authHybNetProg]
  · realize_ppt [authHybNetProg, authChanRawPort, WordPort.sum, authWirePort, WordPort.ofDecoder]
  · realize_ppt [authHybNetProg, sigCall, sigPartyPort, WordPort.party, sigIOPort,
      WordPort.ofDecoder]
  · realize_ppt [authHybNetProg, sigCall, AuthChanState.register, sigPartyPort, WordPort.party,
      sigIOPort, WordPort.ofDecoder]
  · realize_ppt [authHybNetProg, sigCall]

private theorem authHybPartyProg_eq (D : AuthChanDomains) (x : AuthHybArg) :
    authHybPartyProg D x = wordHandle (authChannelProtocol D) (WordInterface.net sigPartyPort)
      AuthHybI (fun _ _ => authChanCodec) x.param (.inl (), x.word) x.state := by
  change authHybPartyProg D x = (fun r => (authPartyPort.reply r.1, authChanCodec.enc r.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
      (((authChannelProtocol D x.param.secParam x.param.corrupted).handle
        (.inl (authPartyPort.queryDecoder.decode x.word))).run (authChanCodec.decode x.state))
  dsimp only [authHybPartyProg, sigCall]
  rcases authPartyPort.queryDecoder.decode x.word with ⟨i, u⟩
  dsimp only [authChannelProtocol, StateT.run]
  by_cases hi : i ∈ x.param.corrupted
  · simp only [hi, ↓reduceIte]
    rfl
  · rcases eq_or_ne i 0 with rfl | h0
    · cases u <;> simp only [hi, ↓reduceIte, beq_self_eq_true, AuthInput.equivOption,
        Equiv.coe_fn_mk, AuthChanState.onSend, AuthChanState.fresh, Option.isSome_none,
        Option.isSome_some, Option.getD_some, Bool.false_and, Bool.true_and,
        Bool.false_eq_true] <;> first | rfl | (split_ifs <;> rfl)
    · cases u <;> simp only [hi, h0, ↓reduceIte, beq_iff_eq, AuthInput.equivOption,
        Equiv.coe_fn_mk, AuthChanState.output, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true] <;> rfl

private theorem authChannelProtocol_handle_reg (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (aq : RoutedNetQ 2 AuthInput AuthBackdoor) (s : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inr (.inl aq))).run s =
      pure (Sum.inl (authRouted D.key C aq (s.clean D κ).reg).1,
        { s.clean D κ with reg := (authRouted D.key C aq (s.clean D κ).reg).2 }) := by
  change (fun y => ((Sum.inl y.1 : AuthChanNetR), { s.clean D κ with reg := y.2 })) <$>
    ProbOracleComp.sample (((fauth D.key).routedStep C aq).run (s.clean D κ).reg) = _
  rw [fauth_routedStep_run]
  rfl

private theorem authHyb_senderTick_eq (D : AuthChanDomains) (x : AuthHybArg) :
    authHybNetProg D 3 x = (fun r => (authChanRawPort.reply r.1, authChanCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
        (((authChannelProtocol D x.param.secParam x.param.corrupted).handle
          (.inr (.inr .tickSender))).run (authChanCodec.decode x.state)) := by
  dsimp only [authHybNetProg, sigCall, authChannelProtocol, StateT.run, AuthWireQ.party,
    AuthChanState.onWire, AuthChanState.senderTick, AuthChanState.wireReply]
  by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted
  · simp only [h0, ↓reduceIte]
    rfl
  · cases ((authChanCodec.decode x.state).clean D x.param.secParam).pending with
    | none =>
      simp only [h0, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      rfl
    | some m =>
      simp only [h0, ↓reduceIte, Option.isSome_some, Option.getD_some]
      split_ifs <;> first
        | rfl
        | (simp only [SigScript.program, ProbOracleComp.lowerWith_map,
              ProbOracleComp.lowerWith_bind, map_bind, queryNet]
           exact bind_congr fun r => by rcases r with _ | (_ | _ | _) <;> rfl)

private theorem authHybNetProg_eq (D : AuthChanDomains) (x : AuthHybArg) :
    authHybNetProg D (authNetTag (authChanRawPort.queryDecoder.decode x.word)) x =
      wordHandle (authChannelProtocol D) (WordInterface.net sigPartyPort)
        AuthHybI (fun _ _ => authChanCodec) x.param (.inr (), x.word) x.state := by
  change authHybNetProg D (authNetTag (authChanRawPort.queryDecoder.decode x.word)) x =
    (fun r => (authChanRawPort.reply r.1, authChanCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.param.replyBound
        (((authChannelProtocol D x.param.secParam x.param.corrupted).handle
          (.inr (authChanRawPort.queryDecoder.decode x.word))).run (authChanCodec.decode x.state))
  rcases hq : authChanRawPort.queryDecoder.decode x.word with aq | (_ | ⟨m, σ⟩ | _ | _)
  · rw [authChannelProtocol_handle_reg]
    simp only [authHybNetProg, hq, authNetTag, authNetReg, Sum.elim_inl, id_eq]
    rfl
  · dsimp only [authHybNetProg, authNetTag, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr,
      Sum.elim_inl, authChannelProtocol, StateT.run, AuthWireQ.party, AuthChanState.onWire,
      AuthChanState.wireReply]
    by_cases h1 : (1 : Fin 2) ∈ x.param.corrupted <;> simp only [h1, ↓reduceIte] <;> rfl
  · dsimp only [authHybNetProg, sigCall, authNetTag, AuthWireQ.equivSum, Equiv.coe_fn_mk,
      Sum.elim_inr, Sum.elim_inl, authChannelProtocol, StateT.run, AuthWireQ.party,
      AuthChanState.onWire, AuthChanState.onDeliver, AuthChanState.wireReply]
    by_cases h1 : (1 : Fin 2) ∈ x.param.corrupted <;>
      cases ((authChanCodec.decode x.state).clean D x.param.secParam).reg.slot.read <;>
      simp only [hq, authNetPair, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
        id_eq, h1, ↓reduceIte, Option.isSome_none, Option.isSome_some, Option.getD_some,
        Bool.false_and, Bool.true_and, Bool.false_eq_true] <;>
      first | rfl | (split_ifs <;> rfl)
  · exact authHyb_senderTick_eq D x
  · dsimp only [authHybNetProg, sigCall, authNetTag, AuthWireQ.equivSum, Equiv.coe_fn_mk,
      Sum.elim_inr, authChannelProtocol, StateT.run, AuthWireQ.party, AuthChanState.onWire,
      AuthChanState.receiverTick, AuthChanState.wireReply]
    by_cases h1 : (1 : Fin 2) ∈ x.param.corrupted <;>
      cases ((authChanCodec.decode x.state).clean D x.param.secParam).candidate <;>
      simp only [h1, ↓reduceIte, Option.isSome_none, Option.isSome_some, Option.getD_some,
        Bool.false_and, Bool.true_and, Bool.false_eq_true] <;> first
        | rfl
        | (split_ifs <;> first
            | rfl
            | (simp only [SigScript.program, ProbOracleComp.lowerWith_map,
                  ProbOracleComp.lowerWith_bind, map_bind, queryNet]
               exact bind_congr fun r => by rcases r with _ | (_ | _ | (_ | _)) <;> rfl))

private def sigScriptAll {σ : Type} (P : σ → Prop) : SigScript σ → Prop
  | .done s => P s
  | .call _ next => ∀ r, sigScriptAll P (next r)

private theorem sigScriptAll_support {σ : Type} {P : σ → Prop} {lim : ℕ} (i : Fin 2)
    (t : SigScript σ) (ht : sigScriptAll P t) :
    ∀ s' ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) lim (t.program i)), P s' := by
  induction t with
  | done _ =>
    intro s' hs'
    simp only [SigScript.program, ProbOracleComp.lowerWith_pure] at hs'
    exact (OracleComp.eq_of_mem_supportWith_pure hs') ▸ ht
  | call _ _ ih =>
    intro s' hs'
    simp only [SigScript.program, ProbOracleComp.lowerWith_bind] at hs'
    supp_cases hs' with ⟨r, -, hs''⟩
    exact ih r (ht r) s' hs''

private abbrev sigEmpty : SigState := { signerCorrupt := false }

private theorem senderTick_all_isClean {D : AuthChanDomains} {κ : ℕ} {pc : AuthChanState}
    (hpc : pc.IsClean D κ) : sigScriptAll (AuthChanState.IsClean D κ) (pc.senderTick D κ) := by
  dsimp only [AuthChanState.senderTick]
  cases hp : pc.pending with
  | none => exact hpc
  | some m =>
    split_ifs
    · rintro (_ | (_ | σ | _)) <;> first
        | simpa only [sigScriptAll, hp] using
            AuthMove.isClean (C := ∅) hpc (AuthMove.wire (e := sigEmpty) m σ hp)
        | exact hpc
    · exact hpc
    · rintro (_ | (pk | _ | _)) <;> first
        | exact fun _ => AuthMove.isClean (C := ∅) hpc
            (AuthMove.keyed (e := { sigEmpty with vk := some pk }) m pk hp rfl)
        | exact hpc

private theorem onWire_all_isClean {D : AuthChanDomains} {κ : ℕ} {pc : AuthChanState}
    (hpc : pc.IsClean D κ) (w : AuthWireQ) :
    sigScriptAll (AuthChanState.IsClean D κ) (pc.onWire D κ w) := by
  cases w with
  | read => exact hpc
  | tickSender => exact senderTick_all_isClean hpc
  | deliver m σ =>
    dsimp only [AuthChanState.onWire, AuthChanState.onDeliver]
    cases hr : pc.reg.slot.read with
    | none => exact hpc
    | some pk =>
      split_ifs with hc
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        obtain ⟨⟨-, hcn⟩, hmd⟩ := hc
        exact fun _ => AuthMove.isClean (C := ∅) hpc
          (AuthMove.deliver (e := sigEmpty) pk m σ hr hcn hmd)
      · exact hpc
  | tickReceiver =>
    dsimp only [AuthChanState.onWire, AuthChanState.receiverTick]
    cases hc : pc.candidate with
    | none => exact hpc
    | some m =>
      split_ifs with hl
      · rintro (_ | (_ | _ | (_ | _))) <;> first
          | exact AuthMove.isClean (C := ∅) hpc
              (AuthMove.reject (e := { sigEmpty with verifyOut := some false }) rfl)
          | exact AuthMove.isClean (C := ∅) hpc
              (AuthMove.accept (e := { sigEmpty with verifyOut := some true })
                (by simp) m hc (Option.isNone_iff_eq_none.mp hl) rfl)
          | exact hpc
      · exact hpc

private theorem authChannelProtocol_preserve {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (p : PPTParam 2) (q : (Fin 2 × AuthInput) ⊕ AuthChanNetQ) (s : AuthChanState)
    (y : protocolSpec 2 AuthInput (List Bool) AuthChanNetQ AuthChanNetR q × AuthChanState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort)
      p.replyBound (((authChannelProtocol D p.secParam p.corrupted).handle q).run s))) :
    (encAuthChanState y.2).length ≤
      (encAuthChanState s).length + (4 * p.secParam + 15 * ℓ.eval p.secParam + 26) := by
  have hpc := AuthChanState.clean_isClean D p.secParam s
  have finish : ∀ {s'}, s'.IsClean D p.secParam → (encAuthChanState s').length ≤
      (encAuthChanState s).length + (4 * p.secParam + 15 * ℓ.eval p.secParam + 26) :=
    fun hs' => (length_encAuthChanState_of_isClean hℓ hs').trans (Nat.le_add_left _ _)
  rcases q with ⟨i, x⟩ | aq | w
  · dsimp only [authChannelProtocol, StateT.run] at hy
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte, ProbOracleComp.lowerWith_pure] at hy
      exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
    · by_cases h0 : i = 0
      · subst h0
        simp only [hi, ↓reduceIte, ProbOracleComp.lowerWith_map] at hy
        supp_cases hy with ⟨s', hs', rfl⟩
        refine finish (sigScriptAll_support 0 _ ?_ s' hs')
        cases x with
        | recv => exact hpc
        | send m =>
          dsimp only [AuthChanState.onSend, AuthChanState.fresh]
          split_ifs with hm
          · exact fun _ => ⟨hpc.param, hpc.key, fun _ hm' =>
              Option.some.inj hm' ▸ (Bool.and_eq_true _ _ |>.mp hm).2,
              hpc.wire, hpc.candidate, hpc.latched⟩
          · exact hpc
      · simp only [hi, h0, ↓reduceIte, ProbOracleComp.lowerWith_pure] at hy
        exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ finish hpc
  · rw [authChannelProtocol_handle_reg, ProbOracleComp.lowerWith_pure] at hy
    exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸
      finish (AuthMove.isClean hpc (AuthMove.reg (e := { signerCorrupt := false }) aq))
  · dsimp only [authChannelProtocol, StateT.run] at hy
    by_cases hw : w.party ∈ p.corrupted
    · simp only [hw, ↓reduceIte, ProbOracleComp.lowerWith_pure] at hy
      exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ finish hpc
    · simp only [hw, ↓reduceIte, ProbOracleComp.lowerWith_map] at hy
      supp_cases hy with ⟨s', hs', rfl⟩
      exact finish (sigScriptAll_support w.party _ (onWire_all_isClean hpc w) s' hs')

private theorem polyBounded_domEval (ℓ : Polynomial ℕ) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => ℓ.eval x.1.secParam) :=
  PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
    (by growth_poly)

/-- Library infrastructure (no cited result): under `AuthChanDomains.Efficient D`, the hybrid
protocol `authChannelProtocol D` is uniform strict PPT over `authPartyPort`, `authChanRawPort`, and
`sigPartyPort` (`#8377`, `#5293`). -/
theorem isPPT_authChannelProtocol (D : AuthChanDomains) (hD : D.Efficient) :
    (authChannelProtocol D).IsPPT authPartyPort authChanRawPort sigPartyPort := by
  obtain ⟨ℓ, hℓ⟩ := hD.dom_length
  have hell := polyBounded_domEval ℓ
  have hparty := (isOraclePPTOn_authHybPartyProg hD).congr fun x _ o t' =>
    congrArg (fun p => ProbOracleComp.runWith o p t') (authHybPartyProg_eq D x)
  have htag : ComputableInPolyTime
      (fun x : AuthHybArg => authNetTag (authChanRawPort.queryDecoder.decode x.word))
      encAuthHybArg (encFinite (Fin 5)) := by realize_ppt
  have hnet := (IsOraclePPTOn.finite_cases htag (isOraclePPTOn_authHybNetProg hD)).congr
    fun x _ o t' => congrArg (fun p => ProbOracleComp.runWith o p t') (authHybNetProg_eq D x)
  have hhandle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun x : AuthHybArg => x.channel)
    (branch := fun ch (x : AuthHybArg) => wordHandle (authChannelProtocol D)
      (WordInterface.net sigPartyPort) AuthHybI (fun _ _ => authChanCodec)
      x.param (ch, x.word) x.state) (by realize_ppt)
    fun | .inl () => hparty | .inr () => hnet
  refine ⟨{
    codec := fun _ _ => authChanCodec
    init := by
      change IsPPTOn (encPPTParam 2) encBits
        (fun p => pure (authChanCodec.enc ({ reg := { secParam := p.secParam } } : AuthChanState)))
      realize_ppt
    handle := hhandle.preprocess
      (prepare := fun (p, (ch, w), st) => (⟨p, ch, w, st⟩ : AuthHybArg))
      (by realize_ppt [encHandlerCall])
    normalize := WordCodec.computable_normalize_ofDecoder authChanStateDecoder
    growth := fun p _ => 4 * p.secParam + 15 * ℓ.eval p.secParam + 26
    growth_poly := by growth_poly [hell]
    preserve := fun p req s _ hres => by
      supp_cases hres [wordHandle] with ⟨y, hy, rfl⟩
      let s₀ : AuthChanState := s
      exact authChannelProtocol_preserve hℓ p (AuthHybI.decodeQuery req.1 req.2) s₀ y
        ((authChanCodec.decode_enc s₀) ▸ hy) }⟩

private theorem sigScript_call_requestCost {σ : Type} (i : Fin 2) (x : SigInput)
    (k : Option SigOutput → SigScript σ) {a b : ℕ} (hab : (encSigInput x).length + 6 + a ≤ b)
    (hk : ∀ r, OracleComp.IsCostBounded (WordInterface.net sigPartyPort).requestCost
      ((k r).program i) a) :
    OracleComp.IsCostBounded (WordInterface.net sigPartyPort).requestCost
      ((SigScript.call x k).program i) b := by
  have hi : (encFinEnum (Fin 2) i).length ≤ 2 := by fin_cases i <;> decide
  have hq : (sigPartyPort.query (i, x)).length =
      2 * (encFinEnum (Fin 2) i).length + 1 + (encSigInput x).length :=
    length_encProd (encFinEnum (Fin 2)) sigIOPort.query (i, x)
  refine ((OracleComp.IsCostBounded.query (Sum.inr (i, x))).bind hk).mono ?_
  dsimp only [WordInterface.requestCost, WordInterface.net, Sum.elim_inr]
  omega

private theorem onWire_requestCost {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {pc : AuthChanState} (hpc : pc.IsClean D κ) (w : AuthWireQ) :
    OracleComp.IsCostBounded (WordInterface.net sigPartyPort).requestCost
      ((pc.onWire D κ w).program w.party)
      (4 * ℓ.eval κ + (AuthHybI.request (.inr (.inr w))).length + 30) := by
  cases w with
  | read => exact .pure _ _
  | deliver m σ =>
    dsimp only [AuthChanState.onWire, AuthChanState.onDeliver, AuthWireQ.party]
    cases hr : pc.reg.slot.read with
    | none => exact .pure _ _
    | some pk =>
      split_ifs with hc
      · have hpk : pk.length ≤ ℓ.eval κ := by
          dsimp only [AuthSlot.read] at hr
          split_ifs at hr
          exact hℓ _ pk (.inr (hpc.key pk hr))
        have hm : m.length ≤ ℓ.eval κ := hℓ _ m (.inl (Bool.and_eq_true _ _ |>.mp hc).2)
        have hv : (encSigInput (.verify pk m σ)).length ≤
            2 * pk.length + 2 * m.length + σ.length + 10 := by
          change (encProd encBits (encProd encBits encBits) (pk, m, σ)).length + 5 ≤ _
          enc_len
        have hσ : σ.length ≤ (AuthHybI.request (.inr (.inr (.deliver m σ)))).length := by
          change σ.length ≤ (encProd encBits encBits (m, σ)).length + 3
          enc_len
        exact sigScript_call_requestCost 1 (.verify pk m σ) _ (a := 0) (by omega)
          fun _ => .pure _ 0
      · exact .pure _ _
  | tickSender =>
    dsimp only [AuthChanState.onWire, AuthChanState.senderTick, AuthWireQ.party]
    cases hp : pc.pending with
    | none => exact .pure _ _
    | some m =>
      have hm : m.length ≤ ℓ.eval κ := hℓ _ m (.inl (hpc.pending m hp))
      split_ifs
      · have hlen : (encSigInput .pollSign).length = 4 := rfl
        exact sigScript_call_requestCost 0 .pollSign _ (a := 0) (by omega) fun r => by
          rcases r with _ | (_ | _ | _) <;> exact .pure _ 0
      · exact .pure _ _
      · have hlen : (encSigInput .pollKey).length = 2 := rfl
        refine sigScript_call_requestCost 0 .pollKey _ (a := ℓ.eval κ + 12) (by omega) fun r => ?_
        rcases r with _ | (pk | _ | _)
        · exact .pure _ _
        · have hs : (encSigInput (.sign m)).length = m.length + 3 := rfl
          exact sigScript_call_requestCost 0 (.sign m) _ (a := 0) (by omega) fun _ => .pure _ 0
        · exact .pure _ _
        · exact .pure _ _
  | tickReceiver =>
    dsimp only [AuthChanState.onWire, AuthChanState.receiverTick, AuthWireQ.party]
    cases pc.candidate with
    | none => exact .pure _ _
    | some _ =>
      split_ifs
      · have hlen : (encSigInput .pollVerify).length = 5 := rfl
        exact sigScript_call_requestCost 1 .pollVerify _ (a := 0) (by omega) fun r => by
          rcases r with _ | (_ | _ | (_ | _)) <;> exact .pure _ 0
      · exact .pure _ _

/-- Library infrastructure (no cited result): whenever all message and key words admitted by `D.msg`
and `D.key` at security parameter `κ` have length bounded by a polynomial in `κ`, every activation
of `authChannelProtocol D` has polynomially bounded `WordInterface.requestCost` into `sigPartyPort`
(`#10521`, `#8377`). -/
theorem isRequestCostBounded_authChannelProtocol {D : AuthChanDomains}
    (hdom : ∃ ℓ : Polynomial ℕ, ∀ κ w, D.msg κ w ∨ D.key κ w → w.length ≤ ℓ.eval κ) :
    Machine.IsRequestCostBounded (authChannelProtocol D)
      (WordInterface.net sigPartyPort) (WordInterface.protocol authPartyPort authChanRawPort) := by
  obtain ⟨ℓ, hℓ⟩ := hdom
  have hell := polyBounded_domEval ℓ
  refine ⟨fun p w => 4 * ℓ.eval p.secParam + w.length + 30, by growth_poly [hell],
    fun p q (s : AuthChanState) => ?_⟩
  rcases q with ⟨i, x⟩ | aq | w
  · dsimp only [authChannelProtocol, StateT.run]
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte]
      exact .pure _ _
    · by_cases h0 : i = 0
      · subst h0
        simp only [hi, ↓reduceIte, OracleComp.isCostBounded_map_iff, AuthChanState.onSend]
        cases (s.clean D p.secParam).fresh D p.secParam x with
        | none => exact .pure _ _
        | some _ =>
          have hlen : (encSigInput .keyGen).length = 1 := rfl
          exact sigScript_call_requestCost 0 .keyGen _ (a := 0) (by omega) fun _ => .pure _ 0
      · simp only [hi, h0, ↓reduceIte]
        exact .pure _ _
  · rw [authChannelProtocol_handle_reg]
    exact .pure _ _
  · dsimp only [authChannelProtocol, StateT.run]
    by_cases hw : w.party ∈ p.corrupted
    · simp only [hw, ↓reduceIte]
      exact .pure _ _
    · simp only [hw, ↓reduceIte, OracleComp.isCostBounded_map_iff]
      exact onWire_requestCost hℓ (AuthChanState.clean_isClean D p.secParam s) w

private theorem isQueryBounded_runFrom_sigScript {NQ NR σ : Type}
    {M : Machine OracleSpec.empty (protocolSpec 2 SigInput SigOutput NQ NR)}
    (hM : ∀ p s, OracleComp.IsQueryBounded ((M.handle (.inl p)).run s) 0)
    (i : Fin 2) (t : SigScript σ) (s : M.State) :
    OracleComp.IsQueryBounded (M.runFrom (liftParty (t.program i)) s) 0 := by
  induction t generalizing s with
  | done _ => exact .pure _ 0
  | call x _ ih =>
    rw [SigScript.program]
    uc_norm
    exact ((hM (i, x) s).bind fun y => ih y.1 y.2).mono (by omega)

/-- Library infrastructure (no cited result): composing `authChannelProtocol D` with any signature
subroutine protocol `πSig` whose initialization and network activations make at most `t` calls and
whose party activations make `0` calls yields a `t`-call-bounded protocol. -/
theorem isBounded_compose_authChannel (D : AuthChanDomains) {NQ NR : Type}
    (πSig : Protocol 2 SigInput SigOutput NQ NR) (κ t : ℕ) (C : Finset (Fin 2))
    (hInit : (πSig κ C).init.IsQueryBounded t)
    (hParty : ∀ p s, OracleComp.IsQueryBounded (((πSig κ C).handle (.inl p)).run s) 0)
    (hNet : ∀ q s, OracleComp.IsQueryBounded (((πSig κ C).handle (.inr q)).run s) t) :
    (compose (authChannelProtocol D) πSig κ C).IsBounded t := by
  have hRP : ∀ p s, OracleComp.IsQueryBounded
      (((corruptRouter C (πSig κ C)).handle (.inl p)).run s) 0 := by
    rintro ⟨i, x⟩ s
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi]
      exact .pure _ 0
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hParty (i, x) s
  refine ⟨((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      hInit.bind fun _ => .pure _ 0).mono (by omega), ?_⟩
  rintro (⟨i, x⟩ | (aq | w) | sq) ⟨(p : AuthChanState), e⟩ <;>
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  · dsimp only [hybridWrap, hybridWrapWith, authChannelProtocol, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact .pure _ t
    · rcases eq_or_ne i 0 with rfl | h0
      · simp only [hi, ↓reduceIte]
        uc_norm
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_runFrom_sigScript hRP 0 _ e)).mono (Nat.zero_le t)
      · simp only [hi, h0, ↓reduceIte]
        exact .pure _ t
  · let p' : (authChannelProtocol D κ C).State := p
    change OracleComp.IsQueryBounded ((corruptRouter C (πSig κ C)).runFrom
      (liftParty ((Sum.inl <$> (authChannelProtocol D κ C).handle (.inr (.inl aq))).run p')) e) t
    rw [StateT.run_map]
    change OracleComp.IsQueryBounded ((corruptRouter C (πSig κ C)).runFrom
      (liftParty ((fun y => (Sum.inl y.1, y.2)) <$>
        ((authChannelProtocol D κ C).handle (.inr (.inl aq))).run p)) e) t
    rw [authChannelProtocol_handle_reg]
    uc_norm
    exact .pure _ t
  · let p' : (authChannelProtocol D κ C).State := p
    change OracleComp.IsQueryBounded ((corruptRouter C (πSig κ C)).runFrom
      (liftParty ((Sum.inl <$> (authChannelProtocol D κ C).handle (.inr (.inr w))).run p')) e) t
    rw [StateT.run_map]
    dsimp only [authChannelProtocol, StateT.run, p']
    by_cases hw : w.party ∈ C
    · simp only [hw, ↓reduceIte]
      uc_norm
      exact .pure _ t
    · simp only [hw, ↓reduceIte]
      uc_norm
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_runFrom_sigScript hRP w.party _ e)).mono (Nat.zero_le t)
  · dsimp only [hybridWrap, hybridWrapWith, StateT.lift, StateT.run]
    uc_norm
    rw [bind_pure_comp]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rcases sq with ⟨i, x⟩ | b
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        uc_norm
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hParty (i, x) e)).mono (Nat.zero_le t)
      · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact .pure _ t
    · rw [corruptRouter_handle_inr_inr]
      uc_norm
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hNet b e)

/-- Library infrastructure (no cited result): total-call budget `max qKG qSign` for
`compose (authChannelProtocol D) (sigProtocol S) κ C` from sampling budgets on `S.keyGen κ` and
`S.sign`. -/
theorem isBounded_authChannelSigProtocol (D : AuthChanDomains) (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) {qKG qSign : ℕ} (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign) :
    (compose (authChannelProtocol D) (sigProtocol S) κ C).IsBounded (max qKG qSign) := by
  refine isBounded_compose_authChannel D (sigProtocol S) κ (max qKG qSign) C ?_ ?_ ?_
  · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, sigHybrid, sigResource]
    simp only [pure_bind, bind_assoc]
    exact (hKG.bind fun _ => .pure _ 0).mono (by omega)
  · rintro ⟨_, _⟩ ⟨_, ⟨_, _⟩, _⟩
    dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, sigHybrid, sigResource, StateT.run]
    uc_norm
    exact .pure _ 0
  · rintro (_ | _ | _) ⟨sl, ⟨pk, sk⟩, reg⟩ <;>
      dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        Machine.comp, sigHybrid, sigResource, StateT.run]
    · cases sl.keyGenPending <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> uc_norm <;>
        exact .pure _ _
    · cases sl.pendingSign with
      | none =>
        uc_norm
        exact .pure _ _
      | some msg =>
        cases reg with
        | false =>
          uc_norm
          exact .pure _ _
        | true =>
          uc_norm
          dsimp only [StateT.run]
          simp only [↓reduceIte, bind_assoc, pure_bind]
          exact ((Machine.isQueryBounded_sample (hSign sk msg)).bind fun _ => .pure _ 0).mono
            (by omega)
    · rcases sl.pendingVerify with _ | ⟨_, _, _⟩ <;> uc_norm <;> exact .pure _ _

private theorem isCostBounded_hybridSim_sigSim (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (cS cQ sB : ℕ)
    (hSign : ∀ sk msg, OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (fun _ => cQ))
      (ProbOracleComp.sample
        (spec := netSpec (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR))
        (S.sign sk msg)) sB)
    (q : RoutedNetQ 2 AuthInput (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigNetQ))
    (keys : List Bool × List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (fun _ => cQ))
      (((hybridSim (In := AuthInput) (Out := List Bool) (NetQ := AuthChanNetQ)
        (NetR := AuthChanNetR) (sigSim S) κ C).handle q).run keys) (sB + 2 * cQ) := by
  have hq : ∀ rq : AuthChanRealQ, OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (fun _ => cQ))
      (queryNet (NetR := AuthChanRealR) rq) cQ := fun rq => .query (Sum.inr rq)
  rcases q with _ | _ | sq
  · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (hq _)).bind fun _ => .pure _ 0).mono
      (by omega)
  · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (hq _)).bind fun _ => .pure _ 0).mono
      (by omega)
  · have hstep : ∀ u : ℕ ⊕ RoutedNetQ 2 SigInput SigBackQ,
        OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (fun _ => cQ))
          (OracleComp.sumHandler
            (fun k => OracleComp.query
              (spec := probOracleSpec (netSpec AuthChanRealQ AuthChanRealR)) (Sum.inl k))
            (fun rq => subReply <$> queryNet (.inr (.inr rq))) u)
          (Sum.elim (fun _ => cS) (fun _ => cQ) u) := fun u => by
      rcases u with k | rq
      · exact .query (Sum.inl k)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hq _)
    refine OracleComp.IsCostBounded.interpret hstep ?_
    let k' : (sigSim S κ C).State := keys
    change OracleComp.IsCostBounded _
      (((fun r => Sum.inr (Sum.inr r)) <$> (sigSim S κ C).handle sq).run k') _
    rw [StateT.run_map]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    have hsq : ∀ rq : RoutedNetQ 2 SigInput SigBackQ, OracleComp.IsCostBounded
        (Sum.elim (fun _ => cS) (fun _ => cQ))
        (queryNet (NetR := RoutedNetR SigOutput SigBackR) rq) cQ := fun rq => .query (Sum.inr rq)
    rcases keys with ⟨pk, sk⟩
    rcases sq with _ | (_ | _ | _)
    · exact ((hsq _).bind fun _ => .pure _ 0).mono (by omega)
    · exact ((hsq _).bind fun _ => .pure _ 0).mono (by omega)
    · refine OracleComp.IsCostBounded.mono ?_ (show cQ + (sB + cQ) ≤ sB + 2 * cQ by omega)
      refine (hsq _).bind fun r => ?_
      rcases r with _ | (_ | (_ | msg) | _ | _) <;> first
        | exact ((hSign sk msg).bind fun _ => (hsq _).bind fun _ => .pure _ 0).mono (by omega)
        | exact .pure _ _
    · refine OracleComp.IsCostBounded.mono ?_ (show cQ + cQ ≤ sB + 2 * cQ by omega)
      refine (hsq _).bind fun r => ?_
      rcases r with _ | (_ | _ | (_ | ⟨_, _, _⟩) | _) <;> first
        | exact ((hsq _).bind fun _ => .pure _ 0).mono (by omega)
        | exact .pure _ _

/-- Library infrastructure (no cited result): total-call budget `max qKG (qSign + 6)` for
`compSim (authChannelSim D) (hybridSim (sigSim S)) κ C`. -/
theorem isBounded_authChannelSigSim (D : AuthChanDomains) (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) {qKG qSign : ℕ} (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign) :
    (compSim (authChannelSim D) (hybridSim (sigSim S)) κ C).IsBounded (max qKG (qSign + 6)) := by
  have hA : (authChannelSim D κ C).IsBounded 3 := by simpa using authChannelSim_polyBounded D κ C
  refine ⟨(hKG.bind fun _ => (OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0).mono
      (by omega), fun q ⟨keys, sA⟩ => ?_⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have hSamp : ∀ (c : ProbComp (List Bool)) {n : ℕ}, c.IsQueryBounded n →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 3))
        (ProbOracleComp.sample
          (spec := netSpec (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) c) n :=
    fun c => by
      induction c using OracleComp.induction with
      | pure a => exact fun _ => .pure a _
      | query_bind k cont ih =>
        intro n hc
        obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
        rw [ProbOracleComp.sample_freeMBind, ProbOracleComp.sample, OracleComp.substitute_query]
        refine ((OracleComp.IsCostBounded.query (Sum.inl k)).bind fun a =>
          ih a (show (cont a).IsQueryBounded (n - 1) from hk a)).mono ?_
        dsimp only [Sum.elim_inl]
        omega
  have hH := isCostBounded_hybridSim_sigSim S κ C 1 3 qSign
    (fun sk msg => hSamp _ (hSign sk msg)) q keys
  refine (OracleComp.IsCostBounded.run_interpret (fun u s => ?_) hH sA).mono (by omega)
  rcases u with k | rq
  · exact ((OracleComp.IsCostBounded.query (Sum.inl k)).bind fun _ => .pure _ 0).mono le_rfl
  · exact hA.2 rq s

/-- Every activation of `compSim (authChannelSim D) (hybridSim (sigSim S)) κ C` makes at most `6`
external queries to the routed network port of `fauth D.msg`, independent of the private-coin usage
of `S.keyGen` and `S.sign`. -/
theorem isExtQueryBounded_authChannelSigSim (D : AuthChanDomains) (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (compSim (authChannelSim D) (hybridSim (sigSim S)) κ C).IsExtQueryBounded 6 :=
  (show (hybridSim (In := AuthInput) (Out := List Bool) (NetQ := AuthChanNetQ)
      (NetR := AuthChanNetR) (sigSim S) κ C).IsExtQueryBounded 2 from
    isCostBounded_hybridSim_sigSim S κ C 0 1 0 fun _ _ =>
      ProbOracleComp.IsQueryBounded.sample _).comp
    (show (authChannelSim D κ C).IsBounded 3 by
      simpa using authChannelSim_polyBounded D κ C).isExtQueryBounded

end Cert

end Cslib.Crypto.Protocols.UC
