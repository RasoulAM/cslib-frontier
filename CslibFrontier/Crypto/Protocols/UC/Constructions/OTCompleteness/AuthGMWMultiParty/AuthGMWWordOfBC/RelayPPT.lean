/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiNetCases
import CslibFrontier.Tactic.RealizePPT

/-!
# Oracle-PPT Handlers of the Broadcast Relay and Single-Party Wrapper

The handlers of `authGMWBCRelay n cap` (for every fixed `n ≥ 1`) and `AuthGMWBCRelay.relayOne cap`
(at `n = 1`) are uniform strict oracle PPT over `authGMWRealNetPort n` and
`AuthGMWBCRelay.peekNetPort`, respectively (`#1212`). Both certificates are parametric in an
encoding `eB` of `MultiBCState n` for which `MultiBCState.onInput` and `MultiBCState.onBackdoor`
are polynomial-time computable (`fMultiBCWord_exists_computable_steps` provides one).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.encRelayState`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayStateDecoder`: codec of `AuthGMWBCRelayState n`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.encRelay1State`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relay1StateDecoder`: codec of `Relay1State`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.peekNetPort`: word port of `peekSim`'s control channel.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.encRelayCtx`: framed handler-input encoding.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.oppt_relayHandle`: `authGMWBCRelay` is oracle PPT.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.oppt_relayOneHandle`: `relayOne` is oracle PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability Turing.MultiTapeTM AuthGMWWordState

/-! ### State codecs and ports -/

/-- Framed binary encoding of `AuthGMWBCRelayState n` over an encoding `eB` of `MultiBCState n`:
`encProd` of `bc` (`eB`) and `view` (`encFinFn n (encPubState n)`). -/
enc_structure encRelayState (n : ℕ) (eB : MultiBCState n ↪ List Bool) :
    AuthGMWBCRelayState n where
  bc : eB,
  view : (encFinFn n (encPubState n))

/-- Total decoder for `encRelayState n eB` (`n ≥ 1`). -/
@[expose] def relayStateDecoder {n : ℕ} [NeZero n] {eB : MultiBCState n ↪ List Bool}
    (dB : Decoder eB) : Decoder (encRelayState n eB) :=
  (dB.pair (Decoder.finFn n (pubStateDecoder n))).map
    (fun ⟨bc, view⟩ => ⟨bc, view⟩) (fun s => (s.bc, s.view))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `Relay1State` over an encoding `eB` of `MultiBCState 1`: `encProd` of
`base` (`encRelayState 1 eB`) and `zeroInit` (`encBool`). -/
enc_structure encRelay1State (eB : MultiBCState 1 ↪ List Bool) : Relay1State where
  base : (encRelayState 1 eB),
  zeroInit : encBool

/-- Total decoder for `encRelay1State eB`. -/
@[expose] def relay1StateDecoder {eB : MultiBCState 1 ↪ List Bool} (dB : Decoder eB) :
    Decoder (encRelay1State eB) :=
  ((relayStateDecoder dB).pair Decoder.bool).map
    (fun ⟨base, z⟩ => ⟨base, z⟩) (fun s => (s.base, s.zeroInit))
    (fun _ => rfl) (fun _ => rfl)

/-- Word port for the control interface of `peekSim`: `authGMWIdealNetPort 1` on the left and
`authGMWRealNetPort 1` on the right. -/
noncomputable abbrev peekNetPort : WordPort PeekQ PeekR :=
  WordPort.sum (authGMWIdealNetPort 1) (authGMWRealNetPort 1)

/-- Encoding of a handler input: left-nested `encProd` of `((encPPTParam n, eS), eQ)` holding
parameters, state, and a query. -/
noncomputable abbrev encRelayCtx {S Q : Type} (n : ℕ) (eS : S ↪ List Bool) (eQ : Q ↪ List Bool) :
    ((PPTParam n × S) × Q) ↪ List Bool :=
  encProd (encProd (encPPTParam n) eS) eQ

@[local fun_prop]
private theorem computable_relay_view_apply {n : ℕ} {eB : MultiBCState n ↪ List Bool} {α : Type}
    {ea : α ↪ List Bool} {s : α → AuthGMWBCRelayState n} {i : α → Fin n}
    (hs : ComputableInPolyTime s ea (encRelayState n eB))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (s a).view (i a)) ea (encPubState n) :=
  ComputableInPolyTime.finFn_apply' (encRelayState_view_polyTime n eB hs) hi

/-- Encoding of `privateRead?` payloads (`syncVerify` or `sendOpen`). -/
private abbrev encPrivateRead (n : ℕ) :
    (AuthGMWSyncKey n ⊕ (Fin n × ℕ × Fin n)) ↪ List Bool :=
  encSum (encAuthGMWSyncKey n) (encAuthGMWOpenReady n)

/-- Encoding of `OpenProbe n` as a triple `(edge, iRole, rRole)` of unary `Fin` indices. -/
private abbrev encOpenProbe (n : ℕ) : OpenProbe n ↪ List Bool :=
  (Equiv.mk (fun p : OpenProbe n => (p.edge, p.iRole, p.rRole))
    (fun t => ⟨t.1, t.2.1, t.2.2⟩) (fun _ => rfl) (fun _ => rfl)).toEmbedding.trans
    (encProd (encFinEnum (Fin (pairCount n)))
      (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 2))))

/-! ### Query classification and heterogeneous-port helpers -/

variable {n : ℕ} {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}

private theorem computable_privateRead? {q : α → AuthGMWNetQ n}
    (hq : ComputableInPolyTime q ea (encAuthGMWNetQ n)) :
    ComputableInPolyTime (fun a => privateRead? (q a)) ea
      (encSilentOption (encPrivateRead n)) := by
  have hsync : ComputableInPolyTime
      (Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <|
        Sum.elim (fun _ => none) fun sk => some (.inl sk))
      (encAuthGMWNetQSyncPayload n) (encSilentOption (encPrivateRead n)) :=
    .sumElim (.const none) (.sumElim (.const none) (.sumElim (.const none) (by realize_ppt)))
  have htail : ComputableInPolyTime
      (Sum.elim (fun _ => none) <| Sum.elim (fun _ => none) <|
        Sum.elim (fun t => some (.inr t)) fun _ => none)
      (encAuthGMWNetQTailPayload n) (encSilentOption (encPrivateRead n)) :=
    .sumElim (.const none) (.sumElim (.const none) (.sumElim (by realize_ppt) (.const none)))
  have hpay : ComputableInPolyTime _ (encAuthGMWNetQPayload n)
      (encSilentOption (encPrivateRead n)) :=
    .sumElim (.const none) (.sumElim (.const none) (hsync.sumElim htail))
  have hto : ComputableInPolyTime (fun a => authGMWNetQEquiv n (q a)) ea
      (encAuthGMWNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases q a <;> rfl

private theorem computable_isInitZero {q : α → AuthGMWNetQ n}
    (hq : ComputableInPolyTime q ea (encAuthGMWNetQ n)) :
    ComputableInPolyTime (fun a => isInitZero (q a)) ea encBool := by
  have hwire : ComputableInPolyTime (Sum.elim (fun _ => true) fun _ => false)
      (encAuthGMWNetQWirePayload n) encBool :=
    .sumElim (.const true) (.const false)
  have hpay : ComputableInPolyTime _ (encAuthGMWNetQPayload n) encBool :=
    hwire.sumElim (.const false)
  have hto : ComputableInPolyTime (fun a => authGMWNetQEquiv n (q a)) ea
      (encAuthGMWNetQPayload n) := hq.of_enc_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases q a <;> rfl

private theorem computable_openProbe? {i r : α → Fin n}
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hr : ComputableInPolyTime r ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => openProbe? (i a) (r a)) ea
      (encSilentOption (encOpenProbe n)) :=
  (ComputableInPolyTime.of_finite (encIn := encProd (encFinEnum (Fin n)) (encFinEnum (Fin n)))
    (fun p : Fin n × Fin n => openProbe? p.1 p.2)).comp (hi.prod hr)

private theorem computable_openProbe_fields {pr : α → OpenProbe n}
    (hpr : ComputableInPolyTime pr ea (encOpenProbe n)) :
    ComputableInPolyTime (fun a => (pr a).edge) ea (encFinEnum (Fin (pairCount n))) ∧
    ComputableInPolyTime (fun a => (pr a).iRole) ea (encFinEnum (Fin 2)) ∧
    ComputableInPolyTime (fun a => (pr a).rRole) ea (encFinEnum (Fin 2)) := by
  have ht : ComputableInPolyTime (fun a => ((pr a).edge, (pr a).iRole, (pr a).rRole)) ea
      (encProd (encFinEnum (Fin (pairCount n)))
        (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 2)))) := hpr.of_enc_eq fun _ => rfl
  have h2 := ht.snd'
  exact ⟨ht.fst', h2.fst', h2.snd'⟩

private theorem oppt_map {ι β δ : Type} {E : ι → Type} (I : WordInterface E)
    {eb : β ↪ List Bool} {ed : δ ↪ List Bool} {g : β → δ}
    {prog : α → ProbOracleComp E β}
    (h : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith I (lim a) (prog a))
    (hg : ComputableInPolyTime g eb ed) :
    IsOraclePPTOn ea ed fun a => ProbOracleComp.lowerWith I (lim a) (g <$> prog a) :=
  (h.map hg).of_eq fun _ => (ProbOracleComp.lowerWith_map _ _ _ _).symm

private theorem oppt_netCall_bind {NQ NR M : Type} (port : WordPort NQ NR)
    {eM : M ↪ List Bool} {unwrap : NR → M} {q : α → NQ}
    {k : α → M → ProbOracleComp (netSpec NQ NR) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hunwrap : ComputableInPolyTime unwrap port.reply eM)
    (hk : IsOraclePPTOn (encProd ea eM) ec fun p =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a)
        ((unwrap <$> queryNet (NetR := NR) (q a)) >>= k a) := by
  let I := WordInterface.net port
  have hdec := (hunwrap.comp port.replyDecoder.computableInPolyTime).comp
    (ComputableInPolyTime.snd ea encBits)
  have hprep : ComputableInPolyTime (fun p : α × List Bool =>
      (p.1, unwrap (port.replyDecoder.decode p.2))) (encProd ea encBits) (encProd ea eM) :=
    by realize_ppt
  have hk' := hk.preprocess hprep
  refine (I.isOraclePPTOn_lowerWith_queryBind (q := q)
    (k := fun a w => k a (unwrap (port.replyDecoder.decode w))) (.const ())
    hq.encoding_comp hlim hk').of_eq fun a => ?_
  refine congrArg (ProbOracleComp.lowerWith I (lim a)) (Eq.trans ?_ (bind_map_left _ _ _).symm)
  exact congrArg (_ >>= ·) (funext fun r =>
    congrArg (fun r => k a (unwrap r)) (port.replyDecoder.decode_enc r))

variable [NeZero n]

/-- Word port of one routed pairwise `fHComMul` session. -/
private abbrev pairNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) :=
  WordPort.sum (authGMWPairPartyPort n) hcomMulBackPort

private theorem computable_outer {q : α → AuthGMWNetQ n}
    (hq : ComputableInPolyTime q ea (encAuthGMWNetQ n)) :
    ComputableInPolyTime (fun a => (.outer (q a) : AuthGMWCompNetQ n)) ea
      (authGMWCompNetPort n).query := by
  have hw := hq.encoding_comp
  exact (by realize_ppt : ComputableInPolyTime (fun a => false :: encAuthGMWNetQ n (q a))
    ea encBits).of_enc_eq fun _ => rfl

private theorem computable_sub (j : Fin (pairCount n + 1))
    {q : α → RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)}
    (hq : ComputableInPolyTime q ea (authGMWSubNetPort n j).query) :
    ComputableInPolyTime (fun a => (.sub j (q a) : AuthGMWCompNetQ n)) ea
      (authGMWCompNetPort n).query := by
  have hw := hq.encoding_comp
  have hj : ComputableInPolyTime (fun _ : α => j) ea (encFinite (Fin (pairCount n + 1))) :=
    .const j
  exact (by realize_ppt : ComputableInPolyTime
    (fun a => true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
      (j, (authGMWSubNetPort n j).query (q a))) ea encBits).of_enc_eq fun _ => rfl

private theorem computable_sub_pair {e : α → Fin (pairCount n)}
    {q : α → RoutedNetQ n HComMulInput HComMulBackdoor}
    (he : ComputableInPolyTime e ea (encFinEnum (Fin (pairCount n))))
    (hq : ComputableInPolyTime q ea (pairNetPort n).query) :
    ComputableInPolyTime (fun a => (.sub (e a).succ (q a) : AuthGMWCompNetQ n)) ea
      (authGMWCompNetPort n).query := by
  have hj : ComputableInPolyTime (fun a => (e a).succ) ea (encFinite (Fin (pairCount n + 1))) :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin (pairCount n))) Fin.succ).comp he
  have hw := hq.encoding_comp
  exact (by realize_ppt : ComputableInPolyTime
    (fun a => true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
      ((e a).succ, (pairNetPort n).query (q a))) ea encBits).of_enc_eq fun _ => rfl

private theorem computable_replyBit {r : α → AuthGMWCompNetR n}
    (hr : ComputableInPolyTime r ea (authGMWCompNetPort n).reply) :
    ComputableInPolyTime (fun a => replyBit (r a)) ea (encSilentOption encBool) := by
  have hto : ComputableInPolyTime authGMWNetREquiv encAuthGMWNetR
      (encSum encUnit (encSilentOption encBool)) := .of_eq fun _ => rfl
  have hnet : ComputableInPolyTime (fun nr : AuthGMWNetR =>
      match nr with | .pubBit b => b | .ack => none)
      encAuthGMWNetR (encSilentOption encBool) :=
    ((ComputableInPolyTime.sumElim (encA := encUnit) (encB := encSilentOption encBool)
      (f := fun _ => none) (g := id) (.const none) .id').comp hto).of_enc_eq fun nr => by
        cases nr <;> rfl
  have hw := hr.encoding_comp
  have htail : ComputableInPolyTime (fun a => ((authGMWCompNetPort n).reply (r a)).tail)
      ea encBits := by realize_ppt
  have hdec := hnet.comp (authGMWNetRDecoder.computableInPolyTime.comp htail)
  have hcond : ComputableInPolyTime (fun a => ((authGMWCompNetPort n).reply (r a)).headD false)
      ea encBool := by realize_ppt
  refine (ComputableInPolyTime.ite hcond (.const none) hdec).of_enc_eq fun a => ?_
  dsimp only [Function.comp_apply]
  rcases r a with nr | ⟨_, _⟩
  · have hrep : (authGMWCompNetPort n).reply (.inl nr) = false :: encAuthGMWNetR nr := rfl
    rw [hrep]
    simp only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
      authGMWNetRDecoder.decode_enc]
    cases nr <;> rfl
  · rfl

private theorem computable_replySub (j : Fin (pairCount n + 1)) {r : α → AuthGMWCompNetR n}
    (hr : ComputableInPolyTime r ea (authGMWCompNetPort n).reply) :
    ComputableInPolyTime (fun a => replySub j (r a)) ea (authGMWSubNetPort n j).reply := by
  have hw := hr.encoding_comp
  have hfin := (Decoder.finite (Fin (pairCount n + 1))).computableInPolyTime
  have hdrop : ComputableInPolyTime
      (fun a => dropDelimited ((authGMWCompNetPort n).reply (r a)).tail) ea encBits := by
    realize_ppt
  have hdec := (authGMWSubNetPort n j).replyDecoder.computableInPolyTime.comp hdrop
  have htag : ComputableInPolyTime (fun a =>
      (Decoder.finite (Fin (pairCount n + 1))).decode
        (undelimit ((authGMWCompNetPort n).reply (r a)).tail))
      ea (encFinite (Fin (pairCount n + 1))) := by realize_ppt
  have hcond : ComputableInPolyTime (fun a =>
      ((authGMWCompNetPort n).reply (r a)).headD false &&
        decide ((Decoder.finite (Fin (pairCount n + 1))).decode
          (undelimit ((authGMWCompNetPort n).reply (r a)).tail) = j)) ea encBool := by
    realize_ppt
  refine (ComputableInPolyTime.ite hcond hdec (.const (.inl none))).of_enc_eq fun a => ?_
  dsimp only [Function.comp_apply]
  rcases r a with _ | ⟨i, b⟩
  · rfl
  · have hrep : (authGMWCompNetPort n).reply (.inr ⟨i, b⟩) =
        true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
          (i, (authGMWSubNetPort n i).reply b) := rfl
    rw [hrep]
    simp only [List.headD_cons, List.tail_cons, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append,
      (Decoder.finite (Fin (pairCount n + 1))).decode_enc, Bool.true_and, decide_eq_true_eq,
      replySub, hetReplyPkg]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ↓reduceDIte, (authGMWSubNetPort n i).replyDecoder.decode_enc]
    · simp only [hij, ↓reduceIte, ↓reduceDIte]

private theorem computable_replySub_pair {e : α → Fin (pairCount n)} {r : α → AuthGMWCompNetR n}
    (he : ComputableInPolyTime e ea (encFinEnum (Fin (pairCount n))))
    (hr : ComputableInPolyTime r ea (authGMWCompNetPort n).reply) :
    ComputableInPolyTime (fun a => replySub (e a).succ (r a)) ea (pairNetPort n).reply := by
  let br : Fin (pairCount n) → α → RoutedNetR HComMulOutput HComMulBackR :=
    fun e₀ a => replySub e₀.succ (r a)
  have hbr : ∀ e₀, ComputableInPolyTime (br e₀) ea (pairNetPort n).reply :=
    fun e₀ => computable_replySub e₀.succ hr
  exact ComputableInPolyTime.finite_cases he hbr

private theorem computable_replyMulReq {role : α → Fin 2}
    {r : α → RoutedNetR HComMulOutput HComMulBackR}
    (hrole : ComputableInPolyTime role ea (encFinEnum (Fin 2)))
    (hr : ComputableInPolyTime r ea (pairNetPort n).reply) :
    ComputableInPolyTime (fun a => replyMulReq (role a) (r a)) ea encBool := by
  have hpair : ComputableInPolyTime (fun req : Fin 2 → Option MulSpec => (req 0, req 1))
      encMulReq (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)) :=
    .of_eq fun _ => rfl
  have hbr (rl : Fin 2) : ComputableInPolyTime (fun a => replyMulReq rl (r a)) ea encBool := by
      have hrl : ComputableInPolyTime (fun req : Fin 2 → Option MulSpec => req rl)
          encMulReq (encSilentOption encMulSpec) :=
        match rl with | 0 => hpair.fst' | 1 => hpair.snd'
      have hreq : ComputableInPolyTime (fun req : Fin 2 → Option MulSpec => (req rl).isSome)
          encMulReq encBool := (ComputableInPolyTime.optionElimWithInput (body := fun _ _ => true)
        hrl (.const false) (.const true)).of_enc_eq fun req => by cases req rl <;> rfl
      have hback : ComputableInPolyTime (fun x : HComMulBackR => replyMulReq rl (.inr x))
          encHComMulBackR encBool :=
        ((encHComMulBackR_elim_polyTime (encP := encUnit) (encE := encBool)
          (g0 := fun _ => false) (g1 := fun p => (p.2.1 rl).isSome) (g2 := fun _ => false)
          (.const false) (hreq.comp (by realize_ppt)) (.const false)).comp
            ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by cases x <;> rfl
      exact ((ComputableInPolyTime.sumElim (encA := (authGMWPairPartyPort n).reply)
        (f := fun _ => false) (.const false) hback).comp
          (hr.of_enc_eq fun _ => rfl)).of_enc_eq fun a => by
            cases ha : r a <;> simp [ha, replyMulReq]
  exact ComputableInPolyTime.finite_cases hrole hbr

private theorem computable_bcSubReply {S : Type} (eS : S ↪ List Bool)
    (j : Fin (pairCount n + 2)) :
    ComputableInPolyTime
      (fun res : RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWBCSubBackR n j) × S =>
        ((.inr (.inr ⟨j, res.1⟩) : AuthGMWBCRealR n), res.2))
      (encProd (authGMWBCSubNetPort n j).reply eS)
      (encProd (authGMWBCRealNetPort n).reply eS) := by
  have h := (computable_hetMultiNet_reply_sub (authGMWBCNetPort n) (authGMWBCSubNetPort n)
    j).comp (.fst (authGMWBCSubNetPort n j).reply eS)
  exact ((by realize_ppt : ComputableInPolyTime
    (fun res : RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWBCSubBackR n j) × S =>
      (.inr (.inr ⟨j, res.1⟩) : AuthGMWBCRealR n))
    (encProd (authGMWBCSubNetPort n j).reply eS)
    (encSum (authGMWPartyPort n).reply (authGMWBCCompNetPort n).reply)).of_enc_eq
      fun _ => rfl).prod (.snd _ _)

/-! ### Calls and handlers of `authGMWBCRelay` -/

private noncomputable abbrev relayIface (n : ℕ) [NeZero n] : WordInterface (RelaySpec n) :=
  WordInterface.net (authGMWRealNetPort n)

private theorem oppt_relayCall_bind {q : α → AuthGMWCompNetQ n}
    {k : α → AuthGMWCompNetR n → ProbOracleComp (RelaySpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (authGMWCompNetPort n).query)
    (hk : IsOraclePPTOn (encProd ea (authGMWCompNetPort n).reply) ec fun p =>
      ProbOracleComp.lowerWith (relayIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayCall (q a) >>= k a) := by
  have hunwrap : ComputableInPolyTime
      (fun r : AuthGMWRealR n => match r with | .inr r => r | .inl _ => .inl .ack)
      (authGMWRealNetPort n).reply (authGMWCompNetPort n).reply :=
    (ComputableInPolyTime.sumElim (.const (.inl .ack)) .id').of_enc_eq fun r => by
      cases r <;> rfl
  have hreq : ComputableInPolyTime (fun a => (.inr (q a) : AuthGMWRealQ n)) ea
      (authGMWRealNetPort n).query :=
    (by realize_ppt : ComputableInPolyTime (fun a => (.inr (q a) : AuthGMWRealQ n)) ea
      (encSum (authGMWPartyPort n).query (authGMWCompNetPort n).query)).of_enc_eq fun _ => rfl
  exact oppt_netCall_bind (authGMWRealNetPort n) hlim hreq hunwrap hk

private theorem oppt_relayCall_then {q : α → AuthGMWCompNetQ n}
    {k : α → ProbOracleComp (RelaySpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (authGMWCompNetPort n).query)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (relayIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayCall (q a) >>= fun _ => k a) :=
  oppt_relayCall_bind hlim hq (hk.preprocess (.fst _ _))

private theorem oppt_replyBit_relayCall {q : α → AuthGMWCompNetQ n}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (authGMWCompNetPort n).query) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (replyBit <$> relayCall (q a)) :=
  (oppt_relayCall_bind (k := fun _ r => pure (replyBit r)) hlim hq
    ((relayIface n).isOraclePPTOn_lowerWith_pure (computable_replyBit (.snd _ _)))).of_eq fun a =>
      congrArg (ProbOracleComp.lowerWith (relayIface n) (lim a)) (bind_pure_comp _ _)

private theorem oppt_relaySyncPeers {C : α → Finset (Fin n)} {f : α → Fin n → AuthGMWNetQ n}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hf : ∀ j, ComputableInPolyTime (fun a => f a j) ea (encAuthGMWNetQ n)) :
    IsOraclePPTOn ea encUnit fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relaySyncPeers (C a) (f a)) := by
  refine (relayIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) (.const ())
    fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : α × Unit => j) (encProd ea encUnit)
      (encFinEnum (Fin n)) := .const j
  have hfj := (hf j).comp (ComputableInPolyTime.fst ea encUnit)
  dsimp only [Function.comp_def] at hfj
  exact (relayIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    (oppt_relayCall_then (hlim.comp (.fst _ _)) (computable_outer hfj)
      ((relayIface n).isOraclePPTOn_lowerWith_pure (.const ())))
    ((relayIface n).isOraclePPTOn_lowerWith_pure (.const ()))

private theorem oppt_establishFrame {key : α → AuthGMWBCKey n} {v : α → PubState n}
    {prog : α → ProbOracleComp (RelaySpec n) (Option Bool)}
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hv : ComputableInPolyTime v ea (encPubState n))
    (h : IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (prog a)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a)
        (match (v a).get (key a) with
          | some b => pure (some b)
          | none => if (v a).ready (key a) then prog a else pure none) :=
  have h0 : IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a)
        (((v a).get (key a)).elim (if (v a).ready (key a) = true then prog a else pure none)
          fun b => pure (some b)) :=
    (relayIface n).isOraclePPTOn_lowerWith_optionCases encBool (computable_authGMWView_get hv hkey)
      ((relayIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
      ((relayIface n).isOraclePPTOn_lowerWith_cond (computable_authGMWView_ready hv hkey) h
        ((relayIface n).isOraclePPTOn_lowerWith_pure (.const none)))
  h0.of_eq fun a => by cases (v a).get (key a) <;> rfl

private theorem oppt_openProbe {κ w : α → ℕ} {i r : α → Fin n}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hκ : ComputableInPolyTime κ ea encUnary) (hw : ComputableInPolyTime w ea encNat)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hr : ComputableInPolyTime r ea (encFinEnum (Fin n))) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a)
        ((openProbe? (i a) (r a)).elim (pure none) fun pr => do
          let _ ← relayCall (.outer (.startOpen (i a) (w a) (r a)))
          let rep ← relayCall
            (.sub pr.edge.succ (.inr (.queryMul (mpGMWMulId (κ a) (w a) (.pad pr.rRole)))))
          pure (if replyMulReq pr.iRole (replySub pr.edge.succ rep) then some true else none)) := by
  let I := relayIface n
  refine I.isOraclePPTOn_lowerWith_optionCases (encOpenProbe n) (computable_openProbe? hi hr) ?_
    (I.isOraclePPTOn_lowerWith_pure (.const none))
  let eP := encProd ea (encOpenProbe n)
  obtain ⟨hedge, hiR, hrR⟩ := computable_openProbe_fields (.snd ea (encOpenProbe n))
  have hmid := computable_mid_pad (hκ.comp (.fst _ _)) (hw.comp (.fst _ _)) hrR
  dsimp only [Function.comp_def] at hmid
  have hbq : ComputableInPolyTime (fun p : α × OpenProbe n =>
      (.inr (.queryMul (mpGMWMulId (κ p.1) (w p.1) (.pad p.2.rRole))) :
        RoutedNetQ n HComMulInput HComMulBackdoor)) eP
      (encSum (authGMWPairPartyPort n).query encHComMulBackdoor) := by realize_ppt
  refine oppt_relayCall_then (by realize_ppt) (computable_outer (by realize_ppt)) ?_
  refine oppt_relayCall_bind (by realize_ppt)
    (computable_sub_pair hedge (hbq.of_enc_eq fun _ => rfl)) ?_
  have hflag := computable_replyMulReq (hiR.comp (.fst _ _))
    (computable_replySub_pair (hedge.comp (.fst _ _)) (.snd _ _))
  exact I.isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_relayEstablish {κ : α → ℕ} {key : α → AuthGMWBCKey n} {v : α → PubState n}
    (hlim : ComputableInPolyTime lim ea encUnary) (hκ : ComputableInPolyTime κ ea encUnary)
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hv : ComputableInPolyTime v ea (encPubState n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayEstablish (κ a) (key a) (v a)) := by
  let eK := encProd ea (encAuthGMWSyncKey n)
  have hlimK := hlim.comp (ComputableInPolyTime.fst ea (encAuthGMWSyncKey n))
  have hvK := hv.comp (ComputableInPolyTime.fst ea (encAuthGMWSyncKey n))
  dsimp only [Function.comp_def] at hlimK hvK
  refine (isOraclePPTOn_of_authGMWBCKey_snd (f := fun x : α × AuthGMWBCKey n =>
      ProbOracleComp.lowerWith (relayIface n) (lim x.1) (relayEstablish (κ x.1) x.2 (v x.1)))
    ?_ ?_ ?_).preprocess (prepare := fun a => (a, key a)) (by realize_ppt)
  · exact oppt_establishFrame (ea := eK) (lim := fun x => lim x.1)
      (key := fun x => .syncChallenge x.2) (v := fun x => v x.1) (by realize_ppt) hvK
      (oppt_replyBit_relayCall (ea := eK) (q := fun x => .outer (.syncChallenge x.2 false))
        hlimK (computable_outer (by realize_ppt)))
  · exact oppt_establishFrame (ea := eK) (lim := fun x => lim x.1)
      (key := fun x => .syncResponse x.2) (v := fun x => v x.1) (by realize_ppt) hvK
      (oppt_relayCall_then (ea := eK)
        (q := fun x => .outer (.syncChallenge x.2 (((v x.1).syncChallenge.lookup x.2).getD false)))
        hlimK (computable_outer (by realize_ppt))
        (oppt_replyBit_relayCall (ea := eK) (q := fun x => .outer (.syncRespond x.2 false))
          hlimK (computable_outer (by realize_ppt))))
  · refine (oppt_establishFrame (lim := fun x => lim x.1)
      (key := fun x => .openReady x.2.1 x.2.2.1 x.2.2.2) (v := fun x => v x.1)
      (by realize_ppt) (by realize_ppt)
      (oppt_openProbe (κ := fun x => κ x.1) (w := fun x => x.2.2.1) (i := fun x => x.2.1)
        (r := fun x => x.2.2.2) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt))).of_eq fun x => by
      dsimp only [relayEstablish]
      cases openProbe? x.2.1 x.2.2.2 <;> rfl

omit [NeZero n] in
private theorem relayPrivate_eq (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWBCRelayState n) :
    relayPrivate C q s = (privateRead? q).elim
      (relayCall (.outer q) >>= fun _ => pure s)
      (Sum.elim
        (fun sk =>
          if sk.verifier ∉ C ∧ ((s.view sk.verifier).syncChallenge.lookup sk).isSome = true ∧
              ((s.view sk.verifier).syncResponse.lookup sk).isSome = true then
            relayCall (.outer (.syncRespond sk
              (((s.view sk.verifier).syncResponse.lookup sk).getD false))) >>= fun _ =>
              relayCall (.outer q) >>= fun _ => pure s
          else pure s)
        (fun t =>
          if t.1 ∉ C ∧ allOpenStarted (s.view t.1) t.2.1 t.2.2 = true then
            relaySyncPeers C (fun j => .startOpen j t.2.1 t.2.2) >>= fun _ =>
              relayCall (.outer q) >>= fun _ => pure s
          else pure s)) := by
  dsimp only [relayPrivate]
  rcases privateRead? q with _ | (sk | ⟨sd, w, r⟩)
  · rfl
  · dsimp only [Option.elim_some, Sum.elim_inl]
    by_cases hv : sk.verifier ∈ C <;>
      cases (s.view sk.verifier).syncChallenge.lookup sk <;>
      cases (s.view sk.verifier).syncResponse.lookup sk <;>
      simp [hv]
  · rfl

private theorem oppt_relayPrivate {eB : MultiBCState n ↪ List Bool} :
    IsOraclePPTOn (encRelayCtx n (encRelayState n eB) (encAuthGMWNetQ n))
      (encRelayState n eB) fun x =>
      ProbOracleComp.lowerWith (relayIface n) x.1.1.replyBound
        (relayPrivate x.1.1.corrupted x.2 x.1.2) := by
  let I := relayIface n
  simp only [relayPrivate_eq]
  refine I.isOraclePPTOn_lowerWith_optionCases (encPrivateRead n)
    (computable_privateRead? (.snd _ _)) ?_
    (oppt_relayCall_then (by realize_ppt) (computable_outer (.snd _ _))
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  refine IsOraclePPTOn.of_sum_snd (eb := encAuthGMWSyncKey n) (ec := encAuthGMWOpenReady n) ?_ ?_
  · refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
    exact oppt_relayCall_then (by realize_ppt) (computable_outer (by realize_ppt))
      (oppt_relayCall_then (by realize_ppt) (computable_outer (by realize_ppt))
        (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  · refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
    refine I.isOraclePPTOn_lowerWith_bind
      (oppt_relaySyncPeers (by realize_ppt) (by realize_ppt) fun j =>
        computable_authGMWNetQ_startOpen (.const j) (by realize_ppt) (by realize_ppt)) ?_
    exact oppt_relayCall_then (by realize_ppt) (computable_outer (by realize_ppt))
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))

/-! ### Pure broadcast-state updates -/

section Updates

variable {eB : MultiBCState n ↪ List Bool}
  (hIn : ComputableInPolyTime (fun x : (Fin n × MultiBCInput n) × MultiBCState n =>
    x.2.onInput x.1.1 x.1.2) (encProd (multiBCPartyPort n).query eB)
    (encProd (multiBCPartyPort n).reply eB))
  (hBack : ComputableInPolyTime (fun x : MultiBCBackQ n × MultiBCState n => x.2.onBackdoor x.1)
    (encProd (multiBCBackPort n).query eB) (encProd (multiBCBackPort n).reply eB))

include hIn

private theorem computable_emit {κ c : α → ℕ} {key : α → AuthGMWBCKey n} {b : α → Bool}
    {s : α → AuthGMWBCRelayState n}
    (hκ : ComputableInPolyTime κ ea encUnary) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hb : ComputableInPolyTime b ea encBool)
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => emit (κ a) (c a) (key a) (b a) (s a)) ea
      (encRelayState n eB) := by
  have hsd := computable_authGMWBCKey_sender hkey
  have hq := computable_multiBCInput (x := fun a => some [b a]) hsd
    (computable_authGMWBCKey_bcSid hκ hkey) (by realize_ppt)
  have hbc : ComputableInPolyTime (fun a => ((s a).bc.onInput (key a).sender
      ((key a).bcSid (κ a), .broadcast [b a])).2) ea eB :=
    (hIn.comp (hq.prod (encRelayState_bc_polyTime n eB hs))).snd'
  have hview := computable_authGMWView_record
    (computable_relay_view_apply hs hsd) hκ hc hkey hb
  dsimp only [emit]
  realize_ppt

private theorem computable_emitOpt {κ c : α → ℕ} {key : α → AuthGMWBCKey n}
    {o : α → Option Bool} {s : α → AuthGMWBCRelayState n}
    (hκ : ComputableInPolyTime κ ea encUnary) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (ho : ComputableInPolyTime o ea (encSilentOption encBool))
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => (o a).elim (s a) fun b => emit (κ a) (c a) (key a) b (s a)) ea
      (encRelayState n eB) :=
  ComputableInPolyTime.optionElimWithInput
    (body := fun a b => emit (κ a) (c a) (key a) b (s a)) ho hs
    (computable_emit hIn (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _)
      (by realize_ppt))

private theorem computable_receive {κ c : α → ℕ} {i : α → Fin n} {key : α → AuthGMWBCKey n}
    {s : α → AuthGMWBCRelayState n}
    (hκ : ComputableInPolyTime κ ea encUnary) (hc : ComputableInPolyTime c ea encNat)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => receive (κ a) (c a) (i a) (key a) (s a)) ea
      (encRelayState n eB) := by
  have hq := computable_multiBCInput (x := fun _ : α => none) hi
    (computable_authGMWBCKey_bcSid hκ hkey) (.const none)
  have hstep := hIn.comp (hq.prod (encRelayState_bc_polyTime n eB hs))
  dsimp only [Function.comp_def] at hstep
  have hres := hstep.snd'
  have hbit := computable_multiBCReadBit hstep.fst'
  have hfst := ComputableInPolyTime.fst ea encBool
  have hview := computable_authGMWView_record (b := fun p : α × Bool => p.2)
    (computable_relay_view_apply (hs.comp hfst) (hi.comp hfst))
    (hκ.comp hfst) (hc.comp hfst) (hkey.comp hfst) (.snd ea encBool)
  dsimp only [Function.comp_def] at hview
  have hupd := ComputableInPolyTime.optionElimWithInput
    (body := fun a b => Function.update (s a).view (i a)
      (((s a).view (i a)).record (κ a) (c a) (key a) b)) hbit
    (by realize_ppt : ComputableInPolyTime (fun a => (s a).view) ea (encFinFn n (encPubState n)))
    (by realize_ppt)
  dsimp only [receive]
  realize_ppt

include hBack in
private theorem computable_relayBroadcast {C : α → Finset (Fin n)}
    {q : α → RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)}
    {s : α → AuthGMWBCRelayState n}
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hq : ComputableInPolyTime q ea (multiBCNetPort n).query)
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => relayBroadcast (C a) (q a) (s a)) ea
      (encProd (multiBCNetPort n).reply (encRelayState n eB)) := by
  let eR := encProd (encSum (multiBCPartyPort n).reply (multiBCBackPort n).reply)
    (encRelayState n eB)
  have hq' : ComputableInPolyTime q ea
      (encSum (multiBCPartyPort n).query (multiBCBackPort n).query) := hq.of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.sumElimWithInput
    (left := fun a (p : Fin n × MultiBCInput n) => relayBroadcast (C a) (.inl p) (s a))
    (right := fun a (bq : MultiBCBackQ n) => relayBroadcast (C a) (.inr bq) (s a))
    hq' ?_ ?_).of_enc_eq fun a => by cases q a <;> rfl
  · let eX := encProd ea (multiBCPartyPort n).query
    have hp := ComputableInPolyTime.snd ea (multiBCPartyPort n).query
    have hi : ComputableInPolyTime (fun x : α × (Fin n × MultiBCInput n) => x.2.1) eX
        (encFinEnum (Fin n)) :=
      (hp.of_enc_eq fun _ => rfl : ComputableInPolyTime _ eX
        (encProd (encFinEnum (Fin n)) (multiBCInputPort n).query)).fst'
    have hres := hIn.comp (hp.prod (encRelayState_bc_polyTime n eB (hs.comp (.fst _ _))))
    have ⟨hr, hbc⟩ := And.intro hres.fst' hres.snd'
    have hsilent : ComputableInPolyTime (fun _ : α × (Fin n × MultiBCInput n) =>
        (none : Option (BroadcastOutput (List Bool)))) eX (multiBCPartyPort n).reply := .const none
    refine (by realize_ppt : ComputableInPolyTime (fun x : α × (Fin n × MultiBCInput n) =>
        if x.2.1 ∈ C x.1 then
          ((.inl ((s x.1).bc.onInput x.2.1 x.2.2).1 : RoutedNetR _ (BroadcastBackR n (List Bool))),
            { s x.1 with bc := ((s x.1).bc.onInput x.2.1 x.2.2).2 })
        else (.inl none, s x.1)) eX eR).of_enc_eq fun x => ?_
    dsimp only [relayBroadcast]
    rw [routedPure_inl]
    split_ifs <;> rfl
  · have hres := hBack.comp ((ComputableInPolyTime.snd ea (multiBCBackPort n).query).prod
      (encRelayState_bc_polyTime n eB (hs.comp (.fst _ _))))
    have ⟨hr, hbc⟩ := And.intro hres.fst' hres.snd'
    exact (by realize_ppt : ComputableInPolyTime (fun x : α × MultiBCBackQ n =>
      ((.inr ((s x.1).bc.onBackdoor x.2).1 : RoutedNetR (BroadcastOutput (List Bool)) _),
        { s x.1 with bc := ((s x.1).bc.onBackdoor x.2).2 }))
      (encProd ea (multiBCBackPort n).query) eR).of_enc_eq fun _ => rfl

private theorem oppt_relayStepShell {ι S : Type} {E : ι → Type} (I : WordInterface E)
    {eS : S ↪ List Bool} {getBase : S → AuthGMWBCRelayState n}
    {setBase : S → AuthGMWBCRelayState n → S}
    (hget : ComputableInPolyTime getBase eS (encRelayState n eB))
    (hset : ComputableInPolyTime (fun p : S × AuthGMWBCRelayState n => setBase p.1 p.2)
      (encProd eS (encRelayState n eB)) eS)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {priv : PPTParam n → S → AuthGMWNetQ n → ProbOracleComp E S}
    {est : PPTParam n → S → AuthGMWBCKey n → ProbOracleComp E (Option Bool)}
    {step : PPTParam n → S → AuthGMWNetQ n → ProbOracleComp E S}
    (hpriv : IsOraclePPTOn (encRelayCtx n eS (encAuthGMWNetQ n)) eS fun x =>
      ProbOracleComp.lowerWith I x.1.1.replyBound (priv x.1.1 x.1.2 x.2))
    (hest : IsOraclePPTOn (encProd (encRelayCtx n eS (encAuthGMWNetQ n)) (encAuthGMWBCKey n))
      (encSilentOption encBool) fun x =>
      ProbOracleComp.lowerWith I x.1.1.1.replyBound (est x.1.1.1 x.1.1.2 x.2))
    (heq : ∀ p s q, step p s q = q.bcKey.elim (priv p s q) fun key =>
      if key.sender ∉ p.corrupted ∧ key.valid p.secParam (cap p.secParam) = true then
        (fun o => setBase s (o.elim (getBase s) fun b =>
          emit p.secParam (cap p.secParam) key b (getBase s))) <$> est p s key
      else pure s) :
    IsOraclePPTOn (encRelayCtx n eS (encAuthGMWNetQ n)) eS fun x =>
      ProbOracleComp.lowerWith I x.1.1.replyBound (step x.1.1 x.1.2 x.2) := by
  let eX := encRelayCtx n eS (encAuthGMWNetQ n)
  have hκ : ComputableInPolyTime (fun x : (PPTParam n × S) × AuthGMWNetQ n => x.1.1.secParam)
      eX encUnary := by realize_ppt
  have hc := hcap.comp hκ
  simp only [heq]
  refine I.isOraclePPTOn_lowerWith_optionCases (encAuthGMWBCKey n)
    (computable_authGMWNetQ_bcKey (.snd _ _)) ?_ hpriv
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  simp only [← bind_pure_comp]
  refine I.isOraclePPTOn_lowerWith_bind hest ?_
  have hbase := computable_emitOpt
    (ea := encProd (encProd eX (encAuthGMWBCKey n)) (encSilentOption encBool))
    (κ := fun p => p.1.1.1.1.secParam) (c := fun p => cap p.1.1.1.1.secParam)
    (key := fun p => p.1.2) (o := fun p => p.2) (s := fun p => getBase p.1.1.1.2)
    hIn (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _)
    (hget.comp (by realize_ppt))
  exact I.isOraclePPTOn_lowerWith_pure (hset.comp ((by realize_ppt : ComputableInPolyTime
    (fun p : (((PPTParam n × S) × AuthGMWNetQ n) × AuthGMWBCKey n) × Option Bool => p.1.1.1.2)
    _ eS).prod hbase))

include hBack in
private theorem oppt_relayShell {ι S : Type} {E : ι → Type} (I : WordInterface E)
    {eS : S ↪ List Bool} {getBase : S → AuthGMWBCRelayState n}
    {setBase : S → AuthGMWBCRelayState n → S}
    (hget : ComputableInPolyTime getBase eS (encRelayState n eB))
    (hset : ComputableInPolyTime (fun p : S × AuthGMWBCRelayState n => setBase p.1 p.2)
      (encProd eS (encRelayState n eB)) eS)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {step : PPTParam n → S → AuthGMWNetQ n → ProbOracleComp E S}
    {call : AuthGMWCompNetQ n → ProbOracleComp E (AuthGMWCompNetR n)}
    {handle : PPTParam n → S → AuthGMWBCRealQ n → ProbOracleComp E (AuthGMWBCRealR n × S)}
    (hstep : IsOraclePPTOn (encRelayCtx n eS (encAuthGMWNetQ n)) eS fun x =>
      ProbOracleComp.lowerWith I x.1.1.replyBound (step x.1.1 x.1.2 x.2))
    (hcall : ∀ (j : Fin (pairCount n + 1)),
      IsOraclePPTOn (encRelayCtx n eS (authGMWSubNetPort n j).query)
        (encProd (authGMWSubNetPort n j).reply eS) fun x =>
        ProbOracleComp.lowerWith I x.1.1.replyBound
          (call (.sub j x.2) >>= fun r => pure (replySub j r, x.1.2)))
    (hinl : ∀ p s q, handle p s (.inl q) = pure (.inl none, s))
    (houterS : ∀ p s q, handle p s (.inr (.outer (.step q))) =
      (fun s' => (.inr (.inl .ack), s')) <$> step p s q)
    (houterR : ∀ p s i key, handle p s (.inr (.outer (.recv i key))) =
      (fun s' => (.inr (.inl .ack), s')) <$> pure
        (if i ∉ p.corrupted ∧ key.valid p.secParam (cap p.secParam) = true then
          setBase s (receive p.secParam (cap p.secParam) i key (getBase s)) else s))
    (hsub0 : ∀ p s q, handle p s (.inr (.sub 0 q)) =
      let res := relayBroadcast p.corrupted q (getBase s)
      pure (.inr (.inr ⟨0, res.1⟩), setBase s res.2))
    (hsubS : ∀ p s (j : Fin (pairCount n + 1)) q, handle p s (.inr (.sub j.succ q)) =
      (fun r => (.inr (.inr ⟨j.succ, replySub j r⟩), s)) <$> call (.sub j q)) :
    IsOraclePPTOn (encRelayCtx n eS (authGMWBCRealNetPort n).query)
      (encProd (authGMWBCRealNetPort n).reply eS) fun x =>
      ProbOracleComp.lowerWith I x.1.1.replyBound (handle x.1.1 x.1.2 x.2) := by
  have houtR : ComputableInPolyTime (fun s : S => ((.inr (.inl .ack) : AuthGMWBCRealR n), s))
      eS (encProd (authGMWBCRealNetPort n).reply eS) := (ComputableInPolyTime.const _).prod .id'
  have hrecv : IsOraclePPTOn
      (encRelayCtx n eS (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))) eS fun x =>
      ProbOracleComp.lowerWith I x.1.1.replyBound (pure
        (if x.2.1 ∉ x.1.1.corrupted ∧
            x.2.2.valid x.1.1.secParam (cap x.1.1.secParam) = true then
          setBase x.1.2 (receive x.1.1.secParam (cap x.1.1.secParam) x.2.1 x.2.2 (getBase x.1.2))
        else x.1.2)) := by
    let eX := encRelayCtx n eS (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))
    have hκ : ComputableInPolyTime (fun x : (PPTParam n × S) × (Fin n × AuthGMWBCKey n) =>
        x.1.1.secParam) eX encUnary := by realize_ppt
    have hc := hcap.comp hκ
    have hs : ComputableInPolyTime (fun x : (PPTParam n × S) × (Fin n × AuthGMWBCKey n) => x.1.2)
        eX eS := by realize_ppt
    have hrec := computable_receive (ea := eX) (κ := fun x => x.1.1.secParam)
      (c := fun x => cap x.1.1.secParam) (i := fun x => x.2.1) (key := fun x => x.2.2)
      (s := fun x => getBase x.1.2) hIn hκ hc (by realize_ppt) (by realize_ppt) (hget.comp hs)
    have hupd := hset.comp (hs.prod hrec)
    exact I.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  refine IsOraclePPTOn.of_sum_snd (eb := (authGMWPartyPort n).query)
    (ec := (authGMWBCCompNetPort n).query)
    ((I.isOraclePPTOn_lowerWith_pure ((ComputableInPolyTime.const (.inl none)).prod
      (by realize_ppt : ComputableInPolyTime
        (fun x : (PPTParam n × S) × (Fin n × AuthGMWInput n) => x.1.2) _ eS))).of_eq
          fun x => congrArg (ProbOracleComp.lowerWith I x.1.1.replyBound)
            (hinl x.1.1 x.1.2 x.2).symm)
    (isOraclePPTOn_of_hetMultiNet_snd
      (isOraclePPTOn_of_authGMWBCNetQ_snd
        ((oppt_map I hstep houtR).of_eq fun x => by rw [houterS])
        ((oppt_map I hrecv houtR).of_eq fun x => by rw [houterR]))
      (Fin.cases ?_ fun j => ?_))
  · have hs : ComputableInPolyTime (fun x => x.1.2)
        (encRelayCtx n eS (multiBCNetPort n).query) eS := by realize_ppt
    have hbc := computable_relayBroadcast (ea := encRelayCtx n eS (multiBCNetPort n).query)
      (C := fun x => x.1.1.corrupted) (q := fun x => x.2) (s := fun x => getBase x.1.2)
      hIn hBack (by realize_ppt) (.snd _ _) (hget.comp hs)
    have hpair := hbc.fst'.prod (hset.comp (hs.prod hbc.snd'))
    exact (I.isOraclePPTOn_lowerWith_pure
      ((computable_bcSubReply (n := n) eS 0).comp hpair)).of_eq fun x =>
        congrArg (ProbOracleComp.lowerWith I x.1.1.replyBound) (hsub0 x.1.1 x.1.2 x.2).symm
  · exact (oppt_map I (hcall j) (computable_bcSubReply eS j.succ)).of_eq fun x =>
      congrArg (ProbOracleComp.lowerWith I x.1.1.replyBound)
        (((congrArg (_ <$> ·) (bind_pure_comp _ _)).trans (Functor.map_map _ _ _)).trans
          (hsubS x.1.1 x.1.2 j x.2).symm)

include hBack in
/-- The handler of `authGMWBCRelay n cap` is uniform strict oracle PPT for any encoding `eB` of
`MultiBCState n` whose transitions are polynomial-time computable. -/
theorem oppt_relayHandle {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encRelayCtx n (encRelayState n eB) (authGMWBCRealNetPort n).query)
      (encProd (authGMWBCRealNetPort n).reply (encRelayState n eB))
      fun x : (PPTParam n × AuthGMWBCRelayState n) × AuthGMWBCRealQ n =>
        ProbOracleComp.lowerWith (WordInterface.net (authGMWRealNetPort n)) x.1.1.replyBound
          (((authGMWBCRelay n cap x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2) :=
  let stp (p : PPTParam n) s q := relayOuter p.secParam (cap p.secParam) p.corrupted (.step q) s
  oppt_relayShell hIn hBack (relayIface n) (getBase := id) (setBase := fun _ b => b)
    .id' (.snd _ _) hcap (call := relayCall) (step := stp)
    (handle := fun p s q => ((authGMWBCRelay n cap p.secParam p.corrupted).handle q).run s)
    (oppt_relayStepShell hIn (relayIface n) (getBase := id) (setBase := fun _ b => b)
      .id' (.snd _ _) hcap (step := stp) (priv := fun p s q => relayPrivate p.corrupted q s)
      (est := fun p s k => relayEstablish p.secParam k (s.view k.sender)) oppt_relayPrivate
      (oppt_relayEstablish (by realize_ppt) (by realize_ppt) (.snd _ _)
        (computable_relay_view_apply (by realize_ppt) (computable_authGMWBCKey_sender (.snd _ _))))
      fun _ _ q => by cases h : q.bcKey <;> simp [stp, relayOuter, h])
    (fun j => oppt_relayCall_bind (by realize_ppt) (computable_sub j (.snd _ _))
      ((relayIface n).isOraclePPTOn_lowerWith_pure
        ((computable_replySub j (.snd _ _)).prod (by realize_ppt))))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

end Updates

/-! ### Single-party (`n = 1`) handler `relayOne` -/

private noncomputable abbrev relay1Iface : WordInterface Relay1Spec :=
  WordInterface.net peekNetPort

private theorem oppt_relay1SimCall_bind {q : α → AuthGMWCompNetQ 1}
    {k : α → AuthGMWCompNetR 1 → ProbOracleComp Relay1Spec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (authGMWCompNetPort 1).query)
    (hk : IsOraclePPTOn (encProd ea (authGMWCompNetPort 1).reply) ec fun p =>
      ProbOracleComp.lowerWith relay1Iface (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith relay1Iface (lim a) (relay1SimCall (q a) >>= k a) := by
  have hreal : ComputableInPolyTime
      (fun r : AuthGMWRealR 1 => match r with | .inr r => r | .inl _ => .inl .ack)
      (authGMWRealNetPort 1).reply (authGMWCompNetPort 1).reply :=
    (ComputableInPolyTime.sumElim (.const (.inl .ack)) .id').of_enc_eq fun r => by
      cases r <;> rfl
  have hunwrap : ComputableInPolyTime
      (fun r : PeekR => match r with | .inr (.inr r) => r | _ => .inl .ack)
      peekNetPort.reply (authGMWCompNetPort 1).reply :=
    (ComputableInPolyTime.sumElim (.const (.inl .ack)) hreal).of_enc_eq fun r => by
      rcases r with _ | (_ | _) <;> rfl
  have hreq : ComputableInPolyTime (fun a => (.inr (.inr (q a)) : PeekQ)) ea peekNetPort.query :=
    (by realize_ppt : ComputableInPolyTime (fun a => (.inr (.inr (q a)) : PeekQ)) ea
      (encSum (authGMWIdealNetPort 1).query
        (encSum (authGMWPartyPort 1).query (authGMWCompNetPort 1).query))).of_enc_eq fun _ => rfl
  exact oppt_netCall_bind peekNetPort hlim hreq hunwrap hk

private theorem oppt_relay1BackCall_bind {q : α → AuthGMWBackQ 1}
    {k : α → AuthGMWBackR 1 → ProbOracleComp Relay1Spec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (authGMWBackPort 1).query)
    (hk : IsOraclePPTOn (encProd ea (authGMWBackPort 1).reply) ec fun p =>
      ProbOracleComp.lowerWith relay1Iface (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith relay1Iface (lim a) (relay1BackCall (q a) >>= k a) := by
  have hideal : ComputableInPolyTime
      (fun r : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) =>
        match r with | .inr r => r | .inl _ => .ack)
      (authGMWIdealNetPort 1).reply (authGMWBackPort 1).reply :=
    (ComputableInPolyTime.sumElim (.const .ack) .id').of_enc_eq fun r => by cases r <;> rfl
  have hunwrap : ComputableInPolyTime
      (fun r : PeekR => match r with | .inl (.inr r) => r | _ => .ack)
      peekNetPort.reply (authGMWBackPort 1).reply :=
    (ComputableInPolyTime.sumElim hideal (.const .ack)).of_enc_eq fun r => by
      rcases r with (_ | _) | _ <;> rfl
  have hreq : ComputableInPolyTime (fun a => (.inl (.inr (q a)) : PeekQ)) ea peekNetPort.query :=
    (by realize_ppt : ComputableInPolyTime (fun a => (.inl (.inr (q a)) : PeekQ)) ea
      (encSum (encSum (authGMWPartyPort 1).query (authGMWBackPort 1).query)
        (authGMWRealNetPort 1).query)).of_enc_eq fun _ => rfl
  exact oppt_netCall_bind peekNetPort hlim hreq hunwrap hk

private theorem oppt_relay1OpenReady {eB : MultiBCState 1 ↪ List Bool} {w : α → ℕ}
    {s : α → Relay1State} (hlim : ComputableInPolyTime lim ea encUnary)
    (hw : ComputableInPolyTime w ea encNat)
    (hs : ComputableInPolyTime s ea (encRelay1State eB)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith relay1Iface (lim a) (relay1OpenReady (w a) (s a)) := by
  have := finite_authGMWBackR 1
  have hdef : ComputableInPolyTime backWireDefined (authGMWBackPort 1).reply encBool :=
    .of_finite _
  have hvote : ComputableInPolyTime backOpenVoted (authGMWBackPort 1).reply encBool :=
    .of_finite _
  have hget := computable_authGMWView_get
    (computable_relay_view_apply (encRelay1State_base_polyTime eB hs) (.const (0 : Fin 1)))
    (computable_authGMWBCKey_openReady (.const (0 : Fin 1)) hw (.const (0 : Fin 1)))
  have heq : ∀ a, relay1OpenReady (w a) (s a) =
      (((s a).base.view 0).get (.openReady 0 (w a) 0)).elim
        (do
          let rw ← relay1BackCall (.queryWire (w a) (.gate (.const false)))
          let ro ← relay1BackCall (.queryOpen (w a) 0)
          let _ ← relay1SimCall (.outer (.startOpen 0 (w a) 0))
          pure (if (s a).zeroInit && backWireDefined rw && backOpenVoted ro then some true
            else none))
        (fun b => pure (some b)) := fun a => by
    dsimp only [relay1OpenReady]
    cases ((s a).base.view 0).get (.openReady 0 (w a) 0) <;> rfl
  simp only [heq]
  refine relay1Iface.isOraclePPTOn_lowerWith_optionCases encBool hget
    (relay1Iface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine oppt_relay1BackCall_bind hlim
    (computable_authGMWBackQ_queryWire hw
      (.const (AuthGMWWireOp.gate (.const false) : AuthGMWWireOp 1))) ?_
  have hf1 := ComputableInPolyTime.fst ea (authGMWBackPort 1).reply
  refine oppt_relay1BackCall_bind (hlim.comp hf1)
    (computable_authGMWBackQ_queryOpen (hw.comp hf1) (.const (0 : Fin 1))) ?_
  let e2 := encProd (encProd ea (authGMWBackPort 1).reply) (authGMWBackPort 1).reply
  have hf2 := ComputableInPolyTime.fst (encProd ea (authGMWBackPort 1).reply)
    (authGMWBackPort 1).reply
  have h0 := hf1.comp hf2
  refine oppt_relay1SimCall_bind (hlim.comp h0)
    (computable_outer (computable_authGMWNetQ_startOpen
      (.const (0 : Fin 1)) (hw.comp h0) (.const (0 : Fin 1)))) ?_
  have hf3 := ComputableInPolyTime.fst e2 (authGMWCompNetPort 1).reply
  have hz := encRelay1State_zeroInit_polyTime eB (hs.comp (h0.comp hf3))
  have hd := hdef.comp ((ComputableInPolyTime.snd ea (authGMWBackPort 1).reply).comp
    (hf2.comp hf3))
  have hv := hvote.comp ((ComputableInPolyTime.snd _ (authGMWBackPort 1).reply).comp hf3)
  dsimp only [Function.comp_def] at hz hd hv
  exact relay1Iface.isOraclePPTOn_lowerWith_pure (by realize_ppt)

section RelayOne

variable {eB : MultiBCState 1 ↪ List Bool}
  (hIn : ComputableInPolyTime (fun x : (Fin 1 × MultiBCInput 1) × MultiBCState 1 =>
    x.2.onInput x.1.1 x.1.2) (encProd (multiBCPartyPort 1).query eB)
    (encProd (multiBCPartyPort 1).reply eB))
  (hBack : ComputableInPolyTime (fun x : MultiBCBackQ 1 × MultiBCState 1 => x.2.onBackdoor x.1)
    (encProd (multiBCBackPort 1).query eB) (encProd (multiBCBackPort 1).reply eB))

private theorem relay1Outer_step_eq (κ c : ℕ) (C : Finset (Fin 1)) (q : AuthGMWNetQ 1)
    (s : Relay1State) :
    relay1Outer κ c C (.step q) s =
      q.bcKey.elim
        (if (privateRead? q).isSome = true then pure s
         else relay1SimCall (.outer q) >>= fun _ =>
           pure { s with zeroInit := s.zeroInit || (isInitZero q && decide ((0 : Fin 1) ∉ C)) })
        (fun key =>
          if key.sender ∉ C ∧ key.valid κ c = true then
            (fun o => { s with base := o.elim s.base fun b => emit κ c key b s.base }) <$>
              (match key with
                | .openReady _ w _ => relay1OpenReady w s
                | .syncChallenge _ | .syncResponse _ => pure none)
          else pure s) := by
  dsimp only [relay1Outer]
  cases q.bcKey with
  | none => cases privateRead? q <;> rfl
  | some key =>
    dsimp only [Option.elim_some]
    split_ifs
    · cases key <;> rfl
    · rfl

private theorem oppt_relay1Private {eB : MultiBCState 1 ↪ List Bool} :
    IsOraclePPTOn (encRelayCtx 1 (encRelay1State eB) (encAuthGMWNetQ 1))
      (encRelay1State eB) fun x =>
      ProbOracleComp.lowerWith relay1Iface x.1.1.replyBound
        (if (privateRead? x.2).isSome = true then pure x.1.2
         else relay1SimCall (.outer x.2) >>= fun _ =>
           pure { x.1.2 with zeroInit := x.1.2.zeroInit ||
             (isInitZero x.2 && decide ((0 : Fin 1) ∉ x.1.1.corrupted)) }) := by
  let eX := encRelayCtx 1 (encRelay1State eB) (encAuthGMWNetQ 1)
  have hpr := computable_privateRead?
    (ComputableInPolyTime.snd (encProd (encPPTParam 1) (encRelay1State eB)) (encAuthGMWNetQ 1))
  have hiz := computable_isInitZero
    (ComputableInPolyTime.snd (encProd (encPPTParam 1) (encRelay1State eB)) (encAuthGMWNetQ 1))
  refine relay1Iface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (relay1Iface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine oppt_relay1SimCall_bind (by realize_ppt) (computable_outer (.snd _ _)) ?_
  have hnotC : ComputableInPolyTime (fun x : (PPTParam 1 × Relay1State) × AuthGMWNetQ 1 =>
      decide ((0 : Fin 1) ∉ x.1.1.corrupted)) eX encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 1)))
      fun C => decide ((0 : Fin 1) ∉ C)).comp (by realize_ppt)
  have hupd : ComputableInPolyTime (fun x : (PPTParam 1 × Relay1State) × AuthGMWNetQ 1 =>
      { x.1.2 with zeroInit := x.1.2.zeroInit ||
          (isInitZero x.2 && decide ((0 : Fin 1) ∉ x.1.1.corrupted)) })
      eX (encRelay1State eB) := by realize_ppt
  exact relay1Iface.isOraclePPTOn_lowerWith_pure (hupd.comp (.fst eX (authGMWCompNetPort 1).reply))

include hIn hBack in
/-- The handler of `relayOne cap` is uniform strict oracle PPT over `peekNetPort` for any encoding
`eB` of `MultiBCState 1` whose transitions are polynomial-time computable. -/
theorem oppt_relayOneHandle {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encRelayCtx 1 (encRelay1State eB) (authGMWBCRealNetPort 1).query)
      (encProd (authGMWBCRealNetPort 1).reply (encRelay1State eB))
      fun x : (PPTParam 1 × Relay1State) × AuthGMWBCRealQ 1 =>
        ProbOracleComp.lowerWith (WordInterface.net peekNetPort) x.1.1.replyBound
          (((relayOne cap x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2) := by
  have hget : ComputableInPolyTime Relay1State.base (encRelay1State eB) (encRelayState 1 eB) :=
    encRelay1State_base_polyTime eB .id'
  have hset : ComputableInPolyTime (fun p : Relay1State × AuthGMWBCRelayState 1 =>
      { p.1 with base := p.2 }) (encProd (encRelay1State eB) (encRelayState 1 eB))
      (encRelay1State eB) := by realize_ppt
  let stp (p : PPTParam 1) s q := relay1Outer p.secParam (cap p.secParam) p.corrupted (.step q) s
  exact oppt_relayShell hIn hBack relay1Iface (getBase := Relay1State.base)
    (setBase := fun s b => { s with base := b }) hget hset hcap (call := relay1SimCall)
    (step := stp) (handle := fun p s q => ((relayOne cap p.secParam p.corrupted).handle q).run s)
    (oppt_relayStepShell hIn relay1Iface (getBase := Relay1State.base)
      (setBase := fun s b => { s with base := b }) hget hset hcap (step := stp)
      (est := fun _ s key => match key with
        | .openReady _ w _ => relay1OpenReady w s
        | .syncChallenge _ | .syncResponse _ => pure none)
      oppt_relay1Private
      (isOraclePPTOn_of_authGMWBCKey_snd
        (relay1Iface.isOraclePPTOn_lowerWith_pure (.const none))
        (relay1Iface.isOraclePPTOn_lowerWith_pure (.const none))
        (oppt_relay1OpenReady (eB := eB) (by realize_ppt) (by realize_ppt) (by realize_ppt)))
      fun p s q => relay1Outer_step_eq p.secParam (cap p.secParam) p.corrupted q s)
    (fun j => oppt_relay1SimCall_bind (by realize_ppt) (computable_sub j (.snd _ _))
      (relay1Iface.isOraclePPTOn_lowerWith_pure
        ((computable_replySub j (.snd _ _)).prod (by realize_ppt))))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

end RelayOne

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
