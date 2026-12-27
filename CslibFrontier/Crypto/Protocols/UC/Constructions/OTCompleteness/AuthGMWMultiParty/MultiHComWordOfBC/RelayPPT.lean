/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Relay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiNetCases
import CslibFrontier.Tactic.RealizePPT

/-!
# Oracle-PPT Handler of the Broadcast Relay

The handler of `multiHComBCRelay n cap` is uniform strict oracle PPT over the network port of
`multiHComWordProtocol n cap` (#1212). The relay stores a state of `fMultiBCWord`; the certificate
is parametric in an encoding of that state for which the broadcast transitions are polynomial-time
(`fMultiBCWord_exists_computable_steps` provides one).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.encRelayState`,
  `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.relayStateDecoder`: codec of the relay state over a
  codec of the broadcast state.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.oppt_relayHandle`: the relay handler is oracle PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability Turing.MultiTapeTM MultiHComProtocolWord

/-! ### State codec -/

/-- Framed binary encoding of the relay state over an encoding `eB` of the broadcast state:
right-nested `encProd` of `bc` (`eB`), `view` (`encFinFn n (encMultiHComPubWordState n)`), and `log`
(`encList` of `((receiver, committer), action)` pairs with `encFinEnum (Fin n)` and
`encHComBackdoor`). -/
enc_structure encRelayState (n : ℕ) (eB : MultiBCState n ↪ List Bool) :
    MultiHComBCRelayState n where
  bc : eB,
  view : (encFinFn n (encMultiHComPubWordState n)),
  log : (encList (encProd (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) encHComBackdoor))

/-- Total decoder for `encRelayState n eB` (`n ≥ 1`). -/
@[expose] def relayStateDecoder {n : ℕ} [NeZero n] {eB : MultiBCState n ↪ List Bool}
    (dB : Decoder eB) : Decoder (encRelayState n eB) :=
  (dB.pair ((Decoder.finFn n (multiHComPubWordStateDecoder n)).pair (Decoder.list
    (((WordPort.finDecoder n).pair (WordPort.finDecoder n)).pair hcomBackdoorDecoder)))).map
    (fun ⟨bc, view, log⟩ => ⟨bc, view, log⟩) (fun s => (s.bc, s.view, s.log))
    (fun _ => rfl) (fun _ => rfl)

@[local fun_prop]
private theorem computable_relay_view_apply {n : ℕ} {eB : MultiBCState n ↪ List Bool} {α : Type}
    {ea : α ↪ List Bool} {s : α → MultiHComBCRelayState n} {i : α → Fin n}
    (hs : ComputableInPolyTime s ea (encRelayState n eB))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (s a).view (i a)) ea (encMultiHComPubWordState n) :=
  ComputableInPolyTime.finFn_apply' (encRelayState_view_polyTime n eB hs) hi

variable {n : ℕ} [NeZero n] {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}

/-! ### Queries to the shared-transcript protocol -/

/-- Word interface of the network the relay attacks. -/
private noncomputable abbrev relayIface (n : ℕ) [NeZero n] : WordInterface (RelaySpec n) :=
  WordInterface.net (multiHComRealNetPort n)

private theorem oppt_relayCall_bind {q : α → MultiHComCompNetQ n}
    {k : α → MultiHComCompNetR → ProbOracleComp (RelaySpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (multiHComCompNetPort n).query)
    (hk : IsOraclePPTOn (encProd ea (multiHComCompNetPort n).reply) ec fun p =>
      ProbOracleComp.lowerWith (relayIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayCall (q a) >>= k a) := by
  let unwrap : MultiHComRealR n → MultiHComCompNetR := fun
    | .inr r => r
    | .inl _ => .inl .ack
  have hunwrap : ComputableInPolyTime unwrap (multiHComRealNetPort n).reply
      (multiHComCompNetPort n).reply :=
    (ComputableInPolyTime.sumElim (.const (.inl .ack)) .id').of_enc_eq fun r => by
      rcases r with _ | _ <;> rfl
  have hreq : ComputableInPolyTime (fun a => (.inr (q a) : MultiHComRealQ n)) ea
      (multiHComRealNetPort n).query := by
    refine (by realize_ppt : ComputableInPolyTime (fun a => (.inr (q a) : MultiHComRealQ n)) ea
      (encSum (multiHComPartyPort n).query (multiHComCompNetPort n).query)).of_enc_eq fun _ => rfl
  have hk' := hk.preprocess ((ComputableInPolyTime.fst ea encBits).prod
    (hunwrap.comp ((multiHComRealNetPort n).replyDecoder.computableInPolyTime.comp
      (.snd ea encBits))))
  refine ((relayIface n).isOraclePPTOn_lowerWith_queryBind (q := fun a => .inr (q a))
    (k := fun a w => k a (unwrap ((multiHComRealNetPort n).replyDecoder.decode w))) (.const ())
    hreq.encoding_comp hlim hk').of_eq fun a => ?_
  refine congrArg (ProbOracleComp.lowerWith (relayIface n) (lim a)) ?_
  refine Eq.trans ?_ (bind_map_left _ _ _).symm
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  exact congrArg (fun r => k a (unwrap r)) ((multiHComRealNetPort n).replyDecoder.decode_enc r)

private theorem oppt_relayCall_then {q : α → MultiHComCompNetQ n}
    {k : α → ProbOracleComp (RelaySpec n) γ} (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (multiHComCompNetPort n).query)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (relayIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayCall (q a) >>= fun _ => k a) :=
  oppt_relayCall_bind hlim hq (hk.preprocess (.fst _ _))

@[local fun_prop]
private theorem computable_outer {q : α → MultiHComNetQ n}
    (hq : ComputableInPolyTime q ea (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun a => (.outer (q a) : MultiHComCompNetQ n)) ea
      (multiHComCompNetPort n).query :=
  (by realize_ppt : ComputableInPolyTime (fun a => (.inl (q a) : MultiHComNetQ n ⊕
    (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor))) ea
      (encMultiHComCompNetQPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_sub {e : α → Fin (pairCount n)}
    {q : α → RoutedNetQ n HComInput HCom2Backdoor}
    (he : ComputableInPolyTime e ea (encFinEnum (Fin (pairCount n))))
    (hq : ComputableInPolyTime q ea (multiHComSubNetPort n).query) :
    ComputableInPolyTime (fun a => (.sub (e a) (q a) : MultiHComCompNetQ n)) ea
      (multiHComCompNetPort n).query := by
  have hq' : ComputableInPolyTime q ea
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor) :=
    hq.of_enc_eq fun _ => rfl
  exact (by realize_ppt : ComputableInPolyTime (fun a => (.inr (e a, q a) : MultiHComNetQ n ⊕
    (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor))) ea
      (encMultiHComCompNetQPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_replySub {r : α → MultiHComCompNetR}
    (hr : ComputableInPolyTime r ea (multiHComCompNetPort n).reply) :
    ComputableInPolyTime (fun a => replySub (r a)) ea (multiHComSubNetPort n).reply :=
  ((ComputableInPolyTime.sumElim (.const (.inl none)) .id').comp hr).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases r a <;> rfl

private theorem computable_replyBit {r : α → MultiHComCompNetR}
    (hr : ComputableInPolyTime r ea (multiHComCompNetPort n).reply) :
    ComputableInPolyTime (fun a => replyBit (r a)) ea (encSilentOption encBool) := by
  have hto : ComputableInPolyTime multiHComNetREquiv encMultiHComNetR
      (encSum encUnit (encSilentOption encBool)) := .of_eq fun _ => rfl
  have hnet := (ComputableInPolyTime.sumElim (encA := encUnit) (encB := encSilentOption encBool)
    (f := fun _ => none) (g := id) (.const none) .id').comp hto
  refine ((ComputableInPolyTime.sumElim (g := fun _ => none) hnet
    (.const none)).comp hr).of_enc_eq fun a => ?_
  dsimp only [Function.comp_apply]
  rcases r a with (_ | _) | _ <;> rfl

private theorem oppt_relaySyncPeers {C : α → Finset (Fin n)} {f : α → Fin n → MultiHComNetQ n}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hf : ∀ j, ComputableInPolyTime (fun a => f a j) ea (encMultiHComNetQ n)) :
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

private theorem oppt_relaySyncPeers_then {C : α → Finset (Fin n)}
    {f : α → Fin n → MultiHComNetQ n}
    {k : α → ProbOracleComp (RelaySpec n) γ} (hlim : ComputableInPolyTime lim ea encUnary)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hf : ∀ j, ComputableInPolyTime (fun a => f a j) ea (encMultiHComNetQ n))
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (relayIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (relayIface n) (lim a)
      (relaySyncPeers (C a) (f a) >>= fun _ => k a) :=
  (relayIface n).isOraclePPTOn_lowerWith_bind (k := fun a _ => k a)
    (oppt_relaySyncPeers hlim hC hf) (hk.preprocess (.fst ea encUnit))

omit [NeZero n] in
private theorem computable_peerKey {ck : α → CheckKey n}
    (hck : ComputableInPolyTime ck ea (encCheckKey n)) (j : Fin n) :
    ComputableInPolyTime (fun a => (⟨j, ck a⟩ : VerKey n)) ea (encVerKey n) := by
  have hj : ComputableInPolyTime (fun _ : α => j) ea (encFinEnum (Fin n)) := .const j
  realize_ppt

/-! ### Establishing a message -/

private def confirmRound {n : ℕ} (C : Finset (Fin n)) (vk : VerKey n) (ch z : Bool) :
    ProbOracleComp (RelaySpec n) (Option Bool) :=
  relaySyncPeers C (fun j => .ackMask ⟨j, vk.check⟩) >>= fun _ =>
  relayCall (.outer (.sampleChallenge vk.check ch)) >>= fun _ =>
  relayCall (.outer (.respondCheck vk.check z)) >>= fun _ =>
  relaySyncPeers C (fun j => .verifyCheck ⟨j, vk.check⟩) >>= fun _ =>
  relayCall (.outer (.verifyCheck vk)) >>= fun _ => pure (some true)

private theorem oppt_confirmRound {C : α → Finset (Fin n)} {vk : α → VerKey n} {ch z : α → Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hvk : ComputableInPolyTime vk ea (encVerKey n)) (hch : ComputableInPolyTime ch ea encBool)
    (hz : ComputableInPolyTime z ea encBool) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (confirmRound (C a) (vk a) (ch a) (z a)) := by
  have hck : ComputableInPolyTime (fun a => (vk a).check) ea (encCheckKey n) := by realize_ppt
  refine oppt_relaySyncPeers_then hlim hC
    (fun j => computable_multiHComNetQ_ackMask (computable_peerKey hck j)) ?_
  refine oppt_relayCall_then hlim (by realize_ppt) (oppt_relayCall_then hlim (by realize_ppt) ?_)
  exact oppt_relaySyncPeers_then hlim hC
    (fun j => computable_multiHComNetQ_verifyCheck (computable_peerKey hck j))
    (oppt_relayCall_then hlim (by realize_ppt)
      ((relayIface n).isOraclePPTOn_lowerWith_pure (.const (some true))))

private theorem relayVerify_eq {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (vk : VerKey n) (ch z : Bool)
    (log : List ((Fin n × Fin n) × HComBackdoor)) :
    relayVerify κ C vk ch z log = (findPair? vk.verifier vk.check.sender).elim (pure none) fun e =>
      if log.contains ((vk.verifier, vk.check.sender), .deliverOpen
          (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch)) then
        relayCall (.sub e (.inr ⟨pairRoleOf vk.check.sender vk.verifier, .queryOpen
          (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch)⟩)) >>= fun r =>
        if replySub r = .inr (some (.openedLin
            (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch) z)) then
          confirmRound C vk ch z
        else pure none
      else pure none := by
  dsimp only [relayVerify, findPair?]
  by_cases hne : vk.verifier ≠ vk.check.sender
  · rw [dite_eq_left hne, dite_eq_left hne]
    rfl
  · rw [dite_eq_right hne, dite_eq_right hne]
    rfl

omit [NeZero n] in
private theorem computable_findPair {vk : α → VerKey n}
    (hvk : ComputableInPolyTime vk ea (encVerKey n)) :
    ComputableInPolyTime (fun a => findPair? (vk a).verifier (vk a).check.sender) ea
      (encSilentOption (encFinEnum (Fin (pairCount n)))) := by
  have h : ComputableInPolyTime (fun p : Fin n × Fin n => findPair? p.1 p.2)
      (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n)))
      (encSilentOption (encFinEnum (Fin (pairCount n)))) := .of_finite _
  exact h.comp (g := fun a => ((vk a).verifier, (vk a).check.sender)) (by realize_ppt)

private theorem computable_openQuery {vk : α → VerKey n} {ids : α → List ℕ}
    (hvk : ComputableInPolyTime vk ea (encVerKey n))
    (hids : ComputableInPolyTime ids ea (encList encNat)) :
    ComputableInPolyTime (fun a => (.inr ⟨pairRoleOf (vk a).check.sender (vk a).verifier,
      .queryOpen (ids a)⟩ : RoutedNetQ n HComInput HCom2Backdoor)) ea
      (multiHComSubNetPort n).query := by
  have h : ComputableInPolyTime (fun p : Fin n × Fin n => pairRoleOf p.1 p.2)
      (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) (encFinEnum (Fin 2)) := .of_finite _
  have hrole : ComputableInPolyTime (fun a => pairRoleOf (vk a).check.sender (vk a).verifier) ea
      (encFinEnum (Fin 2)) :=
    h.comp (g := fun a => ((vk a).check.sender, (vk a).verifier)) (by realize_ppt)
  have hq : ComputableInPolyTime (fun a => (⟨pairRoleOf (vk a).check.sender (vk a).verifier,
      .queryOpen (ids a)⟩ : HCom2Backdoor)) ea encHCom2Backdoor := by realize_ppt
  exact (by realize_ppt : ComputableInPolyTime (fun a => (.inr
    ⟨pairRoleOf (vk a).check.sender (vk a).verifier, .queryOpen (ids a)⟩ :
      RoutedNetQ n HComInput HCom2Backdoor)) ea
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor)).of_enc_eq fun _ => rfl

private theorem computable_openedReply {ids : α → List ℕ} {z : α → Bool}
    (hids : ComputableInPolyTime ids ea (encList encNat)) (hz : ComputableInPolyTime z ea encBool) :
    ComputableInPolyTime (fun a => (.inr (some (.openedLin (ids a) (z a))) :
      RoutedNetR HComOutput (Option HComOutput))) ea (multiHComSubNetPort n).reply :=
  (by realize_ppt : ComputableInPolyTime (fun a => (.inr (some (.openedLin (ids a) (z a))) :
    RoutedNetR HComOutput (Option HComOutput))) ea
      (encSum (encSilentOption encHComOutput) (encSilentOption encHComOutput))).of_enc_eq
    fun _ => rfl

private theorem oppt_relayVerify {κ : α → ℕ} {C : α → Finset (Fin n)} {vk : α → VerKey n}
    {ch z : α → Bool} {log : α → List ((Fin n × Fin n) × HComBackdoor)}
    (hlim : ComputableInPolyTime lim ea encUnary) (hκ : ComputableInPolyTime κ ea encNat)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hvk : ComputableInPolyTime vk ea (encVerKey n)) (hch : ComputableInPolyTime ch ea encBool)
    (hz : ComputableInPolyTime z ea encBool)
    (hlog : ComputableInPolyTime log ea (encList (encProd
      (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) encHComBackdoor))) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayVerify (κ a) (C a) (vk a) (ch a) (z a) (log a)) := by
  let I := relayIface n
  have hids : ComputableInPolyTime (fun a => multiHComCheckIds (κ a) (vk a).check.id
      (vk a).check.challenger (vk a).check.round (ch a)) ea (encList encNat) := by realize_ppt
  have hpair := computable_findPair (vk := vk) hvk
  have hopen := computable_openQuery hvk hids
  have hval := computable_openedReply (n := n) hids hz
  simp only [relayVerify_eq]
  refine I.isOraclePPTOn_lowerWith_optionCases (encFinEnum (Fin (pairCount n))) hpair ?_
    (I.isOraclePPTOn_lowerWith_pure (.const none))
  refine I.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (.const none))
  refine oppt_relayCall_bind (by realize_ppt)
    (computable_sub (.snd _ _) (hopen.comp (.fst _ _))) ?_
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (.const none))
  exact (oppt_confirmRound hlim hC hvk hch hz).preprocess
    (prepare := fun p : (α × Fin (pairCount n)) × MultiHComCompNetR => p.1.1)
    (ComputableInPolyTime.fst _ _).fst'

private theorem oppt_replyBit_relayCall {q : α → MultiHComCompNetQ n}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (multiHComCompNetPort n).query) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (replyBit <$> relayCall (q a)) :=
  (oppt_relayCall_bind (k := fun _ r => pure (replyBit r)) hlim hq
    ((relayIface n).isOraclePPTOn_lowerWith_pure (computable_replyBit (.snd _ _)))).of_eq fun a =>
      congrArg (ProbOracleComp.lowerWith (relayIface n) (lim a)) (bind_pure_comp _ _)

private theorem oppt_establishFrame {κ c : α → ℕ} {key : α → MultiHComBCKey n}
    {v : α → MultiHComPubWordState n} {prog : α → ProbOracleComp (RelaySpec n) (Option Bool)}
    (hκ : ComputableInPolyTime κ ea encNat) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n))
    (hv : ComputableInPolyTime v ea (encMultiHComPubWordState n))
    (h : IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (prog a)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (((v a).get (key a)).elim
        (if ((key a).valid (κ a) (c a) && (v a).ready (key a)) = true then prog a else pure none)
        fun b => pure (some b)) :=
  (relayIface n).isOraclePPTOn_lowerWith_optionCases encBool (computable_view_get hv hkey)
    ((relayIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
    ((relayIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) h
      ((relayIface n).isOraclePPTOn_lowerWith_pure (.const none)))

section Establish

variable {κ c : α → ℕ} {C : α → Finset (Fin n)} {v : α → MultiHComPubWordState n}
  {log : α → List ((Fin n × Fin n) × HComBackdoor)}
  (hlim : ComputableInPolyTime lim ea encUnary) (hκ : ComputableInPolyTime κ ea encNat)
  (hc : ComputableInPolyTime c ea encNat)
  (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
  (hv : ComputableInPolyTime v ea (encMultiHComPubWordState n))
  (hlog : ComputableInPolyTime log ea (encList (encProd
    (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) encHComBackdoor)))

include hlim hκ hc hv

include hlog in
private theorem oppt_establish_ackMask {vk : α → VerKey n}
    (hvk : ComputableInPolyTime vk ea (encVerKey n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayEstablish (κ a) (c a) (C a) (.ackMask (vk a)) (v a) (log a)) := by
  refine (oppt_establishFrame (key := fun a => .ackMask (vk a)) hκ hc (by realize_ppt) hv
    ((relayIface n).isOraclePPTOn_lowerWith_cond (c := fun a => received (κ a) (log a) (vk a))
      (by realize_ppt [received]) (oppt_relayCall_then (q := fun a => .outer (.ackMask (vk a)))
        hlim (by realize_ppt) ((relayIface n).isOraclePPTOn_lowerWith_pure (.const (some true))))
      ((relayIface n).isOraclePPTOn_lowerWith_pure (.const none)))).of_eq fun a => ?_
  dsimp only [relayEstablish]
  cases (v a).get (.ackMask (vk a)) <;> rfl

include hC

private theorem oppt_establish_challenge {ck : α → CheckKey n}
    (hck : ComputableInPolyTime ck ea (encCheckKey n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayEstablish (κ a) (c a) (C a) (.challenge (ck a)) (v a) (log a)) := by
  refine (oppt_establishFrame (key := fun a => .challenge (ck a)) hκ hc (by realize_ppt) hv
    (oppt_relaySyncPeers_then hlim hC
      (fun j => computable_multiHComNetQ_ackMask (computable_peerKey hck j))
      (oppt_replyBit_relayCall (q := fun a => .outer (.sampleChallenge (ck a) false)) hlim
        (by realize_ppt)))).of_eq fun a => ?_
  dsimp only [relayEstablish]
  cases (v a).get (.challenge (ck a)) <;> rfl

private theorem oppt_establish_response {ck : α → CheckKey n}
    (hck : ComputableInPolyTime ck ea (encCheckKey n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayEstablish (κ a) (c a) (C a) (.response (ck a)) (v a) (log a)) := by
  refine (oppt_establishFrame (key := fun a => .response (ck a)) hκ hc (by realize_ppt) hv
    (oppt_relaySyncPeers_then hlim hC
      (fun j => computable_multiHComNetQ_ackMask (computable_peerKey hck j))
      (oppt_relayCall_then (q := fun a => .outer (.sampleChallenge (ck a)
          (((v a).challenge.lookup (ck a)).getD false))) hlim (by realize_ppt)
        (oppt_replyBit_relayCall (q := fun a => .outer (.respondCheck (ck a) false)) hlim
          (by realize_ppt))))).of_eq fun a => ?_
  dsimp only [relayEstablish]
  cases (v a).get (.response (ck a)) <;> rfl

include hlog

private theorem oppt_establish_pubVer {vk : α → VerKey n}
    (hvk : ComputableInPolyTime vk ea (encVerKey n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayEstablish (κ a) (c a) (C a) (.pubVer (vk a)) (v a) (log a)) := by
  refine (oppt_establishFrame (key := fun a => .pubVer (vk a)) hκ hc (by realize_ppt) hv
    (oppt_relayVerify (ch := fun a => ((v a).challenge.lookup (vk a).check).getD false)
      (z := fun a => ((v a).response.lookup (vk a).check).getD false) hlim hκ hC hvk
      (by realize_ppt) (by realize_ppt) hlog)).of_eq fun a => ?_
  dsimp only [relayEstablish]
  cases (v a).get (.pubVer (vk a)) <;> rfl

private theorem oppt_relayEstablish {key : α → MultiHComBCKey n}
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a => ProbOracleComp.lowerWith (relayIface n)
      (lim a) (relayEstablish (κ a) (c a) (C a) (key a) (v a) (log a)) :=
  (isOraclePPTOn_of_multiHComBCKey_snd (f := fun x : α × MultiHComBCKey n =>
    ProbOracleComp.lowerWith (relayIface n) (lim x.1)
      (relayEstablish (κ x.1) (c x.1) (C x.1) x.2 (v x.1) (log x.1)))
    (oppt_establish_ackMask (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (oppt_establish_challenge (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (oppt_establish_response (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (oppt_establish_pubVer (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))).preprocess
    (prepare := fun a => (a, key a)) (by realize_ppt)

end Establish

/-! ### Effective backdoor actions -/

private def cmdKind : HComBackdoor → Fin 4
  | .deliverCommit _ => 1
  | .deliverOpen _ => 2
  | .abort => 3
  | .queryCommit _ | .queryOpen _ => 0

private def replyKind : RoutedNetR HComOutput (Option HComOutput) → Fin 3
  | .inr (some (.committed _)) => 1
  | .inr (some (.openedLin _ _)) => 2
  | _ => 0

private theorem takesEffect_eq (aborted : Bool) (cmd : HComBackdoor)
    (r : RoutedNetR HComOutput (Option HComOutput)) :
    takesEffect aborted cmd r = (decide (cmdKind cmd = 3) ||
      (decide (cmdKind cmd ≠ 0 ∧ (cmdKind cmd).val = (replyKind r).val) && !aborted)) := by
  cases cmd <;> rcases r with _ | _ | (_ | _ | _) <;> cases aborted <;> rfl

private theorem hcomBackdoorEquiv_polyTime :
    ComputableInPolyTime hcomBackdoorEquiv encHComBackdoor (encSum encNat (encSum (encList encNat)
      (encSum encNat (encSum (encList encNat) encUnit)))) := .of_eq fun _ => rfl

private theorem hcomOutputEquiv_polyTime :
    ComputableInPolyTime hcomOutputEquiv encHComOutput (encSum encNat
      (encSum (encProd (encList encNat) encBool) encUnit)) := .of_eq fun _ => rfl

private theorem computable_cmdKind :
    ComputableInPolyTime cmdKind encHComBackdoor (encFinEnum (Fin 4)) := by
  have h : ComputableInPolyTime (Sum.elim (fun _ => (0 : Fin 4)) <| Sum.elim (fun _ => 0) <|
      Sum.elim (fun _ => 1) <| Sum.elim (fun _ => 2) fun _ => 3) (encSum encNat
        (encSum (encList encNat) (encSum encNat (encSum (encList encNat) encUnit))))
      (encFinEnum (Fin 4)) :=
    .sumElim (.const _) (.sumElim (.const _) (.sumElim (.const _) (.sumElim (.const _) (.const _))))
  exact (h.comp hcomBackdoorEquiv_polyTime).of_enc_eq fun cmd => by cases cmd <;> rfl

private theorem computable_probe :
    ComputableInPolyTime probe encHComBackdoor encHComBackdoor := by
  have h0 {β : Type} {eb : β ↪ List Bool} :
      ComputableInPolyTime (fun _ => HComBackdoor.queryCommit 0) eb encHComBackdoor := .const _
  have h : ComputableInPolyTime (Sum.elim (fun _ => HComBackdoor.queryCommit 0) <|
      Sum.elim (fun _ => .queryCommit 0) <| Sum.elim (fun id => .queryCommit id) <|
        Sum.elim (fun ids => .queryOpen ids) fun _ => .queryCommit 0) (encSum encNat
        (encSum (encList encNat) (encSum encNat (encSum (encList encNat) encUnit))))
      encHComBackdoor :=
    .sumElim h0 (.sumElim h0 (.sumElim (by realize_ppt) (.sumElim (by realize_ppt) h0)))
  exact (h.comp hcomBackdoorEquiv_polyTime).of_enc_eq fun cmd => by cases cmd <;> rfl

private theorem computable_replyKind :
    ComputableInPolyTime replyKind (multiHComSubNetPort n).reply (encFinEnum (Fin 3)) := by
  have ho : ComputableInPolyTime (Sum.elim (fun _ => (1 : Fin 3)) <| Sum.elim (fun _ => 2)
      fun _ => 0) (encSum encNat (encSum (encProd (encList encNat) encBool) encUnit))
      (encFinEnum (Fin 3)) := .sumElim (.const _) (.sumElim (.const _) (.const _))
  have ho' := ho.comp hcomOutputEquiv_polyTime
  have hopt := ComputableInPolyTime.optionElimWithInput (encA := encSilentOption encHComOutput)
    (value := id) (fallback := fun _ => (0 : Fin 3))
    (body := fun _ o => (Sum.elim (fun _ => (1 : Fin 3)) <| Sum.elim (fun _ => 2) fun _ => 0)
      (hcomOutputEquiv o)) (by realize_ppt) (.const (0 : Fin 3))
    (ho'.comp (by realize_ppt : ComputableInPolyTime
      (fun p : Option HComOutput × HComOutput => p.2)
      (encProd (encSilentOption encHComOutput) encHComOutput) encHComOutput))
  refine (ComputableInPolyTime.sumElim (encA := encSilentOption encHComOutput)
    (f := fun _ => (0 : Fin 3)) (.const _) hopt).of_enc_eq fun r => ?_
  rcases r with _ | _ | (_ | _ | _) <;> rfl

private theorem computable_logBackdoor {eB : MultiBCState n ↪ List Bool} (e : Fin (pairCount n))
    {s : α → MultiHComBCRelayState n} {bq : α → HCom2Backdoor}
    {r : α → RoutedNetR HComOutput (Option HComOutput)}
    (hs : ComputableInPolyTime s ea (encRelayState n eB))
    (hbq : ComputableInPolyTime bq ea encHCom2Backdoor)
    (hr : ComputableInPolyTime r ea (multiHComSubNetPort n).reply) :
    ComputableInPolyTime (fun a => if takesEffect
        ((s a).log.contains (pairLink e (bq a).sender, .abort)) (bq a).cmd (r a) then
        { s a with log := (pairLink e (bq a).sender, (bq a).cmd) :: (s a).log }
      else s a) ea (encRelayState n eB) := by
  have hlink : ComputableInPolyTime (fun a => pairLink e (bq a).sender) ea
      (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 2)) (pairLink e)).comp
      (by realize_ppt : ComputableInPolyTime (fun a => (bq a).sender) ea (encFinEnum (Fin 2)))
  have habort : ComputableInPolyTime (fun a =>
      (s a).log.contains (pairLink e (bq a).sender, .abort)) ea encBool := by realize_ppt
  have hfin : ComputableInPolyTime (fun p : Bool × (Fin 4 × Fin 3) => decide (p.2.1 = 3) ||
      (decide (p.2.1 ≠ 0 ∧ p.2.1.val = p.2.2.val) && !p.1))
      (encProd encBool (encProd (encFinEnum (Fin 4)) (encFinEnum (Fin 3)))) encBool :=
    .of_finite _
  have hk := computable_cmdKind.comp
    (by realize_ppt : ComputableInPolyTime (fun a => (bq a).cmd) ea encHComBackdoor)
  have heff : ComputableInPolyTime (fun a => takesEffect
      ((s a).log.contains (pairLink e (bq a).sender, .abort)) (bq a).cmd (r a)) ea encBool :=
    (hfin.comp (habort.prod (hk.prod ((computable_replyKind (n := n)).comp hr)))).of_enc_eq
      fun a => by
        dsimp only [Function.comp_apply]
        rw [takesEffect_eq]
  realize_ppt

/-! ### Relay state updates -/

section Handler

variable {eB : MultiBCState n ↪ List Bool}
  (hIn : ComputableInPolyTime (fun x : (Fin n × MultiBCInput n) × MultiBCState n =>
    x.2.onInput x.1.1 x.1.2) (encProd (multiBCPartyPort n).query eB)
    (encProd (multiBCPartyPort n).reply eB))
  (hBack : ComputableInPolyTime (fun x : MultiBCBackQ n × MultiBCState n => x.2.onBackdoor x.1)
    (encProd (multiBCBackPort n).query eB) (encProd (multiBCBackPort n).reply eB))

include hIn

private theorem computable_emit {κ c : α → ℕ} {key : α → MultiHComBCKey n} {b : α → Bool}
    {s : α → MultiHComBCRelayState n}
    (hκ : ComputableInPolyTime κ ea encNat) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n))
    (hb : ComputableInPolyTime b ea encBool)
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => emit (κ a) (c a) (key a) (b a) (s a)) ea
      (encRelayState n eB) := by
  have hq := computable_bcInput (x := fun a => some [b a]) (computable_bcKey_sender hkey)
    (computable_bcSid hκ hkey) (by realize_ppt)
  have hstep := (hIn.comp (hq.prod (encRelayState_bc_polyTime n eB hs))).snd'
  have hstep' : ComputableInPolyTime (fun a => ((s a).bc.onInput (key a).sender
      ((key a).bcSid (κ a), .broadcast [b a])).2) ea eB := hstep
  have hview := computable_view_record
    (computable_relay_view_apply hs (computable_bcKey_sender hkey)) hκ hc hkey hb
  dsimp only [emit]
  realize_ppt

private theorem computable_receive {κ c : α → ℕ} {i : α → Fin n} {key : α → MultiHComBCKey n}
    {s : α → MultiHComBCRelayState n}
    (hκ : ComputableInPolyTime κ ea encNat) (hc : ComputableInPolyTime c ea encNat)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n))
    (hs : ComputableInPolyTime s ea (encRelayState n eB)) :
    ComputableInPolyTime (fun a => receive (κ a) (c a) (i a) (key a) (s a)) ea
      (encRelayState n eB) := by
  have hq := computable_bcInput (x := fun _ : α => none) hi (computable_bcSid hκ hkey) (.const none)
  have hstep := hIn.comp (hq.prod (encRelayState_bc_polyTime n eB hs))
  have hres : ComputableInPolyTime (fun a => ((s a).bc.onInput (i a)
      ((key a).bcSid (κ a), .poll)).2) ea eB := hstep.snd'
  have hbit : ComputableInPolyTime (fun a => multiHComBCReadBit ((s a).bc.onInput (i a)
      ((key a).bcSid (κ a), .poll)).1) ea (encSilentOption encBool) :=
    computable_multiHComBCReadBit hstep.fst'
  have hview := computable_view_record (b := fun p : α × Bool => p.2)
    (computable_relay_view_apply (hs.comp (.fst ea encBool)) (hi.comp (.fst ea encBool)))
    (hκ.comp (.fst ea encBool)) (hc.comp (.fst ea encBool)) (hkey.comp (.fst ea encBool))
    (.snd ea encBool)
  have hupd : ComputableInPolyTime (fun a => (multiHComBCReadBit ((s a).bc.onInput (i a)
      ((key a).bcSid (κ a), .poll)).1).elim (s a).view fun b =>
        Function.update (s a).view (i a) (((s a).view (i a)).record (κ a) (c a) (key a) b)) ea
      (encFinFn n (encMultiHComPubWordState n)) := by
    refine ComputableInPolyTime.optionElimWithInput
      (body := fun a b => Function.update (s a).view (i a)
        (((s a).view (i a)).record (κ a) (c a) (key a) b)) hbit (by realize_ppt) ?_
    dsimp only [Function.comp_def] at hview
    realize_ppt
  dsimp only [receive]
  realize_ppt

/-! ### Relay handlers -/

/-- Encoding of a handler input: left-nested `encProd` of
`((encPPTParam n, encRelayState n eB), eQ)` holding parameters, relay state, and a query. -/
noncomputable abbrev encRelayCtx {Q : Type} (n : ℕ) (eB : MultiBCState n ↪ List Bool)
    (eQ : Q ↪ List Bool) : ((PPTParam n × MultiHComBCRelayState n) × Q) ↪ List Bool :=
  encProd (encProd (encPPTParam n) (encRelayState n eB)) eQ

omit hIn in
private theorem oppt_map {β δ : Type} {eb : β ↪ List Bool} {ed : δ ↪ List Bool} {g : β → δ}
    {prog : α → ProbOracleComp (RelaySpec n) β}
    (h : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (relayIface n) (lim a) (prog a))
    (hg : ComputableInPolyTime g eb ed) :
    IsOraclePPTOn ea ed fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (g <$> prog a) :=
  (h.map hg).of_eq fun _ => (ProbOracleComp.lowerWith_map _ _ _ _).symm

omit hIn [NeZero n] in
private theorem relayOuter_step_eq (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (s : MultiHComBCRelayState n) :
    relayOuter κ c C (.step q) s = q.bcKey.elim
      (if (q.deliverTarget?.elim true fun t =>
          (s.view q.actor).canDeliverCommit κ t.1 t.2) = true then
        relayCall (.outer q) >>= fun _ => pure s
      else pure s) fun key =>
        if key.sender ∈ C then pure s
        else relayEstablish κ c C key (s.view key.sender) s.log >>= fun o =>
          pure (o.elim s fun b => emit κ c key b s) := by
  dsimp only [relayOuter, forwardable]
  cases q.bcKey with
  | none => rfl
  | some key =>
    dsimp only [Option.elim_some]
    split_ifs
    · rfl
    · exact (bind_pure_comp _ _).symm

/-- The relay's handler for one protocol step is oracle PPT. -/
private theorem oppt_relayOuter_step {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encRelayCtx n eB (encMultiHComNetQ n)) (encRelayState n eB) fun x =>
      ProbOracleComp.lowerWith (relayIface n) x.1.1.replyBound (relayOuter x.1.1.secParam
        (cap x.1.1.secParam) x.1.1.corrupted (.step x.2) x.1.2) := by
  let I := relayIface n
  have hκ : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      MultiHComNetQ n => x.1.1.secParam) (encRelayCtx n eB (encMultiHComNetQ n)) encUnary := by
    realize_ppt
  have hc := hcap.comp hκ
  have hfwd : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      MultiHComNetQ n => x.2.deliverTarget?.elim true fun t =>
        (x.1.2.view x.2.actor).canDeliverCommit x.1.1.secParam t.1 t.2)
      (encRelayCtx n eB (encMultiHComNetQ n)) encBool :=
    ComputableInPolyTime.optionElimWithInput (body := fun (x :
      (PPTParam n × MultiHComBCRelayState n) × MultiHComNetQ n) (t : Fin n × ℕ) =>
        (x.1.2.view x.2.actor).canDeliverCommit x.1.1.secParam t.1 t.2)
      (computable_multiHComNetQ_deliverTarget? (.snd _ _)) (.const true)
      (computable_view_canDeliverCommit (computable_relay_view_apply (eB := eB)
        (by realize_ppt) (by realize_ppt)) (by realize_ppt) (by realize_ppt) (by realize_ppt))
  simp only [relayOuter_step_eq]
  refine I.isOraclePPTOn_lowerWith_optionCases (encMultiHComBCKey n)
    (computable_multiHComNetQ_bcKey (.snd _ _)) ?_ (I.isOraclePPTOn_lowerWith_cond hfwd
      (oppt_relayCall_then (by realize_ppt) (computable_outer (.snd _ _))
        (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt)
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine I.isOraclePPTOn_lowerWith_bind (oppt_relayEstablish (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _)) ?_
  let eZ := encProd (encProd (encRelayCtx n eB (encMultiHComNetQ n)) (encMultiHComBCKey n))
    (encSilentOption encBool)
  exact I.isOraclePPTOn_lowerWith_pure (ComputableInPolyTime.optionElimWithInput (encA := eZ)
    (value := fun z => z.2) (fallback := fun z => z.1.1.1.2)
    (body := fun z b => emit z.1.1.1.1.secParam (cap z.1.1.1.1.secParam) z.1.2 b z.1.1.1.2)
    (.snd _ _) (by realize_ppt) (computable_emit (ea := encProd eZ encBool)
      (κ := fun y => y.1.1.1.1.1.secParam) (c := fun y => cap y.1.1.1.1.1.secParam)
      (key := fun y => y.1.1.2) (b := fun y => y.2) (s := fun y => y.1.1.1.1.2) hIn
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _) (by realize_ppt)))

/-- The relay's handler for polling a broadcast session is oracle PPT. -/
private theorem oppt_relayOuter_recv {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encRelayCtx n eB (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n)))
      (encRelayState n eB) fun x =>
      ProbOracleComp.lowerWith (relayIface n) x.1.1.replyBound (relayOuter x.1.1.secParam
        (cap x.1.1.secParam) x.1.1.corrupted (.recv x.2.1 x.2.2) x.1.2) := by
  let eX := encRelayCtx n eB (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))
  have hκ : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      (Fin n × MultiHComBCKey n) => x.1.1.secParam) eX encUnary := by realize_ppt
  have hc := hcap.comp hκ
  have hrec := computable_receive (ea := eX) (κ := fun x => x.1.1.secParam)
    (c := fun x => cap x.1.1.secParam) (i := fun x => x.2.1) (key := fun x => x.2.2)
    (s := fun x => x.1.2) hIn (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)
  exact (relayIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)

omit hIn in
private theorem oppt_relayPair_party (e : Fin (pairCount n)) {s : α → MultiHComBCRelayState n}
    {x : α → Fin n × HComInput} (hlim : ComputableInPolyTime lim ea encUnary)
    (hs : ComputableInPolyTime s ea (encRelayState n eB))
    (hx : ComputableInPolyTime x ea (encProd (encFinEnum (Fin n)) encHComInput)) :
    IsOraclePPTOn ea (encProd (multiHComSubNetPort n).reply (encRelayState n eB)) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayPair e (.inl (x a)) (s a)) := by
  have hq : ComputableInPolyTime (fun a => (.inl (x a) : RoutedNetQ n HComInput HCom2Backdoor)) ea
      (multiHComSubNetPort n).query :=
    (by realize_ppt : ComputableInPolyTime (fun a =>
      (.inl (x a) : RoutedNetQ n HComInput HCom2Backdoor)) ea
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor)).of_enc_eq fun _ => rfl
  exact (oppt_relayCall_bind (q := fun a => .sub e (.inl (x a)))
    (k := fun a r => pure (replySub r, s a)) hlim (computable_sub (.const e) hq)
    ((relayIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun a =>
      congrArg (ProbOracleComp.lowerWith (relayIface n) (lim a)) (bind_pure_comp _ _)

omit hIn in
/-- The relay's handler for the backdoor of a pairwise session is oracle PPT. -/
private theorem oppt_relayPair_backdoor (e : Fin (pairCount n)) {s : α → MultiHComBCRelayState n}
    {bq : α → HCom2Backdoor} (hlim : ComputableInPolyTime lim ea encUnary)
    (hs : ComputableInPolyTime s ea (encRelayState n eB))
    (hbq : ComputableInPolyTime bq ea encHCom2Backdoor) :
    IsOraclePPTOn ea (encProd (multiHComSubNetPort n).reply (encRelayState n eB)) fun a =>
      ProbOracleComp.lowerWith (relayIface n) (lim a) (relayPair e (.inr (bq a)) (s a)) := by
  have hq {f : α → HCom2Backdoor} (hf : ComputableInPolyTime f ea encHCom2Backdoor) :
      ComputableInPolyTime (fun a => (.sub e (.inr (f a)) : MultiHComCompNetQ n)) ea
        (multiHComCompNetPort n).query :=
    computable_sub (.const e) ((by realize_ppt : ComputableInPolyTime (fun a =>
      (.inr (f a) : RoutedNetQ n HComInput HCom2Backdoor)) ea
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor)).of_enc_eq fun _ => rfl)
  have hprobe : ComputableInPolyTime (fun a => (⟨(bq a).sender, probe (bq a).cmd⟩ : HCom2Backdoor))
      ea encHCom2Backdoor := by
    have hcmd := computable_probe.comp (by realize_ppt : ComputableInPolyTime
      (fun a => (bq a).cmd) ea encHComBackdoor)
    realize_ppt
  let eZ := encProd (encProd ea (multiHComCompNetPort n).reply) (multiHComCompNetPort n).reply
  have hfst : ComputableInPolyTime (fun z : (α × MultiHComCompNetR) × MultiHComCompNetR => z.1.1)
      eZ ea := (ComputableInPolyTime.fst _ _).fst'
  exact oppt_relayCall_bind hlim (hq hprobe) (oppt_relayCall_bind
    (q := fun y : α × MultiHComCompNetR => .sub e (.inr (bq y.1))) (hlim.comp (.fst _ _))
    ((hq hbq).comp (.fst _ _)) ((relayIface n).isOraclePPTOn_lowerWith_pure
      ((by realize_ppt : ComputableInPolyTime (fun z : (α × MultiHComCompNetR) ×
        MultiHComCompNetR => replySub z.2) eZ (multiHComSubNetPort n).reply).prod
          (computable_logBackdoor e (hs.comp hfst) (hbq.comp hfst) (by realize_ppt)))))

include hBack

/-- The relay's handler for the routed port of the broadcast slot is oracle PPT. -/
private theorem oppt_relayBroadcast :
    IsOraclePPTOn (encRelayCtx n eB (multiBCNetPort n).query)
      (encProd (multiBCNetPort n).reply (encRelayState n eB)) fun x =>
      ProbOracleComp.lowerWith (relayIface n) x.1.1.replyBound
        (pure (relayBroadcast x.1.1.corrupted x.2 x.1.2)) := by
  let I := relayIface n
  refine IsOraclePPTOn.of_sum_snd (eb := (multiBCPartyPort n).query)
    (ec := (multiBCBackPort n).query) (I.isOraclePPTOn_lowerWith_pure ?_)
    (I.isOraclePPTOn_lowerWith_pure ?_)
  · let eX := encRelayCtx n eB (multiBCPartyPort n).query
    have hs : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      (Fin n × MultiBCInput n) => x.1.2) eX (encRelayState n eB) := by realize_ppt
    have hC : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      (Fin n × MultiBCInput n) => x.1.1.corrupted) eX (encFinite (Finset (Fin n))) := by
      realize_ppt
    have hq : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      (Fin n × MultiBCInput n) => x.2) eX (multiBCPartyPort n).query := .snd _ _
    have hi : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
        (Fin n × MultiBCInput n) => x.2.1) eX (encFinEnum (Fin n)) :=
      (hq.of_enc_eq fun _ => rfl : ComputableInPolyTime _ eX
        (encProd (encFinEnum (Fin n)) (multiBCInputPort n).query)).fst'
    have hres := hIn.comp (hq.prod (encRelayState_bc_polyTime n eB hs))
    have hbc := hres.snd'
    have hr := hres.fst'
    have hsilent : ComputableInPolyTime (fun _ : (PPTParam n × MultiHComBCRelayState n) ×
        (Fin n × MultiBCInput n) => (none : Option (BroadcastOutput (List Bool)))) eX
        (multiBCPartyPort n).reply := .const none
    have hstep : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
        (Fin n × MultiBCInput n) => if x.2.1 ∈ x.1.1.corrupted then
          ((.inl (x.1.2.bc.onInput x.2.1 x.2.2).1 : RoutedNetR _ (BroadcastBackR n (List Bool))),
            { x.1.2 with bc := (x.1.2.bc.onInput x.2.1 x.2.2).2 })
        else (.inl none, x.1.2)) eX (encProd (encSum (multiBCPartyPort n).reply
          (multiBCBackPort n).reply) (encRelayState n eB)) := by
      realize_ppt
    refine hstep.of_enc_eq fun x => ?_
    dsimp only [relayBroadcast]
    rw [routedPure_inl]
    split_ifs <;> rfl
  · let eX := encRelayCtx n eB (multiBCBackPort n).query
    have hs : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      MultiBCBackQ n => x.1.2) eX (encRelayState n eB) := by realize_ppt
    have hres := hBack.comp ((ComputableInPolyTime.snd (encProd (encPPTParam n)
      (encRelayState n eB)) (multiBCBackPort n).query).prod (encRelayState_bc_polyTime n eB hs))
    have hbc := hres.snd'
    have hr := hres.fst'
    exact (by realize_ppt : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCRelayState n) ×
      MultiBCBackQ n => ((.inr (x.1.2.bc.onBackdoor x.2).1 :
        RoutedNetR (BroadcastOutput (List Bool)) _),
          { x.1.2 with bc := (x.1.2.bc.onBackdoor x.2).2 })) eX (encProd
            (encSum (multiBCPartyPort n).reply (multiBCBackPort n).reply)
              (encRelayState n eB))).of_enc_eq fun _ => rfl

/-- The handler of `multiHComBCRelay n cap` is uniform strict oracle PPT, for any encoding of the
broadcast state whose transitions are polynomial-time computable. -/
theorem oppt_relayHandle {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encRelayCtx n eB (multiHComBCRealNetPort n).query)
      (encProd (multiHComBCRealNetPort n).reply (encRelayState n eB))
      fun x : (PPTParam n × MultiHComBCRelayState n) × MultiHComBCRealQ n =>
        ProbOracleComp.lowerWith (WordInterface.net (multiHComRealNetPort n)) x.1.1.replyBound
          (((multiHComBCRelay n cap x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2) := by
  let I := relayIface n
  let eS := encRelayState n eB
  let eR := (multiHComBCRealNetPort n).reply
  have houtR : ComputableInPolyTime (fun s : MultiHComBCRelayState n =>
      ((.inr (.inl .ack) : MultiHComBCRealR n), s)) eS (encProd eR eS) :=
    (ComputableInPolyTime.const _).prod .id'
  have hsubR (j : Fin (pairCount n + 1)) : ComputableInPolyTime
      (fun res : RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j) ×
        MultiHComBCRelayState n => ((.inr (.inr ⟨j, res.1⟩) : MultiHComBCRealR n), res.2))
      (encProd (multiHComBCSubNetPort n j).reply eS) (encProd eR eS) := by
    have h := (computable_hetMultiNet_reply_sub (multiHComBCNetPort n) (multiHComBCSubNetPort n)
      j).comp (.fst (multiHComBCSubNetPort n j).reply eS)
    exact ((by realize_ppt : ComputableInPolyTime (fun res : RoutedNetR (MultiHComBCSubOut n j)
      (MultiHComBCSubBackR n j) × MultiHComBCRelayState n => (.inr (.inr ⟨j, res.1⟩) :
        MultiHComBCRealR n)) (encProd (multiHComBCSubNetPort n j).reply eS)
        (encSum (multiHComPartyPort n).reply (multiHComBCCompNetPort n).reply)).of_enc_eq
      fun _ => rfl).prod (.snd _ _)
  refine IsOraclePPTOn.of_sum_snd (eb := (multiHComPartyPort n).query)
    (ec := (multiHComBCCompNetPort n).query) (I.isOraclePPTOn_lowerWith_pure
      ((ComputableInPolyTime.const _).prod (by realize_ppt)))
    (isOraclePPTOn_of_hetMultiNet_snd (isOraclePPTOn_of_multiHComBCNetQ_snd
      (oppt_map (oppt_relayOuter_step hIn hcap) houtR)
      (oppt_map (oppt_relayOuter_recv hIn hcap) houtR)) (Fin.cases ?_ fun e => ?_))
  · exact oppt_map (oppt_relayBroadcast hIn hBack) (hsubR 0)
  · refine oppt_map (IsOraclePPTOn.of_sum_snd (eb := encProd (encFinEnum (Fin n)) encHComInput)
      (ec := encHCom2Backdoor) ?_ ?_) (hsubR e.succ)
    · exact oppt_relayPair_party e
        (s := fun x : (PPTParam n × MultiHComBCRelayState n) × _ => x.1.2) (x := fun x => x.2)
        (by realize_ppt) (by realize_ppt) (.snd _ _)
    · exact oppt_relayPair_backdoor e
        (s := fun x : (PPTParam n × MultiHComBCRelayState n) × _ => x.1.2)
        (bq := fun x => x.2) (by realize_ppt) (by realize_ppt) (.snd _ _)

end Handler

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
