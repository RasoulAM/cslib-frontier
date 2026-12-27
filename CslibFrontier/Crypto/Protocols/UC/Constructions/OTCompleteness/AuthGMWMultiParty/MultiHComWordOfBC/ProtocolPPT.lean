/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.HandlerBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.SubPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT of the Explicit-Broadcast Commitment Protocol

For fixed `n ≥ 1` and polynomial-time computable `cap`, the hybrid protocol
`multiHComHybridWordOfBC n cap` and its composition with `fMultiBCWord` and the pairwise
`fHCom2Word` sessions are uniform strict PPT (#1212).

`multiHComHybridWordOfBCCert`, `multiHComHybridWordOfBCCert_growth_replyBound`,
`computable_multiHComHybridWordOfBCBudget` and `isCostBounded_multiHComHybridWordOfBC` are exactly
the hypotheses on the caller when a hybrid protocol is composed with arbitrary strict-PPT slot
protocols, so exchanging slot `0` for a protocol realizing `fMultiBCWord` needs only a certificate
for that protocol.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComHybridWordOfBCCert`: certificate of the hybrid protocol.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWordOfBCBudget`: its request-cost budget.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComHybridWordOfBC_isPPT`,
  `Cslib.Crypto.Protocols.UC.multiHComBCSubFamily_isPPT`,
  `Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBC_isPPT`: strict-PPT certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability MultiHComProtocolWord

/-! ### Polynomial-time state access -/

@[local fun_prop]
private theorem computable_view_apply {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → MultiHComBCWordState n} {i : α → Fin n}
    (hst : ComputableInPolyTime st ea (encMultiHComBCWordState n))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).view (i a)) ea (encMultiHComPubWordState n) :=
  ComputableInPolyTime.finFn_apply' (encMultiHComBCWordState_view_polyTime n hst) hi

@[local fun_prop]
private theorem computable_party_apply {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → MultiHComBCWordState n} {i : α → Fin n}
    (hst : ComputableInPolyTime st ea (encMultiHComBCWordState n))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).party (i a)) ea (encMultiHComPartyWordState n) :=
  ComputableInPolyTime.finFn_apply' (encMultiHComBCWordState_party_polyTime n hst) hi

@[local fun_prop]
private theorem computable_recordAt {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → MultiHComBCWordState n} {κ c : α → ℕ} {i : α → Fin n}
    {key : α → MultiHComBCKey n} {b : α → Bool}
    (hst : ComputableInPolyTime st ea (encMultiHComBCWordState n))
    (hκ : ComputableInPolyTime κ ea encNat) (hc : ComputableInPolyTime c ea encNat)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n))
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => (st a).recordAt (κ a) (c a) (i a) (key a) (b a)) ea
      (encMultiHComBCWordState n) := by
  have hv := computable_view_record (computable_view_apply hst hi) hκ hc hkey hb
  realize_ppt [MultiHComBCWordState.recordAt]

variable {n : ℕ} [NeZero n]

/-- Word interface of the subroutine slots of `multiHComHybridWordOfBC n cap`. -/
noncomputable abbrev multiHComBCSubIface (n : ℕ) [NeZero n] :
    WordInterface (MultiHComBCSubSpec n) :=
  hetMultiPartyInterface (multiHComBCSubPartyPort n)

/-! ### Calls to the subroutine slots -/

private noncomputable def pairsPortMap (n : ℕ) [NeZero n] :
    WordInterface.PortMap (subIface n) (multiHComBCSubIface n) where
  queryMap c := ⟨c.session.succ, c.party, c.input⟩
  replyBack _ r := r
  channelMap := Fin.succ
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_pairsPortMap {α : Type} (prog : ProbOracleComp (MultiHComSubSpec n) α) :
    (pairsPortMap n).adapt prog = liftMultiHComPairs prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => id_map _)

variable {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}

private theorem oppt_liftMultiHComPairs {prog : α → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (h : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (prog a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (multiHComBCSubIface n) (lim a) (liftMultiHComPairs (prog a)) :=
  (WordInterface.isOraclePPTOn_lowerWith_adapt (pairsPortMap n) h hlim
    fun _ _ _ => List.length_take_le _ _).of_eq fun a =>
      congrArg (ProbOracleComp.lowerWith (multiHComBCSubIface n) (lim a))
        (adapt_pairsPortMap (prog a))

/-! ### The scheduling handler -/

private abbrev encStepOut (n : ℕ) : (MultiHComNetR × MultiHComBCWordState n) ↪ List Bool :=
  encProd encMultiHComNetR (encMultiHComBCWordState n)

private noncomputable abbrev encStepCtx {Q : Type} (n : ℕ) (eQ : Q ↪ List Bool) :
    ((PPTParam n × MultiHComBCWordState n) × Q) ↪ List Bool :=
  encProd (encProd (encPPTParam n) (encMultiHComBCWordState n)) eQ

private theorem netHandle_step_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComBCWordState n) :
    multiHComBCNetHandle κ c C (.step q) st =
      if (q.bcKey.isSome && decide (q.actor ∈ C)) = true then pure (.ack, st)
      else liftMultiHComPairs (netHandleWord κ c C q (st.localState q.actor)) >>= fun out =>
        q.bcKey.elim (pure (.ack, { st with party := out.2.party })) fun key =>
          (out.2.pub.get key).elim (pure (.ack, st)) fun b =>
            qMultiHComBC key.sender (key.bcSid κ) (.broadcast [b]) >>= fun _ =>
              pure (.ack, st.recordAt κ c key.sender key b) := by
  dsimp only [multiHComBCNetHandle]
  cases hq : q.bcKey with
  | none => rfl
  | some key =>
    rw [← MultiHComNetQ.sender_of_bcKey hq]
    simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq, Option.elim_some]
    refine if_congr Iff.rfl rfl (congrArg (_ >>= ·) (funext fun out => ?_))
    cases out.2.pub.get key <;> rfl

private theorem oppt_broadcast {st : α → MultiHComBCWordState n} {κ c : α → ℕ}
    {key : α → MultiHComBCKey n} {b : α → Bool} (hlim : ComputableInPolyTime lim ea encUnary)
    (hst : ComputableInPolyTime st ea (encMultiHComBCWordState n))
    (hκ : ComputableInPolyTime κ ea encNat) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n))
    (hb : ComputableInPolyTime b ea encBool) :
    IsOraclePPTOn ea (encStepOut n) fun a =>
      ProbOracleComp.lowerWith (multiHComBCSubIface n) (lim a)
        (qMultiHComBC (key a).sender ((key a).bcSid (κ a)) (.broadcast [b a]) >>= fun _ =>
          pure (.ack, (st a).recordAt (κ a) (c a) (key a).sender (key a) (b a))) := by
  have hs := computable_bcKey_sender hkey
  exact (multiHComBCSubIface n).isOraclePPTOn_lowerWith_queryIgnore
    (fun a => ⟨0, (key a).sender, ((key a).bcSid (κ a), .broadcast [b a])⟩)
    (.const (0 : Fin (pairCount n + 1)))
    (computable_bcInput (x := fun a => some [b a]) hs (computable_bcSid hκ hkey)
      (by realize_ppt)).encoding_comp hlim
    ((multiHComBCSubIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_step {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (encMultiHComNetQ n)) (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (multiHComBCSubIface n) x.1.1.replyBound
        (multiHComBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted (.step x.2)
          x.1.2) := by
  let I := multiHComBCSubIface n
  have hκ : ComputableInPolyTime (fun x : (PPTParam n × MultiHComBCWordState n) × MultiHComNetQ n =>
      x.1.1.secParam) (encStepCtx n (encMultiHComNetQ n)) encUnary := by realize_ppt
  have hc := hcap.comp hκ
  have hlocal : ComputableInPolyTime
      (fun x : (PPTParam n × MultiHComBCWordState n) × MultiHComNetQ n =>
        ((x.1.1, x.1.2.localState x.2.actor), x.2)) (encStepCtx n (encMultiHComNetQ n))
      (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n))
        (multiHComNetPort n).query) := by
    have h : ComputableInPolyTime
        (fun x : (PPTParam n × MultiHComBCWordState n) × MultiHComNetQ n =>
          x.1.2.localState x.2.actor) (encStepCtx n (encMultiHComNetQ n))
        (encMultiHComHybridWordState n) := by realize_ppt [MultiHComBCWordState.localState]
    exact (ComputableInPolyTime.prod (by realize_ppt) h).prod (.snd _ _)
  have hout := oppt_liftMultiHComPairs (n := n)
    (lim := fun x : (PPTParam n × MultiHComBCWordState n) × MultiHComNetQ n => x.1.1.replyBound)
    (by realize_ppt) ((oppt_netHandleWord n hcap).preprocess hlocal)
  refine IsOraclePPTOn.of_eq ?_ fun x =>
    (congrArg (ProbOracleComp.lowerWith I x.1.1.replyBound) (netHandle_step_eq _ _ _ _ _)).symm
  refine I.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)) (I.isOraclePPTOn_lowerWith_bind hout ?_)
  refine I.isOraclePPTOn_lowerWith_optionCases (encMultiHComBCKey n) (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine I.isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact oppt_broadcast (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem oppt_recv {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n)))
      (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (multiHComBCSubIface n) x.1.1.replyBound
        (multiHComBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted
          (.recv x.2.1 x.2.2) x.1.2) := by
  let I := multiHComBCSubIface n
  have hκ : ComputableInPolyTime
      (fun x : (PPTParam n × MultiHComBCWordState n) × (Fin n × MultiHComBCKey n) =>
        x.1.1.secParam)
      (encStepCtx n (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))) encUnary := by
    realize_ppt
  have hc := hcap.comp hκ
  dsimp only [multiHComBCNetHandle]
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine (I.isOraclePPTOn_lowerWith_queryBind
    (lim := fun x : (PPTParam n × MultiHComBCWordState n) × (Fin n × MultiHComBCKey n) =>
      x.1.1.replyBound)
    (q := fun x : (PPTParam n × MultiHComBCWordState n) × (Fin n × MultiHComBCKey n) =>
      ⟨0, x.2.1, (x.2.2.bcSid x.1.1.secParam, .poll)⟩)
    (k := fun x w => (multiHComBCReadBit ((multiBCPartyPort n).replyDecoder.decode w)).elim
      (pure (.ack, x.1.2)) fun b => pure (.ack, x.1.2.recordAt x.1.1.secParam
        (cap x.1.1.secParam) x.2.1 x.2.2 b)) (.const (0 : Fin (pairCount n + 1)))
    (computable_bcInput (x := fun _ => none) (by realize_ppt) (by realize_ppt)
      (.const none)).encoding_comp
    (by realize_ppt) ?_).of_eq fun x => ?_
  · have hr := (multiBCPartyPort n).replyDecoder.computableInPolyTime.comp (.snd
      (encStepCtx n (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))) encBits)
    have hbit := computable_multiHComBCReadBit hr
    exact I.isOraclePPTOn_lowerWith_optionCases encBool hbit
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · refine congrArg (ProbOracleComp.lowerWith I _) (congrArg (_ >>= ·) (funext fun r => ?_))
    rw [show (multiBCPartyPort n).replyDecoder.decode (I.reply _ r) = r from
      (multiBCPartyPort n).replyDecoder.decode_enc r]
    cases multiHComBCReadBit r <;> rfl

private theorem oppt_multiHComBCNetHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (multiHComBCNetPort n).query) (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (multiHComBCSubIface n) x.1.1.replyBound
        (multiHComBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted x.2 x.1.2) :=
  isOraclePPTOn_of_multiHComBCNetQ_snd (oppt_step hcap) (oppt_recv hcap)

/-! ### The hybrid protocol -/

/-- Strict-PPT certificate of `multiHComHybridWordOfBC n cap`. -/
noncomputable def multiHComHybridWordOfBCCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (multiHComHybridWordOfBC n cap)
      (hetMultiPartyInterface (multiHComBCSubPartyPort n))
      (WordInterface.protocol (multiHComPartyPort n) (multiHComBCNetPort n)) :=
  .ofDecoder (multiHComBCWordStateDecoder n) (multiHComPartyPort n) (multiHComBCNetPort n) {}
    (fun κ C => (multiHComHybridWordOfBC n cap κ C).handle)
    (fun κ q st =>
      let r := (st.party q.1).stepInput (cap κ) q.1 q.2
      (r.1, { st with party := Function.update st.party q.1 r.2 }))
    64 (fun _ => multiHComBCGrowthConst n) (.const _) (fun _ _ _ _ => rfl)
    (by
      have hstep := computable_partyStepInput n
      have hmem : ComputableInPolyTime (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))
          (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
      realize_ppt)
    (oppt_multiHComBCNetHandle hcap)
    (fun p q st => length_multiHComBCPartyStep_le (cap p.secParam) q.1 q.2 st)
    fun p q st y hy => length_multiHComBCNetHandle_le p.secParam (cap p.secParam) p.corrupted q st y
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)

/-- The state growth of `multiHComHybridWordOfBCCert` does not depend on the reply bound. -/
theorem multiHComHybridWordOfBCCert_growth_replyBound (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (p : PPTParam n) (b : ℕ) (w : List Bool) :
    (multiHComHybridWordOfBCCert n hcap).growth ⟨p.secParam, b, p.corrupted⟩ w ≤
      (multiHComHybridWordOfBCCert n hcap).growth p w :=
  le_rfl

/-- `multiHComHybridWordOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ`. -/
theorem multiHComHybridWordOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    HetMultiHybridProtocol.IsPPT (multiHComHybridWordOfBC n cap) (multiHComPartyPort n)
      (multiHComBCNetPort n) (multiHComBCSubPartyPort n) :=
  ⟨multiHComHybridWordOfBCCert n hcap⟩

/-- Request-cost budget of one activation of `multiHComHybridWordOfBC n cap` on the word `w`. -/
@[expose] noncomputable def multiHComHybridWordOfBCBudget (n : ℕ) [NeZero n] (p : PPTParam n)
    (w : List Bool) : ℕ :=
  multiHComBCNetCost p.secParam ((multiHComBCNetPort n).queryDecoder.decode w)

private theorem computable_stepInputs {α : Type} {ea : α ↪ List Bool} {n : ℕ} {κ : α → ℕ}
    {q : α → MultiHComNetQ n}
    (hκ : ComputableInPolyTime κ ea encNat) (hq : ComputableInPolyTime q ea (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun a => stepInputs (κ a) (q a)) ea
      (encProd encHComInput encHComInput) := by
  have hto : ComputableInPolyTime (fun a => multiHComNetQEquiv n (q a)) ea
      (encMultiHComNetQPayload n) := hq.of_enc_eq fun _ => rfl
  have hdummy : ComputableInPolyTime (fun _ : α => HComInput.queryCommit 0) ea encHComInput :=
    .const _
  refine (by realize_ppt [stepInputs] : ComputableInPolyTime (fun a =>
    (multiHComNetQEquiv n (q a)).elim (fun p => stepInputs (κ a) (.commitData p.1 p.2)) <| Sum.elim
    (fun ck => stepInputs (κ a) (.commitMask ck)) <| Sum.elim
    (fun vk => stepInputs (κ a) (.ackMask vk)) <| Sum.elim
    (fun p => stepInputs (κ a) (.sampleChallenge p.1 p.2)) <| Sum.elim
    (fun p => stepInputs (κ a) (.respondCheck p.1 p.2)) <| Sum.elim
    (fun vk => stepInputs (κ a) (.verifyCheck vk)) <| Sum.elim
    (fun p => stepInputs (κ a) (.deliverCommit p.1 p.2.1 p.2.2)) <| Sum.elim
    (fun p => stepInputs (κ a) (.execOpen p.1 p.2)) <| Sum.elim
    (fun p => stepInputs (κ a) (.deliverOpen p.1 p.2.1 p.2.2))
    (fun s => stepInputs (κ a) (.abort s))) ea
      (encProd encHComInput encHComInput)).of_enc_eq fun a => ?_
  cases q a <;> rfl

private theorem computable_stepCost {α : Type} {ea : α ↪ List Bool} {n : ℕ} {κ : α → ℕ}
    {q : α → MultiHComNetQ n}
    (hκ : ComputableInPolyTime κ ea encNat) (hq : ComputableInPolyTime q ea (encMultiHComNetQ n)) :
    ComputableInPolyTime (fun a => stepCost (κ a) (q a)) ea encUnary := by
  have hin := computable_stepInputs hκ hq
  have h1 := ComputableInPolyTime.length_bits_comp hin.fst'.encoding_comp
  have h2 := ComputableInPolyTime.length_bits_comp hin.snd'.encoding_comp
  dsimp only [stepCost]
  realize_ppt

private theorem computable_callCost {α : Type} {ea : α ↪ List Bool} {n : ℕ} {κ : α → ℕ}
    {key : α → MultiHComBCKey n} (hκ : ComputableInPolyTime κ ea encNat)
    (hkey : ComputableInPolyTime key ea (encMultiHComBCKey n)) :
    ComputableInPolyTime (fun a => multiHComBCCallCost ((key a).bcSid (κ a))) ea encUnary := by
  have hl := ComputableInPolyTime.length_bits_comp (computable_bcSid hκ hkey).encoding_comp
  dsimp only [multiHComBCCallCost]
  realize_ppt

private theorem computable_netCost {α : Type} {ea : α ↪ List Bool} {n : ℕ} {κ : α → ℕ}
    {q : α → MultiHComBCNetQ n} (hκ : ComputableInPolyTime κ ea encNat)
    (hq : ComputableInPolyTime q ea (encMultiHComBCNetQ n)) :
    ComputableInPolyTime (fun a => multiHComBCNetCost (κ a) (q a)) ea encUnary := by
  have hto : ComputableInPolyTime (fun a => multiHComBCNetQEquiv n (q a)) ea
      (encMultiHComBCNetQPayload n) := hq.of_enc_eq fun _ => rfl
  have hκ' : ComputableInPolyTime (fun p : α × MultiHComNetQ n => κ p.1)
      (encProd ea (encMultiHComNetQ n)) encNat := hκ.comp (.fst _ _)
  have hstep := computable_stepCost hκ' (.snd ea (encMultiHComNetQ n))
  have hbc := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => 0)
    (body := fun (p : α × MultiHComNetQ n) (key : MultiHComBCKey n) =>
      multiHComBCCallCost (key.bcSid (κ p.1)))
    (computable_multiHComNetQ_bcKey (.snd ea (encMultiHComNetQ n))) (.const 0)
    (computable_callCost (hκ'.comp (.fst _ _)) (.snd _ _))
  have hrecv : ComputableInPolyTime (fun p : α × (Fin n × MultiHComBCKey n) =>
      multiHComBCCallCost (p.2.2.bcSid (κ p.1)))
      (encProd ea (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))) encUnary :=
    computable_callCost (hκ.comp (.fst _ _)) (ComputableInPolyTime.snd _ _).snd'
  have hsum : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encProd encUnary encUnary)
      encUnary := by realize_ppt
  refine (ComputableInPolyTime.sumElimWithInput
    (left := fun a q => multiHComBCNetCost (κ a) (.step q))
    (right := fun a (r : Fin n × MultiHComBCKey n) => multiHComBCNetCost (κ a) (.recv r.1 r.2))
    hto (hsum.comp (hstep.prod hbc)) hrecv).of_enc_eq fun a => ?_
  cases q a <;> rfl

/-- The request-cost budget is computable in polynomial time. -/
theorem computable_multiHComHybridWordOfBCBudget (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => multiHComHybridWordOfBCBudget n x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary :=
  computable_netCost (by realize_ppt) ((multiHComBCNetPort n).queryDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd (encPPTParam n) encBits))

/-- Every activation of `multiHComHybridWordOfBC n cap` stays within its request-cost budget,
whatever its state is. -/
theorem isCostBounded_multiHComHybridWordOfBC (cap : ℕ → ℕ) (p : PPTParam n)
    (req : (WordInterface.protocol (multiHComPartyPort n) (multiHComBCNetPort n)).Channel ×
      List Bool) (s : MultiHComBCWordState n) :
    OracleComp.IsCostBounded (hetMultiPartyInterface (multiHComBCSubPartyPort n)).requestCost
      (((multiHComHybridWordOfBC n cap p.secParam p.corrupted).handle
        ((WordInterface.protocol (multiHComPartyPort n) (multiHComBCNetPort n)).decodeQuery
          req.1 req.2)).run s) (multiHComHybridWordOfBCBudget n p req.2) := by
  rcases req with ⟨_ | _, w⟩
  · change OracleComp.IsCostBounded _ (if _ then pure (none, s) else pure _) _
    split_ifs <;> exact .pure _ _
  · exact isCostBounded_multiHComBCNetHandle p.secParam (cap p.secParam) p.corrupted
      ((multiHComBCNetPort n).queryDecoder.decode w) s

/-! ### The composed protocol -/

/-- Every subroutine slot of `multiHComWordProtocolOfBC n cap` is uniform strict PPT. -/
theorem multiHComBCSubFamily_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin (pairCount n + 1)) :
    (multiHComBCSubFamily n cap j).IsPPT (multiHComBCSubPartyPort n j)
      (multiHComBCSubBackPort n j) := by
  induction j using Fin.cases with
  | zero =>
    obtain ⟨_, cert₀, _⟩ := fMultiBCWord_exists_stepPolyBounded n
      (computable_multiHComBCCap n hcap) (msgCap := multiHComBCMsgCap) (.const 1)
    exact ⟨cert₀⟩
  | succ e =>
    obtain ⟨_, _, certs, _⟩ := pairSubsWord_exists_poly_cert n hcap
    exact ⟨certs e⟩

/-- `multiHComWordProtocolOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap`
is computable in polynomial time from unary `κ`. -/
theorem multiHComWordProtocolOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComWordProtocolOfBC n cap).IsPPT (multiHComPartyPort n) (multiHComBCCompNetPort n) :=
  composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n)) fun _ =>
      WordPort.computable_partyIndex hcomIn)
    (multiHComHybridWordOfBCCert n hcap)
    (multiHComHybridWordOfBCCert_growth_replyBound n hcap)
    (multiHComHybridWordOfBCBudget n)
    (computable_multiHComHybridWordOfBCBudget n)
    (isCostBounded_multiHComHybridWordOfBC cap)
    (multiHComBCSubFamily_isPPT n hcap)

end Cslib.Crypto.Protocols.UC

end
