/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Ports
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen

/-!
# State-Growth and Request-Cost Bounds for the Explicit-Broadcast Handler

One activation of `multiHComHybridWordOfBC n cap` grows the encoded state by an amount linear in the
request length and sends requests of total length at most `multiHComBCNetCost κ q`, whatever the
state is (#1212). These two bounds are what steady composition needs of a caller.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.stepInputs`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.stepCost`: the commitment inputs one scheduling
  query can cause, and the resulting cost bound.
* `Cslib.Crypto.Protocols.UC.multiHComBCNetCost`: request-cost bound of one scheduling query.

## Main results

* `Cslib.Crypto.Protocols.UC.length_multiHComBCNetHandle_le`,
  `Cslib.Crypto.Protocols.UC.length_multiHComBCPartyStep_le`: additive state growth.
* `Cslib.Crypto.Protocols.UC.isCostBounded_multiHComBCNetHandle`: request cost.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability MultiHComProtocolWord

variable {n : ℕ}

/-! ### Encoded-state growth -/

private theorem length_state (st : MultiHComBCWordState n) :
    (encMultiHComBCWordState n st).length =
      2 * (encFinFn n (encMultiHComPartyWordState n) st.party).length +
        (encFinFn n (encMultiHComPubWordState n) st.view).length + 1 := by
  enc_len [encMultiHComBCWordState_apply, encMultiHComBCWordStateFields]

/-- Recording one message grows a view by an amount linear in the key length. -/
theorem length_record_le (κ c : ℕ) (key : MultiHComBCKey n) (b : Bool)
    (pub : MultiHComPubWordState n) :
    (encMultiHComPubWordState n (pub.record κ c key b)).length ≤
      (encMultiHComPubWordState n pub).length + (8 * (encMultiHComBCKey n key).length + 16) := by
  dsimp only [MultiHComPubWordState.record]
  split_ifs
  · rw [length_encPub, length_encPub,
      show encMultiHComBCKey n key = encMultiHComBCKeyPayload n (multiHComBCKeyEquiv n key)
        from rfl]
    cases key <;> dsimp only [MultiHComPubWordState.insert] <;> rw [encList_cons] <;>
      enc_len [multiHComBCKeyEquiv, Equiv.coe_fn_mk]
  · exact Nat.le_add_right _ _

/-- The broadcast key of a scheduling query is not much longer than the query. -/
theorem length_multiHComNetQ_bcKey_le {q : MultiHComNetQ n} {key : MultiHComBCKey n}
    (h : q.bcKey = some key) :
    (encMultiHComBCKey n key).length ≤ (encMultiHComNetQ n q).length + 4 := by
  rw [show ∀ q' : MultiHComNetQ n,
      encMultiHComNetQ n q' = encMultiHComNetQPayload n (multiHComNetQEquiv n q') from fun _ => rfl,
    show encMultiHComBCKey n key = encMultiHComBCKeyPayload n (multiHComBCKeyEquiv n key)
      from rfl]
  cases q <;> cases h <;> enc_len [multiHComNetQEquiv, multiHComBCKeyEquiv, Equiv.coe_fn_mk]

private abbrev growthConst (n : ℕ) : ℕ := 2 * n * (2 * n + 1) + 64

private abbrev PartyGrowsBy (st : MultiHComHybridWordState n) (q : MultiHComNetQ n) :
    MultiHComNetR × MultiHComHybridWordState n → Prop := fun y =>
  (encFinFn n (encMultiHComPartyWordState n) y.2.party).length ≤
    (encFinFn n (encMultiHComPartyWordState n) st.party).length +
      (32 * (encMultiHComNetQ n q).length + growthConst n)

private theorem partyGrowsBy_same {st : MultiHComHybridWordState n} {q : MultiHComNetQ n}
    {r : MultiHComNetR} :
    AllOut (PartyGrowsBy st q) (pure (r, st) : ProbOracleComp (MultiHComSubSpec n) _) :=
  allOut_pure (Nat.le_add_right _ _)

private theorem partyGrowsBy_update {st : MultiHComHybridWordState n} {q : MultiHComNetQ n}
    {r : MultiHComNetR} {i : Fin n} {p : MultiHComPartyWordState n}
    (hp : (encMultiHComPartyWordState n p).length ≤
      (encMultiHComPartyWordState n (st.party i)).length +
        (16 * (encMultiHComNetQ n q).length + 32)) :
    AllOut (PartyGrowsBy st q)
      (pure (r, st.updParty i p) : ProbOracleComp (MultiHComSubSpec n) _) := by
  refine allOut_pure ((length_encFinFn_update_le _ st.party i p hp).trans ?_)
  dsimp only [growthConst]
  omega

private theorem partyGrowsBy_abort (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) :
    PartyGrowsBy st (.abort sender) (.ack, st.setAbortAll C sender) :=
  (length_setAbortAll_party_le C sender st).trans (by dsimp only [growthConst]; omega)

local macro "enc_party" : tactic =>
  `(tactic| (rw [length_encParty, length_encParty, encList_cons, show ∀ q' : MultiHComNetQ n,
               encMultiHComNetQ n q' = encMultiHComNetQPayload n (multiHComNetQEquiv n q') from
                 fun _ => rfl]
             enc_len [multiHComNetQEquiv, Equiv.coe_fn_mk, encCheckKey_apply, encCheckKeyFields]))

/-- A scheduling query that broadcasts nothing grows the private states linearly. -/
private theorem allOut_netHandleWord_party (κ c : ℕ) (C : Finset (Fin n)) {q : MultiHComNetQ n}
    (hq : q.bcKey = none) (st : MultiHComHybridWordState n) :
    AllOut (PartyGrowsBy st q) (netHandleWord κ c C q st) := by
  cases q with
  | commitData sender id =>
    dsimp only [netHandleWord, netCommitData]
    refine allOut_ite ?_ partyGrowsBy_same
    cases (st.party sender).localBit.lookup id
    · exact partyGrowsBy_same
    · exact allOut_bind fun _ => partyGrowsBy_update (by enc_party)
  | commitMask ck =>
    dsimp only [netHandleWord, netCommitMask]
    exact allOut_ite (allOut_bind fun _ => allOut_bind fun _ => partyGrowsBy_update (by enc_party))
      partyGrowsBy_same
  | deliverCommit r sender id =>
    dsimp only [netHandleWord, netDeliverCommit]
    exact allOut_ite (partyGrowsBy_update (by enc_party)) partyGrowsBy_same
  | execOpen sender ids =>
    dsimp only [netHandleWord, netExecOpen]
    exact allOut_ite (allOut_bind fun _ => partyGrowsBy_update (by enc_party)) partyGrowsBy_same
  | deliverOpen r sender ids =>
    dsimp only [netHandleWord, netDeliverOpen]
    split_ifs
    · refine allOut_bind fun res => ?_
      cases extractPairOpened (ids.map (multiHComDataSlot n κ)) res
      · exact partyGrowsBy_same
      · exact partyGrowsBy_update (by enc_party)
    all_goals exact partyGrowsBy_same
  | abort sender => exact allOut_pure (partyGrowsBy_abort C sender st)
  | ackMask _ | sampleChallenge _ _ | respondCheck _ _ | verifyCheck _ => cases hq

private theorem allOut_liftMultiHComPairs {α : Type} {P : α → Prop}
    {prog : ProbOracleComp (MultiHComSubSpec n) α} (h : AllOut P prog) :
    AllOut P (liftMultiHComPairs prog) := fun y hy =>
  h y (OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog
    ((OracleComp.supportWith_interpret _ _ prog).le hy))

private theorem length_recordAt_le (κ c : ℕ) (i : Fin n) (key : MultiHComBCKey n) (b : Bool)
    (st : MultiHComBCWordState n) :
    (encMultiHComBCWordState n (st.recordAt κ c i key b)).length ≤
      (encMultiHComBCWordState n st).length + (16 * (encMultiHComBCKey n key).length + 32) := by
  have hu := length_encFinFn_update_le (encMultiHComPubWordState n) st.view i _
    (length_record_le κ c key b (st.view i))
  rw [length_state, length_state]
  dsimp only [MultiHComBCWordState.recordAt]
  omega

private theorem length_step (q : MultiHComNetQ n) :
    (encMultiHComBCNetQ n (.step q)).length = (encMultiHComNetQ n q).length + 1 := by
  change (encMultiHComBCNetQPayload n (.inl q)).length = _
  enc_len

private theorem length_recv (i : Fin n) (key : MultiHComBCKey n) :
    (encMultiHComBCKey n key).length ≤ (encMultiHComBCNetQ n (.recv i key)).length := by
  change _ ≤ (encMultiHComBCNetQPayload n (.inr (i, key))).length
  enc_len

/-- Constant part of the state growth of one scheduling query. -/
@[expose] def multiHComBCGrowthConst (n : ℕ) : ℕ := 4 * n * (2 * n + 1) + 128

/-- One scheduling query grows the encoded state by an amount linear in the query length. -/
theorem length_multiHComBCNetHandle_le (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComBCNetQ n)
    (st : MultiHComBCWordState n) :
    AllOut (fun y => (encMultiHComBCWordState n y.2).length ≤
      (encMultiHComBCWordState n st).length +
        (64 * (encMultiHComBCNetQ n q).length + multiHComBCGrowthConst n))
      (multiHComBCNetHandle κ c C q st) := by
  have hrecord (i : Fin n) (key : MultiHComBCKey n) (b : Bool)
      (hk : (encMultiHComBCKey n key).length ≤ (encMultiHComBCNetQ n q).length + 4) :
      (encMultiHComBCWordState n (st.recordAt κ c i key b)).length ≤
        (encMultiHComBCWordState n st).length +
          (64 * (encMultiHComBCNetQ n q).length + multiHComBCGrowthConst n) := by
    refine (length_recordAt_le κ c i key b st).trans ?_
    dsimp only [multiHComBCGrowthConst]
    omega
  cases q with
  | step q =>
    have hl := length_step q
    dsimp only [multiHComBCNetHandle]
    cases hq : q.bcKey with
    | none =>
      intro y hy
      obtain ⟨out, hout, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have h := allOut_liftMultiHComPairs
        (allOut_netHandleWord_party κ c C hq (st.localState q.actor)) out hout
      dsimp only [PartyGrowsBy, growthConst, MultiHComBCWordState.localState] at h
      dsimp only [multiHComBCGrowthConst]
      rw [length_state, length_state, hl]
      dsimp only
      have hc : 4 * n * (2 * n + 1) = 2 * (2 * n * (2 * n + 1)) := by ring
      omega
    | some key =>
      have hk := (length_multiHComNetQ_bcKey_le hq).trans
        (Nat.add_le_add_right (Nat.le_of_succ_le hl.ge) 4)
      dsimp only
      split_ifs
      · exact allOut_pure (Nat.le_add_right _ _)
      · refine allOut_bind fun out => ?_
        cases out.2.pub.get key with
        | none => exact allOut_pure (Nat.le_add_right _ _)
        | some b => exact allOut_bind fun _ => allOut_pure (hrecord _ key b hk)
  | recv i key =>
    have hk := (length_recv i key).trans (Nat.le_add_right _ 4)
    dsimp only [multiHComBCNetHandle]
    split_ifs
    · refine allOut_bind fun r => ?_
      cases multiHComBCReadBit r with
      | none => exact allOut_pure (Nat.le_add_right _ _)
      | some b => exact allOut_pure (hrecord i key b hk)
    · exact allOut_pure (Nat.le_add_right _ _)

/-- One party activation grows the encoded state by an amount linear in the input length. -/
theorem length_multiHComBCPartyStep_le [NeZero n] (c : ℕ) (i : Fin n) (x : MultiHComInput n)
    (st : MultiHComBCWordState n) :
    (encMultiHComBCWordState n { st with
      party := Function.update st.party i ((st.party i).stepInput c i x).2 }).length ≤
      (encMultiHComBCWordState n st).length +
        (64 * ((multiHComPartyPort n).query (i, x)).length + multiHComBCGrowthConst n) := by
  have hp := (length_partyStepInput_le c (i, x) (st.party i)).trans_eq (Nat.add_assoc _ _ _)
  dsimp only at hp
  have hu := length_encFinFn_update_le (encMultiHComPartyWordState n) st.party i
    ((st.party i).stepInput c i x).2 hp
  rw [length_state, length_state]
  dsimp only [multiHComBCGrowthConst]
  omega

/-! ### Request cost -/

/-- The commitment-session inputs that `netHandleWord κ c C q` can send, for either value of the bit
it depends on. Queries that send nothing are assigned a dummy input. -/
@[expose] def MultiHComProtocolWord.stepInputs (κ : ℕ) : MultiHComNetQ n → HComInput × HComInput
  | .commitData _ id =>
    (.commit (multiHComDataSlot n κ id) false, .commit (multiHComDataSlot n κ id) true)
  | .commitMask ck =>
    (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false,
      .commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) true)
  | .ackMask vk =>
    (.queryCommit (multiHComDataSlot n κ vk.check.id),
      .queryCommit (multiHComMaskSlot κ vk.check.id vk.check.challenger vk.check.round))
  | .respondCheck ck _ =>
    (.openLin (multiHComCheckIds κ ck.id ck.challenger ck.round false),
      .openLin (multiHComCheckIds κ ck.id ck.challenger ck.round true))
  | .verifyCheck vk =>
    (.queryOpen (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round false),
      .queryOpen (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round true))
  | .execOpen _ ids | .deliverOpen _ _ ids =>
    (.openLin (ids.map (multiHComDataSlot n κ)), .queryOpen (ids.map (multiHComDataSlot n κ)))
  | .sampleChallenge _ _ | .deliverCommit _ _ _ | .abort _ => (.queryCommit 0, .queryCommit 0)

/-- Request-cost bound of `netHandleWord κ c C q` on the pairwise sessions. -/
@[expose] def MultiHComProtocolWord.stepCost (κ : ℕ) (q : MultiHComNetQ n) : ℕ :=
  (n + 2) * ((encHComInput (stepInputs κ q).1).length + (encHComInput (stepInputs κ q).2).length +
    2 * n + 2)

section Cost

variable [NeZero n] {B : ℕ}

private theorem isCostBounded_qAllPeers_pure {α : Type} (sender : Fin n) {x : HComInput} {a : α}
    (hx : (encHComInput x).length + 2 * n + 2 ≤ B) :
    (qAllPeers sender x >>= fun _ => pure a).IsCostBounded (subIface n).requestCost
      ((n + 2) * B) :=
  (isCostBounded_qAllPeers sender x).bind_pure.mono (Nat.mul_le_mul (Nat.le_add_right n 2) hx)

private theorem isCostBounded_qPairSub_bind {α : Type} {i j : Fin n} (hne : i ≠ j) {x : HComInput}
    {k : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α}
    (hx : (encHComInput x).length + 2 * n + 2 ≤ B)
    (hk : ∀ r, (k r).IsCostBounded (subIface n).requestCost B) :
    (qPairSub i j hne x >>= k).IsCostBounded (subIface n).requestCost ((n + 2) * B) := by
  refine ((isCostBounded_qPairSub hne x).bind hk).mono ?_
  nlinarith [Nat.zero_le (n * B)]

private theorem isCostBounded_netAckMask (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n)
    (hd : (encHComInput (.queryCommit (multiHComDataSlot n κ vk.check.id))).length + 2 * n + 2 ≤ B)
    (hm : (encHComInput (.queryCommit (multiHComMaskSlot κ vk.check.id vk.check.challenger
      vk.check.round))).length + 2 * n + 2 ≤ B) :
    (netAckMask κ c C vk st).IsCostBounded (subIface n).requestCost ((n + 2) * B) := by
  dsimp only [netAckMask]
  split_ifs
  · exact .pure _ _
  · refine isCostBounded_qPairSub_bind _ hd fun _ => ?_
    refine ((isCostBounded_qPairSub _ _).mono hm).bind_zero_right fun _ => ?_
    split_ifs <;> exact .pure _ _
  all_goals exact .pure _ _

private theorem isCostBounded_netVerifyCheck (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n)
    (ho : ∀ ch, (encHComInput (.queryOpen (multiHComCheckIds κ vk.check.id vk.check.challenger
      vk.check.round ch))).length + 2 * n + 2 ≤ B) :
    (netVerifyCheck κ c C vk st).IsCostBounded (subIface n).requestCost ((n + 2) * B) := by
  dsimp only [netVerifyCheck]
  cases st.pub.challenge.lookup vk.check with
  | none => split_ifs <;> exact .pure _ _
  | some ch =>
    cases st.pub.response.lookup vk.check with
    | none => split_ifs <;> exact .pure _ _
    | some z =>
      split_ifs
      · exact .pure _ _
      · refine isCostBounded_qPairSub_bind _ (ho ch) fun _ => ?_
        split_ifs <;> exact .pure _ _
      all_goals exact .pure _ _

/-- Whatever the state is, `netHandleWord κ c C q` sends requests of total length at most
`stepCost κ q`. -/
theorem isCostBounded_netHandleWord_stepCost (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComHybridWordState n) :
    (netHandleWord κ c C q st).IsCostBounded (subIface n).requestCost (stepCost κ q) := by
  cases q <;> dsimp only [stepCost, stepInputs, netHandleWord]
  case commitData sender id =>
    dsimp only [netCommitData]
    cases (st.party sender).localBit.lookup id with
    | none => split_ifs <;> exact .pure _ _
    | some b =>
      split_ifs
      · exact isCostBounded_qAllPeers_pure sender (by cases b <;> omega)
      · exact .pure _ _
  case commitMask ck =>
    dsimp only [netCommitMask]
    split_ifs
    · exact ProbOracleComp.isCostBounded_sample_bind fun b =>
        isCostBounded_qAllPeers_pure ck.sender (by cases b <;> omega)
    · exact .pure _ _
  case ackMask vk => exact isCostBounded_netAckMask κ c C vk st (by omega) (by omega)
  case sampleChallenge ck b =>
    dsimp only [netSampleChallenge]
    split_ifs
    · exact .pure _ _
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
    · exact .pure _ _
  case respondCheck ck b =>
    dsimp only [netRespondCheck]
    cases st.pub.challenge.lookup ck with
    | none => split_ifs <;> exact .pure _ _
    | some ch =>
      split_ifs
      · exact .pure _ _
      · exact isCostBounded_qAllPeers_pure ck.sender (by cases ch <;> omega)
      all_goals exact .pure _ _
  case verifyCheck vk =>
    exact isCostBounded_netVerifyCheck κ c C vk st fun ch => by cases ch <;> omega
  case deliverCommit r sender id =>
    dsimp only [netDeliverCommit]
    split_ifs <;> exact .pure _ _
  case execOpen sender ids =>
    dsimp only [netExecOpen]
    split_ifs
    · exact isCostBounded_qAllPeers_pure sender (by omega)
    · exact .pure _ _
  case deliverOpen r sender ids =>
    dsimp only [netDeliverOpen]
    split_ifs
    · refine isCostBounded_qPairSub_bind _ (by omega) fun res => ?_
      cases extractPairOpened (ids.map (multiHComDataSlot n κ)) res <;> exact .pure _ _
    all_goals exact .pure _ _
  case abort sender => exact .pure _ _

private theorem isCostBounded_liftMultiHComPairs {α : Type}
    {prog : ProbOracleComp (MultiHComSubSpec n) α}
    (h : prog.IsCostBounded (subIface n).requestCost B) :
    (liftMultiHComPairs prog).IsCostBounded
      (hetMultiPartyInterface (multiHComBCSubPartyPort n)).requestCost B :=
  h.interpret fun
    | .inl k => .query (spec := probOracleSpec (MultiHComBCSubSpec n)) (Sum.inl k)
    | .inr c => .query (spec := probOracleSpec (MultiHComBCSubSpec n))
        (Sum.inr ⟨c.session.succ, c.party, c.input⟩)

/-- Request-cost bound of one call to the broadcast session `sid` with a poll or a one-bit
payload. -/
@[expose] def multiHComBCCallCost (sid : MultiBCSid n) : ℕ :=
  2 * (encMultiBCSid n sid).length + 2 * n + 16

private theorem isCostBounded_qMultiHComBC (i : Fin n) (sid : MultiBCSid n)
    {x : BroadcastInput (List Bool)} (hx : x = .poll ∨ ∃ b, x = .broadcast [b]) :
    (qMultiHComBC i sid x).IsCostBounded
      (hetMultiPartyInterface (multiHComBCSubPartyPort n)).requestCost
      (multiHComBCCallCost sid) := by
  refine (OracleComp.IsCostBounded.query (spec := probOracleSpec (MultiHComBCSubSpec n))
    (cost := (hetMultiPartyInterface (multiHComBCSubPartyPort n)).requestCost)
    (Sum.inr ⟨0, i, (sid, x)⟩)).mono ?_
  have hi : i.val < n := i.isLt
  have hxl : ((broadcastInputPort Decoder.bits).query x).length ≤ 2 := by
    rcases hx with rfl | ⟨b, rfl⟩ <;> [exact Nat.zero_le _; (cases b <;> decide)]
  change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n)
    (broadcastInputPort Decoder.bits).query) (i, (sid, x))).length + 1 ≤ _
  rw [length_encProd, length_encProd]
  dsimp only [multiHComBCCallCost]
  generalize ((broadcastInputPort Decoder.bits).query x).length = l at hxl ⊢
  enc_len [encFinEnum_fin_apply]

/-- Request-cost bound of one scheduling query of `multiHComHybridWordOfBC n cap`. -/
@[expose] def multiHComBCNetCost (κ : ℕ) : MultiHComBCNetQ n → ℕ
  | .step q => stepCost κ q + q.bcKey.elim 0 fun key => multiHComBCCallCost (key.bcSid κ)
  | .recv _ key => multiHComBCCallCost (key.bcSid κ)

/-- Whatever the state is, one scheduling query sends requests of total length at most
`multiHComBCNetCost κ q`. -/
theorem isCostBounded_multiHComBCNetHandle (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComBCNetQ n)
    (st : MultiHComBCWordState n) :
    (multiHComBCNetHandle κ c C q st).IsCostBounded
      (hetMultiPartyInterface (multiHComBCSubPartyPort n)).requestCost
      (multiHComBCNetCost κ q) := by
  cases q with
  | step q =>
    dsimp only [multiHComBCNetHandle, multiHComBCNetCost]
    cases q.bcKey with
    | none =>
      exact (isCostBounded_liftMultiHComPairs
        (isCostBounded_netHandleWord_stepCost κ c C q _)).bind_pure
    | some key =>
      dsimp only [Option.elim_some]
      split_ifs
      · exact .pure _ _
      · refine (isCostBounded_liftMultiHComPairs
          (isCostBounded_netHandleWord_stepCost κ c C q _)).bind fun out => ?_
        cases out.2.pub.get key with
        | none => exact .pure _ _
        | some b => exact (isCostBounded_qMultiHComBC _ _ (.inr ⟨b, rfl⟩)).bind_pure
  | recv i key =>
    dsimp only [multiHComBCNetHandle, multiHComBCNetCost]
    split_ifs
    · refine (isCostBounded_qMultiHComBC _ _ (.inl rfl)).bind_zero_right fun r => ?_
      cases multiHComBCReadBit r <;> exact .pure _ _
    · exact .pure _ _

end Cost

end Cslib.Crypto.Protocols.UC

end
