/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayEval

/-!
# The Shared-Transcript Handler as a Function of the Transcript

The broadcast relay runs `MultiHComProtocolWord.netHandleWord` on two different transcripts: a
party's own view and the shared transcript of `multiHComWordProtocol` (#1212). This module describes
how the handler depends on the transcript, so that the two runs can be compared.

* `handle_external`: messages of corrupted parties, and repeated messages, are recorded by
  `MultiHComPubWordState.record` without any subroutine call.
* `handle_idle`: an invalid or out-of-order message changes nothing.
* `handle_private`: queries that broadcast nothing leave the transcript unchanged and, once a
  commitment is deliverable, do not depend on it.
* `runPairs_ackMask`, `runPairs_pubVer`, `handle_challenge`, `handle_response`: the four honest
  broadcast steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability MultiHComProtocolWord

/-- The scheduling query that asks for the message `(key, b)`. -/
@[expose] def netQ {n : ℕ} (key : MultiHComBCKey n) (b : Bool) : MultiHComNetQ n :=
  match key with
  | .ackMask vk => .ackMask vk
  | .challenge ck => .sampleChallenge ck b
  | .response ck => .respondCheck ck b
  | .pubVer vk => .verifyCheck vk

/-- Every scheduling query with broadcast key `key` is `netQ key b` for some payload bit `b`. -/
theorem exists_eq_netQ {n : ℕ} {q : MultiHComNetQ n} {key : MultiHComBCKey n}
    (h : q.bcKey = some key) : ∃ b, q = netQ key b := by
  cases q <;> cases h
  exacts [⟨true, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨true, rfl⟩]

variable {n κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → MultiHComPartyWordState n}
  {pub pub' : MultiHComPubWordState n}

/-! ### Queries without subroutine calls -/

/-- Messages of corrupted parties and repeated messages are recorded without subroutine calls. -/
theorem handle_external {key : MultiHComBCKey n} {b : Bool} (hb : key.admits b = true)
    (h : key.sender ∈ C ∨ (pub.get key).isSome = true) :
    ∃ r, netHandleWord κ c C (netQ key b) ⟨p, pub⟩ = pure (r, ⟨p, pub.record κ c key b⟩) := by
  cases key with
  | ackMask vk =>
    dsimp only [netQ, netHandleWord, netAckMask, MultiHComPubWordState.record,
      MultiHComPubWordState.get, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready, MultiHComBCKey.admits, MultiHComBCKey.sender] at h hb ⊢
    refine ⟨.ack, ?_⟩
    subst hb
    by_cases hne : vk.verifier = vk.check.sender <;>
      by_cases hv : vk.check.valid κ c = true <;>
      by_cases hc : pub.pubAckMask.contains vk = true <;>
      simp_all [MultiHComPubWordState.insert]
  | challenge ck =>
    dsimp only [netQ, netHandleWord, netSampleChallenge, MultiHComPubWordState.record,
      MultiHComPubWordState.get, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready, MultiHComBCKey.admits, MultiHComBCKey.sender] at h hb ⊢
    by_cases hv : (ck.valid κ c && (pub.challenge.lookup ck).isNone && pub.allAckMask ck) = true
    · refine ⟨.pubBit (some b), ?_⟩
      have hC : ck.challenger ∈ C := h.resolve_right fun hs => by
        cases hl : pub.challenge.lookup ck <;> simp_all
      simp only [Bool.and_true, hv, ↓reduceIte, hC, MultiHComPubWordState.insert]
    · refine ⟨.pubBit (pub.challenge.lookup ck), ?_⟩
      simp only [Bool.and_true, hv, ↓reduceIte, Bool.false_eq_true]
  | response ck =>
    dsimp only [netQ, netHandleWord, netRespondCheck, MultiHComPubWordState.record,
      MultiHComPubWordState.get, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready, MultiHComBCKey.admits, MultiHComBCKey.sender] at h hb ⊢
    by_cases hv : (ck.valid κ c && (pub.response.lookup ck).isNone) = true
    · have hC : ck.sender ∈ C := h.resolve_right fun hs => by
        cases hl : pub.response.lookup ck <;> simp_all
      simp only [Bool.and_eq_true] at hv
      rcases Option.eq_none_or_eq_some (pub.challenge.lookup ck) with hch | ⟨ch, hch⟩
      · exact ⟨.pubBit none, by simp [hv, hch]⟩
      · exact ⟨.pubBit (some b), by simp [hv, hch, hC, MultiHComPubWordState.insert]⟩
    · exact ⟨.pubBit (pub.response.lookup ck), by simp [hv]⟩
  | pubVer vk =>
    dsimp only [netQ, netHandleWord, netVerifyCheck, MultiHComPubWordState.record,
      MultiHComPubWordState.get, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready, MultiHComBCKey.admits, MultiHComBCKey.sender] at h hb ⊢
    refine ⟨.ack, ?_⟩
    subst hb
    by_cases hne : vk.verifier = vk.check.sender <;>
      by_cases hv : vk.check.valid κ c = true <;>
      by_cases hc : pub.pubVer.contains vk = true <;>
      rcases Option.eq_none_or_eq_some (pub.challenge.lookup vk.check) with hch | ⟨ch, hch⟩ <;>
      rcases Option.eq_none_or_eq_some (pub.response.lookup vk.check) with hz | ⟨z, hz⟩ <;>
      simp only [hch, hz] <;> simp_all [MultiHComPubWordState.insert]

/-- An invalid or out-of-order message changes nothing. -/
theorem handle_idle {key : MultiHComBCKey n} (b : Bool)
    (h : (key.valid κ c && pub.ready key) = false) :
    ∃ r, netHandleWord κ c C (netQ key b) ⟨p, pub⟩ = pure (r, ⟨p, pub⟩) := by
  cases key with
  | ackMask vk =>
    dsimp only [netQ, netHandleWord, netAckMask, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready] at h ⊢
    refine ⟨.ack, ?_⟩
    by_cases hne : vk.verifier = vk.check.sender <;> simp_all
  | challenge ck =>
    dsimp only [netQ, netHandleWord, netSampleChallenge, MultiHComBCKey.valid,
      MultiHComBCKey.check, MultiHComPubWordState.ready] at h ⊢
    refine ⟨.pubBit (pub.challenge.lookup ck), ?_⟩
    cases hv : ck.valid κ c <;> simp_all
  | response ck =>
    dsimp only [netQ, netHandleWord, netRespondCheck, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready] at h ⊢
    refine ⟨.pubBit (pub.response.lookup ck), ?_⟩
    rcases Option.eq_none_or_eq_some (pub.challenge.lookup ck) with hch | ⟨ch, hch⟩ <;>
      rcases Option.eq_none_or_eq_some (pub.response.lookup ck) with hz | ⟨z, hz⟩ <;>
      simp only [hch, hz] at h ⊢ <;> simp_all
  | pubVer vk =>
    dsimp only [netQ, netHandleWord, netVerifyCheck, MultiHComBCKey.valid, MultiHComBCKey.check,
      MultiHComPubWordState.ready] at h ⊢
    refine ⟨.ack, ?_⟩
    by_cases hne : vk.verifier = vk.check.sender <;>
      rcases Option.eq_none_or_eq_some (pub.challenge.lookup vk.check) with hch | ⟨ch, hch⟩ <;>
      rcases Option.eq_none_or_eq_some (pub.response.lookup vk.check) with hz | ⟨z, hz⟩ <;>
      simp only [hch, hz] at h ⊢ <;> simp_all

/-! ### Queries that broadcast nothing -/

/-- A query that broadcasts nothing does not change the transcript, and depends on it only through
whether the commitment to be delivered is deliverable. -/
theorem handle_private {q : MultiHComNetQ n} (hq : q.bcKey = none)
    (hdel : ∀ r s id, q = .deliverCommit r s id → r ∉ C → r ≠ s → id < c →
      pub.canDeliverCommit κ s id = pub'.canDeliverCommit κ s id) :
    netHandleWord κ c C q ⟨p, pub⟩ =
      (fun y => (y.1, ⟨y.2.party, pub⟩)) <$> netHandleWord κ c C q ⟨p, pub'⟩ := by
  cases q with
  | ackMask _ | sampleChallenge _ _ | respondCheck _ _ | verifyCheck _ => cases hq
  | commitData s id =>
    dsimp only [netHandleWord, netCommitData]
    split_ifs
    · cases (p s).localBit.lookup id <;>
        simp only [map_bind, map_pure, MultiHComHybridWordState.updParty]
    · rfl
  | commitMask ck =>
    dsimp only [netHandleWord, netCommitMask]
    split_ifs <;> simp only [map_bind, map_pure, MultiHComHybridWordState.updParty]
  | deliverCommit r s id =>
    dsimp only [netHandleWord, netDeliverCommit]
    by_cases hr : r ∉ C ∧ r ≠ s ∧ id < c
    · rw [hdel r s id rfl hr.1 hr.2.1 hr.2.2]
      split_ifs <;> simp only [map_pure, MultiHComHybridWordState.updParty]
    · have hf : ∀ b₁ b₂ b₃ : Bool, (decide (r ∉ C) && decide (r ≠ s) && decide (id < c) && b₁ &&
          b₂ && b₃) = false := fun _ _ _ => by
        by_contra hn
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hn
        rcases hn with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩
        exact hr ⟨h1, h2, h3⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte, map_pure]
  | execOpen s ids =>
    dsimp only [netHandleWord, netExecOpen]
    split_ifs <;> simp only [map_bind, map_pure, MultiHComHybridWordState.updParty]
  | deliverOpen r s ids =>
    dsimp only [netHandleWord, netDeliverOpen]
    split_ifs
    · simp only [map_bind]
      refine bind_congr fun res => ?_
      cases extractPairOpened _ res <;> simp only [map_pure, MultiHComHybridWordState.updParty]
    · rfl
    · rfl
  | abort s =>
    dsimp only [netHandleWord, MultiHComHybridWordState.setAbortAll]
    split_ifs <;> rfl

/-- A commitment that is not deliverable on the given transcript is not delivered. -/
theorem handle_unready {q : MultiHComNetQ n} (hf : forwardable κ pub q = false) :
    netHandleWord κ c C q ⟨p, pub⟩ = pure (.ack, ⟨p, pub⟩) := by
  cases q with
  | deliverCommit r s id =>
    dsimp only [forwardable, MultiHComNetQ.deliverTarget?, Option.elim_some] at hf
    dsimp only [netHandleWord, netDeliverCommit]
    simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | commitData _ _ | commitMask _ | ackMask _ | sampleChallenge _ _ | respondCheck _ _
  | verifyCheck _ | execOpen _ _ | deliverOpen _ _ _ | abort _ => cases hf

/-! ### Honest broadcast steps -/

/-- An honest challenger with all acknowledgements samples and records a fresh bit. -/
theorem handle_challenge {ck : CheckKey n} (hk : ck.challenger ∉ C) (b : Bool)
    (hg : pub.get (.challenge ck) = none)
    (hr : (MultiHComBCKey.valid κ c (.challenge ck) && pub.ready (.challenge ck)) = true) :
    netHandleWord κ c C (.sampleChallenge ck b) ⟨p, pub⟩ =
      (fun ch => (.pubBit (some ch), ⟨p, pub.insert (.challenge ck) ch⟩)) <$>
        ProbOracleComp.sample unifBool := by
  dsimp only [MultiHComPubWordState.get, MultiHComBCKey.valid, MultiHComBCKey.check,
    MultiHComPubWordState.ready] at hg hr
  simp only [Bool.and_true, Bool.and_eq_true] at hr
  dsimp only [netHandleWord, netSampleChallenge]
  simp only [hr.1, hr.2, hg, Option.isNone_none, Bool.and_self, ↓reduceIte, hk]
  exact bind_pure_comp _ _

/-- The part of an honest committer's response that does not depend on the transcript: open the
check combination to all peers if both commitments were made, and return the opened bit. -/
@[expose] def respondProg (κ : ℕ) (p : Fin n → MultiHComPartyWordState n) (ck : CheckKey n)
    (ch : Bool) : ProbOracleComp (MultiHComSubSpec n) (Option Bool) :=
  let mk := (ck.id, ck.challenger, ck.round)
  if (p ck.sender).dataCommitted.contains ck.id && ((p ck.sender).mask.lookup mk).isSome then do
    qAllPeers ck.sender (.openLin (multiHComCheckIds κ ck.id ck.challenger ck.round ch))
    pure (some (((p ck.sender).mask.lookup mk).getD false ^^
      (ch && ((p ck.sender).localBit.lookup ck.id).getD false)))
  else pure none

/-- An honest committer's response depends on the transcript only through the challenge. -/
theorem handle_response {ck : CheckKey n} (hs : ck.sender ∉ C) (b : Bool)
    (hv : ck.valid κ c = true) (hg : pub.get (.response ck) = none) {ch : Bool}
    (hch : pub.get (.challenge ck) = some ch) :
    netHandleWord κ c C (.respondCheck ck b) ⟨p, pub⟩ =
      (fun o => (.pubBit o, ⟨p, o.elim pub fun z => pub.insert (.response ck) z⟩)) <$>
        respondProg κ p ck ch := by
  dsimp only [MultiHComPubWordState.get] at hg hch
  dsimp only [netHandleWord, netRespondCheck, respondProg]
  simp only [hv, hg, hch, Option.isNone_none, Bool.and_self, ↓reduceIte, hs]
  split_ifs
  · simp only [map_bind, map_pure]
    rfl
  · rfl

/-- Whether the data and mask commitments of round `vk.check` are delivered in the pairwise bank
read by `vk.verifier`. -/
@[expose] def receivedAt (κ : ℕ) (hm : PairBanks n) (vk : VerKey n)
    (hne : vk.verifier ≠ vk.check.sender) : Bool :=
  let ck := vk.check
  let bk := (hm (findPair vk.verifier ck.sender hne)).bank (1 - pairRoleOf vk.verifier ck.sender)
  bk.comDelivered.contains (multiHComDataSlot n κ ck.id) &&
    bk.comDelivered.contains (multiHComMaskSlot κ ck.id ck.challenger ck.round)

/-- Whether the check combination for challenge `ch` is delivered with bit `z` in the pairwise bank
read by `vk.verifier`. -/
@[expose] def openedAt (κ : ℕ) (hm : PairBanks n) (vk : VerKey n)
    (hne : vk.verifier ≠ vk.check.sender) (ch z : Bool) : Bool :=
  let ck := vk.check
  let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
  let bk := (hm (findPair vk.verifier ck.sender hne)).bank (1 - pairRoleOf vk.verifier ck.sender)
  bk.openDelivered.contains ids && decide (bk.opened.lookup ids = some z)

private theorem pairReply_queryCommit (hm : PairBanks n) {i j : Fin n} (hne : i ≠ j) (id : ℕ) :
    decide (pairReply hm i j hne (.queryCommit id) = some (.committed id)) =
      ((hm (findPair i j hne)).bank (1 - pairRoleOf i j)).comDelivered.contains id := by
  dsimp only [pairReply, HComWordState.stepReceiver]
  split_ifs with h1 h2 <;> simp_all

/-- An honest verifier acknowledges a round exactly when both commitments were delivered to it. -/
theorem runPairs_ackMask (cap : ℕ → ℕ) {vk : VerKey n} (hj : vk.verifier ∉ C)
    (hne : vk.verifier ≠ vk.check.sender) (hv : vk.check.valid κ c = true)
    (hg : pub.get (.ackMask vk) = none) (hm : PairBanks n) :
    runPairs cap κ C (netHandleWord κ c C (.ackMask vk) ⟨p, pub⟩) hm =
      PMF.pure ((.ack, ⟨p, if receivedAt κ hm vk hne then pub.insert (.ackMask vk) true else pub⟩),
        hm) := by
  have hc : pub.pubAckMask.contains vk = false := by
    cases hn : pub.pubAckMask.contains vk
    · rfl
    · simp only [MultiHComPubWordState.get, hn, ↓reduceIte, reduceCtorEq] at hg
  dsimp only [netHandleWord, netAckMask]
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte, hv, hc, Bool.not_false, Bool.and_self,
    ↓reduceIte, hj]
  rw [runPairs_poll cap κ C hne hj (fun _ => rfl), runPairs_poll cap κ C hne hj (fun _ => rfl),
    pairReply_queryCommit, pairReply_queryCommit]
  change runPairs cap κ C (if receivedAt κ hm vk hne = true then _ else _) hm = _
  cases receivedAt κ hm vk hne <;> exact runPairs_pure cap κ C _ hm

/-- A repeated acknowledgement changes nothing. -/
theorem runPairs_repeat_ackMask (cap : ℕ → ℕ) {vk : VerKey n} {hm : PairBanks n} {b : Bool}
    (hg : pub.get (.ackMask vk) = some b) :
    runPairs cap κ C (netHandleWord κ c C (.ackMask vk) ⟨p, pub⟩) hm =
      PMF.pure ((.ack, ⟨p, pub⟩), hm) := by
  have hc : pub.pubAckMask.contains vk = true := by
    by_contra hn
    simp only [MultiHComPubWordState.get, hn, ↓reduceIte] at hg
    cases hg
  dsimp only [netHandleWord, netAckMask]
  simp only [hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, dite_eq_ite,
    ite_self]
  exact runPairs_pure cap κ C _ hm

/-- An honest verifier confirms a round exactly when the announced bit was opened to it. -/
theorem runPairs_pubVer (cap : ℕ → ℕ) {vk : VerKey n} (hj : vk.verifier ∉ C)
    (hne : vk.verifier ≠ vk.check.sender) (hv : vk.check.valid κ c = true)
    (hg : pub.get (.pubVer vk) = none) {ch z : Bool}
    (hch : pub.get (.challenge vk.check) = some ch) (hz : pub.get (.response vk.check) = some z)
    (hm : PairBanks n) :
    runPairs cap κ C (netHandleWord κ c C (.verifyCheck vk) ⟨p, pub⟩) hm =
      PMF.pure ((.ack, ⟨p, if openedAt κ hm vk hne ch z then pub.insert (.pubVer vk) true
        else pub⟩), hm) := by
  have hc : pub.pubVer.contains vk = false := by
    cases hn : pub.pubVer.contains vk
    · rfl
    · simp only [MultiHComPubWordState.get, hn, ↓reduceIte, reduceCtorEq] at hg
  dsimp only [MultiHComPubWordState.get] at hch hz
  dsimp only [netHandleWord, netVerifyCheck]
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte, hv, hc, Bool.not_false, Bool.and_self,
    ↓reduceIte, hj, hch, hz]
  rw [runPairs_poll cap κ C hne hj (fun _ => rfl)]
  have hiff : (pairReply hm vk.verifier vk.check.sender hne (.queryOpen (multiHComCheckIds κ
      vk.check.id vk.check.challenger vk.check.round ch)) = some (.openedLin (multiHComCheckIds κ
        vk.check.id vk.check.challenger vk.check.round ch) z)) ↔
      openedAt κ hm vk hne ch z = true := by
    dsimp only [pairReply, HComWordState.stepReceiver, openedAt]
    split_ifs with h1 h2
    · rcases Option.eq_none_or_eq_some (((hm (findPair vk.verifier vk.check.sender hne)).bank
        (1 - pairRoleOf vk.verifier vk.check.sender)).opened.lookup (multiHComCheckIds κ
          vk.check.id vk.check.challenger vk.check.round ch)) with hl | ⟨v, hl⟩ <;>
        simp only [hl] <;> simp_all
    · simp_all
    · simp_all
  simp only [hiff]
  cases openedAt κ hm vk hne ch z <;> exact runPairs_pure cap κ C _ hm

/-- A repeated confirmation changes nothing. -/
theorem runPairs_repeat_pubVer (cap : ℕ → ℕ) {vk : VerKey n} {hm : PairBanks n} {b : Bool}
    (hg : pub.get (.pubVer vk) = some b) :
    runPairs cap κ C (netHandleWord κ c C (.verifyCheck vk) ⟨p, pub⟩) hm =
      PMF.pure ((.ack, ⟨p, pub⟩), hm) := by
  have hc : pub.pubVer.contains vk = true := by
    by_contra hn
    simp only [MultiHComPubWordState.get, hn, ↓reduceIte] at hg
    cases hg
  dsimp only [netHandleWord, netVerifyCheck]
  simp only [hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, dite_eq_ite,
    ite_self]
  exact runPairs_pure cap κ C _ hm

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
