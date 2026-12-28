/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig.PPT
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# State correspondence between `fSyncSigWord` and `fsyncSig`

`fSyncSigWord n sender rounds`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig/PPT.lean`) stores only the previous
round's delivered chains, whereas `fsyncSig n sender rounds (List Bool)` stores a delivery log for
every round. `SyncSigWordRel` relates the two states and is preserved, with equal replies, by every
party input and backdoor query. It serves constructions that run either state inside a larger
machine, and transfers reachable-reply caps between the two functionalities, which the equality of
execution laws `eval_exec_fSyncSigWord_eq` does not give.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigWordRel`: correspondence between `SyncSigWordState n` and
  `SyncSigState n (List Bool)`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSigWordRel.init`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordRel.onInput`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordRel.onBackdoor`: the relation holds initially, and is
  preserved with equal replies by both transition functions.
* `Cslib.Crypto.Protocols.UC.protocolCap_fsyncSig_of_word`: `Computational.ProtocolCap` transfers
  from `fSyncSigWord` to `fsyncSig`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- Library definition (no cited definition): a word state `w` of `fSyncSigWord` and a state `s` of
`fsyncSig` agree on every shared field, and past round `0` the previous-round inboxes of `w` are the
chains that `s` delivered in round `s.currentRound - 1`. -/
structure SyncSigWordRel {n : ℕ}
    (w : SyncSigWordState n) (s : SyncSigState n (List Bool)) : Prop where
  /-- Equal static corruption sets. -/
  corrupt : w.corrupt = s.corrupt
  /-- Equal round counters. -/
  currentRound : w.currentRound = s.currentRound
  /-- Equal per-party signed-message sets. -/
  signed : w.signed = s.signed
  /-- Equal per-party submission flags. -/
  ready : w.ready = s.ready
  /-- Equal current-round honest outboxes. -/
  outbox : w.outbox = s.outbox
  /-- Equal current-round adversarial injections. -/
  injected : w.injected = s.injected
  /-- Past round `0`, equal previous-round inboxes. -/
  prevInbox : s.currentRound ≠ 0 → ∀ i, w.prevInbox i = s.delivered (s.currentRound - 1) i

/-- The initial states for corruption set `C` are related. -/
theorem SyncSigWordRel.init {n : ℕ} (C : Finset (Fin n)) :
    SyncSigWordRel ({ corrupt := C } : SyncSigWordState n) { corrupt := C } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩

/-- Related states answer every party input identically and stay related. -/
theorem SyncSigWordRel.onInput {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender i : Fin n) (rounds : ℕ)
    (x : SyncSigIn n (List Bool)) :
    (w.onInput sender rounds i x).1 = (s.onInput sender rounds i x).1 ∧
      SyncSigWordRel (w.onInput sender rounds i x).2 (s.onInput sender rounds i x).2 := by
  cases x with
  | readInbox =>
    refine ⟨?_, h⟩
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    rw [h.currentRound]
    by_cases hr : s.currentRound = 0 <;> simp [hr, h.prevInbox]
  | sendRound r chains =>
    have hcan : ∀ ch, w.canSendChain sender i ch = s.canSendChain sender i ch := fun ch => by
      dsimp only [SyncSigWordState.canSendChain, SyncSigState.canSendChain]
      rw [h.currentRound]
      by_cases hr : s.currentRound = 0 <;> simp [hr, h.prevInbox]
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    simp only [h.corrupt, h.currentRound, h.ready, hcan]
    split_ifs
    · exact ⟨rfl, ⟨rfl, rfl, by simp [h.signed], rfl,
        by simp [h.outbox], h.injected, h.prevInbox⟩⟩
    · exact ⟨rfl, h⟩

/-- Related states answer every backdoor query identically and stay related. -/
theorem SyncSigWordRel.onBackdoor {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender : Fin n) (rounds : ℕ)
    (bq : SyncSigBackQ n (List Bool)) :
    (w.onBackdoor sender rounds bq).1 = (s.onBackdoor sender rounds bq).1 ∧
      SyncSigWordRel (w.onBackdoor sender rounds bq).2 (s.onBackdoor sender rounds bq).2 := by
  cases bq with
  | inspectParty i =>
    exact ⟨by simp [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor, h.currentRound, h.ready,
      h.outbox], h⟩
  | inject recipient ch =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.signed]
    split_ifs
    · exact ⟨rfl, ⟨rfl, rfl, rfl, h.ready, h.outbox,
        by simp [h.injected], h.prevInbox⟩⟩
    · exact ⟨rfl, h⟩
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.ready]
    split_ifs
    · refine ⟨rfl, ⟨rfl, rfl, h.signed, rfl, rfl, rfl, fun _ j => ?_⟩⟩
      simp [SyncSigWordState.prevInbox, h.outbox, h.injected]
    · exact ⟨rfl, h⟩

private theorem SyncSigWordRel.corruptRouter_step {n : ℕ} {sW : SyncSigWordState n}
    {sF : SyncSigState n (List Bool)} (hrel : SyncSigWordRel sW sF) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕
      RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool))) :
    ∃ r sW' sF',
      ((corruptRouter C ((fSyncSigWord n sender rounds).toProtocol κ C)).handle q).run sW =
        pure (r, sW') ∧
      ((corruptRouter C ((fsyncSig n sender rounds (List Bool)).toProtocol κ C)).handle q).run sF =
        pure (r, sF') ∧
      SyncSigWordRel sW' sF' := by
  rcases q with ⟨i, x⟩ | nq
  · have hlW := (fSyncSigWord n sender rounds).corruptRouter_handle_inl_run_pure κ C
      (onIn := SyncSigWordState.onInput sender rounds) (fun _ _ _ => rfl) i x sW
    have hlF := (fsyncSig n sender rounds (List Bool)).corruptRouter_handle_inl_run_pure κ C
      (onIn := SyncSigState.onInput sender rounds) (fun _ _ _ => rfl) i x sF
    by_cases hi : i ∈ C
    · exact ⟨none, sW, sF, hlW.trans (congrArg pure (ite_eq_left hi)),
        hlF.trans (congrArg pure (ite_eq_left hi)), hrel⟩
    · obtain ⟨hr, hrel'⟩ := hrel.onInput sender i rounds x
      exact ⟨(sW.onInput sender rounds i x).1, (sW.onInput sender rounds i x).2,
        (sF.onInput sender rounds i x).2, hlW.trans (congrArg pure (ite_eq_right hi)),
        hlF.trans (congrArg pure ((ite_eq_right hi).trans (Prod.ext hr.symm rfl))), hrel'⟩
  · have hrW := (fSyncSigWord n sender rounds).corruptRouter_handle_inr_run_pure κ C
      (onIn := SyncSigWordState.onInput sender rounds)
      (onBack := SyncSigWordState.onBackdoor sender rounds)
      (fun _ _ _ => rfl) (fun _ _ => rfl) nq sW
    have hrF := (fsyncSig n sender rounds (List Bool)).corruptRouter_handle_inr_run_pure κ C
      (onIn := SyncSigState.onInput sender rounds)
      (onBack := SyncSigState.onBackdoor sender rounds)
      (fun _ _ _ => rfl) (fun _ _ => rfl) nq sF
    rcases nq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · obtain ⟨hr, hrel'⟩ := hrel.onInput sender i rounds x
        exact ⟨.inl (sW.onInput sender rounds i x).1, _, _,
          hrW.trans (congrArg pure (routedPure_inl_of_mem _ _ hi x sW)),
          hrF.trans (congrArg pure ((routedPure_inl_of_mem _ _ hi x sF).trans
            (Prod.ext (congrArg Sum.inl hr.symm) rfl))), hrel'⟩
      · exact ⟨.inl none, sW, sF,
          hrW.trans (congrArg pure (routedPure_inl_of_notMem _ _ hi x sW)),
          hrF.trans (congrArg pure (routedPure_inl_of_notMem _ _ hi x sF)), hrel⟩
    · obtain ⟨hr, hrel'⟩ := hrel.onBackdoor sender rounds bq
      exact ⟨.inr (sW.onBackdoor sender rounds bq).1, _, _,
        hrW.trans (congrArg pure (routedPure_inr _ _ _ bq sW)),
        hrF.trans (congrArg pure ((routedPure_inr _ _ _ bq sF).trans
          (Prod.ext (congrArg Sum.inr hr.symm) rfl))), hrel'⟩

/-- `Computational.ProtocolCap` transfers from the word-state functionality `fSyncSigWord` to
`fsyncSig` over `List Bool` payloads, for every adversary `Sim`, static corruption set `C`, and
environment `Z` (library infrastructure, no cited result): the two routed machines return equal
replies along every reachable run. -/
theorem protocolCap_fsyncSig_of_word {n : ℕ} [NeZero n] (sender : Fin n) (rounds : ℕ)
    {Q R : Type}
    {Sim : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R}
    {C : Finset (Fin n)}
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
    (hcap : Computational.ProtocolCap (syncSigPartyPort n) (syncSigBackPort n)
      (fSyncSigWord n sender rounds).toProtocol Sim C Z) :
    Computational.ProtocolCap (syncSigPartyPort n) (syncSigBackPort n)
      (fsyncSig n sender rounds (List Bool)).toProtocol Sim C Z := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  refine ⟨cap, hcapPoly, fun e σ oracle sO sF0 hsF0 => ?_⟩
  let mW := corruptRouter C ((fSyncSigWord n sender rounds).toProtocol e.secParam C)
  let mF := corruptRouter C ((fsyncSig n sender rounds (List Bool)).toProtocol e.secParam C)
  have htr : ∀ {α : Type} {prog : ProbOracleComp _ α} {sW : mW.State} {t : σ},
      RepliesFitOn mW WordInterface.empty
        (WordInterface.exec (syncSigPartyPort n) (syncSigIdealNetPort n))
        e.replyBound (cap e) oracle prog sW t →
      ∀ sF : mF.State, SyncSigWordRel sW sF →
      RepliesFitOn mF WordInterface.empty
        (WordInterface.exec (syncSigPartyPort n) (syncSigIdealNetPort n))
        e.replyBound (cap e) oracle prog sF t := by
    intro α prog sW t hfit
    induction hfit with
    | pure a _ t => exact fun sF _ => .pure a sF t
    | coin _ ih => exact fun sF hrel => .coin fun u => ih u sF hrel
    | @query q _ sW t fits _ ih =>
      intro sF hrel
      obtain ⟨r, sW', sF', hW, hF, hrel'⟩ :=
        hrel.corruptRouter_step sender rounds e.secParam C q
      have hmem : ((r, sW'), t) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
            ((mW.handle q).run sW)) t).support := by
        rw [runWith_lowerWith_empty, hW, Machine.closeEval_pure, PMF.pure_map]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      exact .query_of_run_eq_pure q sF sF' hF (fits _ hmem) (ih _ hmem sF' hrel')
  obtain rfl : sF0 = ({ corrupt := C } : SyncSigState n (List Bool)) :=
    (PMF.mem_support_pure_iff _ sF0).mp hsF0
  exact htr (hreach e σ oracle sO ({ corrupt := C } : SyncSigWordState n)
    ((PMF.mem_support_pure_iff _ _).mpr rfl)) _ (.init C)

end Cslib.Crypto.Protocols.UC

end
