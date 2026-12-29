/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Internal Step-Indexed Reply-Length Invariant for `fact`

A lightweight, computability-free step-indexed invariant `FactStateBounded` on `ACTState n`
bounding `issueReqs` and `spendReqs` lengths by `k` and every output-visible field (`ctx`, `amt`,
`debit`, `refund`, and `noteId` handles `2 * reqId` / `2 * sid + 1`) by a linear function of the
request-length envelope `B`. It establishes the uniform quadratic per-activation reply-length bound
`factReplyBound n B` on `corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)` without
requiring `maxCredit` or `ctxBound` to be polynomial-time computable.

Lives under `Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (privately imported by `ExecCut.lean`, not
part of the public `VOLEACT` API). Uses no `Prop`-valued structures.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.Internal.factViewBound`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.Internal.factReplyBound`: explicit polynomial reply-length
  envelopes for `fact`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.Internal.FactStateBounded`: step-indexed `ACTState n`
  invariant (a `def`, not a structure).

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.Internal.factStateBounded_init`: initial `fact` state.
* `Cslib.Crypto.Protocols.UC.VOLEACT.Internal.factStateBounded_routed`: single-step preservation
  and reply-length bound for statically routed `fact` (combining private per-port issuer, client,
  and backdoor lemmas).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM

/-- Per-entry / party-reply encoded-length envelope for `fact` at party count `n + 1` and query
envelope `B`. -/
@[expose] def factViewBound (n B : ℕ) : ℕ :=
  8 * B + 2 * n + 16

/-- Quadratic per-activation encoded-reply bound for statically routed `fact` after at most `B`
activations of encoded query length at most `B`. -/
@[expose] def factReplyBound (n B : ℕ) : ℕ :=
  3 * (B * (2 * factViewBound n B + 1)) + factViewBound n B + 4

/-- Output-visible field bound on an `ACTIssueEntry n`. -/
@[expose] def factIssueOK {n : ℕ} (B : ℕ) (e : ACTIssueEntry n) : Prop :=
  match e.phase with
  | .pending ctx amt => ctx.length ≤ B ∧ (encNat amt).length ≤ B
  | .decided _ ctx amt => ctx.length ≤ B ∧ (encNat amt).length ≤ B
  | .finalized nid? => ∀ nid ∈ nid?, (encNat nid).length ≤ 2 * B + 1

/-- Output-visible field bound on an `ACTSpendEntry n`. -/
@[expose] def factSpendOK {n : ℕ} (B : ℕ) (e : ACTSpendEntry n) : Prop :=
  match e.phase with
  | .pending _ ctx d => ctx.length ≤ B ∧ (encNat d).length ≤ B
  | .decided r? ctx d =>
    (∀ r ∈ r?, (encNat r).length ≤ B) ∧ ctx.length ≤ B ∧ (encNat d).length ≤ B
  | .finalized res? =>
    ∀ r ∈ res?, (encNat r.noteId).length ≤ 2 * B + 1 ∧ (encNat r.refund).length ≤ B

/-- Step-indexed invariant on `ACTState n` bounding `issueReqs` and `spendReqs` lengths by `k` and
their output-visible fields by `B` (a `def`, not a structure). -/
@[expose] def FactStateBounded {n : ℕ} (B k : ℕ) (s : ACTState n) : Prop :=
  s.issueReqs.length ≤ k ∧ (∀ e ∈ s.issueReqs, factIssueOK B e) ∧
    s.spendReqs.length ≤ k ∧ (∀ e ∈ s.spendReqs, factSpendOK B e)

/-- `FactStateBounded` is monotone from `k` to `k + 1`. -/
private theorem FactStateBounded.succ {n B k : ℕ} {s : ACTState n} (h : FactStateBounded B k s) :
    FactStateBounded B (k + 1) s := by
  rcases h with ⟨hiL, hiOK, hsL, hsOK⟩
  exact ⟨Nat.le_succ_of_le hiL, hiOK, Nat.le_succ_of_le hsL, hsOK⟩

/-- Initial `fact` state satisfies `FactStateBounded B 0`. -/
theorem factStateBounded_init {n : ℕ} (B κ : ℕ) (C : Finset (Fin (n + 1))) :
    FactStateBounded B 0 ({ secParam := κ, corrupt := C } : ACTState n) :=
  ⟨le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩

/-- `ACTState.nextPendingIssue` and `ACTState.nextPendingSpend` fit in `factViewBound n B`. -/
private theorem fact_nextPending_len_le {n B k : ℕ} (hk : k ≤ B) {s : ACTState n}
    (hs : FactStateBounded B k s) :
    ((actPartyPort n).reply s.nextPendingIssue).length ≤ factViewBound n B ∧
      ((actPartyPort n).reply s.nextPendingSpend).length ≤ factViewBound n B := by
  rcases hs with ⟨hiL, hiOK, hsL, hsOK⟩
  have hnone : ((actPartyPort n).reply none).length ≤ factViewBound n B := by
    enc_len [actPartyPort, WordPort.party, factViewBound]
  constructor
  · cases hf : s.nextPendingIssue with
    | none => exact hnone
    | some out =>
      obtain ⟨⟨e, rid⟩, hmem, hout⟩ := List.exists_of_findSome?_eq_some hf
      rcases e with ⟨⟨ctx, amt⟩ | _ | _, cl⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at hout
      subst hout
      have hlt : rid < s.issueReqs.length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hrid := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := rid))).trans
        (by omega : rid ≤ B)
      have hcl : (encFinEnum (Fin (n + 1)) cl).length < n + 1 := by
        simpa only [Nat.card_fin] using length_encFinEnum_lt cl
      obtain ⟨hctx, hamt⟩ := hiOK _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        factViewBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  · cases hf : s.nextPendingSpend with
    | none => exact hnone
    | some out =>
      obtain ⟨⟨e, sid⟩, hmem, hout⟩ := List.exists_of_findSome?_eq_some hf
      rcases e with ⟨⟨_, ctx, d⟩ | _ | _, _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at hout
      subst hout
      have hlt : sid < s.spendReqs.length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hsid := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := sid))).trans
        (by omega : sid ≤ B)
      obtain ⟨hctx, hd⟩ := hsOK _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        factViewBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

/-- Issuer-side `factOnInput` preserves `FactStateBounded` and replies within `factViewBound`. -/
private theorem factStateBounded_onInput_issuer {n B k : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (hk : k ≤ B)
    (x : ACTInput) (hq : ((actPartyPort n).query (0, x)).length ≤ B)
    {s : ACTState n} (hs : FactStateBounded B k s) :
    ((actPartyPort n).reply (factOnInput maxCredit ctxBound 0 x s).1).length ≤ factViewBound n B ∧
      FactStateBounded B (k + 1) (factOnInput maxCredit ctxBound 0 x s).2 := by
  have hnone : ((actPartyPort n).reply none).length ≤ factViewBound n B := by
    enc_len [actPartyPort, WordPort.party, factViewBound]
  have hs0 := hs
  rcases hs with ⟨hiL, hiOK, hsL, hsOK⟩
  cases x with
  | pollPendingIssue =>
    exact ⟨(fact_nextPending_len_le hk hs0).1, hs0.succ⟩
  | pollPendingSpend =>
    exact ⟨(fact_nextPending_len_le hk hs0).2, hs0.succ⟩
  | issueDecide rid acc =>
    simp only [factOnInput, ↓reduceIte]
    rcases hg : s.issueReqs[rid]? with _ | ⟨⟨ctx, amt⟩ | _ | _, cl⟩ <;>
      try exact ⟨hnone, hs0.succ⟩
    refine ⟨hnone, by simpa using Nat.le_succ_of_le hiL,
      fun e he => (List.mem_or_eq_of_mem_set he).elim (hiOK e) fun h => by
        subst h
        exact hiOK ⟨.pending ctx amt, cl⟩ (List.mem_of_getElem? hg),
      Nat.le_succ_of_le hsL, hsOK⟩
  | spendRefund sid r? =>
    simp only [factOnInput, ↓reduceIte]
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    rcases hg : s.spendReqs[sid]? with _ | ⟨⟨nid, ctx, d⟩ | _ | _, cl⟩ <;>
      try exact ⟨hnone, hs0.succ⟩
    obtain ⟨hctx, hd⟩ := hsOK _ (List.mem_of_getElem? hg)
    have hfin : ∀ e ∈ s.spendReqs.set sid ⟨.finalized none, cl⟩, factSpendOK B e :=
      fun e he => (List.mem_or_eq_of_mem_set he).elim (hsOK e) fun h => by
        subst h
        exact fun _ hm => by cases hm
    refine ⟨hnone, ?_⟩
    cases r? with
    | none =>
      exact ⟨Nat.le_succ_of_le hiL, hiOK,
        by simpa [ACTState.acceptSpend] using Nat.le_succ_of_le hsL,
        fun e he => (List.mem_or_eq_of_mem_set he).elim (hsOK e) fun h => by
          subst h
          exact ⟨(fun _ hm => by cases hm), hctx, hd⟩⟩
    | some r =>
      have hrL : (encNat r).length ≤ B := by
        enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
      dsimp only [ACTState.acceptSpend]
      rcases findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx with _ | ⟨_, _⟩
      · exact ⟨Nat.le_succ_of_le hiL, hiOK, by simpa using Nat.le_succ_of_le hsL, hfin⟩
      · dsimp only
        split_ifs
        · refine ⟨Nat.le_succ_of_le hiL, hiOK,
            by simpa [resolveConflictingSpends] using Nat.le_succ_of_le hsL, fun e he => ?_⟩
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
          have h0 : factSpendOK B e0 := (List.mem_or_eq_of_mem_set he0).elim (hsOK e0) fun h => by
            subst h
            exact ⟨fun _ hm => (Option.some.inj (Option.mem_def.mp hm)) ▸ hrL, hctx, hd⟩
          rcases e0 with ⟨⟨_, _, _⟩ | _ | _, _⟩ <;> try exact h0
          dsimp only
          split_ifs
          · exact fun _ h => by cases h
          · exact h0
        · exact ⟨Nat.le_succ_of_le hiL, hiOK, by simpa using Nat.le_succ_of_le hsL, hfin⟩
  | _ => exact ⟨hnone, hs0.succ⟩

/-- Client-side `factOnInput` preserves `FactStateBounded` and replies within `factViewBound`. -/
private theorem factStateBounded_onInput_client {n B k : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (hk : k ≤ B)
    {i : Fin (n + 1)} (hi : i ≠ 0) (x : ACTInput)
    (hq : ((actPartyPort n).query (i, x)).length ≤ B)
    {s : ACTState n} (hs : FactStateBounded B k s) :
    ((actPartyPort n).reply (factOnInput maxCredit ctxBound i x s).1).length ≤ factViewBound n B ∧
      FactStateBounded B (k + 1) (factOnInput maxCredit ctxBound i x s).2 := by
  have hnone : ((actPartyPort n).reply none).length ≤ factViewBound n B := by
    enc_len [actPartyPort, WordPort.party, factViewBound]
  have hs0 := hs
  rcases hs with ⟨hiL, hiOK, hsL, hsOK⟩
  cases x <;> simp only [factOnInput, hi, ↓reduceIte]
  case issueReq ctx amt =>
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    have hqL : ctx.length ≤ B ∧ (encNat amt).length ≤ B := by
      enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    have hh := (length_encNat_le_of_lt_two_pow
      (Nat.lt_two_pow_self (n := s.issueReqs.length))).trans (hiL.trans hk)
    refine ⟨?_, by simpa using Nat.succ_le_succ hiL, fun e he =>
      (List.mem_append.mp he).elim (hiOK e) fun h => List.mem_singleton.mp h ▸ hqL,
      Nat.le_succ_of_le hsL, hsOK⟩
    enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
      factViewBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  case pollIssue rid =>
    rcases hg : s.issueReqs[rid]? with _ | ⟨_ | _ | nid?, _⟩ <;> try exact ⟨hnone, hs0.succ⟩
    dsimp only
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    refine ⟨?_, hs0.succ⟩
    have hn := hiOK _ (List.mem_of_getElem? hg)
    rcases nid? with _ | nid <;> (try have hnid := hn nid rfl) <;>
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        factViewBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  case spendReq nid ctx d =>
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    cases s.noteOf i nid ctx <;> try exact ⟨hnone, hs0.succ⟩
    dsimp only
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    have hqL : ctx.length ≤ B ∧ (encNat d).length ≤ B := by
      enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    have hh := (length_encNat_le_of_lt_two_pow
      (Nat.lt_two_pow_self (n := s.spendReqs.length))).trans (hsL.trans hk)
    refine ⟨?_, Nat.le_succ_of_le hiL, hiOK, by simpa using Nat.succ_le_succ hsL, fun e he =>
      (List.mem_append.mp he).elim (hsOK e) fun h => List.mem_singleton.mp h ▸ hqL⟩
    enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
      factViewBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  case pollSpend sid =>
    rcases hg : s.spendReqs[sid]? with _ | ⟨_ | _ | res?, _⟩ <;> try exact ⟨hnone, hs0.succ⟩
    dsimp only
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    refine ⟨?_, hs0.succ⟩
    have hr := hsOK _ (List.mem_of_getElem? hg)
    rcases res? with _ | res <;> (try obtain ⟨hnid, href⟩ := hr res rfl) <;>
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        encACTSpendResult_apply, factViewBound, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  all_goals exact ⟨hnone, hs0.succ⟩

/-- Encoded `ACTBackR.snapshot` of a `FactStateBounded B k` state (`k ≤ B`) fits in
`factReplyBound n B - 1`. -/
private theorem fact_snapshot_len_le {n B k : ℕ} (hk : k ≤ B) {s : ACTState n}
    (hs : FactStateBounded B k s) :
    ((actBackPort n).reply (.snapshot s.openIssueViews s.openSpendViews)).length + 1 ≤
      factReplyBound n B := by
  rcases hs with ⟨hiL, hiOK, hsL, hsOK⟩
  have hIv : (encList (encACTIssueView n) s.openIssueViews).length ≤
      B * (2 * factViewBound n B + 1) := by
    refine length_encList_le_mul _
      ((List.length_filterMap_le _ _).trans (by simpa using hiL.trans hk)) fun v hv => ?_
    obtain ⟨⟨e, rid⟩, hmem, hveq⟩ := List.mem_filterMap.mp hv
    have hlt : rid < s.issueReqs.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
    have hrid := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := rid))).trans
      (by omega : rid ≤ B)
    rcases e with ⟨⟨ctx, amt⟩ | ⟨acc, ctx, amt⟩ | _, cl⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hveq <;> subst hveq
    all_goals
      have hcl : (encFinEnum (Fin (n + 1)) cl).length < n + 1 := by
        simpa only [Nat.card_fin] using length_encFinEnum_lt cl
      obtain ⟨hctx, hamt⟩ := hiOK _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len [encACTIssueView_apply, encBool_apply, factViewBound]
  have hSv : (encList encACTSpendView s.openSpendViews).length ≤
      B * (2 * factViewBound n B + 1) := by
    refine length_encList_le_mul _
      ((List.length_filterMap_le _ _).trans (by simpa using hsL.trans hk)) fun v hv => ?_
    obtain ⟨⟨e, sid⟩, hmem, hveq⟩ := List.mem_filterMap.mp hv
    have hlt : sid < s.spendReqs.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
    have hsid := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := sid))).trans
      (by omega : sid ≤ B)
    rcases e with ⟨⟨_, ctx, d⟩ | ⟨r?, ctx, d⟩ | _, _⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hveq <;> subst hveq
    · obtain ⟨hctx, hd⟩ := hsOK _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len [encACTSpendView_apply, factViewBound]
    · obtain ⟨hr, hctx, hd⟩ := hsOK _ (List.fst_mem_of_mem_zipIdx hmem)
      cases r? with
      | none => enc_len [encACTSpendView_apply, factViewBound]
      | some r =>
        have hrL := hr r rfl
        enc_len [encACTSpendView_apply, factViewBound]
  enc_len [actBackPort, actBackREquiv, factReplyBound,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

/-- `factOnBackdoor` preserves `FactStateBounded` and replies within `factReplyBound n B - 1`. -/
private theorem factStateBounded_onBackdoor {n B k : ℕ} (maxCredit : ℕ → ℕ) (hk : k ≤ B)
    (q : ACTBackQ) {s : ACTState n} (hs : FactStateBounded B k s) :
    ((actBackPort n).reply (factOnBackdoor maxCredit q s).1).length + 1 ≤ factReplyBound n B ∧
      FactStateBounded B (k + 1) (factOnBackdoor maxCredit q s).2 := by
  have hack : ((actBackPort n).reply .ack).length + 1 ≤ factReplyBound n B := by
    enc_len [actBackPort, actBackREquiv, encUnit_apply, factReplyBound, factViewBound,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  have hs0 := hs
  rcases hs with ⟨hiL, hiOK, hsL, hsOK⟩
  cases q with
  | poll => exact ⟨fact_snapshot_len_le hk hs0, hs0.succ⟩
  | deliverIssue rid =>
    dsimp only [factOnBackdoor]
    rcases hg : s.issueReqs[rid]? with _ | ⟨_ | ⟨acc, ctx, amt⟩ | _, cl⟩ <;>
      try exact ⟨hack, hs0.succ⟩
    have hlt := (List.getElem?_eq_some_iff.mp hg).1
    dsimp only [ACTState.settleIssue]
    refine ⟨hack, ?_⟩
    split_ifs
    · refine ⟨by simpa using Nat.le_succ_of_le hiL, fun e he =>
        (List.mem_or_eq_of_mem_set he).elim (hiOK e) fun h => ?_, Nat.le_succ_of_le hsL, hsOK⟩
      subst h
      intro nid hm
      rw [← Option.some.inj (Option.mem_def.mp hm)]
      exact (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans (by omega)
    · refine ⟨by simpa using Nat.le_succ_of_le hiL, fun e he =>
        (List.mem_or_eq_of_mem_set he).elim (hiOK e) fun h => ?_, Nat.le_succ_of_le hsL, hsOK⟩
      subst h
      exact fun _ hm => by cases hm
  | deliverSpend sid =>
    dsimp only [factOnBackdoor]
    rcases hg : s.spendReqs[sid]? with _ | ⟨_ | ⟨r?, _, _⟩ | _, cl⟩ <;>
      try exact ⟨hack, hs0.succ⟩
    have hlt := (List.getElem?_eq_some_iff.mp hg).1
    have hr := (hsOK _ (List.mem_of_getElem? hg)).1
    have hfin : FactStateBounded B (k + 1)
        { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ } :=
      ⟨Nat.le_succ_of_le hiL, hiOK, by simpa using Nat.le_succ_of_le hsL,
        fun e he => (List.mem_or_eq_of_mem_set he).elim (hsOK e) fun h => by
          subst h
          exact fun _ hm => by cases hm⟩
    refine ⟨hack, ?_⟩
    cases r? with
    | none => exact hfin
    | some r =>
      dsimp only [ACTState.settleSpend]
      cases findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with
      | none => exact hfin
      | some _ =>
        refine ⟨Nat.le_succ_of_le hiL, hiOK, by simpa using Nat.le_succ_of_le hsL, fun e he =>
          (List.mem_or_eq_of_mem_set he).elim (hsOK e) fun h => ?_⟩
        subst h
        intro res hm
        rw [← Option.some.inj (Option.mem_def.mp hm)]
        dsimp only
        exact ⟨(length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans (by omega), hr r rfl⟩

/-- Combined single-activation preservation and `factReplyBound n B` reply-length bound for
`corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)`. -/
theorem factStateBounded_routed {n B k κ b : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) (hk : k ≤ B) {s : ACTState n} (hs : FactStateBounded B k s)
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput ACTBackQ)
    (hq : ((WordInterface.exec (actPartyPort n) (actIdealNetPort n)).request q).length ≤ B)
    {y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).handle q).run s))) :
    ((WordInterface.exec (actPartyPort n) (actIdealNetPort n)).reply q y.1).length ≤
        factReplyBound n B ∧
      FactStateBounded B (k + 1) y.2 := by
  have hin : ∀ (i : Fin (n + 1)) (x : ACTInput),
      ((actPartyPort n).query (i, x)).length ≤ B →
      ((actPartyPort n).reply (factOnInput maxCredit ctxBound i x s).1).length ≤ factViewBound n B ∧
        FactStateBounded B (k + 1) (factOnInput maxCredit ctxBound i x s).2 := fun i x hix => by
    by_cases hi : i = 0
    · subst hi
      exact factStateBounded_onInput_issuer maxCredit ctxBound hk x hix hs
    · exact factStateBounded_onInput_client maxCredit ctxBound hk hi x hix hs
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · dsimp only [corruptRouter, routeCorrupt, IdealFunctionality.toProtocol, fact] at hy
    split_ifs at hy
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      refine ⟨?_, hs.succ⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actPartyPort,
        WordPort.party, factReplyBound, factViewBound]
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      obtain ⟨hr, hs'⟩ := hin i x hq
      refine ⟨?_, hs'⟩
      dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, factReplyBound]
      omega
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fact] at hy
    split_ifs at hy
    · rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hz]
      have hq' : ((actPartyPort n).query (i, x)).length ≤ B := by
        enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actIdealNetPort,
          WordPort.sum, Sum.elim_inr] at hq
      obtain ⟨hr, hs'⟩ := hin i x hq'
      refine ⟨?_, hs'⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actIdealNetPort,
        WordPort.sum, factReplyBound] at hr ⊢
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      refine ⟨?_, hs.succ⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actIdealNetPort,
        WordPort.sum, actPartyPort, WordPort.party, factReplyBound, factViewBound]
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fact] at hy
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hz]
    obtain ⟨hr, hs'⟩ := factStateBounded_onBackdoor maxCredit hk bq hs
    refine ⟨?_, hs'⟩
    enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, actIdealNetPort,
      WordPort.sum] at hr ⊢

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
