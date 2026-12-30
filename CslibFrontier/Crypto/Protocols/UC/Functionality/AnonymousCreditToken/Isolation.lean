/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Foundations.Data.List.GetElemSet
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.List.ZipIdxFind

/-!
# Multi-Client Isolation, Double-Spend Prevention, and Boundary Breaks for `fact`

Original library infrastructure (no cited paper theorem) proving multi-step trace and UC-execution
isolation, double-spend prevention, cooperative lifecycle, and sharp separation results for the
deterministic, pull-based, static-corruption ideal functionality `fact` (`Core.lean`), complementing
`PPT.lean` and `AnonymousCreditTokenConcrete.lean` (no computational assumptions, runtime bounds,
or built-in liveness).

## Main definitions

* `ACTActivation`, `factStep`, `factRun`: deterministic `fact` activation traces.
* `ACTState.NoteBurned`, `ACTState.SpendAccepted`, `ACTNoClientSpendOnQuery`: handle burn, spend
  acceptance, and environment-query guard.
* `actIssueTrace`, `actSpendTrace`, `ACTSpendHop`, `actSpendChainTrace`, `actChainFinalId`,
  `ACTSpendChainValid`: issuance, spend, and sequential multi-hop spend-chain traces.

## Main results

* `exists_factRun_of_mem_support_execMachine`, `ACTState.Inv.factRun_balance_bounds`: UC
  `execMachine` trace extraction, exact conservation, and sharp `2 * (maxCredit κ - 1)` bounds.
* `ACTState.NoteBurned.factRun`, `ACTState.Inv.spendRefund_accept_burns_and_rejects`,
  `factRun_accepted_spends_eq`, `execMachine_fact_accepted_spends_eq`: permanent burn, conflict
  rejection, replay prevention, and concurrent/multi-client at-most-one-winner exclusion.
* `factOnInput_issueReq_reject_iff`, `factOnInput_spendReq_reject_iff_of_mem`,
  `factRun_honest_note_isolated`, `execMachine_fact_honest_note_isolated`: exact `(V4)`, context,
  and balance rejection boundaries plus honest-client ownership isolation (even for `0 ∈ C`).
* `factRun_actIssueTrace_accept`, `factRun_actSpendTrace_accept`, `factRun_actSpendChainTrace`,
  `factRun_init_issue_and_spend_chain`, `factRun_max_note_balance_tight`: cooperative lifecycle,
  multi-hop spend-chain conservation, and tightness of `2 * (maxCredit κ - 1)`.
* `factRun_corruptPool_cross_spend_break`, `factRun_init_eq_self_of_degenerate`,
  `factRun_actIssueTrace_refuse`, `factRun_actSpendTrace_refuse`,
  `factRun_decided_issue_withheld`, `factRun_decided_spend_withheld`: sharp corrupt-pool sharing,
  degenerate-parameter, issuer-refusal, and withheld-delivery breaks.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and static corruptions.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and `(V4)` range bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.ForMathlib.List (getElem?_append_of_eq_some getElem?_set_of_ne_val mem_set_of_ne)

/-! ### Deterministic traces and shared step lemmas -/

/-- Single protocol-port activation of `(n + 1)`-party `fact`. -/
abbrev ACTActivation (n : ℕ) : Type := RoutedNetQ (n + 1) ACTInput ACTBackQ

/-- Single deterministic successor-state step of `fact` on an `ACTActivation`. -/
@[expose] def factStep {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (s : ACTState n) :
    ACTActivation n → ACTState n
  | .inl (i, x) => (factOnInput maxCredit ctxBound i x s).2
  | .inr q => (factOnBackdoor maxCredit q s).2

/-- Execute a finite list of `fact` activations left-to-right from state `s`. -/
@[expose] def factRun {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (tr : List (ACTActivation n))
    (s : ACTState n) : ACTState n := tr.foldl (factStep maxCredit ctxBound) s

private theorem factRun_append {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (t₁ t₂ : List (ACTActivation n)) (s : ACTState n) :
    factRun maxCredit ctxBound (t₁ ++ t₂) s =
      factRun maxCredit ctxBound t₂ (factRun maxCredit ctxBound t₁ s) := List.foldl_append

private theorem factRun_preserves {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    (Q : ACTActivation n → Prop) (P : ACTState n → Prop)
    (hstep : ∀ s ev, Q ev → P s → P (factStep maxCredit ctxBound s ev))
    {tr : List (ACTActivation n)} (htr : ∀ ev ∈ tr, Q ev) {s : ACTState n} (hs : P s) :
    P (factRun maxCredit ctxBound tr s) := by
  induction tr generalizing s with
  | nil => exact hs
  | cons ev _ ih => exact ih (fun e he => htr e (.tail _ he)) (hstep s ev (htr ev (.head _)) hs)

/-- Every finite `fact` trace preserves `ACTState.Inv`. -/
theorem ACTState.Inv.factRun {n : ℕ} {maxCredit : ℕ → ℕ} (ctxBound : ℕ → ℕ) {s : ACTState n}
    (h : s.Inv maxCredit) (tr : List (ACTActivation n)) :
    (Cslib.Crypto.Protocols.UC.factRun maxCredit ctxBound tr s).Inv maxCredit :=
  factRun_preserves (fun _ => True) (·.Inv maxCredit)
    (fun _ ev _ ht => match ev with | .inl (i, x) => ht.onInput i x | .inr q => ht.onBackdoor q)
    (fun _ _ => trivial) h

section TraceSteps
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)

/-- Every `fact` trace fixes `secParam`/`corrupt` and keeps `totalGranted`/`totalSpent` monotone. -/
theorem factRun_params_and_mono (tr : List (ACTActivation n)) (s : ACTState n) :
    let s' := factRun maxCredit ctxBound tr s
    s'.secParam = s.secParam ∧ s'.corrupt = s.corrupt ∧
      s.totalGranted ≤ s'.totalGranted ∧ s.totalSpent ≤ s'.totalSpent := by
  refine factRun_preserves (fun _ => True) (fun t => t.secParam = s.secParam ∧
      t.corrupt = s.corrupt ∧ s.totalGranted ≤ t.totalGranted ∧ s.totalSpent ≤ t.totalSpent)
    (fun t ev _ ⟨hsec, hcor, hgr, hsp⟩ => ?_) (fun _ _ => trivial) ⟨rfl, rfl, le_rfl, le_rfl⟩
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · rcases factOnInput_snd_cases maxCredit ctxBound i x t with
      h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> try exact ⟨hsec, hcor, hgr, hsp⟩
    exact ⟨hsec, hcor, hgr.trans (Nat.le_add_right _ _), hsp.trans (Nat.le_add_right _ _)⟩
  · rcases factOnBackdoor_snd_cases maxCredit q t with
      h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [h] <;>
      try exact ⟨hsec, hcor, hgr, hsp⟩
    exact ⟨hsec, hcor, hgr.trans (Nat.le_add_right _ _), hsp⟩

private theorem factStep_issue_nonPending {s : ACTState n} {rid : ℕ} {e : ACTIssueEntry n}
    (ev : ACTActivation n) (he : s.issueReqs[rid]? = some e) (hnp : ∀ c a, e.phase ≠ .pending c a)
    (hnd : ∀ acc c a, e.phase = .decided acc c a → ev ≠ .inr (.deliverIssue rid)) :
    (factStep maxCredit ctxBound s ev).issueReqs[rid]? = some e := by
  have hdel {r' acc c a cl} {e₁ : ACTIssueEntry n}
      (h0 : s.issueReqs[r']? = some ⟨.decided acc c a, cl⟩) (hev : ev = .inr (.deliverIssue r')) :
      (s.issueReqs.set r' e₁)[rid]? = some e :=
    (List.getElem?_set_ne fun (h : r' = rid) => hnd acc c a
      (congrArg ACTIssueEntry.phase (Option.some.inj (h0.symm.trans (h ▸ he)))).symm
      (h ▸ hev)).trans he
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      hs | ⟨_, _, _, c, a, _, _, h0, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;> rw [hs] <;> try exact he
    · exact getElem?_set_of_ne_val h0 he fun hc => hnp c a (hc ▸ rfl)
    · exact getElem?_append_of_eq_some he
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, rfl, h0, _, _, hs⟩ | ⟨_, _, _, _, _, rfl, h0, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ <;> rw [hs] <;>
      first | exact he | exact hdel h0 rfl

private theorem factStep_spend_nonPending {s : ACTState n} {sid : ℕ} {e : ACTSpendEntry n}
    (ev : ACTActivation n) (he : s.spendReqs[sid]? = some e)
    (hnp : ∀ nid c d, e.phase ≠ .pending nid c d) :
    let s' := factStep maxCredit ctxBound s ev
    s'.spendReqs[sid]? = some e ∨ ∃ r? c d res?, e.phase = .decided r? c d ∧
      ev = .inr (.deliverSpend sid) ∧ (r? = none → res? = none) ∧
      s'.spendReqs[sid]? = some ⟨.finalized res?, e.client⟩ := by
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · refine .inl ?_
    rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, nid, c, d, _, _, _, _, h0, _, _, _, hs⟩ |
      ⟨_, _, nid, c, d, _, _, h0, hs⟩ | ⟨_, _, _, nid, c, d, _, _, h0, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;> rw [hs] <;>
      try first | exact he | exact getElem?_set_of_ne_val h0 he fun hc => hnp nid c d (hc ▸ rfl)
    · exact notPending_resolveConflictingSpends _ nid sid
        (getElem?_set_of_ne_val h0 he fun hc => hnp nid c d (hc ▸ rfl)) hnp
    · exact getElem?_append_of_eq_some he
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨k, r, c, d, _, _, _, rfl, h0, _, hs⟩ | ⟨k, r?, c, d, _, rfl, h0, hs⟩ <;>
      rw [hs] <;> try exact .inl he
    · rcases eq_or_ne k sid with rfl | hne
      · cases Option.some.inj (h0.symm.trans he)
        exact .inr ⟨some r, c, d, some ⟨2 * k + 1, r⟩, rfl, rfl, (fun hc => by cases hc),
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp h0).1⟩
      · exact .inl ((List.getElem?_set_ne hne).trans he)
    · rcases eq_or_ne k sid with rfl | hne
      · cases Option.some.inj (h0.symm.trans he)
        exact .inr ⟨r?, c, d, none, rfl, rfl, fun _ => rfl,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp h0).1⟩
      · exact .inl ((List.getElem?_set_ne hne).trans he)

private theorem factStep_notes_cases (s : ACTState n) (ev : ACTActivation n) :
    let s' := factStep maxCredit ctxBound s ev
    s'.notes = s.notes ∨
      (∃ sid r nid ctx d cl old idx, s.spendReqs[sid]? = some ⟨.pending nid ctx d, cl⟩ ∧
        findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx = some (old, idx) ∧
        s'.notes = s.notes.set idx
          ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r, ctx, false⟩) ∨
      (∃ rid ctx amt cl, s.issueReqs[rid]? = some ⟨.decided true ctx amt, cl⟩ ∧
        s'.notes = ⟨2 * rid, actOwnerOf s.corrupt cl, amt, 0, ctx, true⟩ :: s.notes) ∨
      (∃ sid chg idx, ev = .inr (.deliverSpend sid) ∧
        findUndeliveredACTNoteIdx s.notes (2 * sid + 1) = some (chg, idx) ∧
        s'.notes = s.notes.set idx { chg with delivered := true }) := by
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with hs | ⟨_, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, sid, r, nid, ctx, d, cl, old, idx, _, he, hf, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;> rw [hs] <;> try exact .inl rfl
    exact .inr (.inl ⟨sid, r, nid, ctx, d, cl, old, idx, he, hf, rfl⟩)
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨rid, ctx, amt, cl, _, he, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨sid, _, _, _, _, chg, idx, rfl, _, hf, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ <;>
      rw [hs] <;> try exact .inl rfl
    · exact .inr (.inr (.inl ⟨rid, ctx, amt, cl, he, rfl⟩))
    · exact .inr (.inr (.inr ⟨sid, chg, idx, rfl, hf, rfl⟩))

private theorem factStep_noPending_pred {s : ACTState n} (P : Fin (n + 1) → ℕ → Prop)
    (hno : ∀ e ∈ s.spendReqs, ∀ nid c d, P e.client nid → e.phase ≠ .pending nid c d)
    {ev : ACTActivation n} (hev : ∀ j nid c d, P j nid → ev = .inl (j, .spendReq nid c d) →
      factStep maxCredit ctxBound s ev = s) :
    ∀ e ∈ (factStep maxCredit ctxBound s ev).spendReqs,
      ∀ nid c d, P e.client nid → e.phase ≠ .pending nid c d := by
  have hset {k} {e₁ : ACTSpendEntry n} (h1 : ∀ nid c d, e₁.phase ≠ .pending nid c d)
      e (hm : e ∈ s.spendReqs.set k e₁) nid c d (hp : P e.client nid) :=
    (List.mem_or_eq_of_mem_set hm).elim (fun h => hno e h nid c d hp) fun h => h ▸ h1 nid c d
  rcases ev with ⟨j, x⟩ | q <;> dsimp only [factStep]
  · rcases factOnInput_snd_cases maxCredit ctxBound j x s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, u, _, _, _, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, nid₀, c₀, d₀, rfl, hs⟩ <;>
      try first | exact hs.symm ▸ hno | exact hs.symm ▸ hset (fun _ _ _ hc => by cases hc)
    · rw [hs]
      intro e hm nid c d hp hph
      obtain ⟨e₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rcases e₀ with ⟨⟨v, _, _⟩ | _ | _, _⟩ <;> try cases hph
      by_cases hv : (v == u) = true
      · simp [hv] at hph
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hp hph
        exact hset (fun _ _ _ hc => by cases hc) _ hm₀ nid c d hp hph
    · by_cases hp₀ : P j nid₀
      · exact (show (factOnInput maxCredit ctxBound j (.spendReq nid₀ c₀ d₀) s).2 = s from
          hev j nid₀ c₀ d₀ hp₀ rfl).symm ▸ hno
      · rw [hs]
        exact fun e hm nid c d hp hph => (List.mem_append.mp hm).elim
          (fun h => hno e h nid c d hp hph) fun h => by
            cases List.mem_singleton.mp h
            exact hp₀ ((ACTSpendPhase.pending.inj hph).1 ▸ hp)
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ <;> rw [hs] <;>
      first | exact hno | exact hset (fun _ _ _ hc => by cases hc)

/-- Once issuance entry `reqId` is finalized, every subsequent `fact` trace keeps it unchanged. -/
theorem factRun_finalized_issue_eq (tr : List (ACTActivation n)) {s : ACTState n} {reqId : ℕ}
    {nid? : Option ℕ} {cl : Fin (n + 1)} (h : s.issueReqs[reqId]? = some ⟨.finalized nid?, cl⟩) :
    (factRun maxCredit ctxBound tr s).issueReqs[reqId]? = some ⟨.finalized nid?, cl⟩ :=
  factRun_preserves (fun _ => True) (·.issueReqs[reqId]? = some ⟨.finalized nid?, cl⟩)
    (fun _ ev _ ht => factStep_issue_nonPending maxCredit ctxBound ev ht
      (fun _ _ hc => by cases hc) (fun _ _ _ hc => by cases hc)) (fun _ _ => trivial) h

/-- Once spend entry `sid` is finalized, every subsequent `fact` trace keeps it unchanged. -/
theorem factRun_finalized_spend_eq (tr : List (ACTActivation n)) {s : ACTState n} {sid : ℕ}
    {res? : Option ACTSpendResult} {cl : Fin (n + 1)}
    (h : s.spendReqs[sid]? = some ⟨.finalized res?, cl⟩) :
    (factRun maxCredit ctxBound tr s).spendReqs[sid]? = some ⟨.finalized res?, cl⟩ :=
  factRun_preserves (fun _ => True) (·.spendReqs[sid]? = some ⟨.finalized res?, cl⟩)
    (fun _ ev _ ht => (factStep_spend_nonPending maxCredit ctxBound ev ht
      (fun _ _ _ hc => by cases hc)).elim id fun ⟨_, _, _, _, hc, _⟩ => by cases hc)
    (fun _ _ => trivial) h

end TraceSteps

/-! ### Ledger lookup, sharp conservation, and per-note balance bounds -/

private theorem idx_eq_of_nodup_id {n : ℕ} {notes : List (ACTNote n)}
    (hnd : (notes.map ACTNote.id).Nodup) {i j : ℕ} {a b : ACTNote n}
    (hi : notes[i]? = some a) (hj : notes[j]? = some b) (hid : a.id = b.id) : i = j := by
  obtain ⟨hilt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hnd).mp (show (notes.map ACTNote.id)[i]'(by simpa using hilt) =
    (notes.map ACTNote.id)[j]'(by simpa using hjlt) by simp [hid])

private theorem find_zipIdx_note_eq {n : ℕ} {notes : List (ACTNote n)}
    (hnd : (notes.map ACTNote.id).Nodup) (p : ACTNote n → Bool) {idx : ℕ} {note : ACTNote n}
    (hget : notes[idx]? = some note) (hp : p note = true) (hid : ∀ x, p x = true → x.id = note.id) :
    notes.zipIdx.find? (fun x => p x.1) = some (note, idx) := by
  obtain ⟨a, _, hf, -, hk, hpa⟩ := Cslib.List.exists_find?_zipIdx_of_any notes p
    (List.any_eq_true.mpr ⟨note, List.mem_of_getElem? hget, hp⟩)
  cases idx_eq_of_nodup_id hnd hk hget (hid a hpa)
  exact Option.some.inj (hk.symm.trans hget) ▸ hf

private theorem actOwnerOf_eq_some_iff {n : ℕ} {C : Finset (Fin (n + 1))} {j i : Fin (n + 1)} :
    actOwnerOf C j = some i ↔ j ∉ C ∧ j = i := by by_cases hj : j ∈ C <;> simp [actOwnerOf, hj]

private theorem noteOf_eq_none_of_mem {n : ℕ} {s : ACTState n}
    (hnd : (s.notes.map ACTNote.id).Nodup) {note : ACTNote n} (hmem : note ∈ s.notes)
    {j : Fin (n + 1)} {ctx : List Bool}
    (hbad : ¬ (note.delivered = true ∧ note.owner = actOwnerOf s.corrupt j ∧ note.ctx = ctx)) :
    s.noteOf j note.id ctx = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hno => by
    obtain ⟨hm', hd', hid', ho', hc'⟩ := (s.noteOf_eq_some_iff hnd).mp hno
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hm'
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hmem
    cases idx_eq_of_nodup_id hnd (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb) hid'
    exact hbad ⟨hd', ho', hc'⟩

/-- Exact conservation, aggregate bound, and sharp per-note balance bounds after any `fact` trace
from an invariant state (attained in `factRun_max_note_balance_tight`). -/
theorem ACTState.Inv.factRun_balance_bounds {n : ℕ} {maxCredit : ℕ → ℕ} (ctxBound : ℕ → ℕ)
    {s : ACTState n} (h : s.Inv maxCredit) (tr : List (ACTActivation n)) :
    let s' := Cslib.Crypto.Protocols.UC.factRun maxCredit ctxBound tr s
    s'.totalSpent + s'.totalOutstanding = s'.totalGranted ∧
      s'.totalOutstanding ≤ s'.notes.length * (2 * (maxCredit s.secParam - 1)) ∧
      ∀ note ∈ s'.notes, note.balance ≤ 2 * (maxCredit s.secParam - 1) ∧
        s'.totalSpent + note.balance ≤ s'.totalGranted := by
  intro s'
  have h' : s'.Inv maxCredit := h.factRun ctxBound tr
  obtain ⟨hsec, -, -, -⟩ := factRun_params_and_mono maxCredit ctxBound tr s
  have hper : ∀ nt ∈ s'.notes, nt.balance ≤ 2 * (maxCredit s.secParam - 1) := fun nt hm => by
    obtain ⟨hc, hr⟩ := h'.bounded nt hm
    rw [show s'.secParam = s.secParam from hsec] at hc hr
    dsimp only [ACTNote.balance]
    omega
  refine ⟨h'.conserves, List.sum_map_le_length_mul hper, fun nt hm => ⟨hper nt hm, ?_⟩⟩
  have hle : nt.balance ≤ s'.totalOutstanding := List.single_le_sum_map (fun _ _ => by omega) hm
  exact (Nat.add_le_add_left hle _).trans_eq h'.conserves

/-! ### Double-spend and replay prevention -/

/-- Handle `noteId` is permanently burned: originating slot closed, absent, and no pending spend. -/
structure ACTState.NoteBurned {n : ℕ} (s : ACTState n) (noteId : ℕ) : Prop where
  /-- If `noteId = 2 * r`, issuance entry `r` is finalized. -/
  issued : ∀ r, noteId = 2 * r → ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?
  /-- If `noteId = 2 * k + 1`, spend entry `k` exists and is not `.pending`. -/
  change : ∀ k, noteId = 2 * k + 1 →
    ∃ e, s.spendReqs[k]? = some e ∧ ∀ nid c d, e.phase ≠ .pending nid c d
  /-- No live or undelivered note carries handle `noteId`. -/
  absent : noteId ∉ s.notes.map ACTNote.id
  /-- No `.pending` spend entry targets `noteId`. -/
  noPending : ∀ e ∈ s.spendReqs, ∀ ctx debit, e.phase ≠ .pending noteId ctx debit

/-- Whether spend handle `sid` is issuer-accepted (`.decided (some _)` or `.finalized (some _)`). -/
@[expose] def ACTState.SpendAccepted {n : ℕ} (s : ACTState n) (sid : ℕ) : Prop :=
  match s.spendReqs[sid]? with
  | some { phase := .decided (some _) _ _, .. }
  | some { phase := .finalized (some _), .. } => True
  | _ => False

/-- Submitting `spendReq` for any handle absent from `s.notes` returns `(none, s)`. -/
theorem factOnInput_spendReq_eq_none_of_not_mem {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {s : ACTState n} {noteId : ℕ} (h : noteId ∉ s.notes.map ACTNote.id)
    (j : Fin (n + 1)) (ctx : List Bool) (debit : ℕ) :
    factOnInput maxCredit ctxBound j (.spendReq noteId ctx debit) s = (none, s) := by
  have hno : s.noteOf j noteId ctx = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hm => by
    obtain ⟨⟨_, _⟩, hf, -⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨hget, -, hid, -, -⟩ := findACTNoteIdx_eq_some_spec hf
    exact h (hid ▸ List.mem_map_of_mem (List.mem_of_getElem? hget))
  by_cases hj : j = 0 <;> simp [factOnInput, hj, hno]

/-- Once permanently burned, a note handle stays burned across every subsequent `fact` trace. -/
theorem ACTState.NoteBurned.factRun {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {s : ACTState n} {noteId : ℕ} (hb : s.NoteBurned noteId) (tr : List (ACTActivation n)) :
    (Cslib.Crypto.Protocols.UC.factRun maxCredit ctxBound tr s).NoteBurned noteId := by
  refine factRun_preserves (fun _ => True) (·.NoteBurned noteId) (fun t ev _ ht =>
    ⟨fun r hr => ?_, fun k hk => ?_, ?_, fun e hm c d =>
      factStep_noPending_pred maxCredit ctxBound (fun _ nid => nid = noteId)
        (fun e' hm' _ c' d' hEq => hEq ▸ ht.noPending e' hm' c' d')
        (fun j _ c' d' hEq hev => hev ▸ hEq ▸ congrArg Prod.snd
          (factOnInput_spendReq_eq_none_of_not_mem maxCredit ctxBound ht.absent j c' d'))
        e hm noteId c d rfl⟩) (fun _ _ => trivial) hb
  · obtain ⟨⟨_, cl⟩, nid?, he, rfl⟩ := ht.issued r hr
    exact ⟨⟨.finalized nid?, cl⟩, nid?, factRun_finalized_issue_eq maxCredit ctxBound [ev] he, rfl⟩
  · obtain ⟨e, he, hnp⟩ := ht.change k hk
    exact (factStep_spend_nonPending maxCredit ctxBound ev he hnp).elim (fun h' => ⟨e, h', hnp⟩)
      fun ⟨_, _, _, _, _, _, _, h'⟩ => ⟨_, h', fun _ _ _ hc => by cases hc⟩
  · rcases factStep_notes_cases maxCredit ctxBound t ev with
      hn | ⟨sid, _, nid, c, d, _, _, _, he, _, hn⟩ | ⟨rid, _, _, _, he, hn⟩ | ⟨_, _, _, _, hf, hn⟩
    · exact hn ▸ ht.absent
    · rw [hn, List.map_set]
      exact fun hm => (List.mem_or_eq_of_mem_set hm).elim ht.absent fun heq =>
        let ⟨_, hke, hnp⟩ := ht.change sid heq
        hnp nid c d (congrArg ACTSpendEntry.phase (Option.some.inj (hke.symm.trans he)))
    · rw [hn, List.map_cons]
      exact fun hm => (List.mem_cons.mp hm).elim (fun heq => by
        obtain ⟨_, _, hre, hph⟩ := ht.issued rid heq
        cases (congrArg ACTIssueEntry.phase (Option.some.inj (he.symm.trans hre))).trans hph)
        ht.absent
    · simpa only [hn, ACTNote.map_id_set_delivered (findUndeliveredACTNoteIdx_eq_some_spec hf).1]
        using ht.absent

/-- Accepting pending spend `sid` on `noteId` sets `sid` to `.decided (some r)`, updates totals,
inserts undelivered change note `2 * sid + 1`, keeps unrelated spends and other notes intact, and
across every later trace `tr` keeps `noteId` burned (blocking replays) and every competing
`.pending` spend `sid' ≠ sid` at `.finalized none` (no-op retries; `.spendResult none` poll). -/
theorem ACTState.Inv.spendRefund_accept_burns_and_rejects {n : ℕ} {maxCredit : ℕ → ℕ}
    (ctxBound : ℕ → ℕ) {s : ACTState n} (h : s.Inv maxCredit)
    {sid noteId debit r idx : ℕ} {ctx : List Bool} {client : Fin (n + 1)} {old : ACTNote n}
    (hreq : s.spendReqs[sid]? = some ⟨.pending noteId ctx debit, client⟩)
    (hfind : findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx = some (old, idx))
    (hcan : old.canSpend (maxCredit s.secParam) debit = true) (hr : r < maxCredit s.secParam) :
    let s' := (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2
    s'.spendReqs[sid]? = some ⟨.decided (some r) ctx debit, client⟩ ∧
      s'.totalGranted = s.totalGranted + r ∧ s'.totalSpent = s.totalSpent + debit ∧
      (⟨2 * sid + 1, actOwnerOf s.corrupt client, old.balance - debit, r, ctx, false⟩ :
        ACTNote n) ∈ s'.notes ∧ (∀ sid' e, sid' ≠ sid → s.spendReqs[sid']? = some e →
        (∀ c d, e.phase ≠ .pending noteId c d) → s'.spendReqs[sid']? = some e) ∧
      (∀ nt ∈ s.notes, nt.id ≠ noteId → nt ∈ s'.notes) ∧ ∀ tr : List (ACTActivation n),
        let s'' := Cslib.Crypto.Protocols.UC.factRun maxCredit ctxBound tr s'
        s''.NoteBurned noteId ∧
          (∀ j c d, factOnInput maxCredit ctxBound j (.spendReq noteId c d) s'' = (none, s'')) ∧
          ∀ sid' ctx' d' cl', sid' ≠ sid →
            s.spendReqs[sid']? = some ⟨.pending noteId ctx' d', cl'⟩ →
            s''.spendReqs[sid']? = some ⟨.finalized none, cl'⟩ ∧
              (∀ r?, factOnInput maxCredit ctxBound 0 (.spendRefund sid' r?) s'' = (none, s'')) ∧
              factOnBackdoor maxCredit (.deliverSpend sid') s'' = (.ack, s'') ∧
              (cl' ≠ 0 → factOnInput maxCredit ctxBound cl' (.pollSpend sid') s'' =
                (some (.spendResult none), s'')) := by
  obtain ⟨hget, -, hid, -, -⟩ := findACTNoteIdx_eq_some_spec hfind
  obtain ⟨habs, -, hnoPend, -⟩ :=
    h.spendRefund_consumes_note (ctxBound := ctxBound) hreq hfind hcan hr
  have hmemId := hid ▸ List.mem_map_of_mem (f := ACTNote.id) (List.mem_of_getElem? hget)
  have hsEq : (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2 =
      { s with
        totalGranted := s.totalGranted + r, totalSpent := s.totalSpent + debit
        spendReqs := resolveConflictingSpends
          (s.spendReqs.set sid ⟨.decided (some r) ctx debit, client⟩) noteId
        notes := s.notes.set idx
          ⟨2 * sid + 1, actOwnerOf s.corrupt client, old.balance - debit, r, ctx, false⟩ } := by
    simp [factOnInput, ACTState.acceptSpend, hreq, hfind, hcan, hr]
  have hb : (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2.NoteBurned noteId :=
    ⟨fun k hk => by simpa only [hsEq] using h.issuedFinalized k (hk ▸ hmemId),
      fun k hk => let ⟨e, he, hnp⟩ := h.changeNotPending k (hk ▸ hmemId)
        ⟨e, hsEq ▸ notPending_resolveConflictingSpends _ noteId k
          (getElem?_set_of_ne_val hreq he fun hc => hnp noteId ctx debit (hc ▸ rfl)) hnp, hnp⟩,
      habs, hnoPend⟩
  dsimp only
  refine ⟨?_, by rw [hsEq], by rw [hsEq],
    by simpa only [hsEq] using
      List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1),
    fun sid' e hne ho hnp => ?_,
    fun nt hnt hne => by simpa only [hsEq] using mem_set_of_ne hget hnt fun hEq => hne (hEq ▸ hid),
    fun tr => ?_⟩
  · simpa only [hsEq] using notPending_resolveConflictingSpends _ noteId sid
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1) fun _ _ _ hc => by cases hc
  · rw [hsEq, resolveConflictingSpends, List.getElem?_map, List.getElem?_set_ne hne.symm, ho,
      Option.map_some]
    rcases e with ⟨⟨u, c, d⟩ | _ | _, _⟩ <;> try rfl
    simp only [beq_false_of_ne fun (heq : u = noteId) => hnp c d (heq ▸ rfl),
      Bool.false_eq_true, ↓reduceIte]
  · set s'' := Cslib.Crypto.Protocols.UC.factRun maxCredit ctxBound tr
      (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2
    have hb'' : s''.NoteBurned noteId := hb.factRun maxCredit ctxBound tr
    refine ⟨hb'', factOnInput_spendReq_eq_none_of_not_mem maxCredit ctxBound hb''.absent,
      fun sid' _ _ cl' hne ho => ?_⟩
    have hfin : s''.spendReqs[sid']? = some ⟨.finalized none, cl'⟩ :=
      factRun_finalized_spend_eq maxCredit ctxBound tr (by
        rw [hsEq, resolveConflictingSpends, List.getElem?_map, List.getElem?_set_ne hne.symm, ho]
        simp)
    exact ⟨hfin, fun r? => by cases r? <;> simp [factOnInput, hfin],
      by simp [factOnBackdoor, hfin], fun hcl => by simp [factOnInput, hcl, hfin]⟩

private abbrev spendRejected {n : ℕ} (s : ACTState n) (sid : ℕ) : Prop :=
  ∃ e, s.spendReqs[sid]? = some e ∧
    ((∃ c d, e.phase = .decided none c d) ∨ e.phase = .finalized none)

section Isolation
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)

/-- A spend in `.decided none` or `.finalized none` is never accepted along any later trace. -/
theorem factRun_rejected_spend_not_accepted (tr : List (ACTActivation n)) {s : ACTState n} {sid : ℕ}
    (hrej : ∃ e, s.spendReqs[sid]? = some e ∧
      ((∃ c d, e.phase = .decided none c d) ∨ e.phase = .finalized none)) :
    ¬ (factRun maxCredit ctxBound tr s).SpendAccepted sid := by
  obtain ⟨⟨ph, cl⟩, he, hp⟩ := factRun_preserves (maxCredit := maxCredit) (ctxBound := ctxBound)
    (fun _ => True) (spendRejected · sid) (fun _ ev _ ⟨e, he, hp⟩ => by
      have hnp : ∀ nid c d, e.phase ≠ .pending nid c d := by
        rcases hp with ⟨_, _, hph⟩ | hph <;> simp [hph]
      rcases factStep_spend_nonPending maxCredit ctxBound ev he hnp with
        h' | ⟨_, _, _, _, hdec, _, hrn, h'⟩
      · exact ⟨e, h', hp⟩
      · rcases hp with ⟨_, _, hph⟩ | hph
        · exact ⟨_, h', .inr (congrArg _ (hrn (ACTSpendPhase.decided.inj (hdec.symm.trans hph)).1))⟩
        · cases hdec.symm.trans hph) (fun _ _ => trivial) hrej (tr := tr)
  rcases hp with ⟨_, _, rfl⟩ | rfl <;> simp [ACTState.SpendAccepted, he]

private theorem factStep_pending_cases {s : ACTState n} (hInv : s.Inv maxCredit)
    {sid noteId d : ℕ} {ctx : List Bool} {cl : Fin (n + 1)} (ev : ACTActivation n)
    (hreq : s.spendReqs[sid]? = some ⟨.pending noteId ctx d, cl⟩) :
    let s' := factStep maxCredit ctxBound s ev
    s'.spendReqs[sid]? = some ⟨.pending noteId ctx d, cl⟩ ∨ spendRejected s' sid ∨
      (s'.NoteBurned noteId ∧ ∀ sid' c' d' cl', sid' ≠ sid →
        s.spendReqs[sid']? = some ⟨.pending noteId c' d', cl'⟩ → spendRejected s' sid') := by
  have hsetRej {k} {e₀ e₁ : ACTSpendEntry n} (he : s.spendReqs[k]? = some e₀)
      (hp : (∃ c' d', e₁.phase = .decided none c' d') ∨ e₁.phase = .finalized none) :
      (s.spendReqs.set k e₁)[sid]? = some ⟨.pending noteId ctx d, cl⟩ ∨
        spendRejected { s with spendReqs := s.spendReqs.set k e₁ } sid := (eq_or_ne k sid).elim
      (fun h => .inr ⟨e₁, h ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1, hp⟩)
      (fun h => .inl ((List.getElem?_set_ne h).trans hreq))
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · rcases factOnInput_snd_cases maxCredit ctxBound i x s with hs | ⟨_, _, _, _, _, _, _, _, hs⟩ |
      ⟨rfl, k, _, nid, _, _, _, _, _, rfl, he, hf, hcan, hr, _⟩ |
      ⟨_, _, _, c, d', _, _, he, hs⟩ | ⟨_, _, _, _, _, _, _, _, he, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ <;> try exact .inl (by simpa only [hs] using hreq)
    · obtain ⟨-, -, -, -, hkeep, -, hpost⟩ :=
        hInv.spendRefund_accept_burns_and_rejects ctxBound he hf hcan hr
      obtain ⟨hb, -, hlos⟩ := hpost []
      rcases eq_or_ne k sid with rfl | hne
      · cases Option.some.inj (hreq.symm.trans he)
        exact .inr (.inr ⟨hb, fun s' c' d' cl' hn ho => ⟨_, (hlos s' c' d' cl' hn ho).1, .inr rfl⟩⟩)
      · rcases eq_or_ne noteId nid with rfl | hnid
        · exact .inr (.inl ⟨_, (hlos sid ctx d cl hne.symm hreq).1, .inr rfl⟩)
        · exact .inl (hkeep sid _ hne.symm hreq fun _ _ hc => hnid (ACTSpendPhase.pending.inj hc).1)
    · exact hs ▸ (hsetRej he (.inl ⟨c, d', rfl⟩)).imp_right Or.inl
    · exact hs ▸ (hsetRej he (.inr rfl)).imp_right Or.inl
    · exact .inl (by simpa only [hs] using getElem?_append_of_eq_some hreq)
  · rcases factOnBackdoor_snd_cases maxCredit q s with
      hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, _, _, _, _, he, _, hs⟩ | ⟨_, _, _, _, _, _, he, hs⟩ <;> rw [hs] <;>
      first | exact .inl hreq | exact .inl (getElem?_set_of_ne_val he hreq fun hc => by cases hc)

/-- Concurrent, staggered, sequential, and multi-client double-spend exclusion: if `sid₁` is pending
on `noteId` in `s`, `sid₂` is pending on `noteId` after `tr₁` (`tr₁ = []` for concurrent spends),
and both are accepted after `tr₁ ++ tr₂`, then `sid₁ = sid₂`. -/
theorem factRun_accepted_spends_eq {s : ACTState n} (h : s.Inv maxCredit)
    (tr₁ tr₂ : List (ACTActivation n)) {noteId sid₁ sid₂ d₁ d₂ : ℕ} {ctx₁ ctx₂ : List Bool}
    {cl₁ cl₂ : Fin (n + 1)} (h₁ : s.spendReqs[sid₁]? = some ⟨.pending noteId ctx₁ d₁, cl₁⟩)
    (h₂ : (factRun maxCredit ctxBound tr₁ s).spendReqs[sid₂]? =
      some ⟨.pending noteId ctx₂ d₂, cl₂⟩)
    (ha₁ : (factRun maxCredit ctxBound (tr₁ ++ tr₂) s).SpendAccepted sid₁)
    (ha₂ : (factRun maxCredit ctxBound (tr₁ ++ tr₂) s).SpendAccepted sid₂) : sid₁ = sid₂ := by
  by_contra hne
  induction tr₁ generalizing s with
  | cons ev rest ih =>
    rcases factStep_pending_cases maxCredit ctxBound h ev h₁ with hp | hrej | ⟨hb, -⟩
    · exact ih (h.factRun ctxBound [ev]) hp h₂ ha₁ ha₂
    · exact factRun_rejected_spend_not_accepted maxCredit ctxBound (rest ++ tr₂) hrej ha₁
    · exact (hb.factRun maxCredit ctxBound rest).noPending _ (List.mem_of_getElem? h₂) ctx₂ d₂ rfl
  | nil => induction tr₂ generalizing s with
    | nil => simp [ACTState.SpendAccepted, factRun, h₁] at ha₁
    | cons ev rest ih =>
      rcases factStep_pending_cases maxCredit ctxBound h ev h₁ with hp₁ | hr₁ | ⟨-, hlos₁⟩
      · rcases factStep_pending_cases maxCredit ctxBound h ev h₂ with hp₂ | hr₂ | ⟨-, hlos₂⟩
        · exact ih (h.factRun ctxBound [ev]) hp₁ hp₂ ha₁ ha₂
        · exact factRun_rejected_spend_not_accepted maxCredit ctxBound rest hr₂ ha₂
        · exact factRun_rejected_spend_not_accepted maxCredit ctxBound rest
            (hlos₂ sid₁ ctx₁ d₁ cl₁ hne h₁) ha₁
      · exact factRun_rejected_spend_not_accepted maxCredit ctxBound rest hr₁ ha₁
      · exact factRun_rejected_spend_not_accepted maxCredit ctxBound rest
          (hlos₁ sid₂ ctx₂ d₂ cl₂ (Ne.symm hne) h₂) ha₂

/-! ### Exact rejection boundaries and honest note-ownership isolation -/

/-- Exact rejection equivalence for `issueReq`, leaving the entire state `s` unchanged. -/
theorem factOnInput_issueReq_reject_iff (i : Fin (n + 1)) (ctx : List Bool) (amt : ℕ)
    (s : ACTState n) :
    factOnInput maxCredit ctxBound i (.issueReq ctx amt) s = (none, s) ↔
      i = 0 ∨ ctxBound s.secParam < ctx.length ∨ amt = 0 ∨ maxCredit s.secParam ≤ amt := by
  by_cases hi : i = 0
  · simp [factOnInput, hi]
  · simp only [factOnInput, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, false_or]
    split_ifs
    · exact ⟨(fun h => by cases h), fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Exact rejection equivalence for `spendReq` on a note in `s.notes` (under unique handles),
covering `j = 0`, overlong/wrong `ctx`, undelivered, wrong owner, overdraft, and `(V4)` bounds. -/
theorem factOnInput_spendReq_reject_iff_of_mem {s : ACTState n}
    (hnd : (s.notes.map ACTNote.id).Nodup) {note : ACTNote n} (hmem : note ∈ s.notes)
    (j : Fin (n + 1)) (ctx : List Bool) (debit : ℕ) :
    factOnInput maxCredit ctxBound j (.spendReq note.id ctx debit) s = (none, s) ↔
      j = 0 ∨ ctxBound s.secParam < ctx.length ∨ note.delivered = false ∨
        actOwnerOf s.corrupt j ≠ note.owner ∨ ctx ≠ note.ctx ∨
        maxCredit s.secParam ≤ debit ∨ maxCredit s.secParam ≤ note.credit ∨
        maxCredit s.secParam ≤ note.refund ∨ note.balance < debit ∨
        maxCredit s.secParam ≤ note.balance - debit := by
  by_cases hj : j = 0
  · simp [factOnInput, hj]
  by_cases hctx : ctx.length ≤ ctxBound s.secParam
  · simp only [factOnInput, hj, hctx, decide_true, ↓reduceIte, Nat.not_lt_of_ge hctx, false_or]
    by_cases hm : note.delivered = true ∧ note.owner = actOwnerOf s.corrupt j ∧ note.ctx = ctx
    · obtain ⟨hdel, hown, hceq⟩ := hm
      simp only [(s.noteOf_eq_some_iff hnd).mpr ⟨hmem, hdel, rfl, hown, hceq⟩, ACTNote.canSpend,
        decide_eq_true_eq, hdel, Bool.true_eq_false, hown, ne_eq, not_true_eq_false, hceq, false_or]
      split_ifs
      · exact ⟨(fun h => by cases h), fun _ => by omega⟩
      · exact ⟨fun _ => by omega, fun _ => rfl⟩
    · simp only [noteOf_eq_none_of_mem hnd hmem hm, true_iff]
      cases hd : note.delivered
      · exact .inl rfl
      · exact (eq_or_ne (actOwnerOf s.corrupt j) note.owner).elim
          (fun o => .inr (.inr (.inl fun c => hm ⟨hd, o.symm, c.symm⟩))) fun o => .inr (.inl o)
  · simp [factOnInput, hj, hctx, Nat.lt_of_not_ge hctx]

/-- Multi-step honest note-ownership isolation: if `i ∉ s.corrupt` holds live `note` with no pending
or trace-submitted `spendReq` from `i` on `noteId`, `note` stays verbatim in `notes`, retrievable by
`i`, and unspendable by every `j ≠ i` (even for `0 ∈ C`). Sharp in `i ∉ s.corrupt`. -/
theorem factRun_honest_note_isolated {s : ACTState n} (hInv : s.Inv maxCredit)
    {i : Fin (n + 1)} (hi : i ∉ s.corrupt) {noteId : ℕ} {ctx : List Bool} {note : ACTNote n}
    (hnote : s.noteOf i noteId ctx = some note)
    (hnoPend : ∀ e ∈ s.spendReqs, e.client = i → ∀ c d, e.phase ≠ .pending noteId c d)
    (tr : List (ACTActivation n)) (htr : ∀ c d, .inl (i, .spendReq noteId c d) ∉ tr) :
    let s' := factRun maxCredit ctxBound tr s
    note ∈ s'.notes ∧ s'.noteOf i noteId ctx = some note ∧
      (∀ e ∈ s'.spendReqs, e.client = i → ∀ c d, e.phase ≠ .pending noteId c d) ∧
      (∀ j, j ≠ i → ∀ c d, s'.noteOf j noteId c = none ∧
        factOnInput maxCredit ctxBound j (.spendReq noteId c d) s' = (none, s')) := by
  obtain ⟨hmem₀, hdel, hid, hown₀, hctx⟩ := (s.noteOf_eq_some_iff hInv.nodupIds).mp hnote
  have hown : note.owner = some i := by simpa [actOwnerOf, hi] using hown₀
  obtain ⟨hmem', hno'⟩ := factRun_preserves (maxCredit := maxCredit) (ctxBound := ctxBound)
    (fun ev => ∀ c d, ev ≠ .inl (i, .spendReq noteId c d)) (fun t => note ∈ t.notes ∧
      ∀ e ∈ t.spendReqs, e.client = i → ∀ c d, e.phase ≠ .pending noteId c d)
    (fun t ev hev ⟨htMem, htNo⟩ => by
      refine ⟨?_, fun e hm hcl c d => factStep_noPending_pred maxCredit ctxBound
        (fun cl nid => cl = i ∧ nid = noteId)
        (fun e' hm' _ c' d' ⟨hc', hn'⟩ => hn' ▸ htNo e' hm' hc' c' d')
        (fun _ _ c' d' ⟨hc', hn'⟩ hEq => (hev c' d' (hc' ▸ hn' ▸ hEq)).elim)
        e hm noteId c d ⟨hcl, rfl⟩⟩
      rcases factStep_notes_cases maxCredit ctxBound t ev with
        hn | ⟨_, _, _, c, d, _, _, _, he, hf, hn⟩ | ⟨_, _, _, _, _, hn⟩ | ⟨_, _, _, _, hf, hn⟩
      · rwa [hn]
      · obtain ⟨hget, -, holdId, holdOwn, -⟩ := findACTNoteIdx_eq_some_spec hf
        exact hn ▸ mem_set_of_ne hget htMem fun hEq => htNo _ (List.mem_of_getElem? he)
          (actOwnerOf_eq_some_iff.mp (holdOwn.symm.trans (hEq ▸ hown))).2 c d
          (by rw [← holdId, ← hEq, hid])
      · exact hn ▸ .tail _ htMem
      · obtain ⟨hget, hd, -⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
        exact hn ▸ mem_set_of_ne hget htMem fun h => Bool.noConfusion (hdel.symm.trans (h ▸ hd)))
    (fun _ hm c d heq => htr c d (heq ▸ hm)) ⟨hmem₀, hnoPend⟩ (tr := tr)
  have hnd' := (hInv.factRun ctxBound tr).nodupIds
  obtain ⟨-, hcor, -, -⟩ := factRun_params_and_mono maxCredit ctxBound tr s
  refine ⟨hmem', (ACTState.noteOf_eq_some_iff hnd').mpr
      ⟨hmem', hdel, hid, hown₀.trans (by rw [hcor]), hctx⟩, hno', fun j hji c d => ?_⟩
  have hne : actOwnerOf (factRun maxCredit ctxBound tr s).corrupt j ≠ note.owner := fun h =>
    hji (actOwnerOf_eq_some_iff.mp (h.trans hown)).2
  exact ⟨hid ▸ noteOf_eq_none_of_mem hnd' hmem' fun ⟨_, ho, _⟩ => hne ho.symm,
    hid ▸ (factOnInput_spendReq_reject_iff_of_mem maxCredit ctxBound hnd' hmem' j c d).mpr
      (.inr (.inr (.inr (.inl hne))))⟩

end Isolation

/-! ### UC `execMachine` lifts -/

/-- Environment-query guard forbidding party `i` from issuing `spendReq` on `noteId`. -/
@[expose] def ACTNoClientSpendOnQuery {n : ℕ} {AdvQ : Type} (i : Fin (n + 1)) (noteId : ℕ) :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop
  | .inl (j, .spendReq nid _ _) => ¬ (j = i ∧ nid = noteId)
  | _ => True

section ExecMachine
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
  (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
  (κ : ℕ) (C : Finset (Fin (n + 1)))

/-- Every `fact` state in the support of a query-guarded `execMachine` run arises from a finite
`factRun` trace whose party-port steps target `i ∈ C` or satisfy `Q`. -/
theorem exists_factRun_of_mem_support_execMachine {α : Type}
    (Q : (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop)
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    {st₀ st₁ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    ∃ tr : List (ACTActivation n), st₁.2 = factRun maxCredit ctxBound tr st₀.2 ∧
      ∀ i x, .inl (i, x) ∈ tr → i ∈ C ∨ Q (.inl (i, x)) := by
  let P (s : ACTState n) : Prop := ∃ tr, s = factRun maxCredit ctxBound tr st₀.2 ∧
    ∀ i x, .inl (i, x) ∈ tr → i ∈ C ∨ Q (.inl (i, x))
  have hsnoc {s} (ev : ACTActivation n) (hev : ∀ i x, ev = .inl (i, x) → i ∈ C ∨ Q (.inl (i, x))) :
      P s → P (factStep maxCredit ctxBound s ev) := fun ⟨tr, hs, htr⟩ =>
    ⟨tr ++ [ev], hs ▸ (factRun_append maxCredit ctxBound tr [ev] st₀.2).symm, fun i x hm =>
      (List.mem_append.mp hm).elim (htr i x) fun h => hev i x (List.mem_singleton.mp h).symm⟩
  refine execMachine_ideal_invariant_of_mem_support_runFrom (fact n maxCredit ctxBound) A κ C Q P
    (fun i x _ hq _ hs _ hr => (PMF.mem_support_pure_iff _ _).mp hr ▸
      hsnoc (.inl (i, x)) (fun _ _ h => Or.inr (Sum.inl.inj h ▸ hq)) hs)
    (fun i x _ hi hs _ hr => (PMF.mem_support_pure_iff _ _).mp hr ▸
      hsnoc (.inl (i, x)) (fun _ _ h => Or.inl ((Prod.mk.inj (Sum.inl.inj h)).1 ▸ hi)) hs)
    (fun bq _ hs _ hr => (PMF.mem_support_pure_iff _ _).mp hr ▸
      hsnoc (.inr bq) (fun _ _ h => by cases h) hs) prog hprog ⟨[], rfl, fun _ _ h => by cases h⟩ hx

/-- UC `execMachine` lift of `factRun_accepted_spends_eq` across two arbitrary phases and any
adversary `A` and corruption set `C` (including `0 ∈ C`). -/
theorem execMachine_fact_accepted_spends_eq {α β : Type}
    (prog₁ : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (prog₂ : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) β)
    {st₀ st₁ st₂ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    {a : α} {b : β} {noteId sid₁ sid₂ d₁ d₂ : ℕ} {ctx₁ ctx₂ : List Bool} {cl₁ cl₂ : Fin (n + 1)}
    (hInv : st₀.2.Inv maxCredit) (hrun₁ : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog₁ st₀)).support)
    (hrun₂ : (b, st₂) ∈ (Machine.closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog₂ st₁)).support)
    (h₁ : st₀.2.spendReqs[sid₁]? = some ⟨.pending noteId ctx₁ d₁, cl₁⟩)
    (h₂ : st₁.2.spendReqs[sid₂]? = some ⟨.pending noteId ctx₂ d₂, cl₂⟩)
    (ha₁ : st₂.2.SpendAccepted sid₁) (ha₂ : st₂.2.SpendAccepted sid₂) : sid₁ = sid₂ := by
  obtain ⟨tr₁, hs₁, -⟩ := exists_factRun_of_mem_support_execMachine maxCredit ctxBound A κ C
    (fun _ => True) prog₁ (.of_forall (fun q => by cases q <;> trivial) prog₁) hrun₁
  obtain ⟨tr₂, hs₂, -⟩ := exists_factRun_of_mem_support_execMachine maxCredit ctxBound A κ C
    (fun _ => True) prog₂ (.of_forall (fun q => by cases q <;> trivial) prog₂) hrun₂
  have hs₁₂ : st₂.2 = factRun maxCredit ctxBound (tr₁ ++ tr₂) st₀.2 :=
    (hs₂.trans (congrArg (factRun maxCredit ctxBound tr₂) hs₁)).trans
      (factRun_append maxCredit ctxBound tr₁ tr₂ st₀.2).symm
  exact factRun_accepted_spends_eq maxCredit ctxBound hInv tr₁ tr₂ h₁ (hs₁ ▸ h₂)
    (hs₁₂ ▸ ha₁) (hs₁₂ ▸ ha₂)

/-- UC `execMachine` lift of `factRun_honest_note_isolated`: against any adversary `A` and any `C`
with `i ∉ C` (including `0 ∈ C`), `i`'s live note stays intact and unspendable by every `j ≠ i`. -/
theorem execMachine_fact_honest_note_isolated {α : Type} {i : Fin (n + 1)} (hi : i ∉ C)
    {noteId : ℕ} {ctx : List Bool} {note : ACTNote n}
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (ACTNoClientSpendOnQuery i noteId)) prog)
    {st₀ st₁ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State} {a : α}
    (hInv : st₀.2.Inv maxCredit) (hcor : st₀.2.corrupt = C)
    (hnote : st₀.2.noteOf i noteId ctx = some note)
    (hnoPend : ∀ e ∈ st₀.2.spendReqs, e.client = i → ∀ c d, e.phase ≠ .pending noteId c d)
    (hrun : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    note ∈ st₁.2.notes ∧ st₁.2.noteOf i noteId ctx = some note ∧
      (∀ j, j ≠ i → ∀ c d, st₁.2.noteOf j noteId c = none ∧
        factOnInput maxCredit ctxBound j (.spendReq noteId c d) st₁.2 = (none, st₁.2)) := by
  obtain ⟨tr, hs, hguard⟩ := exists_factRun_of_mem_support_execMachine maxCredit ctxBound A κ C
    (ACTNoClientSpendOnQuery i noteId) prog hprog hrun
  obtain ⟨hmem, hno, -, hrej⟩ := factRun_honest_note_isolated maxCredit ctxBound hInv
    (hcor.symm ▸ hi) hnote hnoPend tr fun c d hm =>
      (hguard i (.spendReq noteId c d) hm).elim hi fun hq => hq ⟨rfl, rfl⟩
  exact hs ▸ ⟨hmem, hno, hrej⟩

end ExecMachine

/-! ### Cooperative lifecycle correctness and sequential multi-hop spend chains -/

/-- Three-step issuance trace: `issueReq`, `issueDecide reqId accept`, `deliverIssue reqId`. -/
@[expose] def actIssueTrace {n : ℕ} (i : Fin (n + 1)) (reqId : ℕ) (ctx : List Bool) (amt : ℕ)
    (accept : Bool) : List (ACTActivation n) :=
  [.inl (i, .issueReq ctx amt), .inl (0, .issueDecide reqId accept), .inr (.deliverIssue reqId)]

/-- Three-step spend trace: `spendReq`, `spendRefund sid refund?`, `deliverSpend sid`. -/
@[expose] def actSpendTrace {n : ℕ} (i : Fin (n + 1)) (sid noteId : ℕ) (ctx : List Bool)
    (debit : ℕ) (refund? : Option ℕ) : List (ACTActivation n) :=
  [.inl (i, .spendReq noteId ctx debit), .inl (0, .spendRefund sid refund?),
    .inr (.deliverSpend sid)]

/-- One hop of a sequential spend chain: requested `debit` and issuer-granted `refund`. -/
structure ACTSpendHop : Type where
  /-- Credit debited from the current note. -/
  debit : ℕ
  /-- Refund granted by issuer `0` into the replacement change note. -/
  refund : ℕ
  deriving DecidableEq, Repr

/-- Sequential multi-hop spend-chain trace threading each change note `2 * sid + 1` forward. -/
@[expose] def actSpendChainTrace {n : ℕ} (i : Fin (n + 1)) (ctx : List Bool) :
    ℕ → ℕ → List ACTSpendHop → List (ACTActivation n)
  | _, _, [] => []
  | sid, noteId, hop :: rest => actSpendTrace i sid noteId ctx hop.debit (some hop.refund) ++
      actSpendChainTrace i ctx (sid + 1) (2 * sid + 1) rest

/-- Final live note handle produced by `actSpendChainTrace` starting from `(sid, noteId)`. -/
@[expose] def actChainFinalId (sid noteId : ℕ) : List ACTSpendHop → ℕ
  | [] => noteId
  | _ :: rest => 2 * (sid + rest.length) + 1

/-- Separate `(V4)` and balance validity of a spend chain from effective balance `bal`. -/
@[expose] def ACTSpendChainValid (bound : ℕ) : ℕ → List ACTSpendHop → Prop
  | _, [] => True
  | bal, hop :: rest =>
    hop.debit < bound ∧ hop.debit ≤ bal ∧ bal - hop.debit < bound ∧ hop.refund < bound ∧
      ACTSpendChainValid bound (bal - hop.debit + hop.refund) rest

section Lifecycle
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)

/-- Cooperative issuance from any state `s` mints `2 * reqId`, adds `amt` to `totalGranted`, and
exposes `.issueResult (some (2 * reqId))` on `pollIssue`. -/
theorem factRun_actIssueTrace_accept (s : ACTState n) {i : Fin (n + 1)} (hi : i ≠ 0)
    {ctx : List Bool} {amt : ℕ} (hctx : ctx.length ≤ ctxBound s.secParam)
    (hpos : 1 ≤ amt) (hlt : amt < maxCredit s.secParam) :
    let reqId := s.issueReqs.length
    let minted : ACTNote n := ⟨2 * reqId, actOwnerOf s.corrupt i, amt, 0, ctx, true⟩
    let s' := factRun maxCredit ctxBound (actIssueTrace i reqId ctx amt true) s
    (factOnInput maxCredit ctxBound i (.issueReq ctx amt) s).1 = some (.issueId reqId) ∧
      s' = { s with
        totalGranted := s.totalGranted + amt, notes := minted :: s.notes
        issueReqs := s.issueReqs ++ [⟨.finalized (some (2 * reqId)), i⟩] } ∧
      s'.noteOf i (2 * reqId) ctx = some minted ∧
      factOnInput maxCredit ctxBound i (.pollIssue reqId) s' =
        (some (.issueResult (some (2 * reqId))), s') := by
  intro reqId minted s'
  have hs : s' = { s with
      totalGranted := s.totalGranted + amt, notes := minted :: s.notes
      issueReqs := s.issueReqs ++ [⟨.finalized (some (2 * reqId)), i⟩] } := by
    simp [s', reqId, minted, factRun, actIssueTrace, factStep, factOnInput, factOnBackdoor,
      ACTState.settleIssue, hi, hctx, hpos, hlt]
  exact ⟨by simp [factOnInput, hi, hctx, hpos, hlt, reqId], hs,
    by simp [hs, ACTState.noteOf, findACTNoteIdx, minted], by simp [hs, factOnInput, hi, reqId]⟩

/-- Cooperative single spend with refund and delivery burns `noteId`, delivers change note
`2 * sid + 1`, exposes `pollSpend`, updates totals, and preserves `Inv` and all other notes. -/
theorem factRun_actSpendTrace_accept {s : ACTState n} (hInv : s.Inv maxCredit)
    {i : Fin (n + 1)} (hi : i ≠ 0) {noteId debit r : ℕ} {ctx : List Bool} {old : ACTNote n}
    (hctx : ctx.length ≤ ctxBound s.secParam) (hnote : s.noteOf i noteId ctx = some old)
    (hcan : old.canSpend (maxCredit s.secParam) debit = true) (hr : r < maxCredit s.secParam) :
    let sid := s.spendReqs.length
    let nn : ACTNote n := ⟨2 * sid + 1, actOwnerOf s.corrupt i, old.balance - debit, r, ctx, true⟩
    let s' := factRun maxCredit ctxBound (actSpendTrace i sid noteId ctx debit (some r)) s
    s'.Inv maxCredit ∧
      (factOnInput maxCredit ctxBound i (.spendReq noteId ctx debit) s).1 = some (.spendId sid) ∧
      s'.spendReqs[sid]? = some ⟨.finalized (some ⟨2 * sid + 1, r⟩), i⟩ ∧
      factOnInput maxCredit ctxBound i (.pollSpend sid) s' =
        (some (.spendResult (some ⟨2 * sid + 1, r⟩)), s') ∧
      s'.noteOf i (2 * sid + 1) ctx = some nn ∧ s'.NoteBurned noteId ∧
      s'.totalGranted = s.totalGranted + r ∧ s'.totalSpent = s.totalSpent + debit ∧
      s'.spendReqs.length = sid + 1 ∧ (∀ nt ∈ s.notes, nt.id ≠ noteId → nt ∈ s'.notes) := by
  obtain ⟨⟨old', idx⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hnote
  obtain ⟨hgetOld, -, holdId, -, -⟩ := findACTNoteIdx_eq_some_spec hfind
  have hidxLt := (List.getElem?_eq_some_iff.mp hgetOld).1
  set sid := s.spendReqs.length
  let s₁ : ACTState n := { s with spendReqs := s.spendReqs ++ [⟨.pending noteId ctx debit, i⟩] }
  let u : ACTNote n := ⟨2 * sid + 1, actOwnerOf s.corrupt i, old'.balance - debit, r, ctx, false⟩
  have hs₁ : factOnInput maxCredit ctxBound i (.spendReq noteId ctx debit) s =
      (some (.spendId sid), s₁) := by simp [factOnInput, hi, hctx, hnote, hcan, s₁, sid]
  have hInv₁ : s₁.Inv maxCredit := by
    simpa only [hs₁] using hInv.onInput (ctxBound := ctxBound) i (.spendReq noteId ctx debit)
  obtain ⟨hdec₂, -, -, -, -, -, hpost⟩ := hInv₁.spendRefund_accept_burns_and_rejects ctxBound
    (sid := sid) (by simp [s₁, sid]) hfind hcan hr
  set s₂ := (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s₁).2
  let mkS (ph : ACTSpendPhase) (del : Bool) : ACTState n := { s with
    totalGranted := s.totalGranted + r, totalSpent := s.totalSpent + debit
    spendReqs := resolveConflictingSpends s.spendReqs noteId ++ [⟨ph, i⟩]
    notes := s.notes.set idx { u with delivered := del } }
  have hs₂ : s₂ = mkS (.decided (some r) ctx debit) false := by
    simp [s₂, mkS, factOnInput, ACTState.acceptSpend, s₁, sid, hfind, hcan, hr, u,
      resolveConflictingSpends]
  have hfUndel : findUndeliveredACTNoteIdx s₂.notes (2 * sid + 1) = some (u, idx) :=
    find_zipIdx_note_eq (notes := s₂.notes) (hInv₁.onInput 0 _).nodupIds
      (fun x => !x.delivered && x.id == 2 * sid + 1) (by rw [hs₂, List.getElem?_set_self hidxLt])
      (by simp [u]) fun _ hx => beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hx).2
  have hlenR : (resolveConflictingSpends s.spendReqs noteId).length = sid := List.length_map _
  have hrun : factRun maxCredit ctxBound (actSpendTrace i sid noteId ctx debit (some r)) s =
      mkS (.finalized (some ⟨2 * sid + 1, r⟩)) true := by
    simp only [factRun, actSpendTrace, List.foldl_cons, List.foldl_nil, factStep, hs₁]
    change (factOnBackdoor maxCredit (.deliverSpend sid) s₂).2 = _
    simp only [factOnBackdoor, ACTState.settleSpend, hdec₂, hfUndel]
    simp [hs₂, mkS, List.set_set, ← hlenR]
  have hInv₃ := hInv.factRun ctxBound (actSpendTrace i sid noteId ctx debit (some r))
  refine ⟨hInv₃, congrArg Prod.fst hs₁, ?_, ?_, ?_,
    by simpa only [factRun, actSpendTrace, List.foldl_cons, List.foldl_nil, factStep, hs₁] using
      (hpost [.inr (.deliverSpend sid)]).1, ?_⟩ <;> rw [hrun]
  · simp [mkS, ← hlenR]
  · simp [mkS, factOnInput, hi, ← hlenR]
  · rw [hrun] at hInv₃
    exact (ACTState.noteOf_eq_some_iff hInv₃.nodupIds).mpr
      ⟨List.mem_of_getElem? (List.getElem?_set_self hidxLt), rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, by simp [mkS, hlenR],
      fun nt hnt hne => mem_set_of_ne hgetOld hnt fun hEq => hne (hEq ▸ holdId)⟩

/-- Sequential multi-hop spend chain: updates totals by refund/debit sums, exposes each hop's
`pollSpend`, delivers a conserving final note, burns `noteId` if nonempty, keeps other notes. -/
theorem factRun_actSpendChainTrace {s : ACTState n} (hInv : s.Inv maxCredit)
    {i : Fin (n + 1)} (hi : i ≠ 0) {noteId : ℕ} {ctx : List Bool} {note : ACTNote n}
    (hctx : ctx.length ≤ ctxBound s.secParam) (hnote : s.noteOf i noteId ctx = some note)
    (hops : List ACTSpendHop)
    (hvalid : ACTSpendChainValid (maxCredit s.secParam) note.balance hops) :
    let s' := factRun maxCredit ctxBound (actSpendChainTrace i ctx s.spendReqs.length noteId hops) s
    s'.Inv maxCredit ∧ s'.totalGranted = s.totalGranted + (hops.map ACTSpendHop.refund).sum ∧
      s'.totalSpent = s.totalSpent + (hops.map ACTSpendHop.debit).sum ∧
      (∀ (k : ℕ) (hk : k < hops.length),
        factOnInput maxCredit ctxBound i (.pollSpend (s.spendReqs.length + k)) s' =
          (some (.spendResult (some ⟨2 * (s.spendReqs.length + k) + 1, hops[k].refund⟩)), s')) ∧
      (∃ fn, s'.noteOf i (actChainFinalId s.spendReqs.length noteId hops) ctx = some fn ∧
        fn.balance + (hops.map ACTSpendHop.debit).sum =
          note.balance + (hops.map ACTSpendHop.refund).sum) ∧
      (hops ≠ [] → s'.NoteBurned noteId) ∧ (∀ nt ∈ s.notes, nt.id ≠ noteId → nt ∈ s'.notes) := by
  induction hops generalizing s noteId note with
  | nil =>
    exact ⟨hInv, (add_zero _).symm, (add_zero _).symm, (fun _ hk => by cases hk),
      ⟨note, hnote, rfl⟩, fun h => (h rfl).elim, fun _ hm _ => hm⟩
  | cons hop rest ih =>
    obtain ⟨hdLt, hdLe, hchLt, hrLt, hrest⟩ := hvalid
    obtain ⟨hcLt, hrefLt⟩ := hInv.bounded note ((s.noteOf_eq_some_iff hInv.nodupIds).mp hnote).1
    obtain ⟨hInv₁, -, hfin₁, -, hnote₁, hb₁, hgr₁, hsp₁, hlen₁, hkeep₁⟩ :=
      factRun_actSpendTrace_accept maxCredit ctxBound hInv hi (debit := hop.debit) hctx hnote
        (by simp [ACTNote.canSpend, hdLt, hcLt, hrefLt, hdLe, hchLt]) hrLt
    obtain ⟨hsec₁, -, -, -⟩ := factRun_params_and_mono maxCredit ctxBound
      (actSpendTrace i s.spendReqs.length noteId ctx hop.debit (some hop.refund)) s
    set s₁ := factRun maxCredit ctxBound
      (actSpendTrace i s.spendReqs.length noteId ctx hop.debit (some hop.refund)) s with hs₁
    obtain ⟨hInv₂, hgr₂, hsp₂, hpoll₂, ⟨fn, hfn, hfnBal⟩, -, hkeep₂⟩ :=
      ih hInv₁ (hsec₁.symm ▸ hctx) hnote₁ (by simpa only [ACTNote.balance, hsec₁] using hrest)
    have hfid : actChainFinalId s₁.spendReqs.length (2 * s.spendReqs.length + 1) rest =
        actChainFinalId s.spendReqs.length noteId (hop :: rest) := by
      cases rest <;> simp [actChainFinalId, hlen₁, Nat.add_assoc, Nat.add_comm 1]
    simp only [actSpendChainTrace, factRun_append, ← hlen₁]
    rw [← hs₁]
    refine ⟨hInv₂, by simp [hgr₂, hgr₁, add_assoc], by simp [hsp₂, hsp₁, add_assoc], fun k hk => ?_,
      ⟨fn, hfid ▸ hfn, by
        simp only [List.map_cons, List.sum_cons, ACTNote.balance] at hfnBal hdLe ⊢
        omega⟩, fun _ => hb₁.factRun maxCredit ctxBound _, fun nt hnt hne =>
        hkeep₂ nt (hkeep₁ nt hnt hne) fun hEq => by
          obtain ⟨_, he, -⟩ := hInv.changeNotPending s.spendReqs.length
            (hEq ▸ List.mem_map_of_mem hnt)
          simp at he⟩
    cases k with
    | zero => simp [factOnInput, hi, factRun_finalized_spend_eq maxCredit ctxBound _ hfin₁]
    | succ m =>
      simpa only [hlen₁, Nat.add_assoc, Nat.add_comm 1 m, List.getElem_cons_succ] using
        hpoll₂ m (Nat.lt_of_succ_lt_succ hk)

/-- End-to-end cooperative issuance, delivery, and multi-hop spend chain from `fact`'s initial
state (covers all `i ≠ 0`, so any `n ≥ 1`, and `1 ≤ amt < maxCredit κ`, so `2 ≤ maxCredit κ`). -/
theorem factRun_init_issue_and_spend_chain (κ : ℕ) (C : Finset (Fin (n + 1)))
    {i : Fin (n + 1)} (hi : i ≠ 0) {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hpos : 1 ≤ amt) (hlt : amt < maxCredit κ)
    (hops : List ACTSpendHop) (hvalid : ACTSpendChainValid (maxCredit κ) amt hops) :
    let s' := factRun maxCredit ctxBound
      (actIssueTrace i 0 ctx amt true ++ actSpendChainTrace i ctx 0 0 hops)
      { secParam := κ, corrupt := C }
    s'.Inv maxCredit ∧ s'.totalSpent + s'.totalOutstanding = s'.totalGranted ∧
      factOnInput maxCredit ctxBound i (.pollIssue 0) s' = (some (.issueResult (some 0)), s') ∧
      s'.totalGranted = amt + (hops.map ACTSpendHop.refund).sum ∧
      s'.totalSpent = (hops.map ACTSpendHop.debit).sum ∧
      (∀ (k : ℕ) (hk : k < hops.length), factOnInput maxCredit ctxBound i (.pollSpend k) s' =
        (some (.spendResult (some ⟨2 * k + 1, hops[k].refund⟩)), s')) ∧
      (∃ fn, s'.noteOf i (actChainFinalId 0 0 hops) ctx = some fn ∧
        fn.balance + s'.totalSpent = s'.totalGranted) ∧ (hops ≠ [] → s'.NoteBurned 0) := by
  let sIss : ACTState n :=
    { secParam := κ, corrupt := C, totalGranted := amt
      issueReqs := [⟨.finalized (some 0), i⟩], notes := [⟨0, actOwnerOf C i, amt, 0, ctx, true⟩] }
  obtain ⟨-, hsEq, -, -⟩ := factRun_actIssueTrace_accept maxCredit ctxBound
    { secParam := κ, corrupt := C } hi hctx hpos hlt
  have hsIss : factRun maxCredit ctxBound (actIssueTrace i 0 ctx amt true)
      { secParam := κ, corrupt := C } = sIss := by simpa [sIss] using hsEq
  obtain ⟨hInv₂, hgr, hsp, hpoll, ⟨fn, hfn, hfnBal⟩, hburn, -⟩ :=
    factRun_actSpendChainTrace maxCredit ctxBound
      (hsIss ▸ (ACTState.inv_init maxCredit κ C).factRun ctxBound _) hi (noteId := 0)
      (note := ⟨0, actOwnerOf C i, amt, 0, ctx, true⟩) hctx
      (by simp [sIss, ACTState.noteOf, findACTNoteIdx]) hops hvalid
  have hiss' := factRun_finalized_issue_eq maxCredit ctxBound (actSpendChainTrace i ctx 0 0 hops)
    (s := sIss) (reqId := 0) rfl
  simp only [factRun_append, hsIss]
  refine ⟨hInv₂, hInv₂.conserves, by simp [factOnInput, hi, hiss'], hgr, by simpa [sIss] using hsp,
    fun k hk => by simpa [sIss] using hpoll k hk, ⟨fn, hfn, ?_⟩, hburn⟩
  simp only [sIss, ACTNote.balance, List.length_nil] at hgr hsp hfnBal ⊢
  omega

private theorem factRun_init_issue_spend_eq (κ : ℕ) (C : Finset (Fin (n + 1)))
    {i₁ i₂ : Fin (n + 1)} (hi₁ : i₁ ≠ 0) (hi₂ : i₂ ≠ 0) (hown : actOwnerOf C i₁ = actOwnerOf C i₂)
    {ctx : List Bool} {amt debit r : ℕ} (hctx : ctx.length ≤ ctxBound κ) (hpos : 1 ≤ amt)
    (hlt : amt < maxCredit κ) (hdeb : debit ≤ amt) (hr : r < maxCredit κ) :
    factRun maxCredit ctxBound
        (actIssueTrace i₁ 0 ctx amt true ++ actSpendTrace i₂ 0 0 ctx debit (some r))
        { secParam := κ, corrupt := C } =
      { secParam := κ, corrupt := C, totalGranted := amt + r, totalSpent := debit
        issueReqs := [⟨.finalized (some 0), i₁⟩], spendReqs := [⟨.finalized (some ⟨1, r⟩), i₂⟩]
        notes := [⟨1, actOwnerOf C i₂, amt - debit, r, ctx, true⟩] } := by
  simp [factRun, actIssueTrace, actSpendTrace, factStep, factOnInput, factOnBackdoor,
    ACTState.settleIssue, ACTState.acceptSpend, ACTState.settleSpend, ACTState.noteOf,
    findACTNoteIdx, findUndeliveredACTNoteIdx, resolveConflictingSpends, ACTNote.canSpend,
    ACTNote.balance, hi₁, hi₂, hown, hctx, hpos, hlt, hdeb, hr, hdeb.trans_lt hlt,
    Nat.zero_lt_of_lt hlt, show amt - debit < maxCredit κ by omega]

/-- Tightness of `ACTState.Inv.factRun_balance_bounds`: issuing `m = maxCredit κ - 1` and spending
`0` with refund `m` yields balance `2 * m`, where `debit = 0` is rejected by `(V4)`. -/
theorem factRun_max_note_balance_tight (κ : ℕ) (C : Finset (Fin (n + 1))) {i : Fin (n + 1)}
    (hi : i ≠ 0) {ctx : List Bool} (hmax : 2 ≤ maxCredit κ) (hctx : ctx.length ≤ ctxBound κ) :
    let m := maxCredit κ - 1
    let s' := factRun maxCredit ctxBound
      (actIssueTrace i 0 ctx m true ++ actSpendTrace i 0 0 ctx 0 (some m))
      { secParam := κ, corrupt := C }
    let top : ACTNote n := ⟨1, actOwnerOf C i, m, m, ctx, true⟩
    s'.Inv maxCredit ∧ s'.noteOf i 1 ctx = some top ∧ top.balance = 2 * m ∧
      s'.totalOutstanding = s'.notes.length * (2 * m) ∧
      factOnInput maxCredit ctxBound i (.spendReq 1 ctx 0) s' = (none, s') := by
  intro m s' top
  have hs := factRun_init_issue_spend_eq maxCredit ctxBound κ C hi hi rfl hctx (amt := m)
    (debit := 0) (r := m) (by omega) (by omega) (Nat.zero_le _) (by omega)
  refine ⟨(ACTState.inv_init maxCredit κ C).factRun ctxBound _, ?_⟩
  dsimp only [s', top]
  rw [hs]
  exact ⟨by simp [ACTState.noteOf, findACTNoteIdx], (two_mul _).symm,
    by simp [ACTState.totalOutstanding, ACTNote.balance, two_mul],
    by simp [factOnInput, hi, hctx, ACTState.noteOf, findACTNoteIdx, ACTNote.canSpend,
      ACTNote.balance, show ¬ m + m < maxCredit κ by omega]⟩

/-! ### Sharp negative and separation breaks -/

/-- Corrupt-pool sharing break (sharpness of `i ∉ C` in `factRun_honest_note_isolated`): for
distinct `i₁, i₂ ∈ C`, a note issued to `i₁` (`owner = none`) is validly spent and burned by `i₂`
without any `spendReq` from `i₁`; honest `j ∉ C` stay blocked and `pollSpend` gates to `i₂`. -/
theorem factRun_corruptPool_cross_spend_break (κ : ℕ) (C : Finset (Fin (n + 1)))
    {i₁ i₂ : Fin (n + 1)} (hi₁ : i₁ ≠ 0) (hi₂ : i₂ ≠ 0) (hne : i₁ ≠ i₂)
    (hc₁ : i₁ ∈ C) (hc₂ : i₂ ∈ C) {ctx : List Bool} {amt debit r : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hpos : 1 ≤ amt) (hlt : amt < maxCredit κ)
    (hdeb : debit ≤ amt) (hr : r < maxCredit κ) :
    let s₀ : ACTState n := { secParam := κ, corrupt := C }
    let sIss := factRun maxCredit ctxBound (actIssueTrace i₁ 0 ctx amt true) s₀
    let trSpend := actSpendTrace i₂ 0 0 ctx debit (some r)
    let s' := factRun maxCredit ctxBound (actIssueTrace i₁ 0 ctx amt true ++ trSpend) s₀
    sIss.noteOf i₁ 0 ctx = some ⟨0, none, amt, 0, ctx, true⟩ ∧ sIss.spendReqs = [] ∧
      (∀ j, j ∉ C → ∀ c d, factOnInput maxCredit ctxBound j (.spendReq 0 c d) sIss = (none, sIss)) ∧
      (∀ c d, .inl (i₁, .spendReq 0 c d) ∉ trSpend) ∧ s'.NoteBurned 0 ∧ s'.noteOf i₁ 0 ctx = none ∧
      factOnInput maxCredit ctxBound i₂ (.pollSpend 0) s' =
        (some (.spendResult (some ⟨1, r⟩)), s') ∧
      factOnInput maxCredit ctxBound i₁ (.pollSpend 0) s' = (none, s') ∧
      s'.noteOf i₂ 1 ctx = some ⟨1, none, amt - debit, r, ctx, true⟩ ∧
      s'.totalGranted = amt + r ∧ s'.totalSpent = debit := by
  obtain ⟨-, hsIss₀, -, -⟩ := factRun_actIssueTrace_accept maxCredit ctxBound
    { secParam := κ, corrupt := C } hi₁ hctx hpos hlt
  have hs' := factRun_init_issue_spend_eq maxCredit ctxBound κ C hi₁ hi₂
    (by simp [actOwnerOf, hc₁, hc₂]) hctx hpos hlt hdeb hr
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append] at hsIss₀
  dsimp only
  rw [hsIss₀, hs']
  exact ⟨by simp [ACTState.noteOf, findACTNoteIdx, actOwnerOf, hc₁], rfl,
    fun j hj _ _ => by by_cases hj0 : j = 0 <;>
      simp [factOnInput, hj0, ACTState.noteOf, findACTNoteIdx, actOwnerOf, hc₁, hj],
    fun _ _ => by simp [actSpendTrace, hne, hi₁],
    ⟨fun k hk => ⟨⟨.finalized (some 0), i₁⟩, some 0, by simp [show k = 0 by omega], rfl⟩,
      fun _ _ => by omega, by simp, by simp⟩,
    by simp [ACTState.noteOf, findACTNoteIdx], by simp [factOnInput, hi₂],
    by simp [factOnInput, hi₁, hne.symm],
    by simp [ACTState.noteOf, findACTNoteIdx, actOwnerOf, hc₂], rfl, rfl⟩

/-- Degenerate-parameter boundary: when `n = 0` or `maxCredit κ ≤ 1`, every trace fixes `init`. -/
theorem factRun_init_eq_self_of_degenerate (κ : ℕ) (C : Finset (Fin (n + 1)))
    (hdeg : n = 0 ∨ maxCredit κ ≤ 1) (tr : List (ACTActivation n)) :
    factRun maxCredit ctxBound tr { secParam := κ, corrupt := C } =
      { secParam := κ, corrupt := C } := by
  let s₀ : ACTState n := { secParam := κ, corrupt := C }
  refine factRun_preserves (fun _ => True) (· = s₀) (fun t ev _ ht => ?_) (fun _ _ => trivial) rfl
  subst ht
  rcases ev with ⟨i, x⟩ | q <;> dsimp only [factStep]
  · cases x with
    | issueReq ctx amt =>
      exact congrArg Prod.snd ((factOnInput_issueReq_reject_iff maxCredit ctxBound i ctx amt s₀).mpr
        (hdeg.elim (fun _ => .inl (Fin.ext (by omega))) fun _ =>
          (eq_or_ne amt 0).elim (fun h => .inr (.inr (.inl h)))
            fun _ => .inr (.inr (.inr (show maxCredit κ ≤ amt by omega)))))
    | spendRefund _ r? => cases r? <;> by_cases hi : i = 0 <;> simp [factOnInput, s₀, hi]
    | _ => by_cases hi : i = 0 <;> simp [factOnInput, s₀, hi, ACTState.noteOf, findACTNoteIdx]
  · cases q <;> simp [factOnBackdoor, s₀]

/-- Issuer issuance-refusal break (`accept = false`): only appends `.finalized none` to `issueReqs`,
leaving `notes`, totals, and `spendReqs` intact, and returns `.issueResult none` on `pollIssue`. -/
theorem factRun_actIssueTrace_refuse (s : ACTState n) {i : Fin (n + 1)} (hi : i ≠ 0)
    {ctx : List Bool} {amt : ℕ} (hctx : ctx.length ≤ ctxBound s.secParam)
    (hpos : 1 ≤ amt) (hlt : amt < maxCredit s.secParam) :
    let reqId := s.issueReqs.length
    let s' := factRun maxCredit ctxBound (actIssueTrace i reqId ctx amt false) s
    s' = { s with issueReqs := s.issueReqs ++ [⟨.finalized none, i⟩] } ∧
      factOnInput maxCredit ctxBound i (.pollIssue reqId) s' = (some (.issueResult none), s') := by
  intro reqId s'
  have hs : s' = { s with issueReqs := s.issueReqs ++ [⟨.finalized none, i⟩] } := by
    simp [s', reqId, factRun, actIssueTrace, factStep, factOnInput, factOnBackdoor,
      ACTState.settleIssue, hi, hctx, hpos, hlt]
  exact ⟨hs, by simp [hs, factOnInput, hi, reqId]⟩

/-- Issuer spend-refusal break (`refund? = none`): only appends `.finalized none` to `spendReqs`,
leaving `notes` (including `noteId`), totals, `issueReqs`, and other pending spends intact. -/
theorem factRun_actSpendTrace_refuse (s : ACTState n) {i : Fin (n + 1)} (hi : i ≠ 0)
    {noteId debit : ℕ} {ctx : List Bool} {old : ACTNote n}
    (hctx : ctx.length ≤ ctxBound s.secParam) (hnote : s.noteOf i noteId ctx = some old)
    (hcan : old.canSpend (maxCredit s.secParam) debit = true) :
    let sid := s.spendReqs.length
    let s' := factRun maxCredit ctxBound (actSpendTrace i sid noteId ctx debit none) s
    s' = { s with spendReqs := s.spendReqs ++ [⟨.finalized none, i⟩] } ∧
      factOnInput maxCredit ctxBound i (.pollSpend sid) s' = (some (.spendResult none), s') := by
  intro sid s'
  have hs : s' = { s with spendReqs := s.spendReqs ++ [⟨.finalized none, i⟩] } := by
    simp [s', sid, factRun, actSpendTrace, factStep, factOnInput, factOnBackdoor,
      ACTState.acceptSpend, ACTState.settleSpend, hi, hctx, hnote, hcan]
  exact ⟨hs, by simp [hs, factOnInput, hi, sid]⟩

/-- Withheld issuance-delivery break: while `tr` avoids `deliverIssue reqId`, a decided issuance
stays `.decided`, `2 * reqId` stays absent, and `pollIssue` / `spendReq` return `(none, s')`. -/
theorem factRun_decided_issue_withheld {s : ACTState n} (hInv : s.Inv maxCredit)
    {reqId amt : ℕ} {accept : Bool} {ctx : List Bool} {cl : Fin (n + 1)}
    (hreq : s.issueReqs[reqId]? = some ⟨.decided accept ctx amt, cl⟩)
    (tr : List (ACTActivation n)) (htr : .inr (.deliverIssue reqId) ∉ tr) :
    let s' := factRun maxCredit ctxBound tr s
    s'.issueReqs[reqId]? = some ⟨.decided accept ctx amt, cl⟩ ∧
      2 * reqId ∉ s'.notes.map ACTNote.id ∧
      (∀ j, factOnInput maxCredit ctxBound j (.pollIssue reqId) s' = (none, s')) ∧
      (∀ j c d, factOnInput maxCredit ctxBound j (.spendReq (2 * reqId) c d) s' = (none, s')) := by
  have hdec := factRun_preserves (maxCredit := maxCredit) (ctxBound := ctxBound)
    (· ≠ .inr (.deliverIssue reqId)) (·.issueReqs[reqId]? = some ⟨.decided accept ctx amt, cl⟩)
    (fun _ ev hev ht => factStep_issue_nonPending maxCredit ctxBound ev ht
      (fun _ _ hc => by cases hc) fun _ _ _ _ => hev) (fun _ hm h => htr (h ▸ hm)) hreq (tr := tr)
  have habs : 2 * reqId ∉ (factRun maxCredit ctxBound tr s).notes.map ACTNote.id := fun hm => by
    obtain ⟨_, _, he, hph⟩ := (hInv.factRun ctxBound tr).issuedFinalized reqId hm
    cases (congrArg ACTIssueEntry.phase (Option.some.inj (hdec.symm.trans he))).trans hph
  exact ⟨hdec, habs, fun j => by by_cases hj : j = 0 <;> simp [factOnInput, hj, hdec],
    factOnInput_spendReq_eq_none_of_not_mem maxCredit ctxBound habs⟩

/-- Withheld spend-delivery break: while `tr` avoids `deliverSpend sid`, an accepted spend stays
`.decided (some r)`, change note `chg` stays verbatim/unspendable, and `pollSpend` gives `none`. -/
theorem factRun_decided_spend_withheld {s : ACTState n} (hInv : s.Inv maxCredit)
    {sid r debit : ℕ} {ctx : List Bool} {cl : Fin (n + 1)} {chg : ACTNote n}
    (hreq : s.spendReqs[sid]? = some ⟨.decided (some r) ctx debit, cl⟩)
    (hchg : chg ∈ s.notes) (hid : chg.id = 2 * sid + 1) (hdel : chg.delivered = false)
    (tr : List (ACTActivation n)) (htr : .inr (.deliverSpend sid) ∉ tr) :
    let s' := factRun maxCredit ctxBound tr s
    s'.spendReqs[sid]? = some ⟨.decided (some r) ctx debit, cl⟩ ∧ chg ∈ s'.notes ∧
      (∀ j c d, factOnInput maxCredit ctxBound j (.spendReq (2 * sid + 1) c d) s' = (none, s')) ∧
      (∀ j, factOnInput maxCredit ctxBound j (.pollSpend sid) s' = (none, s')) := by
  obtain ⟨hreq', hchg'⟩ := factRun_preserves (maxCredit := maxCredit) (ctxBound := ctxBound)
    (· ≠ .inr (.deliverSpend sid))
    (fun t => t.spendReqs[sid]? = some ⟨.decided (some r) ctx debit, cl⟩ ∧ chg ∈ t.notes)
    (fun t ev hev ⟨htReq, htChg⟩ => by
      refine ⟨(factStep_spend_nonPending maxCredit ctxBound ev htReq
          fun _ _ _ hc => by cases hc).elim id fun ⟨_, _, _, _, _, hEq, _⟩ => (hev hEq).elim, ?_⟩
      rcases factStep_notes_cases maxCredit ctxBound t ev with
        hn | ⟨_, _, _, _, _, _, _, _, _, hf, hn⟩ | ⟨_, _, _, _, _, hn⟩ | ⟨sid', _, _, hEq, hf, hn⟩
      · rwa [hn]
      · obtain ⟨hget, hd, -, -, -⟩ := findACTNoteIdx_eq_some_spec hf
        exact hn ▸ mem_set_of_ne hget htChg fun h => Bool.noConfusion (hdel.symm.trans (h ▸ hd))
      · exact hn ▸ .tail _ htChg
      · obtain ⟨hget, -, hcid⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
        refine hn ▸ mem_set_of_ne hget htChg fun h => hev ?_
        have hids := congrArg ACTNote.id h
        exact (show sid' = sid by omega) ▸ hEq) (fun _ hm h => htr (h ▸ hm)) ⟨hreq, hchg⟩ (tr := tr)
  exact ⟨hreq', hchg', fun j c d => hid ▸ (factOnInput_spendReq_reject_iff_of_mem maxCredit ctxBound
      (hInv.factRun ctxBound tr).nodupIds hchg' j c d).mpr (.inr (.inr (.inl hdel))),
    fun j => by by_cases hj : j = 0 <;> simp [factOnInput, hj, hreq']⟩

end Lifecycle

/-! ### Inline boundary, non-vacuity, and separation witnesses -/

private abbrev exMC : ℕ → ℕ := fun _ => 8
private abbrev exCB : ℕ → ℕ := fun _ => 2

/-- Cooperative 2-hop issue+spend chain conserving `totalGranted` and `totalSpent`. -/
private example :
    let s' := factRun exMC exCB (actIssueTrace (1 : Fin 3) 0 [true] 6 true ++
      actSpendChainTrace 1 [true] 0 0 [⟨2, 3⟩, ⟨5, 1⟩]) { secParam := 3, corrupt := ∅ }
    s'.totalGranted = 10 ∧ s'.totalSpent = 7 ∧ s'.totalOutstanding = 3 ∧ s'.NoteBurned 0 ∧
      factOnInput exMC exCB 1 (.pollSpend 1) s' = (some (.spendResult (some ⟨3, 1⟩)), s') := by
  dsimp only
  obtain ⟨-, hcon, -, hgr, hsp, hpoll, -, hburn⟩ := factRun_init_issue_and_spend_chain (n := 2)
    exMC exCB 3 ∅ (i := 1) (by decide) (ctx := [true]) (amt := 6) (by decide) (by decide)
    (by decide) [⟨2, 3⟩, ⟨5, 1⟩] (by simp [ACTSpendChainValid, exMC])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hgr hsp
  exact ⟨by omega, by omega, by omega, hburn (by decide), hpoll 1 (by decide)⟩

/-- Concurrent multi-client double-spend race (`C = {1, 2}`): `sid = 1` wins, `sid = 0` rejected. -/
private example :
    let pre : List (ACTActivation 2) := actIssueTrace 1 0 [true] 5 true ++
      [.inl (1, .spendReq 0 [true] 3), .inl (2, .spendReq 0 [true] 4)]
    let post : List (ACTActivation 2) := [.inl (0, .spendRefund 0 (some 1)), .inr (.deliverSpend 1)]
    let sFin := factRun exMC exCB post (factOnInput exMC exCB 0 (.spendRefund 1 (some 2))
      (factRun exMC exCB pre { secParam := 1, corrupt := {1, 2} })).2
    sFin.NoteBurned 0 ∧ ¬ sFin.SpendAccepted 0 ∧
      factOnInput exMC exCB 1 (.pollSpend 0) sFin = (some (.spendResult none), sFin) ∧
      factOnInput exMC exCB 2 (.spendReq 0 [true] 1) sFin = (none, sFin) := by
  intro pre post _
  have hInv := (ACTState.inv_init (n := 2) exMC 1 {1, 2}).factRun exCB pre
  obtain ⟨-, -, -, -, -, -, hpost⟩ := hInv.spendRefund_accept_burns_and_rejects exCB (sid := 1)
    (noteId := 0) (debit := 4) (r := 2) (idx := 0) (ctx := [true]) (client := 2)
    (old := ⟨0, none, 5, 0, [true], true⟩) rfl rfl rfl (by decide)
  obtain ⟨hb, hrep, hlos⟩ := hpost post
  obtain ⟨-, -, -, hp0⟩ := hlos 0 [true] 3 1 (by decide) rfl
  exact ⟨hb, fun ha0 => absurd (factRun_accepted_spends_eq exMC exCB hInv []
      (.inl (0, .spendRefund 1 (some 2)) :: post) (sid₁ := 0) (sid₂ := 1) rfl rfl ha0 trivial)
      (by decide), hp0 (by decide), hrep 2 [true] 1⟩

/-- Honest isolation under corrupt issuer `0` and client `2`, plus wrong-ctx and overdraft. -/
private example :
    let pre := actIssueTrace (1 : Fin 3) 0 [true] 5 true ++ actIssueTrace 2 1 [true] 4 true
    let atk : List (ACTActivation 2) :=
      [.inl (2, .spendReq 0 [true] 1), .inl (0, .spendReq 0 [true] 1)]
    let sFin := factRun exMC exCB atk (factRun exMC exCB pre { secParam := 1, corrupt := {0, 2} })
    sFin.noteOf 1 0 [true] = some ⟨0, some 1, 5, 0, [true], true⟩ ∧
      factOnInput exMC exCB 2 (.spendReq 0 [true] 1) sFin = (none, sFin) ∧
      factOnInput exMC exCB 1 (.spendReq 0 [false] 1) sFin = (none, sFin) ∧
      factOnInput exMC exCB 1 (.spendReq 0 [true] 6) sFin = (none, sFin) := by
  intro pre atk _
  have hInv := (ACTState.inv_init (n := 2) exMC 1 {0, 2}).factRun exCB pre
  obtain ⟨hmem, hno, -, hrej⟩ := factRun_honest_note_isolated exMC exCB hInv (i := 1) (by decide)
    (noteId := 0) (ctx := [true]) (note := ⟨0, some 1, 5, 0, [true], true⟩) rfl
    (fun _ h => by cases h) atk fun _ _ => by simp [atk]
  have hnd := (hInv.factRun exCB atk).nodupIds
  exact ⟨hno, (hrej 2 (by decide) [true] 1).2,
    (factOnInput_spendReq_reject_iff_of_mem _ _ hnd hmem 1 [false] 1).mpr (by decide),
    (factOnInput_spendReq_reject_iff_of_mem _ _ hnd hmem 1 [true] 6).mpr (by decide)⟩

/-- Corrupt-pool cross-client spend break (`C = {1, 2}`) and issuer issuance refusal. -/
private example :
    let s0 : ACTState 3 := { secParam := 1, corrupt := {1, 2} }
    let sIss := factRun exMC exCB (actIssueTrace 1 0 [] 5 true) s0
    let sPool := factRun exMC exCB (actIssueTrace 1 0 [] 5 true ++
      actSpendTrace 2 0 0 [] 3 (some 1)) s0
    let sRef := factRun exMC exCB (actIssueTrace 3 1 [] 3 false) sIss
    factOnInput exMC exCB 3 (.spendReq 0 [] 1) sIss = (none, sIss) ∧ sPool.noteOf 1 0 [] = none ∧
      factOnInput exMC exCB 2 (.pollSpend 0) sPool = (some (.spendResult (some ⟨1, 1⟩)), sPool) ∧
      factOnInput exMC exCB 1 (.pollSpend 0) sPool = (none, sPool) ∧ sRef.notes = sIss.notes := by
  intro _ sIss _ _
  obtain ⟨-, -, hblk, -, -, hgone, hp2, hp1, -, -, -⟩ := factRun_corruptPool_cross_spend_break
    (n := 3) exMC exCB 1 {1, 2} (i₁ := 1) (i₂ := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (ctx := []) (amt := 5) (debit := 3) (r := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨hn1, -⟩ := factRun_actIssueTrace_refuse exMC exCB sIss (i := 3) (by decide) (ctx := [])
    (amt := 3) (by decide) (by decide) (by decide)
  exact ⟨hblk 3 (by decide) [] 1, hgone, hp2, hp1, (congrArg ACTState.notes hn1).trans rfl⟩

/-- Degenerate `n = 0`, `maxCredit = 0`, zero/range-violation, and `(V4)` boundary cases. -/
private example :
    let s0 : ACTState 0 := { secParam := 0, corrupt := ∅ }
    let s2 : ACTState 2 := { secParam := 0, corrupt := ∅ }
    let sBad : ACTState 2 := { s2 with
      notes := [⟨0, some 1, 8, 0, [], true⟩, ⟨2, some 1, 1, 8, [], true⟩] }
    factRun exMC exCB [.inl (0, .issueReq [] 1)] s0 = s0 ∧
      factRun (fun _ => 0) exCB (actIssueTrace 1 0 [] 1 true) s2 = s2 ∧
      factOnInput exMC exCB 1 (.issueReq [] 0) s2 = (none, s2) ∧
      factOnInput exMC exCB 1 (.issueReq [] 8) s2 = (none, s2) ∧
      factOnInput exMC exCB 1 (.issueReq [true, false, true] 1) s2 = (none, s2) ∧
      factOnInput exMC exCB 1 (.spendReq 0 [] 0) sBad = (none, sBad) ∧
      factOnInput exMC exCB 1 (.spendReq 2 [] 0) sBad = (none, sBad) := by
  intro _ s2 sBad
  have hnd : (sBad.notes.map ACTNote.id).Nodup := by decide
  exact ⟨factRun_init_eq_self_of_degenerate _ _ 0 ∅ (.inl rfl) _,
    factRun_init_eq_self_of_degenerate _ _ 0 ∅ (.inr (by decide)) _,
    (factOnInput_issueReq_reject_iff _ _ 1 [] 0 s2).mpr (by decide),
    (factOnInput_issueReq_reject_iff _ _ 1 [] 8 s2).mpr (by decide),
    (factOnInput_issueReq_reject_iff _ _ 1 [true, false, true] 1 s2).mpr (by decide),
    (factOnInput_spendReq_reject_iff_of_mem _ _ hnd (note := ⟨0, some 1, 8, 0, [], true⟩)
      (.head _) 1 [] 0).mpr (by decide),
    (factOnInput_spendReq_reject_iff_of_mem _ _ hnd (note := ⟨2, some 1, 1, 8, [], true⟩)
      (.tail _ (.head _)) 1 [] 0).mpr (by decide)⟩

/-- Direct `execMachine_fact_honest_note_isolated` witness under corrupt issuer `0` and peer `2`. -/
private example :
    let pre := actIssueTrace (1 : Fin 3) 0 [true] 5 true
    let s₀ := factRun exMC exCB pre { secParam := 1, corrupt := {0, 2} }
    let prog : ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
        (ACTActivation 2) (RoutedNetR (ACTOutput 2) (ACTBackR 2)))
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) :=
      queryParty 2 (.spendReq 0 [true] 1) >>= fun _ => queryAdv (.inl (0, .spendReq 0 [true] 1))
    let M := execMachine (fact 2 exMC exCB).toProtocol (dummyAdversary 3 _ _) 1 {0, 2}
    (Machine.closeEval (M.runFrom prog ((), s₀))).support.Nonempty ∧
      ∀ a st, (a, st) ∈ (Machine.closeEval (M.runFrom prog ((), s₀))).support →
        st.2.noteOf 1 0 [true] = some ⟨0, some 1, 5, 0, [true], true⟩ ∧
        ∀ j ≠ (1 : Fin 3), ∀ c d, st.2.noteOf j 0 c = none ∧
          factOnInput exMC exCB j (.spendReq 0 c d) st.2 = (none, st.2) := by
  intro pre _ _ _
  refine ⟨PMF.support_nonempty _, fun _ _ hrun => ?_⟩
  have hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (ACTNoClientSpendOnQuery (1 : Fin 3) 0))
      (queryParty 2 (.spendReq 0 [true] 1) >>= fun _ =>
        queryAdv (.inl (0, .spendReq 0 [true] 1)) : ProbOracleComp
          (execSpec 3 ACTInput (ACTOutput 2) (ACTActivation 2)
            (RoutedNetR (ACTOutput 2) (ACTBackR 2))) _) :=
    (OracleComp.QueriesSatisfy.query (by simp [ACTNoClientSpendOnQuery])).bind fun _ =>
      OracleComp.QueriesSatisfy.query trivial
  obtain ⟨-, hno, hrej⟩ := execMachine_fact_honest_note_isolated exMC exCB
    (dummyAdversary 3 _ _) 1 {0, 2} (i := 1) (by decide) (noteId := 0) (ctx := [true])
    (note := ⟨0, some 1, 5, 0, [true], true⟩) _ hprog
    ((ACTState.inv_init (n := 2) exMC 1 {0, 2}).factRun exCB pre) rfl rfl
    (fun _ h => by cases h) hrun
  exact ⟨hno, hrej⟩

end Cslib.Crypto.Protocols.UC
