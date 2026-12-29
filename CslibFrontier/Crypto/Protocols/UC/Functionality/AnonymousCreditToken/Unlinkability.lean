/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Foundations.Data.List.ZipIdxFind

/-!
# Corrupt-Issuer Unlinkability and Sharp Separations for `fact`

Original library infrastructure (no cited paper theorem) for the `(n + 1)`-party ideal anonymous
credit token functionality `fact` (statistical, static-corruption, pull-port UC), complementing
`factMonitor` and `fact_spendOrderSwap_indistinguishableWithin`. `ACTUnlinkQuery` leaves the
adversary port unrestricted (`0 ∈ C`, corrupted clients, and all `ACTBackQ` queries including
`ACTBackQ.deliverIssue` and `ACTBackQ.deliverSpend`) and allows honest issuer commands, issuances,
and unrelated spends/polls, forbidding only client `ACTInput.spendReq` on `actIsHiddenNote` handles
and client `ACTInput.pollSpend` on challenge handles. From any `ACTState` satisfying `ACTState.Inv`
with no pending spend on a hidden handle (including `2 * sid + 1`, as `ACTState.Inv` alone allows
pending entries on unminted handles), `fact_spendLR_indistinguishableWithin` and
`fact_spendSwap_indistinguishableWithin` give `0`-error `Game.IndistinguishableWithin` for arbitrary
`ExecAdversary` and `C`, and `execMachine_fact_honestNote_preserved` preserves an honest client's
live note. Four sharp `Game.advantage` `1` breaks on `factSpendLRGame` and inline private examples
cover the `ACTInput.pollSpend`, corrupt-client, freshness, matched context/debit, and hidden
change-note `2 * sid + 1` boundaries.

## Main definitions

* `Cslib.Crypto.Protocols.UC.actDummySpec`, `Cslib.Crypto.Protocols.UC.actCallParty`,
  `Cslib.Crypto.Protocols.UC.ACTSpendAdmissible`: dummy-routed oracle, party call, admissibility.
* `Cslib.Crypto.Protocols.UC.actIsHiddenNote`, `Cslib.Crypto.Protocols.UC.ACTUnlinkPartyQuery`,
  `Cslib.Crypto.Protocols.UC.ACTUnlinkQuery`, `Cslib.Crypto.Protocols.UC.ACTUnlinkPair`,
  `Cslib.Crypto.Protocols.UC.factSpendLRGame`, `Cslib.Crypto.Protocols.UC.factSpendSwapGame`:
  unlinkability guard, challenge pair, and experiments.
* `Cslib.Crypto.Protocols.UC.actSettleAndPollGuess`,
  `Cslib.Crypto.Protocols.UC.actConflictPollGuess`,
  `Cslib.Crypto.Protocols.UC.actViewMismatchGuess`: concrete separation distinguishers.

## Main results

* `Cslib.Crypto.Protocols.UC.execMachine_fact_honestNote_preserved`,
  `Cslib.Crypto.Protocols.UC.fact_spendLR_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fact_spendSwap_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.actSettleAndPollGuess_queriesSatisfy`,
  `Cslib.Crypto.Protocols.UC.fact_spendLR_poll_advantage_eq_one`,
  `Cslib.Crypto.Protocols.UC.actConflictPollGuess_queriesSatisfy`,
  `Cslib.Crypto.Protocols.UC.fact_spendLR_conflict_advantage_eq_one`,
  `Cslib.Crypto.Protocols.UC.actViewMismatchGuess_queriesSatisfy`,
  `Cslib.Crypto.Protocols.UC.fact_spendLR_mismatch_advantage_eq_one`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model and dummy adversary.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and unlinkability.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### 1. Public interface and shared helpers -/

/-- Execution oracle interface against `dummyAdversary` for an `(n + 1)`-party `ACTProtocol`. -/
abbrev actDummySpec (n : ℕ) :=
  actExecSpec n (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))

/-- Invoke party `i` under `dummyAdversary` (`queryAdv` if `i ∈ C`, `queryParty` if `i ∉ C`). -/
@[expose] def actCallParty {n : ℕ} (C : Finset (Fin (n + 1))) (i : Fin (n + 1)) (x : ACTInput) :
    ProbOracleComp (actDummySpec n) (Option (ACTOutput n)) :=
  if i ∈ C then do
    match ← queryAdv (.inl (i, x)) with | .inl out => return out | .inr _ => pure none
  else queryParty i x

/-- Admissibility of a client `ACTInput.spendReq` in `ACTState`. -/
@[expose] def ACTSpendAdmissible {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (s : ACTState n)
    (c : Fin (n + 1)) (noteId : ℕ) (ctx : List Bool) (debit : ℕ) : Prop :=
  c ≠ 0 ∧ ctx.length ≤ ctxBound s.secParam ∧
    ∃ nt, s.noteOf c noteId ctx = some nt ∧ nt.canSpend (maxCredit s.secParam) debit = true

/-- Hidden note handles: `nid₁`, `nid₂`, and change-note handles `2 * sid + 1` (`sid ∈ chSids`). -/
@[expose] def actIsHiddenNote (nid₁ nid₂ : ℕ) (chSids : Finset ℕ) (u : ℕ) : Prop :=
  u = nid₁ ∨ u = nid₂ ∨ ∃ sid ∈ chSids, u = 2 * sid + 1

/-- Honest party-port guard: forbids only client `spendReq` on hidden notes and client `pollSpend`
on `chSids`. -/
@[expose] def ACTUnlinkPartyQuery {n : ℕ} (nid₁ nid₂ : ℕ) (chSids : Finset ℕ) :
    Fin (n + 1) × ACTInput → Prop
  | (k, .spendReq u _ _) => k = 0 ∨ ¬ actIsHiddenNote nid₁ nid₂ chSids u
  | (k, .pollSpend sid) => k = 0 ∨ sid ∉ chSids
  | _ => True

/-- Execution-oracle guard applying `ACTUnlinkPartyQuery` on `.inl` and leaving `.inr` free. -/
@[expose] def ACTUnlinkQuery {n : ℕ} {AdvQ : Type} (nid₁ nid₂ : ℕ) (chSids : Finset ℕ) :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop :=
  Sum.elim (ACTUnlinkPartyQuery nid₁ nid₂ chSids) (fun _ => True)

/-- Pair of candidate spend requests for `factSpendLRGame` and `factSpendSwapGame`. -/
structure ACTUnlinkPair (n : ℕ) : Type where
  /-- First challenge client. -/
  client₁ : Fin (n + 1)
  /-- First challenge note handle. -/
  noteId₁ : ℕ
  /-- First challenge context. -/
  ctx₁ : List Bool
  /-- First challenge debit. -/
  debit₁ : ℕ
  /-- Second challenge client. -/
  client₂ : Fin (n + 1)
  /-- Second challenge note handle. -/
  noteId₂ : ℕ
  /-- Second challenge context. -/
  ctx₂ : List Bool
  /-- Second challenge debit. -/
  debit₂ : ℕ
  deriving DecidableEq, Repr

section Games
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
  (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
  (C : Finset (Fin (n + 1))) (s₀ : ACTState n) (p : ACTUnlinkPair n)

/-- Single-spend left-or-right unlinkability and balance-hiding game on `fact` from `s₀`, submitting
candidate `1` (`right = false`) or `2` (`right = true`) via `factOnInput`. -/
@[expose] noncomputable def factSpendLRGame (right : Bool) (z : List Bool)
    (guess : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) (κ : ℕ) : Game :=
  let s₁ := if right then
      (factOnInput maxCredit ctxBound p.client₂ (.spendReq p.noteId₂ p.ctx₂ p.debit₂) s₀).2
    else (factOnInput maxCredit ctxBound p.client₁ (.spendReq p.noteId₁ p.ctx₁ p.debit₁) s₀).2
  (A κ C).init.eval.bind fun sA => (Machine.closeEval ((execMachine
    (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
    (guess κ z s₀.spendReqs.length) (sA, s₁))).map Prod.fst

/-- Two-spend order-swap unlinkability game on `fact` from `s₀`, submitting `(1, 2)` or `(2, 1)`. -/
@[expose] noncomputable def factSpendSwapGame (swapped : Bool) (z : List Bool)
    (guess : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) (κ : ℕ) : Game :=
  let f₁ s := (factOnInput maxCredit ctxBound p.client₁ (.spendReq p.noteId₁ p.ctx₁ p.debit₁) s).2
  let f₂ s := (factOnInput maxCredit ctxBound p.client₂ (.spendReq p.noteId₂ p.ctx₂ p.debit₂) s).2
  let s₁ := if swapped then f₁ (f₂ s₀) else f₂ (f₁ s₀)
  (A κ C).init.eval.bind fun sA => (Machine.closeEval ((execMachine
    (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
    (guess κ z s₀.spendReqs.length) (sA, s₁))).map Prod.fst
end Games
section Helpers
variable {n : ℕ} {mc cb : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin (n + 1))} {u₁ u₂ : ℕ} {S : Finset ℕ}
private def pendingNote : ACTSpendPhase → Option ℕ | .pending u _ _ => some u | _ => none
private def pendAt (reqs : List (ACTSpendEntry n)) (k : ℕ) : Option ℕ :=
  reqs[k]?.bind fun e => pendingNote e.phase
private theorem mem_set_of_ne {l : List (ACTNote n)} {idx : ℕ} {old new nt : ACTNote n}
    (hget : l[idx]? = some old) (hmem : nt ∈ l) (hne : nt ≠ old) : nt ∈ l.set idx new := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hji : idx ≠ j := fun h =>
    hne (Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (h ▸ hget)))
  exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by rw [List.getElem_set_ne hji]⟩
private theorem exists_findNote {l : List (ACTNote n)} {nt : ACTNote n}
    (hnd : (l.map ACTNote.id).Nodup) (hm : nt ∈ l) (hd : nt.delivered = true) :
    ∃ idx, findACTNoteIdx l nt.id nt.owner nt.ctx = some (nt, idx) := by
  obtain ⟨_, idx, hf, -⟩ := Cslib.List.exists_find?_zipIdx_of_any l
    (fun a => a.delivered && a.id == nt.id && a.owner == nt.owner && a.ctx == nt.ctx)
    (List.any_eq_true.mpr ⟨nt, hm, by simp [hd]⟩)
  obtain ⟨hg, -, hid, -, -⟩ := findACTNoteIdx_eq_some_spec hf
  exact ⟨idx, List.inj_on_of_nodup_map hnd (List.mem_of_getElem? hg) hm hid ▸ hf⟩
private theorem noteOf_spec {s : ACTState n} {i : Fin (n + 1)} {u : ℕ} {ctx : List Bool}
    {nt : ACTNote n} (h : s.noteOf i u ctx = some nt) : nt ∈ s.notes ∧ nt.delivered = true ∧
      nt.id = u ∧ nt.owner = actOwnerOf s.corrupt i ∧ nt.ctx = ctx := by
  obtain ⟨⟨_, _⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hg, hd, hi, ho, hc⟩ := findACTNoteIdx_eq_some_spec hf
  exact ⟨List.mem_of_getElem? hg, hd, hi, ho, hc⟩
private def NoteGuard (u : ℕ) (s : ACTState n) : Prop :=
  (∀ r, u = 2 * r → ∃ e, s.issueReqs[r]? = some e ∧ ∃ m, e.phase = .finalized m) ∧
  (∀ sid, u = 2 * sid + 1 → ∃ e, s.spendReqs[sid]? = some e ∧ pendingNote e.phase = none) ∧
  ∀ nt ∈ s.notes, nt.id = u → nt.delivered = true ∧ nt.owner ≠ none
private theorem noteGuard_of_mem {s : ACTState n} {nt : ACTNote n} (hI : s.Inv mc)
    (hm : nt ∈ s.notes) (hd : nt.delivered = true) (ho : nt.owner ≠ none) : NoteGuard nt.id s :=
  ⟨fun r hr => let ⟨e, m, h1, h2⟩ := hI.issuedFinalized r (hr ▸ List.mem_map_of_mem hm)
      ⟨e, h1, m, h2⟩,
   fun sid hs => by
     obtain ⟨⟨⟨v, c, d⟩ | _ | _, _⟩, h1, h2⟩ :=
       hI.changeNotPending sid (hs ▸ List.mem_map_of_mem hm)
     exacts [(h2 v c d rfl).elim, ⟨_, h1, rfl⟩, ⟨_, h1, rfl⟩],
   fun _ hm' hid => List.inj_on_of_nodup_map hI.nodupIds hm' hm hid ▸ ⟨hd, ho⟩⟩
private theorem closed_ne_even {u r : ℕ} {s : ACTState n} {e : ACTIssueEntry n}
    (hg : NoteGuard u s) (he : s.issueReqs[r]? = some e) (ho : ∀ m, e.phase ≠ .finalized m) :
    2 * r ≠ u := fun h =>
  let ⟨_, h1, m, h2⟩ := hg.1 r h.symm
  ho m (Option.some.inj (he.symm.trans h1) ▸ h2)
private theorem closed_ne_odd {u sid v d : ℕ} {c : List Bool} {cl : Fin (n + 1)} {s : ACTState n}
    (hg : NoteGuard u s) (he : s.spendReqs[sid]? = some ⟨.pending v c d, cl⟩) :
    2 * sid + 1 ≠ u := fun h =>
  let ⟨_, h1, h2⟩ := hg.2.1 sid h.symm
  by simp [← Option.some.inj (he.symm.trans h1), pendingNote] at h2
private theorem noteGuard_onInput {u : ℕ} {s : ACTState n} (hg : NoteGuard u s)
    (i : Fin (n + 1)) (x : ACTInput) : NoteGuard u (factOnInput mc cb i x s).2 := by
  have hSp {sid v d : ℕ} {c : List Bool} {cl : Fin (n + 1)} {e₁ : ACTSpendEntry n}
      (he : s.spendReqs[sid]? = some ⟨.pending v c d, cl⟩) (k : ℕ) (hk : u = 2 * k + 1) :
      ∃ e, (s.spendReqs.set sid e₁)[k]? = some e ∧ pendingNote e.phase = none :=
    let ⟨e, h1, h2⟩ := hg.2.1 k hk
    ⟨e, by rwa [List.getElem?_set_ne fun h : sid = k => by
      simp [← Option.some.inj (he.symm.trans (h ▸ h1)), pendingNote] at h2], h2⟩
  rcases factOnInput_snd_cases mc cb i x s with
    hs | ⟨_, _, _, _, _, _, _, he, hs⟩ | ⟨_, _, _, nid, _, _, _, _, _, _, he, _, _, _, hs⟩ |
    ⟨_, _, _, _, _, _, _, he, hs⟩ | ⟨_, _, _, _, _, _, _, _, he, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩
  · exact hs.symm ▸ hg
  · exact hs.symm ▸ ⟨fun r hr => let ⟨e, h1, m, h2⟩ := hg.1 r hr
      ⟨e, by rwa [List.getElem?_set_ne fun h => by
        subst h
        exact ACTIssuePhase.noConfusion (Option.some.inj (he.symm.trans h1) ▸ h2)], m, h2⟩, hg.2⟩
  · exact hs.symm ▸ ⟨hg.1, fun k hk => let ⟨e, h1, h2⟩ := hSp he k hk
      ⟨e, notPending_resolveConflictingSpends _ nid k h1
        (fun _ _ _ hp => by simp [hp, pendingNote] at h2), h2⟩, fun nt hm hid =>
      (List.mem_or_eq_of_mem_set hm).elim (fun h => hg.2.2 nt h hid)
        (fun h => (closed_ne_odd hg he ((congrArg ACTNote.id h).symm.trans hid)).elim)⟩
  · exact hs.symm ▸ ⟨hg.1, hSp he, hg.2.2⟩
  · exact hs.symm ▸ ⟨hg.1, hSp he, hg.2.2⟩
  · exact hs.symm ▸ ⟨fun r hr => let ⟨e, h1, h2⟩ := hg.1 r hr
      ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1], h2⟩, hg.2⟩
  · exact hs.symm ▸ ⟨hg.1, fun k hk => let ⟨e, h1, h2⟩ := hg.2.1 k hk
      ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1], h2⟩, hg.2.2⟩
private theorem noteGuard_onBackdoor {u : ℕ} {s : ACTState n} (hg : NoteGuard u s)
    (q : ACTBackQ) : NoteGuard u (factOnBackdoor mc q s).2 := by
  have hFin {sid : ℕ} {e₀ : ACTSpendEntry n} {res? : Option ACTSpendResult} {cl : Fin (n + 1)}
      (he : s.spendReqs[sid]? = some e₀) (k : ℕ) (hk : u = 2 * k + 1) :
      ∃ e, (s.spendReqs.set sid ⟨.finalized res?, cl⟩)[k]? = some e ∧ pendingNote e.phase = none :=
    (eq_or_ne sid k).elim
      (fun h => h ▸ ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1, rfl⟩)
      (fun hne => let ⟨e, h1, h2⟩ := hg.2.1 k hk
        ⟨e, by rwa [List.getElem?_set_ne hne], h2⟩)
  have hIss {rid : ℕ} {acc : Bool} {ctx : List Bool} {amt : ℕ} {cl : Fin (n + 1)}
      {e₁ : ACTIssueEntry n} (he : s.issueReqs[rid]? = some ⟨.decided acc ctx amt, cl⟩)
      (r : ℕ) (hr : u = 2 * r) :
      ∃ e, (s.issueReqs.set rid e₁)[r]? = some e ∧ ∃ m, e.phase = .finalized m :=
    let ⟨e, h1, m, h2⟩ := hg.1 r hr
    ⟨e, by rwa [List.getElem?_set_ne fun h : rid = r =>
      ACTIssuePhase.noConfusion (Option.some.inj (he.symm.trans (h ▸ h1)) ▸ h2)], m, h2⟩
  rcases factOnBackdoor_snd_cases mc q s with
    hs | ⟨_, _, _, _, _, he, _, _, hs⟩ | ⟨_, _, _, _, _, _, he, hs⟩ |
    ⟨_, _, _, _, _, chg, _, _, he, hf, hs⟩ | ⟨_, _, _, _, _, _, he, hs⟩
  · exact hs.symm ▸ hg
  · exact hs.symm ▸ ⟨hIss he, hg.2.1, fun nt hm hid => (List.mem_cons.mp hm).elim (fun h =>
        (closed_ne_even hg he (fun _ h' => ACTIssuePhase.noConfusion h')
          ((congrArg ACTNote.id h).symm.trans hid)).elim) (fun h => hg.2.2 nt h hid)⟩
  · exact hs.symm ▸ ⟨hIss he, hg.2⟩
  · refine hs.symm ▸ ⟨hg.1, hFin he, fun nt hm hid => (List.mem_or_eq_of_mem_set hm).elim
      (fun h => hg.2.2 nt h hid) fun h => ?_⟩
    subst h
    exact ⟨rfl, (hg.2.2 chg (List.mem_of_getElem? (findUndeliveredACTNoteIdx_eq_some_spec hf).1)
      hid).2⟩
  · exact hs.symm ▸ ⟨hg.1, hFin he, hg.2.2⟩
private theorem spendReq_snd_of_adm {s : ACTState n} {c : Fin (n + 1)} {u d : ℕ} {ctx : List Bool}
    (h : ACTSpendAdmissible mc cb s c u ctx d) :
    (factOnInput mc cb c (.spendReq u ctx d) s).2 =
      { s with spendReqs := s.spendReqs ++ [⟨.pending u ctx d, c⟩] } := by
  obtain ⟨hc0, hctx, _, hn, hcan⟩ := h
  simp [factOnInput, hc0, hctx, hn, hcan]
private theorem router_callParty_bind {α : Type} (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (k : Option (ACTOutput n) → ProbOracleComp (actDummySpec n) α) :
    (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom (actCallParty C i x >>= k) s =
      (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom
        (k (factOnInput mc cb i x s).1) (factOnInput mc cb i x s).2 := by
  by_cases hi : i ∈ C
  · have hr : routedPure C (factOnInput mc cb) (factOnBackdoor mc) (.inl (i, x)) s =
        (.inl (factOnInput mc cb i x s).1, (factOnInput mc cb i x s).2) := by
      simp only [routedPure, routeNet, hi, ↓reduceIte]
      rfl
    have hh := ((fact n mc cb).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) (.inl (i, x)) s).trans (congrArg pure hr)
    simp only [actCallParty, hi, ↓reduceIte, bind_assoc, queryAdv]
    rw [(corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom_query_bind_of_pure hh]
    simp only [pure_bind]
  · have hh := (fact n mc cb).corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s
    simp only [hi, ↓reduceIte] at hh
    simp only [actCallParty, hi, ↓reduceIte, queryParty]
    exact (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom_query_bind_of_pure hh k
private theorem router_back_bind {α : Type} (bq : ACTBackQ) (s : ACTState n)
    (k : RoutedNetR (ACTOutput n) (ACTBackR n) → ProbOracleComp (actDummySpec n) α) :
    (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom (queryAdv (.inr bq) >>= k) s =
      (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom
        (k (.inr (factOnBackdoor mc bq s).1)) (factOnBackdoor mc bq s).2 :=
  (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom_query_bind_of_pure
    ((fact n mc cb).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr bq) s) k

/-! ### 2. Erasure homomorphism, unlinkability, and honest-note preservation -/

private def keepNote (u₁ u₂ : ℕ) (S : Finset ℕ) (nt : ACTNote n) : Bool :=
  !(nt.id == u₁ || nt.id == u₂ || (nt.id % 2 == 1 && decide (nt.id / 2 ∈ S)))
private theorem keepNote_iff {nt : ACTNote n} :
    keepNote u₁ u₂ S nt = true ↔ ¬ actIsHiddenNote u₁ u₂ S nt.id := by
  simp only [keepNote, actIsHiddenNote, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_or, not_exists,
    not_and]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun sid hs he =>
      h3.elim (fun h => h (by omega)) (fun h => h (by rwa [show nt.id / 2 = sid by omega]))⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, (em (nt.id % 2 = 1)).elim
      (fun hm => Or.inr fun hs => h3 (nt.id / 2) hs (by omega)) Or.inl⟩⟩
private def eraseNote (u₁ u₂ : ℕ) (S : Finset ℕ) (nt : ACTNote n) : ACTNote n :=
  if keepNote u₁ u₂ S nt then nt else ⟨u₁, some 0, 0, 0, [], true⟩
private theorem eraseNote_eq_self {nt : ACTNote n} (h : ¬ actIsHiddenNote u₁ u₂ S nt.id) :
    eraseNote u₁ u₂ S nt = nt := by simp [eraseNote, keepNote_iff.mpr h]
private theorem map_eraseNote_set_hid {l : List (ACTNote n)} {idx : ℕ} {a : ACTNote n}
    (b : ACTNote n) (hg : l[idx]? = some a) (ha : actIsHiddenNote u₁ u₂ S a.id)
    (hb : actIsHiddenNote u₁ u₂ S b.id) :
    (l.set idx b).map (eraseNote u₁ u₂ S) = l.map (eraseNote u₁ u₂ S) :=
  List.ext_getElem? fun k => by
    rcases eq_or_ne idx k with rfl | hne
    · have ka : keepNote u₁ u₂ S a = false := Bool.eq_false_iff.mpr (keepNote_iff.mp · ha)
      have kb : keepNote u₁ u₂ S b = false := Bool.eq_false_iff.mpr (keepNote_iff.mp · hb)
      simp only [List.getElem?_map, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1, hg,
        Option.map_some, eraseNote, ka, kb, Bool.false_eq_true, ↓reduceIte]
    · simp [List.getElem?_set_ne hne]
private theorem find_map_erase {l : List (ACTNote n)} (p : ACTNote n → Bool)
    (hp : ∀ a, p a = true → keepNote u₁ u₂ S a = true) :
    (l.map (eraseNote u₁ u₂ S)).zipIdx.find? (fun x => p x.1) =
      l.zipIdx.find? (fun x => p x.1) := by
  have hz : (l.map (eraseNote u₁ u₂ S)).zipIdx =
      l.zipIdx.map fun x => (eraseNote u₁ u₂ S x.1, x.2) :=
    List.ext_getElem? fun _ => by simp [List.getElem?_zipIdx, Function.comp_def]
  have hf : (fun x : ACTNote n × ℕ => p (eraseNote u₁ u₂ S x.1)) = fun x => p x.1 :=
    funext fun ⟨a, _⟩ => by
      cases hk : keepNote u₁ u₂ S a
      · have h1 : p ⟨u₁, some 0, 0, 0, [], true⟩ = false :=
          Bool.eq_false_iff.mpr fun h => by simpa [keepNote] using hp _ h
        simp [eraseNote, hk, h1, show p a = false from
          Bool.eq_false_iff.mpr fun h => by simp [hp a h] at hk]
      · simp [eraseNote, hk]
  rw [hz, List.find?_map]
  change (l.zipIdx.find? fun x => p (eraseNote u₁ u₂ S x.1)).map _ = _
  rw [hf]
  rcases h : l.zipIdx.find? (fun x => p x.1) with _ | x
  · simp [h]
  · have hx := List.find?_some h
    simp [h, eraseNote, hp x.1 hx]
private theorem findNote_map_erase (l : List (ACTNote n)) {u : ℕ} (o : Option (Fin (n + 1)))
    (c : List Bool) (hnh : ¬ actIsHiddenNote u₁ u₂ S u) :
    findACTNoteIdx (l.map (eraseNote u₁ u₂ S)) u o c = findACTNoteIdx l u o c :=
  find_map_erase (fun a => a.delivered && a.id == u && a.owner == o && a.ctx == c) fun _ ha =>
    keepNote_iff.mpr (by
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact ha.1.1.2 ▸ hnh)
private theorem find_zipIdx_none {l : List (ACTNote n)} {p : ACTNote n × ℕ → Bool}
    (h : ∀ a ∈ l, ∀ k, p (a, k) = false) : l.zipIdx.find? p = none :=
  List.find?_eq_none.mpr fun ⟨a, k⟩ hm => by
    simp [h a (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)) k]
private theorem find_map_none_id {l : List (ACTNote n)} {u : ℕ} {p : ACTNote n × ℕ → Bool}
    (hh : actIsHiddenNote u₁ u₂ S u) (hd : ∀ k, p (⟨u₁, some 0, 0, 0, [], true⟩, k) = false)
    (hp : ∀ a k, a.id ≠ u → p (a, k) = false) :
    (l.map (eraseNote u₁ u₂ S)).zipIdx.find? p = none :=
  find_zipIdx_none fun _ hm k => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
    cases hk : keepNote u₁ u₂ S a
    · simpa [eraseNote, hk] using hd k
    · simpa [eraseNote, hk] using hp a k fun he => keepNote_iff.mp hk (he.symm ▸ hh)
private structure HiddenSafe (mc : ℕ → ℕ) (C : Finset (Fin (n + 1)))
    (u₁ u₂ : ℕ) (S : Finset ℕ) (s : ACTState n) : Prop where
  inv : s.Inv mc
  cor : s.corrupt = C
  g₁ : NoteGuard u₁ s
  g₂ : NoteGuard u₂ s
  hidOwn : ∀ nt ∈ s.notes, actIsHiddenNote u₁ u₂ S nt.id → nt.owner ≠ none
  chLt : ∀ k ∈ S, k < s.spendReqs.length
  chDisj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → ∀ v,
    pendAt s.spendReqs k₁ = some v → pendAt s.spendReqs k₂ ≠ some v
  spCh : ∀ k ∈ S, ∀ e, s.spendReqs[k]? = some e → e.client ∉ C ∧
    ∀ u c d, e.phase = .pending u c d → (u = u₁ ∨ u = u₂) ∧
      ∃ nt ∈ s.notes, nt.delivered = true ∧ nt.id = u ∧ nt.owner = some e.client ∧
        nt.ctx = c ∧ nt.canSpend (mc s.secParam) d = true
  spOut : ∀ k, k ∉ S → ∀ v, pendAt s.spendReqs k = some v → ¬ actIsHiddenNote u₁ u₂ S v
private theorem not_hid_even {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s) {r : ℕ}
    {e : ACTIssueEntry n} (he : s.issueReqs[r]? = some e) (ho : ∀ m, e.phase ≠ .finalized m) :
    ¬ actIsHiddenNote u₁ u₂ S (2 * r) :=
  fun hh => hh.elim (closed_ne_even h.g₁ he ho)
    (·.elim (closed_ne_even h.g₂ he ho) fun ⟨_, _, _⟩ => by omega)
private theorem not_hid_odd {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s) {sid v d : ℕ}
    {c : List Bool} {cl : Fin (n + 1)} (he : s.spendReqs[sid]? = some ⟨.pending v c d, cl⟩)
    (hs : sid ∉ S) : ¬ actIsHiddenNote u₁ u₂ S (2 * sid + 1) :=
  fun hh => hh.elim (closed_ne_odd h.g₁ he)
    (·.elim (closed_ne_odd h.g₂ he) fun ⟨t, ht, _⟩ => hs (by rwa [show sid = t by omega]))
private theorem noteOf_none_of_corrupt_hid {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    {i : Fin (n + 1)} (hi : i ∈ C) {u : ℕ} (hu : actIsHiddenNote u₁ u₂ S u) (c : List Bool) :
    s.noteOf i u c = none := by
  cases hn : s.noteOf i u c with
  | none => rfl
  | some nt =>
    obtain ⟨hm, -, hid, ho, -⟩ := noteOf_spec hn
    exact (h.hidOwn nt hm (hid.symm ▸ hu) (by simpa [actOwnerOf, h.cor, hi] using ho)).elim
private theorem resolve_eq_self_of_ch {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    {sid u d : ℕ} {c : List Bool} {cl : Fin (n + 1)} (e₁ : ACTSpendEntry n) (hS : sid ∈ S)
    (hsid : s.spendReqs[sid]? = some ⟨.pending u c d, cl⟩) (hnp : pendingNote e₁.phase = none) :
    resolveConflictingSpends (s.spendReqs.set sid e₁) u = s.spendReqs.set sid e₁ := by
  refine List.ext_getElem? fun k => ?_
  simp only [resolveConflictingSpends, List.getElem?_map]
  rcases eq_or_ne sid k with rfl | hne
  · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hsid).1]
    rcases e₁ with ⟨⟨_, _, _⟩ | _ | _, _⟩ <;> first | exact (Option.some_ne_none _ hnp).elim | rfl
  · rw [List.getElem?_set_ne hne]
    rcases hk : s.spendReqs[k]? with _ | ⟨⟨v, _, _⟩ | _ | _, _⟩ <;> try rfl
    have hvu : v ≠ u := fun heq => (em (k ∈ S)).elim (fun hkS => h.chDisj sid hS k hkS hne v
        (by simp [pendAt, hsid, ← heq, pendingNote]) (by simp [pendAt, hk, pendingNote]))
      (fun hkS => h.spOut k hkS v (by simp [pendAt, hk, pendingNote])
        (((h.spCh sid hS _ hsid).2 u c d rfl).1.elim (fun h1 => .inl (heq.trans h1))
          (fun h2 => .inr (.inl (heq.trans h2)))))
    simp [hvu]
private theorem resolve_ch_eq {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s) {sid u k : ℕ}
    (e₁ : ACTSpendEntry n) (hS : sid ∉ S) (hnh : ¬ actIsHiddenNote u₁ u₂ S u) (hk : k ∈ S) :
    (resolveConflictingSpends (s.spendReqs.set sid e₁) u)[k]? = s.spendReqs[k]? := by
  simp only [resolveConflictingSpends, List.getElem?_map,
    List.getElem?_set_ne (show sid ≠ k from fun he => hS (he ▸ hk))]
  rcases hke : s.spendReqs[k]? with _ | ⟨⟨v, cv, dv⟩ | _ | _, _⟩ <;> try rfl
  have hv := ((h.spCh k hk _ hke).2 v cv dv rfl).1
  simp [show v ≠ u from fun he => hnh (he ▸ hv.elim .inl (.inr ∘ .inl))]
private theorem hiddenSafe_set_nonPend {s s' : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    {sid : ℕ} {e₀ e₁ : ACTSpendEntry n} (hsid : s.spendReqs[sid]? = some e₀)
    (hsp : s'.spendReqs = s.spendReqs.set sid e₁ ∨ ∃ u, sid ∉ S ∧ ¬ actIsHiddenNote u₁ u₂ S u ∧
      s'.spendReqs = resolveConflictingSpends (s.spendReqs.set sid e₁) u)
    (hcl : e₁.client = e₀.client) (hnp : pendingNote e₁.phase = none)
    (hI' : s'.Inv mc) (hC' : s'.corrupt = C) (hg1' : NoteGuard u₁ s') (hg2' : NoteGuard u₂ s')
    (hown : ∀ nt ∈ s'.notes, actIsHiddenNote u₁ u₂ S nt.id → nt.owner ≠ none)
    (hsec : s'.secParam = s.secParam)
    (hsub : ∀ k ∈ S, k ≠ sid → ∀ v, pendAt s.spendReqs k = some v → (v = u₁ ∨ v = u₂) →
      ∀ nt ∈ s.notes, nt.delivered = true → nt.id = v → nt ∈ s'.notes) :
    HiddenSafe mc C u₁ u₂ S s' := by
  have hlt := (List.getElem?_eq_some_iff.mp hsid).1
  have hpend {k v : ℕ} (hp : pendAt s'.spendReqs k = some v) : pendAt s.spendReqs k = some v := by
    have hs1 : pendAt (s.spendReqs.set sid e₁) k = some v := by
      rcases hsp with hs | ⟨u, -, -, hs⟩
      · exact hs ▸ hp
      · simp only [hs, pendAt, resolveConflictingSpends, List.getElem?_map] at hp
        simp only [pendAt]
        rcases hk : (s.spendReqs.set sid e₁)[k]? with _ | ⟨⟨_, _, _⟩ | _ | _, _⟩ <;>
          simp only [hk, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
            pendingNote, reduceCtorEq] at hp ⊢
        split_ifs at hp
        simpa [pendingNote] using hp
    rcases eq_or_ne sid k with rfl | hne
    · simp [pendAt, List.getElem?_set_self hlt, hnp] at hs1
    · simpa [pendAt, List.getElem?_set_ne hne] using hs1
  refine ⟨hI', hC', hg1', hg2', hown, fun k hk => by
      rcases hsp with hs | ⟨_, _, _, hs⟩ <;> simp [hs, resolveConflictingSpends, h.chLt k hk],
    fun k₁ h1 k₂ h2 hne v p1 p2 => h.chDisj k₁ h1 k₂ h2 hne v (hpend p1) (hpend p2),
    fun k hkS e hk => ?_, fun k hkS v hp => h.spOut k hkS v (hpend hp)⟩
  rcases eq_or_ne sid k with rfl | hne
  · rcases hsp with hs | ⟨_, hS, _, _⟩
    · rw [hs, List.getElem?_set_self hlt] at hk
      cases Option.some.inj hk
      exact ⟨hcl ▸ (h.spCh sid hkS e₀ hsid).1, fun _ _ _ hp => by simp [hp, pendingNote] at hnp⟩
    · exact (hS hkS).elim
  · have hke : s.spendReqs[k]? = some e := hsp.elim (fun hs => by
      rwa [hs, List.getElem?_set_ne hne] at hk) fun ⟨_, hS, hnh, hs⟩ => by
      rwa [hs, resolve_ch_eq h e₁ hS hnh hkS] at hk
    refine ⟨(h.spCh k hkS e hke).1, fun v c d hpe => ?_⟩
    obtain ⟨hv, nt, hm, hd, hid, ho, hx, hcan⟩ := (h.spCh k hkS e hke).2 v c d hpe
    exact ⟨hv, nt, hsub k hkS (Ne.symm hne) v (by simp [pendAt, hke, hpe, pendingNote]) hv nt hm
      hd hid, hd, hid, ho, hx, hsec.symm ▸ hcan⟩
private theorem hiddenSafe_onInput {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    {i : Fin (n + 1)} {x : ACTInput} (hq : i ∈ C ∨ ACTUnlinkPartyQuery u₁ u₂ S (i, x)) :
    HiddenSafe mc C u₁ u₂ S (factOnInput mc cb i x s).2 := by
  have hI' := h.inv.onInput (ctxBound := cb) i x
  have hg1' := noteGuard_onInput (mc := mc) (cb := cb) h.g₁ i x
  have hg2' := noteGuard_onInput (mc := mc) (cb := cb) h.g₂ i x
  rcases factOnInput_snd_cases mc cb i x s with
    hs | ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, sid, r, u, c, d, cl, _, _, _, hsid, hf, _, _, hs⟩ |
    ⟨_, _, _, _, _, _, _, hsid, hs⟩ | ⟨_, _, _, _, _, _, _, _, hsid, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨hi0, u, c, d, rfl, hs⟩
  · exact hs.symm ▸ h
  · rw [hs] at hI' hg1' hg2' ⊢
    exact ⟨hI', h.cor, hg1', hg2', h.hidOwn, h.chLt, h.chDisj, h.spCh, h.spOut⟩
  · obtain ⟨hgO, -, hidO, -, -⟩ := findACTNoteIdx_eq_some_spec hf
    rw [hs] at hI' hg1' hg2' ⊢
    by_cases hS : sid ∈ S
    · exact hiddenSafe_set_nonPend h hsid
        (.inl (resolve_eq_self_of_ch h ⟨.decided (some r) c d, cl⟩ hS hsid rfl)) rfl rfl hI' h.cor
        hg1' hg2' (fun nt hm hh => (List.mem_or_eq_of_mem_set hm).elim (fun m => h.hidOwn nt m hh)
          (fun he => by simp [he, actOwnerOf, h.cor, (h.spCh sid hS _ hsid).1])) rfl
        (fun k hk hne v hp _ nt hm _ hid => mem_set_of_ne hgO hm fun he =>
          h.chDisj sid hS k hk (Ne.symm hne) u (by simp [pendAt, hsid, pendingNote])
            (by rwa [show u = v from hidO.symm.trans ((congrArg ACTNote.id he).symm.trans hid)]))
    · have hnh := h.spOut sid hS u (by simp [pendAt, hsid, pendingNote])
      exact hiddenSafe_set_nonPend h hsid (.inr ⟨u, hS, hnh, rfl⟩) rfl rfl hI' h.cor hg1' hg2'
        (fun nt hm hh => (List.mem_or_eq_of_mem_set hm).elim (fun m => h.hidOwn nt m hh)
          (fun he => (not_hid_odd h hsid hS (by rwa [he] at hh)).elim)) rfl
        (fun _ _ _ _ _ hv nt hm _ hid => mem_set_of_ne hgO hm fun he =>
          hnh (hidO ▸ (congrArg ACTNote.id he) ▸ hid ▸ hv.elim .inl (.inr ∘ .inl)))
  · rw [hs] at hI' hg1' hg2' ⊢
    exact hiddenSafe_set_nonPend h hsid (.inl rfl) rfl rfl hI' h.cor hg1' hg2' h.hidOwn rfl
      (fun _ _ _ _ _ _ _ m _ _ => m)
  · rw [hs] at hI' hg1' hg2' ⊢
    exact hiddenSafe_set_nonPend h hsid (.inl rfl) rfl rfl hI' h.cor hg1' hg2' h.hidOwn rfl
      (fun _ _ _ _ _ _ _ m _ _ => m)
  · rw [hs] at hI' hg1' hg2' ⊢
    exact ⟨hI', h.cor, hg1', hg2', h.hidOwn, h.chLt, h.chDisj, h.spCh, h.spOut⟩
  · have hnh : ¬ actIsHiddenNote u₁ u₂ S u := hq.elim (fun hiC hh => by
        have hlen := congrArg (fun t : ACTState n => t.spendReqs.length) hs
        simp [factOnInput, hi0, noteOf_none_of_corrupt_hid h hiC hh c] at hlen) (·.resolve_left hi0)
    rw [hs] at hI' hg1' hg2' ⊢
    have hL {k : ℕ} (hk : k < s.spendReqs.length) :
        pendAt (s.spendReqs ++ [⟨.pending u c d, i⟩]) k = pendAt s.spendReqs k := by
      simp [pendAt, List.getElem?_append_left hk]
    refine ⟨hI', h.cor, hg1', hg2', h.hidOwn, fun k hk => by simp [Nat.lt_succ_of_lt (h.chLt k hk)],
      fun k₁ h1 k₂ h2 hne v p1 p2 => h.chDisj k₁ h1 k₂ h2 hne v
        (hL (h.chLt k₁ h1) ▸ p1) (hL (h.chLt k₂ h2) ▸ p2),
      fun k hk e he => h.spCh k hk e (by rwa [List.getElem?_append_left (h.chLt k hk)] at he),
      fun k hk v hp => ?_⟩
    by_cases hlt : k < s.spendReqs.length
    · exact h.spOut k hk v (hL hlt ▸ hp)
    · simp only [pendAt, List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hp
      rcases hsub : k - s.spendReqs.length with _ | _ <;>
        simp only [hsub, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.bind_some, Option.bind_none, pendingNote, Option.some.injEq, reduceCtorEq] at hp
      exact hp ▸ hnh
private theorem hiddenSafe_onBackdoor {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    (q : ACTBackQ) : HiddenSafe mc C u₁ u₂ S (factOnBackdoor mc q s).2 := by
  have hI' := h.inv.onBackdoor q
  have hg1' := noteGuard_onBackdoor (mc := mc) h.g₁ q
  have hg2' := noteGuard_onBackdoor (mc := mc) h.g₂ q
  rcases factOnBackdoor_snd_cases mc q s with
    hs | ⟨_, _, _, _, _, hrid, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, _, chg, _, _, hsid, hf, hs⟩ | ⟨_, _, _, _, _, _, hsid, hs⟩
  · exact hs.symm ▸ h
  · rw [hs] at hI' hg1' hg2' ⊢
    exact ⟨hI', h.cor, hg1', hg2', fun nt hm hh => (List.mem_cons.mp hm).elim
        (fun he => (not_hid_even h hrid (fun _ p => ACTIssuePhase.noConfusion p)
          (by rwa [he] at hh)).elim) (fun m => h.hidOwn nt m hh), h.chLt, h.chDisj,
      fun k hk e he => ⟨(h.spCh k hk e he).1, fun v c d hp =>
        let ⟨hv, nt, hm, hr⟩ := (h.spCh k hk e he).2 v c d hp
        ⟨hv, nt, List.mem_cons_of_mem _ hm, hr⟩⟩, h.spOut⟩
  · rw [hs] at hI' hg1' hg2' ⊢
    exact ⟨hI', h.cor, hg1', hg2', h.hidOwn, h.chLt, h.chDisj, h.spCh, h.spOut⟩
  · obtain ⟨hgC, hdC, _⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
    rw [hs] at hI' hg1' hg2' ⊢
    exact hiddenSafe_set_nonPend h hsid (.inl rfl) rfl rfl hI' h.cor hg1' hg2'
      (fun nt hm hh => (List.mem_or_eq_of_mem_set hm).elim (fun m => h.hidOwn nt m hh)
        (fun he => he ▸ h.hidOwn chg (List.mem_of_getElem? hgC) (by rwa [he] at hh))) rfl
      (fun _ _ _ _ _ _ nt hm hd _ =>
        mem_set_of_ne hgC hm fun he => Bool.noConfusion (hd.symm.trans (he ▸ hdC)))
  · rw [hs] at hI' hg1' hg2' ⊢
    exact hiddenSafe_set_nonPend h hsid (.inl rfl) rfl rfl hI' h.cor hg1' hg2' h.hidOwn rfl
      (fun _ _ _ _ _ _ _ m _ _ => m)
private def erasePhase (u₁ : ℕ) : ACTSpendPhase → ACTSpendPhase
  | .pending _ c d => .pending u₁ c d | .decided r? c d => .decided r? c d
  | .finalized _ => .finalized none
private def eraseSpends (u₁ : ℕ) (S : Finset ℕ) (reqs : List (ACTSpendEntry n)) :
    List (ACTSpendEntry n) :=
  reqs.zipIdx.map fun p => if p.2 ∈ S then ⟨erasePhase u₁ p.1.phase, 0⟩ else p.1
private def eraseState (u₁ u₂ : ℕ) (S : Finset ℕ) (s : ACTState n) : ACTState n :=
  { s with spendReqs := eraseSpends u₁ S s.spendReqs, notes := s.notes.map (eraseNote u₁ u₂ S) }
private theorem getElem?_eraseSpends (reqs : List (ACTSpendEntry n)) (k : ℕ) :
    (eraseSpends u₁ S reqs)[k]? =
      reqs[k]?.map fun e => if k ∈ S then ⟨erasePhase u₁ e.phase, 0⟩ else e := by
  simp [eraseSpends, List.getElem?_zipIdx, Option.map_map, Function.comp_def]
private theorem eraseSpends_set (reqs : List (ACTSpendEntry n)) (sid : ℕ) (e : ACTSpendEntry n) :
    eraseSpends u₁ S (reqs.set sid e) =
      (eraseSpends u₁ S reqs).set sid (if sid ∈ S then ⟨erasePhase u₁ e.phase, 0⟩ else e) :=
  List.ext_getElem? fun k => by
    simp only [getElem?_eraseSpends, List.getElem?_set]
    by_cases h1 : sid = k <;> by_cases h2 : k < reqs.length <;> simp [h1, h2, eraseSpends]
private theorem eraseSpends_length (reqs : List (ACTSpendEntry n)) :
    (eraseSpends u₁ S reqs).length = reqs.length := by simp [eraseSpends]
private theorem eraseSpends_set_out {reqs : List (ACTSpendEntry n)} {sid : ℕ} (hS : sid ∉ S)
    (e : ACTSpendEntry n) : eraseSpends u₁ S (reqs.set sid e) = (eraseSpends u₁ S reqs).set sid e :=
  by simp [eraseSpends_set, hS]
private theorem eraseSpends_append (l ex : List (ACTSpendEntry n)) :
    eraseSpends u₁ S (l ++ ex) = eraseSpends u₁ S l ++
      ex.zipIdx.map fun p => if l.length + p.2 ∈ S then ⟨erasePhase u₁ p.1.phase, 0⟩ else p.1 :=
  List.ext_getElem? fun k => by
    simp only [getElem?_eraseSpends, List.getElem?_append, List.getElem?_map, List.getElem?_zipIdx,
      eraseSpends_length]
    by_cases hlt : k < l.length
    · simp [hlt]
    · simp [hlt, Option.map_map, Function.comp_def, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
private theorem eraseState_views (s : ACTState n) :
    (eraseState u₁ u₂ S s).openSpendViews = s.openSpendViews ∧
      (eraseState u₁ u₂ S s).nextPendingSpend = s.nextPendingSpend := by
  have hz : (eraseSpends u₁ S s.spendReqs).zipIdx = s.spendReqs.zipIdx.map fun p =>
      (if p.2 ∈ S then ⟨erasePhase u₁ p.1.phase, 0⟩ else p.1, p.2) := List.ext_getElem? fun k => by
    simp only [List.getElem?_zipIdx, getElem?_eraseSpends, List.getElem?_map, Nat.zero_add]
    cases s.spendReqs[k]? <;> rfl
  refine ⟨?_, ?_⟩
  · simp only [ACTState.openSpendViews, eraseState, hz, List.filterMap_map]
    exact List.filterMap_congr rfl fun ⟨⟨ph, _⟩, k⟩ _ => by
      by_cases hk : k ∈ S <;> cases ph <;> simp [hk, erasePhase]
  · simp only [ACTState.nextPendingSpend, eraseState, hz, List.findSome?_map]
    exact congrArg (List.findSome? · s.spendReqs.zipIdx) (funext fun ⟨⟨ph, _⟩, k⟩ => by
      by_cases hk : k ∈ S <;> cases ph <;> simp [hk, erasePhase])
private def eraseOnInput (mc cb : ℕ → ℕ) (S : Finset ℕ) (i : Fin (n + 1)) (x : ACTInput)
    (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  match x with
  | .spendRefund sid (some r) =>
    if i = 0 ∧ sid ∈ S ∧ r < mc s.secParam then match s.spendReqs[sid]? with
      | some ⟨.pending _ c d, _⟩ => (none, { s with
          totalGranted := s.totalGranted + r, totalSpent := s.totalSpent + d
          spendReqs := s.spendReqs.set sid ⟨.decided (some r) c d, 0⟩ })
      | _ => (none, s)
    else factOnInput mc cb i x s
  | _ => factOnInput mc cb i x s
private theorem eraseState_issuer {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s) (x : ACTInput) :
    ((factOnInput mc cb 0 x s).1, eraseState u₁ u₂ S (factOnInput mc cb 0 x s).2) =
      eraseOnInput mc cb S 0 x (eraseState u₁ u₂ S s) := by
  cases x with
  | pollPendingSpend => simp only [eraseOnInput, factOnInput, ↓reduceIte, (eraseState_views s).2]
  | issueDecide rid _ =>
    simp only [eraseOnInput, factOnInput, ↓reduceIte, eraseState]
    rcases s.issueReqs[rid]? with _ | ⟨⟨_, _⟩ | _ | _, _⟩ <;> rfl
  | spendRefund sid r? =>
    rcases r? with _ | r
    · simp only [eraseOnInput, factOnInput, ↓reduceIte, eraseState, getElem?_eraseSpends]
      rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | _ | _, _⟩ <;> by_cases hS : sid ∈ S <;>
        simp [hS, ACTState.acceptSpend, erasePhase, eraseSpends_set]
    · by_cases hr : r < mc s.secParam
      · simp only [eraseOnInput, factOnInput, true_and, hr, and_true, ↓reduceIte, decide_true,
          eraseState, getElem?_eraseSpends]
        rcases hsid : s.spendReqs[sid]? with _ | ⟨⟨u, c, d⟩ | _ | _, cl⟩ <;>
          by_cases hS : sid ∈ S <;>
          simp only [hS, ↓reduceIte, Option.map_none, Option.map_some, erasePhase]
        · obtain ⟨hcl, hp⟩ := h.spCh sid hS _ hsid
          obtain ⟨hu, nt, hm, hd, rfl, ho, rfl, hcan⟩ := hp u c d rfl
          obtain ⟨_, hf⟩ := exists_findNote h.inv.nodupIds hm hd
          have hmp := map_eraseNote_set_hid ⟨2 * sid + 1, nt.owner, nt.balance - d, r, nt.ctx,
            false⟩ (findACTNoteIdx_eq_some_spec hf).1 (hu.elim Or.inl (Or.inr ∘ Or.inl))
            (.inr (.inr ⟨sid, hS, rfl⟩))
          have hown : actOwnerOf s.corrupt cl = nt.owner := by
            simp only [actOwnerOf, h.cor, hcl, ↓reduceIte, ho]
          simp only [ACTState.acceptSpend, hown, hf, hcan, hr, decide_true, Bool.and_self,
            ↓reduceIte, resolve_eq_self_of_ch h ⟨.decided (some r) nt.ctx d, cl⟩ hS hsid rfl,
            eraseSpends_set, hS, erasePhase, hmp]
        · have hnh := h.spOut sid hS u (by simp [pendAt, hsid, pendingNote])
          simp only [ACTState.acceptSpend, findNote_map_erase s.notes _ c hnh, hr, decide_true,
            Bool.and_true]
          rcases findACTNoteIdx s.notes u (actOwnerOf s.corrupt cl) c with _ | ⟨old, _⟩
          · simp [eraseSpends_set_out hS]
          · by_cases hcan : old.canSpend (mc s.secParam) d = true <;>
              simp only [hcan, ↓reduceIte, Bool.false_eq_true]
            · simp only [Prod.mk.injEq, ACTState.mk.injEq, true_and, and_true, List.map_set,
                eraseNote_eq_self (nt := ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r,
                  c, false⟩) (not_hid_odd h hsid hS), ← eraseSpends_set_out hS]
              refine List.ext_getElem? fun k => ?_
              by_cases hkS : k ∈ S
              · rw [getElem?_eraseSpends, resolve_ch_eq h _ hS hnh hkS, resolveConflictingSpends,
                  List.getElem?_map, getElem?_eraseSpends,
                  List.getElem?_set_ne fun he : sid = k => hS (he ▸ hkS)]
                rcases s.spendReqs[k]? with _ | ⟨⟨_, _, _⟩ | _ | _, _⟩ <;>
                  simp [hkS, erasePhase, show u₁ ≠ u from fun he => hnh (.inl he.symm)]
              · simp only [getElem?_eraseSpends, resolveConflictingSpends, List.getElem?_map, hkS,
                  ↓reduceIte, Option.map_map, Function.comp_def]
            · simp [eraseSpends_set_out hS]
      · simp [eraseOnInput, factOnInput, hr, eraseState]
  | _ => rfl
private theorem eraseState_client {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s) {i : Fin (n + 1)}
    (hi : i ≠ 0) {x : ACTInput} (hq : i ∈ C ∨ ACTUnlinkPartyQuery u₁ u₂ S (i, x)) :
    ((factOnInput mc cb i x s).1, eraseState u₁ u₂ S (factOnInput mc cb i x s).2) =
      eraseOnInput mc cb S i x (eraseState u₁ u₂ S s) := by
  cases x with
  | issueReq _ _ =>
    simp only [eraseOnInput, factOnInput, hi, ↓reduceIte, eraseState]
    split_ifs <;> first | rfl | contradiction
  | pollIssue rid =>
    simp only [eraseOnInput, factOnInput, hi, ↓reduceIte, eraseState]
    rcases s.issueReqs[rid]? with _ | ⟨_ | _ | _, _⟩ <;> dsimp only
    split_ifs <;> rfl
  | pollSpend sid =>
    simp only [eraseOnInput, factOnInput, hi, ↓reduceIte, eraseState, getElem?_eraseSpends]
    rcases hsid : s.spendReqs[sid]? with _ | ⟨_ | _ | _, cl⟩ <;> by_cases hS : sid ∈ S <;>
      simp only [Option.map_none, Option.map_some, hS, ↓reduceIte, erasePhase]
    · have hci : cl ≠ i := fun he => (h.spCh sid hS _ hsid).1
        (he ▸ hq.resolve_right fun q => q.resolve_left hi hS)
      simp only [beq_false_of_ne hci, beq_false_of_ne (Ne.symm hi), Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> rfl
  | spendReq u c d =>
    have hn : (eraseState u₁ u₂ S s).noteOf i u c = s.noteOf i u c :=
      (em (actIsHiddenNote u₁ u₂ S u)).elim (fun hh => by
        rw [noteOf_none_of_corrupt_hid h (hq.resolve_right fun q => q.resolve_left hi hh) hh]
        exact congrArg (Option.map Prod.fst) (find_map_none_id hh
          (fun _ => by simp [actOwnerOf, Ne.symm hi]) (fun _ _ hne => by simp [hne])))
        (fun hh => by simp [ACTState.noteOf, eraseState, findNote_map_erase s.notes _ c hh])
    simp only [eraseOnInput, factOnInput, hi, ↓reduceIte, hn]
    simp only [eraseState]
    by_cases hc : c.length ≤ cb s.secParam <;>
      simp only [hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases s.noteOf i u c with _ | nt <;> try rfl
    by_cases hcan : nt.canSpend (mc s.secParam) d = true <;>
      simp [hcan, eraseSpends_append, eraseSpends_length,
        show s.spendReqs.length ∉ S from fun m => Nat.lt_irrefl _ (h.chLt _ m)]
  | spendRefund _ r? => cases r? <;> simp [eraseOnInput, factOnInput, hi]
  | _ => simp [eraseOnInput, factOnInput, hi]
private theorem eraseState_onBackdoor {s : ACTState n} (h : HiddenSafe mc C u₁ u₂ S s)
    (q : ACTBackQ) : ((factOnBackdoor mc q s).1, eraseState u₁ u₂ S (factOnBackdoor mc q s).2) =
      factOnBackdoor mc q (eraseState u₁ u₂ S s) := by
  cases q with
  | poll => exact congrArg (fun v => (ACTBackR.snapshot s.openIssueViews v, eraseState u₁ u₂ S s))
              (eraseState_views (u₁ := u₁) (u₂ := u₂) (S := S) s).1.symm
  | deliverIssue rid =>
    simp only [factOnBackdoor, eraseState]
    rcases hrid : s.issueReqs[rid]? with _ | ⟨_ | ⟨_, ctx, amt⟩ | _, cl⟩ <;> try rfl
    dsimp only [ACTState.settleIssue]
    split_ifs <;> try rfl
    simp [eraseNote_eq_self (nt := ⟨2 * rid, actOwnerOf s.corrupt cl, amt, 0, ctx, true⟩)
      (not_hid_even h hrid fun _ p => ACTIssuePhase.noConfusion p)]
  | deliverSpend sid =>
    have hnoneF (hh : actIsHiddenNote u₁ u₂ S (2 * sid + 1)) :
        findUndeliveredACTNoteIdx (s.notes.map (eraseNote u₁ u₂ S)) (2 * sid + 1) = none :=
      find_map_none_id hh (fun _ => rfl) fun _ _ hne => by simp [hne]
    simp only [factOnBackdoor, eraseState, getElem?_eraseSpends]
    rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_⟩, _⟩ <;>
      by_cases hS : sid ∈ S <;>
      simp only [Option.map_none, Option.map_some, hS, ↓reduceIte, erasePhase]
    · simp [ACTState.settleSpend, eraseSpends_set, hS, erasePhase]
    · simp [ACTState.settleSpend, eraseSpends_set_out hS]
    · simp only [ACTState.settleSpend, hnoneF (.inr (.inr ⟨sid, hS, rfl⟩))]
      rcases hf : findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with _ | p
      · simp [eraseSpends_set, hS, erasePhase]
      · obtain ⟨hg, -, hid⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
        have hh : actIsHiddenNote u₁ u₂ S p.1.id := hid.symm ▸ .inr (.inr ⟨sid, hS, rfl⟩)
        simp [eraseSpends_set, hS, erasePhase,
          map_eraseNote_set_hid { p.1 with delivered := true } hg hh hh]
    · by_cases h12 : 2 * sid + 1 = u₁ ∨ 2 * sid + 1 = u₂
      · have hnoneS : findUndeliveredACTNoteIdx s.notes (2 * sid + 1) = none :=
          find_zipIdx_none fun a ha _ => (em (a.id = 2 * sid + 1)).elim (fun hid => by
            simp [h12.elim (fun h1 => (h.g₁.2.2 a ha (hid.trans h1)).1)
              (fun h2 => (h.g₂.2.2 a ha (hid.trans h2)).1)]) (fun hid => by simp [hid])
        simp [ACTState.settleSpend, hnoneS, hnoneF (h12.elim .inl (.inr ∘ .inl)),
          eraseSpends_set_out hS]
      · have hnh : ¬ actIsHiddenNote u₁ u₂ S (2 * sid + 1) := fun hh => hh.elim (h12 ∘ .inl)
          (·.elim (h12 ∘ .inr) fun ⟨t, ht, _⟩ => hS (by rwa [show sid = t by omega]))
        have hfe : findUndeliveredACTNoteIdx (s.notes.map (eraseNote u₁ u₂ S)) (2 * sid + 1) =
            findUndeliveredACTNoteIdx s.notes (2 * sid + 1) :=
          find_map_erase (fun a => !a.delivered && a.id == 2 * sid + 1) fun _ ha =>
            keepNote_iff.mpr (beq_iff_eq.mp (Bool.and_elim_right ha) ▸ hnh)
        simp only [ACTState.settleSpend, hfe]
        rcases hf : findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with _ | ⟨chg, _⟩
        · simp [eraseSpends_set_out hS]
        · simp only [eraseSpends_set_out hS, List.map_set, eraseNote_eq_self
            (nt := { chg with delivered := true })
            ((findUndeliveredACTNoteIdx_eq_some_spec hf).2.2 ▸ hnh)]
private def UnlinkRel (mc : ℕ → ℕ) (C : Finset (Fin (n + 1))) (u₁ u₂ : ℕ) (S : Finset ℕ)
    (t₁ t₂ : ACTState n) : Prop :=
  HiddenSafe mc C u₁ u₂ S t₁ ∧ HiddenSafe mc C u₁ u₂ S t₂ ∧
    eraseState u₁ u₂ S t₁ = eraseState u₁ u₂ S t₂
private theorem unlink_step_in (i : Fin (n + 1)) (x : ACTInput) {t₁ t₂ : ACTState n}
    (hq : i ∈ C ∨ ACTUnlinkPartyQuery u₁ u₂ S (i, x)) (hR : UnlinkRel mc C u₁ u₂ S t₁ t₂) :
    (factOnInput mc cb i x t₁).1 = (factOnInput mc cb i x t₂).1 ∧
      UnlinkRel mc C u₁ u₂ S (factOnInput mc cb i x t₁).2 (factOnInput mc cb i x t₂).2 := by
  have he {s : ACTState n} (hs : HiddenSafe mc C u₁ u₂ S s) := if hi : i = 0 then
    hi ▸ eraseState_issuer (cb := cb) hs x else eraseState_client (cb := cb) hs hi hq
  have hp := Prod.mk.inj ((he hR.1).trans
    ((congrArg (eraseOnInput mc cb S i x) hR.2.2).trans (he hR.2.1).symm))
  exact ⟨hp.1, hiddenSafe_onInput hR.1 hq, hiddenSafe_onInput hR.2.1 hq, hp.2⟩
private theorem unlink_router_eq {α β : Type} (net : ProbOracleComp
      (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) α)
    {t₁ t₂ : ACTState n} (hR : UnlinkRel mc C u₁ u₂ S t₁ t₂)
    (k₁ k₂ : α × ACTState n → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ a s₁ s₂, UnlinkRel mc C u₁ u₂ S s₁ s₂ → k₁ (a, s₁) = k₂ (a, s₂)) :
    (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom (liftNet net) t₁ >>= k₁ =
      (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom (liftNet net) t₂ >>= k₂ :=
  corruptRouter_ideal_runFrom_intertwine_of_pure (fact n mc cb) (fact n mc cb) κ C
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => False)
    (fun _ => True) (UnlinkRel mc C u₁ u₂ S) (fun _ _ _ _ _ hf => hf.elim)
    (fun i x _ _ hi _ hr => unlink_step_in i x (.inl hi) hr) (fun bq _ _ _ hr =>
      let hp := Prod.mk.inj ((eraseState_onBackdoor hr.1 bq).trans
        ((congrArg (factOnBackdoor mc bq) hr.2.2).trans (eraseState_onBackdoor hr.2.1 bq).symm))
      ⟨hp.1, hiddenSafe_onBackdoor hr.1 bq, hiddenSafe_onBackdoor hr.2.1 bq, hp.2⟩) _
    (queriesSatisfy_liftNet (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _))
    t₁ t₂ hR k₁ k₂ hk
private theorem unlink_runFrom_eq {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    {s₁ s₂ : ACTState n} (sA : (A κ C).State) (hR₀ : UnlinkRel mc C u₁ u₂ S s₁ s₂)
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) Bool)
    (hprog : ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery u₁ u₂ S) prog) :
    (Machine.closeEval ((execMachine (fact n mc cb).toProtocol A κ C).runFrom prog (sA, s₁))).map
      Prod.fst = (Machine.closeEval ((execMachine (fact n mc cb).toProtocol A κ C).runFrom prog
      (sA, s₂))).map Prod.fst := by
  rw [← Machine.closeEval_map, ← Machine.closeEval_map, map_eq_pure_bind, map_eq_pure_bind]
  refine congrArg Machine.closeEval (Machine.runFrom_intertwine
    (execMachine (fact n mc cb).toProtocol A κ C) (execMachine (fact n mc cb).toProtocol A κ C)
    (ACTUnlinkQuery u₁ u₂ S) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ UnlinkRel mc C u₁ u₂ S p₁.2 p₂.2)
    prog hprog (sA, s₁) (sA, s₂) ⟨rfl, hR₀⟩ _ _ (fun _ _ _ _ => rfl)
    fun q ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ k₁ k₂ hq ⟨hA, hR⟩ hk => ?_)
  dsimp only at hA hR
  subst hA
  rcases q with ⟨i, x⟩ | aq
  · by_cases hi : i ∈ C
    · simp only [execMachine_handle_inl_of_mem _ _ κ C hi]
      exact hk none (a₁, t₁) (a₁, t₂) ⟨rfl, hR⟩
    · obtain ⟨ho, hR'⟩ := unlink_step_in (cb := cb) i x (.inr hq) hR
      have hs (t : ACTState n) (k : Option (ACTOutput n) × (execMachine (fact n mc cb).toProtocol
          A κ C).State → ProbOracleComp OracleSpec.empty Bool) := (congrArg (· >>= k)
        (execMachine_ideal_handle_inl_of_pure (fact n mc cb) A κ C hi x (a₁, t)
          (r := (factOnInput mc cb i x t).1) (s' := (factOnInput mc cb i x t).2) rfl)).trans
        (pure_bind _ k)
      exact (hs t₁ k₁).trans ((congrArg (fun r => k₁ (r, (a₁, _))) ho).trans
        ((hk (factOnInput mc cb i x t₂).1 (a₁, (factOnInput mc cb i x t₁).2)
          (a₁, (factOnInput mc cb i x t₂).2) ⟨rfl, hR'⟩).trans (hs t₂ k₂).symm))
  · have hr := unlink_router_eq (κ := κ) (cb := cb) (((A κ C).handle aq).run a₁) hR
      (fun y => k₁ (y.1.1, (y.1.2, y.2))) (fun y => k₂ (y.1.1, (y.1.2, y.2)))
      fun ⟨r, a'⟩ _ _ hr => hk r (a', _) (a', _) ⟨rfl, hr⟩
    exact (bind_map_left _ _ k₁).trans (hr.trans (bind_map_left _ _ k₂).symm)
private theorem hiddenSafe_append {s₀ : ACTState n} {c₁ c₂ : Fin (n + 1)} {ctx : List Bool} {d : ℕ}
    (hI : s₀.Inv mc) (hC : s₀.corrupt = C) (hc₁ : c₁ ∉ C) (hc₂ : c₂ ∉ C)
    (ha₁ : ACTSpendAdmissible mc cb s₀ c₁ u₁ ctx d)
    (ha₂ : ACTSpendAdmissible mc cb s₀ c₂ u₂ ctx d) (ex : List (ACTSpendEntry n))
    (hS : ∀ k, k ∈ S ↔ s₀.spendReqs.length ≤ k ∧ k < s₀.spendReqs.length + ex.length)
    (hfr : ∀ e ∈ s₀.spendReqs, ∀ u c d', e.phase = .pending u c d' → ¬ actIsHiddenNote u₁ u₂ S u)
    (hex : ∀ e ∈ ex, e = ⟨.pending u₁ ctx d, c₁⟩ ∨ e = ⟨.pending u₂ ctx d, c₂⟩)
    (hdisj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ∀ v, pendAt ex m₁ = some v → pendAt ex m₂ ≠ some v) :
    HiddenSafe mc C u₁ u₂ S { s₀ with spendReqs := s₀.spendReqs ++ ex } := by
  obtain ⟨_, _, nt₁, hn₁, hcan₁⟩ := ha₁
  obtain ⟨_, _, nt₂, hn₂, hcan₂⟩ := ha₂
  obtain ⟨hm₁, hd₁, hi₁, ho₁, hx₁⟩ := noteOf_spec hn₁
  obtain ⟨hm₂, hd₂, hi₂, ho₂, hx₂⟩ := noteOf_spec hn₂
  have hI' : ({ s₀ with spendReqs := s₀.spendReqs ++ ex } : ACTState n).Inv mc :=
    ⟨hI.conserves, hI.bounded, hI.nodupIds, hI.issuedFinalized, fun sid hs =>
      let ⟨e, he, hnp⟩ := hI.changeNotPending sid hs
      ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1], hnp⟩⟩
  have hg₁ : NoteGuard u₁ { s₀ with spendReqs := s₀.spendReqs ++ ex } :=
    hi₁ ▸ noteGuard_of_mem hI' hm₁ hd₁ (by simp [ho₁, actOwnerOf, hC, hc₁])
  have hg₂ : NoteGuard u₂ { s₀ with spendReqs := s₀.spendReqs ++ ex } :=
    hi₂ ▸ noteGuard_of_mem hI' hm₂ hd₂ (by simp [ho₂, actOwnerOf, hC, hc₂])
  refine ⟨hI', hC, hg₁, hg₂, fun nt hm hh => hh.elim (fun h1 => (hg₁.2.2 nt hm h1).2)
      (·.elim (fun h2 => (hg₂.2.2 nt hm h2).2) fun ⟨sid, hs, heq⟩ =>
        let ⟨_, hg, _⟩ := hI.changeNotPending sid (heq ▸ List.mem_map_of_mem hm)
        (Nat.not_lt_of_ge ((hS sid).mp hs).1 (List.getElem?_eq_some_iff.mp hg).1).elim),
    fun k hk => by simp [(hS k).mp hk], fun k₁ h1 k₂ h2 hne v p1 p2 => ?_,
    fun k hk e he => ?_, fun k hk v hp => ?_⟩
  · have l1 := ((hS k₁).mp h1).1
    have l2 := ((hS k₂).mp h2).1
    simp only [pendAt, List.getElem?_append_right l1, List.getElem?_append_right l2] at p1 p2
    exact hdisj (k₁ - s₀.spendReqs.length) (k₂ - s₀.spendReqs.length) (by omega) v p1 p2
  · rw [List.getElem?_append_right ((hS k).mp hk).1] at he
    rcases hex e (List.mem_of_getElem? he) with rfl | rfl
    · exact ⟨hc₁, fun _ _ _ hp => by
        cases hp
        exact ⟨.inl rfl, nt₁, hm₁, hd₁, hi₁, by simpa [actOwnerOf, hC, hc₁] using ho₁, hx₁, hcan₁⟩⟩
    · exact ⟨hc₂, fun _ _ _ hp => by
        cases hp
        exact ⟨.inr rfl, nt₂, hm₂, hd₂, hi₂, by simpa [actOwnerOf, hC, hc₂] using ho₂, hx₂, hcan₂⟩⟩
  · obtain ⟨e, he, hpe⟩ := Option.bind_eq_some_iff.mp hp
    have hlt : k < s₀.spendReqs.length := Nat.lt_of_not_ge fun hge =>
      hk ((hS k).mpr ⟨hge, by simpa using (List.getElem?_eq_some_iff.mp he).1⟩)
    rw [List.getElem?_append_left hlt] at he
    rcases e with ⟨⟨u, c, d'⟩ | _ | _, _⟩ <;>
      simp only [pendingNote, Option.some.injEq, reduceCtorEq] at hpe
    exact hpe ▸ hfr _ (List.mem_of_getElem? he) u c d' rfl
end Helpers
section Main
variable {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
  (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
  (C : Finset (Fin (n + 1)))

/-- **Honest-client note preservation (`fact`):** an honest client `c ∉ C`'s live note with no
pending spends stays live and unchanged across any `ACTUnlinkQuery nid nid ∅`-guarded execution
(including `0 ∈ C` and all other clients corrupted). -/
theorem execMachine_fact_honestNote_preserved {α : Type} (κ : ℕ) {c : Fin (n + 1)} (hc : c ∉ C)
    {nid : ℕ} {ctx : List Bool} {nt : ACTNote n}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    (hprog : ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery nid nid ∅) prog)
    {st₀ stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hInv : st₀.2.Inv maxCredit) (hcor : st₀.2.corrupt = C)
    (hnote : st₀.2.noteOf c nid ctx = some nt)
    (hfresh : ∀ e ∈ st₀.2.spendReqs, ∀ u c' d, e.phase = .pending u c' d → u ≠ nid) {a : α}
    (hrun : (a, stFin) ∈ (Machine.closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    stFin.2.noteOf c nid ctx = some nt := by
  obtain ⟨hm, hd, hid, ho, hctx⟩ := noteOf_spec hnote
  have hown : nt.owner = some c := by simpa [actOwnerOf, hcor, hc] using ho
  have hg : NoteGuard nid st₀.2 := hid ▸ noteGuard_of_mem hInv hm hd (by simp [hown])
  have hne {u : ℕ} (hh : actIsHiddenNote nid nid ∅ u) : u = nid := by
    simpa [actIsHiddenNote] using hh
  have hs₀ : HiddenSafe maxCredit C nid nid ∅ st₀.2 ∧ nt ∈ st₀.2.notes :=
    ⟨⟨hInv, hcor, hg, hg, fun m hm' hh => (hg.2.2 m hm' (hne hh)).2,
      fun _ hs => by simp at hs, fun _ hs => by simp at hs, fun _ hs => by simp at hs,
      fun _ _ _ hp hh => by
        obtain ⟨⟨⟨u, c', d⟩ | _ | _, _⟩, he, hpe⟩ := Option.bind_eq_some_iff.mp hp <;>
          simp only [pendingNote, Option.some.injEq, reduceCtorEq] at hpe
        exact hfresh _ (List.mem_of_getElem? he) u c' d rfl (hpe.trans (hne hh))⟩, hm⟩
  have hIn (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
      (hq : i ∈ C ∨ ACTUnlinkPartyQuery nid nid ∅ (i, x))
      (hs : HiddenSafe maxCredit C nid nid ∅ s ∧ nt ∈ s.notes) :
      HiddenSafe maxCredit C nid nid ∅ (factOnInput maxCredit ctxBound i x s).2 ∧
        nt ∈ (factOnInput maxCredit ctxBound i x s).2.notes := by
    refine ⟨hiddenSafe_onInput hs.1 hq, ?_⟩
    rcases factOnInput_snd_cases maxCredit ctxBound i x s with
      h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, sid, _, u, _, _, _, _, _, _, hsid, hf, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> try (simpa [h] using hs.2)
    obtain ⟨hgO, -, hidO, -, -⟩ := findACTNoteIdx_eq_some_spec hf
    rw [h]
    exact mem_set_of_ne hgO hs.2 fun he => hs.1.spOut sid (Finset.notMem_empty _) u
      (by simp [pendAt, hsid, pendingNote])
      (.inl (hidO.symm.trans ((congrArg ACTNote.id he).symm.trans hid)))
  have hFin := execMachine_ideal_invariant_of_mem_support_runFrom (fact n maxCredit ctxBound)
    A κ C (ACTUnlinkQuery nid nid ∅) (fun s => HiddenSafe maxCredit C nid nid ∅ s ∧ nt ∈ s.notes)
    (fun i x s hq _ hs _ hr => (PMF.mem_support_pure_iff _ _).mp hr ▸ hIn i x s (.inr hq) hs)
    (fun i x s hi hs _ hr => (PMF.mem_support_pure_iff _ _).mp hr ▸ hIn i x s (.inl hi) hs)
    (fun q s hs _ hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      refine ⟨hiddenSafe_onBackdoor hs.1 q, ?_⟩
      rcases factOnBackdoor_snd_cases maxCredit q s with
        h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, hf, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
        try (simpa [h] using hs.2)
      · rw [h]
        exact List.mem_cons_of_mem _ hs.2
      · obtain ⟨hgC, hdC, _⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
        rw [h]
        exact mem_set_of_ne hgC hs.2 fun he => Bool.noConfusion (hd.symm.trans (he ▸ hdC)))
    prog hprog hs₀ hrun
  obtain ⟨_, hf⟩ := exists_findNote hFin.1.inv.nodupIds hFin.2 hd
  simp [ACTState.noteOf, actOwnerOf, hFin.1.cor, hc, ← hid, ← hctx, ← hown, hf]

variable {Resource : Type*} (s₀ : ACTState n) (p : ACTUnlinkPair n) (z : List Bool)
  (Within : ℕ → Resource →
    (ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) → Prop)

/-- **Concrete `0`-error single-spend left-or-right unlinkability and balance hiding (`fact`):**
holds for arbitrary `ExecAdversary` `A` and `C` (including `0 ∈ C` and corrupt clients), and
possibly distinct `credit`/`refund` balances, on matched-`(ctx, debit)` admissible honest spends
with no pending spend on any hidden handle. -/
theorem fact_spendLR_indistinguishableWithin (hInv : s₀.Inv maxCredit) (hcor : s₀.corrupt = C)
    (hc₁ : p.client₁ ∉ C) (hc₂ : p.client₂ ∉ C) (hctxEq : p.ctx₁ = p.ctx₂)
    (hdebEq : p.debit₁ = p.debit₂)
    (hadm₁ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (hadm₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂)
    (hfresh : ∀ e ∈ s₀.spendReqs, ∀ u c d, e.phase = .pending u c d →
      ¬ actIsHiddenNote p.noteId₁ p.noteId₂ {s₀.spendReqs.length} u)
    (hguess : ∀ κ r g, Within κ r g → ProbOracleComp.QueriesSatisfy
      (ACTUnlinkQuery p.noteId₁ p.noteId₂ {s₀.spendReqs.length}) (g κ z s₀.spendReqs.length)) :
    Game.IndistinguishableWithin (factSpendLRGame maxCredit ctxBound A C s₀ p false z)
      (factSpendLRGame maxCredit ctxBound A C s₀ p true z) Within (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ r g hw => ?_
  have ha₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₁ p.debit₁ :=
    hctxEq ▸ hdebEq ▸ hadm₂
  have hS : ∀ k, k ∈ ({s₀.spendReqs.length} : Finset ℕ) ↔
      s₀.spendReqs.length ≤ k ∧ k < s₀.spendReqs.length + 1 := fun k => by
    simp only [Finset.mem_singleton]
    omega
  have hd (e : ACTSpendEntry n) : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ∀ v,
      pendAt [e] m₁ = some v → pendAt [e] m₂ ≠ some v := by
    rintro (_ | _) (_ | _) hne _ p1 p2 <;> simp [pendAt] at p1 p2 hne
  let e₁ : ACTSpendEntry n := ⟨.pending p.noteId₁ p.ctx₁ p.debit₁, p.client₁⟩
  let e₂ : ACTSpendEntry n := ⟨.pending p.noteId₂ p.ctx₁ p.debit₁, p.client₂⟩
  have hR : UnlinkRel maxCredit C p.noteId₁ p.noteId₂ {s₀.spendReqs.length}
      { s₀ with spendReqs := s₀.spendReqs ++ [e₁] }
      { s₀ with spendReqs := s₀.spendReqs ++ [e₂] } :=
    ⟨hiddenSafe_append hInv hcor hc₁ hc₂ hadm₁ ha₂ [e₁] hS hfresh
        (fun _ he => .inl (List.mem_singleton.mp he)) (hd e₁),
      hiddenSafe_append hInv hcor hc₁ hc₂ hadm₁ ha₂ [e₂] hS hfresh
        (fun _ he => .inr (List.mem_singleton.mp he)) (hd e₂),
      by simp [eraseState, eraseSpends_append, e₁, e₂, erasePhase]⟩
  dsimp only [factSpendLRGame]
  simp only [Bool.false_eq_true, ↓reduceIte, ← hctxEq, ← hdebEq, spendReq_snd_of_adm hadm₁,
    spendReq_snd_of_adm ha₂]
  exact congrArg _ (funext fun sA => unlink_runFrom_eq A sA hR _ (hguess κ r g hw))

/-- **Concrete `0`-error two-spend order-swap unlinkability (`fact`):** holds for arbitrary
`ExecAdversary` `A` and `C` (including `0 ∈ C` and corrupt clients) on matched-`(ctx, debit)`
admissible honest spends with no pending spend on any hidden handle. -/
theorem fact_spendSwap_indistinguishableWithin (hInv : s₀.Inv maxCredit) (hcor : s₀.corrupt = C)
    (hc₁ : p.client₁ ∉ C) (hc₂ : p.client₂ ∉ C) (hctxEq : p.ctx₁ = p.ctx₂)
    (hdebEq : p.debit₁ = p.debit₂)
    (hadm₁ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (hadm₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂)
    (hfresh : ∀ e ∈ s₀.spendReqs, ∀ u c d, e.phase = .pending u c d →
      ¬ actIsHiddenNote p.noteId₁ p.noteId₂ {s₀.spendReqs.length, s₀.spendReqs.length + 1} u)
    (hguess : ∀ κ r g, Within κ r g → ProbOracleComp.QueriesSatisfy
      (ACTUnlinkQuery p.noteId₁ p.noteId₂ {s₀.spendReqs.length, s₀.spendReqs.length + 1})
      (g κ z s₀.spendReqs.length)) :
    Game.IndistinguishableWithin (factSpendSwapGame maxCredit ctxBound A C s₀ p false z)
      (factSpendSwapGame maxCredit ctxBound A C s₀ p true z) Within (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ r g hw => ?_
  have ha₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₁ p.debit₁ :=
    hctxEq ▸ hdebEq ▸ hadm₂
  by_cases hnid : p.noteId₁ = p.noteId₂
  · obtain ⟨_, _, _, hn₁, _⟩ := hadm₁
    obtain ⟨_, _, _, hn₂, _⟩ := ha₂
    obtain ⟨hm₁, -, hi₁, ho₁, -⟩ := noteOf_spec hn₁
    obtain ⟨hm₂, -, hi₂, ho₂, -⟩ := noteOf_spec hn₂
    have hnt := List.inj_on_of_nodup_map hInv.nodupIds hm₁ hm₂ (hi₁.trans (hnid.trans hi₂.symm))
    have hcEq : p.client₁ = p.client₂ := by
      simpa [actOwnerOf, hcor, hc₁, hc₂] using
        ho₁.symm.trans ((congrArg ACTNote.owner hnt).trans ho₂)
    simp [factSpendSwapGame, hcEq, hnid, hctxEq, hdebEq]
  · let e₁ : ACTSpendEntry n := ⟨.pending p.noteId₁ p.ctx₁ p.debit₁, p.client₁⟩
    let e₂ : ACTSpendEntry n := ⟨.pending p.noteId₂ p.ctx₁ p.debit₁, p.client₂⟩
    have hS : ∀ k, k ∈ ({s₀.spendReqs.length, s₀.spendReqs.length + 1} : Finset ℕ) ↔
        s₀.spendReqs.length ≤ k ∧ k < s₀.spendReqs.length + 2 := fun k => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hd (a b : ACTSpendEntry n) (hab : pendingNote a.phase ≠ pendingNote b.phase) :
        ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ∀ v, pendAt [a, b] m₁ = some v → pendAt [a, b] m₂ ≠ some v := by
      rintro (_ | _ | _) (_ | _ | _) hne _ p1 p2 <;> simp_all [pendAt]
    have hR : UnlinkRel maxCredit C p.noteId₁ p.noteId₂
        {s₀.spendReqs.length, s₀.spendReqs.length + 1}
        { s₀ with spendReqs := s₀.spendReqs ++ [e₁, e₂] }
        { s₀ with spendReqs := s₀.spendReqs ++ [e₂, e₁] } :=
      ⟨hiddenSafe_append hInv hcor hc₁ hc₂ hadm₁ ha₂ [e₁, e₂] hS hfresh
          (fun _ he => by simpa [e₁, e₂] using he) (hd e₁ e₂ (by simp [e₁, e₂, pendingNote, hnid])),
        hiddenSafe_append hInv hcor hc₁ hc₂ hadm₁ ha₂ [e₂, e₁] hS hfresh
          (fun _ he => by simpa [e₁, e₂, or_comm] using he)
          (hd e₂ e₁ (by simp [e₁, e₂, pendingNote, Ne.symm hnid])),
        by simp [eraseState, eraseSpends_append, e₁, e₂, erasePhase]⟩
    dsimp only [factSpendSwapGame]
    simp only [Bool.false_eq_true, ↓reduceIte, ← hctxEq, ← hdebEq, spendReq_snd_of_adm hadm₁,
      spendReq_snd_of_adm ha₂]
    rw [spendReq_snd_of_adm (s := { s₀ with spendReqs := s₀.spendReqs ++ [e₁] }) ha₂,
      spendReq_snd_of_adm (s := { s₀ with spendReqs := s₀.spendReqs ++ [e₂] }) hadm₁]
    simp only [List.append_assoc, List.singleton_append]
    exact congrArg _ (funext fun sA => unlink_runFrom_eq A sA hR _ (hguess κ r g hw))
end Main
/-! ### 3. Sharp advantage-`1` unlinkability separations -/

section Separations
variable {n : ℕ}
private theorem callParty_qs (C : Finset (Fin (n + 1))) (u₁ u₂ : ℕ) (S : Finset ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (h : i ∈ C ∨ ACTUnlinkPartyQuery u₁ u₂ S (i, x)) :
    ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery u₁ u₂ S) (actCallParty C i x) := by
  by_cases hi : i ∈ C
  · simp only [actCallParty, hi, ↓reduceIte]
    exact (ProbOracleComp.QueriesSatisfy.query trivial).bind fun r => by
      cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · simp only [actCallParty, hi, ↓reduceIte]
    exact ProbOracleComp.QueriesSatisfy.query (h.resolve_left hi)
private theorem dummy_adv_of_run {mc cb : ℕ → ℕ} {C : Finset (Fin (n + 1))} {s₁ s₂ : ACTState n}
    {κ : ℕ} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) {prog : ProbOracleComp (actDummySpec n) Bool}
    (h₁ : ∃ s', (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom prog s₁ = pure (b₁, s'))
    (h₂ : ∃ s', (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom prog s₂ = pure (b₂, s')) :
    let D := dummyAdversary (n + 1) (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n))
    let run (s : ACTState n) : Game := (D κ C).init.eval.bind fun sA =>
      (Machine.closeEval ((execMachine (fact n mc cb).toProtocol D κ C).runFrom
        prog (sA, s))).map Prod.fst
    Game.advantage (run s₁) (run s₂) = 1 := by
  intro D run
  have hD {s : ACTState n} {b : Bool} {s' : (corruptRouter C ((fact n mc cb).toProtocol κ C)).State}
      (hr0 : (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom prog s = pure (b, s')) :
      run s = PMF.pure b := by
    have hr := (execMachine_dummyAdversary_runFrom (fact n mc cb).toProtocol κ C prog s).trans
      ((congrArg (Functor.map _) hr0).trans (map_pure _ _))
    refine (congrArg (fun m : PMF PUnit => m.bind fun sA => (Machine.closeEval ((execMachine
      (fact n mc cb).toProtocol D κ C).runFrom prog (sA, s))).map Prod.fst)
      (ProbComp.eval_pure _)).trans ?_
    exact (PMF.pure_bind PUnit.unit _).trans ((congrArg (PMF.map Prod.fst)
      ((congrArg Machine.closeEval hr).trans (Machine.closeEval_pure _))).trans (PMF.pure_map _ _))
  obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ := And.intro h₁ h₂
  exact (congrArg₂ Game.advantage (hD h₁) (hD h₂)).trans (Game.advantage_pure_of_ne hb)
private theorem spendLR_adv_of_adm {mc cb : ℕ → ℕ} {C : Finset (Fin (n + 1))} {s₀ : ACTState n}
    {p : ACTUnlinkPair n} {z : List Bool} {κ : ℕ}
    {g : ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec n) Bool}
    (f : Fin (n + 1) → ℕ → List Bool → ℕ → Bool)
    (hf : f p.client₁ p.noteId₁ p.ctx₁ p.debit₁ ≠ f p.client₂ p.noteId₂ p.ctx₂ p.debit₂)
    (ha₁ : ACTSpendAdmissible mc cb s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (ha₂ : ACTSpendAdmissible mc cb s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂)
    (hrun : ∀ c u ctx d, ACTSpendAdmissible mc cb s₀ c u ctx d →
      ∃ s', (corruptRouter C ((fact n mc cb).toProtocol κ C)).runFrom (g κ z s₀.spendReqs.length)
        { s₀ with spendReqs := s₀.spendReqs ++ [⟨.pending u ctx d, c⟩] } =
        pure (f c u ctx d, s')) :
    Game.advantage (factSpendLRGame mc cb (dummyAdversary (n + 1) _ _) C s₀ p false z g κ)
      (factSpendLRGame mc cb (dummyAdversary (n + 1) _ _) C s₀ p true z g κ) = 1 :=
  dummy_adv_of_run hf (spendReq_snd_of_adm ha₁ ▸ hrun _ _ _ _ ha₁)
    (spendReq_snd_of_adm ha₂ ▸ hrun _ _ _ _ ha₂)
private theorem openSpendViews_any_sid (s : ACTState n) (k : ℕ) (P : ACTSpendView → Bool) :
    (s.openSpendViews.any fun v => v.sid == k && P v) = match s.spendReqs[k]? with
      | some ⟨.pending _ c d, _⟩ => P ⟨k, c, d, none⟩
      | some ⟨.decided r? c d, _⟩ => P ⟨k, c, d, some r?⟩
      | _ => false := by
  apply Bool.eq_iff_iff.mpr
  simp only [ACTState.openSpendViews, List.any_eq_true, List.mem_filterMap, Bool.and_eq_true,
    beq_iff_eq]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, ⟨⟨⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | _, _⟩, j⟩, hj, hv⟩, rfl, hP⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
      simpa [List.mk_mem_zipIdx_iff_getElem?.mp hj] using hP
  · rcases hk : s.spendReqs[k]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | _, _⟩ <;>
      simp only [hk, Bool.false_eq_true] at h <;>
      exact ⟨_, ⟨(_, k), List.mk_mem_zipIdx_iff_getElem?.mpr hk, rfl⟩, rfl, h⟩

/-- 3-query distinguisher rejecting/delivering `sid`, then polling `target` via `actCallParty C`. -/
@[expose] def actSettleAndPollGuess (C : Finset (Fin (n + 1))) (target : Fin (n + 1)) :
    ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec n) Bool := fun _ _ sid => do
  let _ ← actCallParty C 0 (.spendRefund sid none)
  let _ ← queryAdv (.inr (.deliverSpend sid))
  return (← actCallParty C target (.pollSpend sid)).isSome

/-- 2-query distinguisher accepting `sid` (refund `0`) and polling if `sidPre` stays open. -/
@[expose] def actConflictPollGuess (C : Finset (Fin (n + 1))) (sidPre : ℕ) :
    ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec n) Bool := fun _ _ sid => do
  let _ ← actCallParty C 0 (.spendRefund sid (some 0))
  match ← queryAdv (.inr .poll) with
  | .inr (.snapshot _ sp) => return sp.any fun v => v.sid == sidPre
  | _ => return false

/-- 1-query backdoor-`poll` distinguisher checking whether `sid` exposes `(ctx₁, debit₁)`. -/
@[expose] def actViewMismatchGuess (ctx₁ : List Bool) (debit₁ : ℕ) :
    ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec n) Bool := fun _ _ sid => do
  match ← queryAdv (.inr .poll) with
  | .inr (.snapshot _ sp) =>
    return sp.any fun v => v.sid == sid && (v.ctx == ctx₁ && v.debit == debit₁)
  | _ => return false

/-- When `target ∈ C`, `actSettleAndPollGuess C target` satisfies `ACTUnlinkQuery`. -/
theorem actSettleAndPollGuess_queriesSatisfy (C : Finset (Fin (n + 1))) {target : Fin (n + 1)}
    (ht : target ∈ C) (u₁ u₂ sid κ : ℕ) (S : Finset ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery u₁ u₂ S)
      (actSettleAndPollGuess C target κ z sid) :=
  (callParty_qs C u₁ u₂ S 0 (.spendRefund sid none) (.inr trivial)).bind fun _ =>
    (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ =>
      (callParty_qs C u₁ u₂ S target (.pollSpend sid) (.inl ht)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- `actConflictPollGuess` satisfies `ACTUnlinkQuery` for every `(u₁, u₂, S)` and `C`. -/
theorem actConflictPollGuess_queriesSatisfy (C : Finset (Fin (n + 1))) (sidPre u₁ u₂ sid κ : ℕ)
    (S : Finset ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery u₁ u₂ S)
      (actConflictPollGuess C sidPre κ z sid) :=
  (callParty_qs C u₁ u₂ S 0 (.spendRefund sid (some 0)) (.inr trivial)).bind fun _ =>
    (ProbOracleComp.QueriesSatisfy.query trivial).bind fun r => by
      rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `actViewMismatchGuess` satisfies `ACTUnlinkQuery` for every `(u₁, u₂, S)`. -/
theorem actViewMismatchGuess_queriesSatisfy (ctx₁ : List Bool) (d₁ u₁ u₂ sid κ : ℕ)
    (S : Finset ℕ) (z : List Bool) : ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery u₁ u₂ S)
      (actViewMismatchGuess (n := n) ctx₁ d₁ κ z sid) :=
  (ProbOracleComp.QueriesSatisfy.query trivial).bind fun r => by
    rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

variable (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (s₀ : ACTState n)
  (p : ACTUnlinkPair n) (z : List Bool) (κ : ℕ)

/-- **Sharp `pollSpend` and corrupt-client break on `factSpendLRGame`:** for `p.client₁ ≠ p.client₂`
(honest `pollSpend` break if `p.client₂ ∉ C`; `ACTUnlinkQuery`-admissible corrupt-client break if
`p.client₂ ∈ C`; any `0 ∈ C` or `0 ∉ C`), `actSettleAndPollGuess C p.client₂` has advantage `1`. -/
theorem fact_spendLR_poll_advantage_eq_one (hne : p.client₁ ≠ p.client₂)
    (hadm₁ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (hadm₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂) :
    Game.advantage (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p false z
        (actSettleAndPollGuess C p.client₂) κ)
      (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p true z
        (actSettleAndPollGuess C p.client₂) κ) = 1 := by
  refine spendLR_adv_of_adm (fun c _ _ _ => c == p.client₂) (by simp [hne]) hadm₁ hadm₂
    fun c u ctx d _ => ?_
  have hlt : s₀.spendReqs.length <
      (s₀.spendReqs ++ [ACTSpendEntry.mk (.pending u ctx d) c]).length := by simp
  dsimp only [actSettleAndPollGuess]
  rw [router_callParty_bind, router_back_bind, router_callParty_bind]
  simp only [factOnInput, factOnBackdoor, ACTState.acceptSpend, ACTState.settleSpend, ↓reduceIte,
    List.getElem?_concat_length, List.set_set, List.getElem?_set_self hlt, hadm₂.1]
  by_cases h : c = p.client₂ <;>
    simp only [h, beq_self_eq_true, beq_false_of_ne, ↓reduceIte, Bool.false_eq_true,
      Option.isSome_some, Option.isSome_none, ne_eq, not_false_eq_true] <;>
    exact ⟨_, Machine.runFrom_pure _ _ _⟩

/-- **Sharp freshness boundary on `factSpendLRGame`:** a pre-existing pending spend `sidPre` on
`p.noteId₁` (with `p.noteId₁ ≠ p.noteId₂`) gives `actConflictPollGuess C sidPre` advantage `1`. -/
theorem fact_spendLR_conflict_advantage_eq_one (sidPre : ℕ) {ctxPre : List Bool} {dPre : ℕ}
    {clPre : Fin (n + 1)} (hnid : p.noteId₁ ≠ p.noteId₂)
    (hpre : s₀.spendReqs[sidPre]? = some ⟨.pending p.noteId₁ ctxPre dPre, clPre⟩)
    (hadm₁ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (hadm₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂) :
    Game.advantage (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p false z
        (actConflictPollGuess C sidPre) κ)
      (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p true z
        (actConflictPollGuess C sidPre) κ) = 1 := by
  have hLt := (List.getElem?_eq_some_iff.mp hpre).1
  refine spendLR_adv_of_adm (fun _ u _ _ => !(p.noteId₁ == u)) (by simp [hnid]) hadm₁ hadm₂
    fun c u ctx d ⟨_, _, _, hn, hcan⟩ => ?_
  obtain ⟨⟨_, _⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hn
  have h0lt : 0 < maxCredit s₀.secParam :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true hcan).1
  dsimp only [actConflictPollGuess]
  rw [router_callParty_bind, router_back_bind]
  simp only [factOnInput, factOnBackdoor, ACTState.acceptSpend, ↓reduceIte, h0lt, decide_true,
    List.getElem?_concat_length, hf, hcan, Bool.and_self]
  have hany (t : ACTState n) : (t.openSpendViews.any fun v => v.sid == sidPre) =
      match t.spendReqs[sidPre]? with
      | some ⟨.pending _ _ _, _⟩ | some ⟨.decided _ _ _, _⟩ => true | _ => false := by
    simpa using openSpendViews_any_sid t sidPre (fun _ => true)
  rw [hany]
  simp only [resolveConflictingSpends, List.getElem?_map, List.getElem?_set_ne (Nat.ne_of_gt hLt),
    List.getElem?_append_left hLt, hpre, Option.map_some]
  by_cases hu : p.noteId₁ = u <;>
    simp only [hu, beq_self_eq_true, beq_false_of_ne, ↓reduceIte, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, ne_eq, not_false_eq_true] <;>
    exact ⟨_, Machine.runFrom_pure _ _ _⟩

/-- **Sharp matched-`(ctx, debit)` boundary on `factSpendLRGame`:** whenever `p.ctx₁ ≠ p.ctx₂` or
`p.debit₁ ≠ p.debit₂`, `actViewMismatchGuess` achieves exact advantage `1`. -/
theorem fact_spendLR_mismatch_advantage_eq_one (hmis : p.ctx₁ ≠ p.ctx₂ ∨ p.debit₁ ≠ p.debit₂)
    (hadm₁ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₁ p.noteId₁ p.ctx₁ p.debit₁)
    (hadm₂ : ACTSpendAdmissible maxCredit ctxBound s₀ p.client₂ p.noteId₂ p.ctx₂ p.debit₂) :
    Game.advantage (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p false z
        (actViewMismatchGuess p.ctx₁ p.debit₁) κ)
      (factSpendLRGame maxCredit ctxBound (dummyAdversary (n + 1) _ _) C s₀ p true z
        (actViewMismatchGuess p.ctx₁ p.debit₁) κ) = 1 := by
  refine spendLR_adv_of_adm (fun _ _ ctx d => ctx == p.ctx₁ && d == p.debit₁) (by
    simp only [beq_self_eq_true, Bool.and_self, ne_eq]
    intro h
    exact hmis.elim (fun hc => hc (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h.symm).1).symm)
      (fun hd => hd (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h.symm).2).symm))
    hadm₁ hadm₂ fun _ _ _ _ _ => ?_
  dsimp only [actViewMismatchGuess]
  rw [router_back_bind]
  simp only [factOnBackdoor, openSpendViews_any_sid, List.getElem?_concat_length]
  exact ⟨_, Machine.runFrom_pure _ _ _⟩
end Separations

/-! ### 4. Inline boundary, non-vacuity, and negative-separation checks -/

private def exState (C : Finset (Fin 4)) (sp : List (ACTSpendEntry 3)) : ACTState 3 :=
  { secParam := 0, corrupt := C, totalGranted := 11, spendReqs := sp
    issueReqs := [⟨.finalized (some 0), 1⟩, ⟨.finalized (some 2), 2⟩]
    notes := [⟨0, actOwnerOf C 1, 2, 0, [], true⟩, ⟨2, actOwnerOf C 2, 9, 0, [], true⟩] }
private theorem exState_inv (C : Finset (Fin 4)) (sp : List (ACTSpendEntry 3)) :
    (exState C sp).Inv (fun _ => 10) := by
  have hm {x : ℕ} (h : x ∈ (exState C sp).notes.map ACTNote.id) : x = 0 ∨ x = 2 := by
    simpa [exState] using h
  refine ⟨rfl, by simp [exState, ACTNote.InRange], by simp [exState], fun r hr => ?_,
    fun _ hs => by rcases hm hs with _ | _ <;> omega⟩
  rcases hm hr with h | h
  · exact ⟨⟨.finalized (some 0), 1⟩, some 0, by simp [exState, show r = 0 by omega], rfl⟩
  · exact ⟨⟨.finalized (some 2), 2⟩, some 2, by simp [exState, show r = 1 by omega], rfl⟩
private theorem exAdm (C : Finset (Fin 4)) (sp : List (ACTSpendEntry 3)) {d : ℕ} (hd : d ≤ 2) :
    ACTSpendAdmissible (fun _ => 10) (fun _ => 4) (exState C sp) 1 0 [] d ∧
      ACTSpendAdmissible (fun _ => 10) (fun _ => 4) (exState C sp) 2 2 [] d := by
  refine ⟨⟨by decide, Nat.zero_le _, ⟨0, actOwnerOf C 1, 2, 0, [], true⟩, ?_, ?_⟩,
    ⟨by decide, Nat.zero_le _, ⟨2, actOwnerOf C 2, 9, 0, [], true⟩, ?_, ?_⟩⟩ <;>
    simp [exState, ACTState.noteOf, findACTNoteIdx, ACTNote.canSpend, ACTNote.balance] <;> omega
private noncomputable abbrev exAdv (C : Finset (Fin 4)) (sp : List (ACTSpendEntry 3))
    (p : ACTUnlinkPair 3) (g : ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec 3) Bool) :=
  let f b := factSpendLRGame (fun _ => 10) (fun _ => 4) (dummyAdversary 4 _ _) C (exState C sp) p b
  Game.advantage (f false [] g 0) (f true [] g 0)
-- Non-vacuity of LR and swap unlinkability (balances 2 vs. 9, C = {0, 3}) vs. honest pollSpend.
private example :
    let p : ACTUnlinkPair 3 := ⟨1, 0, [], 1, 2, 2, [], 1⟩
    let D := dummyAdversary 4 (RoutedNetQ 4 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 3) (ACTBackR 3))
    let s := exState {0, 3} []
    Game.IndistinguishableWithin (factSpendLRGame (fun _ => 10) (fun _ => 4) D {0, 3} s p false [])
        (factSpendLRGame (fun _ => 10) (fun _ => 4) D {0, 3} s p true [])
        (fun κ (_ : Unit) g => ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery 0 2 {0}) (g κ [] 0))
        (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (factSpendSwapGame (fun _ => 10) (fun _ => 4) D {0, 3} s p false [])
        (factSpendSwapGame (fun _ => 10) (fun _ => 4) D {0, 3} s p true [])
        (fun κ (_ : Unit) g => ProbOracleComp.QueriesSatisfy (ACTUnlinkQuery 0 2 {0, 1}) (g κ [] 0))
        (fun _ _ => 0) ∧ exAdv {0, 3} [] p (actSettleAndPollGuess {0, 3} 2) = 1 :=
  let ha := exAdm {0, 3} [] (d := 1) (by decide)
  ⟨fact_spendLR_indistinguishableWithin _ _ _ _ _ _ [] _ (exState_inv _ []) rfl (by decide)
      (by decide) rfl rfl ha.1 ha.2 (fun _ h => nomatch h) (fun _ _ _ hw => hw),
    fact_spendSwap_indistinguishableWithin _ _ _ _ _ _ [] _ (exState_inv _ []) rfl (by decide)
      (by decide) rfl rfl ha.1 ha.2 (fun _ h => nomatch h) (fun _ _ _ hw => hw),
    fact_spendLR_poll_advantage_eq_one _ _ _ _ _ [] 0 (by decide) ha.1 ha.2⟩
-- Non-vacuity of the three `ACTUnlinkQuery`-admissible advantage-1 breaks on valid states.
private example :
    let p : ACTUnlinkPair 3 := ⟨1, 0, [], 1, 2, 2, [], 1⟩
    let sp : List (ACTSpendEntry 3) := [⟨.pending 0 [] 1, 1⟩]
    (exState {0} sp).Inv (fun _ => 10) ∧ exAdv {0, 2} [] p (actSettleAndPollGuess {0, 2} 2) = 1 ∧
      exAdv {0} sp p (actConflictPollGuess {0} 0) = 1 ∧
      exAdv {0} [] ⟨1, 0, [], 1, 2, 2, [], 2⟩ (actViewMismatchGuess [] 1) = 1 :=
  ⟨exState_inv _ _, fact_spendLR_poll_advantage_eq_one _ _ _ _ _ [] 0 (by decide)
      (exAdm _ _ (by decide)).1 (exAdm _ _ (by decide)).2,
    fact_spendLR_conflict_advantage_eq_one _ _ _ _ _ [] 0 0 (by decide) rfl
      (exAdm _ _ (by decide)).1 (exAdm _ _ (by decide)).2,
    fact_spendLR_mismatch_advantage_eq_one _ _ _ _ _ [] 0 (.inr (by decide))
      (exAdm _ _ (by decide)).1 (exAdm _ _ (by decide)).2⟩
-- Hidden change-note `spendReq` probe on `2 * sid + 1` achieves advantage 1 after `deliverSpend`.
private example :
    let probe : ℕ → List Bool → ℕ → ProbOracleComp (actDummySpec 3) Bool := fun _ _ sid => do
      let _ ← actCallParty {0} 0 (.spendRefund sid (some 0))
      let _ ← queryAdv (.inr (.deliverSpend sid))
      return (← actCallParty {0} 1 (.spendReq (2 * sid + 1) [] 0)).isSome
    exAdv {0} [] ⟨1, 0, [], 1, 2, 2, [], 1⟩ probe = 1 := by
  intro probe
  apply dummy_adv_of_run (b₁ := true) (b₂ := false) Bool.false_ne_true.symm <;>
    (dsimp only [probe]
     rw [router_callParty_bind, router_back_bind, router_callParty_bind]
     exact ⟨_, Machine.runFrom_pure _ _ _⟩)
-- Negative witness for `factSpendSwapGame`: mismatched debits (1 vs. 2) leak submission order.
private example :
    Game.advantage
      (factSpendSwapGame (fun _ => 10) (fun _ => 4) (dummyAdversary 4 _ _) {0} (exState {0} [])
        ⟨1, 0, [], 1, 2, 2, [], 2⟩ false [] (actViewMismatchGuess [] 1) 0)
      (factSpendSwapGame (fun _ => 10) (fun _ => 4) (dummyAdversary 4 _ _) {0} (exState {0} [])
        ⟨1, 0, [], 1, 2, 2, [], 2⟩ true [] (actViewMismatchGuess [] 1) 0) = 1 := by
  apply dummy_adv_of_run (b₁ := true) (b₂ := false) Bool.false_ne_true.symm <;>
    (dsimp only [actViewMismatchGuess]
     rw [router_back_bind]
     exact ⟨_, Machine.runFrom_pure _ _ _⟩)

end Cslib.Crypto.Protocols.UC
end
