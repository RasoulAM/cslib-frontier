/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.RealExec
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSigConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Unauthenticated-Network Impossibility for `fsyncSig`

This module proves original concrete quantitative trade-offs and statistical call-bounded UC
impossibility theorems against `fsyncSig n sender rounds M`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean`) for any plain-model `n`-party
unauthenticated-network protocol `PlainSyncSigProtocol` (`Defs.lean`) without PKI, CRS, or shared
setup.

## Impersonation and active MITM substitution attacks

Given an honest sender `sender : Fin n`, a distinct honest recipient `recv : Fin n`
(`recv != sender`), and any passive multi-party schedule `sched`:

1. **Real-world equivalence (`RealExec.lean`).** Both peer impersonation (`forgeSyncSigEnv`) and
   active MITM message substitution (`mitmSyncSigEnv`, which activates honest `sender` with
   `m0 kappa != m1 kappa` and all other peers `i notin {sender, recv}` with `empty` so `fsyncSig`
   can legitimately advance rounds) achieve exact real-world output distribution `P.acceptGame`
   for any corruption set `C` with `recv notin C` (in particular `C = empty`).
2. **Zero ideal forgery via `fsyncSigMonitor` (`SyncSigConcrete.lean`).** Against `fsyncSig` with
   any simulator `Sim` (even computationally unbounded) at any `C` with `sender notin C`,
   `m notin s.sig.signed sender` is preserved across all adversary and non-sender steps (and across
   round-`0` signing of `m0 != m1` for `mitmSyncSigEnv`). Reusing `fsyncSigMonitor`,
   `exec_fsyncSigMonitor_eq`, and `syncSigEventGame_eq_pure_false` from `SyncSigConcrete.lean`,
   any `hasInboxMsg` hit at `recv` forces `recv notin C` and triggers `.senderForgery` (round `0`
   inboxes are empty by definition), forcing `PMF.pure false`.

## Contrast with PKI/authenticated-network realization

When EUF-CMA signatures and the authenticated synchronous network hybrid `fSyncNet` are available
(`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean`),
`syncSig_emulatesOn_fsyncSig_admissible` computationally realizes `fsyncSig`. Without PKI/CRS/setup
over an unauthenticated network, even multi-round handshakes and multi-hop relays cannot prevent
impersonation or MITM substitution against an honest recipient.

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeSyncSigEnv`), and `TypedPush` counts only external queries
  (`isExtQueryBounded_forgeSyncSigEnv`).
- Simulators receive the static corruption set `C` and are fixed before the environment is chosen;
  environment-dependent simulators are not covered.
- `PlainSyncSigProtocol.toProtocol` uses `Vector S n` state without `Function.update` closure
  chaining and never overwrites honest party outputs.
- Closed non-vacuous `private example` witnesses instantiate a 3-party 2-hop relay protocol
  (`acceptProb = 1`, refuting `Realizes`), a fractional 2-party protocol (`0 < acceptProb = 1/2
  < 1`, refuting `EmulatesDummyWithin` at error `1/4` and exercising active MITM substitution), a
  rejecting protocol (`acceptProb = 0`), and a random-nonce handshake protocol with a self-relay
  boundary step (`.relay recv recv`).

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false`,
  `eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false`: exact ideal `PMF.pure false` laws against
  `fsyncSig` for every simulator `Sim` (even unbounded) whenever `sender notin C`.
* `Cslib.Crypto.Protocols.UC.SyncSig.advantage_forgeSyncSigEnv_eq_acceptProb`,
  `advantage_mitmSyncSigEnv_eq_acceptProb`, `not_emulatesDummyWithin_fsyncSig`,
  `not_realizesWithin_fsyncSig`, `not_realizes_fsyncSig`: exact quantitative advantage identities
  and concrete/asymptotic statistical UC impossibility against `fsyncSig`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  Section 4 (pp. 661-663), synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and unauthenticated-network setup limitations.
-/

namespace Cslib.Crypto.Protocols.UC.SyncSig

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Ideal-world zero forgery and MITM impossibility via `fsyncSigMonitor` -/

private theorem syncSigMonitorState_input_ne_preserves_notSigned {n : ℕ} {M : Type} [DecidableEq M]
    {sender i : Fin n} (hi : i ≠ sender) (rounds : ℕ) (x : SyncSigIn n M)
    {s : SyncSigMonitorState n M} {m : M} (hnot : m ∉ s.sig.signed sender) :
    m ∉ (SyncSigMonitorState.input sender rounds i x s).2.sig.signed sender := by
  cases x with
  | readInbox => exact hnot
  | sendRound _ _ =>
    dsimp only [SyncSigMonitorState.input, SyncSigState.onInput]
    split_ifs
    · simpa [Function.update_of_ne hi.symm] using hnot
    · exact hnot

private theorem fsyncSigMonitor_adv_preserves_notSigned {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} (hS : sender ∉ C) (m : M) (aq : AdvQ)
    (st st' : (execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).State)
    {r : AdvR}
    (hstep : (r, st') ∈ (Machine.closeEval
      (((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).handle
        (.inr aq)).run st)).support)
    (hnot : m ∉ st.2.sig.signed sender) :
    m ∉ st'.2.sig.signed sender := by
  rw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hstep
  obtain ⟨⟨_, sF''⟩, hz, heq⟩ := hstep
  rw [← (Prod.mk.inj heq).2]
  refine corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom
    (F := fsyncSigMonitor n sender rounds M) κ C (fun s => m ∉ s.sig.signed sender)
    (fun i x s hi h _ hm => by
      cases (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hm)
      exact syncSigMonitorState_input_ne_preserves_notSigned (fun he : i = sender => hS (he ▸ hi))
        rounds x h)
    (fun bq s h _ hm => by
      cases (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hm)
      cases bq <;> dsimp [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor] <;>
        first | exact h | (split_ifs <;> exact h))
    _ hnot hz

private theorem fsyncSigMonitor_party_ne_preserves_notSigned {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (m : M) {i : Fin n} (hi : i ≠ sender) (x : SyncSigIn n M)
    (st st' : (execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).State)
    {r : Option (SyncSigOut n M)}
    (hstep : (r, st') ∈ (Machine.closeEval
      (((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).handle
        (.inl (i, x))).run st)).support)
    (hnot : m ∉ st.2.sig.signed sender) :
    m ∉ st'.2.sig.signed sender := by
  by_cases hiC : i ∈ C
  · simp only [execMachine_handle_inl_of_mem _ _ _ _ hiC, StateT.run_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hnot
  · obtain ⟨sF', hF, -, hst'⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem hiC hstep
    have hFeq := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hF))
    rw [hst', hFeq.2]
    exact syncSigMonitorState_input_ne_preserves_notSigned hi rounds x hnot

private theorem mem_support_runFrom_optSample {ιE S β α : Type}
    {E : ιE → Type} (Mch : Machine OracleSpec.empty E) {n : ℕ} (l : Vector (Option S) n)
    (p : Fin n) (step : S → ProbComp β) (k : β → ProbOracleComp E α)
    (f : ProbOracleComp E α) (st st' : Mch.State) {res : α}
    (h : (res, st') ∈ (Machine.closeEval (Mch.runFrom
      (match l[p] with | some s => ProbOracleComp.sample (step s) >>= k | none => f) st)).support) :
    (∃ s b, l[p] = some s ∧ (res, st') ∈ (Machine.closeEval (Mch.runFrom (k b) st)).support) ∨
      (l[p] = none ∧ (res, st') ∈ (Machine.closeEval (Mch.runFrom f st)).support) := by
  cases hlp : l[p] with
  | none =>
    rw [hlp] at h
    exact Or.inr ⟨rfl, h⟩
  | some s =>
    rw [hlp, Machine.closeEval_runFrom_sample_bind] at h
    supp_cases h with ⟨b, _, hb⟩
    exact Or.inl ⟨s, b, rfl, hb⟩

private theorem fsyncSigMonitor_runForgeSched_preserves_notSigned {n : ℕ} {M S Msg : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    (κ : ℕ) {C : Finset (Fin n)} (hS : sender ∉ C) {recv : Fin n} (hneq : recv ≠ sender)
    (m : M) (sched : List (SyncSigSchedStep n M)) (localSt : Vector (Option S) n)
    (st st' : (execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).State)
    {localSt' : Vector (Option S) n}
    (hmem : (localSt', st') ∈ (Machine.closeEval
      ((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).runFrom
        (runForgeSched P κ recv sched localSt) st)).support)
    (hnot : m ∉ st.2.sig.signed sender) :
    m ∉ st'.2.sig.signed sender := by
  induction sched generalizing localSt st with
  | nil =>
    rw [runForgeSched, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hmem)).2 ▸ hnot
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      dsimp only [runForgeSched] at hmem
      by_cases hi : i = recv
      · simp only [hi, ↓reduceIte] at hmem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
        supp_cases hmem with ⟨⟨_, st1⟩, hstep, hmem⟩
        exact ih localSt st1 hmem
          (fsyncSigMonitor_party_ne_preserves_notSigned sender rounds Sim κ C m hneq x st st1
            hstep hnot)
      · simp only [hi, ↓reduceIte] at hmem
        rcases mem_support_runFrom_optSample _ localSt i _ _ _ st st' hmem with
          ⟨_, ⟨_, s'⟩, _, hmem⟩ | ⟨_, hmem⟩
        · exact ih (localSt.set i (some s')) st hmem hnot
        · exact ih localSt st hmem hnot
    | relay src dst =>
      let Mch := execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C
      have hdeliver (l₁ : Vector (Option S) n) (s₁ : Mch.State) (msg : Msg)
          (hdmem : (localSt', st') ∈ (Machine.closeEval (Mch.runFrom
            (if dst = recv then do
               let _ ← queryAdv (.inr (.deliver src recv msg))
               runForgeSched P κ recv rest l₁
             else match l₁[dst] with
               | some sDst => do
                 let sDst' ← ProbOracleComp.sample (P.recv κ dst src msg sDst)
                 runForgeSched P κ recv rest (l₁.set dst (some sDst'))
               | none => runForgeSched P κ recv rest l₁) s₁)).support)
          (hdnot : m ∉ s₁.2.sig.signed sender) : m ∉ st'.2.sig.signed sender := by
        by_cases hdst : dst = recv
        · simp only [hdst, ↓reduceIte] at hdmem
          rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hdmem
          supp_cases hdmem with ⟨⟨_, s₂⟩, hstep2, hdmem⟩
          exact ih l₁ s₂ hdmem
            (fsyncSigMonitor_adv_preserves_notSigned sender rounds Sim κ hS m _ s₁ s₂ hstep2 hdnot)
        · simp only [hdst, ↓reduceIte] at hdmem
          rcases mem_support_runFrom_optSample _ l₁ dst _ _ _ s₁ st' hdmem with
            ⟨_, sDst', _, hdmem⟩ | ⟨_, hdmem⟩
          · exact ih (l₁.set dst (some sDst')) s₁ hdmem hdnot
          · exact ih l₁ s₁ hdmem hdnot
      dsimp only [runForgeSched] at hmem
      by_cases hsrc : src = recv
      · subst hsrc
        simp only [↓reduceIte] at hmem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
        supp_cases hmem with ⟨⟨r, st1⟩, hstep, hmem⟩
        have hnot1 := fsyncSigMonitor_adv_preserves_notSigned sender rounds Sim κ hS m _ st st1
          hstep hnot
        rcases r with _ | (_ | msg) <;>
          first | exact ih localSt st1 hmem hnot1 | exact hdeliver localSt st1 _ hmem hnot1
      · simp only [hsrc, ↓reduceIte] at hmem
        rcases mem_support_runFrom_optSample _ localSt src _ _ _ st st' hmem with
          ⟨_, ⟨_ | msg, sSrc'⟩, _, hmem⟩ | ⟨_, hmem⟩
        · exact ih (localSt.set src (some sSrc')) st hmem hnot
        · exact hdeliver (localSt.set src (some sSrc')) st msg hmem hnot
        · exact ih localSt st hmem hnot

private theorem fsyncSigMonitor_activatePeersRound0_preserves_notSigned {n : ℕ} {M Msg : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    (κ : ℕ) (C : Finset (Fin n)) {m₀ m₁ : M} (hm : m₀ ≠ m₁) (ps : List (Fin n))
    (st st' : (execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).State)
    (hmem : ((), st') ∈ (Machine.closeEval
      ((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).runFrom
        (activatePeersRound0 (Msg := Msg) sender m₀ ps) st)).support)
    (hnot : m₁ ∉ st.2.sig.signed sender) :
    m₁ ∉ st'.2.sig.signed sender := by
  induction ps generalizing st with
  | nil =>
    rw [activatePeersRound0, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hmem)).2 ▸ hnot
  | cons i rest ih =>
    dsimp only [activatePeersRound0] at hmem
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
    supp_cases hmem with ⟨⟨_, st1⟩, hstep, hmem⟩
    refine ih st1 hmem ?_
    by_cases hi : i = sender
    · subst hi
      rw [ite_eq_left rfl] at hstep
      by_cases hiC : i ∈ C
      · simp only [execMachine_handle_inl_of_mem _ _ _ _ hiC, StateT.run_pure,
          Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        exact hstep.2 ▸ hnot
      · obtain ⟨sF', hF, -, hst1⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem hiC hstep
        have hFeq : sF' = (SyncSigMonitorState.input i rounds i
            (.sendRound 0 {{ msg := m₀, signers := [i] }}) st.2).2 :=
          (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hF))).2
        rw [hst1, hFeq]
        dsimp only [SyncSigMonitorState.input, SyncSigState.onInput]
        split_ifs
        · simp only [Function.update_self, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_singleton, not_or]
          refine ⟨?_, hnot⟩
          rintro ⟨ch, ⟨rfl, _⟩, heq⟩
          exact hm heq
        · exact hnot
    · exact fsyncSigMonitor_party_ne_preserves_notSigned sender rounds Sim κ C m₁ hi _ st st1
        hstep hnot

private theorem fsyncSigMonitor_readInbox_forgery_of_hasInboxMsg {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} {recv : Fin n} (m : M)
    (st st' : (execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).State)
    (hnot : m ∉ st.2.sig.signed sender) {b : Bool}
    (hmem : (b, st') ∈ (Machine.closeEval
      ((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).runFrom
        (do let out ← queryParty recv .readInbox; pure (hasInboxMsg m out)) st)).support)
    (hb : b = true) :
    st'.2.senderForgery = true := by
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
  supp_cases hmem with ⟨⟨out, st1⟩, hstep, hmem⟩
  rw [Machine.runFrom_pure, Machine.closeEval_pure] at hmem
  obtain ⟨hbeq, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hmem)
  by_cases hR : recv ∈ C
  · simp only [execMachine_handle_inl_of_mem _ _ _ _ hR, StateT.run_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    have hout : hasInboxMsg m none = true := hstep.1 ▸ hbeq.symm.trans hb
    simp [hasInboxMsg] at hout
  · obtain ⟨sF', hF, -, hst1⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem hR hstep
    have hFeq := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hF))
    rw [hst1, hFeq.2]
    have hout : hasInboxMsg m out = true := hbeq.symm.trans hb
    rw [hFeq.1] at hout
    dsimp only [SyncSigMonitorState.input, SyncSigState.onInput, hasInboxMsg] at hout ⊢
    rw [decide_eq_true_eq] at hout
    obtain ⟨ch, hch, hmsg⟩ := hout
    by_cases hr0 : st.2.sig.currentRound = 0
    · simp [hr0] at hch
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨Nat.pos_of_ne_zero hr0, ch, hch, hmsg ▸ hnot⟩

private theorem eval_exec_fsyncSig_eq_pure_false_of_monitor_forgery {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    {C : Finset (Fin n)} (hS : sender ∉ C)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool)
    (hflag : ∀ st₀ ∈ (execMachine (fsyncSigMonitor n sender rounds M).toProtocol
        Sim κ C).init.eval.support,
      ∀ y ∈ (Machine.closeEval
        ((execMachine (fsyncSigMonitor n sender rounds M).toProtocol Sim κ C).runFrom
          (Z κ z) st₀)).support,
      y.1 = true → y.2.2.senderForgery = true) :
    (exec (fsyncSig n sender rounds M).toProtocol Sim C Z κ z).eval = PMF.pure false := by
  rw [← exec_fsyncSigMonitor_eq, exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    Probability.PMF.map_eq_pure_iff.mpr fun y hy => ?_
  cases hb : y.1
  · rfl
  · exfalso
    have hsf := hflag st₀ hst₀ y hy hb
    have hzero := syncSigEventGame_eq_pure_false sender rounds .senderForgery Sim
      (fun _ => hS) z Z κ
    have hmem : true ∈ (syncSigEventGame sender rounds .senderForgery Sim C z Z κ).support :=
      (PMF.mem_support_bind_iff ..).mpr ⟨st₀, hst₀,
        (PMF.mem_support_map_iff ..).mpr ⟨y, hy, hsf⟩⟩
    simp [hzero] at hmem

/-- Exact ideal-world distribution: against `fsyncSig n sender rounds M` at any corruption set `C`
with `sender notin C` (in particular `C = empty`), every simulator `Sim` (even computationally
unbounded) makes `forgeSyncSigEnv` output `false` with probability `1`. Reuses `fsyncSigMonitor`,
`exec_fsyncSigMonitor_eq`, and `syncSigEventGame_eq_pure_false` from `SyncSigConcrete.lean`. -/
public theorem eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false {n : ℕ} {M S Msg : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fsyncSig n sender rounds M).toProtocol Sim C
        (forgeSyncSigEnv P recv sched m) κ z).eval =
      PMF.pure false := by
  refine eval_exec_fsyncSig_eq_pure_false_of_monitor_forgery sender rounds Sim hS _ κ z
    fun st₀ hst₀ y hy hb => ?_
  have hinit := mem_support_execMachine_ideal_init_of_pure
    (F := fsyncSigMonitor n sender rounds M) rfl hst₀
  have hnot₀ : m κ ∉ st₀.2.sig.signed sender := by simp [hinit]
  dsimp only [forgeSyncSigEnv] at hy
  rw [Machine.closeEval_runFrom_sample_bind] at hy
  supp_cases hy with ⟨localSt, _, hy⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hy
  supp_cases hy with ⟨⟨_, st1⟩, hsched, hy⟩
  have hnot1 := fsyncSigMonitor_runForgeSched_preserves_notSigned sender rounds P Sim κ hS hneq
    (m κ) (sched κ) localSt st₀ st1 hsched hnot₀
  exact fsyncSigMonitor_readInbox_forgery_of_hasInboxMsg sender rounds Sim κ (m κ) st1 y.2
    hnot1 hy hb

/-- Exact ideal-world MITM distribution: even when honest `sender` signs `m0 kappa != m1 kappa` in
round `0` and all other peers `i notin {sender, recv}` submit round `0`, every simulator `Sim`
(even unbounded) makes `mitmSyncSigEnv` output `false` with probability `1` against `fsyncSig`
whenever `sender notin C`. -/
public theorem eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false {n : ℕ} {M S Msg : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : ℕ → List (SyncSigSchedStep n M))
    (m₀ m₁ : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C) (κ : ℕ) (z : List Bool)
    (hm : m₀ κ ≠ m₁ κ) :
    (exec (fsyncSig n sender rounds M).toProtocol Sim C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ z).eval =
      PMF.pure false := by
  refine eval_exec_fsyncSig_eq_pure_false_of_monitor_forgery sender rounds Sim hS _ κ z
    fun st₀ hst₀ y hy hb => ?_
  have hinit := mem_support_execMachine_ideal_init_of_pure
    (F := fsyncSigMonitor n sender rounds M) rfl hst₀
  have hnot₀ : m₁ κ ∉ st₀.2.sig.signed sender := by simp [hinit]
  dsimp only [mitmSyncSigEnv] at hy
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hy
  supp_cases hy with ⟨⟨u, st1⟩, hact, hy⟩
  cases u
  have hnot1 := fsyncSigMonitor_activatePeersRound0_preserves_notSigned sender rounds Sim κ C hm
    ((List.finRange n).filter (· ≠ recv)) st₀ st1 hact hnot₀
  rw [Machine.closeEval_runFrom_sample_bind] at hy
  supp_cases hy with ⟨localSt, _, hy⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hy
  supp_cases hy with ⟨⟨_, st2⟩, hsched, hy⟩
  have hnot2 := fsyncSigMonitor_runForgeSched_preserves_notSigned sender rounds P Sim κ hS hneq
    (m₁ κ) (sched κ) localSt st1 st2 hsched hnot1
  exact fsyncSigMonitor_readInbox_forgery_of_hasInboxMsg sender rounds Sim κ (m₁ κ) st2 y.2
    hnot2 hy hb

/-! ### Quantitative advantage identities and UC impossibility -/

/-- Exact distinguishing advantage of `forgeSyncSigEnv` against `fsyncSig` at any `C` with
`sender notin C` and `recv notin C` equals `P.acceptProb` for every simulator `Sim` (even
computationally unbounded). -/
public theorem advantage_forgeSyncSigEnv_eq_acceptProb {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C) (hR : recv ∉ C) (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fsyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) Sim C
        (forgeSyncSigEnv P recv sched m) κ z =
      P.acceptProb κ recv (sched κ) (m κ) := by
  rw [advantage, eval_exec_real_forgeSyncSigEnv P C hR,
    eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false sender rounds P hneq sched m Sim hS,
    Game.advantage_pure_false, PlainSyncSigProtocol.acceptProb]

/-- Exact distinguishing advantage of active MITM substitution `mitmSyncSigEnv` against `fsyncSig`
at any `C` with `sender notin C` and `recv notin C` equals `P.acceptProb` for `m1 kappa` for every
simulator `Sim` (even unbounded) whenever `m0 kappa != m1 kappa`. -/
public theorem advantage_mitmSyncSigEnv_eq_acceptProb {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : ℕ → List (SyncSigSchedStep n M))
    (m₀ m₁ : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C) (hR : recv ∉ C) (κ : ℕ) (z : List Bool)
    (hm : m₀ κ ≠ m₁ κ) :
    advantage P.toProtocol (fsyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) Sim C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ z =
      P.acceptProb κ recv (sched κ) (m₁ κ) := by
  rw [advantage, eval_exec_real_mitmSyncSigEnv P C sender hR,
    eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false sender rounds P hneq sched m₀ m₁ Sim hS
      κ z hm,
    Game.advantage_pure_false, PlainSyncSigProtocol.acceptProb]

/-- Concrete statistical impossibility against the dummy adversary for `P.toProtocol` realizing
`fsyncSig n sender rounds M` (single-`kappa` gated, requiring peer call bounds only for
`i != recv`). -/
public theorem not_emulatesDummyWithin_fsyncSig {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : List (SyncSigSchedStep n M)) (m : M)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i ≠ recv, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded tStep)
    (hq : (n - 1) * tInit + 2 * sched.length * (tStep + 1) + 1 ≤ q.eval κ)
    (hgap : err q κ < P.acceptProb κ recv sched m) :
    ¬ EmulatesDummyWithin P.toProtocol (fsyncSig n sender rounds M).toProtocol pD err := by
  rintro ⟨Sim, _, hadv⟩
  let Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then forgeSyncSigEnv P recv (fun _ => sched) (fun _ => m) κ' z else pure false
  have hZ : Z.PolyBounded q := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [Z, ↓reduceIte] using
        (isQueryBounded_forgeSyncSigEnv P recv (fun _ => sched) (fun _ => m) κ' z'
          hInit hIn hSend hRecv).mono hq
    · simp only [Z, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle := hadv ∅ Z q hZ κ []
  dsimp only [Z] at hle
  simp only [advantage, exec, ↓reduceIte] at hle
  change advantage P.toProtocol (fsyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) Sim ∅ (forgeSyncSigEnv P recv (fun _ => sched) (fun _ => m)) κ [] ≤
    err q κ at hle
  rw [advantage_forgeSyncSigEnv_eq_acceptProb sender rounds P hneq _ _ Sim
      (Finset.notMem_empty sender) (Finset.notMem_empty recv)] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `P.toProtocol` realizing
`fsyncSig n sender rounds M`. -/
public theorem not_realizesWithin_fsyncSig {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : List (SyncSigSchedStep n M)) (m : M)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i ≠ recv, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded tStep)
    (hq : (n - 1) * tInit + 2 * sched.length * (tStep + 1) + 1 ≤ q.eval κ)
    (hgap : err 1 q κ < P.acceptProb κ recv sched m) :
    ¬ RealizesWithin P.toProtocol (fsyncSig n sender rounds M) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fsyncSig sender rounds P hneq sched m pD q (err 1) κ
      hInit hIn hSend hRecv hq hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `P.toProtocol` realizing
`fsyncSig n sender rounds M`: no plain-model unauthenticated-network protocol with polynomial-call
peers `i != recv` and polynomial-length schedule whose honest delivery probability at `recv !=
sender` is non-negligible statistically UC-realizes `fsyncSig`. -/
public theorem not_realizes_fsyncSig {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ κ, ∀ i ≠ recv, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ, ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hSend : ∀ κ, ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded (pStep.eval κ))
    (hRecv : ∀ κ, ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (sched κ).length ≤ pB.eval κ)
    (hacc : ¬ Negligible (fun κ => P.acceptProb κ recv (sched κ) (m κ))) :
    ¬ Realizes P.toProtocol (fsyncSig n sender rounds M) := by
  intro hreal
  obtain ⟨Sim, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (Polynomial.C (n - 1) * pInit + 2 * pB * (pStep + 1) + 1)
  refine hacc (negligible_of_le hν fun κ => ?_)
  have hle := hadv ∅ (forgeSyncSigEnv P recv sched m) (fun κ' z' =>
    (isQueryBounded_forgeSyncSigEnv P recv sched m κ' z'
      (hInit κ') (hIn κ') (hSend κ') (hRecv κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        have hmul : 2 * (sched κ').length * (pStep.eval κ' + 1) ≤
            2 * pB.eval κ' * (pStep.eval κ' + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hpB κ'))
        omega) κ []
  rwa [advantage_forgeSyncSigEnv_eq_acceptProb sender rounds P hneq _ _ Sim
      (Finset.notMem_empty sender) (Finset.notMem_empty recv)] at hle

/-! ### Closed non-vacuous private witnesses -/

/-- Simple 3-party 2-hop relay protocol (`0 -> 1 -> 2`): party `0` forwards chains sent in round
`0` to party `1`, party `1` appends itself and relays to party `2`, and party `2` delivers received
chains via `readInbox`. -/
private noncomputable def plainRelayProtocol :
    PlainSyncSigProtocol 3 ℕ (Option (SyncSigChain 3 ℕ)) (SyncSigChain 3 ℕ) where
  init _ _ := pure none
  onInput _ i x s :=
    match x with
    | .readInbox =>
      match s with
      | some ch => pure (some (.inbox 1 {ch}), s)
      | none => pure (some (.inbox 0 ∅), none)
    | .sendRound _ chains =>
      if i = 0 then
        pure (some .ack, chains.toList.head?)
      else pure (some .ack, s)
  send _ _ _ s := pure (s, s)
  recv _ dst _ ch _ :=
    if dst = 1 then pure (some { msg := ch.msg, signers := ch.signers ++ [1] })
    else pure (some ch)

/-- Fractional 2-party protocol (`acceptProb = 1/2`): sender `0` flips a fair coin when sending
to receiver `1`, forwarding its chain with probability `1/2` and dropping it otherwise. -/
private noncomputable def halfBroadcastProtocol :
    PlainSyncSigProtocol 2 ℕ (Option (SyncSigChain 2 ℕ)) (SyncSigChain 2 ℕ) where
  init _ _ := pure none
  onInput _ i x s :=
    match x with
    | .readInbox =>
      match s with
      | some ch => pure (some (.inbox 1 {ch}), s)
      | none => pure (some (.inbox 0 ∅), none)
    | .sendRound _ chains =>
      if i = 0 then pure (some .ack, chains.toList.head?) else pure (some .ack, s)
  send _ _ _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, s)
  recv _ _ _ ch _ := pure (some ch)

/-- Rejecting 2-party protocol (`acceptProb = 0`, matching `fsyncSig`'s exact `0` baseline). -/
private def rejectBroadcastProtocol :
    PlainSyncSigProtocol 2 ℕ Unit Unit where
  init _ _ := pure ()
  onInput _ _ x s :=
    match x with
    | .readInbox => pure (some (.inbox 0 ∅), s)
    | .sendRound _ _ => pure (some .ack, s)
  send _ _ _ s := pure (none, s)
  recv _ _ _ _ s := pure s

private structure HandshakeState : Type where
  nonce : Option Bool := none
  selfReady : Bool := false
  payload : Option (SyncSigChain 2 ℕ) := none

private structure HandshakeMsg : Type where
  flag : Bool
  chain : Option (SyncSigChain 2 ℕ)

/-- 2-party random-nonce handshake + self-relay boundary protocol (`acceptProb = 1`): party `0`
samples a uniform Boolean nonce, sends it to `1`, `1` echoes it back to `0` and self-relays a local
ready marker (`.relay 1 1`), and `0` sends the chain tagged with the nonce. -/
private noncomputable def handshakeSelfRelayProtocol :
    PlainSyncSigProtocol 2 ℕ HandshakeState HandshakeMsg where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .readInbox =>
      match s.selfReady, s.payload with
      | true, some ch => pure (some (.inbox 1 {ch}), s)
      | _, _ => pure (some (.inbox 0 ∅), s)
    | .sendRound _ chains =>
      if i = 0 then pure (some .ack, { s with payload := chains.toList.head? })
      else pure (some .ack, s)
  send _ src dst s :=
    if src = 0 then
      match s.nonce with
      | none => do
        let k ← ProbComp.uniform Bool
        pure (some ⟨k, none⟩, { s with nonce := some k })
      | some k => pure (some ⟨k, s.payload⟩, s)
    else if dst = 1 then
      pure (some ⟨true, none⟩, s)
    else
      match s.nonce with
      | some k => pure (some ⟨k, none⟩, s)
      | none => pure (none, s)
  recv _ dst src msg s :=
    if dst = 1 ∧ src = 1 then
      pure { s with selfReady := msg.flag }
    else if dst = 1 then
      match msg.chain with
      | none => pure { s with nonce := some msg.flag }
      | some ch =>
        if s.nonce = some msg.flag then pure { s with payload := some ch } else pure s
    else pure s

private theorem halfBroadcastProtocol_acceptProb (κ m : ℕ) :
    halfBroadcastProtocol.acceptProb κ 1
        [.partyInput 0 (.sendRound 0 {{ msg := m, signers := [0] }}),
          .partyInput 1 (.sendRound 0 ∅), .relay 0 1] m = (1 / 2 : ℝ≥0) := by
  have h : halfBroadcastProtocol.acceptGame κ 1
      [.partyInput 0 (.sendRound 0 {{ msg := m, signers := [0] }}),
        .partyInput 1 (.sendRound 0 ∅), .relay 0 1] m = (ProbComp.uniform Bool).eval := by
    dsimp only [PlainSyncSigProtocol.acceptGame]
    simp only [halfBroadcastProtocol, OracleComp.pi_succ, OracleComp.pi_zero, runDirectSched,
      Finset.toList_singleton, List.head?_cons, pure_bind, map_pure, ↓reduceIte,
      show ((1 : Fin 2) = 0) ↔ False by decide,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp [hasInboxMsg]
  rw [PlainSyncSigProtocol.acceptProb, h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Closed 3-party multi-hop relay witness (`0 -> 1 -> 2`): refutes `Realizes` against
-- `fsyncSig 3 0 2 Nat`.
private example :
    ¬ Realizes plainRelayProtocol.toProtocol (fsyncSig 3 0 2 ℕ) :=
  not_realizes_fsyncSig (sender := 0) 2 plainRelayProtocol (recv := 2) (by decide)
    (fun κ => [.partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}),
      .relay 0 1, .relay 1 2])
    (fun κ => κ) (0 : Polynomial ℕ) (0 : Polynomial ℕ) (3 : Polynomial ℕ)
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ x _ => by
      rw [Polynomial.eval_zero]
      cases x <;> dsimp [plainRelayProtocol] <;>
        first | (split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0) |
          (cases ‹Option _› <;> exact OracleComp.IsCostBounded.pure _ 0))
    (fun _ _ _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ _ => by
      rw [Polynomial.eval_zero]
      dsimp [plainRelayProtocol]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ => by simp) fun hneg => by
      have hsmall : ∀ᶠ κ in Filter.atTop,
          plainRelayProtocol.acceptProb κ 2
            [.partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}),
              .relay 0 1, .relay 1 2] κ < 1 := by
        simpa only [pow_zero, one_mul] using (hneg 0).eventually_lt_const one_pos
      obtain ⟨κ, hlt⟩ := hsmall.exists
      have h : plainRelayProtocol.acceptGame κ 2
          [.partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}),
            .relay 0 1, .relay 1 2] κ = PMF.pure true := by
        dsimp only [PlainSyncSigProtocol.acceptGame]
        simp [plainRelayProtocol, OracleComp.pi_succ, OracleComp.pi_zero, runDirectSched,
          hasInboxMsg]
      rw [PlainSyncSigProtocol.acceptProb, h, Game.succProbability_pure_true] at hlt
      exact lt_irrefl _ hlt

-- Closed fractional witness (`0 < 1/2 < 1`), refuting `EmulatesDummyWithin` at error `1/4` AND
-- demonstrating exact active MITM advantage `= 1/2` when honest sender `0` signs `m0 = 0 != 1`.
private example :
    0 < halfBroadcastProtocol.acceptProb 0 1
        [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}),
          .partyInput 1 (.sendRound 0 ∅), .relay 0 1] 1 ∧
      halfBroadcastProtocol.acceptProb 0 1
        [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}),
          .partyInput 1 (.sendRound 0 ∅), .relay 0 1] 1 < 1 ∧
      ¬ EmulatesDummyWithin halfBroadcastProtocol.toProtocol (fsyncSig 2 0 1 ℕ).toProtocol 0
          (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ∀ (Sim : ExecAdversary 2 (SyncSigIn 2 ℕ) (SyncSigOut 2 ℕ)
          (SyncSigBackQ 2 ℕ) (SyncSigBackR 2 ℕ)
          (RoutedNetQ 2 (SyncSigIn 2 ℕ) (PlainSyncSigNetQ 2 (SyncSigChain 2 ℕ)))
          (RoutedNetR (SyncSigOut 2 ℕ) (Option (SyncSigChain 2 ℕ)))),
        advantage halfBroadcastProtocol.toProtocol (fsyncSig 2 0 1 ℕ).toProtocol
          (dummyAdversary 2 _ _) Sim ∅
          (mitmSyncSigEnv halfBroadcastProtocol 0 1
            (fun _ => [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}),
              .partyInput 1 (.sendRound 0 ∅), .relay 0 1])
            (fun _ => 0) (fun _ => 1)) 0 [] = (1 / 2 : ℝ≥0) :=
  ⟨by norm_num [halfBroadcastProtocol_acceptProb],
   by norm_num [halfBroadcastProtocol_acceptProb],
   not_emulatesDummyWithin_fsyncSig (sender := 0) 1 halfBroadcastProtocol (recv := 1) (by decide)
     [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}),
       .partyInput 1 (.sendRound 0 ∅), .relay 0 1] 1
     0 (13 : Polynomial ℕ) (fun _ _ => (1 / 4 : ℝ≥0)) 0
     (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
     (fun _ _ x s => by
       cases x <;> dsimp [halfBroadcastProtocol]
       · cases s <;> exact OracleComp.IsCostBounded.pure _ 1
       · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1)
     (fun _ _ _ _ => (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
       OracleComp.IsCostBounded.pure _ 0)
     (fun _ _ _ _ _ => OracleComp.IsCostBounded.pure _ 1)
     (by simp)
     (by norm_num [halfBroadcastProtocol_acceptProb]),
   fun Sim => by
     rw [advantage_mitmSyncSigEnv_eq_acceptProb 0 1 halfBroadcastProtocol (by decide) _ _ _ Sim
       (Finset.notMem_empty 0) (Finset.notMem_empty 1) 0 [] (by decide),
       halfBroadcastProtocol_acceptProb]⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fsyncSig`'s exact `0` baseline).
private example :
    rejectBroadcastProtocol.acceptProb 0 1
      [.partyInput 0 (.sendRound 0 {{ msg := 7, signers := [0] }}), .relay 0 1] 7 = 0 := by
  have h : rejectBroadcastProtocol.acceptGame 0 1
      [.partyInput 0 (.sendRound 0 {{ msg := 7, signers := [0] }}), .relay 0 1] 7 =
      PMF.pure false := by
    dsimp only [PlainSyncSigProtocol.acceptGame]
    simp [rejectBroadcastProtocol, OracleComp.pi_succ, OracleComp.pi_zero, runDirectSched,
      hasInboxMsg]
  rw [PlainSyncSigProtocol.acceptProb, h, Game.succProbability_pure_false]

-- Closed multi-phase random-nonce handshake + self-relay boundary (`.relay 1 1`) witness.
private example :
    ¬ Realizes handshakeSelfRelayProtocol.toProtocol (fsyncSig 2 0 1 ℕ) :=
  not_realizes_fsyncSig (sender := 0) 1 handshakeSelfRelayProtocol (recv := 1) (by decide)
    (fun κ => [.relay 0 1, .relay 1 0, .relay 1 1,
      .partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}), .relay 0 1])
    (fun κ => κ) (0 : Polynomial ℕ) (1 : Polynomial ℕ) (5 : Polynomial ℕ)
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ x s => by
      rw [Polynomial.eval_one]
      cases x <;> dsimp [handshakeSelfRelayProtocol]
      · rcases s with ⟨_, _ | _, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 1
      · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ _ _ _ s => by
      rw [Polynomial.eval_one]
      dsimp [handshakeSelfRelayProtocol]
      split_ifs
      · rcases s with ⟨_ | _, _, _⟩
        · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
      · rcases s with ⟨_ | _, _, _⟩ <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ _ _ _ msg _ => by
      rw [Polynomial.eval_one]
      dsimp [handshakeSelfRelayProtocol]
      rcases msg with ⟨_, _ | _⟩ <;> split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ => by simp) fun hneg => by
      have hsmall : ∀ᶠ κ in Filter.atTop,
          handshakeSelfRelayProtocol.acceptProb κ 1
            [.relay 0 1, .relay 1 0, .relay 1 1,
              .partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}), .relay 0 1] κ < 1 := by
        simpa only [pow_zero, one_mul] using (hneg 0).eventually_lt_const one_pos
      obtain ⟨κ, hlt⟩ := hsmall.exists
      have h : handshakeSelfRelayProtocol.acceptGame κ 1
          [.relay 0 1, .relay 1 0, .relay 1 1,
            .partyInput 0 (.sendRound 0 {{ msg := κ, signers := [0] }}), .relay 0 1] κ =
          PMF.map (fun _ => true) (PMF.uniformOfFintype Bool) := by
        dsimp only [PlainSyncSigProtocol.acceptGame]
        simp [handshakeSelfRelayProtocol, OracleComp.pi_succ, OracleComp.pi_zero,
          runDirectSched, hasInboxMsg]
      rw [PlainSyncSigProtocol.acceptProb, h.trans (PMF.bind_const _ (PMF.pure true)),
        Game.succProbability_pure_true] at hlt
      exact lt_irrefl _ hlt

end Cslib.Crypto.Protocols.UC.SyncSig
