/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-World Zero-Acceptance Theorems for Plain-Model `fSyncNet` Impossibility

This module proves exact ideal-world `PMF.pure false` theorems against `fSyncNet n rounds W` at
`C = empty` for every simulator `Sim` (even computationally unbounded), reusing
`execMachine_ideal_invariant_of_mem_support_runFrom` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/ConcreteNorm.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false`:
  packet-delivery impersonation (`forgeEnv`, `sender != (sc k).target`) always outputs `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false`:
  PKI-registration impersonation (`forgeEnv`, `sender != (sc k).target`) always outputs `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false`:
  two-session MITM packet substitution (`mitmEnv`, `pkt1` absent from honest inputs) always outputs
  `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false`:
  two-session MITM PKI equivocation (`mitmEnv`, `pk1 != pk0`) always outputs `false`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

/-! ### Query-footprint and invariant-lifting helpers -/

private theorem queriesSatisfy_runForgeSched {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n)) (loc : Fin n → Option S)
    (Q : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeSched P κ active sched loc) := by
  induction sched generalizing loc with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    dsimp only [runForgeSched]
    by_cases hs : src = active
    · simp only [hs, ↓reduceIte]
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hAdv _)) ?_
      rintro (_ | (_ | m))
      · exact ih loc
      · exact ih loc
      · by_cases hd : dst = active
        · simp only [hd, ↓reduceIte]
          exact OracleComp.QueriesSatisfy.bind
            (ProbOracleComp.QueriesSatisfy.query (hAdv _)) fun _ => ih loc
        · simp only [hd, ↓reduceIte]
          cases loc dst with
          | none => exact ih loc
          | some _ =>
            exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
              fun _ => ih _
    · simp only [hs, ↓reduceIte]
      cases loc src with
      | none => exact ih loc
      | some _ =>
        refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun ⟨m?, s'⟩ => ?_
        cases m? with
        | none => exact ih _
        | some _ =>
          by_cases hd : dst = active
          · simp only [hd, ↓reduceIte]
            exact OracleComp.QueriesSatisfy.bind
              (ProbOracleComp.QueriesSatisfy.query (hAdv _)) fun _ => ih _
          · simp only [hd, ↓reduceIte]
            cases Function.update loc src (some s') dst with
            | none => exact ih _
            | some _ =>
              exact OracleComp.QueriesSatisfy.bind
                (ProbOracleComp.QueriesSatisfy.sample _) fun _ => ih _

private theorem queriesSatisfy_runForgeInputs {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × SyncNetIn W)) (loc : Fin n → Option S)
    (Q : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop)
    (hIn : ∀ p ∈ ops, p.1 = active → Q (.inl (active, p.2))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeInputs P κ active ops loc) := by
  induction ops generalizing loc with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs]
    have hrest : ∀ q ∈ rest, q.1 = active → Q (.inl (active, q.2)) :=
      fun q hq => hIn q (List.mem_cons_of_mem _ hq)
    by_cases hi : i = active
    · subst hi
      simp only [↓reduceIte]
      exact OracleComp.QueriesSatisfy.bind
        (ProbOracleComp.QueriesSatisfy.query (hIn (i, x) List.mem_cons_self rfl))
        fun _ => ih loc hrest
    · simp only [hi, ↓reduceIte]
      cases loc i with
      | none => exact ih loc hrest
      | some _ =>
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun ⟨_, _⟩ => ih _ hrest

private theorem queriesSatisfy_runForgeSession {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    (Q : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq)))
    (hIn : ∀ p ∈ sc.inputs, p.1 = active → Q (.inl (active, p.2)))
    (hRead : sc.target = active → Q (.inl (active, .readInbox))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeSession P κ active sc) := by
  dsimp only [runForgeSession]
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun loc =>
    OracleComp.QueriesSatisfy.bind (queriesSatisfy_runForgeSched P κ active sc.preSched loc Q hAdv)
      fun loc1 =>
        OracleComp.QueriesSatisfy.bind
          (queriesSatisfy_runForgeInputs P κ active sc.inputs loc1 Q hIn) fun loc2 =>
            OracleComp.QueriesSatisfy.bind
              (queriesSatisfy_runForgeSched P κ active sc.postSched loc2 Q hAdv) fun loc3 => ?_
  by_cases ht : sc.target = active
  · simp only [ht, ↓reduceIte]
    exact OracleComp.QueriesSatisfy.bind
      (ProbOracleComp.QueriesSatisfy.query (hRead ht)) fun _ => OracleComp.QueriesSatisfy.pure _
  · simp only [ht, ↓reduceIte]
    cases loc3 sc.target with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨_, _⟩ => OracleComp.QueriesSatisfy.pure _

private theorem fSyncNet_stepInv {n rounds : ℕ} {W Msg α : Type} [DecidableEq W]
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (Inv : SyncNetState n W → Prop)
    (Q : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop)
    (hH : ∀ i x s, Q (.inl (i, x)) → Inv s → Inv (s.onInput rounds i x).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor rounds bq).2)
    (prog : ProbOracleComp _ α) (hq : ProbOracleComp.QueriesSatisfy Q prog)
    {st₀ st₁ : (execMachine (fSyncNet n rounds W).toProtocol Sim κ ∅).State} {a : α}
    (hs₀ : Inv st₀.2)
    (hrun : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol Sim κ ∅).runFrom prog st₀)).support) :
    Inv st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fSyncNet n rounds W) Sim κ ∅ Q Inv
    (fun i x s hi _ hs r hr => by
      have hre : r = SyncNetState.onInput rounds i x s := by
        change r ∈ (PMF.pure (SyncNetState.onInput rounds i x s)).support at hr
        exact (PMF.mem_support_pure_iff _ _).mp hr
      exact hre ▸ hH i x s hi hs)
    (fun _ _ _ hi => absurd hi (Finset.notMem_empty _))
    (fun bq s hs r hr => by
      have hre : r = SyncNetState.onBackdoor rounds bq s := by
        change r ∈ (PMF.pure (SyncNetState.onBackdoor rounds bq s)).support at hr
        exact (PMF.mem_support_pure_iff _ _).mp hr
      exact hre ▸ hBack bq s hs)
    prog hq hs₀ hrun

private theorem runForgeSession_target_false {n rounds : ℕ} {W S Msg : Type} [DecidableEq W]
    (P : PlainSyncNetProtocol n W S Msg) (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W) (ht : sc.target = active)
    (Inv : SyncNetState n W → Prop)
    (hH : ∀ p ∈ sc.inputs, p.1 = active → ∀ s, Inv s → Inv (s.onInput rounds active p.2).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor rounds bq).2)
    (hPred : ∀ s, Inv s → sc.pred (s.onInput rounds active .readInbox).1 = false)
    {st₀ st₁ : (execMachine (fSyncNet n rounds W).toProtocol Sim κ ∅).State} {b : Bool}
    (hs₀ : Inv st₀.2)
    (hrun : (b, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol Sim κ ∅).runFrom
        (runForgeSession P κ active sc) st₀)).support) :
    b = false := by
  let Q : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop :=
    Sum.elim (fun q => q.1 = active ∧ (q.1, q.2) ∈ sc.inputs) (fun _ => True)
  have hstep : ∀ i x (s : SyncNetState n W), Q (.inl (i, x)) → Inv s →
      Inv (s.onInput rounds i x).2 := fun i x s ⟨hi, hm⟩ hs => by
    change i = active at hi
    subst hi
    exact hH (i, x) hm rfl s hs
  dsimp only [runForgeSession] at hrun
  simp only [ht, ↓reduceIte] at hrun
  rw [Machine.closeEval_runFrom_sample_bind] at hrun
  supp_cases hrun [Machine.runFrom_bind, Machine.closeEval_bind] with
    ⟨loc, _, ⟨loc1, st1⟩, hpre, ⟨loc2, st2⟩, hin, ⟨loc3, st3⟩, hpost, hread⟩
  have h1 := fSyncNet_stepInv Sim κ Inv Q hstep hBack _
    (queriesSatisfy_runForgeSched P κ active sc.preSched loc Q fun _ => trivial) hs₀ hpre
  have h2 := fSyncNet_stepInv Sim κ Inv Q hstep hBack _
    (queriesSatisfy_runForgeInputs P κ active sc.inputs loc1 Q
      fun p hp hi => by
        rcases p with ⟨j, y⟩
        change j = active at hi
        subst hi
        exact ⟨rfl, hp⟩) h1 hin
  have h3 := fSyncNet_stepInv Sim κ Inv Q hstep hBack _
    (queriesSatisfy_runForgeSched P κ active sc.postSched loc2 Q fun _ => trivial) h2 hpost
  rcases hread with ⟨⟨out, st4⟩, hq, heq⟩
  rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
  obtain ⟨hout, _, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fSyncNet n rounds W) (Finset.notMem_empty active) rfl hq
  rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hout]
  exact hPred st3.2 h3

private theorem exec_fSyncNet_forgeEnv_false_of_inv {n rounds : ℕ} {W S Msg : Type} [DecidableEq W]
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool)
    (Inv : SyncNetState n W → Prop) (hInit : Inv { corrupt := ∅ })
    (hHonest : ∀ x s, Inv s → Inv (s.onInput rounds (sc κ).target x).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor rounds bq).2)
    (hPred : ∀ s, Inv s → (sc κ).pred (s.onInput rounds (sc κ).target .readInbox).1 = false) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    obtain ⟨st₀, st', hF₀, _, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := fSyncNet n rounds W) rfl hb
    exact runForgeSession_target_false P Sim κ (sc κ).target (sc κ) rfl Inv
      (fun p _ _ s hs => hHonest p.2 s hs) hBack hPred (hF₀ ▸ hInit) hrun

private theorem exec_fSyncNet_mitmEnv_false_of_inv {n rounds : ℕ} {W S Msg : Type} [DecidableEq W]
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (htB : (scB κ).target = target)
    (Inv : SyncNetState n W → Prop) (hInit : Inv { corrupt := ∅ })
    (hHonestA : ∀ p ∈ (scA κ).inputs, p.1 = sender → ∀ s, Inv s →
      Inv (s.onInput rounds sender p.2).2)
    (hReadA : ∀ s, Inv s → Inv (s.onInput rounds sender .readInbox).2)
    (hHonestB : ∀ p ∈ (scB κ).inputs, p.1 = target → ∀ s, Inv s →
      Inv (s.onInput rounds target p.2).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor rounds bq).2)
    (hPredB : ∀ s, Inv s → (scB κ).pred (s.onInput rounds target .readInbox).1 = false) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (mitmEnv P sender target scA scB) κ z).eval =
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    obtain ⟨st₀, st', hF₀, _, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := fSyncNet n rounds W) rfl hb
    dsimp only [mitmEnv] at hrun
    supp_cases hrun [Machine.runFrom_bind, Machine.closeEval_bind] with ⟨⟨okA, stA⟩, hA, hB⟩
    let QA : (Fin n × SyncNetIn W) ⊕ RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg) → Prop :=
      Sum.elim (fun q => q.1 = sender ∧ ((q.1, q.2) ∈ (scA κ).inputs ∨ q.2 = .readInbox))
        (fun _ => True)
    have hInvA : Inv stA.2 := fSyncNet_stepInv Sim κ Inv QA
      (fun i x s ⟨hi, hx⟩ hs => by
        change i = sender at hi
        subst hi
        refine hx.elim (fun hm => hHonestA (i, x) hm rfl s hs) fun hr => ?_
        change x = .readInbox at hr
        rw [hr]
        exact hReadA s hs)
      hBack _ (queriesSatisfy_runForgeSession P κ sender (scA κ) QA (fun _ => trivial)
        (fun p hp hi => by
          rcases p with ⟨j, y⟩
          change j = sender at hi
          subst hi
          exact ⟨rfl, Or.inl hp⟩)
        (fun _ => ⟨rfl, Or.inr rfl⟩)) (hF₀ ▸ hInit) hA
    rcases hB with ⟨⟨okB, _⟩, hBbody, heq⟩
    rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
    have hokB := runForgeSession_target_false P Sim κ target (scB κ) htB Inv
      hHonestB hBack hPredB hInvA hBbody
    rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hokB, Bool.and_false]

/-! ### Main ideal-world zero-acceptance theorems -/

/-- Exact ideal-world packet-forgery theorem: against `fSyncNet n rounds W` at `C = empty`, when
`sender != (sc k).target` and `(sc k).pred = hasDeliveredPkt pkt`, every simulator `Sim` (even
computationally unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasDeliveredPkt pkt) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  exec_fSyncNet_forgeEnv_false_of_inv P sc Sim κ z
    (fun s => s.corrupt = ∅ ∧ s.currentRound = 0 ∧ s.ready sender = false)
    ⟨rfl, rfl, rfl⟩
    (fun x s ⟨hC, hR, hRd⟩ => by
      cases x with
      | registerKey _ =>
        refine ⟨?_, ?_, ?_⟩
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_corrupt] using hC
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_currentRound] using hR
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_ready] using hRd
      | readInbox => exact ⟨hC, hR, hRd⟩
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs
        · exact ⟨hC, hR, by simpa [Function.update_of_ne hne] using hRd⟩
        · exact ⟨hC, hR, hRd⟩)
    (fun bq s ⟨hC, hR, hRd⟩ => by
      cases bq with
      | inspectKey _ | inspectParty _ => exact ⟨hC, hR, hRd⟩
      | inject _ _ =>
        rw [SyncNetState.onBackdoor_inject_empty _ _ _ hC]
        exact ⟨hC, hR, hRd⟩
      | advanceRound =>
        have hbad : ¬ (s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true) :=
          fun h => Bool.false_ne_true (hRd.symm.trans (h.2 sender (by simp [hC])))
        simp only [SyncNetState.onBackdoor, hbad, ↓reduceIte]
        exact ⟨hC, hR, hRd⟩)
    (fun s ⟨_, hR, _⟩ => by simp [hpred, SyncNetState.onInput, hR, hasDeliveredPkt])

/-- Exact ideal-world PKI-forgery theorem: against `fSyncNet n rounds W` at `C = empty`, when
`sender != (sc k).target` and `(sc k).pred = hasRegisteredKey sender pk`, every simulator `Sim`
(even computationally unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasRegisteredKey sender pk) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  exec_fSyncNet_forgeEnv_false_of_inv P sc Sim κ z
    (fun s => s.pks sender = none) rfl
    (fun x s hp => by
      cases x with
      | registerKey _ =>
        simpa [SyncNetState.onInput, SyncNetState.registerKey_pks_ne s hne] using hp
      | readInbox => exact hp
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hp)
    (fun bq s hp => by simpa [SyncNetState.onBackdoor_pks] using hp)
    (fun s hp => by simp [hpred, SyncNetState.onInput, hp, hasRegisteredKey])

/-- Exact ideal-world two-session MITM packet-substitution theorem: against `fSyncNet n rounds W`
at `C = empty`, if no honest input submits `pkt1`, every simulator `Sim` (even unbounded) makes
`mitmEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (htB : (scB κ).target = target)
    (hpredB : (scB κ).pred = hasDeliveredPkt pkt1)
    (hnoA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ q ∈ (scB κ).inputs, q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (mitmEnv P sender target scA scB) κ z).eval =
      PMF.pure false := by
  let Inv (s : SyncNetState n W) : Prop :=
    s.corrupt = ∅ ∧ (∀ p, pkt1 ∉ s.outbox p) ∧ pkt1 ∉ s.prevHonest ∧
      (∀ j, s.injected j = ∅) ∧ (∀ j, s.prevInjected j = ∅)
  have stepIn (i : Fin n) (x : SyncNetIn W)
      (hx : match x with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True) (s : SyncNetState n W)
      (hs : Inv s) : Inv (s.onInput rounds i x).2 := by
    obtain ⟨hC, hO, hPH, hI, hPI⟩ := hs
    cases x with
    | registerKey _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_corrupt] using hC
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_outbox] using hO
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_prevHonest] using hPH
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_injected] using hI
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_prevInjected] using hPI
    | readInbox => exact ⟨hC, hO, hPH, hI, hPI⟩
    | sendRound _ _ =>
      dsimp only [SyncNetState.onInput]
      split_ifs
      · refine ⟨hC, fun p => ?_, hPH, hI, hPI⟩
        rcases eq_or_ne p i with rfl | hpi
        · simpa using hx
        · simpa [Function.update_of_ne hpi] using hO p
      · exact ⟨hC, hO, hPH, hI, hPI⟩
  exact exec_fSyncNet_mitmEnv_false_of_inv P sender target scA scB Sim κ z htB Inv
    ⟨rfl, fun _ => Finset.notMem_empty _, Finset.notMem_empty _, fun _ => rfl, fun _ => rfl⟩
    (fun p hp hi s hs => stepIn sender p.2 (hnoA p hp hi) s hs) (fun _ hs => hs)
    (fun p hp hi s hs => stepIn target p.2 (hnoB p hp hi) s hs)
    (fun bq s ⟨hC, hO, hPH, hI, hPI⟩ => by
      cases bq with
      | inspectKey _ | inspectParty _ => exact ⟨hC, hO, hPH, hI, hPI⟩
      | inject _ _ =>
        rw [SyncNetState.onBackdoor_inject_empty _ _ _ hC]
        exact ⟨hC, hO, hPH, hI, hPI⟩
      | advanceRound =>
        dsimp only [SyncNetState.onBackdoor]
        split_ifs
        · refine ⟨hC, fun _ => Finset.notMem_empty _, ?_, fun _ => rfl, hI⟩
          rw [mem_honestOutboxPkts_iff]
          rintro ⟨p, _, hp⟩
          exact hO p hp
        · exact ⟨hC, hO, hPH, hI, hPI⟩)
    (fun s ⟨_, _, hPH, _, hPI⟩ => by
      simp only [hpredB, SyncNetState.onInput, hasDeliveredPkt, decide_eq_false_iff_not]
      split_ifs
      · exact Finset.notMem_empty _
      · simp [SyncNetState.prevInbox, hPI target, hPH])

/-- Exact ideal-world two-session MITM PKI-equivocation theorem: against `fSyncNet n rounds W` at
`C = empty`, if `pk1 != pk0` and Session A registers at most `pk0` at `sender`, every simulator
`Sim` (even unbounded) makes `mitmEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pk0 pk1 : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ target) (hpk : pk1 ≠ pk0)
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasRegisteredKey sender pk1)
    (hkeyA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .registerKey pk => pk = pk0 | _ => True) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (mitmEnv P sender target scA scB) κ z).eval =
      PMF.pure false :=
  exec_fSyncNet_mitmEnv_false_of_inv P sender target scA scB Sim κ z htB
    (fun s => s.pks sender = none ∨ s.pks sender = some pk0) (Or.inl rfl)
    (fun p hp hi s hs => by
      have hk := hkeyA p hp hi
      rcases p with ⟨j, y⟩
      cases y with
      | registerKey k =>
        change k = pk0 at hk
        subst hk
        dsimp only [SyncNetState.onInput, SyncNetState.registerKey]
        split_ifs
        · exact Or.inr (Function.update_self sender (some k) s.pks)
        · exact hs
      | readInbox => exact hs
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hs)
    (fun _ hs => hs)
    (fun p _ _ s hs => by
      cases p.2 with
      | registerKey _ =>
        simpa [SyncNetState.onInput, SyncNetState.registerKey_pks_ne s hne] using hs
      | readInbox => exact hs
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hs)
    (fun bq s hs => by simpa [SyncNetState.onBackdoor_pks] using hs)
    (fun s hs => by
      rcases hs with h0 | h1
      · simp [hpredB, SyncNetState.onInput, h0, hasRegisteredKey]
      · simp [hpredB, SyncNetState.onInput, h1, hasRegisteredKey, Ne.symm hpk])

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
