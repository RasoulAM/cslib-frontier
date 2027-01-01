/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-World Query-Footprint and Zero-Acceptance Engine for Plain-Model Impossibility

This module provides the `(In Out : Type)`-polymorphic pure-functionality ideal-world
zero-acceptance theorems (`exec_ideal_forgeEnv_eq_pure_false_of_pure`,
`exec_ideal_mitmEnv_eq_pure_false_of_pure`) at `C = empty` for every simulator `Sim` (even
computationally unbounded).

## Main results

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.exec_ideal_forgeEnv_eq_pure_false_of_pure`,
  `exec_ideal_mitmEnv_eq_pure_false_of_pure`: generic `PMF.pure false` ideal-world refutations for
  `forgeEnv` and two-session `mitmEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.MultiPartyPlain

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

/-! ### Query-footprint lemmas -/

/-- Query-footprint bound for `forgeDeliverStep`. -/
private theorem queriesSatisfy_forgeDeliverStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (loc : Fin n → Option S)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (forgeDeliverStep P κ active src dst m loc) := by
  dsimp only [forgeDeliverStep]
  by_cases hd : dst = active
  · simp only [hd, ↓reduceIte]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hAdv _))
      fun _ => OracleComp.QueriesSatisfy.pure _
  · simp only [hd, ↓reduceIte]
    cases loc dst with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- Query-footprint bound for `forgeSchedStep`. -/
private theorem queriesSatisfy_forgeSchedStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n)
    (loc : Fin n → Option S)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (forgeSchedStep P κ active src dst loc) := by
  dsimp only [forgeSchedStep]
  by_cases hs : src = active
  · simp only [hs, ↓reduceIte]
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hAdv _)) ?_
    rintro (_ | (_ | m))
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.pure _
    · exact queriesSatisfy_forgeDeliverStep P κ active active dst m loc Q hAdv
  · simp only [hs, ↓reduceIte]
    cases loc src with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨m?, s'⟩ => ?_
      cases m? with
      | none => exact OracleComp.QueriesSatisfy.pure _
      | some m => exact queriesSatisfy_forgeDeliverStep P κ active src dst m _ Q hAdv

/-- Query-footprint bound for `runForgeSched`: issues only adversary network queries. -/
private theorem queriesSatisfy_runForgeSched {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n)) (loc : Fin n → Option S)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeSched P κ active sched loc) := by
  induction sched generalizing loc with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    exact OracleComp.QueriesSatisfy.bind
      (queriesSatisfy_forgeSchedStep P κ active src dst loc Q hAdv) ih

/-- Query-footprint bound for `runForgeInputs`: only queries party `active` on inputs in `ops`. -/
private theorem queriesSatisfy_runForgeInputs {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × In)) (loc : Fin n → Option S)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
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

/-- Query-footprint bound for `runForgeSession`: only queries party `active` on inputs in
`sc.inputs` (and on `sc.poll` when `sc.target = active`), plus adversary network queries. -/
private theorem queriesSatisfy_runForgeSession {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq)))
    (hIn : ∀ p ∈ sc.inputs, p.1 = active → Q (.inl (active, p.2)))
    (hPoll : sc.target = active → Q (.inl (active, sc.poll))) :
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
      (ProbOracleComp.QueriesSatisfy.query (hPoll ht)) fun _ => OracleComp.QueriesSatisfy.pure _
  · simp only [ht, ↓reduceIte]
    cases loc3 sc.target with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨_, _⟩ => OracleComp.QueriesSatisfy.pure _

/-! ### Pure-functionality ideal-world invariant and zero-acceptance theorems -/

/-- Query-guarded invariant preservation at `C = empty` for any ideal functionality `F` with pure
`onInput` and `onBackdoor` transitions. -/
private theorem ideal_stepInv_of_pure {n : ℕ} {In Out BackQ BackR Msg α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInPure : ∀ i x s, (F.onInput i x).run s = pure (stepIn i x s))
    (hBackPure : ∀ bq s, (F.onBackdoor bq).run s = pure (stepBack bq s))
    (Inv : F.State → Prop)
    (Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop)
    (hH : ∀ i x s, Q (.inl (i, x)) → Inv s → Inv (stepIn i x s).2)
    (hBack : ∀ bq s, Inv s → Inv (stepBack bq s).2)
    (prog : ProbOracleComp _ α) (hq : ProbOracleComp.QueriesSatisfy Q prog)
    {st₀ st₁ : (execMachine F.toProtocol Sim κ ∅).State} {a : α} (hs₀ : Inv st₀.2)
    (hrun : (a, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol Sim κ ∅).runFrom prog st₀)).support) :
    Inv st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom F Sim κ ∅ Q Inv
    (fun i x s hi _ hs r hr => by
      rw [hInPure i x s, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ hH i x s hi hs)
    (fun _ _ _ hi => absurd hi (Finset.notMem_empty _))
    (fun bq s hs r hr => by
      rw [hBackPure bq s, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ hBack bq s hs)
    prog hq hs₀ hrun

/-- Support-level zero-acceptance theorem for `runForgeSession` when `sc.target = active` against
any pure-step ideal functionality `F` at `C = empty`. Supports an optional auxiliary execution
invariant `ExecInv` (set `ExecInv := fun _ => True` when not needed). -/
private theorem runForgeSession_target_false_of_pure {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInPure : ∀ i x s, (F.onInput i x).run s = pure (stepIn i x s))
    (hBackPure : ∀ bq s, (F.onBackdoor bq).run s = pure (stepBack bq s))
    (active : Fin n) (sc : PlainNetScenario n In Out) (ht : sc.target = active)
    (Inv ExecInv : F.State → Prop)
    (hH : ∀ p ∈ sc.inputs, p.1 = active → ∀ s, Inv s → Inv (stepIn active p.2 s).2)
    (hBack : ∀ bq s, Inv s → Inv (stepBack bq s).2)
    (hPred : ∀ s, Inv s → ExecInv s → sc.pred (stepIn active sc.poll s).1 = false)
    {st₀ st₁ : (execMachine F.toProtocol Sim κ ∅).State} {b : Bool} (hs₀ : Inv st₀.2)
    (hExec : ∀ (pre : ProbOracleComp _ (Fin n → Option S)) a st',
      (a, st') ∈ (Machine.closeEval
        ((execMachine F.toProtocol Sim κ ∅).runFrom pre st₀)).support →
      ExecInv st'.2)
    (hrun : (b, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol Sim κ ∅).runFrom (runForgeSession P κ active sc) st₀)).support) :
    b = false := by
  let preProg : ProbOracleComp _ (Fin n → Option S) := do
    let loc ← ProbOracleComp.sample (initMap P κ ((List.finRange n).erase active) (fun _ => none))
    let loc ← runForgeSched P κ active sc.preSched loc
    let loc ← runForgeInputs P κ active sc.inputs loc
    runForgeSched P κ active sc.postSched loc
  let Q : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop :=
    Sum.elim (fun q => q.1 = active ∧ (q.1, q.2) ∈ sc.inputs) (fun _ => True)
  have hQpre : ProbOracleComp.QueriesSatisfy Q preProg :=
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun loc =>
      OracleComp.QueriesSatisfy.bind
        (queriesSatisfy_runForgeSched P κ active sc.preSched loc Q fun _ => trivial) fun loc1 =>
          OracleComp.QueriesSatisfy.bind
            (queriesSatisfy_runForgeInputs P κ active sc.inputs loc1 Q fun p hp hi => by
              rcases p with ⟨j, y⟩
              change j = active at hi
              subst hi
              exact ⟨rfl, hp⟩) fun loc2 =>
              queriesSatisfy_runForgeSched P κ active sc.postSched loc2 Q fun _ => trivial
  have hrun' : (b, st₁) ∈ (Machine.closeEval
      ((execMachine F.toProtocol Sim κ ∅).runFrom
        (preProg >>= fun _ => do
          let out ← queryParty active sc.poll
          pure (sc.pred out)) st₀)).support := by
    simpa only [runForgeSession, ht, ↓reduceIte, preProg, bind_assoc] using hrun
  supp_cases hrun' [Machine.runFrom_bind, Machine.closeEval_bind] with
    ⟨⟨loc3, st3⟩, hpre, ⟨out, st4⟩, hq, heq⟩
  have hInv3 : Inv st3.2 := ideal_stepInv_of_pure F Sim κ stepIn stepBack hInPure hBackPure Inv Q
    (fun i x s ⟨hi, hm⟩ hs => by
      change i = active at hi
      subst hi
      exact hH (i, x) hm rfl s hs)
    hBack preProg hQpre hs₀ hpre
  rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
  obtain ⟨hout, _, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := F) (Finset.notMem_empty active) (hInPure active sc.poll st3.2) hq
  rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hout]
  exact hPred st3.2 hInv3 (hExec preProg loc3 st3 hpre)

/-- Exact ideal-world `PMF.pure false` theorem for `forgeEnv` against any pure-step ideal
functionality `F` at `C = empty`, for every simulator `Sim` (even unbounded). -/
public theorem exec_ideal_forgeEnv_eq_pure_false_of_pure {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (z : List Bool) (sInit : F.State) (hInitPure : F.init κ ∅ = pure sInit)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInPure : ∀ i x s, (F.onInput i x).run s = pure (stepIn i x s))
    (hBackPure : ∀ bq s, (F.onBackdoor bq).run s = pure (stepBack bq s))
    (Inv ExecInv : F.State → Prop) (hInitInv : Inv sInit)
    (hH : ∀ p ∈ (sc κ).inputs, p.1 = (sc κ).target → ∀ s,
      Inv s → Inv (stepIn (sc κ).target p.2 s).2)
    (hBack : ∀ bq s, Inv s → Inv (stepBack bq s).2)
    (hPred : ∀ s, Inv s → ExecInv s → (sc κ).pred (stepIn (sc κ).target (sc κ).poll s).1 = false)
    (hExec : ∀ (pre : ProbOracleComp _ (Fin n → Option S)) st₀ a st',
      st₀ ∈ (execMachine F.toProtocol Sim κ ∅).init.eval.support →
      (a, st') ∈ (Machine.closeEval
        ((execMachine F.toProtocol Sim κ ∅).runFrom pre st₀)).support →
      ExecInv st'.2) :
    (exec F.toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    obtain ⟨st₀, _, hF₀, hst₀, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := F) hInitPure hb
    exact runForgeSession_target_false_of_pure F P Sim κ stepIn stepBack hInPure hBackPure
      (sc κ).target (sc κ) rfl Inv ExecInv hH hBack hPred (hF₀ ▸ hInitInv)
      (fun pre a st' hpre => hExec pre st₀ a st' hst₀ hpre) hrun

/-- Exact ideal-world `PMF.pure false` theorem for two-session `mitmEnv` against any pure-step
ideal functionality `F` at `C = empty`, for every simulator `Sim` (even unbounded). -/
public theorem exec_ideal_mitmEnv_eq_pure_false_of_pure {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (owner target : Fin n) (scA scB : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (z : List Bool) (htB : (scB κ).target = target)
    (sInit : F.State) (hInitPure : F.init κ ∅ = pure sInit)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInPure : ∀ i x s, (F.onInput i x).run s = pure (stepIn i x s))
    (hBackPure : ∀ bq s, (F.onBackdoor bq).run s = pure (stepBack bq s))
    (Inv ExecInv : F.State → Prop) (hInitInv : Inv sInit)
    (hHonestA : ∀ p ∈ (scA κ).inputs, p.1 = owner → ∀ s, Inv s → Inv (stepIn owner p.2 s).2)
    (hPollA : (scA κ).target = owner → ∀ s, Inv s → Inv (stepIn owner (scA κ).poll s).2)
    (hHonestB : ∀ p ∈ (scB κ).inputs, p.1 = target → ∀ s, Inv s → Inv (stepIn target p.2 s).2)
    (hBack : ∀ bq s, Inv s → Inv (stepBack bq s).2)
    (hPredB : ∀ s, Inv s → ExecInv s → (scB κ).pred (stepIn target (scB κ).poll s).1 = false)
    (hExec : ∀ (pre : ProbOracleComp _ (Fin n → Option S)) st₀ a st',
      st₀ ∈ (execMachine F.toProtocol Sim κ ∅).init.eval.support →
      (a, st') ∈ (Machine.closeEval
        ((execMachine F.toProtocol Sim κ ∅).runFrom pre st₀)).support →
      ExecInv st'.2) :
    (exec F.toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hmem => by
    obtain ⟨st₀, _, hF₀, hst₀, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := F) hInitPure hmem
    supp_cases hrun [mitmEnv, Machine.runFrom_bind, Machine.closeEval_bind] with
      ⟨⟨okA, stA⟩, hrunA, ⟨okB, _⟩, hrunB, heq⟩
    let QA : (Fin n × In) ⊕ RoutedNetQ n In (PlainNetQ n Msg) → Prop :=
      Sum.elim (fun q => q.1 = owner ∧
        ((q.1, q.2) ∈ (scA κ).inputs ∨ ((scA κ).target = owner ∧ q.2 = (scA κ).poll)))
        (fun _ => True)
    have hInvA : Inv stA.2 := ideal_stepInv_of_pure F Sim κ stepIn stepBack hInPure hBackPure
      Inv QA (fun i x s ⟨hi, hx⟩ hs => by
        change i = owner at hi
        subst hi
        exact hx.elim (fun hm => hHonestA (i, x) hm rfl s hs)
          (fun ⟨htA, hp⟩ => by
            change x = (scA κ).poll at hp
            exact hp ▸ hPollA htA s hs))
      hBack _ (queriesSatisfy_runForgeSession P κ owner (scA κ) QA (fun _ => trivial)
        (fun p hp hi => by
          rcases p with ⟨j, y⟩
          change j = owner at hi
          subst hi
          exact ⟨rfl, Or.inl hp⟩)
        (fun htA => ⟨rfl, Or.inr ⟨htA, rfl⟩⟩)) (hF₀ ▸ hInitInv) hrunA
    have hokB : okB = false := runForgeSession_target_false_of_pure F P Sim κ stepIn stepBack
      hInPure hBackPure target (scB κ) htB Inv ExecInv hHonestB hBack hPredB hInvA
      (fun pre a st' hpre => hExec (runForgeSession P κ owner (scA κ) >>= fun _ => pre)
        st₀ a st' hst₀ (by
          rw [Machine.runFrom_bind, Machine.closeEval_bind]
          exact (_root_.PMF.mem_support_bind_iff _ _ _).mpr ⟨(okA, stA), hrunA, hpre⟩)) hrunB
    rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
    rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hokB, Bool.and_false]

end Cslib.Crypto.Protocols.UC.MultiPartyPlain
