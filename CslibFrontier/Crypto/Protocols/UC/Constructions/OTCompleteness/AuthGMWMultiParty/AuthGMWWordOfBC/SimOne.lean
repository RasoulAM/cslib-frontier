/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayExec
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.SimOneWrap
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators

/-!
# Exact Single-Party (`n = 1`) Simulation for `authGMWWordProtocolOfBC`

Proves `eval_exec_authGMWWordProtocolOfBC_one_eq`: at `n = 1`, for every static corruption set
`C : Finset (Fin 1)` (`∅` and `{0}`), capacity schedule `cap`, environment `Z`, security parameter
`κ`, and auxiliary input `z`, `authGMWWordProtocolOfBC 1 cap` under `dummyAdversary` has the exact
same output distribution as `(fAuthGMWWord 1 cap).toProtocol` under `authGMWSimWordOfBC 1 cap`
(`#1212`).

* When `C` is nonempty (`0 ∈ C`), `authGMWSimWordOfBC 1 cap` reduces directly to
  `compSim (authGMWSimWord 1 cap) (authGMWBCRelay 1 cap)` by `link_liftAdversary_eq_of_map_state`,
  and `eval_exec_authGMWWordProtocolOfBC_eq` plus `advantage_authGMWWord_compSim_le` (error `0`)
  close the goal.
* When `C = ∅`, `AuthGMWBCRelay.eval_wrapReal_eq` (from `SimOneWrap`) bridges
  `authGMWWordProtocolOfBC 1 cap` to `AuthGMWBCRelay.wrapMachine1` over
  `authGMWWordProtocol 1 cap`, `advantage_authGMWWord_dummy_le` (error `0`) crosses to
  `fAuthGMWWord 1 cap`, and `AuthGMWBCRelay.eval_wrapMachine1_eq_of_inv` matches `relayOne cap` atop
  `peekSim (authGMWSimWord 1 cap)` against `fAuthGMW 1 cap` for *any* underlying adversary `S`
  without inspecting `authGMWSimWord`'s internals.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWWordProtocolOfBC_one_eq`: exact `n = 1` simulation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

namespace Cslib.Crypto.Protocols.UC

namespace AuthGMWBCRelay

open Cslib.Crypto Cslib.Probability

private abbrev IdealQ1 := RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1)
private abbrev IdealR1 := RoutedNetR AuthGMWOutput (AuthGMWBackR 1)
private abbrev Sim1 := ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput
  (AuthGMWBackQ 1) (AuthGMWBackR 1) (AuthGMWRealQ 1) (AuthGMWRealR 1)

/-! ### Corrupt case (`0 ∈ C`) -/

private theorem runFrom_peekSim_simCall (S : Sim1) (κ : ℕ) (C : Finset (Fin 1))
    (q : AuthGMWCompNetQ 1) (sS : (S κ C).State) :
    (peekSim S κ C).runFrom (relay1SimCall q) sS = (S κ C).runFrom (relayCall q) sS := by
  refine (Machine.runFrom_map (peekSim S κ C) _ _ sS).trans ?_
  refine (congrArg (_ <$> ·) (Machine.runFrom_query (peekSim S κ C) (.inr (.inr q)) sS)).trans ?_
  refine (Functor.map_map _ _ _).trans ?_
  refine Eq.trans ?_ ((Machine.runFrom_map (S κ C) _ _ sS).trans
    (congrArg (_ <$> ·) (Machine.runFrom_query (S κ C) (.inr q) sS))).symm
  exact congrArg (· <$> ((S κ C).handle (.inr q)).run sS) (funext fun (r, _) => by cases r <;> rfl)

private theorem runFrom_peekSim_simCall_map (S : Sim1) (κ : ℕ) (C : Finset (Fin 1))
    (q : AuthGMWCompNetQ 1) (g : AuthGMWCompNetR 1 → AuthGMWBCRealR 1)
    (s : AuthGMWBCRelayState 1) (sS : (S κ C).State) :
    Equiv.prodAssoc (AuthGMWBCRealR 1) Relay1State (peekSim S κ C).State <$>
        (peekSim S κ C).runFrom
          ((fun r => (g r, (⟨s, false⟩ : Relay1State))) <$> relay1SimCall q) sS =
      Prod.map id (fun x : AuthGMWBCRelayState 1 × (S κ C).State => (⟨x.1, false⟩, x.2)) <$>
        (Equiv.prodAssoc (AuthGMWBCRealR 1) (AuthGMWBCRelayState 1) (S κ C).State <$>
          (S κ C).runFrom ((fun r => (g r, s)) <$> relayCall q) sS) := by
  refine (congrArg (_ <$> ·) ((Machine.runFrom_map (peekSim S κ C) _ _ sS).trans
    (congrArg (_ <$> ·) (runFrom_peekSim_simCall S κ C q sS)))).trans ?_
  refine Eq.trans ?_ (congrArg (_ <$> ·) (congrArg (_ <$> ·)
    (Machine.runFrom_map (S κ C) _ _ sS))).symm
  simp only [Functor.map_map]
  refine (Functor.map_map _ _ _).trans (Eq.symm ?_)
  exact (Functor.map_map _ _ _).trans rfl

private theorem exec_simOne_eq_of_mem (cap : ℕ → ℕ) (S : Sim1) {C : Finset (Fin 1)}
    (h0 : (0 : Fin 1) ∈ C)
    (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1))
    (κ : ℕ) (z : List Bool) :
    exec (fAuthGMWWord 1 cap).toProtocol (compSim (peekSim S) (relayOne cap)) C Z κ z =
      exec (fAuthGMWWord 1 cap).toProtocol (compSim S (authGMWBCRelay 1 cap)) C Z κ z := by
  have hmem : ∀ i : Fin 1, i ∈ C := fun i => Subsingleton.elim i 0 ▸ h0
  let f : AuthGMWBCRelayState 1 × (S κ C).State → Relay1State × (S κ C).State :=
    fun (s, sS) => (⟨s, false⟩, sS)
  simp only [exec, execMachine, Machine.run_comp]
  refine congrArg _ (link_liftAdversary_eq_of_map_state ⟨f, ?_, ?_⟩ (Z κ z))
  · simp only [compSim, Machine.comp, peekSim, relayOne, authGMWBCRelay, pure_bind, map_bind,
      map_pure, f]
  · rintro (p | ((q | ⟨i, key⟩) | ⟨j, q⟩)) ⟨s, sS⟩
    · rfl
    · dsimp only [compSim, Machine.comp, relayOne, authGMWBCRelay, relay1Outer, relayOuter,
        StateT.run, f]
      cases hq : q.bcKey with
      | some key =>
        simp only [hmem key.sender, not_true_eq_false, false_and, ↓reduceIte]
        rfl
      | none =>
        dsimp only [relayPrivate]
        cases hpr : privateRead? q with
        | some pr =>
          rcases pr with _ | ⟨_, _, _⟩ <;>
            simp only [hmem, not_true_eq_false, false_and, ↓reduceIte] <;> rfl
        | none =>
          simp only [h0, not_true_eq_false, decide_false, Bool.and_false, Bool.or_false,
            bind_pure_comp, Functor.map_map]
          exact (runFrom_peekSim_simCall_map S κ C (.outer q)
            (fun _ => .inr (.inl .ack)) s sS).trans (Functor.map_map _ _ _)
    · dsimp only [compSim, Machine.comp, relayOne, authGMWBCRelay, relay1Outer, relayOuter,
        StateT.run, f]
      simp only [hmem i, not_true_eq_false, false_and, ↓reduceIte]
      rfl
    · cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exact runFrom_peekSim_simCall_map S κ C (.sub j' q)
          (fun r => .inr (.inr ⟨j'.succ, replySub j' r⟩)) s sS

/-! ### Ideal-world bridge: `relayOne ∘ peekSim S` vs `wrapMachine1` over `(fAuthGMW 1, S)` -/

private theorem ideal_net_preserves {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp (netSpec IdealQ1 IdealR1) α) (sF : AuthGMWState 1)
    {y : α × AuthGMWState 1}
    (hy : y ∈ (Machine.closeEval ((corruptRouter ∅ ((fAuthGMW 1 cap).toProtocol κ ∅)).runFrom
      (liftNet (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput) prog) sF)).support) :
    y.2.cap = sF.cap ∧ y.2.openVote = sF.openVote :=
  corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom (fAuthGMW 1 cap) κ ∅
    (fun s => s.cap = sF.cap ∧ s.openVote = sF.openVote)
    (fun _ _ _ hi => (Finset.notMem_empty _ hi).elim)
    (fun bq s hs r hr => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp
        (Eq.mp (congrArg (r ∈ ·.support) (ProbComp.eval_pure _)) hr)
      obtain ⟨hc, _, _, hov⟩ := AuthGMWState.onBackdoor_fields bq s
      exact ⟨hc.trans hs.1, hov.trans hs.2⟩)
    prog ⟨rfl, rfl⟩ hy

private def WrapIdealInv (cap : ℕ → ℕ) (κ : ℕ) (ws : Wrap1State) (sF : AuthGMWState 1) : Prop :=
  sF.cap = cap κ ∧ ∀ w, ws.openVotes.contains w = sF.openVote w 0 0

private noncomputable def runPeek {α : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ)
    (prog : ProbOracleComp Relay1Spec α) (st : (S κ ∅).State × AuthGMWState 1) :
    PMF (α × ((S κ ∅).State × AuthGMWState 1)) :=
  Machine.closeEval ((execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅).runFrom
    (liftNet (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput) prog) st)

private noncomputable def runSim1 {α : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ)
    (prog : ProbOracleComp OldExec1 α) (st : (S κ ∅).State × AuthGMWState 1) :
    PMF (α × ((S κ ∅).State × AuthGMWState 1)) :=
  Machine.closeEval ((execMachine (fAuthGMW 1 cap).toProtocol S κ ∅).runFrom prog st)

private theorem runPeek_pure {α : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (a : α)
    (st : (S κ ∅).State × AuthGMWState 1) : runPeek cap S κ (pure a) st = PMF.pure (a, st) :=
  Machine.closeEval_pure _

private theorem runPeek_bind {α β : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ)
    (p : ProbOracleComp Relay1Spec α) (k : α → ProbOracleComp Relay1Spec β)
    (st : (S κ ∅).State × AuthGMWState 1) :
    runPeek cap S κ (p >>= k) st =
      (runPeek cap S κ p st).bind fun y => runPeek cap S κ (k y.1) y.2 :=
  Machine.closeEval_runFrom_liftRightProgram_bind (partySpec 1 (AuthGMWInput 1) AuthGMWOutput)
    (execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅) p k st

private theorem runPeek_map {α β : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (f : α → β)
    (p : ProbOracleComp Relay1Spec α) (st : (S κ ∅).State × AuthGMWState 1) :
    runPeek cap S κ (f <$> p) st = (runPeek cap S κ p st).map fun y => (f y.1, y.2) :=
  let M := execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅
  (congrArg (fun q => Machine.closeEval (M.runFrom q st))
    (Machine.liftRightProgram_map _ f p)).trans (Machine.closeEval_runFrom_map M f _ st)

private theorem runPeek_query (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (q : PeekQ)
    (st : (S κ ∅).State × AuthGMWState 1) :
    runPeek cap S κ (queryNet q) st =
      Machine.closeEval (((execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅).handle
        (.inr q)).run st) :=
  let M := execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅
  (congrArg (fun p => Machine.closeEval (M.runFrom p st))
    (Machine.liftRightProgram_query _ _)).trans
      (congrArg Machine.closeEval (Machine.runFrom_query M (.inr q) st))

private theorem runSim1_pure {α : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (a : α)
    (st : (S κ ∅).State × AuthGMWState 1) : runSim1 cap S κ (pure a) st = PMF.pure (a, st) :=
  Machine.closeEval_pure _

private theorem runSim1_bind {α β : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ)
    (p : ProbOracleComp OldExec1 α) (k : α → ProbOracleComp OldExec1 β)
    (st : (S κ ∅).State × AuthGMWState 1) :
    runSim1 cap S κ (p >>= k) st =
      (runSim1 cap S κ p st).bind fun y => runSim1 cap S κ (k y.1) y.2 :=
  Machine.closeEval_runFrom_bind (execMachine (fAuthGMW 1 cap).toProtocol S κ ∅) p k st

private theorem runSim1_map {α β : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (f : α → β)
    (p : ProbOracleComp OldExec1 α) (st : (S κ ∅).State × AuthGMWState 1) :
    runSim1 cap S κ (f <$> p) st = (runSim1 cap S κ p st).map fun y => (f y.1, y.2) :=
  Machine.closeEval_runFrom_map (execMachine (fAuthGMW 1 cap).toProtocol S κ ∅) f p st

private theorem runSim1_netCall (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (q : AuthGMWCompNetQ 1)
    (st : (S κ ∅).State × AuthGMWState 1) :
    runSim1 cap S κ (wrapNetCall q) st =
      (Machine.closeEval ((corruptRouter ∅ ((fAuthGMW 1 cap).toProtocol κ ∅)).runFrom
        (liftNet (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput)
          (((S κ ∅).handle (.inr q)).run st.1)) st.2)).map
        fun y => (match y.1.1 with | .inr r => r | .inl _ => .inl .ack, (y.1.2, y.2)) :=
  let MS := execMachine (fAuthGMW 1 cap).toProtocol S κ ∅
  (runSim1_map cap S κ _ _ st).trans ((congrArg (PMF.map _)
    ((congrArg Machine.closeEval (Machine.runFrom_query MS (.inr (.inr q)) st)).trans
      (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _))).trans (PMF.map_comp _ _ _))

private theorem runPeek_simCall (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (q : AuthGMWCompNetQ 1)
    (st : (S κ ∅).State × AuthGMWState 1) :
    runPeek cap S κ (relay1SimCall q) st = runSim1 cap S κ (wrapNetCall q) st := by
  let R := corruptRouter ∅ ((fAuthGMW 1 cap).toProtocol κ ∅)
  refine Eq.trans ?_ (runSim1_netCall cap S κ q st).symm
  refine (runPeek_map cap S κ _ _ st).trans ((congrArg (PMF.map _)
    ((runPeek_query cap S κ (.inr (.inr q)) st).trans
      ((Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans
        (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval (R.runFrom p st.2))
          (Machine.liftRightProgram_map _ _ _)).trans
            (Machine.closeEval_runFrom_map R _ _ st.2)))))).trans ?_)
  refine (congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans ?_)
  exact congrArg (PMF.map · _) (funext fun ((r, _), _) => by cases r <;> rfl)

private theorem runSim1_netCall_inv {cap : ℕ → ℕ} {S : Sim1} {κ : ℕ} {ws : Wrap1State}
    {sS : (S κ ∅).State} {sF : AuthGMWState 1} (h : WrapIdealInv cap κ ws sF)
    (q : AuthGMWCompNetQ 1) {y : AuthGMWCompNetR 1 × ((S κ ∅).State × AuthGMWState 1)}
    (hy : y ∈ (runSim1 cap S κ (wrapNetCall q) (sS, sF)).support) :
    WrapIdealInv cap κ ws y.2.2 := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (Eq.mp (congrArg (y ∈ ·.support) (runSim1_netCall cap S κ q (sS, sF))) hy)
  obtain ⟨hc, hov⟩ := ideal_net_preserves cap κ (((S κ ∅).handle (.inr q)).run sS) sF hu
  exact ⟨hc.trans h.1, fun w => (h.2 w).trans (by rw [hov])⟩

private theorem runPeek_backCall (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (bq : AuthGMWBackQ 1)
    (sS : (S κ ∅).State) (sF : AuthGMWState 1) :
    runPeek cap S κ (relay1BackCall bq) (sS, sF) =
      PMF.pure ((sF.onBackdoor bq).1, (sS, (sF.onBackdoor bq).2)) := by
  let R := corruptRouter ∅ ((fAuthGMW 1 cap).toProtocol κ ∅)
  have hq : Machine.closeEval (R.runFrom (liftNet (n := 1) (In := AuthGMWInput 1)
      (Out := AuthGMWOutput) (queryNet (.inr bq))) sF) =
      PMF.pure (.inr (sF.onBackdoor bq).1, (sF.onBackdoor bq).2) :=
    (congrArg (fun p => Machine.closeEval (R.runFrom p sF))
      (Machine.liftRightProgram_query _ _)).trans
      ((congrArg Machine.closeEval (Machine.runFrom_query R (.inr (.inr bq)) sF)).trans
        ((closeEval_corruptRouter_inr_inr ∅ ((fAuthGMW 1 cap).toProtocol κ ∅) bq sF).trans
          ((congrArg (PMF.map _) ((Machine.closeEval_sample _).trans (ProbComp.eval_pure _))).trans
            (PMF.pure_map _ _))))
  refine (runPeek_map cap S κ _ _ (sS, sF)).trans ((congrArg (PMF.map _)
    ((runPeek_query cap S κ (.inl (.inr bq)) (sS, sF)).trans
      ((Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans
        ((congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval (R.runFrom p sF))
          (Machine.liftRightProgram_map _ _ _)).trans
            ((Machine.closeEval_runFrom_map R _ _ sF).trans
              ((congrArg (PMF.map _) hq).trans (PMF.pure_map _ _))))).trans
                (PMF.pure_map _ _))))).trans (PMF.pure_map _ _))

private theorem closeEval_execIdeal_party {Q R : Type} (cap : ℕ → ℕ)
    (S : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBackQ 1) (AuthGMWBackR 1) Q R)
    (κ : ℕ) (i : Fin 1) (x : AuthGMWInput 1) (sS : (S κ ∅).State) (sF : AuthGMWState 1) :
    Machine.closeEval (((execMachine (fAuthGMW 1 cap).toProtocol S κ ∅).handle
        (.inl (i, x))).run (sS, sF)) =
      PMF.pure ((sF.onInput i x).1, (sS, (sF.onInput i x).2)) :=
  (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem (fAuthGMW 1 cap).toProtocol S κ ∅
    (Finset.notMem_empty i) x (sS, sF))).trans
    ((Machine.closeEval_map _ _).trans ((congrArg (PMF.map _)
      ((Machine.closeEval_sample _).trans (ProbComp.eval_pure _))).trans (PMF.pure_map _ _)))

private theorem wrapIdeal_openReady {cap : ℕ → ℕ} {S : Sim1} {κ w : ℕ} {ws : Wrap1State}
    {sS : (S κ ∅).State} {sF : AuthGMWState 1} (h : WrapIdealInv cap κ ws sF)
    (hw : w < sF.cap) (hvg : (ws.r1.base.view 0).get (.openReady 0 w 0) = none) :
    let o : Option Bool :=
      if ws.r1.zeroInit && (sF.wires w).isSome && sF.openVote w 0 0 then some true else none
    runPeek cap S κ (relay1OpenReady w ws.r1) (sS, sF) =
      (runSim1 cap S κ (wrapNetCall (.outer (.startOpen 0 w 0))) (sS, sF)).map
        (fun y => (o, y.2)) ∧
    runSim1 cap S κ (wrapOpenReady w ws) (sS, sF) =
      (runSim1 cap S κ (wrapNetCall (.outer (.startOpen 0 w 0))) (sS, sF)).map
        (fun y => (o, y.2)) := by
  have hqi : (sF.onInput 0 (.queryWire w)).2 = sF ∧
      decide ((sF.onInput 0 (.queryWire w)).1 = some .wireReady) = (sF.wires w).isSome := by
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> simp_all
  have hqp : runSim1 cap S κ (ProbOracleComp.query (spec := OldExec1) (.inl (0, .queryWire w)))
      (sS, sF) = PMF.pure ((sF.onInput 0 (.queryWire w)).1, (sS, sF)) :=
    (congrArg Machine.closeEval (Machine.runFrom_query
      (execMachine (fAuthGMW 1 cap).toProtocol S κ ∅) (.inl (0, .queryWire w)) (sS, sF))).trans
      ((closeEval_execIdeal_party cap S κ 0 (.queryWire w) sS sF).trans (by rw [hqi.1]))
  constructor
  · simp only [relay1OpenReady, hvg, runPeek_bind, runPeek_backCall, PMF.pure_bind,
      AuthGMWState.onBackdoor, ite_eq_left hw, backWireDefined, backOpenVoted, runPeek_simCall,
      runPeek_pure]
    exact PMF.bind_pure_comp _ _
  · simp only [wrapOpenReady, hvg, runSim1_bind, runSim1_pure]
    refine (congrArg (fun p => PMF.bind p _) hqp).trans ((PMF.pure_bind _ _).trans ?_)
    dsimp only
    rw [hqi.2, h.2 w]
    exact PMF.bind_pure_comp _ _

private theorem wrapIdeal_outer {cap : ℕ → ℕ} {S : Sim1} {κ : ℕ} {ws : Wrap1State}
    {sS : (S κ ∅).State} {sF : AuthGMWState 1} (h : WrapIdealInv cap κ ws sF)
    (q : AuthGMWBCNetQ 1) :
    runPeek cap S κ (relay1Outer κ (cap κ) ∅ q ws.r1) (sS, sF) =
      (runSim1 cap S κ (wrapOuter κ (cap κ) q ws) (sS, sF)).map (fun y => (y.1.r1, y.2)) ∧
    ∀ y ∈ (runSim1 cap S κ (wrapOuter κ (cap κ) q ws) (sS, sF)).support,
      WrapIdealInv cap κ y.1 y.2.2 := by
  have hpure : ∀ r1', relay1Outer κ (cap κ) ∅ q ws.r1 = pure r1' →
      wrapOuter κ (cap κ) q ws = pure { ws with r1 := r1' } →
      runPeek cap S κ (relay1Outer κ (cap κ) ∅ q ws.r1) (sS, sF) =
        (runSim1 cap S κ (wrapOuter κ (cap κ) q ws) (sS, sF)).map (fun y => (y.1.r1, y.2)) ∧
      ∀ y ∈ (runSim1 cap S κ (wrapOuter κ (cap κ) q ws) (sS, sF)).support,
        WrapIdealInv cap κ y.1 y.2.2 := fun r1' hl hr => by
    rw [hl, hr, runPeek_pure, runSim1_pure, PMF.pure_map]
    exact ⟨rfl, fun _ hy => ((PMF.mem_support_pure_iff _ _).mp hy).symm ▸ h⟩
  cases q with
  | recv i key =>
    by_cases hv : key.valid κ (cap κ) = true
    · exact hpure { ws.r1 with base := receive κ (cap κ) i key ws.r1.base }
        (by simp [relay1Outer, hv]) (by simp [wrapOuter, hv])
    · exact hpure ws.r1 (by simp [relay1Outer, hv]) (by simp [wrapOuter, hv])
  | step q =>
    cases hq : q.bcKey with
    | none =>
      cases hpr : privateRead? q with
      | some _ => exact hpure ws.r1 (by simp [relay1Outer, hq, hpr]) (by simp [wrapOuter, hq, hpr])
      | none =>
        have hR : runSim1 cap S κ (wrapOuter κ (cap κ) (.step q) ws) (sS, sF) =
            (runSim1 cap S κ (wrapNetCall (.outer q)) (sS, sF)).map fun y =>
              ({ ws with r1 := { ws.r1 with zeroInit := ws.r1.zeroInit || isInitZero q } },
                y.2) := by
          simp only [wrapOuter, hq, hpr, runSim1_bind, runSim1_pure]
          exact PMF.bind_pure_comp _ _
        refine ⟨?_, fun _ hy => let ⟨_, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
          he ▸ runSim1_netCall_inv h (.outer q) hz⟩
        simp only [relay1Outer, hq, hpr, Finset.notMem_empty, not_false_eq_true, decide_true,
          Bool.and_true, runPeek_bind, runPeek_simCall, runPeek_pure, hR, PMF.map_comp,
          Function.comp_def]
        exact PMF.bind_pure_comp _ _
    | some key =>
      by_cases hv : key.valid κ (cap κ) = true
      · cases key with
        | syncChallenge _ | syncResponse _ =>
          exact hpure ws.r1 (by simp [relay1Outer, hq, hv]) (by simp [wrapOuter, hq, hv])
        | openReady i w r =>
          cases hvg : (ws.r1.base.view 0).get (.openReady 0 w 0) with
          | some b =>
            exact hpure { ws.r1 with base := emit κ (cap κ) (.openReady i w r) b ws.r1.base }
              (by simp [relay1Outer, hq, hv, relay1OpenReady, hvg])
              (by simp [wrapOuter, hq, hv, wrapOpenReady, hvg])
          | none =>
            obtain ⟨hP, hW⟩ :=
              wrapIdeal_openReady (S := S) (sS := sS) h (h.1.symm ▸ of_decide_eq_true hv) hvg
            let o : Option Bool :=
              if ws.r1.zeroInit && (sF.wires w).isSome && sF.openVote w 0 0 then some true else none
            let b' := o.elim ws.r1.base fun b => emit κ (cap κ) (.openReady i w r) b ws.r1.base
            have hR : runSim1 cap S κ (wrapOuter κ (cap κ) (.step q) ws) (sS, sF) =
                (runSim1 cap S κ (wrapNetCall (.outer (.startOpen 0 w 0))) (sS, sF)).map
                  fun y => ({ ws with r1 := { ws.r1 with base := b' } }, y.2) := by
              simp only [wrapOuter, hq, hv, ↓reduceIte, runSim1_map, hW, PMF.map_comp,
                Function.comp_def, b', o]
            refine ⟨?_, fun _ hy => let ⟨_, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
              he ▸ runSim1_netCall_inv h (.outer (.startOpen 0 w 0)) hz⟩
            simp only [relay1Outer, hq, hv, Finset.notMem_empty, not_false_eq_true, and_self,
              ↓reduceIte, runPeek_map, hP, hR, PMF.map_comp, Function.comp_def, b', o]
      · exact hpure ws.r1 (by simp [relay1Outer, hq, hv]) (by simp [wrapOuter, hq, hv])

private theorem closeEval_relayOne_inr (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (q : AuthGMWBCRealQ 1)
    (r1 : Relay1State) (st : (S κ ∅).State × AuthGMWState 1) :
    Machine.closeEval ((((liftAdversary (relayOne cap κ ∅)).comp
        (execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅)).handle (.inr q)).run (r1, st)) =
      (runPeek cap S κ (((relayOne cap κ ∅).handle q).run r1) st).map
        fun y => (y.1.1, (y.1.2, y.2)) :=
  Machine.closeEval_map (Equiv.prodAssoc _ _ _) _

private theorem closeEval_relayOne_inl (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (x : AuthGMWInput 1)
    (r1 : Relay1State) (sS : (S κ ∅).State) (sF : AuthGMWState 1) :
    Machine.closeEval ((((liftAdversary (relayOne cap κ ∅)).comp
        (execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅)).handle
          (.inl (0, x))).run (r1, (sS, sF))) =
      PMF.pure ((sF.onInput 0 x).1, (r1, (sS, (sF.onInput 0 x).2))) := by
  let MP := execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅
  have hrun : Machine.closeEval (MP.runFrom ((StateT.lift (queryParty (AdvQ := PeekQ)
      (AdvR := PeekR) (Out := AuthGMWOutput) 0 x)).run r1) (sS, sF)) =
      PMF.pure (((sF.onInput 0 x).1, r1), (sS, (sF.onInput 0 x).2)) := by
    rw [StateT.run_lift, bind_pure_comp]
    exact (Machine.closeEval_runFrom_map MP _ _ (sS, sF)).trans
      ((congrArg (PMF.map _) ((congrArg Machine.closeEval
        (Machine.runFrom_query MP (.inl (0, x)) (sS, sF))).trans
          (closeEval_execIdeal_party cap (peekSim S) κ 0 x sS sF))).trans (PMF.pure_map _ _))
  exact (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans
    ((congrArg (PMF.map _) hrun).trans (PMF.pure_map _ _))

private theorem closeEval_relayOne_inr_pure (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ) (q : AuthGMWBCRealQ 1)
    (r1 r1' : Relay1State) (r : AuthGMWBCRealR 1) (st : (S κ ∅).State × AuthGMWState 1)
    (hq : ((relayOne cap κ ∅).handle q).run r1 = pure (r, r1')) :
    Machine.closeEval ((((liftAdversary (relayOne cap κ ∅)).comp
        (execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅)).handle (.inr q)).run (r1, st)) =
      PMF.pure (r, (r1', st)) :=
  (closeEval_relayOne_inr cap S κ q r1 st).trans ((congrArg (PMF.map _)
    ((congrArg (runPeek cap S κ · st) hq).trans (runPeek_pure cap S κ _ st))).trans
      (PMF.pure_map _ _))

private theorem closeEval_relayOne_inr_map {α : Type} (cap : ℕ → ℕ) (S : Sim1) (κ : ℕ)
    (q : AuthGMWBCRealQ 1) (r1 : Relay1State) (st : (S κ ∅).State × AuthGMWState 1)
    (g : α → AuthGMWBCRealR 1 × Relay1State) (p : ProbOracleComp Relay1Spec α)
    (d : PMF (α × ((S κ ∅).State × AuthGMWState 1)))
    (hq : ((relayOne cap κ ∅).handle q).run r1 = g <$> p) (hp : runPeek cap S κ p st = d) :
    Machine.closeEval ((((liftAdversary (relayOne cap κ ∅)).comp
        (execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅)).handle (.inr q)).run (r1, st)) =
      d.map fun y => ((g y.1).1, ((g y.1).2, y.2)) :=
  (closeEval_relayOne_inr cap S κ q r1 st).trans ((congrArg (PMF.map _)
    ((congrArg (runPeek cap S κ · st) hq).trans ((runPeek_map cap S κ g p st).trans
      (congrArg (PMF.map _) hp)))).trans (PMF.map_comp _ _ _))

private theorem WrapIdealInv.of_partyInput {cap : ℕ → ℕ} {κ : ℕ} {ws : Wrap1State}
    {sF : AuthGMWState 1} (h : WrapIdealInv cap κ ws sF) (x : AuthGMWInput 1) :
    WrapIdealInv cap κ { ws with openVotes := updVotes (cap κ) x ws.openVotes }
      (sF.onInput 0 x).2 := by
  cases x with
  | openTo w₀ r₀ =>
    simp only [WrapIdealInv, AuthGMWState.onInput, Subsingleton.elim r₀ 0, h.1]
    split_ifs with hw
    · refine ⟨rfl, fun w => ?_⟩
      simp only [updVotes_contains, ite_eq_left hw, h.2 w]
      by_cases hww : w = w₀ <;> simp [hww]
    · exact ⟨h.1, fun w => (updVotes_contains _ _ _ w).trans ((ite_eq_right hw).trans (h.2 w))⟩
  | _ =>
    dsimp only [WrapIdealInv, AuthGMWState.onInput, updVotes]
    split_ifs <;> exact h

private theorem eval_wrapIdeal_eq (cap : ℕ → ℕ) (S : Sim1)
    (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMW 1 cap).toProtocol (compSim (peekSim S) (relayOne cap)) ∅ Z κ z).eval =
      (exec (fAuthGMW 1 cap).toProtocol S ∅
        (fun κ' z' => (wrapMachine1 cap κ').link (Z κ' z')) κ z).eval := by
  let MP := execMachine (fAuthGMW 1 cap).toProtocol (peekSim S) κ ∅
  let MS := execMachine (fAuthGMW 1 cap).toProtocol S κ ∅
  let M₁ := (liftAdversary (relayOne cap κ ∅)).comp MP
  have hL : exec (fAuthGMW 1 cap).toProtocol (compSim (peekSim S) (relayOne cap)) ∅ Z κ z =
      M₁.run (Z κ z) := by
    simp only [M₁, MP, exec, execMachine, compSim, Machine.run_comp, Machine.liftRight_comp,
      Machine.link_comp]
  rw [hL]
  refine Eq.trans ?_ (congrArg ProbComp.eval (Machine.run_comp (wrapMachine1 cap κ) MS (Z κ z)))
  have hbp {α β : Type} (p : ProbComp α) (g : α → β) :
      (p >>= fun a => pure (g a)).eval = p.eval.map g :=
    (ProbComp.eval_bind p _).trans ((congrArg (PMF.bind _)
      (funext fun _ => ProbComp.eval_pure _)).trans (PMF.bind_pure_comp _ _))
  have hiS : MS.init.eval = (S κ ∅).init.eval.map fun sS =>
      (sS, ({ cap := cap κ, canAbort := decide (∅ : Finset (Fin 1)).Nonempty } : AuthGMWState 1)) :=
    hbp (S κ ∅).init _
  refine eval_wrapMachine1_eq_of_inv cap κ M₁ MS (fun ws t => WrapIdealInv cap κ ws t.2)
    (fun ws t => (ws.r1, t)) (hbp MP.init _)
    (fun t ht => by
      obtain ⟨_, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (Eq.mp (congrArg (t ∈ ·.support) hiS) ht)
      exact he ▸ ⟨rfl, fun _ => rfl⟩)
    (fun x ws ⟨sS, sF⟩ h => ?_)
    (fun i x ws t _ => closeEval_relayOne_inr_pure cap S κ (.inl (i, x)) ws.r1 ws.r1 _ t rfl)
    (fun q ws ⟨sS, sF⟩ h =>
      let ho := wrapIdeal_outer h q
      ⟨(closeEval_relayOne_inr_map cap S κ (.inr (.outer q)) ws.r1 (sS, sF)
        _ _ _ rfl ho.1).trans (PMF.map_comp _ _ _), ho.2⟩)
    (fun q ws t h => ⟨closeEval_relayOne_inr_pure cap S κ (.inr (.sub 0 q)) ws.r1 _ _ t rfl, h⟩)
    (fun j q ws ⟨sS, sF⟩ h => ⟨closeEval_relayOne_inr_map cap S κ (.inr (.sub j.succ q)) ws.r1
      (sS, sF) _ _ _ rfl (runPeek_simCall cap S κ (.sub j q) (sS, sF)),
      fun _ hy => runSim1_netCall_inv h (.sub j q) hy⟩) (Z κ z)
  have hS := closeEval_execIdeal_party cap S κ 0 x sS sF
  let gp : Option AuthGMWOutput × ((S κ ∅).State × AuthGMWState 1) → _ :=
    fun y => (y.1, (ws.r1, y.2))
  exact ⟨(closeEval_relayOne_inl cap S κ x ws.r1 sS sF).trans
      ((congrArg (PMF.map gp) hS).trans (PMF.pure_map gp _)).symm,
    fun y hy => ((PMF.mem_support_pure_iff _ _).mp
      (Eq.mp (congrArg (y ∈ ·.support) hS) hy)).symm ▸ h.of_partyInput x⟩

end AuthGMWBCRelay

open AuthGMWBCRelay Cslib.Crypto in
/-- Intermediate step of `#1212` (exact single-party simulation in this library's pull-based
word-port model, not ITM UC [Canetti2020]): at `n = 1`, for every static corruption set `C`,
capacity schedule `cap`, environment `Z`, security parameter `κ`, and auxiliary input `z`,
`authGMWWordProtocolOfBC 1 cap` under `dummyAdversary` has the exact same output distribution as
`(fAuthGMWWord 1 cap).toProtocol` under `authGMWSimWordOfBC 1 cap`. -/
public theorem eval_exec_authGMWWordProtocolOfBC_one_eq (cap : ℕ → ℕ) (C : Finset (Fin 1))
    (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfBC 1 cap) (dummyAdversary 1 _ _) C Z κ z).eval =
      (exec (fAuthGMWWord 1 cap).toProtocol (authGMWSimWordOfBC 1 cap) C Z κ z).eval := by
  by_cases hC : C.Nonempty
  · obtain ⟨i, hi⟩ := hC
    have h0 : (0 : Fin 1) ∈ C := Subsingleton.elim i 0 ▸ hi
    have hcard : C.card = 1 := le_antisymm (card_finset_fin_le C) (Finset.card_pos.mpr ⟨0, h0⟩)
    have hadv := advantage_authGMWWord_compSim_le 1 cap (authGMWBCRelay 1 cap) C Z κ z
    simp only [hcard, Nat.sub_self, mul_zero, zero_mul, Nat.cast_zero] at hadv
    rw [eval_exec_authGMWWordProtocolOfBC_eq cap C Z κ z (fun _ => .inl ⟨0, h0⟩),
      Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hadv)]
    exact (congrArg ProbComp.eval (exec_simOne_eq_of_mem cap (authGMWSimWord 1 cap) h0 Z κ z)).symm
  · obtain rfl : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    let Z' : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWRealQ 1) (AuthGMWRealR 1) :=
      fun κ' z' => (wrapMachine1 cap κ').link (Z κ' z')
    have hadv := advantage_authGMWWord_dummy_le 1 cap ∅ Z' κ z
    simp only [Finset.card_empty, zero_mul, Nat.cast_zero, mul_zero] at hadv
    rw [eval_exec_bcProto_eq_abs, exec_dummyAdversary, eval_wrapReal_eq, Machine.run_comp]
    refine (by rw [eval_exec_oldProto_eq_abs, exec_dummyAdversary] :
      _ = (exec (authGMWWordProtocol 1 cap) (dummyAdversary 1 _ _) ∅ Z' κ z).eval).trans ?_
    rw [Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hadv), eval_exec_fAuthGMWWord_eq]
    exact (eval_wrapIdeal_eq cap (authGMWSimWord 1 cap) Z κ z).symm.trans
      (eval_exec_fAuthGMWWord_eq 1 cap _ ∅ Z κ z).symm

end Cslib.Crypto.Protocols.UC
