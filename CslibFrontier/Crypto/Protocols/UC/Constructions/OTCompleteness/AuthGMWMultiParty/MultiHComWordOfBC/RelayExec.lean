/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Relay
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Exact Relay Equivalence for the Explicit-Broadcast Commitment Protocol

`eval_exec_multiHComWordProtocolOfBC_eq`: for every environment and every static corruption set, the
explicit-broadcast protocol `multiHComWordProtocolOfBC n cap` under the dummy adversary has exactly
the output distribution of the shared-transcript protocol `multiHComWordProtocol n cap` under the
relay `multiHComBCRelay n cap` (#1212). No error is incurred and no bound on calls is needed.

The proof couples the two executions activation by activation: a state of the relay execution
determines the state of the explicit-broadcast execution (`MultiHComBCRelay.replay`), and
`MultiHComBCRelay.RelayInv` is preserved.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComWordProtocolOfBC_eq`: exact execution equality.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

namespace Cslib.Crypto.Protocols.UC

namespace MultiHComBCRelay

open Cslib.Probability MultiHComProtocolWord MultiHComBroadcast

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : MultiHComBCRelayState n}
  {pub : MultiHComPubWordState n} {hm : PairBanks n}

private theorem map_map_eq {α β γ ε : Type} {P : PMF α} {Q : PMF ε} {k : ε → α} {g : α → β}
    {f : β → γ} {h : ε → γ} (hP : P = Q.map k) (hf : ∀ y, f (g (k y)) = h y) :
    (P.map g).map f = Q.map h := by
  rw [hP, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · Q) (funext hf)

private theorem map_eq_of_eq_map {α γ ε : Type} {P : PMF α} {Q : PMF ε} {k : ε → α} {f : α → γ}
    {h : ε → γ} (hP : P = Q.map k) (hf : ∀ y, f (k y) = h y) : P.map f = Q.map h := by
  rw [hP, PMF.map_comp]
  exact congrArg (PMF.map · Q) (funext hf)

private theorem map_eq_pure {α β : Type} {P : PMF α} {a : α} {f : α → β} {b : β}
    (hP : P = PMF.pure a) (hf : f a = b) : P.map f = PMF.pure b := by
  rw [hP, PMF.pure_map, hf]

/-! ### One activation of the two executions -/

private theorem closeEval_new_outer (q : MultiHComBCNetQ n) (st : MultiHComBCWordState n)
    (sl : SlotStates cap κ C) :
    Machine.closeEval (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (st, sl)) =
      (runSlots cap κ C (multiHComBCNetHandle κ (cap κ) C q st) sl).map
        fun y => (.inr (.inl y.1.1), (y.1.2, y.2)) := by
  let R := hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C
  refine (closeEval_corruptRouter_inr_inr C (multiHComWordProtocolOfBC n cap κ C) (.outer q)
    (st, sl)).trans ?_
  have hrun : Machine.closeEval (R.runFrom (liftHetMultiParty
      (((Sum.inl : MultiHComNetR → MultiHComBCCompNetR n) <$>
        (multiHComHybridWordOfBC n cap κ C).handle (.inr q)).run st)) sl) =
        (runSlots cap κ C (multiHComBCNetHandle κ (cap κ) C q st) sl).map
          fun y => (((Sum.inl y.1.1 : MultiHComBCCompNetR n), y.1.2), y.2) := by
    refine (congrArg (fun P => Machine.closeEval (R.runFrom (liftHetMultiParty P) sl))
      (StateT.run_map _ _ _)).trans ?_
    refine (congrArg (fun P => Machine.closeEval (R.runFrom P sl))
      (liftHetMultiParty_map _ _)).trans ?_
    refine (congrArg Machine.closeEval (Machine.runFrom_map R _ _ sl)).trans ?_
    exact Machine.closeEval_map _ _
  refine (congrArg (PMF.map _) (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _)).trans ?_
  exact map_map_eq hrun (by exact fun _ => rfl)

private theorem closeEval_new_sub (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j))
    (st : MultiHComBCWordState n) (sl : SlotStates cap κ C) :
    Machine.closeEval (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle
        (.inr (.inr (.sub j q)))).run (st, sl)) =
      (Machine.closeEval (((corruptRouter C (multiHComBCSubFamily n cap j κ C)).handle
        (.inr q)).run (sl j))).map
          fun y => (.inr (.inr ⟨j, y.1⟩), (st, Function.update sl j y.2)) := by
  let R := hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C
  refine (closeEval_corruptRouter_inr_inr C (multiHComWordProtocolOfBC n cap κ C) (.sub j q)
    (st, sl)).trans ?_
  have hrun : Machine.closeEval (R.runFrom ((StateT.lift ((fun r : RoutedNetR
      (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j) => (Sum.inr ⟨j, r⟩ :
        MultiHComBCCompNetR n)) <$>
          ProbOracleComp.query (spec := hetSessionSpec n (MultiHComBCSubIn n) (MultiHComBCSubOut n)
            (fun j => RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j))
            fun j => RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j))
            ⟨j, .inr q⟩)).run st) sl) =
        (Machine.closeEval (((corruptRouter C (multiHComBCSubFamily n cap j κ C)).handle
          (.inr q)).run (sl j))).map
            fun y => (((Sum.inr ⟨j, y.1⟩ : MultiHComBCCompNetR n), st),
              Function.update sl j y.2) := by
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    refine (congrArg Machine.closeEval (Machine.runFrom_map R _ _ sl)).trans ?_
    refine (Machine.closeEval_map _ _).trans ?_
    refine (congrArg (PMF.map _) ((congrArg Machine.closeEval
      (Machine.runFrom_query R ⟨j, .inr q⟩ sl)).trans (Machine.closeEval_map _ _))).trans ?_
    exact PMF.map_comp _ _ _
  refine (congrArg (PMF.map _) (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _)).trans ?_
  exact map_map_eq hrun (by exact fun _ => rfl)

private theorem closeEval_relay (q : MultiHComBCRealQ n) (s : MultiHComBCRelayState n)
    (st : MultiHComHybridWordState n × PairBanks n) :
    Machine.closeEval (((execMachine (multiHComWordProtocol n cap) (multiHComBCRelay n cap)
        κ C).handle (.inr q)).run (s, st)) =
      (runRelay cap κ C (((multiHComBCRelay n cap κ C).handle q).run s) st).map
        fun y => (y.1.1, (y.1.2, y.2)) :=
  Machine.closeEval_map (Equiv.prodAssoc _ _ _) _

private theorem closeEval_new_party (i : Fin n) (x : MultiHComInput n)
    (st : MultiHComBCWordState n) (sl : SlotStates cap κ C) :
    Machine.closeEval (((multiHComWordProtocolOfBC n cap κ C).handle (.inl (i, x))).run (st, sl)) =
      if i ∈ C then PMF.pure (none, (st, sl))
      else PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        ({ st with party := Function.update st.party i ((st.party i).stepInput (cap κ) i x).2 },
          sl)) := by
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  dsimp only [pkgMultiHybridWrap, multiHComHybridWordOfBC, StateT.run]
  split_ifs <;> exact PMF.pure_map _ _

private theorem closeEval_old_party (i : Fin n) (x : MultiHComInput n)
    (st : MultiHComHybridWordState n) (hm : PairBanks n) :
    Machine.closeEval (((multiHComWordProtocol n cap κ C).handle (.inl (i, x))).run (st, hm)) =
      if i ∈ C then PMF.pure (none, (st, hm))
      else PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        (st.updParty i ((st.party i).stepInput (cap κ) i x).2, hm)) := by
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  dsimp only [pkgMultiHybridWrap, multiHComHybridWord, StateT.run]
  split_ifs <;> exact PMF.pure_map _ _

private theorem closeEval_relay_party (p : Fin n × MultiHComInput n) (s : MultiHComBCRelayState n)
    (st : MultiHComHybridWordState n × PairBanks n) :
    Machine.closeEval (((execMachine (multiHComWordProtocol n cap) (multiHComBCRelay n cap)
        κ C).handle (.inl p)).run (s, st)) =
      (Machine.closeEval (((corruptRouter C (multiHComWordProtocol n cap κ C)).handle
        (.inl p)).run st)).map fun y => (y.1, (s, y.2)) := by
  let R := corruptRouter C (multiHComWordProtocol n cap κ C)
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  have hrun : R.runFrom ((StateT.lift (queryParty (AdvQ := MultiHComRealQ n)
      (AdvR := MultiHComRealR n) (Out := MultiHComOutput n) p.1 p.2)).run s) st =
        (fun y => ((y.1, s), y.2)) <$> (R.handle (.inl p)).run st := by
    rw [StateT.run_lift, bind_pure_comp]
    refine (Machine.runFrom_map R _ _ st).trans ?_
    exact congrArg (_ <$> ·) (Machine.runFrom_query R (.inl p) st)
  refine (congrArg (PMF.map _) ((congrArg Machine.closeEval hrun).trans
    (Machine.closeEval_map _ _))).trans ?_
  exact PMF.map_comp _ _ _

/-- One activation has the same effect in both executions and preserves the invariant. -/
private def ActivationAgrees (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (s : MultiHComBCRelayState n × (MultiHComHybridWordState n × PairBanks n))
    (q : (Fin n × MultiHComInput n) ⊕ MultiHComBCRealQ n) : Prop :=
  let M := (execMachine (multiHComWordProtocol n cap) (multiHComBCRelay n cap) κ C)
  Machine.closeEval (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle q).run
      (replay cap κ C s)) =
    (Machine.closeEval ((M.handle q).run s)).map (fun y => (y.1, replay cap κ C y.2)) ∧
  ∀ y ∈ (Machine.closeEval ((M.handle q).run s)).support,
    RelayInv cap κ C y.2.1 y.2.2.1.pub y.2.2.2

private theorem activation_of_pure
    {s s' : MultiHComBCRelayState n × (MultiHComHybridWordState n × PairBanks n)}
    {q : (Fin n × MultiHComInput n) ⊕ MultiHComBCRealQ n}
    {r : protocolSpec n (MultiHComInput n) (MultiHComOutput n) (MultiHComBCRealQ n)
      (MultiHComBCRealR n) q}
    (h : RelayInv cap κ C s'.1 s'.2.1.pub s'.2.2)
    (hl : Machine.closeEval (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle q).run
      (replay cap κ C s)) = PMF.pure (r, replay cap κ C s'))
    (hr : Machine.closeEval (((execMachine (multiHComWordProtocol n cap)
      (multiHComBCRelay n cap) κ C).handle q).run s) = PMF.pure (r, s')) :
    ActivationAgrees cap κ C s q := by
  refine ⟨hl.trans (map_eq_pure hr (by rfl)).symm, fun y hy => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp ((congrArg (y ∈ PMF.support ·) hr).mp hy)
  exact h

private theorem activation_party {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (i : Fin n) (x : MultiHComInput n) :
    ActivationAgrees cap κ C (s, (st, hm)) (.inl (i, x)) := by
  by_cases hi : i ∈ C
  · refine activation_of_pure (s' := (s, (st, hm))) (r := none) h ?_ ?_
    · exact (closeEval_corruptRouter_inl C _ i x _).trans (ite_eq_left hi)
    · refine (closeEval_relay_party (i, x) s (st, hm)).trans ?_
      exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inl C _ i x _).trans
        (ite_eq_left hi))).trans (PMF.pure_map _ _)
  · refine activation_of_pure
      (s' := (s, (st.updParty i ((st.party i).stepInput (cap κ) i x).2, hm)))
      (r := ((st.party i).stepInput (cap κ) i x).1) h ?_ ?_
    · exact (closeEval_corruptRouter_inl C _ i x _).trans ((ite_eq_right hi).trans
        ((closeEval_new_party i x _ _).trans (ite_eq_right hi)))
    · refine (closeEval_relay_party (i, x) s (st, hm)).trans ?_
      exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inl C _ i x _).trans
        ((ite_eq_right hi).trans ((closeEval_old_party i x st hm).trans
          (ite_eq_right hi))))).trans (PMF.pure_map _ _)

private theorem activation_routedParty {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (i : Fin n) (x : MultiHComInput n) :
    ActivationAgrees cap κ C (s, (st, hm)) (.inr (.inl (i, x))) := by
  refine activation_of_pure (s' := (s, (st, hm))) (r := .inl none) h ?_ ?_
  · by_cases hi : i ∈ C
    · refine (closeEval_corruptRouter_inr_inl_mem C _ hi x _).trans ?_
      exact (congrArg (PMF.map _) ((closeEval_new_party i x _ _).trans (ite_eq_left hi))).trans
        (PMF.pure_map _ _)
    · exact closeEval_corruptRouter_inr_inl_notMem C _ hi x _
  · exact (closeEval_relay (.inl (i, x)) s (st, hm)).trans
      ((congrArg (PMF.map _) (runRelay_pure cap κ C _ _)).trans (PMF.pure_map _ _))

private theorem activation_outer {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (q : MultiHComBCNetQ n) :
    ActivationAgrees cap κ C (s, (st, hm)) (.inr (.inr (.outer q))) := by
  obtain ⟨heq, hsupp⟩ := stepAgrees h q
  have hrel : Machine.closeEval (((execMachine (multiHComWordProtocol n cap)
      (multiHComBCRelay n cap) κ C).handle (.inr (.inr (.outer q)))).run (s, (st, hm))) =
        (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, hm)).map
          fun y => (.inr (.inl .ack), y) := by
    refine (closeEval_relay (.inr (.outer q)) s (st, hm)).trans ?_
    refine (congrArg (PMF.map _) (runRelay_map cap κ C _ _ _)).trans ?_
    exact PMF.map_comp _ _ _
  refine ⟨?_, fun y hy => ?_⟩
  · refine (closeEval_new_outer q _ _).trans ((congrArg (PMF.map _) heq).trans ?_)
    exact (PMF.map_comp _ _ _).trans (map_eq_of_eq_map hrel (by exact fun _ => rfl)).symm
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((congrArg (y ∈ PMF.support ·) hrel).mp hy)
    exact hsupp _ _ _ hz

private theorem activation_broadcast {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) :
    ActivationAgrees cap κ C (s, (st, hm)) (.inr (.inr (.sub 0 q))) := by
  refine activation_of_pure (s' := ((relayBroadcast C q s).2, (st, hm)))
    (r := .inr (.inr ⟨0, (relayBroadcast C q s).1⟩)) (h.broadcast q) ?_ ?_
  · refine (closeEval_new_sub 0 q _ _).trans ?_
    have hstep : Machine.closeEval (((corruptRouter C
        (multiHComBCSubFamily n cap 0 κ C)).handle (.inr q)).run s.bc) =
          PMF.pure (routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s.bc) := by
      rcases q with ⟨i, x⟩ | bq
      · rw [routedPure_inl]
        split_ifs with hi
        · exact (closeEval_corruptRouter_inr_inl_mem C (multiHComBCSubFamily n cap 0 κ C) hi x
            s.bc).trans ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans
              (PMF.pure_map _ _))
        · exact closeEval_corruptRouter_inr_inl_notMem C (multiHComBCSubFamily n cap 0 κ C) hi x
            s.bc
      · exact (closeEval_corruptRouter_inr_inr C (multiHComBCSubFamily n cap 0 κ C) bq s.bc).trans
          ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _))
    refine (congrArg (PMF.map _) hstep).trans ((PMF.pure_map _ _).trans ?_)
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Fin.update_cons_zero
      (α := fun j => (multiHComBCSubFamily n cap j κ C).State) s.bc hm _)))
  · exact (closeEval_relay (.inr (.sub 0 q)) s (st, hm)).trans
      ((congrArg (PMF.map _) (runRelay_pure cap κ C _ _)).trans (PMF.pure_map _ _))

private theorem runRelay_pair {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) :
    ∃ s' : MultiHComBCRelayState n, s'.bc = s.bc ∧ s'.view = s.view ∧
      runRelay cap κ C (relayPair e q s) (st, hm) = PMF.pure (((pairStep C e q (hm e)).1, s'),
        (st, Function.update hm e (pairStep C e q (hm e)).2)) ∧
      RelayInv cap κ C s' st.pub (Function.update hm e (pairStep C e q (hm e)).2) := by
  rcases q with ⟨i, x⟩ | bq
  · refine ⟨s, rfl, rfl, ?_, h.of_log (h.log.of_sameDeliveries ?_)⟩
    · exact (runRelay_map cap κ C _ _ _).trans ((congrArg (PMF.map _)
        (runRelay_sub cap κ C e (.inl (i, x)) st hm)).trans (PMF.pure_map _ _))
    · dsimp only [pairStep]
      rw [routedPure_inl]
      split_ifs
      · exact sameDeliveries_pairInput hm e i x
      · rw [Function.update_eq_self]
        exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · let r₀ := (((hm e).bank bq.sender).stepBackdoor (probe bq.cmd)).1
    let log' := if takesEffect (s.log.contains (pairLink e bq.sender, .abort)) bq.cmd (.inr r₀) then
      (pairLink e bq.sender, bq.cmd) :: s.log else s.log
    refine ⟨{ s with log := log' }, rfl, rfl, ?_, h.of_log (h.log.backdoor e bq)⟩
    dsimp only [relayPair]
    refine (runRelay_probe e bq.sender (fun bk => ?_) _).trans ?_
    · cases bq.cmd <;> rfl
    · rw [runRelay_bind, runRelay_sub, PMF.pure_bind, runRelay_pure]
      refine congrArg (fun s' => PMF.pure (((pairStep C e (.inr bq) (hm e)).1, s'),
        (st, Function.update hm e (pairStep C e (.inr bq) (hm e)).2))) ?_
      exact (apply_ite (fun l : List ((Fin n × Fin n) × HComBackdoor) =>
        ({ s with log := l } : MultiHComBCRelayState n)) _ _ _).symm

private theorem activation_pair {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) :
    ActivationAgrees cap κ C (s, (st, hm)) (.inr (.inr (.sub e.succ q))) := by
  obtain ⟨s', hbc, hview, hrun, hinv⟩ := runRelay_pair h e q
  refine activation_of_pure (s' := (s', (st, Function.update hm e (pairStep C e q (hm e)).2)))
    (r := .inr (.inr ⟨e.succ, (pairStep C e q (hm e)).1⟩)) hinv ?_ ?_
  · refine (closeEval_new_sub e.succ q _ _).trans ?_
    refine (congrArg (PMF.map _) (closeEval_pairStep cap κ C e q (hm e))).trans
      ((PMF.pure_map _ _).trans ?_)
    dsimp only [replay]
    rw [hbc, hview]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Fin.cons_update
      (α := fun j => (multiHComBCSubFamily n cap j κ C).State) s.bc hm e _).symm))
  · refine (closeEval_relay (.inr (.sub e.succ q)) s (st, hm)).trans ?_
    refine (congrArg (PMF.map _) ((runRelay_map cap κ C _ _ _).trans
      ((congrArg (PMF.map _) hrun).trans (PMF.pure_map _ _)))).trans (PMF.pure_map _ _)

private theorem activationAgrees
    (s : MultiHComBCRelayState n × (MultiHComHybridWordState n × PairBanks n))
    (h : RelayInv cap κ C s.1 s.2.1.pub s.2.2)
    (q : (Fin n × MultiHComInput n) ⊕ MultiHComBCRealQ n) : ActivationAgrees cap κ C s q := by
  rcases s with ⟨s, st, hm⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (q | ⟨j, q⟩))
  · exact activation_party h i x
  · exact activation_routedParty h i x
  · exact activation_outer h q
  · cases j using Fin.cases with
    | zero => exact activation_broadcast h q
    | succ e => exact activation_pair h e q

/-! ### Initial states -/

private theorem relayInv_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    RelayInv cap κ C { bc := MultiBCState.init (multiHComBCCap n cap κ) 1 C } {}
      (fun _ => HCom2WordState.init (multiHComPairCap n cap κ)) := by
  have hempty : ∀ key : MultiHComBCKey n, ({} : MultiHComPubWordState n).get key = none :=
    fun key => by cases key <;> rfl
  have hb := agreedBit_init C κ (multiHComBCCap n cap κ)
  refine ⟨.init C _, fun e role => ?_, fun _ _ key b hk => ?_, fun _ _ ck b hk => ?_,
    fun key _ _ b hk => ?_, fun key b _ hk => ?_, fun vk _ _ hk => ?_⟩
  · fin_cases role <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  · exact absurd (hempty key ▸ hk) (by simp)
  · exact absurd (hempty (.challenge ck) ▸ hk) (by simp)
  · exact absurd (hb key ▸ hk) (by simp)
  · exact absurd (hempty key ▸ hk) (by simp)
  · exact absurd (hb (.pubVer vk) ▸ hk) (by simp)

private theorem eval_init_new (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).init.eval =
      PMF.pure (({} : MultiHComBCWordState n), slots cap κ C
        (MultiBCState.init (multiHComBCCap n cap κ) 1 C)
          fun _ => HCom2WordState.init (multiHComPairCap n cap κ)) := by
  let sl := slots cap κ C (MultiBCState.init (multiHComBCCap n cap κ) 1 C)
    fun _ => HCom2WordState.init (multiHComPairCap n cap κ)
  have hsub : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).init =
      OracleComp.pi fun j => (pure (sl j) : ProbComp _) :=
    congrArg OracleComp.pi (funext (Fin.cases rfl fun _ => rfl))
  change ((hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).init >>= fun sP =>
    pure (({} : MultiHComBCWordState n), sP)).eval = _
  refine (congrArg (fun P => ProbComp.eval (P >>= fun sP =>
    pure (({} : MultiHComBCWordState n), sP))) hsub).trans ((ProbComp.eval_bind _ _).trans ?_)
  refine (congrArg (PMF.bind · _) (ProbComp.eval_pi_pure sl)).trans ?_
  exact PMF.pure_bind _ _

private theorem eval_init_relay (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (execMachine (multiHComWordProtocol n cap) (multiHComBCRelay n cap) κ C).init.eval =
      PMF.pure (({ bc := MultiBCState.init (multiHComBCCap n cap κ) 1 C } :
        MultiHComBCRelayState n), (({} : MultiHComHybridWordState n),
          fun _ => HCom2WordState.init (multiHComPairCap n cap κ))) := by
  have hsub : (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).init =
      OracleComp.pi fun _ => (pure (HCom2WordState.init (multiHComPairCap n cap κ)) :
        ProbComp _) := rfl
  change (((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).init >>= fun sP =>
    pure (({} : MultiHComHybridWordState n), sP)) >>= fun st =>
      pure (({ bc := MultiBCState.init (multiHComBCCap n cap κ) 1 C } :
        MultiHComBCRelayState n), st)).eval = _
  refine (ProbComp.eval_bind _ _).trans ?_
  refine (congrArg (PMF.bind · _) ((congrArg (fun P => ProbComp.eval (P >>= fun sP =>
    pure (({} : MultiHComHybridWordState n), sP))) hsub).trans (ProbComp.eval_bind _ _))).trans ?_
  refine (congrArg (fun P => PMF.bind (PMF.bind P _) _) (ProbComp.eval_pi_pure _)).trans ?_
  exact (congrArg (PMF.bind · _) (PMF.pure_bind _ _)).trans (PMF.pure_bind _ _)

end MultiHComBCRelay

open MultiHComBCRelay in
/-- Intermediate step of `#1212` (exact execution equality in this library's pull-based word-port
model, not ITM UC [Canetti2020]; both protocols retain unconditional synchronous abort via
`MultiHComHybridWordState.setAbortAll` and ideal pairwise `fHCom2Word` slots, and
`multiHComWordProtocolOfBC` retains an ideal `fMultiBCWord` slot `0`): the explicit-broadcast
protocol under the dummy adversary has the same output distribution as the shared-transcript
protocol under `multiHComBCRelay`, for every `n : ℕ` (including `n = 0`), capacity schedule `cap`,
static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
public theorem eval_exec_multiHComWordProtocolOfBC_eq {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCRealQ n) (MultiHComBCRealR n)) (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfBC n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (multiHComWordProtocol n cap) (multiHComBCRelay n cap) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (multiHComWordProtocolOfBC n cap κ C))
    (execMachine (multiHComWordProtocol n cap) (multiHComBCRelay n cap) κ C)
    (fun s => RelayInv cap κ C s.1 s.2.1.pub s.2.2) (fun s => PMF.pure (replay cap κ C s))
    (fun q s hs => ?_) (fun q s hs => (activationAgrees s hs q).2) ?_ (fun s hs => ?_) (Z κ z)
  · refine (PMF.pure_bind _ _).trans ((activationAgrees s hs q).1.trans ?_)
    exact (PMF.bind_pure_comp _ _).symm.trans (congrArg (PMF.bind _)
      (funext fun y => (PMF.pure_map _ _).symm))
  · exact (eval_init_new cap κ C).trans ((congrArg
      (fun P => PMF.bind P fun s => PMF.pure (replay cap κ C s)) (eval_init_relay cap κ C)).trans
        (PMF.pure_bind _ _)).symm
  · rw [eval_init_relay] at hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact relayInv_init cap κ C

end Cslib.Crypto.Protocols.UC
