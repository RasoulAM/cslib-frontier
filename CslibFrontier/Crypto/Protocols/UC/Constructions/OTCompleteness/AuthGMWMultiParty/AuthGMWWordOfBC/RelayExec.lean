/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Exact Relay Equivalence for the Explicit-Broadcast Authenticated-GMW Protocol

`eval_exec_authGMWWordProtocolOfBC_eq`: whenever `n = 1 → C.Nonempty ∨ cap κ = 0`, the
explicit-broadcast protocol `authGMWWordProtocolOfBC n cap` under `dummyAdversary` has the exact
same output distribution as the shared-transcript protocol `authGMWWordProtocol n cap` under
`authGMWBCRelay n cap` (`#1212`). The boundary hypothesis is sharp: at `n = 1`, `C = ∅`, and
`cap κ ≥ 1`, `pairCount 1 = 0`, so an honest `startOpen 0 w 0` emits no subroutine call in
`authGMWWordProtocol 1 cap` while broadcasting `[true]` on slot `0` in
`authGMWWordProtocolOfBC 1 cap` (handled directly against `fAuthGMWWord 1 cap` in `SimOne`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWWordProtocolOfBC_eq`: exact execution equality.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

namespace Cslib.Crypto.Protocols.UC

namespace AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : AuthGMWBCRelayState n}
  {st : HybridState n} {sub : AuthGMWSubState n cap κ C}

private abbrev FullState (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) : Type :=
  AuthGMWBCRelayState n × (HybridState n × AuthGMWSubState n cap κ C)

private theorem closeEval_relay (q : AuthGMWBCRealQ n) (s : AuthGMWBCRelayState n)
    (old : HybridState n × AuthGMWSubState n cap κ C) :
    Machine.closeEval (((execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C).handle
        (.inr q)).run (s, old)) =
      (runRelay cap κ C (((authGMWBCRelay n cap κ C).handle q).run s) old).map
        fun y => (y.1.1, (y.1.2, y.2)) :=
  Machine.closeEval_map (Equiv.prodAssoc _ _ _) _

private theorem closeEval_relay_party (p : Fin n × AuthGMWInput n) (s : AuthGMWBCRelayState n)
    (old : HybridState n × AuthGMWSubState n cap κ C) :
    Machine.closeEval (((execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C).handle
        (.inl p)).run (s, old)) =
      (Machine.closeEval (((corruptRouter C (absOldProto n cap κ C)).handle
        (.inl p)).run old)).map fun y => (y.1, (s, y.2)) := by
  let R := corruptRouter C (absOldProto n cap κ C)
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  have hrun : R.runFrom ((StateT.lift (queryParty (AdvQ := AuthGMWRealQ n)
      (AdvR := AuthGMWRealR n) (Out := AuthGMWOutput) p.1 p.2)).run s) old =
      (fun y => ((y.1, s), y.2)) <$> (R.handle (.inl p)).run old := by
    rw [StateT.run_lift, bind_pure_comp]
    exact (Machine.runFrom_map R _ _ old).trans
      (congrArg (_ <$> ·) (Machine.runFrom_query R (.inl p) old))
  refine (congrArg (PMF.map _) ((congrArg Machine.closeEval hrun).trans
    (Machine.closeEval_map _ _))).trans (PMF.map_comp _ _ _)

private def ActivationAgrees (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (fs : FullState cap κ C) (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n) : Prop :=
  let M := execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C
  Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle q).run
      (replay cap κ C fs)) =
    (Machine.closeEval ((M.handle q).run fs)).map (fun y => (y.1, replay cap κ C y.2)) ∧
  ∀ y ∈ (Machine.closeEval ((M.handle q).run fs)).support,
    let (_, (s', (st', sub'))) := y
    RelayInv cap κ C s' st' sub'

private theorem activation_of_pure {fs fs' : FullState cap κ C}
    {q : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n}
    {r : protocolSpec n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n) q}
    (h : RelayInv cap κ C fs'.1 fs'.2.1 fs'.2.2)
    (hl : Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle q).run
      (replay cap κ C fs)) = PMF.pure (r, replay cap κ C fs'))
    (hr : Machine.closeEval (((execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C).handle
      q).run fs) = PMF.pure (r, fs')) :
    ActivationAgrees cap κ C fs q := by
  let g : protocolSpec n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n) q ×
      FullState cap κ C → _ := fun y => (y.1, replay cap κ C y.2)
  refine ⟨hl.trans (((congrArg (PMF.map g) hr).trans (PMF.pure_map g _)).symm), fun y hy => ?_⟩
  have hy' := Eq.mp (congrArg (fun p => y ∈ p.support) hr) hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
  exact h

private theorem activation_party (h : RelayInv cap κ C s st sub) (i : Fin n)
    (x : AuthGMWInput n) : ActivationAgrees cap κ C (s, (st, sub)) (.inl (i, x)) := by
  by_cases hi : i ∈ C
  · refine activation_of_pure (fs' := (s, (st, sub))) (r := none) h ?_ ?_
    · exact (closeEval_corruptRouter_inl C (absBCProto n cap κ C) i x _).trans (ite_eq_left hi)
    · exact (closeEval_relay_party (i, x) s (st, sub)).trans
        ((congrArg (PMF.map _) ((closeEval_corruptRouter_inl C (absOldProto n cap κ C) i x
          (st, sub)).trans (ite_eq_left hi))).trans (PMF.pure_map _ _))
  · refine activation_of_pure
      (fs' := (s, (st.updParty i ((st.party i).stepInput (cap κ) i x).2, sub)))
      (r := ((st.party i).stepInput (cap κ) i x).1) (h.of_partyInput i x) ?_ ?_
    · exact closeEval_absBC_party_honest cap κ C hi x ⟨st.party, s.view⟩ (slots cap κ C s.bc sub)
    · exact (closeEval_relay_party (i, x) s (st, sub)).trans
        ((congrArg (PMF.map _) (closeEval_absOld_party_honest cap κ C hi x st sub)).trans
          (PMF.pure_map _ _))

private theorem activation_sub (h : RelayInv cap κ C s st sub) (j : Fin (pairCount n + 2))
    (q : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j)) :
    ActivationAgrees cap κ C (s, (st, sub)) (.inr (.inr (.sub j q))) := by
  cases j using Fin.cases with
  | zero =>
    refine activation_of_pure (fs' := ((relayBroadcast C q s).2, (st, sub)))
      (r := .inr (.inr ⟨0, (relayBroadcast C q s).1⟩)) (h.broadcast q)
      (closeEval_absBC_sub0 cap κ C q ⟨st.party, s.view⟩ s sub)
      ((closeEval_relay (.inr (.sub 0 q)) s (st, sub)).trans
        ((congrArg (PMF.map _) (runRelay_pure cap κ C _ _)).trans (PMF.pure_map _ _)))
  | succ j =>
    have hrel : Machine.closeEval (((execMachine (absOldProto n cap) (authGMWBCRelay n cap)
        κ C).handle (.inr (.inr (.sub j.succ q)))).run (s, (st, sub))) =
        (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
          (.inr q)).run (sub j))).map
            fun y => (.inr (.inr ⟨j.succ, y.1⟩), (s, (st, Function.update sub j y.2))) := by
      refine (closeEval_relay (.inr (.sub j.succ q)) s (st, sub)).trans ?_
      refine (congrArg (PMF.map _) ((runRelay_map cap κ C _ _ (st, sub)).trans
        (congrArg (PMF.map _) (runRelay_sub cap κ C j q st sub)))).trans ?_
      refine (congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans ?_)
      exact congrArg (PMF.map · _) (funext fun y => by
        dsimp only [Function.comp_apply]
        rw [replySub_self]
        exact Prod.ext (congrArg (fun x => Sum.inr (Sum.inr x))
          (Sigma.ext (Fin.ext rfl) HEq.rfl)) rfl)
    refine ⟨?_, fun y hy => ?_⟩
    · let g : AuthGMWBCRealR n × FullState cap κ C → _ := fun y => (y.1, replay cap κ C y.2)
      exact (closeEval_absBC_sub_succ cap κ C j q ⟨st.party, s.view⟩ s.bc sub).trans
        ((congrArg (PMF.map g) hrel).trans (PMF.map_comp _ _ g)).symm
    · have hy' := Eq.mp (congrArg (fun p => y ∈ p.support) hrel) hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
      exact h.of_same rfl (fun _ => rfl) (samePadReqs_of_subNet cap κ C j q sub hz)

private theorem activationAgrees (hn : n = 1 → C.Nonempty ∨ cap κ = 0)
    (fs : FullState cap κ C) (h : RelayInv cap κ C fs.1 fs.2.1 fs.2.2)
    (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n) : ActivationAgrees cap κ C fs q := by
  rcases fs with ⟨s, st, sub⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (q | ⟨j, q⟩))
  · exact activation_party h i x
  · refine activation_of_pure (fs' := (s, (st, sub))) (r := .inl none) h ?_ ?_
    · by_cases hi : i ∈ C
      · exact (closeEval_corruptRouter_inr_inl_mem C (absBCProto n cap κ C) hi x _).trans
          ((congrArg (PMF.map _) ((closeEval_absBC_party cap κ C i x ⟨st.party, s.view⟩
            (slots cap κ C s.bc sub)).trans (ite_eq_left hi))).trans (PMF.pure_map _ _))
      · exact closeEval_corruptRouter_inr_inl_notMem C (absBCProto n cap κ C) hi x _
    · exact (closeEval_relay (.inl (i, x)) s (st, sub)).trans
        ((congrArg (PMF.map _) (runRelay_pure cap κ C _ _)).trans (PMF.pure_map _ _))
  · obtain ⟨heq, hsupp⟩ := stepAgrees h hn q
    have hrel : Machine.closeEval (((execMachine (absOldProto n cap) (authGMWBCRelay n cap)
        κ C).handle (.inr (.inr (.outer q)))).run (s, (st, sub))) =
        (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, sub)).map
          fun y => (.inr (.inl .ack), y) :=
      (closeEval_relay (.inr (.outer q)) s (st, sub)).trans
        ((congrArg (PMF.map _) (runRelay_map cap κ C _ _ (st, sub))).trans (PMF.map_comp _ _ _))
    refine ⟨?_, fun y hy => ?_⟩
    · refine (closeEval_absBC_outer cap κ C q ⟨st.party, s.view⟩
        (slots cap κ C s.bc sub)).trans ?_
      refine ((congrArg (PMF.map _) heq).trans (PMF.map_comp _ _ _)).trans ?_
      let g : AuthGMWBCRealR n × FullState cap κ C → _ := fun y => (y.1, replay cap κ C y.2)
      exact ((congrArg (PMF.map g) hrel).trans (PMF.map_comp _ _ g)).symm
    · have hy' := Eq.mp (congrArg (fun p => y ∈ p.support) hrel) hy
      obtain ⟨⟨s', st', sub'⟩, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
      exact hsupp s' st' sub' hz
  · exact activation_sub h j q

private theorem eval_init_relay (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C).init.eval =
      PMF.pure (({ bc := MultiBCState.init (authGMWBCCap n cap κ) 1 C } : AuthGMWBCRelayState n),
        (({} : HybridState n), initSub cap κ C)) := by
  let s₀ : AuthGMWBCRelayState n := { bc := MultiBCState.init (authGMWBCCap n cap κ) 1 C }
  refine (ProbComp.eval_bind (corruptRouter C (absOldProto n cap κ C)).init
    (fun old => pure (s₀, old))).trans ?_
  refine (congrArg (fun p : PMF (HybridState n × AuthGMWSubState n cap κ C) =>
    PMF.bind p fun old => (pure (s₀, old) : ProbComp _).eval)
      (eval_init_absOld cap κ C)).trans ?_
  exact (PMF.pure_bind _ _).trans (ProbComp.eval_pure _)

end AuthGMWBCRelay

open AuthGMWBCRelay in
/-- Intermediate step of `#1212` (exact execution equality in this library's pull-based word-port
model, not ITM UC [Canetti2020]; both protocols retain monolithic synchronous `finalizeWire` and
`Finset.Nonempty`-gated `abort` barriers and ideal `fMultiHComWord` plus pairwise `fHComMulWord`
slots, and `authGMWWordProtocolOfBC` retains an ideal `fMultiBCWord` slot `0`): whenever
`n = 1 → C.Nonempty ∨ cap κ = 0`, `authGMWWordProtocolOfBC n cap` under `dummyAdversary` has the
same output distribution as `authGMWWordProtocol n cap` under `authGMWBCRelay n cap`. The
hypothesis `hn` is sharp: at `n = 1`, `C = ∅`, `cap κ ≥ 1`, `pairCount 1 = 0` leaves honest
`startOpen` unobservable on `authGMWWordProtocol 1 cap`'s network (see `authGMWSimWordOfBC` for the
unrestricted `n = 1` ideal-world simulator). -/
public theorem eval_exec_authGMWWordProtocolOfBC_eq {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
    (κ : ℕ) (z : List Bool) (hn : n = 1 → C.Nonempty ∨ cap κ = 0) :
    (exec (authGMWWordProtocolOfBC n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (authGMWWordProtocol n cap) (authGMWBCRelay n cap) C Z κ z).eval := by
  rw [eval_exec_bcProto_eq_abs, eval_exec_oldProto_eq_abs, exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (absBCProto n cap κ C))
    (execMachine (absOldProto n cap) (authGMWBCRelay n cap) κ C)
    (fun (s, (st, sub)) => RelayInv cap κ C s st sub) (fun fs => PMF.pure (replay cap κ C fs))
    (fun q fs hfs => ?_) (fun q fs hfs => (activationAgrees hn fs hfs q).2)
    ?_ (fun fs hfs => ?_) (Z κ z)
  · refine (PMF.pure_bind _ _).trans ((activationAgrees hn fs hfs q).1.trans
      ((PMF.bind_pure_comp _ _).symm.trans
        (congrArg (PMF.bind _) (funext fun _ => (PMF.pure_map _ _).symm))))
  · refine (eval_init_absBC cap κ C).trans ?_
    exact ((congrArg (fun p : PMF (FullState cap κ C) =>
      PMF.bind p fun fs => PMF.pure (replay cap κ C fs))
        (eval_init_relay cap κ C)).trans (PMF.pure_bind _ _)).symm
  · have hfs' := Eq.mp (congrArg (fun p => fs ∈ p.support) (eval_init_relay cap κ C)) hfs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hfs'
    exact .init cap κ C

end Cslib.Crypto.Protocols.UC
