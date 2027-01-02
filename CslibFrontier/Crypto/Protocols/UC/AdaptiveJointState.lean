/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState.Defs
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.PMFSwap

/-!
# Adaptive Joint-State Universal Composition (Snapshot Call-Bounded Model)

Extends Universal Composition with Joint State (`CslibFrontier.Crypto.Protocols.UC.JointState`,
`CslibFrontier.Crypto.Protocols.UC.JointStateConcrete`) to this library's **snapshot, call-bounded,
fixed-`n`-party, fixed-`m`-session, pull-only adaptive-corruption UC model**
(`CslibFrontier.Crypto.Protocols.UC.Adaptive`, `AdaptiveDummyAdversary`, `AdaptiveComposition`,
`AdaptiveConcrete`, `AdaptiveCompositionConcrete`).

These theorems are steps toward Theorem 1 (Universal Composition with Joint State) of
[CanettiRabin2003] under adaptive corruptions in this library's call-bounded statistical snapshot
model, **not** [CanettiRabin2003] Theorem 1 or [Canetti2020] Section 7.1.1's PPT ITM write-once
non-erasing storage and coin-exposure model.

## Model boundary and summary

1. **Snapshot, call-bounded, pull-only model.** Budgets count
   external oracle calls and private draws (`Machine.IsBounded`, `AdaptiveEnvWithin`,
   `PolyBounded`), leaving local computation unbounded, with fixed party count `n`, fixed session
   count `m`, pull-only untagged `Option SubOut` replies, explicit `SubSessionBackdoor` queries,
   and caller-supplied `view` snapshots (see `AdaptiveJointState.Defs` for the lazy
   `AdaptiveIdealFunctionality.multiSession` chronological-corruption-replay semantics and active
   sub-session views).
2. **Exact lazy-vs-eager equivalence across both `CorruptionMode`s.**
   `eval_run_adaptiveRouter_compose_toJoint_multiSession` and
   `eval_adaptiveExec_compose_toJoint_multiSession` prove exact distribution equality between
   `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` and `composeMultiAdaptive ρ F`
   under `adaptiveJointDemux` / `adaptiveJointMux` for every `mode`, arbitrary probabilistic
   `AdaptiveIdealFunctionality.init`, arbitrary (possibly non-commuting)
   `AdaptiveIdealFunctionality.onCorrupt`, arbitrary `AdaptiveIdealFunctionality.reveal`, and both
   `.erasing` and `.nonErasing` outer `ρ` (via `Machine.eval_run_eq_of_kernel` and
   `ProbComp.eval_bind_pi_update`).
3. **Factor-`1` adaptive JUC composition.** Substituting a joint-state realization ρHat of
   `(F.multiSession (Fin m)).toProtocol` into `ρ.toJoint` eliminates the `m`-factor hybrid loss:
   concrete `Game.IndistinguishableWithin` transfers hold over arbitrary `ℕ → ℕ` call schedules
   both without `CorruptSync` (`absorbAdaptiveCheckBound`) and under `CorruptSync`
   (`adaptiveAbsorbBound`), lifting to `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`,
   and asymptotic `AdaptiveEmulates`. Composition requires
   `AdaptiveMultiHybridProtocol.ViewStableOnCorrupt` on `ρ` and
   `AdaptiveProtocol.ViewStableOnCorrupt` on ρHat (vacuous under `.erasing`), while
   `(F.multiSession (Fin m)).toProtocol.ViewStableOnCorrupt` holds automatically.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_adaptiveRouter_compose_toJoint_multiSession`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_compose_toJoint_multiSession`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_composeMultiAdaptive_toJoint`: exact router and
  execution distribution equivalences between lazy `AdaptiveIdealFunctionality.multiSession` and
  eager `composeMultiAdaptive`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_adaptiveJointDemux`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_jointStateSim`: external-query budgets (private
  samples not counted) for `adaptiveJointDemux` and the composed adaptive joint-state simulator.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.toJoint_multiSession`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.multiSession_toJoint`: zero-error adaptive
  `toJoint` emulation steps.
* `Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_dummy_indistinguishableWithin_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_toJoint_indistinguishableWithin_of_corruptSync`:
  factor-`1` concrete adaptive JUC composition under `AdaptiveEnvWithin`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.compose_toJoint`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.compose_toJoint`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toJoint`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toJoint_trans`: polynomial concrete and
  asymptotic adaptive JUC composition theorems.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 7.1–7.2 (adaptive corruptions, model context).
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: §3 ("The Composition Operation", "The Multi-session Extension of an Ideal
  Functionality") and Theorem 1 (Universal Composition with Joint State).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Exact lazy-vs-eager adaptive joint-state execution equivalence -/

section KernelEquivalence

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View AdvQ AdvR : Type}

private def mapRightRouter {Q₁ Q₂ R : Type} (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₂ R)) :
    Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₁ R) where
  State := M.State
  init := M.init
  handle
    | .inl p => M.handle (.inl p)
    | .inr q => M.handle (.inr (f q))

private theorem link_liftAdaptiveAdversary_demux {α : Type}
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR)
    (κ : ℕ) (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (liftAdaptiveAdversary (n := n) (In := In) (Out := Out)
        ((adaptiveJointDemux A).machine κ)).link prog =
      ProbOracleComp.simulate (mapRightHandler adaptiveDemuxNetQ)
        ((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (A.machine κ)).link prog) := by
  refine Machine.link_simulate
    (liftAdaptiveAdversary (n := n) (In := In) (Out := Out) ((adaptiveJointDemux A).machine κ))
    (liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (A.machine κ))
    _root_.id _ (id_map _).symm (fun q s => ?_) prog
  dsimp only [liftAdaptiveAdversary, Machine.liftRight, adaptiveJointDemux, mapNetMachine] at s ⊢
  simp only [Prod.map_id, id_map, id_eq]
  rcases q with p | adv
  · simp only [StateT.run_lift, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, mapRightHandler]
  · dsimp only [StateT.run]
    rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate,
      ProbOracleComp.simulate_simulate]
    simp only [ProbOracleComp.simulate_query, mapRightHandler]
    simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.sample_unifFin, OracleComp.interpret_interpret,
      OracleComp.interpret_sumHandler, ProbOracleComp.query, OracleComp.interpret_query,
      sumHandler]

private theorem run_simulate_demuxRouter {α : Type}
    (M : Machine OracleSpec.empty
      (adaptiveProtocolSpec n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))))
    (prog : ProbOracleComp
      (adaptiveProtocolSpec n In Out
        (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))) α) :
    M.run (ProbOracleComp.simulate (mapRightHandler adaptiveDemuxNetQ) prog) =
      (mapRightRouter adaptiveDemuxNetQ M).run prog := by
  refine congrArg Machine.closeProgram ?_
  refine (Machine.link_simulate_left M (mapRightRouter adaptiveDemuxNetQ M) _root_.id _
    ProbOracleComp.query (id_map _).symm (fun q s => ?_) prog).trans
    (ProbOracleComp.simulate_query_self _)
  rcases q with p | q <;>
    · simp only [mapRightHandler, mapRightRouter, Machine.runFrom_query,
        ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl

private def fillMultiSub (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (sub : AdaptiveRouterState (AdaptiveMultiSessionState n (Fin m) F.State)
      (Fin m → Option View) n)
    (t : Fin m → F.State) : AdaptiveMultiSubState m n F.State :=
  { sessions := fun j => match sub.inner.sessions j with
      | some st => st
      | none => sub.inner.corruptLog.foldl (fun acc i => F.onCorrupt κ i acc) (t j)
    active := Finset.univ.filter fun j => (sub.inner.sessions j).isSome
    corrupted := sub.corrupted }

private def fillComposeInner
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (s : ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State)
    (t : Fin m → F.State) :
    ((composeMultiAdaptive ρ F).machine κ).State :=
  { outer := s.outer
    sub := fillMultiSub F κ s.sub t }

private def fillRouterState
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (s : AdaptiveRouterState
      ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State
      (AdaptiveHybridView Viewρ (Fin m → Option View)) n)
    (t : Fin m → F.State) :
    AdaptiveRouterState ((composeMultiAdaptive ρ F).machine κ).State
      (AdaptiveHybridView Viewρ (Fin m → Option View)) n :=
  { inner := fillComposeInner ρ F κ s.inner t
    corrupted := s.corrupted
    trace := s.trace }

private theorem fillComposeInner_view_eq
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ) (i : Fin n)
    (s : ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State)
    (t : Fin m → F.State) :
    (composeMultiAdaptive ρ F).view κ i (fillComposeInner ρ F κ s t) =
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).view κ i s := by
  dsimp only [composeMultiAdaptive, composeAdaptive, AdaptiveProtocol.corruptionReport,
    AdaptiveIdealFunctionality.multiSession, AdaptiveIdealFunctionality.toProtocol,
    AdaptiveMultiHybridProtocol.toJoint, AdaptiveHybridProtocol.corruptionReport,
    AdaptiveMultiHybridProtocol.corruptionReport, fillComposeInner, fillMultiSub]
  congr 1
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext j
  cases hs : s.sub.inner.sessions j <;> simp [hs]

private theorem fillMultiSub_update_some
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (sub : AdaptiveRouterState (AdaptiveMultiSessionState n (Fin m) F.State)
      (Fin m → Option View) n)
    (j : Fin m) (st' : F.State) (t : Fin m → F.State) :
    fillMultiSub F κ ((F.multiSession (Fin m)).toProtocol.recordSnapshot κ
        { sub.inner with sessions := Function.update sub.inner.sessions j (some st') }
        sub.corrupted sub.trace) t =
      { sessions := Function.update (fillMultiSub F κ sub t).sessions j st'
        active := insert j (fillMultiSub F κ sub t).active
        corrupted := sub.corrupted } := by
  dsimp only [fillMultiSub, AdaptiveProtocol.recordSnapshot]
  congr 1
  · funext k
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  · ext k
    by_cases hkj : k = j <;> simp [hkj]

private theorem fillComposeInner_onCorrupt
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ) (i : Fin n)
    (s : ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State)
    (t : Fin m → F.State) :
    fillComposeInner ρ F κ
        ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).onCorrupt κ i s) t =
      (composeMultiAdaptive ρ F).onCorrupt κ i (fillComposeInner ρ F κ s t) := by
  dsimp only [fillComposeInner, composeAdaptive, composeMultiAdaptive, fillMultiSub,
    AdaptiveMultiHybridProtocol.toJoint, AdaptiveIdealFunctionality.toProtocol,
    AdaptiveIdealFunctionality.multiSession]
  congr 1
  by_cases hi : i ∈ s.sub.corrupted
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    congr 1
    · funext j
      cases hs : s.sub.inner.sessions j <;> simp [List.foldl_append]
    · ext j
      cases hs : s.sub.inner.sessions j <;> simp

private theorem lazyStep_kernel {α : Type}
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (j : Fin m) (step : StateT F.State ProbComp α)
    (sub : AdaptiveRouterState (AdaptiveMultiSessionState n (Fin m) F.State)
      (Fin m → Option View) n) :
    (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).bind (fun t =>
      (step.run ((fillMultiSub F κ sub t).sessions j)).eval.map fun x =>
        (x.1, ({ sessions := Function.update (fillMultiSub F κ sub t).sessions j x.2
                 active := insert j (fillMultiSub F κ sub t).active
                 corrupted := sub.corrupted } : AdaptiveMultiSubState m n F.State))) =
    (lazySessionStep (F.initWithLog κ sub.inner.corruptLog) step j sub.inner.sessions
        (fun sessions' => { sub.inner with sessions := sessions' })).eval.bind fun y =>
      (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map fun t =>
        (y.1, fillMultiSub F κ ((F.multiSession (Fin m)).toProtocol.recordSnapshot κ y.2
          sub.corrupted sub.trace) t) := by
  have hrec (st' : F.State) (t : Fin m → F.State) := fillMultiSub_update_some F κ sub j st' t
  dsimp only [lazySessionStep, AdaptiveIdealFunctionality.initWithLog]
  cases hs : sub.inner.sessions j with
  | some st =>
    simp only [hrec, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    simp only [fillMultiSub, hs]
    pmf_swap
  | none =>
    have hupd (t : Fin m → F.State) (x : F.State) :
        fillMultiSub F κ sub (Function.update t j x) =
          { (fillMultiSub F κ sub t) with
            sessions := Function.update (fillMultiSub F κ sub t).sessions j
              (sub.inner.corruptLog.foldl (fun acc i => F.onCorrupt κ i acc) x) } := by
      dsimp only [fillMultiSub]
      congr 1
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [hs]
      · simp [hkj]
    conv_lhs => rw [← ProbComp.eval_bind_pi_update _ j]
    simp only [hrec, hupd, Function.update_self, Function.update_idem, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, pmf_norm]
    pmf_swap

private theorem multiSubParty_kernel {α : Type}
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (sub : AdaptiveRouterState (AdaptiveMultiSessionState n (Fin m) F.State)
      (Fin m → Option View) n) :
    (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).bind (fun t =>
      closeEval ((multiSubPartyMachine m F κ).runFrom prog (fillMultiSub F κ sub t))) =
    (closeEval ((subPartyMachine (F.multiSession (Fin m)).toProtocol κ).runFrom
        (OracleComp.interpret
          (sumHandler
            (fun k => OracleComp.query
              (spec := probOracleSpec (partySpec n (SubSessionInput (Fin m) SubIn) SubOut))
              (Sum.inl k))
            fun c => ProbOracleComp.query
              (spec := partySpec n (SubSessionInput (Fin m) SubIn) SubOut)
              (c.party, ⟨c.session, c.input⟩))
          prog) sub)).bind fun y =>
      (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map fun t =>
        (y.1, fillMultiSub F κ y.2 t) := by
  induction prog using OracleComp.induction generalizing sub with
  | pure a =>
    uc_norm! [OracleComp.interpret_pure]
  | query_bind q cont ih =>
    uc_norm! [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind]
    rcases q with k | c
    · uc_norm! [OracleComp.interpret_query, sumHandler]
      uc_norm! [← ProbOracleComp.sample_unifFin]
      pmf_swap with a
      exact ih a sub
    · have hhd :
          (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).bind (fun t =>
            closeEval (((multiSubPartyMachine m F κ).handle c).run (fillMultiSub F κ sub t))) =
          (closeEval (((subPartyMachine (F.multiSession (Fin m)).toProtocol κ).handle
              (c.party, ⟨c.session, c.input⟩)).run sub)).bind fun y =>
            (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map fun t =>
              (y.1, fillMultiSub F κ y.2 t) := by
        by_cases hp : c.party ∈ sub.corrupted
        · dsimp only [multiSubPartyMachine, subPartyMachine, StateT.run]
          simp only [fillMultiSub, hp, ↓reduceIte, closeEval_pure, PMF.pure_bind]
          rfl
        · dsimp only [multiSubPartyMachine, subPartyMachine, multiPartySpec, hetMultiPartySpec,
            StateT.run]
          simp only [fillMultiSub, hp, ↓reduceIte, AdaptiveIdealFunctionality.toProtocol,
            AdaptiveIdealFunctionality.multiSession, protocolSpec, partySpec, OracleSpec.sum,
            closeEval_bind, closeEval_sample, closeEval_pure, pmf_norm]
          have hl := lazyStep_kernel F κ c.session (F.onInput κ c.party c.input) sub
          simp only [PMF.map, Function.comp_def, fillMultiSub,
            AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.multiSession,
            StateT.run, pmf_norm] at hl
          exact hl
      uc_norm! [OracleComp.interpret_query, sumHandler]
      refine (PMF.bind_bind _ _ _).symm.trans
        ((congrArg (fun p => p.bind fun a =>
          closeEval ((multiSubPartyMachine m F κ).runFrom (cont a.1) a.2)) hhd).trans ?_)
      exact (PMF.bind_bind _ _ _).trans
        (congrArg _ (funext fun y => (PMF.bind_map _ _ _).trans (ih y.1 y.2)))

private theorem outerStep_kernel {α γ β : Type}
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (s : AdaptiveRouterState
      ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State
      (AdaptiveHybridView Viewρ (Fin m → Option View)) n)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) (α × (ρ.machine κ).State))
    (tag : α → γ) (wrap : γ → β) :
    (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).bind (fun t =>
      closeEval (do
        let a ← (do
          let x ← (multiSubPartyMachine m F κ).runFrom prog (fillMultiSub F κ s.inner.sub t)
          let r := x.1
          pure (tag r.1,
            { outer := ρ.recordSnapshot κ r.2 s.inner.outer.corrupted s.inner.outer.trace
              sub := x.2 }))
        pure (wrap a.1,
          (composeMultiAdaptive ρ F).recordSnapshot κ a.2 s.corrupted s.trace))) =
    (closeEval (do
        let a ← (do
          let y ← (subPartyMachine (F.multiSession (Fin m)).toProtocol κ).runFrom
            (OracleComp.interpret
              (sumHandler
                (fun k => OracleComp.query
                  (spec := probOracleSpec (partySpec n (SubSessionInput (Fin m) SubIn) SubOut))
                  (Sum.inl k))
                fun c => ProbOracleComp.query
                  (spec := partySpec n (SubSessionInput (Fin m) SubIn) SubOut)
                  (c.party, ⟨c.session, c.input⟩))
              prog) s.inner.sub
          let r := y.1
          pure (tag r.1,
            { outer := ρ.toJoint.recordSnapshot κ r.2 s.inner.outer.corrupted s.inner.outer.trace
              sub := y.2 }))
        pure (wrap a.1, (composeAdaptive ρ.toJoint
          (F.multiSession (Fin m)).toProtocol).recordSnapshot κ a.2 s.corrupted s.trace))).bind
      fun y => (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map fun t =>
        (y.1, fillRouterState ρ F κ y.2 t) := by
  simp only [closeEval_bind, closeEval_pure, pmf_norm]
  have h := congrArg (PMF.map fun x =>
      let r := x.1
      (wrap (tag r.1),
        (composeMultiAdaptive ρ F).recordSnapshot κ
          { outer := ρ.recordSnapshot κ r.2 s.inner.outer.corrupted s.inner.outer.trace
            sub := x.2 } s.corrupted s.trace))
    (multiSubParty_kernel F κ prog s.inner.sub)
  refine (PMF.map_bind _ _ _).symm.trans (h.trans ((PMF.map_bind _ _ _).trans ?_))
  refine congrArg _ (funext fun y => (PMF.map_comp _ _ _).trans
    (congrArg (PMF.map · _) (funext fun t => ?_)))
  dsimp only [fillRouterState, AdaptiveProtocol.recordSnapshot]
  refine Prod.ext rfl (congrArg (AdaptiveRouterState.mk _ _) (funext fun j => ?_))
  let r := y.1
  exact congrArg (s.trace j ++ [·]) (fillComposeInner_view_eq ρ F κ j
    { outer := ρ.toJoint.recordSnapshot κ r.2 s.inner.outer.corrupted s.inner.outer.trace
      sub := y.2 } t)

private theorem subNet_kernel_step {α : Type}
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ)
    (j : Fin m) (step : StateT F.State ProbComp α) (tag : α → NetR ⊕ RoutedNetR SubOut BackR)
    (s : AdaptiveRouterState
      ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).State
      (AdaptiveHybridView Viewρ (Fin m → Option View)) n) :
    (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).bind (fun t =>
      closeEval (do
        let a ← (do
          let x ← ProbOracleComp.sample (step.run ((fillMultiSub F κ s.inner.sub t).sessions j))
          pure (tag x.1,
            { outer := s.inner.outer
              sub := { sessions := Function.update (fillMultiSub F κ s.inner.sub t).sessions j x.2
                       active := insert j (fillMultiSub F κ s.inner.sub t).active
                       corrupted := s.inner.sub.corrupted } }))
        pure (AdaptiveNetR.net (Out := Out) (View := AdaptiveHybridView Viewρ (Fin m → Option View))
            a.1,
          (composeMultiAdaptive ρ F).recordSnapshot κ a.2 s.corrupted s.trace))) =
    (closeEval (do
        let a ← (do
          let y ← ProbOracleComp.sample (lazySessionStep
            (F.initWithLog κ s.inner.sub.inner.corruptLog) step j s.inner.sub.inner.sessions
            (fun sessions' => { s.inner.sub.inner with sessions := sessions' }))
          pure (tag y.1,
            { outer := s.inner.outer
              sub := (F.multiSession (Fin m)).toProtocol.recordSnapshot κ y.2
                s.inner.sub.corrupted s.inner.sub.trace }))
        pure (AdaptiveNetR.net (Out := Out) (View := AdaptiveHybridView Viewρ (Fin m → Option View))
            a.1,
          (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).recordSnapshot κ a.2
            s.corrupted s.trace))).bind
      fun y => (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map fun t =>
        (y.1, fillRouterState ρ F κ y.2 t) := by
  simp only [closeEval_bind, closeEval_sample, closeEval_pure, pmf_norm]
  have h := congrArg (PMF.map fun x : α × AdaptiveMultiSubState m n F.State =>
      (AdaptiveNetR.net (Out := Out) (View := AdaptiveHybridView Viewρ (Fin m → Option View))
          (tag x.1),
        (composeMultiAdaptive ρ F).recordSnapshot κ
          { outer := s.inner.outer, sub := x.2 } s.corrupted s.trace))
    (lazyStep_kernel F κ j step s.inner.sub)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  refine h.trans (congrArg _ (funext fun y => congrArg (PMF.map · _) (funext fun t => ?_)))
  dsimp only [fillRouterState, AdaptiveProtocol.recordSnapshot]
  refine Prod.ext rfl (congrArg (AdaptiveRouterState.mk _ _) (funext fun p => ?_))
  exact congrArg (s.trace p ++ [·]) (fillComposeInner_view_eq ρ F κ p
    { outer := s.inner.outer
      sub := (F.multiSession (Fin m)).toProtocol.recordSnapshot κ y.2
        s.inner.sub.corrupted s.inner.sub.trace } t)

private theorem kernel_init (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ) (C₀ : Finset (Fin n)) :
    (adaptiveRouter mode (composeMultiAdaptive ρ F) κ C₀).init.eval =
      (adaptiveRouter mode
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) κ C₀).init.eval.bind
        fun s =>
          (ProbComp.eval (OracleComp.pi fun _ : Fin m => F.init κ)).map
            (fillRouterState ρ F κ s) := by
  have hfold (s) (t) : fillComposeInner ρ F κ ((composeAdaptive ρ.toJoint (F.multiSession
      (Fin m)).toProtocol).applyInitialCorruptions κ C₀ s) t =
      (composeMultiAdaptive ρ F).applyInitialCorruptions κ C₀ (fillComposeInner ρ F κ s t) :=
    (List.foldl_hom (fun x => fillComposeInner ρ F κ x t)
      (fun x i => by by_cases h : i ∈ C₀ <;> simp [h, fillComposeInner_onCorrupt])).symm
  have hinit : ((composeMultiAdaptive ρ F).machine κ).init.eval = ((composeAdaptive ρ.toJoint
      (F.multiSession (Fin m)).toProtocol).machine κ).init.eval.bind fun s => (ProbComp.eval
      (OracleComp.pi fun _ : Fin m => F.init κ)).map (fillComposeInner ρ F κ s) := by
    simp only [composeMultiAdaptive, composeAdaptive, AdaptiveMultiHybridProtocol.toJoint,
      AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.multiSession,
      MultiHybridProtocol.toJoint, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    pmf_swap
    simp [fillComposeInner, fillMultiSub]
  simp only [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hinit]
  exact congrArg _ (funext fun s => congrArg (PMF.map · _) (funext fun t => by
    simp only [fillRouterState, ← hfold s t, fillComposeInner_view_eq]))

/-- Exact router-level lazy-vs-eager equivalence for adaptive joint-state UC: running any adaptive
protocol client `prog` against `adaptiveRouter mode (composeAdaptive ρ.toJoint (F.multiSession
(Fin m)).toProtocol)` gives the exact same output distribution as running its demultiplexed
simulation against `adaptiveRouter mode (composeMultiAdaptive ρ F)`. -/
theorem eval_run_adaptiveRouter_compose_toJoint_multiSession {α : Type} (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (prog : ProbOracleComp
      (adaptiveProtocolSpec n In Out
        (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))) α) :
    ((adaptiveRouter mode
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) κ C₀).run prog).eval =
      ((adaptiveRouter mode (composeMultiAdaptive ρ F) κ C₀).run
        (ProbOracleComp.simulate (mapRightHandler adaptiveDemuxNetQ) prog)).eval := by
  rw [run_simulate_demuxRouter]
  refine (Machine.eval_run_eq_of_kernel _ _ (fun _ => True) (fun s => (ProbComp.eval (OracleComp.pi
    fun _ : Fin m => F.init κ)).map (fillRouterState ρ F κ s)) (fun q s _ => ?_)
    (fun _ _ _ _ _ => trivial) (kernel_init mode ρ F κ C₀) (fun _ _ => trivial) prog).symm
  uc_norm
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | ⟨i, req⟩ | req))
  all_goals dsimp only [mapRightRouter, adaptiveDemuxNetQ, routedToAdaptiveNetQ, demuxNetQuery,
    adaptiveRouter, StateT.run, fillRouterState]
  · by_cases hi : i ∈ s.corrupted
    · simp only [hi, ↓reduceIte, closeEval_pure, pmf_norm, PMF.map]
    · simp only [hi, ↓reduceIte]
      exact outerStep_kernel ρ F κ s (((ρ.machine κ).handle (.inl (i, x))).run s.inner.outer.inner)
        _root_.id _root_.id
  · simp only [closeEval_pure, pmf_norm, PMF.map]
  · by_cases hi : i ∈ s.corrupted
    · simp only [hi, ↓reduceIte]
      exact outerStep_kernel ρ F κ s (((ρ.machine κ).handle (.inl (i, x))).run s.inner.outer.inner)
        _root_.id AdaptiveNetR.party
    · simp only [hi, ↓reduceIte, closeEval_pure, pmf_norm, PMF.map]
  · have hm : (composeMultiAdaptive ρ F).memory = .erasing ∧ (composeAdaptive ρ.toJoint
        (F.multiSession (Fin m)).toProtocol).memory = .erasing := ⟨rfl, rfl⟩
    by_cases hi : i ∈ s.corrupted
    · cases mode <;> simp only [hi, ↓reduceIte, AdaptiveProtocol.corruptionReport, hm.1, hm.2,
        reduceCtorEq, closeEval_pure, pmf_norm, PMF.map, fillComposeInner_view_eq]
    · cases mode <;> simp only [hi, ↓reduceIte, AdaptiveProtocol.corruptionReport, hm.1, hm.2,
        reduceCtorEq, closeEval_pure, pmf_norm, PMF.map, ← fillComposeInner_onCorrupt,
        fillComposeInner_view_eq]
  · exact outerStep_kernel ρ F κ s (((ρ.machine κ).handle (.inr q)).run s.inner.outer.inner)
      Sum.inl AdaptiveNetR.net
  · by_cases hi : i ∈ s.inner.sub.corrupted
    · have h := subNet_kernel_step ρ F κ req.ssid (F.onInput κ i req.input) (Sum.inr ∘ Sum.inl) s
      refine Eq.trans ?_ (h.trans ?_)
      · exact congrArg _ (funext fun t => congrArg (fun p => closeEval (p >>= _)) (ite_eq_left hi))
      · exact congrArg (fun p => (closeEval (p >>= _)).bind _) (ite_eq_left hi).symm
    · have hL (t) : ((composeMultiAdaptive ρ F).machine κ).handle
          (.inr (.sub req.ssid (.inl (i, req.input)))) (fillComposeInner ρ F κ s.inner t) =
          pure (.inr (.inl none), fillComposeInner ρ F κ s.inner t) := ite_eq_right hi
      have hR : ((composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol).machine κ).handle
          (.inr (.inr (.inl (i, req)))) s.inner = pure (.inr (.inl none), s.inner) :=
        ite_eq_right hi
      simp only [hL, hR, closeEval_bind, closeEval_pure, pmf_norm, PMF.map,
        AdaptiveProtocol.recordSnapshot, fillComposeInner_view_eq]
  · exact subNet_kernel_step ρ F κ req.ssid (F.onBackdoor κ req.query) (Sum.inr ∘ Sum.inr) s

end KernelEquivalence

/-! ### Adaptive joint-state execution identities and composition theorems -/

section AdaptiveJUCTheorems

variable {m n : ℕ}
variable {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat AdvQ AdvR : Type}

/-- Exact adaptive joint-state execution identity (step of [CanettiRabin2003] Theorem 1 in the
snapshot call-bounded model): `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` with
adversary `A` and `composeMultiAdaptive ρ F` with `adaptiveJointDemux A` induce identical Boolean
output distributions across both `CorruptionMode`s, arbitrary probabilistic `F.init`, arbitrary
`F.onCorrupt`, and both `.erasing` and `.nonErasing` outer `ρ`. -/
theorem eval_adaptiveExec_compose_toJoint_multiSession (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) A Z κ z).eval =
      (adaptiveExec mode (composeMultiAdaptive ρ F) (adaptiveJointDemux A) Z κ z).eval := by
  simp only [adaptiveExec, adaptiveExecMachine, Machine.run_comp]
  rw [link_liftAdaptiveAdversary_demux]
  exact eval_run_adaptiveRouter_compose_toJoint_multiSession mode ρ F κ (A.initial κ) _

/-- Reverse adaptive joint-state execution identity: `composeMultiAdaptive ρ F` with adversary `A`
and `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` with `adaptiveJointMux A`
induce identical output distributions. -/
theorem eval_adaptiveExec_composeMultiAdaptive_toJoint (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)
    (A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (composeMultiAdaptive ρ F) A Z κ z).eval =
      (adaptiveExec mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
        (adaptiveJointMux A) Z κ z).eval := by
  rw [eval_adaptiveExec_compose_toJoint_multiSession, adaptiveJointDemux_adaptiveJointMux]

/-- Demultiplexing sessions keeps the external-query budget of an adaptive adversary (private
samples are not counted). -/
theorem isExtQueryBounded_adaptiveJointDemux
    {A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR} {κ tA : ℕ} (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((adaptiveJointDemux A).machine κ).IsExtQueryBounded tA := fun q s =>
  OracleComp.IsCostBounded.interpret (by rintro (_ | _) <;> exact .query _) (hA q s)

/-- **External-query budget of the adaptive joint-state simulator.** If the dummy-adversary
simulator `S_D` makes at most `tS` external network queries per activation and the outer adversary
`A` at most `tA`, the composed joint-state simulator makes at most `tA * (tS + 1)`. The extra
query corrupts a party in the outer hybrid. Private samples are not counted. -/
theorem isExtQueryBounded_jointStateSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    {A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR}
    {κ tS tA : ℕ} (hS : (S_D.machine κ).IsExtQueryBounded tS)
    (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode C₀ S_D)) A).machine
      κ).IsExtQueryBounded (tA * (tS + 1)) :=
  hA.comp (isExtQueryBounded_adaptiveJointDemux
    (isExtQueryBounded_adaptiveHybridSim mode C₀ hS))

private theorem adaptiveEmulatesWithin_of_eval_eq {NQ₁ NR₁ V₁ NQ₂ NR₂ V₂ : Type}
    {mode : CorruptionMode} {P : AdaptiveProtocol n In Out NQ₁ NR₁ V₁}
    {Q : AdaptiveProtocol n In Out NQ₂ NR₂ V₂}
    (sim : ∀ {AdvQ' AdvR'}, AdaptiveAdversary n In Out NQ₁ NR₁ V₁ AdvQ' AdvR' →
      AdaptiveAdversary n In Out NQ₂ NR₂ V₂ AdvQ' AdvR')
    (hsim_pb : ∀ {AdvQ' AdvR'} {A : AdaptiveAdversary n In Out NQ₁ NR₁ V₁ AdvQ' AdvR'} {pA},
      A.PolyBounded pA → (sim A).PolyBounded pA)
    (heq : ∀ {AdvQ' AdvR'} (A : AdaptiveAdversary n In Out NQ₁ NR₁ V₁ AdvQ' AdvR')
      (Z : AdaptiveEnvironment n In Out AdvQ' AdvR') (κ : ℕ) (z : List Bool),
      (adaptiveExec mode P A Z κ z).eval = (adaptiveExec mode Q (sim A) Z κ z).eval) :
    AdaptiveEmulatesWithin mode P Q Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨sim A, pA, hsim_pb hA, SimPolyBound.refl pA, fun Z _ _ κ z => by
    simp only [adaptiveAdvantage, Game.advantage, heq A Z κ z, nnDist_self, le_rfl]⟩

/-- Zero-error adaptive joint-state step (`toJoint → composeMultiAdaptive`) in the snapshot
call-bounded model via `adaptiveJointDemux`. -/
theorem AdaptiveEmulatesWithin.toJoint_multiSession (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) :
    AdaptiveEmulatesWithin mode
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
      (composeMultiAdaptive ρ F)
      Polynomial.X (fun _ _ _ => 0) :=
  adaptiveEmulatesWithin_of_eval_eq adaptiveJointDemux adaptiveJointDemux_polyBounded
    (eval_adaptiveExec_compose_toJoint_multiSession mode ρ F)

/-- Zero-error reverse adaptive joint-state step (`composeMultiAdaptive → toJoint`) in the snapshot
call-bounded model via `adaptiveJointMux`. -/
theorem AdaptiveEmulatesWithin.multiSession_toJoint (mode : CorruptionMode)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) :
    AdaptiveEmulatesWithin mode
      (composeMultiAdaptive ρ F)
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
      Polynomial.X (fun _ _ _ => 0) :=
  adaptiveEmulatesWithin_of_eval_eq adaptiveJointMux adaptiveJointMux_polyBounded
    (eval_adaptiveExec_composeMultiAdaptive_toJoint mode ρ F)

private theorem transfer_dummy_toJoint {mode : CorruptionMode} {C₀ : ℕ → Finset (Fin n)}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_h : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ ViewHat))}
    {qH : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : (∀ κ, (S_h.machine κ).IsBounded (qH κ)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) S_h)
        AdaptiveEnvWithin ε) :
    (∀ κ, ((adaptiveJointDemux S_h).machine κ).IsBounded (qH κ)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeMultiAdaptive ρ F) (adaptiveJointDemux S_h))
        AdaptiveEnvWithin ε :=
  ⟨fun κ => adaptiveJointDemux_isBounded_at (h.1 κ), fun κ qZ test hZ => by
    have heq : adaptiveWorld mode (composeMultiAdaptive ρ F) (adaptiveJointDemux S_h) test κ =
        adaptiveWorld mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
          S_h test κ :=
      (eval_adaptiveExec_compose_toJoint_multiSession mode ρ F S_h test.env κ test.aux).symm
    simpa only [heq] using h.2 κ qZ test hZ⟩

/-- **Factor-`1` concrete adaptive JUC composition (dummy adversary, without `CorruptSync`):**
in the snapshot, call-bounded, fixed-`n`-party, fixed-`m`-session adaptive UC model (step toward
Theorem 1 of [CanettiRabin2003] under adaptive corruptions), given any concrete dummy-adversary
realization `ρHat` of `(F.multiSession (Fin m)).toProtocol` with simulator `S_D` and error
`ε_joint` under `AdaptiveEnvWithin`, substituting `ρHat` into `ρ.toJoint` yields
`Game.IndistinguishableWithin` against `composeMultiAdaptive ρ F` with simulator
`adaptiveJointDemux (adaptiveHybridSim mode C₀ S_D)` of budget `qD κ + 1` and factor-`1` error
`fun κ qZ => ε_joint κ (absorbAdaptiveCheckBound qZ (qρ κ))` (no `m` factor). -/
theorem composeAdaptive_toJoint_dummy_indistinguishableWithin {mode : CorruptionMode}
    {C₀ : ℕ → Finset (Fin n)}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    {qρ qD : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode ρHat (adaptiveDummyAdversary C₀ NQ NR))
      (adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) AdaptiveEnvWithin ε_joint) :
    let S_j := adaptiveJointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) (adaptiveHybridSim mode C₀ S_D)
    (∀ κ, (S_j.machine κ).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeMultiAdaptive ρ F) S_j)
        AdaptiveEnvWithin (fun κ qZ => ε_joint κ (absorbAdaptiveCheckBound qZ (qρ κ))) :=
  transfer_dummy_toJoint (composeAdaptive_dummy_indistinguishableWithin
    hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable
    (fun κ => AdaptiveMultiHybridProtocol.toJoint_isBounded_at (hρ κ)) hSD hReal)

/-- **Factor-`1` concrete adaptive JUC composition (arbitrary adversary, without `CorruptSync`):**
for any outer adversary `A` of concrete call budget `qA : ℕ → ℕ`, composing `A` on top of
`adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)` yields simulator budget
`adaptiveCompSimBound (qD κ + 1) (qA κ)` and factor-`1` error
`ε_joint κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem composeAdaptive_toJoint_indistinguishableWithin {mode : CorruptionMode}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode ρHat (adaptiveDummyAdversary A.initial NQ NR))
      (adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) AdaptiveEnvWithin ε_joint) :
    let S_out := compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) A)
        (adaptiveWorld mode (composeMultiAdaptive ρ F) S_out)
        AdaptiveEnvWithin
        (fun κ qZ =>
          ε_joint κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hSj, hIndD⟩ :=
    composeAdaptive_toJoint_dummy_indistinguishableWithin hρ_view hρHat_view hρ hSD hReal
  compAdaptiveSim_indistinguishableWithin A hSj hA hIndD

/-- **Sharper factor-`1` concrete adaptive JUC composition (dummy adversary, under `CorruptSync`):**
eliminates `.status` probe overhead using exact `adaptiveAbsorbBound qZ (qρ κ)`. -/
theorem composeAdaptive_toJoint_dummy_indistinguishableWithin_of_corruptSync {mode : CorruptionMode}
    {C₀ : ℕ → Finset (Fin n)}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    {qρ qD : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode C₀ (F.multiSession (Fin m)).toProtocol)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode ρHat (adaptiveDummyAdversary C₀ NQ NR))
      (adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) AdaptiveEnvWithin ε_joint) :
    let S_j := adaptiveJointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) (adaptiveHybridSim mode C₀ S_D)
    (∀ κ, (S_j.machine κ).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeMultiAdaptive ρ F) S_j)
        AdaptiveEnvWithin (fun κ qZ => ε_joint κ (adaptiveAbsorbBound qZ (qρ κ))) :=
  transfer_dummy_toJoint (composeAdaptive_dummy_indistinguishableWithin_of_corruptSync
    hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable hSync
    (fun κ => AdaptiveMultiHybridProtocol.toJoint_isBounded_at (hρ κ)) hSD hReal)

/-- **Sharper factor-`1` concrete adaptive JUC composition (arbitrary adversary, under
`CorruptSync`):** achieves simulator budget `adaptiveCompSimBound (qD κ + 1) (qA κ)` and error
`ε_joint κ (adaptiveAbsorbBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem composeAdaptive_toJoint_indistinguishableWithin_of_corruptSync {mode : CorruptionMode}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial (F.multiSession (Fin m)).toProtocol)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode ρHat (adaptiveDummyAdversary A.initial NQ NR))
      (adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) AdaptiveEnvWithin ε_joint) :
    let S_out := compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) A)
        (adaptiveWorld mode (composeMultiAdaptive ρ F) S_out)
        AdaptiveEnvWithin
        (fun κ qZ =>
          ε_joint κ (adaptiveAbsorbBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hSj, hIndD⟩ := composeAdaptive_toJoint_dummy_indistinguishableWithin_of_corruptSync
    hρ_view hρHat_view hSync hρ hSD hReal
  compAdaptiveSim_indistinguishableWithin A hSj hA hIndD

/-- Polynomial concrete adaptive JUC composition for `AdaptiveEmulatesDummyWithin` (step toward
Theorem 1 of [CanettiRabin2003] under adaptive corruptions in the snapshot call-bounded model;
no `m` factor in error). -/
theorem AdaptiveEmulatesDummyWithin.compose_toJoint {mode : CorruptionMode}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {pρ pD : Polynomial ℕ} {ε_joint : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveEmulatesDummyWithin mode ρHat (F.multiSession (Fin m)).toProtocol pD ε_joint) :
    AdaptiveEmulatesDummyWithin mode
      (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F)
      (pD + 1) (fun pZ => ε_joint (absorbAdaptiveCheckPoly pZ pρ)) := by
  intro C₀
  obtain ⟨S_D, hSD, hadv⟩ :=
    (h.compose hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable
      hρ.toJoint) C₀
  refine ⟨adaptiveJointDemux S_D, adaptiveJointDemux_polyBounded hSD, fun Z pZ hZ κ z => ?_⟩
  have heq := eval_adaptiveExec_compose_toJoint_multiSession mode ρ F S_D Z κ z
  simpa only [adaptiveAdvantage, ← heq] using hadv Z pZ hZ κ z

/-- Polynomial concrete adaptive JUC composition for `AdaptiveEmulatesWithin` (step toward
Theorem 1 of [CanettiRabin2003] under adaptive corruptions in the snapshot call-bounded model;
no `m` factor in error). -/
theorem AdaptiveEmulatesWithin.compose_toJoint {mode : CorruptionMode}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {pρ g : Polynomial ℕ} {ε_joint : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveEmulatesWithin mode ρHat (F.multiSession (Fin m)).toProtocol g ε_joint) :
    AdaptiveEmulatesWithin mode
      (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε_joint 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ)) :=
  (h.emulatesDummyWithin.compose_toJoint hρ_view hρHat_view hρ).emulatesWithin

/-- Asymptotic adaptive JUC composition for `AdaptiveEmulates` (step toward Theorem 1 of
[CanettiRabin2003] under adaptive corruptions in the snapshot call-bounded model): if `ρHat`
adaptively emulates `(F.multiSession (Fin m)).toProtocol`, then `composeAdaptive ρ.toJoint ρHat`
adaptively emulates `composeMultiAdaptive ρ F`. -/
theorem AdaptiveEmulates.compose_toJoint {mode : CorruptionMode}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {pρ : Polynomial ℕ}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveEmulates mode ρHat (F.multiSession (Fin m)).toProtocol) :
    AdaptiveEmulates mode (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F) :=
  (h.compose hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable
      hρ.toJoint).trans
    ((AdaptiveEmulatesWithin.toJoint_multiSession mode ρ F).emulates fun _ _ => negligible_zero)

/-- Transitive asymptotic adaptive JUC realization corollary (step toward Theorem 1 of
[CanettiRabin2003] under adaptive corruptions in the snapshot call-bounded model): if `ρHat`
adaptively emulates `(F.multiSession (Fin m)).toProtocol` and `composeMultiAdaptive ρ F` adaptively
emulates `G`, then `composeAdaptive ρ.toJoint ρHat` adaptively emulates `G`. -/
theorem AdaptiveEmulates.compose_toJoint_trans {mode : CorruptionMode}
    {GQ GR GView : Type}
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {G : AdaptiveProtocol n In Out GQ GR GView} {pρ : Polynomial ℕ}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveEmulates mode ρHat (F.multiSession (Fin m)).toProtocol)
    (hG : AdaptiveEmulates mode (composeMultiAdaptive ρ F) G) :
    AdaptiveEmulates mode (composeAdaptive ρ.toJoint ρHat) G :=
  (h.compose_toJoint hρ_view hρHat_view hρ).trans hG

end AdaptiveJUCTheorems

/-! ### Inline non-vacuity and boundary separation witnesses -/

/-- Witness 1 (positive non-vacuity): `AdaptiveEmulates.compose_toJoint` and
`AdaptiveIdealFunctionality.multiSession_polyBounded` apply non-vacuously in `.adaptive` mode with
probabilistic `F.init` (`ProbComp.unifFin 1`), non-commuting `F.onCorrupt`, non-trivial `F.reveal`,
and a two-session hybrid `ρ`. -/
private example :
    let F : AdaptiveIdealFunctionality 2 Unit Bool Unit Unit (Fin 2 × List (Fin 2)) :=
      { State := Fin 2 × List (Fin 2)
        init := fun _ => (·, []) <$> ProbComp.unifFin 1
        onInput := fun _ _ _ => fun s => pure (some (s.1 == 0), s)
        onBackdoor := fun _ _ => fun s => pure ((), s)
        reveal := fun _ s _ => s
        onCorrupt := fun _ i s => (s.1, s.2 ++ [i]) }
    let ρ : AdaptiveMultiHybridProtocol 2 2 Unit Bool Unit Unit Unit Bool Unit :=
      { machine := fun _ => {
          State := Unit
          init := pure ()
          handle
            | .inl (i, _) => fun _ => do
                let b₀ ← ProbOracleComp.query ⟨0, i, ()⟩
                let b₁ ← ProbOracleComp.query ⟨1, i, ()⟩
                pure (some (b₀.getD false || b₁.getD false), ())
            | .inr _ => fun _ => pure ((), ()) }
        view := fun _ _ _ => ()
        onCorrupt := fun _ _ s => s
        memory := .erasing }
    AdaptiveEmulates .adaptive
        (composeAdaptive ρ.toJoint (F.multiSession (Fin 2)).toProtocol)
        (composeMultiAdaptive ρ F) ∧
      (F.multiSession (Fin 2)).toProtocol.PolyBounded 2 := by
  intro F ρ
  have hF : F.toProtocol.PolyBounded 1 := fun _ => by
    rw [Polynomial.eval_one]
    exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _), fun q _ => by
      rcases q with ⟨_, _⟩ | _ <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)⟩
  have hρ : ρ.PolyBounded 2 := fun _ => by
    rw [Polynomial.eval_ofNat]
    exact ⟨.pure _ _, fun q _ => by
      rcases q with ⟨_, _⟩ | _
      · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)⟩
  exact ⟨AdaptiveEmulates.compose_toJoint
    (AdaptiveMultiHybridProtocol.ViewStableOnCorrupt.of_erasing rfl)
    (F.multiSession (Fin 2)).toProtocol_viewStable hρ (AdaptiveEmulates.refl .adaptive _),
    by simpa using AdaptiveIdealFunctionality.multiSession_polyBounded (Fin 2) hF⟩

/-- Witness 2 (adaptive corruption propagation and lazy-session boundary): in `F.multiSession`,
corrupting party `1` then party `0` before activating session `0` reports `none` for uninvoked
session `0`, and activating session `0` afterwards replays corruptions in exact chronological order
`[1, 0]` (separating `.adaptive` propagation from `.static` mode where `C₀ = ∅` blocks
corruptions). -/
private example :
    let F : AdaptiveIdealFunctionality 2 Unit Unit Unit Unit (List (Fin 2)) :=
      { State := List (Fin 2)
        init := fun _ => pure []
        onInput := fun _ _ _ => fun s => pure (some (), s)
        onBackdoor := fun _ _ => fun s => pure ((), s)
        reveal := fun _ s _ => s
        onCorrupt := fun _ i s => s ++ [i] }
    let spec := adaptiveExecSpec 2 (SubSessionInput (Fin 2) Unit) Unit
      (AdaptiveNetQ 2 (SubSessionInput (Fin 2) Unit) (SubSessionBackdoor (Fin 2) Unit))
      (AdaptiveNetR Unit Unit (Fin 2 → Option (List (Fin 2))))
    let Z : AdaptiveEnvironment 2 (SubSessionInput (Fin 2) Unit) Unit
        (AdaptiveNetQ 2 (SubSessionInput (Fin 2) Unit) (SubSessionBackdoor (Fin 2) Unit))
        (AdaptiveNetR Unit Unit (Fin 2 → Option (List (Fin 2)))) :=
      fun _ _ => do
        let _ ← ProbOracleComp.query (spec := spec) (.inr (.corrupt 1))
        let r₁ ← ProbOracleComp.query (spec := spec) (.inr (.corrupt 0))
        let _ ← ProbOracleComp.query (spec := spec) (.inr (.net ⟨0, ()⟩))
        let r₂ ← ProbOracleComp.query (spec := spec) (.inr (.corrupt 0))
        pure (match r₁, r₂ with
          | .corrupt (some rep₁), .corrupt (some rep₂) =>
              decide (rep₁.current 0 = none ∧ rep₂.current 0 = some [1, 0])
          | _, _ => false)
    (adaptiveExec .adaptive (F.multiSession (Fin 2)).toProtocol
        (adaptiveDummyAdversary (fun _ => ∅) _ _) Z 0 []).eval = PMF.pure true ∧
      (adaptiveExec .static (F.multiSession (Fin 2)).toProtocol
        (adaptiveDummyAdversary (fun _ => ∅) _ _) Z 0 []).eval = PMF.pure false := by
  intro F spec Z
  have hr : ∀ mode,
      (adaptiveExec mode (F.multiSession (Fin 2)).toProtocol
        (adaptiveDummyAdversary (fun _ => ∅) _ _) Z 0 []).eval =
        PMF.pure (decide (mode = .adaptive)) := by
    intro mode
    rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    cases mode with
    | static =>
      uc_norm [F, Z, adaptiveRouter, AdaptiveIdealFunctionality.multiSession,
        AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.initWithLog,
        AdaptiveProtocol.applyInitialCorruptions, AdaptiveProtocol.corruptionReport,
        AdaptiveProtocol.recordSnapshot, lazySessionStep, StateT.run, List.finRange]
      simp
    | adaptive =>
      uc_norm [F, Z, adaptiveRouter, AdaptiveIdealFunctionality.multiSession,
        AdaptiveIdealFunctionality.toProtocol, AdaptiveIdealFunctionality.initWithLog,
        AdaptiveProtocol.applyInitialCorruptions, AdaptiveProtocol.corruptionReport,
        AdaptiveProtocol.recordSnapshot, lazySessionStep, StateT.run, List.finRange]
      simp [Function.update]
  exact ⟨hr .adaptive, hr .static⟩

/-- Witness 3 (negative falsifiability): `composeAdaptive ρ.toJoint ρBad` (returning `some false`)
does NOT emulate `composeMultiAdaptive ρ F` (returning `some true`) under `.adaptive` corruptions:
a `1`-call environment (`askOnceEnv.toAdaptive`) querying honest party `0` distinguishes them with
advantage `1` against every simulator `S` with `S.initial 0 = ∅`. -/
private example :
    let F : AdaptiveIdealFunctionality 1 Unit Bool Unit Unit Unit :=
      { State := Unit, init := fun _ => pure ()
        onInput := fun _ _ _ => fun _ => pure (some true, ())
        onBackdoor := fun _ _ => fun _ => pure ((), ()), reveal := fun _ _ _ => () }
    let ρBad : AdaptiveProtocol 1 (SubSessionInput (Fin 1) Unit) Bool Unit Unit Unit :=
      { machine := fun _ => {
          State := Unit, init := pure ()
          handle | .inl _ => fun _ => pure (some false, ()) | .inr _ => fun _ => pure ((), ()) }
        view := fun _ _ _ => (), onCorrupt := fun _ _ s => s, memory := .erasing }
    let ρ : AdaptiveMultiHybridProtocol 1 1 Unit Bool Unit Unit Unit Bool Unit :=
      { machine := fun _ => {
          State := Unit, init := pure ()
          handle
            | .inl (i, _) => fun _ => (·, ()) <$> ProbOracleComp.query ⟨0, i, ()⟩
            | .inr _ => fun _ => pure ((), ()) }
        view := fun _ _ _ => (), onCorrupt := fun _ _ s => s, memory := .erasing }
    let AdvQ := AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 (SubSessionInput (Fin 1) Unit) Unit)
    let AdvR := AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
    ∀ (S : AdaptiveAdversary 1 Unit Bool (MultiNetQ 1 Unit (RoutedNetQ 1 Unit Unit))
        (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit (Fin 1 → Option Unit)) AdvQ AdvR),
      S.initial 0 = ∅ →
      adaptiveAdvantage .adaptive (composeAdaptive ρ.toJoint ρBad) (composeMultiAdaptive ρ F)
        (adaptiveDummyAdversary (fun _ => ∅) _ _) S askOnceEnv.toAdaptive 0 [] = 1 := by
  intro F ρBad ρ AdvQ AdvR S hS0
  have hAsk {Q R : Type} : askOnceEnv.toAdaptive (n := 1) (In := Unit) (Out := Bool) (AdvQ := Q)
      (AdvR := R) 0 [] = (Option.getD · false) <$> ProbOracleComp.query
        (spec := adaptiveExecSpec 1 Unit Bool Q R) (.inl (.party 0 ())) :=
    OracleComp.interpret_map _ _ _
  have hρJ : (ρ.toJoint.machine 0).handle (.inl (0, ())) () = (·, ()) <$> ProbOracleComp.query
      (spec := partySpec 1 (SubSessionInput (Fin 1) Unit) Bool) (0, ⟨0, ()⟩) :=
    OracleComp.interpret_map _ _ _
  have hρInit : (ρ.toJoint.machine 0).init = pure () := rfl
  have hL : (adaptiveExec .adaptive (composeAdaptive ρ.toJoint ρBad)
      (adaptiveDummyAdversary (fun _ => ∅) _ _) askOnceEnv.toAdaptive 0 []).eval =
      PMF.pure false := by
    rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hAsk]
    uc_norm [ρBad, adaptiveRouter, composeAdaptive, subPartyMachine,
      AdaptiveProtocol.applyInitialCorruptions, AdaptiveProtocol.recordSnapshot, List.finRange,
      StateT.run, hρInit, Fin.isValue, Finset.notMem_empty, ↓reduceIte, List.ofFn_succ,
      List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    rw [hρJ]
    uc_norm [StateT.run, Finset.notMem_empty, ↓reduceIte]
  have hR : (adaptiveExec .adaptive (composeMultiAdaptive ρ F) S askOnceEnv.toAdaptive 0 []).eval =
      PMF.pure true := by
    rw [eval_adaptiveExec_askOnce_eq_dummy, adaptiveExec_dummyAdversary, hS0,
      Machine.eval_run_eq_bind_closeEval, hAsk]
    uc_norm [ρ, F, adaptiveRouter, composeMultiAdaptive, multiSubPartyMachine,
      AdaptiveProtocol.applyInitialCorruptions, AdaptiveProtocol.recordSnapshot, List.finRange,
      OracleComp.pi, StateT.run, Fin.isValue, Finset.notMem_empty, ↓reduceIte, List.ofFn_succ,
      List.ofFn_zero, List.foldl_cons, List.foldl_nil, Function.update_eq_self, insert_empty_eq]
  rw [adaptiveAdvantage, hL, hR]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.Protocols.UC
