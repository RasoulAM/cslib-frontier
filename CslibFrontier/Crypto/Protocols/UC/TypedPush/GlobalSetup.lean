/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup.Compose
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Pull-to-Push Bridge and Non-Programmability Separations for `UC.TypedPush` Global Setup

Re-exports `GlobalSetup.Defs` and `GlobalSetup.Compose`, proves exact output-distribution equality
between `ucGTypedPushSystem` and `UC.GlobalExec` at `ucGPullBridgeFuel bZ tA tP`, lifts
`UC.GEmulatesWithin` to embedded push runs, and proves an active-simulator non-programmability
separation against **arbitrary native** `PushComponent` simulators (`#6043`, `#8377`).

All declarations are original library infrastructure in the statistical,
unbounded-local-computation, call-bounded, fixed-`n`-party, static-corruption (for the
`UC.GlobalExec` bridge), single-token push runtime with static wiring; no equivalence to the PPT
ITM GUC/EUC model of [CanettiDPW2007] (ePrint 2006/432) or UC of [Canetti2020] is claimed.

## Model and scope

* **Tight bridge fuel:** `ucGPullBridgeFuel bZ tA tP = 2 * bZ * (max tP (tA * (tP + 1)) + 1) + 1`
  counts only external oracle queries (`ProbOracleComp.IsQueryBounded`), imposes **no** query bound
  on `G`, equals `ucPullBridgeFuel bZ tA` at `tP = 0`, and is exact at `(1, 1, 1)` (`7` vs. `6`).
* **Embedded vs. native quantification:** The bridge and `typedPush_*` lifts quantify over embedded
  pull-model wrappers (`ucG*Comp`). By contrast, `half_le_advantage_gExecSystem_coinSetup_active`
  quantifies over **arbitrary native** `PushComponent` simulators `S` (unbounded, possibly yielding,
  halting, or looping), activated first so `S` may query `UC.indepCoinFunc`'s backdoor and
  `UC.coinSetup`. (Passive `UC.coinDistinguisherEnv` exact `1 / 2` for embedded simulators follows
  directly from `eval_exec_ucGTypedPushSystem` and `UC.gAdvantage_coinSetup_eq_half`.)
* **Continuation-wrapper sampling bounds:** `isBounded_ucGSetupComp` (in `Defs.lean`) preserves
  `G`'s sampling budget; as in `PullBridge.lean`, reachable-state sampling-call bounds for
  `ucGEnvComp`/`ucGAdvComp`/`ucGProtoComp` are left to a separate `PullBridgeConcrete`-style layer.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ActiveCoinState`, `activeCoinDistinguisherEnv`: deterministic
  zero-sampling, `3`-emission-bounded environment activating `A`/`S` first, then comparing party
  `0`'s output against a direct `UC.coinSetup` query.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_ucGTypedPushSystem`,
  `eval_run_ucGTypedPushSystem`, `eval_exec_ucGTypedPushSystem`,
  `eval_run_ucGTypedPushSystem_none_eq_zero`: exact equivalence with `UC.GlobalExec` and zero
  timeout at `ucGPullBridgeFuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_of_gEmulatesWithin`: concrete `UC.GEmulatesWithin`
  lift into embedded `ucGTypedPushSystem` (single-session `UC.gCompose` follows via
  `UC.GEmulatesWithin.compose` and `UC.gCompose_polyBounded`; asymptotic `UC.GEmulates` and
  `UC.Computational.Close` follow by rewriting with `eval_exec_ucGTypedPushSystem`).
* `Cslib.Crypto.Protocols.UC.TypedPush.half_le_advantage_gExecSystem_coinSetup_active`:
  non-programmability separation (`≥ 1 / 2`, all `fuel₂`) against every native `PushComponent`
  simulator `S`, even after activating `S` first.

## Interface lemmas

`isBounded_activeCoinDistinguisherEnv`, `emitBounded_activeCoinDistinguisherEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007), §2.2.2–§2.2.4 and §3.1.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Pull-to-push bridge for `UC.GlobalExec` -/

private theorem ext_of_total {ι : Type} {spec : ι → Type} {α : Type}
    {p : ProbOracleComp spec α} {t : ℕ} (h : OracleComp.IsQueryBounded p t) :
    ProbOracleComp.IsQueryBounded p t :=
  h.of_le fun q => by cases q <;> simp

private theorem ext_query_bind_succ {ι : Type} {spec : ι → Type} {α : Type}
    {q : ι} {k : spec q → ProbOracleComp spec α} {b : ℕ}
    (h : ProbOracleComp.IsQueryBounded (PFunctor.FreeM.bind (OracleComp.query (.inr q)) k) b) :
    ∃ b', b = b' + 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (k r) b' := by
  obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  simp only [Sum.elim_inr] at hle hk
  exact ⟨b - 1, by omega, hk⟩

private theorem machine_runFrom_query_bind {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) {α : Type} (q : ιE) (cont : E q → ProbOracleComp E α) (s : M.State) :
    M.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) s =
      (M.handle q).run s >>= fun y => M.runFrom (cont y.1) y.2 := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change M.runFrom (ProbOracleComp.query q >>= cont) s = _
  rw [Machine.runFrom_bind, Machine.runFrom_query]

section BridgeProof

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
  {G : UC.GlobalSetup GSpec} {π : UC.GlobalProtocol n In Out NetQ NetR GSpec}
  {A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec}
  {C : Finset (Fin n)} {Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec} {κ : ℕ}

private abbrev ucGSysState (sE : UCGEnvState n In Out AdvQ AdvR GSpec) (sG : (G κ).State)
    (sP : UCGProtoState Out NetR (π κ C).State GSpec)
    (sA : UCGAdvState n In Out NetQ NetR AdvR (A κ C).State GSpec) :
    SystemState (ucGTypedPushSystem G π A C Z κ) :=
  ⟨sE, fun i => GPushRole.casesOn i sG sP sA⟩

private theorem ucGSysState_updG (sE sG sG' sP sA) :
    (ucGSysState (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA).updateNode
      .setup sG' = ucGSysState sE sG' sP sA :=
  congrArg (SystemState.mk (S := ucGTypedPushSystem G π A C Z κ) sE)
    (funext fun | .setup | .proto | .adv => rfl)

private theorem ucGSysState_updP (sE sG sP sP' sA) :
    (ucGSysState (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA).updateNode
      .proto sP' = ucGSysState sE sG sP' sA :=
  congrArg (SystemState.mk (S := ucGTypedPushSystem G π A C Z κ) sE)
    (funext fun | .setup | .proto | .adv => rfl)

private theorem ucGSysState_updA (sE sG sP sA sA') :
    (ucGSysState (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA).updateNode
      .adv sA' = ucGSysState sE sG sP sA' :=
  congrArg (SystemState.mk (S := ucGTypedPushSystem G π A C Z κ) sE)
    (funext fun | .setup | .proto | .adv => rfl)

private noncomputable abbrev runGOut (f : ℕ)
    (ts : SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
      (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec))
    (st : SystemState (ucGTypedPushSystem G π A C Z κ)) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$> runFrom (ucGTypedPushSystem G π A C Z κ) f ts st

private noncomputable def runGNode {ι : Type} {spec : ι → Type} {α : Type} (i : GPushRole) (f : ℕ)
    (ts : SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
      (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec))
    (st : SystemState (ucGTypedPushSystem G π A C Z κ))
    (act : UC.CompStep spec α → PushOutcome (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec i) ×
      ((ucGTypedPushSystem G π A C Z κ).comp i).State)
    (sub : ProbOracleComp spec α) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$> ((act <$> UC.advance sub) >>= fun x =>
    runFrom (ucGTypedPushSystem G π A C Z κ) f
      (ts.stepNode (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) i x.1) (st.updateNode i x.2))

private noncomputable def runGEnv (f : ℕ)
    (ts : SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
      (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec))
    (st : SystemState (ucGTypedPushSystem G π A C Z κ))
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool) :
    ProbComp (Option Bool) :=
  (fun x => x.1.output) <$> ((ucGEnvAction <$> UC.advance prog) >>= fun x =>
    runFrom (ucGTypedPushSystem G π A C Z κ) f
      (ts.stepEnv (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) x.1) { st with env := x.2 })

private theorem runGNode_sample {ι : Type} {spec : ι → Type} {α : Type} {i : GPushRole} {f : ℕ}
    {ts} {st : SystemState (ucGTypedPushSystem G π A C Z κ)} {act} {k : ℕ}
    {cont : Fin (k + 1) → ProbOracleComp spec α} :
    runGNode i f ts st act (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runGNode i f ts st act (cont a) := by
  simp only [runGNode, map_bind]
  rfl

private theorem runGEnv_sample {f : ℕ} {ts} {st : SystemState (ucGTypedPushSystem G π A C Z κ)}
    {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool} :
    runGEnv f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runGEnv f ts st (cont a) := by
  simp only [runGEnv, map_bind]
  rfl

private theorem runGNode_of_adv {ι : Type} {spec : ι → Type} {α : Type} {i : GPushRole} {f : ℕ}
    {ts} {st : SystemState (ucGTypedPushSystem G π A C Z κ)} {act} {sub : ProbOracleComp spec α}
    {cs out s' st' rhs} (ha : UC.advance sub = pure cs) (hact : act cs = (out, s'))
    (hst : st.updateNode i s' = st')
    (hk : runGOut f (ts.stepNode (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) i out) st' = rhs) :
    runGNode i f ts st act sub = rhs := by
  simpa only [runGNode, runGOut, ha, map_pure, hact, pure_bind, hst] using hk

private theorem runGEnv_query {f : ℕ} {ts sE sG sP sA q cont rhs} (out) (e')
    (hact : ucGEnvAction (UC.CompStep.wait q cont) = (out, e'))
    (hk : runGOut (Z := Z) f (ts.stepEnv (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) out)
      (ucGSysState e' sG sP sA) = rhs) :
    runGEnv f ts (ucGSysState (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA)
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) = rhs := by
  rw [runGEnv, UC.advance_query]
  simpa only [runGOut, map_pure, hact, pure_bind] using hk

private theorem runG_enter_node {ι : Type} {spec : ι → Type} {α : Type} {f : ℕ} {ts}
    {st : SystemState (ucGTypedPushSystem G π A C Z κ)} {i : GPushRole} {inp act}
    {sub : ProbOracleComp spec α} {rhs} (hf : 1 ≤ f) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node i inp)
    (hH : ((ucGTypedPushSystem G π A C Z κ).comp i).handle inp (st.node i) =
      act <$> UC.advance sub) (hk : runGNode i (f - 1) ts st act sub = rhs) :
    runGOut f ts st = rhs := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  dsimp only [runGOut, runGNode, Nat.add_sub_cancel] at hk ⊢
  rw [runFrom_succ_node _ f' ho ht (by simp [hh]), hH]
  exact hk

private theorem runG_enter_env {f : ℕ} {ts} {st : SystemState (ucGTypedPushSystem G π A C Z κ)}
    {d prog rhs} (hf : 1 ≤ f) (ho : ts.output = none) (ht : ts.token = .env d)
    (hH : (ucGTypedPushSystem G π A C Z κ).env.handle d st.env = ucGEnvAction <$> UC.advance prog)
    (hk : runGEnv (f - 1) ts st prog = rhs) : runGOut f ts st = rhs := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  dsimp only [runGOut, runGEnv, Nat.add_sub_cancel] at hk ⊢
  rw [runFrom_succ_env _ f' ho ht, hH]
  exact hk

private theorem runGSetupHop {f : ℕ} (c : GCaller) (g : ιG) {ts sE sG sP sA rhs}
    (hf : 1 ≤ f) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .setup ⟨c, g⟩)
    (hk : ∀ y : GSpec g × (G κ).State, runGOut (Z := Z) (f - 1)
      (ts.stepNode (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) .setup (.emit c ⟨g, y.1⟩))
      (ucGSysState sE y.2 sP sA) = rhs y) :
    runGOut f ts (ucGSysState (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA) =
      Machine.closeProgram (((G κ).handle g).run sG) >>= rhs := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  let S := ucGTypedPushSystem G π A C Z κ
  dsimp only [runGOut, Nat.add_sub_cancel] at hk ⊢
  rw [runFrom_succ_node S f' ho ht (by simp [hh])]
  let k : PushOutcome (ucGSetupSig GSpec) × (G κ).State → ProbComp (SysCfg S) := fun x =>
    runFrom S f' (ts.stepNode (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) .setup x.1)
      ((ucGSysState sE sG sP sA).updateNode .setup x.2)
  have hb : (Machine.closeProgram (((G κ).handle g).run sG) >>= fun y =>
      pure (PushOutcome.emit (sig := ucGSetupSig GSpec) c ⟨g, y.1⟩, y.2)) >>= k =
      Machine.closeProgram (((G κ).handle g).run sG) >>= fun y => k (.emit c ⟨g, y.1⟩, y.2) := by
    simp only [bind_assoc, pure_bind]
  refine (congrArg (Functor.map fun x => x.1.output) hb).trans ((map_bind ..).trans ?_)
  exact bind_congr fun y => (congrArg (fun st => (fun x => x.1.output) <$> runFrom S f' _ st)
    (ucGSysState_updG sE sG y.2 sP sA)).trans (hk y)

private theorem runGProtoStep_eq (donePort : GPushProtoOut)
    (act : UC.CompStep GSpec
        ((ucGProtoSig n In Out NetQ NetR GSpec).outMsg donePort × (π κ C).State) →
      PushOutcome (ucGProtoSig n In Out NetQ NetR GSpec) ×
        UCGProtoState Out NetR (π κ C).State GSpec)
    (waitSt : (g : ιG) → (GSpec g → ProbOracleComp GSpec
        ((ucGProtoSig n In Out NetQ NetR GSpec).outMsg donePort × (π κ C).State)) →
      UCGProtoState Out NetR (π κ C).State GSpec)
    (hDone : ∀ a sP', act (.done (a, sP')) = (.emit donePort a, .idle sP'))
    (hWait : ∀ g k, act (.wait g k) = (.emit .globalQuery g, waitSt g k))
    (hRes : ∀ g k r, (ucGProtoComp π κ C).handle ⟨.globalReply, ⟨g, r⟩⟩ (waitSt g k) =
      act <$> UC.advance (k r))
    {sub : ProbOracleComp GSpec
      ((ucGProtoSig n In Out NetQ NetR GSpec).outMsg donePort × (π κ C).State)}
    {contOut : ((ucGProtoSig n In Out NetQ NetR GSpec).outMsg donePort × (π κ C).State) ×
      (G κ).State → ProbComp (Option Bool)}
    {sE sA} {bP rem : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bP)
    (hOuter : ∀ a sP' sG' f' (ts' : SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
        (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec)),
      ts'.output = none → ts'.halted = ∅ → rem ≤ f' →
      runGOut (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) f'
        (ts'.stepNode (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) .proto (.emit donePort a))
        (ucGSysState sE sG' (.idle sP') sA) = contOut ((a, sP'), sG'))
    {f : ℕ} {ts sG sP₀} (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * bP + rem ≤ f) :
    runGNode (Z := Z) .proto f ts (ucGSysState sE sG sP₀ sA) act sub =
      Machine.closeProgram ((G κ).runFrom sub sG) >>= contOut := by
  induction sub using OracleComp.induction generalizing bP f ts sG sP₀ with
  | pure res =>
    exact runGNode_of_adv rfl (hDone res.1 res.2) (ucGSysState_updP ..) <|
      hOuter res.1 res.2 sG f ts ho hh (by omega)
  | query_bind u kP ih =>
    rcases u with k | g
    · rw [UC.machine_runFrom_sample (G κ) k kP sG, Machine.closeProgram_bind,
        Machine.closeProgram_sample, bind_assoc]
      exact runGNode_sample.trans
        (bind_congr fun a => ih a ((OracleComp.IsCostBounded.liftBind_iff.mp hsub).2 a) ho hh hf)
    · obtain ⟨b', rfl, hk⟩ := ext_query_bind_succ hsub
      rw [machine_runFrom_query_bind (G κ) g kP sG, Machine.closeProgram_bind, bind_assoc]
      exact runGNode_of_adv rfl (hWait g kP) (ucGSysState_updP ..) <|
        runGSetupHop .proto g (by omega) ho hh rfl fun y =>
          runG_enter_node (by omega) ho hh rfl (hRes g kP y.1) <|
            ih y.1 (hk y.1) ho hh (by omega)

private abbrev UCGAdvComp (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (κ : ℕ) :=
  ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ⊕ₒ GSpec)
    (AdvR × (A κ C).State)

private abbrev gAdvPull (sub : UCGAdvComp A C κ) (sP : (π κ C).State) (sG : (G κ).State) :=
  (G κ).runFrom ((UC.shareRight (UC.routeCorrupt C (π κ C))).runFrom (UC.liftNetWithG sub) sP) sG

private theorem runGAdvPull_sample (k : ℕ) (kA : Fin (k + 1) → UCGAdvComp A C κ)
    (sP : (π κ C).State) (sG : (G κ).State) :
    gAdvPull (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) kA) sP sG =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => gAdvPull (kA a) sP sG := by
  let M := UC.shareRight (UC.routeCorrupt C (π κ C))
  have hL : UC.liftNetWithG (n := n) (In := In) (Out := Out)
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) kA) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) (fun a => UC.liftNetWithG (kA a)) := by
    simp only [UC.liftNetWithG, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query]
  change (G κ).runFrom (M.runFrom _ sP) sG = _
  rw [hL, UC.machine_runFrom_sample M k _ sP, Machine.runFrom_bind, Machine.runFrom_sample,
    bind_map_left]

private theorem runGAdvPull_query_net (rq : UC.RoutedNetQ n In NetQ)
    (kA : UC.RoutedNetR Out NetR → UCGAdvComp A C κ) (sP : (π κ C).State) (sG : (G κ).State) :
    gAdvPull (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl rq))) kA) sP sG =
      (G κ).runFrom (((UC.routeCorrupt C (π κ C)).handle (.inr rq)).run sP) sG >>=
        fun ((rr, sP'), sG') => gAdvPull (kA rr) sP' sG' := by
  let M := UC.shareRight (UC.routeCorrupt C (π κ C))
  have hL : UC.liftNetWithG (n := n) (In := In) (Out := Out)
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl rq))) kA) =
      ProbOracleComp.query (Sum.inl (Sum.inr rq)) >>= fun rr => UC.liftNetWithG (kA rr) := by
    simp only [UC.liftNetWithG, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query]
  have hM : M.runFrom (ProbOracleComp.query (Sum.inl (Sum.inr rq)) >>=
      fun rr => UC.liftNetWithG (kA rr)) sP =
      ((UC.routeCorrupt C (π κ C)).handle (.inr rq)).run sP >>=
        fun x => M.runFrom (UC.liftNetWithG (kA x.1)) x.2 :=
    (Machine.runFrom_bind M _ _ sP).trans
      (congrArg (· >>= _) (Machine.runFrom_query M (.inl (.inr rq)) sP))
  change (G κ).runFrom (M.runFrom _ sP) sG = _
  rw [hL, hM, Machine.runFrom_bind]

private theorem runGAdvPull_query_g (g : ιG) (kA : GSpec g → UCGAdvComp A C κ)
    (sP : (π κ C).State) (sG : (G κ).State) :
    gAdvPull (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr g))) kA) sP sG =
      ((G κ).handle g).run sG >>= fun (r, sG') => gAdvPull (kA r) sP sG' := by
  let M := UC.shareRight (UC.routeCorrupt C (π κ C))
  have hL : UC.liftNetWithG (n := n) (In := In) (Out := Out)
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr g))) kA) =
      ProbOracleComp.query (Sum.inr g) >>= fun r => UC.liftNetWithG (kA r) := by
    simp only [UC.liftNetWithG, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query]
  let k' : GSpec g × (π κ C).State → _ := fun x => M.runFrom (UC.liftNetWithG (kA x.1)) x.2
  have hM : M.runFrom (ProbOracleComp.query (Sum.inr g) >>= fun r => UC.liftNetWithG (kA r)) sP =
      ProbOracleComp.query g >>= fun r => M.runFrom (UC.liftNetWithG (kA r)) sP :=
    (Machine.runFrom_bind M _ _ sP).trans ((congrArg (· >>= _) (Machine.runFrom_query M (.inr g)
      sP)).trans ((congrArg (· >>= k') (StateT.run_lift (ProbOracleComp.query g) sP)).trans
      (by simp only [bind_assoc, pure_bind, k'])))
  change (G κ).runFrom (M.runFrom _ sP) sG = _
  rw [hL, hM, Machine.runFrom_bind, Machine.runFrom_query]

private abbrev gExecOut (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) : ProbComp (Option Bool) :=
  (some ∘ Prod.fst) <$> Machine.closeProgram
    ((UC.gExecMachine G π A κ C).runFrom prog ((sA, sP), sG))

private theorem runGAdvStep_eq {sub : UCGAdvComp A C κ}
    (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool)
    {q : AdvQ} {bA tP rem : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bA)
    (hP : ∀ qp s, ProbOracleComp.IsQueryBounded (((π κ C).handle qp).run s) tP)
    (hOuter : ∀ r f' ts' sE' sG' sP' sA', ts'.output = none → ts'.halted = ∅ → rem ≤ f' →
      runGEnv (Z := Z) f' ts' (ucGSysState sE' sG' (.idle sP') (.idle sA')) (cont r) =
        gExecOut G π A C κ (cont r) sA' sP' sG')
    {f : ℕ} {ts sG sP sA₀} (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bA * (tP + 1) + 1 + rem ≤ f) :
    runGNode (Z := Z) .adv f ts (ucGSysState (.waiting (.inl (.inr q)) cont) sG (.idle sP) sA₀)
        ucGAdvAction sub = Machine.closeProgram (gAdvPull sub sP sG) >>=
      fun (((r, sA'), sP'), sG') => gExecOut G π A C κ (cont r) sA' sP' sG' := by
  induction sub using OracleComp.induction generalizing bA f ts sG sP sA₀ with
  | pure res =>
    exact runGNode_of_adv rfl rfl (ucGSysState_updA ..) <| runG_enter_env (by omega) ho rfl rfl <|
      hOuter res.1 _ _ _ sG sP res.2 ho hh (by omega)
  | query_bind u kA ih =>
    rcases u with k | qA
    · rw [runGAdvPull_sample, Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc]
      exact runGNode_sample.trans
        (bind_congr fun a => ih a ((OracleComp.IsCostBounded.liftBind_iff.mp hsub).2 a) ho hh hf)
    · obtain ⟨b', rfl, hk⟩ := ext_query_bind_succ hsub
      have hf2 : 2 ≤ f := by nlinarith
      rcases qA with rq | g
      · rw [runGAdvPull_query_net, Machine.closeProgram_bind, bind_assoc]
        refine runGNode_of_adv (UC.advance_query _ _) rfl (ucGSysState_updA ..) <|
          runG_enter_node (by omega) ho hh rfl rfl ?_
        refine runGProtoStep_eq .netReply ucGProtoNetAction .waitingNet (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => dite_eq_left rfl) (f := f - 1)
          (ts := ts.stepNode (ucGWiring ..) .adv (.emit .netQuery rq))
          (rem := 1 + (2 * b' * (tP + 1) + 1 + rem))
          (UC.isCostBounded_routeCorrupt C hP (.inr rq) sP)
          (fun rr _ _ _ _ ho' hh' hf' => ?_) ho hh (Nat.le_sub_of_add_le (by nlinarith))
        exact runG_enter_node (by omega) ho' hh' rfl rfl (ih rr (hk rr) ho' hh' (by omega))
      · rw [runGAdvPull_query_g, Machine.closeProgram_bind, bind_assoc]
        exact runGNode_of_adv (UC.advance_query _ _) rfl (ucGSysState_updA ..) <|
          runGSetupHop .adv g (by omega) ho hh rfl fun y =>
            runG_enter_node (by omega) ho hh rfl (dite_eq_left rfl) <|
              ih y.1 (hk y.1) ho hh (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by nlinarith)))

private theorem gExecMachine_handle_party (p : Fin n × In)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    ((UC.gExecMachine G π A κ C).handle (.inl (.inl p))).run ((sA, sP), sG) =
      (fun ((o, sP'), sG') => (o, ((sA, sP'), sG'))) <$>
        (G κ).runFrom (((UC.routeCorrupt C (π κ C)).handle (.inl p)).run sP) sG := by
  let M := UC.shareRight (UC.routeCorrupt C (π κ C))
  have h1 : M.runFrom ((StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inl p)))).run sA) sP =
      Prod.map (fun a => (a, sA)) _root_.id <$> (M.handle (.inl (.inl p))).run sP := by
    rw [StateT.run_lift, bind_pure_comp]
    exact (Machine.runFrom_map M _ _ sP).trans (congrArg _ (Machine.runFrom_query M _ sP))
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$>
    M.runFrom ((StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inl p)))).run sA) sP) sG = _
  rw [h1, Functor.map_map, Machine.runFrom_map, Functor.map_map]
  rfl

private theorem gExecMachine_handle_adv (qA : AdvQ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    ((UC.gExecMachine G π A κ C).handle (.inl (.inr qA))).run ((sA, sP), sG) =
      (fun (((r, sA'), sP'), sG') => (r, ((sA', sP'), sG'))) <$>
        gAdvPull (((A κ C).handle qA).run sA) sP sG := by
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$>
    (UC.shareRight (UC.routeCorrupt C (π κ C))).runFrom
      (UC.liftNetWithG (((A κ C).handle qA).run sA)) sP) sG = _
  rw [Machine.runFrom_map, Functor.map_map]
  rfl

private theorem gExecMachine_close_setup (g : ιG) (sA : (A κ C).State) (sP : (π κ C).State)
    (sG : (G κ).State) {β : Type}
    (k : (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) (.inr g) ×
      (UC.gExecMachine G π A κ C).State → ProbComp β) :
    Machine.closeProgram (((UC.gExecMachine G π A κ C).handle (.inr g)).run ((sA, sP), sG)) >>= k =
      Machine.closeProgram (((G κ).handle g).run sG) >>= fun x => k (x.1, (sA, sP), x.2) := by
  let fn : GSpec g × (G κ).State → (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) (.inr g) ×
      (UC.gExecMachine G π A κ C).State := fun x => (x.1, (sA, sP), x.2)
  have h : ((UC.gExecMachine G π A κ C).handle (.inr g)).run ((sA, sP), sG) =
      fn <$> ((G κ).handle g).run sG := UC.gExecMachine_handle_setup G π A κ C g ((sA, sP), sG)
  exact (congrArg (· >>= k) ((congrArg Machine.closeProgram h).trans
    (Machine.closeProgram_map fn _))).trans (bind_map_left fn _ k)

private theorem runGEnvStep_eq
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool)
    {bZ tA tP : ℕ} (hprog : ProbOracleComp.IsQueryBounded prog bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hP : ∀ q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) tP)
    {f : ℕ} {ts sE sG sP sA} (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bZ * (max tP (tA * (tP + 1)) + 1) ≤ f) :
    runGEnv (Z := Z) f ts (ucGSysState sE sG (.idle sP) (.idle sA)) prog =
      gExecOut G π A C κ prog sA sP sG := by
  induction prog using OracleComp.induction generalizing bZ f ts sE sG sP sA with
  | pure b =>
    simp only [runGEnv, UC.advance_pure, map_pure, pure_bind, ucGEnvAction]
    rw [runFrom_of_output_isSome _ f (by simp)]
    rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · rw [runGEnv_sample, gExecOut, UC.machine_runFrom_sample (UC.gExecMachine G π A κ C) k cont
        ((sA, sP), sG), Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
      exact bind_congr fun a => ih a ((OracleComp.IsCostBounded.liftBind_iff.mp hprog).2 a) ho hh hf
    · obtain ⟨b', rfl, hk⟩ := ext_query_bind_succ hprog
      have hM := And.intro (le_max_left tP (tA * (tP + 1))) (le_max_right tP (tA * (tP + 1)))
      have hf2 : 2 ≤ f := by nlinarith
      rw [gExecOut, machine_runFrom_query_bind (UC.gExecMachine G π A κ C) q cont ((sA, sP), sG),
        Machine.closeProgram_bind, map_bind]
      rcases q with (p | qA) | g
      · rw [gExecMachine_handle_party p sA sP sG, Machine.closeProgram_map, bind_map_left]
        refine runGEnv_query (.emit .partyQuery p) (.waiting (.inl (.inl p)) cont) rfl <|
          runG_enter_node (by omega) ho hh rfl rfl ?_
        refine runGProtoStep_eq .partyReply ucGProtoPartyAction .waitingParty (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ _ => dite_eq_left rfl) (f := f - 1)
          (ts := ts.stepEnv (ucGWiring n In Out NetQ NetR AdvQ AdvR GSpec) (.emit .partyQuery p))
          (rem := 1 + 2 * b' * (max tP (tA * (tP + 1)) + 1))
          (UC.isCostBounded_routeCorrupt C hP (.inl p) sP)
          (fun o _ _ _ _ ho' hh' hf' => ?_) ho hh (Nat.le_sub_of_add_le (by nlinarith))
        exact runG_enter_env (by omega) ho' rfl rfl (ih o (hk o) ho' hh' (by omega))
      · rw [gExecMachine_handle_adv qA sA sP sG, Machine.closeProgram_map, bind_map_left]
        exact runGEnv_query (.emit .advQuery qA) (.waiting (.inl (.inr qA)) cont) rfl <|
          runG_enter_node (by omega) ho hh rfl rfl <| runGAdvStep_eq cont (hA qA sA) hP
            (fun r _ _ _ _ _ _ ho' hh' hf' => ih r (hk r) ho' hh' hf') ho hh
            (Nat.le_sub_of_add_le (by nlinarith))
      · rw [gExecMachine_close_setup g sA sP sG]
        exact runGEnv_query (.emit .globalQuery g) (.waiting (.inr g) cont) rfl <|
          runGSetupHop .env g (by omega) ho hh rfl fun y =>
            runG_enter_env (by omega) ho rfl (dite_eq_left rfl) <|
              ih y.1 (hk y.1) ho hh (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by nlinarith)))

end BridgeProof

section BridgePublic

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
  (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
  (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
  (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ)

private theorem eval_gExec_eq_bind (z : List Bool) :
    (UC.GlobalExec G π A C Z κ z).eval =
      (G κ).init.eval.bind fun sG => (π κ C).init.eval.bind fun sP =>
        (A κ C).init.eval.bind fun sA =>
          (Prod.fst <$> Machine.closeProgram
            ((UC.gExecMachine G π A κ C).runFrom (Z κ z) ((sA, sP), sG))).eval := by
  rw [UC.GlobalExec, Machine.eval_run_eq_bind_closeEval]
  dsimp only [UC.gExecMachine, Machine.comp, UC.gLiftAdversary, UC.shareRight, UC.routeCorrupt,
    Machine.closeEval]
  simp only [pmf_norm]

/-- Initialization distribution of `ucGTypedPushSystem G π A C Z κ`. -/
theorem eval_init_ucGTypedPushSystem :
    (initSystem (ucGTypedPushSystem G π A C Z κ)).eval =
      (G κ).init.eval.bind fun sG => (π κ C).init.eval.bind fun sP =>
        (A κ C).init.eval.map fun sA =>
          SystemState.mk (S := ucGTypedPushSystem G π A C Z κ) UCGEnvState.fresh
            (fun i => GPushRole.casesOn i sG (UCGProtoState.idle sP) (UCGAdvState.idle sA)) := by
  refine (eval_init_gExecSystem (ucGSetupComp G κ) (ucGProtoComp π κ C) (ucGAdvComp A κ C)
    (ucGEnvComp Z κ)).trans ?_
  simp only [ucGTypedPushSystem, ucGEnvComp, ucGSetupComp, ucGProtoComp, ucGAdvComp, pmf_norm,
    Function.comp_def]

/-- **Pull-to-push output equivalence for `TypedPush.run` vs. `UC.GlobalExec`**: once
`ucGPullBridgeFuel bZ tA tP ≤ fuel` (with no query bound required on `G`),
`run (ucGTypedPushSystem G π A C Z κ) z fuel` matches `(UC.GlobalExec G π A C Z κ z).eval.map some`.
-/
theorem eval_run_ucGTypedPushSystem (z : List Bool) {bZ tA tP fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hP : ∀ q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) tP)
    (hfuel : ucGPullBridgeFuel bZ tA tP ≤ fuel) :
    (run (ucGTypedPushSystem G π A C Z κ) z fuel).eval =
      (UC.GlobalExec G π A C Z κ z).eval.map some := by
  simp only [ucGPullBridgeFuel] at hfuel
  rw [eval_run, eval_init_ucGTypedPushSystem, eval_gExec_eq_bind]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun sG => congrArg _ (funext fun sP =>
    congrArg _ (funext fun sA => ?_)))
  have hstep : runGOut (Z := Z) fuel (SchedulerState.initial z)
      (ucGSysState .fresh sG (.idle sP) (.idle sA)) = gExecOut G π A C κ (Z κ z) sA sP sG :=
    runG_enter_env (by omega) rfl rfl rfl (runGEnvStep_eq (Z κ z) hZ hA hP rfl rfl (by omega))
  simpa only [runGOut, gExecOut, ProbComp.eval_map, PMF.map_comp, Function.comp_def] using
    congrArg ProbComp.eval hstep

/-- **Pull-to-push output equivalence for `TypedPush.exec` vs. `UC.GlobalExec`**. -/
theorem eval_exec_ucGTypedPushSystem (z : List Bool) {bZ tA tP fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hP : ∀ q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) tP)
    (hfuel : ucGPullBridgeFuel bZ tA tP ≤ fuel) :
    (exec (ucGTypedPushSystem G π A C Z κ) z fuel).eval = (UC.GlobalExec G π A C Z κ z).eval := by
  rw [eval_exec, eval_run_ucGTypedPushSystem G π A C Z κ z hZ hA hP hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Zero timeout mass of `ucGTypedPushSystem` once `ucGPullBridgeFuel bZ tA tP ≤ fuel`. -/
theorem eval_run_ucGTypedPushSystem_none_eq_zero (z : List Bool) {bZ tA tP fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hP : ∀ q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) tP)
    (hfuel : ucGPullBridgeFuel bZ tA tP ≤ fuel) :
    (run (ucGTypedPushSystem G π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucGTypedPushSystem G π A C Z κ z hZ hA hP hfuel, PMF.map_apply]
  simp

end BridgePublic

/-! ### Lifting `UC.GEmulatesWithin` -/

/-- Lift concrete call-bounded `UC.GEmulatesWithin` into embedded `ucGTypedPushSystem` runs
(embedded pull-model wrappers only; arbitrary native push components are out of scope). -/
theorem typedPush_of_gEmulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
    {G : UC.GlobalSetup GSpec}
    {π : UC.GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : UC.GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {tπ tφ : ℕ → ℕ}
    (h : UC.GEmulatesWithin G π φ g ε)
    (hπ : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) (tπ κ))
    (hφ : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((φ κ C).handle q).run s) (tφ κ))
    (A : UC.GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : UC.GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec)
          {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (tπ κ) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (tφ κ) ≤ fuel₂ →
          Game.advantage (exec (ucGTypedPushSystem G π A C Z κ) z fuel₁).eval
            (exec (ucGTypedPushSystem G φ S C Z κ) z fuel₂).eval ≤ ε pA pZ κ := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z _ _ hf₁ hf₂ => ?_⟩
  rw [eval_exec_ucGTypedPushSystem G π A C Z κ z (ext_of_total (hZ κ z))
      (fun q s => ext_of_total ((hA κ C).2 q s)) (hπ κ C) hf₁,
    eval_exec_ucGTypedPushSystem G φ S C Z κ z (ext_of_total (hZ κ z))
      (fun q s => ext_of_total ((hS κ C).2 q s)) (hφ κ C) hf₂]
  exact hadv C Z pZ hZ κ z

/-! ### Non-programmability separations against arbitrary native `PushComponent` simulators -/

private abbrev CoinAdvQ := UC.RoutedNetQ 1 Unit Unit
private abbrev CoinAdvR := UC.RoutedNetR Bool Unit
private abbrev CoinGOut := Sigma (UC.netSpec Unit Bool)

private theorem eval_unifFin_one (i : Fin 2) : (ProbComp.unifFin 1).eval i = (1 / 2 : ℝ≥0∞) := by
  simp [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, one_div]

private theorem quarter_add_quarter :
    (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2 := by
  rw [show (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2) = (1 / 2 + 1 / 2) * (1 / 2) by ring,
    ENNReal.add_halves, one_mul]

private theorem runFrom_out_env {Node : Type} [DecidableEq Node] {eSig : PortSig}
    {nSig : Node → PortSig} {S : TypedSystem eSig nSig} {f : ℕ} {ts st d out e'} {v : Option Bool}
    (ho : ts.output = none) (ht : ts.token = .env d) (hh : S.env.handle d st.env = pure (out, e'))
    (hk : (runFrom S f (ts.stepEnv S.wiring out) { st with env := e' }).eval.map
      (fun x => x.1.output) = PMF.pure v) :
    (runFrom S (f + 1) ts st).eval.map (fun x => x.1.output) = PMF.pure v := by
  rwa [runFrom_succ_env_of_pure S f ho ht hh]

private theorem runFrom_out_node {Node : Type} [DecidableEq Node] {eSig : PortSig}
    {nSig : Node → PortSig} {S : TypedSystem eSig nSig} {f : ℕ} {ts st i inp out s'}
    {v : Option Bool} (ho : ts.output = none) (ht : ts.token = .node i inp) (hnh : ts.halted = ∅)
    (hh : (S.comp i).handle inp (st.node i) = pure (out, s'))
    (hk : (runFrom S f (ts.stepNode S.wiring i out) (st.updateNode i s')).eval.map
      (fun x => x.1.output) = PMF.pure v) :
    (runFrom S (f + 1) ts st).eval.map (fun x => x.1.output) = PMF.pure v := by
  rwa [runFrom_succ_node_of_pure S f ho ht (by simp [hnh]) hh]

private theorem runFrom_out_done {Node : Type} [DecidableEq Node] {eSig : PortSig}
    {nSig : Node → PortSig} {S : TypedSystem eSig nSig} {f : ℕ} {ts st} {b : Bool}
    (ho : ts.output = some b) :
    (runFrom S f ts st).eval.map (fun x => x.1.output) = PMF.pure (some b) := by
  rw [runFrom_of_output_isSome S f (by simp [ho]), ProbComp.eval_pure, PMF.pure_map, ho]

private theorem eval_exec_gExec_eq_pure {PIn POut AIn AOut NIn NOut GIn GOut : Type}
    {G : PushComponent (gPushSetupSig GIn GOut)}
    {P : PushComponent (gPushProtoSig PIn POut NIn NOut GIn GOut)}
    {A : PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut)}
    {Z : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut)}
    {sE sP z fuel b} (hZ : Z.init = pure sE) (hP : P.init = pure sP)
    (h : ∀ sG ∈ G.init.eval.support, ∀ sA, (runFrom (gExecSystem G P A Z) fuel
      (SchedulerState.initial z) ⟨sE, fun i => GPushRole.casesOn i sG sP sA⟩).eval.map
      (fun x => x.1.output) = PMF.pure (some b)) :
    (exec (gExecSystem G P A Z) z fuel).eval = PMF.pure b := by
  have hr : (run (gExecSystem G P A Z) z fuel).eval = PMF.pure (some b) := by
    rw [eval_run, eval_init_gExecSystem, hZ, hP]
    simp only [pmf_norm, Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some b)) fun sG hG => ?_).trans
      (PMF.bind_const _ _)
    exact (congrArg _ (funext fun sA => h sG hG sA)).trans (PMF.bind_const _ _)
  rw [eval_exec, hr, PMF.pure_map]
  rfl

/-- Private state of `activeCoinDistinguisherEnv`. -/
inductive ActiveCoinState : Type where
  | start | waitAdv | waitParty | waitGlobal (pOut : Option Bool) | done
  deriving DecidableEq, Repr

/-- Deterministic environment that **first activates** the adversary/simulator (allowing it to query
`UC.indepCoinFunc`'s backdoor and `UC.coinSetup`, yield, halt, or loop), then queries party `0`,
and finally queries `UC.coinSetup` directly to test whether party `0`'s bit matches. -/
@[expose] def activeCoinDistinguisherEnv :
    EnvComponent (ucGEnvSig 1 Unit Bool (UC.RoutedNetQ 1 Unit Unit) (UC.RoutedNetR Bool Unit)
      (UC.netSpec Unit Bool)) :=
  EnvComponent.ofPure ActiveCoinState .start fun
    | .start _, .start => (.emit .advQuery (.inr ()), .waitAdv)
    | .deliver ⟨.advReply, _⟩, .waitAdv
    | .resume, .waitAdv => (.emit .partyQuery (0, ()), .waitParty)
    | .deliver ⟨.partyReply, o⟩, .waitParty => (.emit .globalQuery (), .waitGlobal o)
    | .deliver ⟨.globalReply, ⟨(), b⟩⟩, .waitGlobal o => (.decide (decide (o = some b)), .done)
    | _, _ => (.decide false, .done)

/-- `activeCoinDistinguisherEnv` makes zero sampling calls. -/
theorem isBounded_activeCoinDistinguisherEnv : activeCoinDistinguisherEnv.IsBounded 0 :=
  EnvComponent.isBounded_ofPure _ _ _

/-- `activeCoinDistinguisherEnv` emits at most `3` messages per run. -/
theorem emitBounded_activeCoinDistinguisherEnv : activeCoinDistinguisherEnv.EmitBounded 3 := by
  dsimp only [EnvComponent.EmitBounded, activeCoinDistinguisherEnv, EnvComponent.ofPure]
  let Inv : ℕ → ActiveCoinState → Prop
    | k, .start => k = 3 | k, .waitAdv => k = 2 | k, .waitParty => k = 1
    | k, .waitGlobal _ => k = 0 | _, .done => True
  refine ⟨Inv, fun _ h => ?_, fun {k s d out s'} hI hmem => ?_⟩
  · supp_cases h
    rfl
  · rcases d with _ | ⟨_ | _ | _, m⟩ | _ <;> cases s <;> (try rcases m with ⟨⟨⟩, _⟩) <;>
      supp_cases hmem <;> dsimp only [Inv] at hI ⊢ <;> omega

private abbrev CoinSim :=
  PushComponent (ucGAdvSig 1 Unit Bool Unit Bool CoinAdvQ CoinAdvR (UC.netSpec Unit Bool))

private noncomputable abbrev activeIdealSys (κ : ℕ) (S : CoinSim) :=
  gExecSystem (ucGSetupComp UC.coinSetup κ)
    (ucGProtoComp UC.indepCoinFunc.toGlobalProtocol κ ∅) S activeCoinDistinguisherEnv

private structure ActiveCoinInv (κ : ℕ) (S) (c r : Bool) (x : SysCfg (activeIdealSys κ S)) :
    Prop where
  setup_eq : x.2.node .setup = c
  proto_eq : x.2.node .proto = UCGProtoState.idle r
  party_tok : ∀ o, x.1.token = .env (.deliver ⟨.partyReply, o⟩) → o = some r
  global_tok : ∀ gr, x.1.token = .env (.deliver ⟨.globalReply, gr⟩) → gr = ⟨(), c⟩
  env_saved : ∀ o, x.2.env = ActiveCoinState.waitGlobal o → o = some r
  out_ok : x.1.output = some true → r = c

private theorem activeCoin_env_spec (c r : Bool) (d) (e : ActiveCoinState) {out e'}
    (hpt : ∀ o, d = .deliver ⟨.partyReply, o⟩ → o = some r)
    (hgt : ∀ gr, d = .deliver ⟨.globalReply, gr⟩ → gr = ⟨(), c⟩)
    (hsv : ∀ o, e = .waitGlobal o → o = some r)
    (hh : (out, e') ∈ (activeCoinDistinguisherEnv.handle d e).eval.support) :
    (∀ o, e' = .waitGlobal o → o = some r) ∧ (out = .decide true → r = c) := by
  dsimp only [activeCoinDistinguisherEnv, EnvComponent.ofPure] at hh
  have heq := (PMF.mem_support_pure_iff _ _).mp hh
  rcases d with _ | ⟨p, m⟩ | _ <;> cases e <;> (try cases p)
  case deliver.waitParty.partyReply =>
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨fun _ h => ActiveCoinState.waitGlobal.inj h ▸ hpt _ rfl, (fun h => nomatch h)⟩
  case deliver.waitGlobal.globalReply o =>
    rcases m with ⟨⟨⟩, b⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hb : b = c := by simpa using hgt ⟨(), b⟩ rfl
    exact ⟨(fun _ h => nomatch h), fun h => by simpa [hsv o rfl, hb] using EnvOutcome.decide.inj h⟩
  all_goals
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩

private theorem activeCoin_proto_spec (κ : ℕ) (r : Bool) (inp) {out s'}
    (hh : (out, s') ∈ ((ucGProtoComp (UC.indepCoinFunc.toGlobalProtocol
      (GSpec := UC.netSpec Unit Bool)) κ ∅).handle inp (.idle r)).eval.support) :
    s' = .idle r ∧ (∀ o, out = .emit .partyReply o → o = some r) := by
  have hPure : ∀ v, (out, s') ∈ (PMF.pure v).support → (out, s') = v :=
    fun _ => (PMF.mem_support_pure_iff _ _).mp
  rcases inp with ⟨_ | _ | _, m⟩
  · rcases m with ⟨_, ⟨⟩⟩
    rcases Prod.mk.inj (hPure (.emit .partyReply (some r), .idle r) hh) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ h => by simpa using h.symm⟩
  · rcases m with ⟨_, ⟨⟩⟩ | ⟨⟩
    · rcases Prod.mk.inj (hPure (.emit .netReply (.inl none), .idle r) hh) with ⟨rfl, rfl⟩
      exact ⟨rfl, (fun _ h => nomatch h)⟩
    · rcases Prod.mk.inj (hPure (.emit .netReply (.inr r), .idle r) hh) with ⟨rfl, rfl⟩
      exact ⟨rfl, (fun _ h => nomatch h)⟩
  · rcases Prod.mk.inj (hPure (.yield, .idle r) hh) with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ h => nomatch h)⟩

private theorem activeCoinInv_step (κ : ℕ) (S) (c r : Bool) {x y}
    (hx : ActiveCoinInv κ S c r x)
    (hy : y ∈ (step (activeIdealSys κ S) x.1 x.2).eval.support) : ActiveCoinInv κ S c r y := by
  rcases x with ⟨ts, st⟩
  unfold step at hy
  cases ho : ts.output with
  | some _ =>
    exact (PMF.mem_support_pure_iff _ _).mp (by simpa only [ho, ProbComp.eval_pure] using hy) ▸ hx
  | none =>
    cases ht : ts.token with
    | env d =>
      simp only [ho, ht] at hy
      supp_cases hy with ⟨⟨out, e'⟩, hh, rfl⟩
      obtain ⟨hsv, hdec⟩ := activeCoin_env_spec c r d st.env
        (fun o h => hx.party_tok o (h ▸ ht)) (fun gr h => hx.global_tok gr (h ▸ ht)) hx.env_saved hh
      rcases out with ⟨p, _⟩ | b
      · exact ⟨hx.setup_eq, hx.proto_eq, (fun _ h => by cases p <;> cases h),
          (fun _ h => by cases p <;> cases h), hsv, (fun h => by simp [ho] at h)⟩
      · exact ⟨hx.setup_eq, hx.proto_eq, hx.party_tok, hx.global_tok, hsv,
          (fun h => hdec (by simpa using h))⟩
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · simp only [ho, ht, hhal, ↓reduceIte, ProbComp.eval_pure] at hy
        exact (PMF.mem_support_pure_iff _ _).mp hy ▸
          ⟨hx.setup_eq, hx.proto_eq, (fun _ h => nomatch h), (fun _ h => nomatch h),
            hx.env_saved, (fun h => nomatch h)⟩
      · simp only [ho, ht, hhal, ↓reduceIte] at hy
        supp_cases hy with ⟨⟨out, s'⟩, hh, rfl⟩
        cases i with
        | setup =>
          rcases inp with ⟨cl, ⟨⟩⟩
          rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (hx.setup_eq ▸ hh)) with ⟨rfl, rfl⟩
          refine ⟨rfl, hx.proto_eq, (fun _ h => by cases cl <;> cases h), fun _ h => ?_,
            hx.env_saved, (fun h => by simp [ho] at h)⟩
          cases cl <;> cases h
          rfl
        | proto =>
          obtain ⟨hs', hpo⟩ := activeCoin_proto_spec κ r inp (hx.proto_eq ▸ hh)
          refine ⟨hx.setup_eq, hs', fun o h => ?_,
            (fun _ h => by rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> cases h),
            hx.env_saved, (fun h => by cases out <;> simp [ho] at h)⟩
          rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> cases h
          exact hpo _ rfl
        | adv =>
          exact ⟨hx.setup_eq, hx.proto_eq,
            (fun _ h => by rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> cases h),
            (fun _ h => by rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> cases h),
            hx.env_saved, (fun h => by cases out <;> simp [ho] at h)⟩

private theorem activeCoin_real_true (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : 11 ≤ fuel) :
    (exec (gExecSystem (ucGSetupComp UC.coinSetup κ) (ucGProtoComp UC.coinReaderProto κ ∅)
      (gDummyAdvComp CoinAdvQ CoinAdvR Unit CoinGOut)
      activeCoinDistinguisherEnv) z fuel).eval = PMF.pure true := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 11 := ⟨fuel - 11, by omega⟩
  refine eval_exec_gExec_eq_pure rfl rfl fun c _ ⟨⟩ => ?_
  exact runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
    runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
    runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
    runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl (dite_eq_left rfl) <|
    runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
    runFrom_out_env rfl rfl rfl <| runFrom_out_done (by cases c <;> rfl)

/-- **Active-simulator non-programmability separation (`≥ 1 / 2`)**: even when
`activeCoinDistinguisherEnv` activates an arbitrary native `PushComponent` simulator `S` *first*
(so `S` may query `UC.indepCoinFunc`'s backdoor to learn `r`, query `UC.coinSetup` arbitrarily many
times, yield, halt, or loop forever), `S` cannot reprogram `UC.coinSetup` or spoof `Z`'s direct
`Z → G` reply: for every `fuel₁ ≥ 11` and **every** `fuel₂ : ℕ`, distinguishing advantage is at
least `1 / 2`. -/
theorem half_le_advantage_gExecSystem_coinSetup_active (κ : ℕ) (z : List Bool)
    {fuel₁ : ℕ} (hf₁ : 11 ≤ fuel₁) (fuel₂ : ℕ)
    (S : PushComponent (ucGAdvSig 1 Unit Bool Unit Bool
      (UC.RoutedNetQ 1 Unit Unit) (UC.RoutedNetR Bool Unit) (UC.netSpec Unit Bool))) :
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (exec (gExecSystem (ucGSetupComp UC.coinSetup κ) (ucGProtoComp UC.coinReaderProto κ ∅)
        (gDummyAdvComp (UC.RoutedNetQ 1 Unit Unit) (UC.RoutedNetR Bool Unit) Unit
          (Sigma (UC.netSpec Unit Bool))) activeCoinDistinguisherEnv) z fuel₁).eval
      (exec (gExecSystem (ucGSetupComp UC.coinSetup κ)
        (ucGProtoComp UC.indepCoinFunc.toGlobalProtocol κ ∅) S
        activeCoinDistinguisherEnv) z fuel₂).eval := by
  rw [activeCoin_real_true κ z hf₁, Game.advantage_pure_true_left, Game.failProbability]
  have hFalse : ∀ (c r : Bool) (sS : S.State), r ≠ c →
      ((runFrom (activeIdealSys κ S) fuel₂ (SchedulerState.initial z)
        ⟨.start, fun i => GPushRole.casesOn i c (.idle r) sS⟩).eval.map
        fun x => x.1.output.getD false) false = 1 := fun c r sS hne => by
    have hEq : ((runFrom (activeIdealSys κ S) fuel₂ (SchedulerState.initial z)
        ⟨.start, fun i => GPushRole.casesOn i c (.idle r) sS⟩).eval.map
        fun x => x.1.output.getD false) = PMF.pure false := by
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      have hI := ProbComp.iterate_invariant fuel₂ (fun x => step (activeIdealSys κ S) x.1 x.2)
        (SchedulerState.initial z, ⟨.start, fun i => GPushRole.casesOn i c (.idle r) sS⟩)
        (fun _ x => ActiveCoinInv κ S c r x)
        ⟨rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
          (fun h => nomatch h)⟩ (fun _ _ _ h _ hy => activeCoinInv_step κ S c r h hy) x hx
      cases ho : x.1.output with
      | none => simp [ho]
      | some v => cases v with | false => simp [ho] | true => exact absurd (hI.out_ok ho) hne
    simp [hEq]
  have hinit : (initSystem (activeIdealSys κ S)).eval =
      (ProbComp.unifFin 1).eval.bind fun rG => (ProbComp.unifFin 1).eval.bind fun rP =>
        S.init.eval.map fun sS => SystemState.mk (S := activeIdealSys κ S) .start
          (fun i => GPushRole.casesOn i (decide (rG.val = 1))
            (.idle (decide (rP.val = 1))) sS) := by
    rw [eval_init_gExecSystem]
    simp only [activeIdealSys, activeCoinDistinguisherEnv, EnvComponent.ofPure, ucGSetupComp,
      ucGProtoComp, UC.coinSetup, UC.IdealFunctionality.toGlobalProtocol, UC.indepCoinFunc,
      pmf_norm, Function.comp_def]
  have hge : (1 / 2 : ℝ≥0∞) ≤ (exec (activeIdealSys κ S) z fuel₂).eval false := by
    rw [eval_exec, eval_run, hinit]
    simp only [pmf_norm, Function.comp_def]
    simp only [PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      eval_unifFin_one, Fin.val_zero, Fin.val_succ, Nat.zero_add, zero_ne_one, decide_false,
      decide_true, hFalse false true _ (by decide), hFalse true false _ (by decide), mul_one,
      PMF.tsum_coe]
    exact quarter_add_quarter.symm.le.trans
      (add_le_add (mul_le_mul_of_nonneg_left le_add_self (zero_le))
        (mul_le_mul_of_nonneg_left le_self_add (zero_le)))
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  exact (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2).le.trans hge

/-! ### Closed non-vacuity, sharpness, and separation witnesses -/

private theorem cascadeBounded_ofPure_zero {sig : PortSig} {σ : Type} (s₀ : σ)
    (f : PortInput sig → σ → PushOutcome sig × σ) (spec : CascadeSpec sig)
    (h : ∀ inp s q m, spec.isReplyIn inp.1 = true → (f inp s).1 = .emit q m →
      spec.isCallOut q = false) :
    (PushComponent.ofPure σ s₀ f).CascadeBounded spec 0 := by
  dsimp only [PushComponent.CascadeBounded, PushComponent.ofPure]
  refine ⟨fun _ _ => True, fun _ _ => trivial, fun {_ s inp out _} _ hm => ?_⟩
  have heq := (PMF.mem_support_pure_iff _ _).mp hm
  cases hr : spec.isReplyIn inp.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rcases out with ⟨q, m⟩ | _ | _
  · simp [h inp s q m hr (congrArg Prod.fst heq).symm]
  all_goals trivial

-- Witness 1: zero-loss `UC.GlobalExec` bridge and exact fuel sharpness at `(1, 1, 1)` (7 vs. 6).
private example :
    let G : UC.GlobalSetup (UC.netSpec Unit Bool) := fun _ => ⟨Unit, pure (), fun _ => pure true⟩
    let π : UC.GlobalProtocol 1 Unit Bool Unit Bool (UC.netSpec Unit Bool) := fun _ _ =>
      ⟨Unit, pure (), fun | .inl _ => pure none | .inr _ => StateT.lift (ProbOracleComp.query ())⟩
    let A := UC.gDummyAdversary 1 CoinAdvQ (UC.RoutedNetR Bool Bool) (UC.netSpec Unit Bool)
    let Z : UC.GlobalEnvironment 1 Unit Bool (UC.RoutedNetQ 1 Unit Unit)
        (UC.RoutedNetR Bool Bool) (UC.netSpec Unit Bool) := fun _ _ =>
      (fun r : UC.RoutedNetR Bool Bool => match r with | .inr b => b | .inl _ => false) <$>
        ProbOracleComp.query (spec := UC.execSpec 1 Unit Bool _ _ ⊕ₒ UC.netSpec Unit Bool)
          (.inl (.inr (.inr ())))
    ucGPullBridgeFuel 1 1 1 = 7 ∧
      (run (ucGTypedPushSystem G π A ∅ Z 0) [] 7).eval =
        (UC.GlobalExec G π A ∅ Z 0 []).eval.map some ∧
      (UC.GlobalExec G π A ∅ Z 0 []).eval = PMF.pure true ∧
      (run (ucGTypedPushSystem G π A ∅ Z 0) [] 6).eval = PMF.pure none := by
  intro G π A Z
  refine ⟨rfl, eval_run_ucGTypedPushSystem G π A ∅ Z 0 [] (bZ := 1) (tA := 1) (tP := 1)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ext_of_total (.query _)))
    (fun q s => ext_of_total (by simpa only [Polynomial.eval_one] using
      (UC.gDummyAdversary_polyBounded 1 _ _ (UC.netSpec Unit Bool) 0 ∅).2 q s))
    (fun | .inl _, _ => .pure _ 1
         | .inr _, _ => ext_of_total (ProbOracleComp.isQueryBounded_run_lift_query _ _))
    le_rfl, ?_, ?_⟩
  · uc_norm [G, π, A, Z, UC.GlobalExec, UC.gExecMachine, Machine.comp, UC.gLiftAdversary,
      UC.shareRight, UC.liftNetWithG, UC.gDummyAdversary, UC.routeCorrupt, UC.routeNet,
      StateT.run, StateT.lift, bind_pure_comp]
  · have h0 : (initSystem (ucGTypedPushSystem G π A ∅ Z 0)).eval = PMF.pure
        (ucGSysState .fresh () (.idle ()) (.idle ())) := (eval_init_ucGTypedPushSystem G π A ∅ Z 0
      ).trans <| (PMF.pure_bind _ _).trans <| (PMF.pure_bind _ _).trans (PMF.pure_map _ _)
    rw [eval_run, h0, PMF.pure_bind]
    exact runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl (dite_eq_left rfl) <| runFrom_out_node rfl rfl rfl rfl <|
      (congrArg (PMF.map _) (by rw [runFrom_zero, ProbComp.eval_pure])).trans (PMF.pure_map _ _)

-- Witness 2: local-vs-global contrast (`0` with local CRS vs. `≥ 1 / 2` active with global `G`).
private example :
    (∃ (S : UC.ExecAdversary 1 Unit Bool Unit Bool
        (UC.RoutedNetQ 1 Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit))
        (UC.RoutedNetR Bool (Unit ⊕ UC.RoutedNetR Bool Bool))) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ ∀ (Z : UC.Environment 1 Unit Bool _ _) (pZ : Polynomial ℕ),
        Z.PolyBounded pZ → ∀ κ z fuel, 2 * pZ.eval κ * (max 1 (pS.eval κ) + 1) + 1 ≤ fuel →
        Game.advantage
          (exec (ucTypedPushSystem UC.localCoinProto (UC.dummyAdversary 1 _ _) ∅ Z κ) z fuel).eval
          (exec (ucTypedPushSystem UC.indepCoinFunc.toProtocol S ∅ Z κ) z fuel).eval = 0) ∧
    (∀ (S : CoinSim) (fuel₂ : ℕ), (1 / 2 : ℝ≥0) ≤ Game.advantage
      (exec (gExecSystem (ucGSetupComp UC.coinSetup 0) (ucGProtoComp UC.coinReaderProto 0 ∅)
        (gDummyAdvComp _ _ _ _) activeCoinDistinguisherEnv) [] 11).eval
      (exec (gExecSystem (ucGSetupComp UC.coinSetup 0)
        (ucGProtoComp UC.indepCoinFunc.toGlobalProtocol 0 ∅) S
        activeCoinDistinguisherEnv) [] fuel₂).eval) := by
  obtain ⟨S, pS, hS, _, hadv⟩ := typedPush_of_emulatesWithin
    UC.localCoinProto_realizesWithin_indepCoinFunc (UC.dummyAdversary 1 _ _)
    (UC.dummyAdversary_polyBounded 1 _ _)
  exact ⟨⟨S, pS, hS, fun Z _ hZ κ z _ hf =>
      le_antisymm (hadv ∅ Z hZ κ z (by simpa only [Polynomial.eval_one] using hf)) zero_le⟩,
    fun S' f₂ => half_le_advantage_gExecSystem_coinSetup_active 0 [] le_rfl f₂ S'⟩

-- Witness 3: stateful direct `Z → G` 1-bit latch separation (advantage `1`) vs. every native `S`.
private example (S : PushComponent (gPushAdvSig Unit Unit Unit Unit Unit Bool)) :
    let G : PushComponent (gPushSetupSig Unit Bool) := PushComponent.ofPure Bool false fun
      | ⟨.proto, ()⟩, _ => (.emit .proto true, true) | ⟨c, ()⟩, b => (.emit c b, b)
    let P : PushComponent (gPushProtoSig Unit Unit Unit Unit Unit Bool) :=
      PushComponent.stateless fun
        | ⟨.partyQuery, ()⟩ => .emit .globalQuery () | ⟨.globalReply, _⟩ => .emit .partyReply ()
        | ⟨.netQuery, ()⟩ => .emit .netReply ()
    let F : PushComponent (gPushProtoSig Unit Unit Unit Unit Unit Bool) :=
      PushComponent.stateless fun | ⟨.partyQuery, ()⟩ => .emit .partyReply () | _ => .yield
    let Z : EnvComponent (gPushEnvSig Unit Unit Unit Unit Unit Bool) :=
      EnvComponent.stateless fun
        | .start _ => .emit .partyQuery () | .deliver ⟨.partyReply, ()⟩ => .emit .globalQuery ()
        | .deliver ⟨.globalReply, b⟩ => .decide b | _ => .decide false
    Game.advantage (exec (gExecSystem G P (gDummyAdvComp _ _ _ _) Z) [] 7).eval
      (exec (gExecSystem G F S Z) [] 5).eval = 1 := by
  intro G P F Z
  have h1 : (exec (gExecSystem G P (gDummyAdvComp _ _ _ _) Z) [] 7).eval = PMF.pure true :=
    eval_exec_gExec_eq_pure rfl rfl fun sG hG ⟨⟩ => by
      rcases (PMF.mem_support_pure_iff _ _).mp hG with rfl
      exact runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
        runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
        runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
        runFrom_out_env rfl rfl rfl <| runFrom_out_done rfl
  have h2 : (exec (gExecSystem G F S Z) [] 5).eval = PMF.pure false :=
    eval_exec_gExec_eq_pure rfl rfl fun sG hG _ => by
      rcases (PMF.mem_support_pure_iff _ _).mp hG with rfl
      exact runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
        runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
        runFrom_out_env rfl rfl rfl <| runFrom_out_done rfl
  rw [h1, h2, Game.advantage_pure_true_left, Game.failProbability]
  simp

private theorem gExecGame_stateless_eq_ofPure {PIn POut AIn AOut NIn NOut GIn GOut σ : Type}
    (G : PushComponent (gPushSetupSig GIn GOut))
    (A : PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut))
    (pf : PortInput (gPushProtoSig PIn POut NIn NOut GIn GOut) →
      PushOutcome (gPushProtoSig PIn POut NIn NOut GIn GOut)) (s₀ : σ) (u : σ → σ) :
    Game.IndistinguishableWithin (gExecGame G (.stateless pf) A)
      (gExecGame G (.ofPure σ s₀ fun inp s => (pf inp, u s)) A)
      (fun _ t' ea => ea.1.IsBounded t') (fun _ _ => 0) := fun n _ ⟨Z', aux⟩ _ => by
  let sim : StateSim (gExecSystem G (.ofPure σ s₀ fun inp s => (pf inp, u s)) A Z')
      (gExecSystem G (.stateless pf) A Z') :=
    ⟨rfl, id, (fun | .proto => fun _ => () | .setup | .adv => id), (PMF.map_id _).symm,
      (fun _ _ => (PMF.map_id _).symm),
      (fun | .proto => by simp [gExecSystem, PushComponent.stateless, PushComponent.ofPure,
              PMF.pure_map]
           | .setup | .adv => (PMF.map_id _).symm),
      (fun | .proto, _, _ => by simp [gExecSystem, PushComponent.stateless, PushComponent.ofPure,
              PMF.pure_map]
           | .setup, _, _ | .adv, _, _ => (PMF.map_id _).symm)⟩
  change Game.advantage (exec (gExecSystem G (.stateless pf) A Z') aux n).eval
    (exec (gExecSystem G (.ofPure σ s₀ fun inp s => (pf inp, u s)) A Z') aux n).eval ≤ 0
  rw [eval_exec_eq_of_stateSim sim, Game.advantage_self]

-- Witness 4: zero-loss reactive single-slot composition over a live toggling setup `G`.
private example :
    let G : PushComponent (gPushSetupSig Unit CoinGOut) :=
      .ofPure Bool false fun ⟨c, ()⟩ b => (.emit c ⟨(), !b⟩, !b)
    let pf : PortInput (gPushProtoSig Unit Bool Unit Unit Unit CoinGOut) →
        PushOutcome (gPushProtoSig Unit Bool Unit Unit Unit CoinGOut)
      | ⟨.partyQuery, ()⟩ => .emit .globalQuery () | ⟨.globalReply, ⟨(), b⟩⟩ => .emit .partyReply b
      | ⟨.netQuery, ()⟩ => .emit .netReply ()
    let D := gDummyAdvComp Unit Unit Unit CoinGOut
    let P₂ := PushComponent.ofPure Bool false fun i s => (pf i, !s)
    let ρ : PushComponent (gPushHybridSig (Fin 1 × Unit) (Option Bool) Unit Unit Unit Bool Unit
        CoinGOut) := .stateless fun
      | ⟨.partyQuery, _⟩ => .emit .subQuery ()
      | ⟨.subReply, b⟩ => .emit .partyReply (some b) | _ => .yield
    let A : PushComponent (gPushHybridAdvSig CoinAdvQ CoinAdvR Unit Unit Unit Unit Unit CoinGOut) :=
      .stateless fun _ => .yield
    let ctx := gSlotCtx ρ A activeCoinDistinguisherEnv
    ∀ f, reactiveGlobalFuel 3 (gSlotBurstFuel 0 0 0 0) ≤ f →
      Game.advantage (typedPushGame (plugSystem ctx (gSharedSub G (.stateless pf) D)) [] f)
        (typedPushGame (plugSystem ctx (gSharedSub G P₂ D)) [] f) = 0 := by
  intro G pf D P₂ ρ A ctx f hf
  have hP (σ : Type) s₀ (u : σ → σ) : (PushComponent.ofPure σ s₀ fun i s => (pf i, u s)
      ).CascadeBounded (gPushProtoCascadeSpec ..) 0 := cascadeBounded_ofPure_zero _ _ _ fun
    | ⟨.globalReply, ⟨(), _⟩⟩, _, _, _, _, h => (PushOutcome.emit.inj h).1 ▸ rfl
    | ⟨.partyQuery, _⟩, _, _, _, hr, _ | ⟨.netQuery, _⟩, _, _, _, hr, _ => nomatch hr
  refine le_antisymm ?_ zero_le
  exact advantage_gSlot_le_of_reactive (P₁ := .stateless pf) (A₁ := D) (P₂ := P₂) (A₂ := D)
    ρ A activeCoinDistinguisherEnv G emitBounded_activeCoinDistinguisherEnv
    (cascadeBounded_ofPure_zero _ _ _ fun _ _ _ _ _ h => nomatch h)
    (cascadeBounded_ofPure_zero _ _ _ fun ⟨p, _⟩ _ _ _ hr h => by
      cases p <;> simp [gPushHybridCascadeSpec] at hr
      exacts [(PushOutcome.emit.inj h).1 ▸ rfl, (nomatch h)])
    (cascadeBounded_gDummyAdvComp ..) (hP Unit () fun s => s) (cascadeBounded_gDummyAdvComp ..)
    (hP Bool false not) (PushComponent.isBounded_ofPure ..) (PushComponent.isBounded_ofPure ..)
    isBounded_activeCoinDistinguisherEnv (gExecGame_stateless_eq_ofPure G D pf false not) hf hf []

end Cslib.Crypto.Protocols.UC.TypedPush
