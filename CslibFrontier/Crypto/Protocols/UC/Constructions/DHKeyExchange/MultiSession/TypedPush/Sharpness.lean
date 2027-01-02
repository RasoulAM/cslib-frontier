/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Probability.PMF.Support

/-!
# Fuel-Timeout Sharpness for Typed-Push Multi-Session DHKE

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) establishing asymmetric and symmetric scheduler-fuel timeout
thresholds and advantage-`1` truncation separations for `dhMultiReal F gen SID` against
`(fkeGroupMulti F gen SID).toProtocol` with `dhMultiSim F SID` inside `ucTypedPushSystem`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.dhMultiCorruptReleaseEnv`: explicit `2`-query environment
  sending a valid share `F.encode d₀ (F.generator d₀)` as corrupted party `0` and releasing slot
  `0`, triggering the `3`-query simulator flush path from the empty initial state `[]`.

## Main results

* `dhMulti_typedPush_party_fuel_sharpness`: exact asymmetric thresholds on
  `repeatPushProbeEnv (.inl p) bZ`: ideal `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` vs. real
  `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`, giving advantage `1` whenever
  `fuelR < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI` (including equal fuel
  `4 * bZ` for `bZ ≥ 1`).
* `dhMulti_typedPush_params_fuel_sharpness`: exact `ucPullBridgeFuel bZ 1` threshold on
  `repeatPushProbeEnv (.inr (.inl ())) bZ` for both real and ideal (matching
  `dhMultiSimExtQueries {0, 1} = 1`), giving advantage `1` whenever
  `ucPullBridgeFuel bZ 1 ≤ fuelR` and `fuelI < ucPullBridgeFuel bZ 1`.
* `dhMultiCorruptReleaseEnv_isQueryBounded`,
  `dhMulti_typedPush_corruptRelease_fuel_sharpness`: exact `12`-vs-`13` ideal timeout threshold
  (real completes at `9`) at `C = {0}` and `gen = fun _ => pure d₀`, reaching the `3`-query flush
  path of `dhMultiSim` from `[]` and giving advantage `1` at equal fuels `9..12`.
* `not_dhMulti_typedPush_indistinguishableWithin_of_fuel_lt`: refutes any `ε κ r < 1`
  `ucTypedPushGame` bound admitting `repeatPushProbeEnv (.inl p) bZ` when
  `fuelR κ z < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI κ z`.

## Scope and model boundary

Applies strictly to embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) in
`ucTypedPushSystem`, not arbitrary native `PushComponent` or `EnvComponent` participants or
ITM UC [Canetti2020]. For `C = {0}`, `dhMultiCorruptReleaseEnv` exhibits the `3`-query flush path
from the empty state `[]` with `gen = fun _ => pure d₀`; its exact ideal completion fuel `13` is
strictly below `ucPullBridgeFuel 2 3 = 17` because its first activation issues only `1` backdoor
query. Gaps caused by fuel deficits reflect scheduler timeout alone, not a protocol attack.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Exact asymmetric `bZ`-query fuel-timeout sharpness on a routed party query `p`: for every
`F, gen, SID, C, p, bZ, κ, z`, `dhMultiSim` answers `.inl p` without network queries (timing out
below `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` and returning `some true` from there on), while the real
dummy run requires `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. Every
`fuelR < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI` (including equal fuel `4 * bZ`
for `bZ ≥ 1`) gives advantage `1`. -/
theorem dhMulti_typedPush_party_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] (C : Finset (Fin 2))
    (p : Fin 2 × SubSessionInput SID KeGroupInput) (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inl p) bZ
    let SR := ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < ucPullBridgeFuel bZ 1 → (run SR z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 := by
  intro Z SR SI
  have hR := eval_run_repeatPushProbeEnv_dummy (dhMultiReal F gen SID) C (.inl p) κ z bZ
  have hI := eval_run_repeatPushProbeEnv_of_reply (fkeGroupMulti F gen SID).toProtocol
    (dhMultiSim F SID) C (.inl p) κ z bZ fun _ => ⟨_, _, rfl⟩
  exact ⟨hI.1, hI.2, hR.1, hR.2, fun fR fI hfR hfI =>
    advantage_typedPushGame_of_eval_run_eq_pure (hR.1 fR hfR) (hI.2 fI hfI)⟩

/-- Exact `bZ`-query fuel-timeout sharpness on the group-parameter query `.inr (.inl ())`: both
the real dummy run and the ideal `dhMultiSim` run issue one network hop per query, timing out below
`ucPullBridgeFuel bZ 1` and returning `some true` from there on (matching
`dhMultiSimExtQueries {0, 1} = 1`). Hence `ucPullBridgeFuel bZ 1 ≤ fuelR` and
`fuelI < ucPullBridgeFuel bZ 1` gives advantage `1`. -/
theorem dhMulti_typedPush_params_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] (C : Finset (Fin 2))
    (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inr (.inl ())) bZ
    let SR := ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < ucPullBridgeFuel bZ 1 → (run SR z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, ucPullBridgeFuel bZ 1 ≤ fuelR → fuelI < ucPullBridgeFuel bZ 1 →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 := by
  intro Z SR SI
  have hR := eval_run_repeatPushProbeEnv_dummy (dhMultiReal F gen SID) C (.inr (.inl ())) κ z bZ
  have hI := eval_run_repeatPushProbeEnv_of_forward (fkeGroupMulti F gen SID).toProtocol
    (dhMultiSim F SID) C (.inr (.inl ())) κ z bZ (fun _ _ => True) (fun _ _ _ _ => trivial)
    fun sA sP _ => by
      refine ⟨.inr (.inl ()), fun r => match r with
        | .inl _ => pure (.inr (.inl none), sA)
        | .inr st => pure (.inr (.inl (some st.desc)), sA), rfl, fun y _ => ?_⟩
      rcases y with ⟨_ | st, _⟩ <;> exact ⟨_, _, rfl, trivial⟩
  exact ⟨hI.1, hI.2, hR.1, hR.2, fun fR fI hfR hfI =>
    (Game.advantage_comm _ _).trans
      (advantage_typedPushGame_of_eval_run_eq_pure (hI.1 fI hfI) (hR.2 fR hfR))⟩

/-- Explicit `2`-query environment probing the reachable `3`-query simulator flush path from `[]`
at `C = {0}`: corrupted party `0` submits `F.encode d₀ (F.generator d₀)` in session `sid₀`, then
the adversary releases slot `0` and outputs `true`. -/
@[expose] def dhMultiCorruptReleaseEnv (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (d₀ : F.Desc) :
    Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) := fun _ _ => do
  let _ ← queryAdv (.inr (.inr (.inl (0, ⟨sid₀, .send (F.encode d₀ (F.generator d₀))⟩))))
  let _ ← queryAdv (.inr (.inr (.inr ⟨sid₀, .release 0⟩)))
  pure true

/-- `dhMultiCorruptReleaseEnv` makes at most `2` external queries. -/
theorem dhMultiCorruptReleaseEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (d₀ : F.Desc) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (dhMultiCorruptReleaseEnv F SID sid₀ d₀ κ z) 2 := by
  dsimp only [dhMultiCorruptReleaseEnv]
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure true 0).mono (by omega)

section CorruptRelease
variable {F : DecodablePrimeOrderGroupFamily} {SID : Type} [DecidableEq SID]
  (sid₀ : SID) (d₀ : F.Desc) (κ : ℕ)

private theorem dhBackdoor_step {b : KeBackdoor}
    (ke : ((fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol κ {0}).State) (hd : ke.desc = d₀)
    (hb : b = .status ∨ ∃ k, b = .setKey k ∨ b = .deliver 1)
    (hr : ((assocGet ke.sessions sid₀).getD ke.emptySession).req0 = false ∧
          ((assocGet ke.sessions sid₀).getD ke.emptySession).req1 = false) :
    ∃ ke' : ((fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol κ {0}).State, ke'.desc = d₀ ∧
      (((assocGet ke'.sessions sid₀).getD ke'.emptySession).req0 = false ∧
       ((assocGet ke'.sessions sid₀).getD ke'.emptySession).req1 = false) ∧
      (ucProtoComp (fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol κ {0}).handle
        ⟨.netQuery, .inr (.inr ⟨sid₀, b⟩)⟩ ke =
        pure (.emit .netReply (.inr { desc := d₀, req0 := false, req1 := false }), ke') := by
  refine ⟨⟨ke.secParam, ke.external, ke.desc, assocSet ke.sessions sid₀
    (KeState.backdoor (fun _ k => F.isElem (d₀, k)) b
      ((assocGet ke.sessions sid₀).getD ke.emptySession)).2⟩, hd, ?_,
    (ucProtoComp_handle_net_inr (fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol {0} κ
      (Sum.inr ⟨sid₀, b⟩) ke).trans ?_⟩
  all_goals dsimp only [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.backdoor,
    StateT.run]
  all_goals rw [hd]
  all_goals rcases hb with rfl | ⟨k, rfl | rfl⟩ <;> simp only [assocGet_assocSet_self,
    Option.getD_some, KeState.backdoor, KeState.setOut, ProbOracleComp.sample_pure,
    Machine.closeProgram_pure, map_pure]
  all_goals (try split_ifs) <;> simp only [hr.1, hr.2] <;> first | exact ⟨trivial, trivial⟩ | rfl

private theorem dhStatusRound {ts d}
    {sE sE' : Option (UCEnvCont 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F))} {a s sess ke f} {out : Option Bool}
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = .env d)
    (hE : (ucEnvComp (dhMultiCorruptReleaseEnv F SID sid₀ d₀) κ).handle d sE =
      pure (.emit .advQuery (.inr (.inr a)), sE')) (hsid : routedNetSID a = sid₀)
    (hs : (assocGet s sid₀).getD { auth := { secParam := κ } } = sess) (hd : ke.desc = d₀)
    (hr : ((assocGet ke.sessions sid₀).getD ke.emptySession).req0 = false ∧
          ((assocGet ke.sessions sid₀).getD ke.emptySession).req1 = false)
    (hstep : ∀ ke' e, ke'.desc = d₀ → e ∈ (dhResolveExps F κ d₀ sess.exps).eval.support →
      (((assocGet ke'.sessions sid₀).getD ke'.emptySession).req0 = false ∧
       ((assocGet ke'.sessions sid₀).getD ke'.emptySession).req1 = false) →
      let W := ucWiring 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F)
      let stp := DuplexState.routed (fun _ _ => true) {0} (routedNetToSingle a)
        { secParam := κ, slot0 := sess.auth.slot0, slot1 := sess.auth.slot1 }
      let ts' := ((ts.stepEnv W (.emit .advQuery (.inr (.inr a)))).stepNode W .adv
        (.emit .netQuery (.inr (.inr ⟨sid₀, .status⟩)))).stepNode W .proto
        (.emit .netReply (.inr { desc := d₀, req0 := false, req1 := false }))
      ∃ act sA', ucAdvAction (AdvQ := DhMultiRealQ SID) <$> UC.advance
        (dhMultiCallBackdoors F sid₀ (dhFlushBackdoor F {0} d₀ e stp.2) >>= fun _ =>
          pure ((.inr (.inr stp.1), assocSet s sid₀ { exps := some e, auth := stp.2 }) :
            DhMultiRealR F × (dhMultiSim F SID κ {0}).State)) = pure (act, sA') ∧
        PMF.map (fun x => x.1.output) (runFrom (ucTypedPushSystem
          (fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol (dhMultiSim F SID) {0}
          (dhMultiCorruptReleaseEnv F SID sid₀ d₀) κ) f (ts'.stepNode W .adv act)
          (ucSysState _ _ {0} _ κ sE' sA' ke')).eval = PMF.pure out) :
    PMF.map (fun x => x.1.output) (runFrom (ucTypedPushSystem
      (fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol (dhMultiSim F SID) {0}
      (dhMultiCorruptReleaseEnv F SID sid₀ d₀) κ) (f + 4) ts
      (ucSysState _ _ {0} _ κ sE (UCAdvState.idle s) ke)).eval = PMF.pure out := by
  obtain ⟨ke', hd', hr', hp⟩ := dhBackdoor_step sid₀ d₀ κ ke hd (.inl rfl) hr
  let wA : UCAdvState 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealR F) (dhMultiSim F SID κ {0}).State :=
    .waiting fun | .inl _ => pure (.inr (.inr (.inl none)), s) | .inr st => do
      let e ← ProbOracleComp.sample (dhResolveExps F κ st.desc sess.exps)
      let stp := DuplexState.routed (fun _ _ => true) {0} (routedNetToSingle a)
        (dhSyncAuth F {0} st e { sess.auth with secParam := κ })
      let _ ← dhMultiCallBackdoors F sid₀ (dhFlushBackdoor F {0} st.desc e stp.2)
      pure (.inr (.inr stp.1), assocSet s sid₀ { exps := some e, auth := stp.2 })
  have ha : (ucAdvComp (dhMultiSim F SID) κ {0}).handle ⟨.advQuery, .inr (.inr a)⟩ (.idle s) =
      pure (.emit .netQuery (.inr (.inr ⟨sid₀, .status⟩)), wA) := by
    cases hsid
    simp only [ucAdvComp, dhMultiSim, StateT.run, hs, queryNet, wA,
      (Finset.singleton_nonempty (0 : Fin 2)).ne_empty, ne_eq, not_false_eq_true, true_or,
      ↓reduceIte]
    rfl
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl, runFrom_env_ucSysState ho ht hE,
    runFrom_adv_ucSysState (by exact ho) rfl (by simp [hh]) ha,
    runFrom_proto_ucSysState (by exact ho) rfl (by simp [hh]) hp,
    runFrom_succ_node _ f (by exact ho) rfl (by simp [hh]), ProbComp.eval_bind, PMF.map_bind]
  have hhdl : (ucAdvComp (dhMultiSim F SID) κ {0}).handle
      ⟨.netReply, .inr { desc := d₀, req0 := false, req1 := false }⟩ wA =
      dhResolveExps F κ d₀ sess.exps >>= fun e =>
        ucAdvAction (AdvQ := DhMultiRealQ SID) <$> UC.advance
          (let stp := DuplexState.routed (fun _ _ => true) {0} (routedNetToSingle a)
            { secParam := κ, slot0 := sess.auth.slot0, slot1 := sess.auth.slot1 }
           dhMultiCallBackdoors F sid₀ (dhFlushBackdoor F {0} d₀ e stp.2) >>= fun _ =>
             pure ((Sum.inr (Sum.inr stp.1), assocSet s sid₀ { exps := some e, auth := stp.2 }) :
               DhMultiRealR F × (dhMultiSim F SID κ {0}).State)) := by
    simp only [ucAdvComp, wA, UC.advance_sample_bind, map_bind, dhSyncAuth, KeGroupStatus.req,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  refine (congrFun (congrArg PMF.bind ((congrArg ProbComp.eval hhdl).trans
    (ProbComp.eval_bind _ _))) _).trans ((PMF.bind_bind _ _ _).trans
    (PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_))
  obtain ⟨act, sA', hact, hcont⟩ := hstep ke' e hd' he hr'
  refine (congrFun (congrArg PMF.bind ((congrArg ProbComp.eval hact).trans
    (ProbComp.eval_pure _))) _).trans ((PMF.pure_bind _ _).trans ?_)
  rw [ucSysState_updateAdv]
  exact hcont

private theorem dhMultiCorruptRelease_ideal_run (z : List Bool) (done : Bool) :
    (run (ucTypedPushSystem (fkeGroupMulti F (fun _ => pure d₀) SID).toProtocol
      (dhMultiSim F SID) {0} (dhMultiCorruptReleaseEnv F SID sid₀ d₀) κ) z
      (12 + done.toNat)).eval = PMF.pure (if done then some true else none) := by
  let w := F.encode d₀ (F.generator d₀)
  let dsub : DuplexState := { secParam := κ, slot0 := { msg := some w } }
  let drel : DuplexState := { secParam := κ, slot0 := { msg := some w, released := true } }
  rw [eval_run, eval_init_ucTypedPush_pure (sA := [])
      (sP := (⟨κ, true, d₀, []⟩ : KeGroupMultiState F SID)) rfl
      (by simp [fkeGroupMulti, IdealFunctionality.toProtocol]), PMF.pure_bind,
    show 12 + done.toNat = done.toNat + 4 + 4 + 4 by omega]
  refine dhStatusRound sid₀ d₀ κ (sess := { auth := { secParam := κ } }) rfl rfl rfl
    (by simp only [ucEnvComp, dhMultiCorruptReleaseEnv, queryAdv]; rfl) rfl rfl rfl ⟨rfl, rfl⟩
    fun ke1 e hd1 he hr1 => ?_
  obtain ⟨hlt0, hlt1⟩ := mem_support_dhResolveExps he
  let sA1 : List (SID × DhSimState) := assocSet [] sid₀ { exps := some e, auth := dsub }
  let kVal := F.encode d₀ ((e.exp1 : ZMod (F.order d₀)) • F.generator d₀)
  refine ⟨.emit .advReply (.inr (.inr (.inl none))), .idle sA1, by
    rw [routedNetToSingle_inl, show DuplexState.routed (fun _ _ => true) {0}
      (.inl (0, .send w)) { secParam := κ } = (.inl none, dsub) from rfl]
    simp only [dhFlushBackdoor, dsub, DuplexState.get, Finset.mem_singleton, dhMultiCallBackdoors]
    rfl, ?_⟩
  refine dhStatusRound sid₀ d₀ κ (sess := { exps := some e, auth := dsub }) rfl rfl rfl
    (by simp only [ucEnvComp]; rfl) rfl (by simp [sA1, assocGet_assocSet_self]) hd1 hr1
    fun ke2 e' hd2 he' hr2 => ?_
  rw [dhResolveExps_some_eq hlt0 hlt1, ProbComp.eval_pure, PMF.support_pure] at he'
  rw [Set.mem_singleton_iff.mp he']
  obtain ⟨ke3, hd3, hr3, hp3⟩ := dhBackdoor_step sid₀ d₀ κ ke2 hd2 (.inr ⟨kVal, .inl rfl⟩) hr2
  obtain ⟨ke4, _, _, hp4⟩ := dhBackdoor_step sid₀ d₀ κ ke3 hd3 (.inr ⟨kVal, .inr rfl⟩) hr3
  let r2 : DhMultiRealR F := .inr (.inr (.inr none))
  let sA2 : List (SID × DhSimState) := assocSet sA1 sid₀ { exps := some e, auth := drel }
  refine ⟨.emit .netQuery (.inr (.inr ⟨sid₀, .setKey kVal⟩)),
    .waiting fun _ => dhMultiCallBackdoors F sid₀ [.deliver 1] >>= fun _ => pure (r2, sA2), by
      simp only [routedNetToSingle_inr, dsub, show DuplexState.routed (fun _ _ => true) {0}
        (.inr (.release 0)) { secParam := κ, slot0 := { msg := some w }, slot1 := {} } =
        (.inr none, drel) from rfl, show dhFlushBackdoor F {0} d₀ e drel =
        [.setKey kVal, .deliver 1] by simp [dhFlushBackdoor, drel, DuplexState.get, DhExps.get,
          deriveKey_eq_decode, w, kVal, F.decode_encode, show (1 : Fin 2) - 0 = 1 from rfl],
        dhMultiCallBackdoors, List.foldlM_cons, queryNet, map_eq_bind_pure_comp, bind_assoc,
        Function.comp_def, pure_bind, ProbOracleComp.query]; rfl, ?_⟩
  rw [show done.toNat + 4 = done.toNat + 1 + 1 + 1 + 1 by omega,
    runFrom_proto_ucSysState rfl rfl (by simp [SchedulerState.initial]) hp3,
    runFrom_adv_ucSysState rfl rfl (by simp [SchedulerState.initial]) (by
      simp only [ucAdvComp, dhMultiCallBackdoors, List.foldlM_cons, List.foldlM_nil, queryNet,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, ProbOracleComp.query]
      rfl),
    runFrom_proto_ucSysState rfl rfl (by simp [SchedulerState.initial]) hp4,
    runFrom_adv_ucSysState rfl rfl (by simp [SchedulerState.initial])
      (out := .emit .advReply r2) (sA' := .idle sA2) (by
        dsimp only [ucAdvComp]; simp [UC.advance_pure, ucAdvAction])]
  cases done
  · exact (congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _)
  · rw [Bool.toNat_true, runFrom_succ_env_of_pure _ 0 rfl rfl
      (by simp only [ucTypedPushSystem, execSystem, ucEnvComp]; rfl)]
    exact (congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _)

end CorruptRelease

/-- Exact `2`-query reachable corrupted-branch fuel sharpness: at `C = {0}` and
`gen := fun _ => pure d₀`, `dhMultiCorruptReleaseEnv` drives `dhMultiSim` through its `3`-query
flush path (`status`, `setKey`, `deliver 1`) starting from the empty state `[]`. Ideal times out
for all `f ≤ 12` and returns `some true` at `13` (below `ucPullBridgeFuel 2 3 = 17`), real completes
at `9` (`ucPullBridgeFuel 2 1`), and every `fuelR ≥ 9`, `fuelI ≤ 12` (including equal fuel
`9..12`) gives advantage `1`. -/
theorem dhMulti_typedPush_corruptRelease_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (sid₀ : SID) (d₀ : F.Desc) (κ : ℕ) (z : List Bool) :
    let gen : ℕ → ProbComp F.Desc := fun _ => pure d₀
    let Z := dhMultiCorruptReleaseEnv F SID sid₀ d₀
    let SR := ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) {0} Z κ
    let SI := ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) {0} Z κ
    (∀ f ≤ 12, (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 13 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, 9 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, 9 ≤ fuelR → fuelI ≤ 12 →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 := by
  intro gen Z SR SI
  have hI12 : (run SI z 12).eval = PMF.pure none := by
    simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] using
      dhMultiCorruptRelease_ideal_run (F := F) sid₀ d₀ κ z false
  have hI13 : (run SI z 13).eval = PMF.pure (some true) := by
    simpa only [Bool.toNat_true, ↓reduceIte] using
      dhMultiCorruptRelease_ideal_run (F := F) sid₀ d₀ κ z true
  have hIlo : ∀ f ≤ 12, (run SI z f).eval = PMF.pure none :=
    fun f hf => eval_run_eq_pure_none_of_le SI z hf hI12
  have hIhi : ∀ f, 13 ≤ f → (run SI z f).eval = PMF.pure (some true) := fun f hf =>
    (eval_run_eq_of_none_eq_zero SI z (fuel₀ := 13)
      (by rw [hI13]; exact PMF.pure_apply_of_ne _ _ (by simp)) hf).trans hI13
  have hRhi : ∀ f, 9 ≤ f → (run SR z f).eval = PMF.pure (some true) := fun f hf => by
    rw [eval_run_ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) {0} Z κ z
        (dhMultiCorruptReleaseEnv_isQueryBounded F SID sid₀ d₀ κ z)
        (Machine.isExtQueryBounded_id _) (by omega), UC.exec, Machine.eval_run_eq_bind_closeEval,
      PMF.bind_eq_pure_of_forall_mem_support (b := true) fun _ _ => by
        simp only [Z, dhMultiCorruptReleaseEnv, queryAdv, Machine.runFrom_bind,
          Machine.runFrom_query, Machine.runFrom_pure, Machine.closeEval_bind,
          Machine.closeEval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const],
      PMF.pure_map]
  exact ⟨hIlo, hIhi, hRhi, fun fR fI hfR hfI =>
    (Game.advantage_comm _ _).trans
      (advantage_typedPushGame_of_eval_run_eq_pure (hIlo fI hfI) (hRhi fR hfR))⟩

/-- Dropping `fuelR κ z` below `ucPullBridgeFuel bZ 1` while `fuelI κ z ≥ ucPullBridgeFuel bZ 0`
refutes every non-trivial (`ε κ r < 1`) `ucTypedPushGame` bound admitting
`repeatPushProbeEnv (.inl p) bZ`. -/
theorem not_dhMulti_typedPush_indistinguishableWithin_of_fuel_lt {Resource : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type)
    [DecidableEq SID] {C : Finset (Fin 2)}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bZ : ℕ} {r : Resource}
    {p : Fin 2 × SubSessionInput SID KeGroupInput} {z : List Bool}
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) fuelI)
        Within ε := by
  intro h
  have h1 := ((dhMulti_typedPush_party_fuel_sharpness F gen SID C p bZ κ z).2.2.2.2
    (fuelR κ z) (fuelI κ z) hfR hfI)
  have hh := h κ r _ hW
  dsimp only [ucTypedPushGame, typedPushGame] at hh
  exact hε.not_ge (h1.symm.le.trans hh)

end Cslib.Crypto.Protocols.UC.TypedPush

end
