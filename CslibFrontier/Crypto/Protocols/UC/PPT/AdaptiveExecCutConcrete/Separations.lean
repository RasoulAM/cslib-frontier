/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversaryConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations
import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Tactic.RealizePPT

/-!
# Runtime-budget execution-capped adaptive UC separations and inline witnesses

Original library infrastructure (no cited theorem),
lifting the adaptive echo-doubling and `.nonErasing` trace-doubling separations of
`AdaptiveExecCut.Separations`, the zero-call corruption-probe separation of
`AdaptiveDummyAdversaryConcrete`, and the multiplicative `k`-factor and linear absorbed-budget
sharpness theorems of `AdaptiveCompositionConcrete` into the `RuntimeBudget`-indexed
`AdaptiveConcreteProfile.execCutRuntime` layer. Closed inline `private example` witnesses at the
end establish positive non-vacuity, zero-state rejection, budget monotonicity, negative
falsifiability, and non-tautological `< 1` `composeAdaptive` instantiation.

## Main results

All theorems below live in `Cslib.Crypto.Protocols.UC.Computational`:
* `exists_adaptive_dummy_echoDouble_runtime_separation`: polynomial `WithinAdaptiveRuntime` schedule
  exists while `execCutRuntime` rejects `(D, Z)` and `AdaptiveExecReplyBoundedOn` requires
  `2 ^ (κ + 1) + 2 ≤ L`.
* `exists_adaptive_control_echoDouble_runtime_separation`: control-port echo-doubling separation at
  threshold `2 ^ (κ + 1) ≤ L` with `AdaptiveProtocolCap` preserved and `execCutRuntime` rejecting.
* `exists_adaptive_nonErasing_traceDouble_runtime_separation`: `.nonErasing` protocol is rejected by
  `execCutRuntime` in `.adaptive` mode while accepted in `.static` mode and when switched to
  `.erasing`.
* `exists_adaptive_runtime_dummy_zeroCall_separation`: `corruptProbeEnv` separates any zero-call
  simulator from `adaptiveDummyAdversary` with runtime advantage `1` in `.adaptive` mode (when
  `i ∉ C₀ κ`) vs `0` in `.static` mode.
* `exists_adaptive_runtime_compose_factor_sharpness`: joint concrete `RuntimeBudget` upper bound
  (via `composeAdaptive_dummy_execCut_runtime_of_corruptSync`) and strict `< 1` sharpness lower
  bound refuting factor `c < k` at `1 - (1 - 1 / 2 ^ L) ^ k`.
* `exists_adaptive_runtime_compose_threshold_sharpness`: linear `≥ k` absorbed-budget sharpness at
  exact advantage `1` under `execCutRuntime`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open AdaptiveConcreteProfile (execCutRuntime)
open scoped NNReal

section Helpers

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

private abbrev bParty : WordPort (Fin 1 × Unit) (Option Bool) :=
  WordPort.party (WordPort.ofDecoder Decoder.unit Decoder.bool)

private noncomputable abbrev uNet :
    WordPort (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
  WordPort.adaptiveNet bParty uPort Decoder.unit

private noncomputable abbrev cNet :
    WordPort (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)) :=
  adaptiveOuterNetPort bParty uPort bParty uPort Decoder.unit Decoder.unit

private noncomputable abbrev cONet := WordPort.sum uPort (WordPort.sum bParty uPort)

private noncomputable abbrev cOV := adaptiveHybridViewDecoder Decoder.unit Decoder.unit

private abbrev cD0 : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
    (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
    (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
    (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)) :=
  adaptiveDummyAdversary (fun _ => ∅) _ _

private abbrev cDSub : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
    (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
  adaptiveDummyAdversary (fun _ => ∅) Unit Unit

private theorem optionBool_reply_le (o : Option Bool) :
    (bParty.reply o).length ≤
      max (bParty.reply none).length
        (max (bParty.reply (some false)).length (bParty.reply (some true)).length) := by
  rcases o with _ | (_ | _)
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private noncomputable abbrev composeUnitBoolCap : ℕ :=
  max (bParty.reply none).length
      (max (bParty.reply (some false)).length (bParty.reply (some true)).length) +
    (cNet.reply (.corrupt (some ⟨⟨⟨(), none⟩, ⟨(), none⟩⟩, none⟩))).length +
    Nat.card (Finset (Fin 1)) + 8

private theorem isReachable_unitBool (P : AdaptiveProtocol 1 Unit Bool Unit Unit Unit) :
    P.IsReachableReplyBounded bParty uPort encUnit := by
  refine ⟨fun _ => max (bParty.reply none).length
      (max (bParty.reply (some false)).length (bParty.reply (some true)).length),
    fun _ _ => True, .const _, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => Nat.zero_le _, fun _ q _ _ x _ => ⟨?_, trivial⟩⟩
  rcases q with _ | _
  · exact optionBool_reply_le x.1
  · exact Nat.zero_le _

private theorem orRepeat_isReachable (k : ℕ) :
    (orRepeatAdaptiveHybrid k .erasing).IsReachableReplyBounded bParty uPort bParty encUnit := by
  refine ⟨fun _ => max (bParty.reply none).length
      (max (bParty.reply (some false)).length (bParty.reply (some true)).length),
    fun _ _ => True, .const _, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => Nat.zero_le _, fun _ q _ _ x _ => ⟨?_, trivial⟩⟩
  rcases q with _ | _
  · exact optionBool_reply_le x.1
  · exact Nat.zero_le _

private theorem askOnce_isPPT {AdvQ AdvR : Type} (ctrl : WordPort AdvQ AdvR) :
    (askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR)).toAdaptive.IsPPT bParty ctrl := by
  let iE := WordInterface.adaptiveExec bParty ctrl
  let q : AdaptivePartyQ 1 Unit ⊕ AdvQ := .inl (.party 0 ())
  refine ((iE.isOraclePPTOn_lowerWith_query (input := encEnvParam) (query := fun _ => q)
    (limit := EnvParam.replyBound) (.const (iE.channel q)) (.const (iE.request q))
    (by fun_prop)).map (show ComputableInPolyTime (fun w => decide (w = bParty.reply (some true)))
      encBits encBool by realize_ppt)).of_eq fun e => ?_
  have hlift : (askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR)).toAdaptive e.secParam e.aux =
      (fun x : Option Bool => x.getD false) <$> ProbOracleComp.query q := by
    dsimp only [Environment.toAdaptive, askOnceEnv, liftPartyQuery, ProbOracleComp.query]
    rw [OracleComp.interpret_map, OracleComp.interpret_query]
  rw [hlift]
  have hm := ProbOracleComp.lowerWith_map iE e.replyBound (fun x : Option Bool => x.getD false)
    (ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Bool AdvQ AdvR) q)
  refine (Functor.map_map _ _ _).trans ((congrArg (· <$> _) (funext fun (r : Option Bool) =>
    ?_)).trans hm.symm)
  rcases r with _ | (_ | _)
  · exact decide_eq_false (fun h => by cases bParty.reply.injective h)
  · exact decide_eq_false (fun h => by cases bParty.reply.injective h)
  · exact decide_eq_true rfl

private theorem corruptProbe_isPPT {n : ℕ} {In Out NetQ NetR View : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encV : View ↪ List Bool} (dV : Decoder encV) (i : Fin n) :
    (corruptProbeEnv (In := In) (Out := Out) i NetQ NetR View).IsPPT
      party (WordPort.adaptiveNet party net dV) := by
  let aNet := WordPort.adaptiveNet party net dV
  let iE := WordInterface.adaptiveExec party aNet
  let dec := (Decoder.finite (Finset (Fin n))).decode
  have hdec (s : Finset (Fin n)) : dec (iE.reply (.inl .status) s) = s :=
    (Decoder.finite (Finset (Fin n))).decode_enc s
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      let ⟨⟨_, w₁⟩, w₂⟩ := p
      decide (i ∉ dec w₁) && decide (i ∈ dec w₂))
      (encProd (encProd encEnvParam encBits) encBits) encBool := by realize_ppt [dec]
  have h2 := iE.isOraclePPTOn_lowerWith_queryBind
    (lim := fun p : EnvParam × List Bool => p.1.replyBound) (q := fun _ => .inl .status)
    (k := fun p w₂ => pure (decide (i ∉ dec p.2) && decide (i ∈ dec w₂)))
    (.const (iE.channel (.inl .status))) (.const (iE.request (.inl .status))) (by fun_prop)
    (iE.isOraclePPTOn_lowerWith_pure hfin)
  have h1 := iE.isOraclePPTOn_lowerWith_queryIgnore (ea := encProd encEnvParam encBits)
    (lim := fun p : EnvParam × List Bool => p.1.replyBound) (fun _ => .inr (.corrupt i))
    (.const (iE.channel (.inr (.corrupt i)))) (.const (iE.request (.inr (.corrupt i))))
    (by fun_prop) h2
  refine (iE.isOraclePPTOn_lowerWith_queryBind (lim := EnvParam.replyBound)
    (q := fun _ => .inl .status)
    (k := fun _ w₁ => ProbOracleComp.query (.inr (.corrupt i)) >>= fun _ =>
      ProbOracleComp.query (.inl .status) >>= fun (s₂ : Finset (Fin n)) =>
        pure (decide (i ∉ dec w₁) && decide (i ∈ s₂)))
    (.const (iE.channel (.inl .status))) (.const (iE.request (.inl .status))) (by fun_prop)
    (h1.of_eq fun p => congrArg _ (bind_congr fun _ => bind_congr fun (s₂ : Finset (Fin n)) =>
      congrArg (fun t => pure (decide (i ∉ dec p.2) && decide (i ∈ t))) (hdec s₂)))).of_eq
      fun _ => congrArg _ (bind_congr fun (s₁ : Finset (Fin n)) =>
        bind_congr fun _ => bind_congr fun (s₂ : Finset (Fin n)) =>
          congrArg (fun t => pure (decide (i ∉ t) && decide (i ∈ s₂))) (hdec s₁))

private theorem adaptiveExecMachine_dummy_handle {n : ℕ} {I O NQ NR V : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n I O NQ NR V) (C₀ : ℕ → Finset (Fin n))
    (κ : ℕ) (q : AdaptivePartyQ n I ⊕ AdaptiveNetQ n I NQ)
    (s : (adaptiveRouter mode P κ (C₀ κ)).State) :
    ((adaptiveExecMachine mode P (adaptiveDummyAdversary C₀ NQ NR) κ).handle q).run
        (PUnit.unit, s) =
      (fun y => (y.1, (PUnit.unit, y.2))) <$>
        ((adaptiveRouter mode P κ (C₀ κ)).handle q).run s := by
  cases q <;>
    (change Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode P κ (C₀ κ)).runFrom
        (ProbOracleComp.query _ >>= fun r => pure (r, PUnit.unit)) s = _
     rw [Machine.runFrom_bind, Machine.runFrom_query]
     simp [map_eq_bind_pure_comp, bind_assoc])

private theorem compose_erasing_dummy_replyBounded (mode : CorruptionMode)
    (ρ : AdaptiveHybridProtocol 1 Unit Bool Unit Unit Unit Bool Unit)
    (σ : AdaptiveProtocol 1 Unit Bool Unit Unit Unit)
    (hρE : ρ.memory = .erasing) (hσE : σ.memory = .erasing) (κ : ℕ) :
    AdaptiveExecReplyBoundedOn mode bParty cNet (composeAdaptive ρ σ) cD0 κ composeUnitBoolCap := by
  refine ⟨fun _ => True, fun _ _ => trivial, fun q ⟨⟨⟩, s⟩ x _ hx => ⟨?_, trivial⟩⟩
  have hx' := adaptiveExecMachine_dummy_handle mode (composeAdaptive ρ σ) (fun _ => ∅) κ q s ▸ hx
  obtain ⟨⟨r, _⟩, hy, hrx⟩ := (PMF.mem_support_map_iff _ _ _).mp (Machine.closeEval_map _ _ ▸ hx')
  rw [show x.1 = r from (congrArg Prod.fst hrx).symm]
  have hnb (o : Option Bool) : (bParty.reply o).length + 4 ≤ composeUnitBoolCap :=
    Nat.add_le_add ((optionBool_reply_le o).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (by decide)
  have hrep (t : AdaptiveRouterState ((composeAdaptive ρ σ).machine κ).State _ 1) (i : Fin 1) :
      (cNet.reply (.corrupt (some ((composeAdaptive ρ σ).corruptionReport κ i t)))).length ≤
        composeUnitBoolCap := by
    simp only [AdaptiveProtocol.corruptionReport, composeAdaptive,
      AdaptiveHybridProtocol.corruptionReport, hρE, hσE, reduceCtorEq, ↓reduceIte]
    exact show (cNet.reply (.corrupt (some ⟨⟨⟨(), none⟩, ⟨(), none⟩⟩, none⟩))).length ≤ _ from
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rcases q with (⟨_, _⟩ | _) | (⟨_, _⟩ | i | _) <;> dsimp only [adaptiveRouter, StateT.run] at hy
  · exact Nat.le_of_add_right_le (hnb r)
  · exact (length_encFinite_lt (α := Finset (Fin 1)) r).le.trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · split_ifs at hy
    · obtain ⟨⟨o, _⟩, _, h⟩ := Machine.mem_support_closeEval_bind.mp hy
      rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp h)).1]
      exact Nat.le_trans (Nat.add_le_add_left (by decide) _) (hnb o)
    · rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hy)).1]
      exact Nat.le_trans (Nat.add_le_add_left (by decide) _) (hnb none)
  · cases mode <;> simp only at hy
    · split_ifs at hy <;> rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hy)).1]
      · exact hrep s i
      · exact show 2 ≤ _ from Nat.le_trans (by decide) (Nat.le_of_add_left_le (hnb none))
    · rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hy)).1]
      exact hrep _ i
  · obtain ⟨⟨nr, _⟩, _, h⟩ := Machine.mem_support_closeEval_bind.mp hy
    rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp h)).1]
    rcases nr with ⟨⟩ | (o | ⟨⟩) <;> first | exact hnb o | exact Nat.le_of_add_left_le (hnb none)

private theorem repliesFitOn_router_of_execReplyBounded_dummy {n : ℕ} {I O NQ NR V : Type}
    {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {net : WordPort NQ NR}
    {encV : V ↪ List Bool} (dV : Decoder encV) {C₀ : ℕ → Finset (Fin n)}
    {P : AdaptiveProtocol n I O NQ NR V} {κ L : ℕ}
    (hbd : AdaptiveExecReplyBoundedOn mode party (WordPort.adaptiveNet party net dV) P
      (adaptiveDummyAdversary C₀ NQ NR) κ L)
    (prog : ProbOracleComp (adaptiveProtocolSpec n I O NQ NR V) Bool) :
    ∃ s₀ : (adaptiveRouter mode P κ (C₀ κ)).State,
      RepliesFitOn (adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dV)) 0 L
        (fun _ => pure []) prog s₀ PUnit.unit := by
  obtain ⟨inv, hinit, hstep⟩ := hbd
  let R := adaptiveRouter mode P κ (C₀ κ)
  obtain ⟨s₀, hs₀⟩ := R.init.eval.support_nonempty
  refine ⟨s₀, RepliesFitOn.of_inv R WordInterface.empty _ 0 L (fun s => inv (PUnit.unit, s))
    (fun q s x hs hx => ?_) _ prog s₀ (hinit (PUnit.unit, s₀) ?_) PUnit.unit⟩
  · have hcl := mem_closeEval_of_mem_lowerWith_empty hx
    have hxeq := adaptiveExecMachine_dummy_handle mode P C₀ κ q s
    have hcl' : (x.1, (PUnit.unit, x.2)) ∈ (Machine.closeEval
        ((fun y => (y.1, (PUnit.unit, y.2))) <$> (R.handle q).run s)).support := by
      rw [Machine.closeEval_map]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hcl, rfl⟩
    exact hstep q (PUnit.unit, s) (x.1, (PUnit.unit, x.2)) hs (hxeq.symm ▸ hcl')
  · simp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      adaptiveDummyAdversary, Machine.id, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    change (PUnit.unit, s₀) ∈ (R.init.eval.bind fun a => PMF.pure (PUnit.unit, a)).support
    rw [PMF.mem_support_bind_iff]
    exact ⟨s₀, hs₀, by rw [PMF.mem_support_pure_iff]⟩

private theorem exists_orRepeat_bernStep_uniform_witness (mode : CorruptionMode) (k : ℕ) :
    let ρ := orRepeatAdaptiveHybrid k .erasing
    ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
      ∀ L : ℕ,
        AdaptiveConcreteWitness mode
          (execCutRuntime mode bParty cONet cOV cNet
            (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap)
          (execCutRuntime mode bParty cONet cOV cNet
            (composeAdaptive ρ (falseStepAdaptiveProto .erasing)) minCap)
          (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
          (composeAdaptive ρ (falseStepAdaptiveProto .erasing))
          cD0 (adaptiveHybridSim mode (fun _ => ∅) cDSub) (fun _ b => b)
          (fun _ b => (adaptiveAbsorbBound (2 * b.env.steps) k : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
        AdaptiveExecCap mode bParty cONet cOV cNet
          (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) cD0 askOnceEnv.toAdaptive := by
  intro ρ
  have hdR : cDSub.IsReachableReplyBounded uNet uNet :=
    (Machine.isReplyBounded_id (n := 0) (WordInterface.net uNet)).isReachableReplyBounded
  have hdOR := (Machine.isReplyBounded_id (n := 0) (WordInterface.net cNet)).isReachableReplyBounded
  have hhybR := hdR.adaptiveHybridSim mode (fun _ => ∅) bParty uPort Decoder.unit
  have hρE := orRepeatAdaptiveHybrid_memory k .erasing
  have hρR := orRepeat_isReachable k
  obtain ⟨c₂, hc₂, hbd₂⟩ := AdaptiveExecReplyBoundedOn.of_erasing_reachable cOV
    (hρR.composeAdaptive hρE (isReachable_unitBool (falseStepAdaptiveProto .erasing))
      (falseStepAdaptiveProto_memory .erasing)) rfl hhybR
  let minCap (κ : ℕ) := composeUnitBoolCap + c₂ κ
  refine ⟨minCap, (PolynomiallyBounded.const _).add hc₂, fun L => ⟨?_, ?_⟩⟩
  · have hLB := bernStepAdaptiveProto_memory L .erasing
    exact (composeAdaptive_dummy_execCut_runtime_of_corruptSync (mode := mode)
      (dVρ := Decoder.unit) (dV₁ := Decoder.unit) (dV₂ := Decoder.unit) (ρ := ρ)
      (π := bernStepAdaptiveProto L .erasing) (φ := falseStepAdaptiveProto .erasing) (S_D := cDSub)
      (minCap₁ := minCap) (minCap₂ := minCap) (qρ := fun _ => k) (qD := fun _ => 1) (.const ∅) hρE
      (bernStepAdaptiveProto_viewStable L .erasing) (falseStepAdaptiveProto_memory .erasing) hρR
      (isReachable_unitBool _) hdR
      (Machine.isPPTFamily_id _) (corruptSync_adaptiveDummyAdversary mode _ _)
      (orRepeatAdaptiveHybrid_isBounded k .erasing) (fun _ => Machine.isBounded_id _)
      (bernStepAdaptiveProto_dummy_indistinguishableWithin mode _ L .erasing) (fun _ => le_rfl)
      (fun κ => (compose_erasing_dummy_replyBounded mode ρ _ hρE hLB κ).mono (Nat.le_add_right _ _))
      (fun κ => (hbd₂ mode κ).mono (Nat.le_add_left _ _))).2
  · exact AdaptiveExecCap.of_erasing_reachable mode cOV (hρR.composeAdaptive hρE
      (isReachable_unitBool _) (bernStepAdaptiveProto_memory L .erasing)) rfl hdOR _

end Helpers

/-! ### 1. Runtime-budget execution-capped separation and sharpness theorems -/

/-- Runtime-budget lift of `exists_adaptive_dummy_echoDouble_separation`: for every computable
`C₀`, there exist a strict-PPT `.erasing` subsingleton-state protocol `P` and strict-PPT
environment `Z` admitting polynomial `WithinAdaptiveRuntime` schedules for every strict-PPT sampler
and polynomial reply-cap floor, yet rejected by `execCutRuntime` at every `(minCap, κ, r, draw)`
and requiring `2 ^ (κ + 1) + 2 ≤ L` for `AdaptiveExecReplyBoundedOn ... P D κ L`. -/
theorem exists_adaptive_dummy_echoDouble_runtime_separation {n : ℕ} {In Out : Type}
    (mode : CorruptionMode) (party : WordPort (Fin n × In) (Option Out))
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let aNet := WordPort.adaptiveNet party bits Decoder.unit
    let D := adaptiveDummyAdversary (In := In) (Out := Out) (View := Unit) C₀
      (List Bool) (List Bool)
    ∃ (P : AdaptiveProtocol n In Out (List Bool) (List Bool) Unit)
      (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (List Bool))
        (AdaptiveNetR Out (List Bool) Unit)),
      P.IsPPT party bits Decoder.unit ∧ P.memory = .erasing ∧
      (∀ κ, Subsingleton (P.machine κ).State) ∧
      (∀ draw, IsPPTOn encUnary encBits draw → ∀ cap, PolynomiallyBounded cap →
        ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
          (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
          (∀ κ, WithinAdaptiveRuntime party aNet κ (budget κ) Z draw)) ∧
      (∀ κ L, AdaptiveExecReplyBoundedOn mode party aNet P D κ L → 2 ^ (κ + 1) + 2 ≤ L) ∧
      (∀ minCap κ r draw,
        ¬ (execCutRuntime mode party bits Decoder.unit aNet P minCap).tester κ r D Z draw) := by
  intro bits aNet D
  obtain ⟨P, Z, hP, hPE, hsub, _, htests, hiff, _, hnot⟩ :=
    exists_adaptive_dummy_echoDouble_separation mode party hC₀
  refine ⟨P, Z, hP, hPE, hsub, fun draw hdraw cap hcap =>
      exists_adaptivePolyRuntimeSchedule htests.1 hdraw cap hcap,
    fun κ L hbd => ?_, fun _ _ _ _ ht => hnot ⟨htests.1, ht.1⟩⟩
  obtain ⟨s₀, hf⟩ := repliesFitOn_router_of_execReplyBounded_dummy Decoder.unit hbd (Z κ [])
  exact (hiff κ 0 L [] PUnit (fun _ => pure []) PUnit.unit s₀).mp hf

/-- Runtime-budget lift of `exists_adaptive_control_echoDouble_separation`: for every protocol `P`
and computable `C₀`, there exist a steady strict-PPT control-port echo-doubling adversary `A` and
strict-PPT environment `Z` admitting polynomial `WithinAdaptiveRuntime` schedules and preserving
`AdaptiveProtocolCap`, yet failing `AdaptiveAdversaryCap` (with exact threshold `2 ^ (κ + 1) ≤ L`)
and rejected by `execCutRuntime` at every `(minCap, κ, r, draw)`. -/
theorem exists_adaptive_control_echoDouble_runtime_separation {n : ℕ}
    {In Out NetQ NetR View : Type} (mode : CorruptionMode)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encV : View ↪ List Bool} (dV : Decoder encV) (P : AdaptiveProtocol n In Out NetQ NetR View)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let aNet := WordPort.adaptiveNet party net dV
    ∃ (A : AdaptiveAdversary n In Out NetQ NetR View (List Bool) (List Bool))
      (Z : AdaptiveEnvironment n In Out (List Bool) (List Bool)),
      A.initial = C₀ ∧
      (AdaptiveProfile.steadyExecCut mode party net dV bits P).Eligible bits A ∧
      AdaptiveProtocolCap mode party net dV P A Z ∧
      (∀ draw, IsPPTOn encUnary encBits draw → ∀ cap, PolynomiallyBounded cap →
        ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
          (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
          (∀ κ, WithinAdaptiveRuntime party bits κ (budget κ) Z draw)) ∧
      (∀ (κ b L : ℕ) (z : List Bool) (State : Type)
        (o : (WordInterface.adaptiveExec party aNet).Channel × List Bool →
          StateT State PMF (List Bool)) (sO : State) (s₀ : (A.machine κ).State),
        RepliesFitOn (liftAdaptiveAdversary (A.machine κ))
          (WordInterface.adaptiveExec party aNet) (WordInterface.adaptiveExec party bits)
          b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdaptiveAdversaryCap party aNet bits A Z ∧
      (∀ minCap κ r draw,
        ¬ (execCutRuntime mode party net dV bits P minCap).tester κ r A Z draw) := by
  intro bits aNet
  obtain ⟨A, Z, hinit, helig, htests, hpcap, hiff, hnotA, hnot⟩ :=
    exists_adaptive_control_echoDouble_separation mode party net dV P hC₀
  exact ⟨A, Z, hinit, helig, hpcap, fun draw hdraw cap hcap =>
      exists_adaptivePolyRuntimeSchedule htests.1 hdraw cap hcap,
    hiff, hnotA, fun _ _ _ _ ht => hnot ⟨htests.1, ht.1⟩⟩

/-- Runtime-budget lift of `exists_adaptive_nonErasing_traceDouble_separation`: for `n ≥ 1`, a
strict-PPT, reachably reply-bounded `.nonErasing` protocol `P` and strict-PPT environment `Z` admit
polynomial `WithinAdaptiveRuntime` schedules and pass `AdaptiveExecCap` in `.static` mode (and in
`.adaptive` mode once switched to `.erasing`), yet are rejected by `execCutRuntime` in `.adaptive`
mode at every `(minCap, κ, r, draw)`. -/
theorem exists_adaptive_nonErasing_traceDouble_runtime_separation (n : ℕ) [NeZero n] :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin n × Unit) (Option Unit) := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.unit
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin n))) Unit Unit
    ∃ (P : AdaptiveProtocol n Unit Unit Unit Unit Unit)
      (Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Unit Unit Unit)),
      P.IsPPT pP uP Decoder.unit ∧ P.memory = .nonErasing ∧
      P.IsReachableReplyBounded pP uP encUnit ∧
      (∀ draw, IsPPTOn encUnary encBits draw → ∀ cap, PolynomiallyBounded cap →
        ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
          (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
          (∀ κ, WithinAdaptiveRuntime pP aNet κ (budget κ) Z draw)) ∧
      (∀ minCap κ r draw,
        ¬ (execCutRuntime .adaptive pP uP Decoder.unit aNet P minCap).tester κ r D Z draw) ∧
      AdaptiveExecCap .static pP uP Decoder.unit aNet P D Z ∧
      AdaptiveExecCap .adaptive pP uP Decoder.unit aNet { P with memory := .erasing } D Z := by
  intro uP pP aNet D
  obtain ⟨P, Z, hP, hmem, _, hPR, ⟨hZ, _, hcapA⟩, hnotAd, hst, her⟩ :=
    exists_adaptive_nonErasing_traceDouble_separation n
  exact ⟨P, Z, hP, hmem, hPR, fun draw hdraw cap hcap =>
      exists_adaptivePolyRuntimeSchedule hZ hdraw cap hcap,
    fun _ _ _ _ ⟨⟨_, hcapP⟩, _, _⟩ => hnotAd hcapP, ⟨hcapA, hst⟩, ⟨hcapA, her⟩⟩

/-- Runtime-budget zero-call dummy-adversary separation: for an `.erasing`, reachably reply-bounded
protocol `P` and any simulator `S` making `0` calls at `κ`, `corruptProbeEnv i` fits a polynomial
`execCutRuntime` schedule (with sampler `fun _ => pure []`), achieves exact sampled advantage `1`
in `.adaptive` mode when `i ∉ C₀ κ` (refuting every `AdaptiveConcreteWitness` with
`ε κ (budget κ) < 1`), and achieves exact sampled advantage `0` in `.static` mode. -/
theorem exists_adaptive_runtime_dummy_zeroCall_separation {n : ℕ}
    {I O N₁ R₁ V₁ N₂ R₂ V₂ : Type} (party : WordPort (Fin n × I) (Option O))
    (net₁ : WordPort N₁ R₁) {encV₁ : V₁ ↪ List Bool} (dV₁ : Decoder encV₁)
    (P : AdaptiveProtocol n I O N₁ R₁ V₁) (Q : AdaptiveProtocol n I O N₂ R₂ V₂)
    (hPE : P.memory = .erasing) (hPR : P.IsReachableReplyBounded party net₁ encV₁)
    (C₀ : ℕ → Finset (Fin n)) (i : Fin n) {minCap : ℕ → ℕ} (hcap : PolynomiallyBounded minCap) :
    let aNet := WordPort.adaptiveNet party net₁ dV₁
    let D := adaptiveDummyAdversary (In := I) (Out := O) (View := V₁) C₀ N₁ R₁
    let Z := corruptProbeEnv (In := I) (Out := O) i N₁ R₁ V₁
    ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
      (∀ mode κ', (execCutRuntime mode party net₁ dV₁ aNet P minCap).tester κ' (budget κ')
        D Z (fun _ => pure [])) ∧
      (∀ (S : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁))
        (κ : ℕ), (S.machine κ).IsBounded 0 →
        (i ∉ C₀ κ →
          Game.advantage (sampled (adaptiveExec .adaptive P D Z) (fun _ => pure []) κ)
            (sampled (adaptiveExec .adaptive Q S Z) (fun _ => pure []) κ) = 1 ∧
          ∀ {Res₂ : Type*}
            (t : AdaptiveConcreteProfile n I O N₂ R₂ V₂
              (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁) Res₂)
            (Φ : ℕ → RuntimeBudget → Res₂) (ε : ℕ → RuntimeBudget → ℝ≥0), ε κ (budget κ) < 1 →
            ¬ AdaptiveConcreteWitness .adaptive
              (execCutRuntime .adaptive party net₁ dV₁ aNet P minCap) t P Q D S Φ ε) ∧
        Game.advantage (sampled (adaptiveExec .static P D Z) (fun _ => pure []) κ)
          (sampled (adaptiveExec .static Q S Z) (fun _ => pure []) κ) = 0) := by
  intro aNet D Z
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_adaptivePolyRuntimeSchedule
    (corruptProbe_isPPT party net₁ dV₁ i) (ComputableInPolyTime.const []).isPPTOn minCap hcap
  refine ⟨budget, hbp, fun mode κ' =>
      ⟨⟨adaptiveAdversaryCap_dummy party aNet C₀ Z, hPR.replyCapOn_router dV₁ hPE mode C₀ Z⟩,
        hrc κ', hwr κ'⟩,
    fun S κ hS => ?_⟩
  have hadv (m : CorruptionMode) :
      Game.advantage (sampled (adaptiveExec m P D Z) (fun _ => pure []) κ)
        (sampled (adaptiveExec m Q S Z) (fun _ => pure []) κ) =
        if m = .adaptive ∧ i ∉ C₀ κ then 1 else 0 := by
    simpa only [sampled, adaptiveAdvantage, ProbComp.eval_pure, PMF.pure_bind] using
      adaptiveAdvantage_corruptProbe_of_isBounded_zero m P Q C₀ S i hS []
  refine ⟨fun hi => ⟨by simp [hadv .adaptive, hi], fun {Res₂} t Φ ε hε =>
      AdaptiveConcreteWitness.not_of_lt κ (budget κ) Z (fun _ => pure [])
        ⟨⟨adaptiveAdversaryCap_dummy party aNet C₀ Z,
            hPR.replyCapOn_router dV₁ hPE .adaptive C₀ Z⟩,
          hrc κ, hwr κ⟩
        (by simpa [hadv .adaptive, hi] using hε)⟩,
    by simp [hadv .static]⟩

/-- Joint concrete `RuntimeBudget` upper bound and `< 1` `k`-factor sharpness for
`composeAdaptive`: for every `mode`, `k : ℕ`, and `c < k`, there exist `L ≥ 1`, a polynomial
`minCap`, and a polynomial `budget` such that `composeAdaptive_dummy_execCut_runtime_of_corruptSync`
produces a valid `AdaptiveConcreteWitness` with error
`adaptiveAbsorbBound (2 * b.env.steps) k * (1 / 2 ^ L)`, yet `askOnceEnv.toAdaptive` achieves exact
advantage `1 - (1 - 1 / 2 ^ L) ^ k < 1` against every (possibly unbounded) simulator `S`, refuting
any `AdaptiveConcreteWitness` with `ε_bad 0 (budget 0) ≤ c * (1 / 2 ^ L)`. -/
theorem exists_adaptive_runtime_compose_factor_sharpness (mode : CorruptionMode) (k : ℕ)
    {c : ℝ≥0} (hc : c < k) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pB : WordPort (Fin 1 × Unit) (Option Bool) :=
      WordPort.party (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let oNet := WordPort.sum uP (WordPort.sum pB uP)
    let oV := adaptiveHybridViewDecoder Decoder.unit Decoder.unit
    let outP := adaptiveOuterNetPort pB uP pB uP Decoder.unit Decoder.unit
    let D₀ := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Bool)
      (View := AdaptiveHybridView Unit Unit) (fun _ => ∅) _ _
    let dSub := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    let ρ := orRepeatAdaptiveHybrid k .erasing
    ∃ (L : ℕ) (minCap : ℕ → ℕ) (budget : ℕ → RuntimeBudget),
      1 ≤ L ∧ 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 ∧
      PolynomiallyBounded minCap ∧ RuntimeBudget.IsPolynomial budget ∧
      AdaptiveConcreteWitness mode
        (execCutRuntime mode pB oNet oV outP
          (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap)
        (execCutRuntime mode pB oNet oV outP
          (composeAdaptive ρ (falseStepAdaptiveProto .erasing)) minCap)
        (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
        (composeAdaptive ρ (falseStepAdaptiveProto .erasing))
        D₀ (adaptiveHybridSim mode (fun _ => ∅) dSub) (fun _ b => b)
        (fun _ b => (adaptiveAbsorbBound (2 * b.env.steps) k : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      (∀ κ, (execCutRuntime mode pB oNet oV outP
        (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap).tester κ (budget κ)
          D₀ askOnceEnv.toAdaptive (fun _ => pure [])) ∧
      ∀ S,
        Game.advantage
          (sampled (adaptiveExec mode (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
            D₀ askOnceEnv.toAdaptive) (fun _ => pure []) 0)
          (sampled (adaptiveExec mode (composeAdaptive ρ (falseStepAdaptiveProto .erasing))
            S askOnceEnv.toAdaptive) (fun _ => pure []) 0) = 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k ∧
        ∀ {Res₂ : Type*}
          (t : AdaptiveConcreteProfile 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
            (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
            (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
            (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)) Res₂)
          (Φ : ℕ → RuntimeBudget → Res₂) (ε_bad : ℕ → RuntimeBudget → ℝ≥0),
          ε_bad 0 (budget 0) ≤ c * ((1 : ℝ≥0) / 2 ^ L) →
            ¬ AdaptiveConcreteWitness mode
              (execCutRuntime mode pB oNet oV outP
                (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap) t
              (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
              (composeAdaptive ρ (falseStepAdaptiveProto .erasing)) D₀ S Φ ε_bad := by
  intro uP pB oNet oV outP D₀ dSub ρ
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hc
  have hL_ex : ∃ L : ℕ, 1 ≤ L ∧ c * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
    rcases eq_or_lt_of_le hk_pos with rfl | hk2
    · refine ⟨1, le_rfl, ?_⟩
      simp only [pow_one, Nat.cast_one] at hc ⊢
      have h1 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := tsub_eq_of_eq_add (by norm_num)
      rw [h1, h1]
      exact mul_lt_of_lt_one_left (by norm_num) hc
    · have hc' : max c 1 < (k : ℝ≥0) := max_lt hc (by exact_mod_cast hk2)
      obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc'
      have hL1 : 1 ≤ L := by
        by_contra hL0
        have : L = 0 := by omega
        subst this
        simp only [pow_zero, div_one, mul_one, tsub_self, zero_pow (by omega : k ≠ 0),
          tsub_zero] at hL
        exact (le_max_right c 1).not_gt hL
      exact ⟨L, hL1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left c 1) zero_le) hL⟩
  obtain ⟨L, hL1, hL⟩ := hL_ex
  have hlt1 : 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 := by
    have hp : (1 : ℝ≥0) / 2 ^ L < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.one_lt_two_pow (by omega : L ≠ 0)
    exact tsub_lt_self zero_lt_one (pow_pos (tsub_pos_of_lt hp) k)
  obtain ⟨minCap, hmc, hW⟩ := exists_orRepeat_bernStep_uniform_witness mode k
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_adaptivePolyRuntimeSchedule
    (askOnce_isPPT cNet) (ComputableInPolyTime.const []).isPPTOn minCap hmc
  obtain ⟨hw, hcapZ⟩ := hW L
  refine ⟨L, minCap, budget, hL1, hlt1, hmc, hbp, hw, fun κ => ⟨hcapZ, hrc κ, hwr κ⟩, fun S => ?_⟩
  have heq := adaptiveAdvantage_compose_bernStep_eq mode k L .erasing .erasing S 0
  have heq' : Game.advantage
      (sampled (adaptiveExec mode (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
        D₀ askOnceEnv.toAdaptive) (fun _ => pure []) 0)
      (sampled (adaptiveExec mode (composeAdaptive ρ (falseStepAdaptiveProto .erasing))
        S askOnceEnv.toAdaptive) (fun _ => pure []) 0) = 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
    simpa only [sampled, adaptiveWorld, ProbComp.eval_pure, PMF.pure_bind] using heq
  exact ⟨heq', fun {Res₂} t Φ ε_bad hbad => AdaptiveConcreteWitness.not_of_lt 0 (budget 0)
    askOnceEnv.toAdaptive (fun _ => pure []) ⟨hcapZ, hrc 0, hwr 0⟩
    (heq'.symm ▸ lt_of_le_of_lt hbad hL)⟩

/-- Linear `≥ k` absorbed-budget sharpness under `execCutRuntime`: for `1 ≤ k` and any polynomial
`minCap`, `thresholdAdaptiveProto k .erasing` has `0` error against
`falseCountAdaptiveProto .erasing` below `k` calls, yet any `AdaptiveConcreteWitness` for
`composeAdaptive (orRepeatAdaptiveHybrid k .erasing)` charging `if qSub κ b < k then 0 else 1`
with `qSub 0 (budget 0) < k` is refuted at advantage `1` by `askOnceEnv.toAdaptive` for every
(possibly unbounded) simulator `S`. -/
theorem exists_adaptive_runtime_compose_threshold_sharpness (mode : CorruptionMode) {k : ℕ}
    (hk : 1 ≤ k) {minCap : ℕ → ℕ} (hcap : PolynomiallyBounded minCap) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pB : WordPort (Fin 1 × Unit) (Option Bool) :=
      WordPort.party (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let oNet := WordPort.sum uP (WordPort.sum pB uP)
    let oV := adaptiveHybridViewDecoder Decoder.unit Decoder.unit
    let outP := adaptiveOuterNetPort pB uP pB uP Decoder.unit Decoder.unit
    let D₀ := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Bool)
      (View := AdaptiveHybridView Unit Unit) (fun _ => ∅) _ _
    let ρ := orRepeatAdaptiveHybrid k .erasing
    Game.IndistinguishableWithin
      (adaptiveWorld mode (thresholdAdaptiveProto k .erasing)
        (adaptiveDummyAdversary (fun _ => ∅) _ _))
      (adaptiveWorld mode (falseCountAdaptiveProto .erasing)
        (adaptiveDummyAdversary (fun _ => ∅) _ _))
      AdaptiveEnvWithin (fun _ qZ => if qZ < k then 0 else 1) ∧
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, (execCutRuntime mode pB oNet oV outP
        (composeAdaptive ρ (thresholdAdaptiveProto k .erasing)) minCap).tester κ (budget κ)
          D₀ askOnceEnv.toAdaptive (fun _ => pure [])) ∧
      ∀ S {Res₂ : Type*}
        (t : AdaptiveConcreteProfile 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)) Res₂)
        (Φ : ℕ → RuntimeBudget → Res₂) (qSub : ℕ → RuntimeBudget → ℕ), qSub 0 (budget 0) < k →
        ¬ AdaptiveConcreteWitness mode
          (execCutRuntime mode pB oNet oV outP
            (composeAdaptive ρ (thresholdAdaptiveProto k .erasing)) minCap) t
          (composeAdaptive ρ (thresholdAdaptiveProto k .erasing))
          (composeAdaptive ρ (falseCountAdaptiveProto .erasing)) D₀ S Φ
          (fun κ b => if qSub κ b < k then 0 else 1) := by
  intro uP pB oNet oV outP D₀ ρ
  have hdOR : D₀.IsReachableReplyBounded cNet cNet :=
    (Machine.isReplyBounded_id (n := 0) (WordInterface.net cNet)).isReachableReplyBounded
  have hCR := (orRepeat_isReachable k).composeAdaptive (orRepeatAdaptiveHybrid_memory k .erasing)
    (isReachable_unitBool (thresholdAdaptiveProto k .erasing))
    (thresholdAdaptiveProto_memory k .erasing)
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_adaptivePolyRuntimeSchedule
    (askOnce_isPPT cNet) (ComputableInPolyTime.const []).isPPTOn minCap hcap
  have hcapZ := AdaptiveExecCap.of_erasing_reachable mode oV hCR rfl hdOR askOnceEnv.toAdaptive
  refine ⟨thresholdAdaptiveProto_dummy_indistinguishableWithin mode _ k .erasing,
    budget, hbp, fun κ => ⟨hcapZ, hrc κ, hwr κ⟩, fun S {Res₂} t Φ qSub hlt => ?_⟩
  refine AdaptiveConcreteWitness.not_of_lt 0 (budget 0) askOnceEnv.toAdaptive
    (fun _ => pure []) ⟨hcapZ, hrc 0, hwr 0⟩ ?_
  have heq := adaptiveAdvantage_compose_threshold_eq_one mode hk .erasing .erasing S 0
  rw [adaptiveWorld, adaptiveWorld] at heq
  simp only [sampled, ProbComp.eval_pure, PMF.pure_bind, hlt, ↓reduceIte]
  exact heq.symm ▸ (zero_lt_one (α := ℝ≥0))

/-! ### 2. Closed inline non-vacuity and boundary witnesses -/

/-- Positive non-vacuity: `AdaptiveBoundedEmulation.refl`/`.trans` hold on a concrete strict-PPT
protocol paired with a polynomial `WithinAdaptiveRuntime` schedule for a scaling sampler. -/
private example :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let aNet := WordPort.adaptiveNet bParty bits Decoder.unit
    let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
    ∃ (P : AdaptiveProtocol 1 Unit Bool (List Bool) (List Bool) Unit) (budget : ℕ → RuntimeBudget),
      AdaptiveBoundedEmulation .adaptive bParty aNet bits Decoder.unit bits Decoder.unit P P ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, WithinAdaptiveRuntime bParty aNet κ (budget κ) askOnceEnv.toAdaptive draw) := by
  intro bits aNet draw
  obtain ⟨P, _, hP, _, _, _, _, _, _, _⟩ :=
    exists_adaptive_dummy_echoDouble_separation .adaptive bParty (.const ∅)
  have hidx := WordPort.computable_partyIndex (n := 1)
    (WordPort.ofDecoder Decoder.unit Decoder.bool)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime (fun κ : ℕ => true :: List.replicate κ true)
      encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hbp, _, hwr⟩ :=
    exists_adaptivePolyRuntimeSchedule (askOnce_isPPT aNet) hdraw (fun _ => 0) (.const 0)
  exact ⟨P, budget, (AdaptiveBoundedEmulation.refl hidx hP).trans
    (AdaptiveBoundedEmulation.refl hidx hP), hbp, hwr⟩

/-- Zero-state rejection and `WithinAdaptiveRuntime` monotonicity on `askOnceEnv.toAdaptive`. -/
private example :
    ∃ budget : ℕ → RuntimeBudget,
      WithinAdaptiveRuntime bParty uNet 0 (budget 0) askOnceEnv.toAdaptive (fun _ => pure []) ∧
      WithinAdaptiveRuntime bParty uNet 0
        ⟨⟨(budget 0).env.tapes + 1, (budget 0).env.states + 1, (budget 0).env.steps + 1⟩,
         ⟨(budget 0).sampler.tapes + 1, (budget 0).sampler.states + 1,
          (budget 0).sampler.steps + 1⟩, 0, (budget 0).auxLen⟩
        askOnceEnv.toAdaptive (fun _ => pure []) ∧
      ¬ WithinAdaptiveEnvControlTime bParty uNet 0 0 0 ⟨1, 0, 1⟩ askOnceEnv.toAdaptive := by
  obtain ⟨budget, _, _, hwr⟩ := exists_adaptivePolyRuntimeSchedule (askOnce_isPPT uNet)
    (ComputableInPolyTime.const []).isPPTOn (fun _ => 0) (.const 0)
  exact ⟨budget, hwr 0, (hwr 0).mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
      (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) (Nat.zero_le _) rfl,
    not_withinAdaptiveEnvControlTime_zero_states⟩

/-- Negative falsifiability: zero-call simulator fails `AdaptiveConcreteWitness` at error `1 / 2`
against `corruptProbeEnv 0` in `.adaptive` mode, while getting advantage `0` in `.static` mode. -/
private example :
    let P := falseStepAdaptiveProto .erasing
    let D := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    let S : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
        (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
      ⟨fun _ => ∅, fun _ => ⟨PUnit, pure PUnit.unit, fun _ _ => pure (.corrupt none, PUnit.unit)⟩⟩
    ¬ AdaptiveConcreteWitness .adaptive (execCutRuntime .adaptive bParty uPort Decoder.unit uNet P
        (fun _ => 0)) (execCutRuntime .adaptive bParty uPort Decoder.unit uNet P (fun _ => 0))
        P P D S (fun _ b => b) (fun _ _ => (1 : ℝ≥0) / 2) ∧
    Game.advantage (sampled (adaptiveExec .static P D (corruptProbeEnv 0 _ _ _))
        (fun _ => pure []) 0)
      (sampled (adaptiveExec .static P S (corruptProbeEnv 0 _ _ _)) (fun _ => pure []) 0) = 0 := by
  intro P D S
  obtain ⟨_, _, _, hsep⟩ := exists_adaptive_runtime_dummy_zeroCall_separation bParty uPort
    Decoder.unit P P (falseStepAdaptiveProto_memory .erasing) (isReachable_unitBool P)
    (fun _ => ∅) 0 (.const 0)
  have hS : (S.machine 0).IsBounded 0 := ⟨.pure _ 0, fun _ _ => .pure _ 0⟩
  obtain ⟨hAd, hSt⟩ := hsep S 0 hS
  exact ⟨(hAd (Finset.notMem_empty 0)).2 _ _ _ (by norm_num), hSt⟩

/-- Non-tautological `< 1` `composeAdaptive` instantiation at `k = 2` on an accepted budget. -/
private example :
    let ρ := orRepeatAdaptiveHybrid 2 .erasing
    ∃ (L : ℕ) (minCap : ℕ → ℕ) (budget : ℕ → RuntimeBudget),
      PolynomiallyBounded minCap ∧ RuntimeBudget.IsPolynomial budget ∧
      AdaptiveConcreteWitness .adaptive
        (execCutRuntime .adaptive bParty cONet cOV cNet
          (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap)
        (execCutRuntime .adaptive bParty cONet cOV cNet
          (composeAdaptive ρ (falseStepAdaptiveProto .erasing)) minCap)
        (composeAdaptive ρ (bernStepAdaptiveProto L .erasing))
        (composeAdaptive ρ (falseStepAdaptiveProto .erasing))
        cD0 (adaptiveHybridSim .adaptive (fun _ => ∅) cDSub) (fun _ b => b)
        (fun _ b => (adaptiveAbsorbBound (2 * b.env.steps) 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      (execCutRuntime .adaptive bParty cONet cOV cNet
        (composeAdaptive ρ (bernStepAdaptiveProto L .erasing)) minCap).tester 0 (budget 0)
          cD0 askOnceEnv.toAdaptive (fun _ => pure []) ∧
      (adaptiveAbsorbBound (2 * (budget 0).env.steps) 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) < 1 := by
  obtain ⟨minCap, hmc, hW⟩ := exists_orRepeat_bernStep_uniform_witness .adaptive 2
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_adaptivePolyRuntimeSchedule
    (askOnce_isPPT cNet) (ComputableInPolyTime.const []).isPPTOn minCap hmc
  let L := adaptiveAbsorbBound (2 * (budget 0).env.steps) 2
  refine ⟨L, minCap, budget, hmc, hbp, (hW L).1, ⟨(hW L).2, hrc 0, hwr 0⟩, ?_⟩
  rw [mul_one_div, div_lt_one (by positivity)]
  exact_mod_cast Nat.lt_two_pow_self (n := L)

end Cslib.Crypto.Protocols.UC.Computational
