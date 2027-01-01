/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStatePPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveMultiSessionPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sharp echo-doubling separations and witnesses for `AdaptiveJointStateExecCut`

Original library infrastructure (no cited theorem): companion to
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut` showing both interaction-link
reply caps in `Computational.AdaptiveProfile.execCut` are sharp on both adaptive JUC endpoints
(`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` and `composeMultiAdaptive ρ F`) in
the fixed-party (`n ≥ 1`), fixed-session (`m ≥ 1`), pull-only, snapshot adaptive-corruption
word-port UC model. Reuses `exists_adaptive_control_echoDouble_separation`
(`AdaptiveExecCut.Separations`), `isOraclePPTOn_echoLoop` (`EchoSeparation`), and
`Machine.isPPTFamily_punit_pure`, `repliesFitOn_echo_iff`, and
`Computational.not_replyCapOn_of_echo` (`ExecCutShared`) directly. All fixtures are `private`,
followed by concise closed inline `private example` witnesses (positive asymptotic/closed-`IsPPT`,
positive concrete and `m = 0`, negative falsifiability, and lazy-session `onCorrupt` replay
sharpness). No equivalence is claimed to [CanettiRabin2003] or [Canetti2020].

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveJUC_echoDoubling_execCut_separation`: control-port
  echo-doubling separation on both endpoints (exact `2 ^ (κ + 1) ≤ L` threshold).
* `Cslib.Crypto.Protocols.UC.adaptiveJUC_backdoor_echoDoubling_separation`: sub-session backdoor
  echo-doubling separation on both endpoints (exact `2 ^ (κ + 1) + 4 ≤ L` threshold).

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3: model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.3 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational

/-! ### 1. Shared private fixtures -/

section Fixtures

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits
private abbrev ubPort : WordPort Unit (List Bool) := WordPort.ofDecoder Decoder.unit Decoder.bits
private abbrev uParty (n : ℕ) [NeZero n] : WordPort (Fin n × Unit) (Option Unit) :=
  WordPort.party uPort
private abbrev uHybView (m : ℕ) :=
  adaptiveHybridViewDecoder Decoder.unit (adaptiveMultiViewDecoder m Decoder.unit)
private noncomputable abbrev latchSubNet (m n : ℕ) [NeZero m] [NeZero n] :=
  WordPort.adaptiveNet (jointSubPartyPort m n uPort) (jointSubBackPort m ubPort)
    (adaptiveMultiViewDecoder m Decoder.unit)
private noncomputable abbrev latchOutNet (m n : ℕ) [NeZero m] [NeZero n] :=
  WordPort.adaptiveNet (uParty n) (jointHybridNetPort m n uPort uPort ubPort) (uHybView m)
private abbrev echoNetQ (m n : ℕ) :=
  Unit ⊕ RoutedNetQ n (SubSessionInput (Fin m) Unit) (SubSessionBackdoor (Fin m) (List Bool))
private abbrev echoNetR := Unit ⊕ RoutedNetR Unit (List Bool)
private abbrev latchAdvQ (m n : ℕ) := AdaptiveNetQ n Unit
  (Unit ⊕ RoutedNetQ n (SubSessionInput (Fin m) Unit) (SubSessionBackdoor (Fin m) Unit))
private abbrev latchAdvR (m : ℕ) (Out : Type) :=
  AdaptiveNetR Out echoNetR (AdaptiveHybridView Unit (Fin m → Option Unit))
private abbrev latchSubDummy (m n : ℕ) :=
  adaptiveDummyAdversary (In := SubSessionInput (Fin m) Unit) (Out := Unit)
    (View := Fin m → Option Unit) (fun _ => (∅ : Finset (Fin n)))
    (SubSessionBackdoor (Fin m) Unit) (List Bool)
private abbrev latchOutDummy (m n : ℕ) (Out : Type) :=
  adaptiveDummyAdversary (In := Unit) (Out := Out)
    (View := AdaptiveHybridView Unit (Fin m → Option Unit)) (fun _ => (∅ : Finset (Fin n)))
    (Unit ⊕ RoutedNetQ n (SubSessionInput (Fin m) Unit) (SubSessionBackdoor (Fin m) Unit))
    (Unit ⊕ RoutedNetR Unit (List Bool))

private theorem stateArg_to_normArg (n : ℕ) : ComputableInPolyTime
    (fun x : AdaptiveStateArg n => ((⟨x.secParam, 0, ∅⟩ : PPTParam 0), x.stateWord))
    (encAdaptiveStateArg n) (encProd (encPPTParam 0) encBits) := by
  realize_ppt

private def constMultiHybrid (m n : ℕ) {Out : Type} (pOut : Option Out) :
    AdaptiveMultiHybridProtocol m n Unit Out Unit Unit Unit Unit Unit :=
  ⟨fun _ => ⟨PUnit, pure PUnit.unit, fun q => pure (match q with | .inl _ => pOut | .inr _ => ())⟩,
    fun _ _ _ => (), fun _ _ s => s, .erasing⟩

private theorem constMultiHybrid_isPPT (m n : ℕ) [NeZero n] {Out : Type}
    (party : WordPort (Fin n × Unit) (Option Out)) (pOut : Option Out) :
    (constMultiHybrid m n pOut).IsPPT party uPort (uParty n) Decoder.unit :=
  let ⟨cert⟩ := Machine.isPPTFamily_punit_pure (n := 0)
    (hetMultiPartyInterface fun _ : Fin m => uParty n) (WordInterface.protocol party uPort)
    (fun | .inl _ => pOut | .inr _ => ())
    (fun | .inl () => fun _ => party.reply pOut | .inr () => fun _ => [])
    (fun | .inl () => .const _ | .inr () => .const []) (fun | .inl (), _ | .inr (), _ => rfl)
  ⟨⟨cert, .const (), fun _ => 0, by growth_poly, fun _ _ _ => le_rfl,
    cert.normalize.comp (stateArg_to_normArg n), fun _ => 0, by growth_poly,
    fun _ _ _ => le_rfl⟩⟩

private theorem constMultiHybrid_reachable (m n : ℕ) [NeZero n] {Out : Type}
    (party : WordPort (Fin n × Unit) (Option Out)) (pOut : Option Out) :
    (constMultiHybrid m n pOut).IsReachableReplyBounded party uPort (uParty n) encUnit :=
  .of_isReplyBounded _ ⟨fun _ => (party.reply pOut).length, by growth_poly, fun _ q _ x hx => by
    rcases q with _ | _
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
      exact Nat.le_refl _
    · exact Nat.zero_le _⟩ (by growth_poly) (fun _ _ _ => le_rfl)

private def echoFunc (n : ℕ) :
    AdaptiveIdealFunctionality n Unit Unit (List Bool) (List Bool) Unit :=
  ⟨PUnit, fun _ => pure PUnit.unit, fun _ _ _ s => pure (none, s), fun _ w s => pure (w ++ w, s),
    fun _ _ _ => (), fun _ _ s => s⟩

private def latchFunc (n : ℕ) (onC : ℕ → Fin n → List Bool → List Bool) :
    AdaptiveIdealFunctionality n Unit Unit Unit (List Bool) Unit :=
  ⟨List Bool, fun _ => pure [], fun _ _ _ s => pure (none, s), fun _ _ s => pure (s, s),
    fun _ _ _ => (), onC⟩

private def setBitOnCorrupt {n : ℕ} (_ : ℕ) (_ : Fin n) (s : List Bool) : List Bool :=
  if s.isEmpty then [true] else s

private theorem latchFunc_setBit_isPPT (n : ℕ) [NeZero n] :
    (latchFunc n setBitOnCorrupt).toProtocol.IsPPT (uParty n) ubPort Decoder.unit := by
  let br : Unit ⊕ Unit → WordCodec.Call 0 (Unit ⊕ Unit) → List Bool × List Bool
    | .inl (), c => ((uParty n).reply none, c.stateWord)
    | .inr (), c => (c.stateWord, c.stateWord)
  have hh := ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun c : WordCodec.Call 0 (Unit ⊕ Unit) => c.request.channel) (branch := br)
    WordCodec.call_ch_pt fun
      | .inl () => (ComputableInPolyTime.const _).prod WordCodec.call_sw_pt
      | .inr () => WordCodec.call_sw_pt.prod WordCodec.call_sw_pt
  refine ⟨⟨⟨fun _ _ => WordCodec.ofDecoder Decoder.bits,
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl,
      (hh.comp (WordCodec.callEnc_of_handler 0)).isOraclePPTOn.of_eq fun ⟨_, ⟨ch, _⟩, _⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩ <;> rfl,
      WordCodec.computable_normalize_ofDecoder Decoder.bits, fun _ _ => 0, by growth_poly,
      fun _ ⟨ch, _⟩ _ _ hx => by
        obtain ⟨⟨_, _⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        rcases ch with ⟨⟩ | ⟨⟩ <;>
          (cases OracleComp.eq_of_mem_supportWith_pure
            (ProbOracleComp.lowerWith_pure WordInterface.empty _ _ ▸ hy)
           exact le_rfl)⟩,
    .const (), fun _ => 0, by growth_poly, fun _ _ _ => le_rfl, ?_, fun _ => 1, by growth_poly,
    fun _ _ s => by cases s <;> first | exact Nat.le_refl 1 | exact Nat.le_succ _⟩⟩
  change ComputableInPolyTime (fun x : AdaptiveStateArg n =>
    if x.stateWord.isEmpty then [true] else x.stateWord) _ encBits
  realize_ppt

private theorem latchFunc_setBit_reachable (n : ℕ) [NeZero n] :
    (latchFunc n setBitOnCorrupt).toProtocol.IsReachableReplyBounded (uParty n) ubPort encUnit :=
  ⟨fun _ => ((uParty n).reply none).length + 1, fun _ s => s.length ≤ 1, .const _,
    fun _ s hs => by
      cases (PMF.mem_support_pure_iff _ _).mp hs
      exact Nat.zero_le _,
    fun _ _ s hs => by cases s <;> first | exact le_rfl | exact hs,
    fun _ _ _ _ => Nat.zero_le _, fun _ q s hs x hx => by
      rcases q with ⟨_, _⟩ | _ <;>
        supp_cases hx [latchFunc, AdaptiveIdealFunctionality.toProtocol, StateT.run,
          ProbOracleComp.lowerWith_sample, ProbOracleComp.sample_pure,
          ProbOracleComp.lowerWith_pure]
      · exact ⟨Nat.le_succ _, hs⟩
      · exact ⟨hs.trans (Nat.le_add_left _ _), hs⟩⟩

private theorem isPPT_oneQueryAdaptiveEnv {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (ctrl : WordPort Q R)
    (q : AdaptivePartyQ n In ⊕ Q) (f : adaptiveExecSpec n In Out Q R q → Bool)
    (fw : List Bool → Bool) (hfw : ComputableInPolyTime fw encBits encBool)
    (heq : ∀ r, fw ((WordInterface.adaptiveExec party ctrl).reply q r) = f r) :
    AdaptiveEnvironment.IsPPT (fun _ _ => f <$> ProbOracleComp.query q) party ctrl :=
  (((WordInterface.adaptiveExec party ctrl).isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => q) (limit := EnvParam.replyBound) (.const _) (.const _)
    (by fun_prop)).map hfw).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith_map, Functor.map_map, heq]

private theorem isBounded_dummy_one {n : ℕ} {In Out NQ NR View : Type}
    (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) :
    ((adaptiveDummyAdversary (In := In) (Out := Out) (View := View)
      C₀ NQ NR).machine κ).IsBounded 1 :=
  ⟨.pure _ 1, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private def latchInitState (m : ℕ) :
    AdaptiveRouterState (AdaptiveComposeState PUnit Unit
      (AdaptiveMultiSessionState 1 (Fin m) (List Bool)) (Fin m → Option Unit) 1)
      (AdaptiveHybridView Unit (Fin m → Option Unit)) 1 :=
  ⟨⟨⟨PUnit.unit, ∅, fun _ => [()]⟩, ⟨⟨[], fun _ => none⟩, ∅, fun _ => [fun _ => none]⟩⟩,
    ∅, fun _ => [⟨⟨(), none⟩, ⟨fun _ => none, none⟩⟩]⟩

private theorem latch_router_init_eval (m : ℕ) (mode : CorruptionMode) {Out : Type}
    (pOut : Option Out) (onC : ℕ → Fin 1 → List Bool → List Bool) (κ : ℕ) :
    (adaptiveRouter mode (composeAdaptive (constMultiHybrid m 1 pOut).toJoint
      ((latchFunc 1 onC).multiSession (Fin m)).toProtocol) κ ∅).init.eval =
      PMF.pure (latchInitState m) := by
  simp [latchInitState, adaptiveRouter, composeAdaptive, constMultiHybrid, latchFunc,
    AdaptiveMultiHybridProtocol.toJoint, MultiHybridProtocol.toJoint,
    AdaptiveIdealFunctionality.multiSession, AdaptiveIdealFunctionality.toProtocol,
    AdaptiveProtocol.applyInitialCorruptions, AdaptiveProtocol.corruptionReport,
    AdaptiveHybridProtocol.corruptionReport, ProbComp.eval_pure]

private theorem mem_latch_router_init_iff (m : ℕ) (mode : CorruptionMode) {Out : Type}
    (pOut : Option Out) (onC : ℕ → Fin 1 → List Bool → List Bool) (κ : ℕ) (s₀) :
    s₀ ∈ (adaptiveRouter mode (composeAdaptive (constMultiHybrid m 1 pOut).toJoint
      ((latchFunc 1 onC).multiSession (Fin m)).toProtocol) κ ∅).init.eval.support ↔
      s₀ = latchInitState m := by
  rw [latch_router_init_eval]
  exact PMF.mem_support_pure_iff _ _

private def backdoorToBits {m : ℕ} :
    AdaptiveNetR Unit (Unit ⊕ RoutedNetR Unit (List Bool))
      (AdaptiveHybridView Unit (Fin m → Option Unit)) → List Bool
  | .net (.inr (.inr w)) => w
  | _ => []

private def backdoorGetRep (u : List Bool) : List Bool :=
  if u.headD false && u.tail.headD false && u.tail.tail.headD false &&
      u.tail.tail.tail.headD false then u.tail.tail.tail.tail else []

private abbrev echoQ (m n : ℕ) [NeZero m] (w : List Bool) :
    AdaptivePartyQ n Unit ⊕ AdaptiveNetQ n Unit (echoNetQ m n) :=
  .inr (.net (.inr (.inr ⟨(0 : Fin m), w⟩)))

private abbrev echoStep (m n : ℕ) [NeZero m] (w : List Bool) :=
  backdoorToBits (m := m) <$> ProbOracleComp.query (spec := adaptiveExecSpec n Unit Unit
    (AdaptiveNetQ n Unit (echoNetQ m n)) (latchAdvR m Unit)) (echoQ m n w)

end Fixtures

/-! ### 2. Sharp echo-doubling separations -/

/-- Library theorem (no cited result): universal control-port echo-doubling separation for
adaptive joint-state UC (`m, n ≥ 1`, any `mode`, `ρ`, `F`, `dVH`, and polynomial-time `C₀`),
directly lifting `exists_adaptive_control_echoDouble_separation` across `adaptiveJointDemux`. Both
`A` and `adaptiveJointDemux A` are `steadyExecCut`-eligible, pass `AdaptiveProfile.all` and
`AdaptiveProtocolCap`, share the exact `2 ^ (κ + 1) ≤ L` `RepliesFitOn` threshold, and fail
`AdaptiveAdversaryCap` and `AdaptiveProfile.execCut` on both endpoints. -/
theorem adaptiveJUC_echoDoubling_execCut_separation {m n : ℕ} [NeZero m] [NeZero n]
    {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View : Type}
    (mode : CorruptionMode) (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR)
    {encVH : AdaptiveHybridView Viewρ (Fin m → Option View) ↪ List Bool} (dVH : Decoder encVH)
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let rJ := jointHybridNetPort m n raw subIn back
    let rM := jointMultiNetPort m n raw subIn back
    let netJ := WordPort.adaptiveNet party rJ dVH
    let netM := WordPort.adaptiveNet party rM dVH
    let PJ := composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol
    let PM := composeMultiAdaptive ρ F
    ∃ (A : AdaptiveAdversary n In Out
        (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
        (List Bool) (List Bool)) (Z : AdaptiveEnvironment n In Out (List Bool) (List Bool)),
      A.initial = C₀ ∧
      (AdaptiveProfile.steadyExecCut mode party rJ dVH bits PJ).Eligible bits A ∧
      (AdaptiveProfile.steadyExecCut mode party rM dVH bits PM).Eligible bits
        (adaptiveJointDemux A) ∧
      (AdaptiveProfile.all netJ).Tests party bits A Z ∧
      (AdaptiveProfile.all netM).Tests party bits (adaptiveJointDemux A) Z ∧
      AdaptiveProtocolCap mode party rJ dVH PJ A Z ∧
      AdaptiveProtocolCap mode party rM dVH PM (adaptiveJointDemux A) Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (St : Type)
        (o : (WordInterface.adaptiveExec party netJ).Channel × List Bool →
          StateT St PMF (List Bool)) (sO : St) (s₀ : (A.machine κ).State),
        RepliesFitOn (liftAdaptiveAdversary (A.machine κ)) (WordInterface.adaptiveExec party netJ)
          (WordInterface.adaptiveExec party bits) b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      (∀ (κ b L : ℕ) (z : List Bool) (St : Type)
        (o : (WordInterface.adaptiveExec party netM).Channel × List Bool →
          StateT St PMF (List Bool)) (sO : St) (s₀ : ((adaptiveJointDemux A).machine κ).State),
        RepliesFitOn (liftAdaptiveAdversary ((adaptiveJointDemux A).machine κ))
          (WordInterface.adaptiveExec party netM) (WordInterface.adaptiveExec party bits)
          b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdaptiveAdversaryCap party netJ bits A Z ∧
      ¬ AdaptiveAdversaryCap party netM bits (adaptiveJointDemux A) Z ∧
      ¬ (AdaptiveProfile.execCut mode party rJ dVH bits PJ).Tests party bits A Z ∧
      ¬ (AdaptiveProfile.execCut mode party rM dVH bits PM).Tests party bits
        (adaptiveJointDemux A) Z := by
  intro bits rJ rM netJ netM PJ PM
  obtain ⟨A, Z, hinit, ⟨hAppt, hAinit, hAsteady⟩, ⟨hZ, _⟩, hPCJ, hiffJ, hNotJ, hNotTJ⟩ :=
    exists_adaptive_control_echoDouble_separation mode party rJ dVH PJ hC₀
  have hNotM : ¬ AdaptiveAdversaryCap party netM bits (adaptiveJointDemux A) Z :=
    fun h => hNotJ ((adaptiveAdversaryCap_adaptiveJointDemux_iff A Z).mpr h)
  refine ⟨A, Z, hinit, ⟨hAppt, hAinit, hAsteady⟩,
    ⟨hAppt.adaptiveJointDemux, hAinit, hAsteady.adaptiveJointDemux⟩, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    hPCJ, (adaptiveProtocolCap_compose_toJoint_multiSession_iff mode party raw subIn back dVH ρ F
      A Z).mp hPCJ, hiffJ, fun κ b L z St o sO s₀ => ?_, hNotJ, hNotM, hNotTJ,
    fun ⟨_, hcap, _⟩ => hNotM hcap⟩
  obtain ⟨o', ho'⟩ := exists_repliesFitOn_adaptiveJointDemux_iff (party := party) (raw := raw)
    (subIn := subIn) (back := back) (dVH := dVH) (control := bits) A κ b L o (Z κ z) s₀ sO
  exact ho'.trans (hiffJ κ b L z St o' sO s₀)

private theorem echoFunc_isPPT (n : ℕ) [NeZero n] :
    (echoFunc n).toProtocol.IsPPT (uParty n) bPort Decoder.unit := by
  obtain ⟨cert⟩ := Machine.isPPTFamily_punit_pure (n := 0) WordInterface.empty
    (WordInterface.protocol (uParty n) bPort) (fun | .inl _ => none | .inr w => w ++ w)
    (fun | .inl () => fun _ => (uParty n).reply none | .inr () => fun w => w ++ w)
    (fun | .inl () => .const _ | .inr () => by realize_ppt) (fun | .inl (), _ | .inr (), _ => rfl)
  have hm : (fun _ (_ : Finset (Fin 0)) => (⟨PUnit, pure PUnit.unit,
      fun q => pure (match q with | .inl _ => none | .inr w => w ++ w)⟩ :
        Machine OracleSpec.empty (protocolSpec n Unit Unit (List Bool) (List Bool)))) =
      fun κ _ => (echoFunc n).toProtocol.machine κ :=
    funext fun _ => funext fun _ => congrArg (Machine.mk PUnit (pure PUnit.unit))
      (funext fun | .inl (_, _) => rfl | .inr _ => rfl)
  let c' := hm ▸ cert
  exact ⟨⟨c', .const (), fun _ => 0, by growth_poly, fun _ _ _ => le_rfl,
    c'.normalize.comp (stateArg_to_normArg n), fun _ => 0, by growth_poly, fun _ _ _ => le_rfl⟩⟩

/-- Library theorem (no cited result): sub-session backdoor echo-doubling separation for
adaptive joint-state UC (`m, n ≥ 1`, any `mode`, any polynomial-time `C₀`). A strict-PPT stateless
`F` (with strict-PPT `F.multiSession (Fin m)`) and strict-PPT `.erasing` reachably reply-bounded
`ρ` under `adaptiveDummyAdversary` yield exact threshold `2 ^ (κ + 1) + 4 ≤ L`, passing
`AdaptiveProfile.all.withAdversaryCap` while refuting `IsReachableReplyBounded`,
`AdaptiveProtocolCap`, and `AdaptiveProfile.execCut` on both endpoints. -/
theorem adaptiveJUC_backdoor_echoDoubling_separation {m n : ℕ} [NeZero m] [NeZero n]
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let up := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let party := WordPort.party (n := n) up
    let rJ := jointHybridNetPort m n up up bp
    let rM := jointMultiNetPort m n up up bp
    let dVH := adaptiveHybridViewDecoder Decoder.unit (adaptiveMultiViewDecoder m Decoder.unit)
    let netJ := WordPort.adaptiveNet party rJ dVH
    let netM := WordPort.adaptiveNet party rM dVH
    let D : AdaptiveAdversary n Unit Unit (Unit ⊕ RoutedNetQ n (SubSessionInput (Fin m) Unit)
          (SubSessionBackdoor (Fin m) (List Bool)))
        (Unit ⊕ RoutedNetR Unit (List Bool)) (AdaptiveHybridView Unit (Fin m → Option Unit)) _ _ :=
      adaptiveDummyAdversary C₀ _ _
    ∃ (F : AdaptiveIdealFunctionality n Unit Unit (List Bool) (List Bool) Unit)
      (ρ : AdaptiveMultiHybridProtocol m n Unit Unit Unit Unit Unit Unit Unit)
      (Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit (Unit ⊕ RoutedNetQ n
          (SubSessionInput (Fin m) Unit) (SubSessionBackdoor (Fin m) (List Bool))))
        (AdaptiveNetR Unit (Unit ⊕ RoutedNetR Unit (List Bool))
          (AdaptiveHybridView Unit (Fin m → Option Unit)))),
      F.toProtocol.IsPPT party bp Decoder.unit ∧
      (F.multiSession (Fin m)).toProtocol.IsPPT (jointSubPartyPort m n up) (jointSubBackPort m bp)
        (adaptiveMultiViewDecoder m Decoder.unit) ∧
      ρ.IsPPT party up party Decoder.unit ∧ ρ.memory = .erasing ∧
      ρ.IsReachableReplyBounded party up party encUnit ∧
      ¬ F.toProtocol.IsReachableReplyBounded party bp encUnit ∧
      ¬ (F.multiSession (Fin m)).toProtocol.IsReachableReplyBounded (jointSubPartyPort m n up)
        (jointSubBackPort m bp) (encAdaptiveMultiView m encUnit) ∧
      (AdaptiveProfile.steadyExecCut mode party rJ dVH netJ
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)).Eligible netJ D ∧
      ((AdaptiveProfile.all netJ).withAdversaryCap party netJ).Tests party netJ D Z ∧
      ((AdaptiveProfile.all netM).withAdversaryCap party netJ).Tests party netJ
        (adaptiveJointDemux D) Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (St : Type)
        (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St)
        (s₀ : (adaptiveRouter mode
          (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) κ (C₀ κ)).State),
        RepliesFitOn (adaptiveRouter mode
            (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) κ (C₀ κ))
          WordInterface.empty (WordInterface.adaptiveExec party netJ) b L o (Z κ z) s₀ sO ↔
          2 ^ (κ + 1) + 4 ≤ L) ∧
      ¬ AdaptiveProtocolCap mode party rJ dVH
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) D Z ∧
      ¬ AdaptiveProtocolCap mode party rM dVH (composeMultiAdaptive ρ F) (adaptiveJointDemux D) Z ∧
      ¬ (AdaptiveProfile.execCut mode party rJ dVH netJ
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)).Tests party netJ D Z ∧
      ¬ (AdaptiveProfile.execCut mode party rM dVH netJ
        (composeMultiAdaptive ρ F)).Tests party netJ (adaptiveJointDemux D) Z := by
  intro up bp party rJ rM dVH netJ netM D
  let ρ := constMultiHybrid m n (none : Option Unit)
  let PJ := composeAdaptive ρ.toJoint ((echoFunc n).multiSession (Fin m)).toProtocol
  let Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit (echoNetQ m n))
      (latchAdvR m Unit) := fun κ _ =>
    OracleComp.iterate (κ + 1) (echoStep m n) [true] >>= fun _ => pure true
  have hZ : Z.IsPPT party netJ := isOraclePPTOn_echoLoop (WordInterface.adaptiveExec party netJ)
    (.inr ()) (fun w => true :: true :: true :: true :: (delimit (encFinEnum (Fin m) 0) ++ w))
    backdoorGetRep (by
      have _ := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
        (delimit (encFinEnum (Fin m) 0))
      realize_ppt) (by realize_ppt [backdoorGetRep])
    (fun u => by
      dsimp only [backdoorGetRep]
      split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega)
    (echoStep m n) fun b w => by
      simp only [echoStep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r : List Bool => by
        rcases r.take b with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> rfl)
  have hiff (κ b L : ℕ) (z : List Bool) (St : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St)
      (s₀ : (adaptiveRouter mode PJ κ (C₀ κ)).State) := by
    simpa only [List.length_singleton, mul_one] using repliesFitOn_echo_iff
      (M := adaptiveRouter mode PJ κ (C₀ κ)) (iI := WordInterface.empty)
      (iE := WordInterface.adaptiveExec party netJ) (b := b) (L := L) (c := 4) (o := o) (echoQ m n)
      (fun _ => backdoorToBits) (fun _ u => .net (.inr (.inr u))) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun w s => by
        dsimp only [PJ, adaptiveRouter, composeAdaptive, AdaptiveIdealFunctionality.toProtocol,
          AdaptiveIdealFunctionality.multiSession, AdaptiveIdealFunctionality.initWithLog,
          lazySessionStep, echoFunc, echoQ, StateT.run]
        cases s.inner.sub.inner.sessions 0 <;> exact ⟨_, rfl⟩)
      (κ + 1) (Nat.succ_pos κ) [true] s₀ sO
  have hNotJ : ¬ AdaptiveProtocolCap mode party rJ dVH PJ D Z :=
    not_replyCapOn_of_echo (fun q => q.1.elim) fun κ L s₀ hf =>
      Nat.le_of_add_right_le ((hiff κ 0 L [] Unit _ () s₀).mp
        (by rwa [absorbAdaptiveAdversary_dummy] at hf))
  have hNotM : ¬ AdaptiveProtocolCap mode party rM dVH (composeMultiAdaptive ρ (echoFunc n))
      (adaptiveJointDemux D) Z := fun h => hNotJ
    ((adaptiveProtocolCap_compose_toJoint_multiSession_iff mode party up up bp dVH ρ _ D Z).mpr h)
  have hρR := constMultiHybrid_reachable m n party (none : Option Unit)
  have hNotRBM : ¬ ((echoFunc n).multiSession (Fin m)).toProtocol.IsReachableReplyBounded
      (jointSubPartyPort m n up) (jointSubBackPort m bp) (encAdaptiveMultiView m encUnit) :=
    fun hRM => hNotJ (adaptiveProtocolCap_composeAdaptive mode (.of_erasing rfl)
      ((echoFunc n).multiSession (Fin m)).toProtocol_viewStable
      (hρR.toJoint.replyCapOn_absorb .unit _ _ rfl mode C₀ _)
      (hRM.replyCapOn_router _ rfl mode C₀ _))
  have hcapD := adaptiveAdversaryCap_dummy party netJ C₀ Z
  let hE := echoFunc_isPPT n
  exact ⟨echoFunc n, ρ, Z, hE, AdaptiveIdealFunctionality.multiSession_isPPT hE,
    constMultiHybrid_isPPT m n party none, rfl, hρR,
    fun hFR => hNotRBM (AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded hFR),
    hNotRBM, ⟨Machine.isPPTFamily_id _, hC₀, steadyAdversaryAdmissible_dummy 0 netJ⟩,
    ⟨hZ, trivial, hcapD⟩, ⟨hZ, trivial, (adaptiveAdversaryCap_adaptiveJointDemux_iff D Z).mp hcapD⟩,
    hiff, hNotJ, hNotM, fun ⟨_, _, h⟩ => hNotJ h, fun ⟨_, _, h⟩ => hNotM h⟩

/-! ### 3. Concise inline non-vacuity and boundary witnesses -/

private abbrev latchF2 := latchFunc 2 setBitOnCorrupt
private abbrev latchρ2 := constMultiHybrid 2 2 (none : Option Unit)
private abbrev latchP2 := composeAdaptive latchρ2.toJoint (latchF2.multiSession (Fin 2)).toProtocol
private abbrev latchQ2 := composeMultiAdaptive latchρ2 latchF2
private abbrev latchS2 := compAdaptiveSim (adaptiveJointDemux
  (adaptiveHybridSim .adaptive (fun _ => ∅) (latchSubDummy 2 2))) (latchOutDummy 2 2 Unit)
private abbrev latchSubDummyR := (Machine.isReplyBounded_id (n := 0)
  (WordInterface.net (latchSubNet 2 2))).isReachableReplyBounded
private abbrev replayF := latchFunc 1 fun κ _ _ => List.replicate (2 ^ (κ + 1)) true
private abbrev replayρ := constMultiHybrid 1 1 (none : Option Unit)
private def statusZ : AdaptiveEnvironment 2 Unit Unit (latchAdvQ 2 2) (latchAdvR 2 Unit) :=
  fun _ _ => (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C)) <$>
    ProbOracleComp.query (spec := adaptiveExecSpec 2 Unit Unit _ _) (.inl .status)
private def replayZ : AdaptiveEnvironment 1 Unit Unit (latchAdvQ 1 1) (latchAdvR 1 Unit) :=
  fun _ _ => ProbOracleComp.query (.inr (.corrupt 0)) >>= fun _ =>
    ProbOracleComp.query (.inr (.net (.inr (.inr ⟨0, ()⟩)))) >>= fun _ => pure true

/-- Witness 1 (positive non-vacuity): `m = 2, n = 2`, `.adaptive` mode, stateful latch `F` with
state-changing `onCorrupt` (reachably reply-bounded, not `Machine.IsReplyBounded`). -/
private example :
    AdaptiveEmulatesOn .adaptive (uParty 2) (latchOutNet 2 2)
        (AdaptiveProfile.steadyExecCut .adaptive (uParty 2)
          (jointHybridNetPort 2 2 uPort uPort ubPort) (uHybView 2) (latchOutNet 2 2) latchP2)
        (AdaptiveProfile.execCut .adaptive (uParty 2) (jointMultiNetPort 2 2 uPort uPort ubPort)
          (uHybView 2) (latchOutNet 2 2) latchQ2) latchP2 latchQ2 ∧
      IsPPT encBool (fun κ z => adaptiveExec .adaptive latchQ2 latchS2 statusZ κ z) ∧
      ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => latchF2.toProtocol.machine κ)
        WordInterface.empty (WordInterface.protocol (uParty 2) ubPort) := by
  have hρ := constMultiHybrid_isPPT 2 2 (uParty 2) none
  have hρR := constMultiHybrid_reachable 2 2 (uParty 2) none
  have hFR := latchFunc_setBit_reachable 2
  have hFMR := AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded (m := 2) hFR
  have hZ : statusZ.IsPPT (uParty 2) (latchOutNet 2 2) := isPPT_oneQueryAdaptiveEnv (uParty 2)
    (latchOutNet 2 2) (.inl .status) (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C))
    (fun w => decide ((0 : Fin 2) ∈ (Decoder.finite (Finset (Fin 2))).decode w)) (by realize_ppt)
    fun C => congrArg (fun S => decide ((0 : Fin 2) ∈ S))
      ((Decoder.finite (Finset (Fin 2))).decode_enc C)
  refine ⟨adaptiveCompose_toJoint_steady_execCut_of_erasing .adaptive rfl hρR hFR
      (WordPort.computable_partyIndex uPort) hρ rfl hFMR (latchOutNet 2 2)
      (tSub := AdaptiveProfile.all (latchSubNet 2 2)) rfl fun C₀ _ => ⟨_, latchSubDummyR,
        corruptSync_adaptiveDummyAdversary .adaptive C₀ _, ⟨Machine.isPPTFamily_id _, trivial⟩,
        fun _ h => ⟨h.1, trivial⟩, fun _ _ => .of_eval_eq fun _ _ => rfl⟩,
    isPPT_adaptiveExec_composeMultiAdaptive_sim_of_cuts .adaptive (.of_erasing rfl)
      (corruptSync_adaptiveDummyAdversary .adaptive _ _) (WordPort.computable_partyIndex uPort) hρ
      (latchFunc_setBit_isPPT 2) (Machine.isPPTFamily_id _) (Machine.isPPTFamily_id _) (.const ∅) hZ
      (adaptiveAdversaryCap_dummy _ _ _ statusZ)
      (hρR.toJoint.replyCapOn_absorb .unit _ _ rfl .adaptive _ _)
      (AdaptiveExecCap.of_erasing_reachable .adaptive _ hFMR rfl latchSubDummyR _),
    fun ⟨b, _, hle⟩ => ?_⟩
  let big := List.replicate (b ⟨0, 0, ∅⟩ + 1) true
  have h : big.length ≤ b ⟨0, 0, ∅⟩ := hle ⟨0, 0, ∅⟩ (.inr ()) big (big, big)
    (ProbOracleComp.lowerWith_pure WordInterface.empty 0 (big, big) ▸ Set.mem_singleton_self _)
  exact Nat.not_succ_le_self _ (by simpa only [big, List.length_replicate] using h)

/-- Witness 2 (concrete `execCut` and `m = 0` boundary non-vacuity). -/
private example :
    (AdaptiveProfile.execCut .adaptive (uParty 2) (jointMultiNetPort 2 2 uPort uPort ubPort)
        (uHybView 2) (latchOutNet 2 2) latchQ2).Eligible (latchOutNet 2 2) latchS2 ∧
      Game.IndistinguishableWithin (adaptiveWorld .adaptive latchP2 (latchOutDummy 2 2 Unit))
        (adaptiveWorld .adaptive latchQ2 latchS2) AdaptiveEnvWithin (fun _ _ => 0) ∧
      AdaptiveProtocolCap .adaptive (uParty 2) (jointMultiNetPort 0 2 uPort uPort ubPort)
        (uHybView 0) (composeMultiAdaptive (constMultiHybrid 0 2 none) latchF2)
        (adaptiveDummyAdversary (fun _ => ∅) _ _) (fun _ _ => pure true) := by
  have hρR := constMultiHybrid_reachable 2 2 (uParty 2) none
  have hFR := latchFunc_setBit_reachable 2
  have hρB : ∀ κ, (latchρ2.machine κ).IsBounded 0 := fun _ => ⟨.pure _ 0, fun _ _ => .pure _ 0⟩
  have hA : (AdaptiveProfile.steadyExecCut .adaptive (uParty 2)
      (jointHybridNetPort 2 2 uPort uPort ubPort) (uHybView 2) (latchOutNet 2 2)
      latchP2).Eligible (latchOutNet 2 2) (latchOutDummy 2 2 Unit) :=
    ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 (latchOutNet 2 2)⟩
  have hSD : (latchSubDummy 2 2).IsPPT (latchSubNet 2 2) (latchSubNet 2 2) :=
    Machine.isPPTFamily_id _
  have hc1 := adaptiveCompose_toJoint_execCut_sampled_of_corruptSync .adaptive rfl hρR hFR
    hSD latchSubDummyR hA (WordPort.computable_partyIndex uPort)
    (constMultiHybrid_isPPT 2 2 (uParty 2) none) rfl
    (AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded hFR)
    (corruptSync_adaptiveDummyAdversary .adaptive _ _)
  obtain ⟨_, _, _, hInd⟩ := adaptiveCompose_toJoint_execCut_within_of_calls .adaptive rfl hρR hFR
    hSD latchSubDummyR hA (latchF2.multiSession (Fin 2)).toProtocol_viewStable
    hρB (isBounded_dummy_one _) (isBounded_dummy_one _) (ε_joint := fun _ _ => 0)
    (fun _ _ _ _ => by simp [latchOutDummy, latchSubDummy, adaptiveDummyAdversary])
  exact ⟨hc1.1, hInd, adaptiveProtocolCap_composeMultiAdaptive_of_erasing .adaptive .unit .unit rfl
    (constMultiHybrid_reachable 0 2 (uParty 2) none) hFR _ _⟩

private abbrev boolParty1 := WordPort.party (n := 1) (WordPort.ofDecoder Decoder.unit Decoder.bool)
private noncomputable abbrev boolOutNet :=
  WordPort.adaptiveNet boolParty1 (jointHybridNetPort 2 1 uPort uPort ubPort) (uHybView 2)

/-- Witness 3 (negative falsifiability): `some true` fails to emulate `some false` under
`steadyExecCut → execCut` in `.adaptive` mode at `m = 2, n = 1` (regardless of `S.initial`). -/
private example :
    let P := composeAdaptive (constMultiHybrid 2 1 (some true)).toJoint
      ((latchFunc 1 setBitOnCorrupt).multiSession (Fin 2)).toProtocol
    let Q := composeMultiAdaptive (constMultiHybrid 2 1 (some false)) (latchFunc 1 setBitOnCorrupt)
    ¬ AdaptiveEmulatesOn .adaptive boolParty1 boolOutNet (AdaptiveProfile.steadyExecCut .adaptive
        boolParty1 (jointHybridNetPort 2 1 uPort uPort ubPort) (uHybView 2) boolOutNet P)
      (AdaptiveProfile.execCut .adaptive boolParty1 (jointMultiNetPort 2 1 uPort uPort ubPort)
        (uHybView 2) boolOutNet Q) P Q := by
  intro P Q hem
  obtain ⟨S, w⟩ := hem (latchOutDummy 2 1 Bool)
    ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
  let f : Option Bool → Bool := fun o => decide (o = some true)
  let Z : AdaptiveEnvironment 1 Unit Bool (latchAdvQ 2 1) (latchAdvR 2 Bool) := fun _ _ =>
    f <$> ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Bool _ _) (.inl (.party 0 ()))
  have hZ := isPPT_oneQueryAdaptiveEnv boolParty1 boolOutNet (.inl (.party 0 ())) f
    (fun r => decide (r = boolParty1.reply (some true))) (by realize_ppt)
    fun _ => decide_eq_decide.mpr boolParty1.reply.injective.eq_iff
  have hcl := w.close Z ⟨hZ, adaptiveAdversaryCap_dummy boolParty1 boolOutNet _ Z,
    (adaptiveProtocolCap_compose_toJoint_multiSession_iff .adaptive boolParty1 uPort uPort ubPort
      (uHybView 2) _ _ (latchOutDummy 2 1 Bool) Z).mpr
      (adaptiveProtocolCap_composeMultiAdaptive_of_erasing .adaptive .unit .unit rfl
        (constMultiHybrid_reachable 2 1 boolParty1 (some true))
        (latchFunc_setBit_reachable 1) _ Z)⟩ _ (ComputableInPolyTime.const []).isPPTOn
  refine not_negligible_const one_ne_zero ((congrArg Negligible (funext fun κ => ?_)).mpr hcl)
  have hL : ((adaptiveRouter .adaptive P κ ∅).run (Z κ [])).eval = PMF.pure true := by
    rw [Machine.eval_run_eq_bind_closeEval, latch_router_init_eval]
    exact (PMF.pure_bind _ _).trans (PMF.pure_map _ _)
  have hR : (adaptiveExec .adaptive Q S Z κ []).eval = PMF.pure false :=
    (Machine.eval_run_eq_bind_closeEval _ _).trans ((congrArg (PMF.bind _) (funext fun ⟨a, r⟩ => by
      refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
        ((Machine.runFrom_map _ f _ _).trans (congrArg (Prod.map f _root_.id <$> ·)
          ((Machine.runFrom_query _ _ _).trans
            (adaptiveExecMachine_handle_inl_party .adaptive Q S κ 0 () a r))))).trans ?_
      split_ifs <;> exact PMF.pure_map _ _)).trans (PMF.bind_const _ _))
  simp [sampled, ProbComp.eval_pure, hL, hR, Game.succProbability_pure_true]

/-- Witness 4a (lazy-session `onCorrupt` replay, `.static` side): `replayZ` is strict PPT and
passes `AdaptiveProtocolCap` in `.static` mode at `C₀ = ∅` even when `F.onCorrupt` writes
`2 ^ (κ + 1)` bits. -/
private example :
    replayZ.IsPPT (uParty 1) (latchOutNet 1 1) ∧
      AdaptiveProtocolCap .static (uParty 1) (jointHybridNetPort 1 1 uPort uPort ubPort)
        (uHybView 1) (composeAdaptive replayρ.toJoint (replayF.multiSession (Fin 1)).toProtocol)
        (latchOutDummy 1 1 Unit) replayZ := by
  let iE := WordInterface.adaptiveExec (uParty 1) (latchOutNet 1 1)
  refine ⟨iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.corrupt 0)) (.const (Sum.inr ()))
      (.const ((latchOutNet 1 1).query (.corrupt 0))) (by fun_prop)
      (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.net (.inr (.inr ⟨0, ()⟩))))
        (.const (Sum.inr ())) (.const ((latchOutNet 1 1).query (.net (.inr (.inr ⟨0, ()⟩)))))
        (by fun_prop) (iE.isOraclePPTOn_lowerWith_pure (.const true))),
    ⟨fun _ => 4, .const 4, fun _ _ _ sO s₀ hs₀ => ?_⟩⟩
  obtain rfl := (mem_latch_router_init_iff 1 .static none _ _ s₀).mp hs₀
  rw [absorbAdaptiveAdversary_dummy]
  dsimp only
  exact (repliesFitOn_query_pure_iff (r := .corrupt none) (s1 := _) rfl).mpr ⟨by decide,
    (repliesFitOn_query_pure_iff (r := .net (.inr (.inr []))) (s1 := _) rfl).mpr
      ⟨by decide, .pure true _ sO⟩⟩

/-- Witness 4b (lazy-session `onCorrupt` replay, `.adaptive` side): the same `replayZ` fails
`AdaptiveProtocolCap` in `.adaptive` mode by corrupting party `0` before activating session `0`. -/
private example :
    ¬ AdaptiveProtocolCap .adaptive (uParty 1) (jointMultiNetPort 1 1 uPort uPort ubPort)
      (uHybView 1) (composeMultiAdaptive replayρ replayF)
      (adaptiveJointDemux (latchOutDummy 1 1 Unit)) replayZ := by
  intro hM
  let PJ := composeAdaptive replayρ.toJoint (replayF.multiSession (Fin 1)).toProtocol
  obtain ⟨cap, hcap, hfit⟩ := (adaptiveProtocolCap_compose_toJoint_multiSession_iff .adaptive
    (uParty 1) uPort uPort ubPort (uHybView 1) replayρ replayF _ replayZ).mpr hM
  obtain ⟨c, d, hcd⟩ := (hcap.comp (g := fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam))
    (by realize_ppt)).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)).exists
  have hf := hfit ⟨κ, 0, []⟩ Unit (fun q => q.1.elim) () (latchInitState 1)
    ((mem_latch_router_init_iff 1 .adaptive none _ κ _).mpr rfl)
  rw [absorbAdaptiveAdversary_dummy] at hf
  have h1 := (repliesFitOn_query_pure_iff (m := adaptiveRouter .adaptive PJ κ ∅)
    (q := .inr (.corrupt 0)) rfl).mp hf
  have h2 := (repliesFitOn_query_pure_iff (m := adaptiveRouter .adaptive PJ κ ∅)
    (q := .inr (.net (.inr (.inr ⟨0, ()⟩))))
    (r := .net (.inr (.inr (List.replicate (2 ^ (κ + 1)) true)))) (s1 := _) rfl).mp h1.2
  have hl : (List.replicate (2 ^ (κ + 1)) true).length + 4 ≤ cap ⟨κ, 0, []⟩ := h2.1
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR
  simp only [List.length_replicate, pow_succ] at hl
  omega

end Cslib.Crypto.Protocols.UC
