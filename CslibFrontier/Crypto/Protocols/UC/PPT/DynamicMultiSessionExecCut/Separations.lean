/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Sharp `#10521` separations and concrete multi-SID instantiation for `DynamicMultiSessionExecCut`

Library infrastructure (no cited theorem) toward `#6043` and `#10521`: companion to
`CslibFrontier/Crypto/Protocols/UC/PPT/DynamicMultiSessionExecCut.lean` providing:

* **Echo-doubling separation (`#10521`):** `dynEchoBitsPort`, `dynDoublingAdv`,
  `dynDoublingAdv_isPPT`, `dynDoublingAdv_steady`, `dynFeedbackEnv`, `dynFeedbackEnv_isPPT`,
  `not_adversaryCap_dynFeedbackEnv`, and `dynCompose_echoDoubling_separation`, showing
  `Computational.Profile.all` admits `(dynDoublingAdv, dynFeedbackEnv)` while
  `dynComposeExecCutSource` and `dynComposeExecCutTarget` reject it (including after composing with
  `dynHybridSimWord`).
* **Concrete `SID = ℕ` multi-session instantiation:** `dynForwardPartyPort`, `dynForwardOuterPort`,
  `dynBernInitProto` (reusing `coinOutputProto` and `ProbComp.sampleZeroCoin`), `dynForwardProto`,
  `dynForwardProto_isBounded`, `advantage_dynBernInitProto_falseStepProto_le`,
  `dynForward_bernInit_replyCaps`, `dynForward_bernInit_execCut_concreteEmulates_runtime`, and
  `dynForward_bernInit_execCut_emulatesOn` (against `falseStepProto`).
* **Exact multi-SID advantage and unbounded-session separations:** `dynPollSessions`, `dynPollEnv`,
  `dynPollEnv_isPPT`, `advantage_dynForward_bernInit_poll_eq` (exact
  `1 - (1 - 1 / 2 ^ L κ) ^ m κ` against every simulator at `C = ∅`),
  `not_concreteWitness_dynForward_bernInit_factor_lt`,
  `dynForward_bernInit_unbounded_poll_separation` (exponentially many polled sessions keep
  `ExecCap` yet break `Close` with advantage at least `1 / 2` and hence fail `IsPPT`),
  `dynEchoSpawnEnv`, `dynEchoSpawnEnv_isPPT`, `advantage_dynForward_bernInit_echoSpawn_eq`, and
  `not_emulatesOn_profileAll_dynForward_bernInit` (refuting `EmulatesOn` over both `Profile.all`
  and `SteadyAdversaryAdmissible`-restricted `Profile.all` on the exact same protocol pair where
  `dynForward_bernInit_execCut_emulatesOn` holds).
* **Inline boundary and non-vacuity witnesses:** private examples at the end check closed multi-SID
  advantages, `ExecCap` half-independence, `RuntimeBudget` inhabitation, the `ProtocolCap`
  separation (`dynComposeSource` / `dynComposeTarget` vs `dynComposeExecCutSource` /
  `dynComposeExecCutTarget`), closed `IsPPT encBool`, `composeDyn_execCut_emulatesOn`, and
  steady-simulator chaining on a non-reply-bounded echoing subroutine.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 6.1 and 6.3 (Theorem 22): context for multi-session UC composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open Computational
open Computational.UCSharpnessInternal (unitPort)
open scoped ENNReal NNReal

/-! ### 1. Sharp `#10521` echo-doubling separation -/

section EchoDoubling

/-- Raw bitstring control port for `#10521` echo-doubling separations. -/
abbrev dynEchoBitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private theorem isOraclePPTOn_echoLoop {count : EnvParam → ℕ}
    (hcount : ComputableInPolyTime count encEnvParam encUnary)
    (mkReq getRep : List Bool → List Bool) (hreq : ComputableInPolyTime mkReq encBits encBits)
    (hrep : ComputableInPolyTime getRep encBits encBits) (hl : ∀ u, (getRep u).length ≤ u.length) :
    IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam encBits (fun e =>
      OracleComp.iterate (count e) (fun w => getRep <$> (List.take e.replyBound <$>
        ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
          (.inr (), mkReq w))) [true]) := by
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBits) encBits
      (fun p => getRep <$> (List.take p.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
          (.inr (), mkReq p.2))) :=
    (IsOraclePPTOn.query_take (Sum.inr () : Unit ⊕ Unit)
      (hreq.comp (.snd encEnvParam encBits)) (by polytime)).map hrep
  exact IsOraclePPTOn.iterateWith_of_bounded_growth hcount (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) fun _ _ _ hnext => by
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
      exact ((hl _).trans (List.length_take_le _ u)).trans (Nat.le_add_left _ _)

/-- Stateless adversary doubling every incoming bitstring `w ↦ w ++ w` with zero network calls. -/
@[expose] def dynDoublingAdv (n : ℕ) (NQ NR : Type) :
    Adversary n (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit, handle := fun w _ => pure (w ++ w, PUnit.unit) }

/-- `dynDoublingAdv` is strict PPT over any network port and `dynEchoBitsPort`. -/
theorem dynDoublingAdv_isPPT (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    (dynDoublingAdv n NQ NR).IsPPT net dynEchoBitsPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        let w := (Prod.fst x.2).2
        (w ++ w, ([] : List Bool))) EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr fun _ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

/-- `dynDoublingAdv` satisfies `SteadyAdversaryAdmissible` (hence `AdversaryRequestCostBounded`). -/
theorem dynDoublingAdv_steady (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net dynEchoBitsPort (dynDoublingAdv n NQ NR) :=
  ⟨(Nonempty.some (dynDoublingAdv_isPPT n net)).exists_steady_of_subsingleton
      fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩⟩

/-- Strict-PPT feedback environment feeding `[true]` back through the control port `κ + 1` times. -/
@[expose] def dynFeedbackEnv (n : ℕ) (In Out : Type) :
    Environment n In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

/-- `dynFeedbackEnv` is strict PPT over any party port and `dynEchoBitsPort`. -/
theorem dynFeedbackEnv_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (dynFeedbackEnv n In Out).IsPPT party dynEchoBitsPort := by
  refine ((isOraclePPTOn_echoLoop (count := fun e => e.secParam + 1) (by fun_prop) id id .id' .id'
    (fun _ => le_rfl)).map (ComputableInPolyTime.const true)).congr fun e _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [dynFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [id_map, id_eq, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem not_polyCap_of_doubling {ιI : Type} {I : ιI → Type} {n : ℕ}
    {In Out Q R : Type} (iI : WordInterface I) (iE : WordInterface (execSpec n In Out Q R))
    (mkQ : List Bool → Q) (mkR : List Bool → R) (getR : R → List Bool)
    (hget : ∀ w, getR (mkR w) = w)
    (hrep : ∀ w, (w ++ w).length ≤ (iE.reply (.inr (mkQ w)) (mkR (w ++ w))).length)
    {cap : EnvParam → ℕ} (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (M : ℕ → Machine I (execSpec n In Out Q R))
    (hM : ∀ κ w s, ∃ s', ((M κ).handle (.inr (mkQ w))).run s = pure (mkR (w ++ w), s'))
    (hfit : ∀ κ, ∀ s₀ ∈ (M κ).init.eval.support,
      RepliesFitOn (M κ) iI iE 0 (cap ⟨κ, 0, []⟩) (fun _ => (pure [] : StateT PUnit PMF _))
        (OracleComp.iterate (κ + 1) (fun u => getR <$> ProbOracleComp.query
          (spec := execSpec n In Out Q R) (.inr (mkQ u))) [true] >>= fun _ => pure true)
        s₀ PUnit.unit) : False := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  have hgrow : ∀ (K : Machine I (execSpec n In Out Q R)),
      (∀ w s, ∃ s', (K.handle (.inr (mkQ w))).run s = pure (mkR (w ++ w), s')) →
      ∀ k, 0 < k → ∀ w (s : K.State),
      RepliesFitOn K iI iE 0 (cap ⟨κ, 0, []⟩) (fun _ => (pure [] : StateT PUnit PMF _))
        (OracleComp.iterate k (fun u => getR <$> ProbOracleComp.query
          (spec := execSpec n In Out Q R) (.inr (mkQ u))) w >>= fun _ => pure true)
        s PUnit.unit → 2 ^ k * w.length ≤ cap ⟨κ, 0, []⟩ := by
    intro K hK k
    induction k with
    | zero => exact fun hk => absurd hk (Nat.lt_irrefl 0)
    | succ k ih =>
      intro _ w s hf
      rw [OracleComp.iterate_succ_bind, map_eq_bind_pure_comp, bind_assoc, bind_assoc] at hf
      cases hf with
      | query fits next =>
        obtain ⟨s', hs'⟩ := hK w s
        have hmem : ((mkR (w ++ w), s'), PUnit.unit) ∈ (ProbOracleComp.runWith
            (fun _ => (pure [] : StateT PUnit PMF _))
            (ProbOracleComp.lowerWith iI 0 ((K.handle (.inr (mkQ w))).run s))
            PUnit.unit).support := by
          simpa only [hs', ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
            ProbOracleComp.runWith_pure] using (PMF.mem_support_pure_iff _ _).mpr rfl
        have hlen := (hrep w).trans (fits _ hmem)
        rcases k.eq_zero_or_pos with rfl | hk
        · simpa [two_mul] using hlen
        · have hn : RepliesFitOn K iI iE 0 (cap ⟨κ, 0, []⟩)
              (fun _ => (pure [] : StateT PUnit PMF _))
              (OracleComp.iterate k (fun u => getR <$> ProbOracleComp.query
                (spec := execSpec n In Out Q R) (.inr (mkQ u))) (getR (mkR (w ++ w))) >>=
                fun _ => pure true) s' PUnit.unit := next _ hmem
          rw [hget] at hn
          have h := ih hk (w ++ w) s' hn
          rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
  obtain ⟨s₀, hs₀⟩ := (M κ).init.eval.support_nonempty
  have h := hgrow (M κ) (hM κ) (κ + 1) κ.succ_pos [true] s₀ (hfit κ s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Any adversary doubling every control word violates `AdversaryCap` against `dynFeedbackEnv`. -/
theorem not_adversaryCap_dynFeedbackEnv {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    {T : Adversary n (List Bool) (List Bool) NQ NR} (C : Finset (Fin n))
    (hT : ∀ κ w s, ∃ s', ((T κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ AdversaryCap party net dynEchoBitsPort T C (dynFeedbackEnv n In Out) := by
  rintro ⟨cap, hcap, hreach⟩
  refine not_polyCap_of_doubling (WordInterface.exec party net)
    (WordInterface.exec party dynEchoBitsPort) id id id (fun _ => rfl) (fun _ => le_rfl) hcap
    (fun κ => liftAdversary (T κ C)) (fun κ w s => ?_) fun κ s₀ hs₀ => ?_
  · obtain ⟨s', hs'⟩ := hT κ w s
    refine ⟨s', ?_⟩
    simp only [liftAdversary, Machine.liftRight, StateT.run, id_eq] at hs' ⊢
    rw [hs', Machine.liftRightProgram_pure]
  · simpa only [id_map, id_eq, dynFeedbackEnv] using
      hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀

/-- Sharp `#10521` echo-doubling separation: `Profile.all` admits `(dynDoublingAdv, dynFeedbackEnv)`
and `dynDoublingAdv` is eligible in both `execCut` source profiles, yet `dynComposeExecCutSource`
and `dynComposeExecCutTarget` reject it (including under `compSim (dynHybridSimWord S)`). -/
theorem dynCompose_echoDoubling_separation {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₁ : WordPort NQ₁ NR₁) (nq₂ : WordPort NQ₂ NR₂)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁))
    (F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂))
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) (C : Finset (Fin n)) :
    let outer₁ := dynOuterNetPort dSID party net subParty nq₁
    let A₁ := dynDoublingAdv n (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
    let A₂ := dynDoublingAdv n (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))
    let Z := dynFeedbackEnv n In Out
    (Profile.all outer₁).Eligible dynEchoBitsPort A₁ ∧
      (Profile.all outer₁).Tests party dynEchoBitsPort A₁ C Z ∧
      (dynComposeExecCutSource dSID party net subParty nq₁ dynEchoBitsPort X).Eligible
        dynEchoBitsPort A₁ ∧
      (dynComposeSteadyExecCutSource dSID party net subParty nq₁ dynEchoBitsPort X).Eligible
        dynEchoBitsPort A₁ ∧
      ¬ (dynComposeExecCutSource dSID party net subParty nq₁ dynEchoBitsPort X).Tests
        party dynEchoBitsPort A₁ C Z ∧
      ¬ (dynComposeExecCutTarget dSID party net subParty nq₂ dynEchoBitsPort F).Tests
        party dynEchoBitsPort A₂ C Z ∧
      ¬ (dynComposeExecCutTarget dSID party net subParty nq₂ dynEchoBitsPort F).Tests
        party dynEchoBitsPort (compSim (dynHybridSimWord S) A₁) C Z := by
  have hA₁ := dynDoublingAdv_isPPT n (dynOuterNetPort dSID party net subParty nq₁)
  have hst := dynDoublingAdv_steady n (dynOuterNetPort dSID party net subParty nq₁)
  exact ⟨⟨hA₁, trivial⟩, ⟨dynFeedbackEnv_isPPT party, trivial⟩,
    ⟨hA₁, hst.requestCostBounded⟩, ⟨hA₁, hst⟩,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv party _ C (fun _ _ _ => ⟨_, rfl⟩) hc,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv party _ C (fun _ _ _ => ⟨_, rfl⟩) hc,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv party _
      (T := compSim (dynHybridSimWord S) (dynDoublingAdv n _ _)) C
      (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hc⟩

end EchoDoubling

/-! ### 2. Concrete `SID = ℕ` multi-session instantiation and unbounded-session separations -/

section ConcreteMultiSID

/-- Single-party `ℕ → Option Bool` word port (unary SID input, Boolean output). -/
abbrev dynForwardPartyPort : WordPort (Fin 1 × ℕ) (Option Bool) :=
  WordPort.party (WordPort.ofDecoder Decoder.unary Decoder.bool)

/-- Routed outer network port for `composeDyn dynForwardProto` over `Unit` network ports. -/
noncomputable abbrev dynForwardOuterPort :=
  dynOuterNetPort Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort

/-- Single-party Bernoulli-initialized subroutine sampling `ProbComp.sampleZeroCoin (L κ)` once at
session initialization (reusing `coinOutputProto`). -/
noncomputable abbrev dynBernInitProto (L : ℕ → ℕ) : Protocol 1 Unit Bool Unit Unit :=
  fun κ C => coinOutputProto (ProbComp.sampleZeroCoin (L κ)) κ C

/-- Stateless dynamic-SID forwarding hybrid routing party query `(i, sid)` to session `sid`. -/
@[expose] def dynForwardProto : DynHybridProtocol ℕ 1 ℕ Bool Unit Unit Unit Bool := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit
    handle := fun q _ => match q with
      | .inl (i, sid) => (fun r => (r, PUnit.unit)) <$>
          ProbOracleComp.query (spec := dynPartySpec ℕ 1 Unit Bool) ⟨sid, i, ()⟩
      | .inr () => pure ((), PUnit.unit) }

/-- `dynForwardProto` makes at most `1` subroutine call per activation. -/
theorem dynForwardProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dynForwardProto κ C).IsBounded 1 :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1), fun q _ => by
    rcases q with ⟨_, _⟩ | ⟨⟩
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)⟩

/-- Unconditional single-session bound `≤ 1 / 2 ^ L κ` between `dynBernInitProto L` and
`falseStepProto` against `dummyAdversary` for every `C` and (possibly unbounded) `D`. -/
theorem advantage_dynBernInitProto_falseStepProto_le (L : ℕ → ℕ) (C : Finset (Fin 1))
    (D : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
    (κ : ℕ) (z : List Bool) :
    advantage (dynBernInitProto L) falseStepProto (dummyAdversary 1 _ _) (dummyAdversary 1 _ _)
      C D κ z ≤ (1 : ℝ≥0) / 2 ^ L κ := by
  have hrep : (exec falseStepProto (dummyAdversary 1 _ _) C D κ z).eval =
      (exec (falseInitProto (In := Unit) (NQ := Unit)) (dummyAdversary 1 _ _) C D κ z).eval :=
    eval_exec_eq_of_protocol_represent falseStepProto falseInitProto _ C D κ z (fun _ => false)
      (by simp [falseStepProto, falseInitProto, coinOutputProto])
      (fun q _ => by
        rcases q with _ | _ <;>
          simp [falseStepProto, falseInitProto, coinOutputProto, StateT.run])
  change Game.advantage _ (exec falseStepProto _ C D κ z).eval ≤ _
  rw [hrep, exec_dummyAdversary, exec_dummyAdversary, SSP.eval_run_eq_runWith,
    SSP.eval_run_eq_runWith]
  have hcl : CloseTo (ProbComp.sampleZeroCoin (L κ)).eval (PMF.pure false)
      (((1 : ℝ≥0) / 2 ^ L κ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using ProbComp.closeTo_eval_sampleZeroCoin_pure_false (L κ)
  exact Game.advantage_bind_le_of_closeTo hcl fun s =>
    (ProbOracleComp.runWith (fun q st => Machine.closeEval
      (((corruptRouter C (coinOutputProto (In := Unit) (NQ := Unit)
        (pure false) κ C)).handle q).run st)) (D κ z) s).map Prod.fst

/-- Explicit constant `DynComposeReplyCaps` for `(dynForwardProto, dynBernInitProto L,
falseStepProto, dummyAdversary)`. -/
theorem dynForward_bernInit_replyCaps (L : ℕ → ℕ) :
    DynComposeReplyCaps Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort unitPort
      dynForwardProto (dynBernInitProto L) falseStepProto (dummyAdversary 1 _ _)
      (fun _ => 2) (fun _ => 2) (fun _ => 9) (fun _ => 11) (fun _ => 11) := by
  have hopt : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 2 := by
    rintro (_ | _ | _) <;> decide
  have hu : (encUnit ()).length ≤ 2 := by decide
  have hcap : dynComposeReplyCap dynForwardPartyPort unitPartyPort
      (fun _ => 2) (fun _ => 2) 0 ≤ 9 := by
    dsimp only [dynComposeReplyCap]
    decide
  refine ⟨fun _ _ q _ x _ => match q with | .inl _ => hopt x.1 | .inr _ => hu,
    fun _ _ q _ x _ => match q with | .inl _ => hopt x.1 | .inr _ => hu,
    fun _ _ q _ x _ => match q with | .inl _ => hopt x.1 | .inr _ => hu,
    (Machine.repliesWithin_id _ _).mono fun _ => hcap,
    fun _ => max_le (hcap.trans (Nat.le_add_right 9 2)) le_rfl,
    fun _ => hcap.trans (Nat.le_add_right 9 2)⟩

/-- Concrete `RuntimeBudget` `Profile.execCut` emulation for `composeDyn dynForwardProto` over
`dynBernInitProto L` and `falseStepProto` (infinite `SID = ℕ`). -/
theorem dynForward_bernInit_execCut_concreteEmulates_runtime {Q R : Type}
    (control : WordPort Q R) (L qA : ℕ → ℕ) :
    ConcreteEmulates
      (dynComposeExecCutRuntimeSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort
        unitPort control qA (fun _ => 11) (fun _ => 11)
        (composeDyn dynForwardProto (dynBernInitProto L)))
      (dynComposeExecCutRuntimeTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort
        unitPort control (fun _ => 11) (composeDyn dynForwardProto falseStepProto))
      (composeDyn dynForwardProto (dynBernInitProto L))
      (composeDyn dynForwardProto falseStepProto) (fun _ b => b)
      (fun κ b => ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) 1 + 1 : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ L κ)) :=
  composeDyn_execCut_concreteEmulates_runtime_of_uniform Decoder.unary dynForwardProto_isBounded
    (Adversary.isPPT_dummyAdversary 1 _) (Machine.isReplyBounded_id _)
    (dynForward_bernInit_replyCaps L) (.const _) (fun _ => le_rfl)
    (advantage_dynBernInitProto_falseStepProto_le L)

/-- Asymptotic `Profile.execCut` emulation for `composeDyn dynForwardProto (dynBernInitProto L)`
against `composeDyn dynForwardProto falseStepProto` whenever `1 / 2 ^ L κ` is negligible. -/
theorem dynForward_bernInit_execCut_emulatesOn {Q R : Type} (control : WordPort Q R)
    {L : ℕ → ℕ} (hL : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ L κ)) :
    EmulatesOn dynForwardPartyPort control
      (dynComposeExecCutSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort
        control (composeDyn dynForwardProto (dynBernInitProto L)))
      (dynComposeExecCutTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort
        control (composeDyn dynForwardProto falseStepProto))
      (composeDyn dynForwardProto (dynBernInitProto L))
      (composeDyn dynForwardProto falseStepProto) :=
  composeDyn_execCut_emulatesOn_of_uniform Decoder.unary dynForwardProto_isBounded (.const 1) hL
    (Adversary.isPPT_dummyAdversary 1 _) (Machine.isReplyBounded_id _)
    (dynForward_bernInit_replyCaps L).hybrid (dynForward_bernInit_replyCaps L).ideal
    (.const _) (advantage_dynBernInitProto_falseStepProto_le L) control

/-- Poll `m` distinct honest sessions `0, ..., m - 1` of party `0` and return their Boolean OR. -/
@[expose] def dynPollSessions {Q R : Type} (m : ℕ) :
    ProbOracleComp (execSpec 1 ℕ Bool Q R) Bool :=
  Prod.snd <$> OracleComp.iterate m (fun st : ℕ × Bool =>
    (fun r : Option Bool => (st.1 + 1, st.2 || r.getD false)) <$>
      ProbOracleComp.query (spec := execSpec 1 ℕ Bool Q R) (.inl (0, st.1))) (0, false)

/-- Environment polling `m κ` distinct honest sessions `0, ..., m κ - 1`. -/
@[expose] def dynPollEnv {Q R : Type} (m : ℕ → ℕ) : Environment 1 ℕ Bool Q R :=
  fun κ _ => dynPollSessions (m κ)

private theorem isOraclePPTOn_dynPollSessions {α Q R : Type} {encA : α ↪ List Bool}
    (control : WordPort Q R) {param : α → EnvParam} {count : α → ℕ}
    (hparam : ComputableInPolyTime param encA encEnvParam)
    (hcount : ComputableInPolyTime count encA encUnary) :
    IsOraclePPTOn (Operation := Unit ⊕ Unit) encA encBool (fun a =>
      ProbOracleComp.lowerWith (WordInterface.exec dynForwardPartyPort control)
        (param a).replyBound (dynPollSessions (Q := Q) (R := R) (count a))) := by
  let encSt : ℕ × Bool ↪ List Bool := encProd encUnary encBool
  let mkQ (x : α × (ℕ × Bool)) : List Bool := dynForwardPartyPort.query (0, Prod.fst x.2)
  let upd (x : α × (ℕ × Bool)) (u : List Bool) : ℕ × Bool :=
    (Prod.fst x.2 + 1, Prod.snd x.2 || (dynForwardPartyPort.replyDecoder.decode u).getD false)
  have hq : ComputableInPolyTime mkQ (encProd encA encSt) encBits := by
    realize_ppt [mkQ, encSt, dynForwardPartyPort, WordPort.party, WordPort.ofDecoder]
  have hlim : ComputableInPolyTime (fun x : α × (ℕ × Bool) => (param x.1).replyBound)
      (encProd encA encSt) encUnary := by
    have := hparam.comp (.fst encA encSt)
    realize_ppt
  have hupd : ComputableInPolyTime (fun p : (α × (ℕ × Bool)) × List Bool => upd p.1 p.2)
      (encProd (encProd encA encSt) encBits) encSt := by
    have := dynForwardPartyPort.replyDecoder.computableInPolyTime
    realize_ppt [upd, encSt]
  have hstep := (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit) hq hlim).map_with hupd
  let step (a : α) (st : ℕ × Bool) : FunctionOracleComp (Unit ⊕ Unit) (ℕ × Bool) :=
    upd (a, st) <$> (List.take (param a).replyBound <$>
      ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        (Sum.inl (), mkQ (a, st)))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) (growth := fun _ => 2)
    hcount (.const (0, false)) hstep (.const 2) fun _ st _ hnext => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      dsimp only [upd, encSt]
      enc_len
  refine (hloop.map (.snd encUnary encBool)).congr fun a _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [dynPollSessions, ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (Prod.snd <$> ·)
    (congrArg (fun f => OracleComp.iterate (count a) f (0, false)) (funext fun st => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

/-- `dynPollEnv m` is strict PPT whenever `m` is unary polynomial-time computable. -/
theorem dynPollEnv_isPPT {Q R : Type} (control : WordPort Q R) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) :
    (dynPollEnv (Q := Q) (R := R) m).IsPPT dynForwardPartyPort control :=
  isOraclePPTOn_dynPollSessions control (by fun_prop) (hm.comp (by fun_prop))

private theorem runWith_dynPoll_real_false {Q R : Type} (L : ℕ → ℕ)
    (A : ExecAdversary 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) Q R) (κ k start : ℕ) (acc : Bool)
    (s : (execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅).State)
    (sA : (A κ ∅).State) (tbl : ℕ → Option Bool) (hs : s = (sA, (PUnit.unit, tbl)))
    (hfresh : ∀ j, start ≤ j → tbl j = none) :
    ((ProbOracleComp.runWith (fun q st => Machine.closeEval
        (((execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅).handle q).run st))
      (OracleComp.iterate k (fun st : ℕ × Bool =>
        (fun r : Option Bool => (st.1 + 1, st.2 || r.getD false)) <$>
          ProbOracleComp.query (spec := execSpec 1 ℕ Bool Q R) (.inl (0, st.1))) (start, acc))
      s).map fun x => Prod.snd x.1) false =
      if acc then 0 else (((1 - (1 : ℝ≥0) / 2 ^ L κ) ^ k : ℝ≥0) : ℝ≥0∞) := by
  induction k generalizing start acc s tbl with
  | zero =>
    rw [OracleComp.iterate, ProbOracleComp.runWith_pure, PMF.pure_map]
    cases acc <;> simp
  | succ k ih =>
    let nxt (b : Bool) :
        (execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅).State :=
      (sA, (PUnit.unit, Function.update tbl start (some b)))
    have hstep : Machine.closeEval
        (((execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅).handle
          (.inl (0, start))).run s) =
        (ProbComp.sampleZeroCoin (L κ)).eval.map fun b => (some b, nxt b) := by
      rw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), hs]
      change Machine.closeEval ((fun p : Option Bool × (PUnit × (ℕ → Option Bool)) =>
          (p.1, (sA, p.2))) <$> (Equiv.prodAssoc _ _ _ <$>
            (dynSessionRouter ∅ (dynBernInitProto L κ ∅)).runFrom
              ((fun r => (r, PUnit.unit)) <$> ProbOracleComp.query (start, Sum.inl (0, ())))
              tbl)) = _
      simp only [Machine.runFrom_map, Machine.runFrom_query, dynSessionRouter, SSP.parFinLazy,
        corruptRouter, dynBernInitProto, coinOutputProto, StateT.run, hfresh start le_rfl,
        Finset.notMem_empty, ↓reduceIte, Machine.closeEval_map, Machine.closeEval_bind,
        Machine.closeEval_sample, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map,
        PMF.pure_bind, nxt]
      rfl
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, hstep, PMF.map_bind, PMF.bind_map, PMF.bind_map,
      PMF.bind_apply, tsum_bool]
    have hfr (b : Bool) (j : ℕ) (hj : start + 1 ≤ j) :
        Function.update tbl start (some b) j = none := by
      rw [Function.update_of_ne (by omega)]
      exact hfresh j (by omega)
    dsimp only [Function.comp_apply, Prod.map, id_eq, Option.getD_some]
    rw [ih (start + 1) (acc || false) (nxt false) _ rfl (hfr false),
      ih (start + 1) (acc || true) (nxt true) _ rfl (hfr true)]
    cases acc with
    | true => simp
    | false => simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
        ProbComp.eval_sampleZeroCoin_false, pow_succ', ENNReal.coe_mul]

private theorem runWith_dynPoll_ideal_eq {Q R : Type}
    (S : ExecAdversary 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) Q R) (κ k start : ℕ)
    (s : (execMachine (composeDyn dynForwardProto falseStepProto) S κ ∅).State) :
    (ProbOracleComp.runWith (fun q st => Machine.closeEval
        (((execMachine (composeDyn dynForwardProto falseStepProto) S κ ∅).handle q).run st))
      (OracleComp.iterate k (fun st : ℕ × Bool =>
        (fun r : Option Bool => (st.1 + 1, st.2 || r.getD false)) <$>
          ProbOracleComp.query (spec := execSpec 1 ℕ Bool Q R) (.inl (0, st.1))) (start, false))
      s).map (fun x => Prod.snd x.1) = PMF.pure false := by
  induction k generalizing start s with
  | zero =>
    rw [OracleComp.iterate, ProbOracleComp.runWith_pure, PMF.pure_map]
  | succ k ih =>
    have hstep : ∃ s' : (execMachine (composeDyn dynForwardProto falseStepProto) S κ ∅).State,
        Machine.closeEval (((execMachine (composeDyn dynForwardProto falseStepProto) S κ ∅).handle
          (.inl (0, start))).run s) = PMF.pure (some false, s') := by
      rw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
      rcases s with ⟨sS, ⟨⟨⟩, tbl⟩⟩
      refine ⟨(sS, (PUnit.unit, Function.update tbl start (some ()))), ?_⟩
      change Machine.closeEval ((fun p : Option Bool × (PUnit × (ℕ → Option Unit)) =>
          (p.1, (sS, p.2))) <$> (Equiv.prodAssoc _ _ _ <$>
            (dynSessionRouter ∅ (falseStepProto κ ∅)).runFrom
              ((fun r => (r, PUnit.unit)) <$> ProbOracleComp.query (start, Sum.inl (0, ())))
              tbl)) = _
      rw [Machine.runFrom_map, Machine.runFrom_query]
      cases h : tbl start with
      | none =>
        simp only [dynSessionRouter, SSP.parFinLazy, corruptRouter, falseStepProto, StateT.run, h,
          Finset.notMem_empty, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind, map_pure,
          Machine.closeEval_pure]
        rfl
      | some u =>
        cases u
        simp only [dynSessionRouter, SSP.parFinLazy, corruptRouter, falseStepProto, StateT.run, h,
          Finset.notMem_empty, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind, map_pure,
          Machine.closeEval_pure]
        rfl
    obtain ⟨s', hs'⟩ := hstep
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, hs', PMF.pure_map, PMF.pure_bind]
    exact ih (start + 1) s'

private theorem advantage_eq_one_sub_of_false {g : Game} {p : ℝ≥0} (hf : g false = (p : ℝ≥0∞)) :
    Game.advantage g (PMF.pure false) = 1 - p := by
  have hsum := Probability.PMF.apply_true_add_apply_false g
  rw [hf] at hsum
  have ht : g true = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum, ENNReal.coe_sub, ENNReal.coe_one]
  simp [Game.advantage, Game.succProbability, ht]

private theorem half_le_one_sub_pow_two_pow {κ m : ℕ} (hm : 2 ^ κ ≤ m) :
    (1 / 2 : ℝ≥0) ≤ 1 - (1 - (1 : ℝ≥0) / 2 ^ κ) ^ m := by
  have hp1 : (1 : ℝ≥0) / 2 ^ κ ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
  have hle_m : (1 - (1 : ℝ≥0) / 2 ^ κ) ^ m ≤ (1 - (1 : ℝ≥0) / 2 ^ κ) ^ (2 ^ κ) :=
    pow_le_pow_of_le_one (by positivity) tsub_le_self hm
  have hpow : (1 - (1 : ℝ≥0) / 2 ^ κ) ^ (2 ^ κ) ≤ 1 / 2 := by
    refine NNReal.coe_le_coe.mp ?_
    push_cast [NNReal.coe_sub hp1]
    have hmul : (2 ^ κ : ℕ) * ((1 : ℝ) / 2 ^ κ) = 1 := by
      push_cast
      exact mul_one_div_cancel (pow_ne_zero κ two_ne_zero)
    have h1 : (1 - (1 : ℝ) / 2 ^ κ) ^ (2 ^ κ) ≤ Real.exp (-1) :=
      Real.one_sub_pow_le_exp (by exact_mod_cast hp1) (by rw [hmul])
    linarith [Real.exp_neg_le_one_sub_add_sq_div_two (x := 1) zero_le_one]
  exact le_tsub_of_add_le_right (calc
    (1 / 2 : ℝ≥0) + (1 - 1 / 2 ^ κ) ^ m ≤ 1 / 2 + 1 / 2 := add_le_add le_rfl (hle_m.trans hpow)
    _ = 1 := by norm_num)

/-- Exact multi-SID advantage of `dynPollEnv m` at `C = ∅` against every simulator `S`:
`1 - (1 - 1 / 2 ^ L κ) ^ m κ`, witnessing independent execution of `m κ` distinct SIDs. -/
theorem advantage_dynForward_bernInit_poll_eq {Q R : Type} (L m : ℕ → ℕ)
    (A S : ExecAdversary 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) Q R) (κ : ℕ) (z : List Bool) :
    advantage (composeDyn dynForwardProto (dynBernInitProto L))
      (composeDyn dynForwardProto falseStepProto) A S ∅ (dynPollEnv m) κ z =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L κ) ^ m κ := by
  have hreal : (exec (composeDyn dynForwardProto (dynBernInitProto L)) A ∅ (dynPollEnv m) κ z).eval
      false = (((1 - (1 : ℝ≥0) / 2 ^ L κ) ^ m κ : ℝ≥0) : ℝ≥0∞) := by
    change ((execMachine _ A κ ∅).run (dynPollSessions (m κ))).eval false = _
    rw [SSP.eval_run_eq_runWith, PMF.bind_apply]
    have hinit : ∀ s ∈ (execMachine (composeDyn dynForwardProto (dynBernInitProto L))
        A κ ∅).init.eval.support,
        ((ProbOracleComp.runWith (fun q st => Machine.closeEval
          (((execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅).handle q).run
            st)) (dynPollSessions (m κ)) s).map Prod.fst) false =
          (((1 - (1 : ℝ≥0) / 2 ^ L κ) ^ m κ : ℝ≥0) : ℝ≥0∞) := by
      intro s hs
      simp only [execMachine, Machine.comp, composeDyn, dynHybridWrap, hybridWrapWith,
        dynForwardProto, dynSessionRouter, SSP.parFinLazy, corruptRouter, liftAdversary,
        Machine.liftRight, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] at hs
      obtain ⟨sA, _, hs2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      have hsA : s = (sA, (PUnit.unit, fun _ => none)) := (PMF.mem_support_pure_iff _ _).mp hs2
      rw [dynPollSessions, ProbOracleComp.runWith_map, PMF.map_comp]
      simpa only [Function.comp_def, Prod.map_fst, Bool.false_eq_true, ↓reduceIte] using
        runWith_dynPoll_real_false L A κ (m κ) 0 false s sA (fun _ => none) hsA (fun _ _ => rfl)
    calc _ = ∑' s, (execMachine _ A κ ∅).init.eval s *
            (((1 - (1 : ℝ≥0) / 2 ^ L κ) ^ m κ : ℝ≥0) : ℝ≥0∞) :=
          tsum_congr fun s => by
            by_cases hs : (execMachine _ A κ ∅).init.eval s = 0
            · simp [hs]
            · rw [hinit s hs]
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hideal : (exec (composeDyn dynForwardProto falseStepProto) S ∅ (dynPollEnv m) κ z).eval =
      PMF.pure false := by
    change ((execMachine _ S κ ∅).run (dynPollSessions (m κ))).eval = _
    rw [SSP.eval_run_eq_runWith]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    rw [dynPollSessions, ProbOracleComp.runWith_map, PMF.map_comp]
    exact runWith_dynPoll_ideal_eq S κ (m κ) 0 s
  change Game.advantage _ (exec _ S ∅ _ κ z).eval = _
  rw [hideal]
  exact advantage_eq_one_sub_of_false hreal

/-- Linear session-factor tightness on `dynComposeExecCutRuntimeSource`: for every `k` and `c < k`,
some `L` refutes every `ConcreteWitness` with constant error `c * (1 / 2 ^ L)`. -/
theorem not_concreteWitness_dynForward_bernInit_factor_lt {k : ℕ} {c : ℝ≥0} (hc : c < k) :
    ∃ L : ℕ, ∀ (t : ConcreteProfile 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
        (Unit ⊕ RoutedNetR Bool Unit) (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) RuntimeBudget)
      (S : ExecAdversary 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
        (Unit ⊕ RoutedNetR Bool Unit) (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (Φ : ℕ → RuntimeBudget → RuntimeBudget),
      ¬ ConcreteWitness (dynComposeExecCutRuntimeSource Decoder.unary dynForwardPartyPort unitPort
          unitPartyPort unitPort dynForwardOuterPort (fun _ => 1) (fun _ => 11) (fun _ => 11)
          (composeDyn dynForwardProto (dynBernInitProto (fun _ => L))))
        t (composeDyn dynForwardProto (dynBernInitProto (fun _ => L)))
        (composeDyn dynForwardProto falseStepProto) (dummyAdversary 1 _ _) S Φ
        (fun _ _ => c * ((1 : ℝ≥0) / 2 ^ L)) := by
  obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  refine ⟨L, fun _ S _ w => ?_⟩
  obtain ⟨budget, _, hrc, hwr⟩ := exists_polyRuntimeSchedule
    (dynPollEnv_isPPT dynForwardOuterPort (ComputableInPolyTime.const k))
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn (fun _ => 11) (.const 11)
  have hcap := ((dynForward_bernInit_replyCaps (fun _ => L)).execCap_compSim (.const _)
    (Machine.isReplyBounded_id _) (adversaryCap_dummy dynForwardPartyPort dynForwardOuterPort ∅
      (dynPollEnv (fun _ => k)))).1
  have hbd := w.bound 0 (budget 0) ∅ (dynPollEnv (fun _ => k)) (fun _ => pure [])
    ⟨hcap, hrc 0, hwr 0⟩
  simp only [sampled, ProbComp.eval_pure, PMF.pure_bind] at hbd
  exact not_lt_of_ge ((advantage_dynForward_bernInit_poll_eq (fun _ => L) (fun _ => k)
    (dummyAdversary 1 _ _) S 0 []) ▸ hbd) hL

/-- Unbounded-session polling separation: for `2 ^ κ ≤ m κ`, `dynPollEnv m` satisfies `ExecCap` on
both endpoints against `dummyAdversary`, yet achieves advantage `≥ 1 / 2` (so `¬ Close`) against
every simulator `S`, and is therefore not `IsPPT`. -/
theorem dynForward_bernInit_unbounded_poll_separation {m : ℕ → ℕ} (hm : ∀ κ, 2 ^ κ ≤ m κ) :
    let X := composeDyn dynForwardProto (dynBernInitProto id)
    let F := composeDyn dynForwardProto falseStepProto
    let netP := WordPort.dynNet Decoder.unary unitPort (WordPort.sum unitPartyPort unitPort)
    let D := dummyAdversary 1 _ _
    let Z : Environment 1 ℕ Bool _ _ := dynPollEnv m
    ExecCap dynForwardPartyPort netP dynForwardOuterPort X D ∅ Z ∧
      ExecCap dynForwardPartyPort netP dynForwardOuterPort F D ∅ Z ∧
      (∀ S, (∀ κ z, (1 / 2 : ℝ≥0) ≤ advantage X F D S ∅ Z κ z) ∧
        ¬ Close (exec X D ∅ Z) (exec F S ∅ Z)) ∧
      ¬ Z.IsPPT dynForwardPartyPort dynForwardOuterPort := by
  have hc := dynForward_bernInit_replyCaps id
  have hcapX : ExecCap dynForwardPartyPort _ dynForwardOuterPort
      (composeDyn dynForwardProto (dynBernInitProto id)) (dummyAdversary 1 _ _) ∅ (dynPollEnv m) :=
    ⟨adversaryCap_dummy _ _ _ _,
      protocolCap_composeDyn_of_repliesWithin Decoder.unary hc.hybrid hc.real (.const _) _ ∅ _⟩
  have hcapF : ExecCap dynForwardPartyPort _ dynForwardOuterPort
      (composeDyn dynForwardProto falseStepProto) (dummyAdversary 1 _ _) ∅ (dynPollEnv m) :=
    ⟨adversaryCap_dummy _ _ _ _,
      protocolCap_composeDyn_of_repliesWithin Decoder.unary hc.hybrid hc.ideal (.const _) _ ∅ _⟩
  have hsep : ∀ S, (∀ κ z, (1 / 2 : ℝ≥0) ≤ advantage
        (composeDyn dynForwardProto (dynBernInitProto id))
        (composeDyn dynForwardProto falseStepProto) (dummyAdversary 1 _ _) S ∅ (dynPollEnv m) κ z) ∧
      ¬ Close (exec (composeDyn dynForwardProto (dynBernInitProto id)) (dummyAdversary 1 _ _) ∅
          (dynPollEnv m)) (exec (composeDyn dynForwardProto falseStepProto) S ∅ (dynPollEnv m)) :=
    fun S => by
      have hge (κ : ℕ) (z : List Bool) : (1 / 2 : ℝ≥0) ≤
          advantage (composeDyn dynForwardProto (dynBernInitProto id))
            (composeDyn dynForwardProto falseStepProto) (dummyAdversary 1 _ _) S ∅
            (dynPollEnv m) κ z := by
        rw [advantage_dynForward_bernInit_poll_eq]
        exact half_le_one_sub_pow_two_pow (hm κ)
      refine ⟨hge, fun hcl => not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_⟩
      exact negligible_of_le (hcl (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn)
        fun κ => by
          simpa only [sampled, ProbComp.eval_pure, PMF.pure_bind, advantage] using hge κ []
  refine ⟨hcapX, hcapF, hsep, fun hZ => ?_⟩
  obtain ⟨S, hw⟩ := dynForward_bernInit_execCut_emulatesOn dynForwardOuterPort
    negligible_one_div_two_pow _ (dynComposeExecCutSource_eligible_dummy _ _ _ _ _ _)
  exact (hsep S).2 (hw.close ∅ (dynPollEnv m) ⟨hZ, hcapX⟩)

/-- Strict-PPT echo-then-spawn environment: echoes `[true]` `κ` times through the control port to
obtain `w`, then polls `w.length` distinct honest sessions (`2 ^ κ` against `dynDoublingAdv`). -/
@[expose] def dynEchoSpawnEnv : Environment 1 ℕ Bool (List Bool) (List Bool) := fun κ _ => do
  let w ← OracleComp.iterate κ
    (fun u => ProbOracleComp.query (spec := execSpec 1 ℕ Bool (List Bool) (List Bool)) (.inr u))
    [true]
  dynPollSessions w.length

/-- `dynEchoSpawnEnv` is strict PPT over `dynForwardPartyPort` and `dynEchoBitsPort`. -/
theorem dynEchoSpawnEnv_isPPT : dynEchoSpawnEnv.IsPPT dynForwardPartyPort dynEchoBitsPort := by
  have hloop := isOraclePPTOn_echoLoop (count := fun e => e.secParam) (by fun_prop) id id .id' .id'
    (fun _ => le_rfl)
  have hpoll := isOraclePPTOn_dynPollSessions (α := EnvParam × List Bool)
    (encA := encProd encEnvParam encBits) dynEchoBitsPort (param := Prod.fst)
    (count := fun x => x.2.length) (.fst encEnvParam encBits) (by realize_ppt)
  refine (hloop.bind_with (second := fun e w =>
      ProbOracleComp.lowerWith (WordInterface.exec dynForwardPartyPort dynEchoBitsPort)
        e.replyBound (dynPollSessions w.length)) hpoll).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [dynEchoSpawnEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  refine congrArg (fun x => x >>= fun w : List Bool =>
    ProbOracleComp.simulate
      ((WordInterface.exec dynForwardPartyPort dynEchoBitsPort).lowerQuery e.replyBound)
      (dynPollSessions w.length)) ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun f => OracleComp.iterate e.secParam f [true]) (funext fun w => ?_)
  rw [id_map, id_eq, ← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

/-- Against `dynDoublingAdv` and every simulator `S` at `C = ∅`, `dynEchoSpawnEnv` achieves exact
advantage `1 - (1 - 1 / 2 ^ L κ) ^ (2 ^ κ)`. -/
theorem advantage_dynForward_bernInit_echoSpawn_eq (L : ℕ → ℕ)
    (S : ExecAdversary 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) (List Bool) (List Bool)) (κ : ℕ) (z : List Bool) :
    advantage (composeDyn dynForwardProto (dynBernInitProto L))
      (composeDyn dynForwardProto falseStepProto) (dynDoublingAdv 1 _ _) S ∅
      dynEchoSpawnEnv κ z = 1 - (1 - (1 : ℝ≥0) / 2 ^ L κ) ^ (2 ^ κ) := by
  let A := dynDoublingAdv 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
  let M := execMachine (composeDyn dynForwardProto (dynBernInitProto L)) A κ ∅
  let s0 : M.State := (PUnit.unit, (PUnit.unit, fun _ => none))
  have hecho : ∀ k (w : List Bool), ∃ w' : List Bool, w'.length = 2 ^ k * w.length ∧
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st))
        (OracleComp.iterate k (fun u =>
          ProbOracleComp.query (spec := execSpec 1 ℕ Bool (List Bool) (List Bool)) (.inr u)) w)
        s0 = PMF.pure (w', s0) := by
    intro k
    induction k with
    | zero => exact fun w => ⟨w, by simp, by rw [OracleComp.iterate, ProbOracleComp.runWith_pure]⟩
    | succ k ih =>
      intro w
      obtain ⟨w', hlen, hrun⟩ := ih (w ++ w)
      refine ⟨w', by rw [hlen, List.length_append, ← two_mul, ← mul_assoc, ← pow_succ], ?_⟩
      have hq : Machine.closeEval ((M.handle (.inr w)).run s0) = PMF.pure (w ++ w, s0) := rfl
      rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        hq, PMF.pure_bind, hrun]
  obtain ⟨w', hw', hrun⟩ := hecho κ [true]
  have hreal : (exec (composeDyn dynForwardProto (dynBernInitProto L)) A ∅ dynEchoSpawnEnv κ z).eval
      false = (((1 - (1 : ℝ≥0) / 2 ^ L κ) ^ (2 ^ κ) : ℝ≥0) : ℝ≥0∞) := by
    change (M.run (dynEchoSpawnEnv κ z)).eval false = _
    have hinit : M.init.eval = PMF.pure s0 := by
      simp [M, s0, execMachine, Machine.comp, composeDyn, dynHybridWrap, hybridWrapWith,
        dynForwardProto, dynSessionRouter, SSP.parFinLazy, corruptRouter,
        liftAdversary, Machine.liftRight, A, dynDoublingAdv]
    rw [SSP.eval_run_eq_runWith, hinit, PMF.pure_bind, dynEchoSpawnEnv, ProbOracleComp.runWith_bind,
      hrun, PMF.pure_bind, dynPollSessions, ProbOracleComp.runWith_map, PMF.map_comp]
    simpa only [Function.comp_def, Prod.map_fst, M, Bool.false_eq_true, ↓reduceIte, hw',
      List.length_singleton, mul_one] using
      runWith_dynPoll_real_false L A κ w'.length 0 false s0 PUnit.unit
        (fun _ => none) rfl (fun _ _ => rfl)
  have hideal : (exec (composeDyn dynForwardProto falseStepProto) S ∅ dynEchoSpawnEnv κ z).eval =
      PMF.pure false := by
    change ((execMachine _ S κ ∅).run (dynEchoSpawnEnv κ z)).eval = _
    rw [SSP.eval_run_eq_runWith]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    rw [dynEchoSpawnEnv, ProbOracleComp.runWith_bind, PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun ⟨w, s₁⟩ => ?_)).trans (PMF.bind_const _ _)
    rw [dynPollSessions, ProbOracleComp.runWith_map, PMF.map_comp]
    exact runWith_dynPoll_ideal_eq S κ w.length 0 s₁
  change Game.advantage _ (exec _ S ∅ _ κ z).eval = _
  rw [hideal]
  exact advantage_eq_one_sub_of_false hreal

/-- Sharp `#10521` / `#6043` emulation separation: contrasting with
`dynForward_bernInit_execCut_emulatesOn`, no source profile admitting
`(dynDoublingAdv, dynEchoSpawnEnv)` at `C = ∅` — in particular neither `Profile.all` nor
`SteadyAdversaryAdmissible`-restricted `Profile.all` — satisfies `EmulatesOn` into any target `t`
on the exact same protocol pair. -/
theorem not_emulatesOn_profileAll_dynForward_bernInit
    (t : Profile 1 ℕ Bool (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) (List Bool) (List Bool)) :
    let X := composeDyn dynForwardProto (dynBernInitProto id)
    let F := composeDyn dynForwardProto falseStepProto
    (∀ p : Profile 1 ℕ Bool _ _ (List Bool) (List Bool),
      p.Eligible dynEchoBitsPort (dynDoublingAdv 1 _ _) →
      p.Tests dynForwardPartyPort dynEchoBitsPort (dynDoublingAdv 1 _ _) ∅ dynEchoSpawnEnv →
      ¬ EmulatesOn dynForwardPartyPort dynEchoBitsPort p t X F) ∧
      ¬ EmulatesOn dynForwardPartyPort dynEchoBitsPort (Profile.all dynForwardOuterPort) t X F ∧
      ¬ EmulatesOn dynForwardPartyPort dynEchoBitsPort
        { Profile.all dynForwardOuterPort with
          adversary := SteadyAdversaryAdmissible dynForwardOuterPort dynEchoBitsPort } t X F := by
  have hgen : ∀ p : Profile 1 ℕ Bool _ _ (List Bool) (List Bool),
      p.Eligible dynEchoBitsPort (dynDoublingAdv 1 _ _) →
      p.Tests dynForwardPartyPort dynEchoBitsPort (dynDoublingAdv 1 _ _) ∅ dynEchoSpawnEnv →
      ¬ EmulatesOn dynForwardPartyPort dynEchoBitsPort p t
        (composeDyn dynForwardProto (dynBernInitProto id))
        (composeDyn dynForwardProto falseStepProto) := fun _ hpA hpZ hem => by
    obtain ⟨S, hw⟩ := hem _ hpA
    refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) (negligible_of_le
      (hw.close ∅ dynEchoSpawnEnv hpZ (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn)
      fun κ => ?_)
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    change (1 / 2 : ℝ≥0) ≤ advantage _ _ _ S ∅ dynEchoSpawnEnv κ []
    rw [advantage_dynForward_bernInit_echoSpawn_eq]
    exact half_le_one_sub_pow_two_pow le_rfl
  have hA := dynDoublingAdv_isPPT 1 dynForwardOuterPort
  exact ⟨hgen, hgen _ ⟨hA, trivial⟩ ⟨dynEchoSpawnEnv_isPPT, trivial⟩,
    hgen _ ⟨hA, dynDoublingAdv_steady 1 dynForwardOuterPort⟩ ⟨dynEchoSpawnEnv_isPPT, trivial⟩⟩

end ConcreteMultiSID

/-! ### 3. Inline boundary, non-vacuity, and `ProtocolCap` separation witnesses -/

section BoundaryWitnesses

private noncomputable abbrev encProtoCall1 :=
  encHandlerCall (encPPTParam 1) (encFinite (Unit ⊕ Unit)) encBits

private noncomputable abbrev echoOuterPort :=
  dynOuterNetPort Decoder.unary dynForwardPartyPort unitPort unitPartyPort dynEchoBitsPort

private theorem fwdPartyIdx : ComputableInPolyTime
    (fun w => (dynForwardPartyPort.queryDecoder.decode w).1) encBits (encFinite (Fin 1)) :=
  WordPort.computable_partyIndex (n := 1) (WordPort.ofDecoder Decoder.unary Decoder.bool)

private theorem subPartyIdx : ComputableInPolyTime
    (fun w => (unitPartyPort.queryDecoder.decode w).1) encBits (encFinite (Fin 1)) :=
  WordPort.computable_partyIndex (n := 1)
    (⟨encUnit, Decoder.unit, encBool, Decoder.bool⟩ : WordPort Unit Bool)

private def fwdBudget (_ : PPTParam 1) (w : List Bool) : ℕ :=
  2 * w.length + (unitPartyPort.query (0, ())).length + 3

private theorem fwdBudget_poly : PolyBounded
    (fun x : PPTParam 1 × List Bool => (encProd (encPPTParam 1) encBits x).length)
    (fun x => fwdBudget x.1 x.2) :=
  (show ComputableInPolyTime (fun x : PPTParam 1 × List Bool => fwdBudget x.1 x.2)
    (encProd (encPPTParam 1) encBits) encUnary by realize_ppt [fwdBudget]).polyBounded

private theorem fwd_requestCost (p : PPTParam 1)
    (req : (WordInterface.protocol dynForwardPartyPort unitPort).Channel × List Bool) (s : PUnit) :
    OracleComp.IsCostBounded
      (WordInterface.net (WordPort.dynParty Decoder.unary unitPartyPort)).requestCost
      (((dynForwardProto p.secParam p.corrupted).handle
        ((WordInterface.protocol dynForwardPartyPort unitPort).decodeQuery req.1 req.2)).run s)
      (fwdBudget p req.2) := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query _).mono ?_)
    have hi : (dynForwardPartyPort.queryDecoder.decode w).1 = 0 := Subsingleton.elim _ _
    change (encProd encUnary unitPartyPort.query
      ((dynForwardPartyPort.queryDecoder.decode w).2,
        ((dynForwardPartyPort.queryDecoder.decode w).1, ()))).length + 1 ≤ fwdBudget p w
    rw [hi]
    have hsid : (dynForwardPartyPort.queryDecoder.decode w).2 ≤ w.length :=
      length_dropDelimited_le w
    dsimp only [fwdBudget]
    enc_len
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private theorem fwd_isPPT :
    dynForwardProto.IsPPT Decoder.unary dynForwardPartyPort unitPort unitPartyPort := by
  let q0 := unitPartyPort.query (0, ())
  let mkQ (x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool) : List Bool :=
    encProd encUnary encBits ((dynForwardPartyPort.queryDecoder.decode (Prod.fst x.2).2).2, q0)
  let normR (u : List Bool) : List Bool × List Bool :=
    (dynForwardPartyPort.reply (dynForwardPartyPort.replyDecoder.decode u), [])
  have hdec := dynForwardPartyPort.queryDecoder.computableInPolyTime
  have hrep := dynForwardPartyPort.replyDecoder.computableInPolyTime.encoding_comp
  have hinl : IsOraclePPTOn (Operation := Unit) encProtoCall1 (encProd encBits encBits)
      (fun x => normR <$> (List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mkQ x))) :=
    (IsOraclePPTOn.query_take () (by realize_ppt [mkQ, q0, encProtoCall1, encHandlerCall])
      (by realize_ppt [encProtoCall1, encHandlerCall])).map (by realize_ppt [normR])
  have hinr : IsOraclePPTOn (Operation := Unit) encProtoCall1 (encProd encBits encBits)
      (fun _ => pure (encUnit (), [])) := (ComputableInPolyTime.const _).isOraclePPTOn
  have hcond : ComputableInPolyTime
      (fun x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool => (Prod.fst x.2).1.isLeft)
      encProtoCall1 encBool := by realize_ppt [encProtoCall1, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (IsOraclePPTOn.cond hcond hinl hinr).congr fun ⟨p, ⟨ch, w⟩, _⟩ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        rcases ch with ⟨⟩ | ⟨⟩
        · simp only [Sum.isLeft_inl, ↓reduceIte, wordHandle, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, Functor.map_map, normR, mkQ, q0]
          generalize dynForwardPartyPort.queryDecoder.decode w = q
          rcases q with ⟨i, sid⟩
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl
        · rfl)
    normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem bernInitId_isPPT : (dynBernInitProto id).IsPPT unitPartyPort unitPort := by
  let bCodec : WordCodec Bool := ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
  have hinit : IsPPTOn (encPPTParam 1) encBits
      (fun p => encBool <$> ProbComp.sampleZeroCoin p.secParam) := by
    have hsec : ComputableInPolyTime (fun p : PPTParam 1 => p.secParam) (encPPTParam 1) encUnary :=
      by realize_ppt
    have hmap : ComputableInPolyTime (fun k : ℕ => encBool (k == 0)) encNat encBits := by polytime
    refine ((isPPTOn_sampleBinaryNat.preprocess hsec).map hmap).congr fun p => ?_
    have hcoin : ((· == 0) <$> ProbComp.sampleBinaryNat p.secParam).eval =
        (ProbComp.sampleZeroCoin p.secParam).eval := by
      have ht : ((· == 0) <$> ProbComp.sampleBinaryNat p.secParam).eval true =
          (1 : ℝ≥0∞) / 2 ^ p.secParam := by
        rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp, PMF.map_apply]
        refine (tsum_eq_single (0 : Fin (2 ^ p.secParam)) fun i hi => by simp [hi]).trans
          (by simp [PMF.uniformOfFintype_apply, one_div])
      have hf (q : PMF Bool) (hq : q true = (1 : ℝ≥0∞) / 2 ^ p.secParam) :
          q false = 1 - (1 : ℝ≥0∞) / 2 ^ p.secParam :=
        ENNReal.eq_sub_of_add_eq (by simp) (by
          rw [add_comm, ← hq]
          exact Probability.PMF.apply_true_add_apply_false q)
      refine PMF.ext fun b => ?_
      cases b
      · exact (hf _ ht).trans (hf _ (ProbComp.eval_sampleZeroCoin_true _)).symm
      · rw [ht, ProbComp.eval_sampleZeroCoin_true]
    rw [ProbComp.eval_map, ProbComp.eval_map, ← hcoin, ProbComp.eval_map, PMF.map_comp]
    rfl
  let step (x : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool) : List Bool × List Bool :=
    let b := Decoder.bool.decode (Prod.snd x.2)
    if (Prod.fst x.2).1.isLeft then (unitPartyPort.reply (some b), encBool b)
    else (encUnit (), encBool b)
  have hstep : ComputableInPolyTime step encProtoCall1 (encProd encBits encBits) := by
    have := Decoder.bool.computableInPolyTime
    realize_ppt [step, encProtoCall1, encHandlerCall, unitPartyPort, WordPort.party]
  exact ⟨{
    codec := fun _ _ => bCodec, init := hinit
    handle := hstep.isOraclePPTOn.congr fun ⟨_, ⟨ch, _⟩, _⟩ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by rcases ch with ⟨⟩ | ⟨⟩ <;> rfl)
    normalize := by
      have := Decoder.bool.computableInPolyTime
      realize_ppt [bCodec]
    growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ b _ hx => by
      obtain ⟨⟨_, b'⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      change (encBool b').length ≤ (encBool b).length + 0
      cases b <;> cases b' <;> decide }⟩

private theorem statelessProto_isPPT {NQ NR : Type} (nq : WordPort NQ NR)
    (P : Protocol 1 Unit Bool NQ NR) (codec : ∀ κ C, WordCodec (P κ C).State)
    (hzero : ∀ κ C s, ((codec κ C).enc s).length = 0)
    (hinit : ∀ p : PPTParam 1,
      (pure ([] : List Bool) : ProbComp _).eval =
        ((codec p.secParam p.corrupted).enc <$> (P p.secParam p.corrupted).init).eval)
    (step : PPTParam 1 × ((Unit ⊕ Unit) × List Bool) × List Bool → List Bool × List Bool)
    (hstep : ComputableInPolyTime step encProtoCall1 (encProd encBits encBits))
    (heq : ∀ p ch w st, (pure (step (p, (ch, w), st)) : ProbOracleComp _ _) =
      wordHandle P WordInterface.empty (WordInterface.protocol unitPartyPort nq) codec
        p (ch, w) st) : P.IsPPT unitPartyPort nq :=
  ⟨{ codec := codec
     init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr hinit
     handle := hstep.isOraclePPTOn.congr fun ⟨p, ⟨ch, w⟩, st⟩ _ o t =>
       congrArg (fun prog => ProbOracleComp.runWith o prog t) (heq p ch w st)
     normalize := by
       convert ComputableInPolyTime.const ([] : List Bool)
       exact List.eq_nil_of_length_eq_zero (hzero _ _ _)
     growth := fun _ _ => 0, growth_poly := .const 0
     preserve := fun p _ s _ hx => by
       obtain ⟨⟨_, s'⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
       simp only [hzero, Nat.zero_add, le_rfl] }⟩

private theorem falseStep_isPPT : falseStepProto.IsPPT unitPartyPort unitPort :=
  statelessProto_isPPT unitPort falseStepProto (fun _ _ => punitWordCodec) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun x => if (Prod.fst x.2).1.isLeft then (unitPartyPort.reply (some false), [])
      else (encUnit (), [])) (by realize_ppt [encProtoCall1, encHandlerCall])
    (fun _ ch _ _ => by rcases ch with ⟨⟩ | ⟨⟩ <;> rfl)

private def echoSubProto : Protocol 1 Unit Bool (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit
    handle := fun q _ => match q with
      | .inl _ => pure (none, PUnit.unit)
      | .inr w => pure (w ++ w, PUnit.unit) }

private theorem echoSubProto_isPPT : echoSubProto.IsPPT unitPartyPort dynEchoBitsPort :=
  statelessProto_isPPT dynEchoBitsPort echoSubProto (fun _ _ => punitWordCodec) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun x => let req := Prod.fst x.2
      if req.1.isLeft then (unitPartyPort.reply none, []) else (req.2 ++ req.2, []))
    (by realize_ppt [encProtoCall1, encHandlerCall])
    (fun _ ch _ _ => by rcases ch with ⟨⟩ | ⟨⟩ <;> rfl)

private theorem poll_hasPolyRequestCost {Q R : Type} (control : WordPort Q R) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) :
    HasPolyRequestCost dynForwardPartyPort control (dynPollEnv m) := by
  let c0 := 2 * (encFinEnum (Fin 1) 0).length + 3
  refine ⟨fun x => m x.1 * (m x.1 + c0), by
    have := hm.comp (.fst encUnary encBits)
    realize_ppt [c0], fun κ _ => ?_⟩
  have hiter : ∀ k start acc, start + k ≤ m κ →
      OracleComp.IsCostBounded (WordInterface.exec dynForwardPartyPort control).requestCost
        (OracleComp.iterate k (fun st : ℕ × Bool =>
          (fun r : Option Bool => (st.1 + 1, st.2 || r.getD false)) <$>
            ProbOracleComp.query (spec := execSpec 1 ℕ Bool Q R) (.inl (0, st.1))) (start, acc))
        (k * (m κ + c0)) := by
    intro k
    induction k with
    | zero => exact fun s a _ => (OracleComp.IsCostBounded.pure (s, a) 0).mono (Nat.zero_le _)
    | succ k ih =>
      intro start acc hle
      have hq : (dynForwardPartyPort.query (0, start)).length + 1 ≤ m κ + c0 := by
        change (encProd (encFinEnum (Fin 1)) encUnary (0, start)).length + 1 ≤ m κ + c0
        enc_len
      rw [OracleComp.iterate_succ_bind, map_eq_bind_pure_comp, bind_assoc]
      refine (((OracleComp.IsCostBounded.query
        (cost := (WordInterface.exec dynForwardPartyPort control).requestCost)
        (Sum.inr (.inl (0, start)))).mono hq).bind fun r =>
          ih (start + 1) (acc || r.getD false) (by omega)).mono ?_
      rw [Nat.succ_mul]
      omega
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hiter (m κ) 0 false (Nat.zero_add _).le)

private def echoGetR : RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool)) → List Bool
  | .inr (.inr (.inr u)) => u
  | _ => []

private def subFeedbackEnv : Environment 1 ℕ Bool
    (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit (List Bool))))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool))) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1) (fun w => echoGetR <$>
    ProbOracleComp.query (spec := execSpec 1 ℕ Bool _ _) (.inr (.inr (.sub 0 (.inr w))))) [true]
  pure true

private theorem subFeedbackEnv_isPPT :
    subFeedbackEnv.IsPPT dynForwardPartyPort echoOuterPort := by
  let mkReq (w : List Bool) : List Bool := true :: true :: encProd encUnary encBits (0, true :: w)
  let getRep (u : List Bool) : List Bool :=
    if u.headD false && u.tail.headD false && u.tail.tail.headD false then u.tail.tail.tail else []
  have hloop := isOraclePPTOn_echoLoop (count := fun e => e.secParam + 1) (by fun_prop) mkReq getRep
    (by realize_ppt [mkReq]) (by realize_ppt [getRep]) fun u => by
      dsimp only [getRep]
      split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [subFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map, Functor.map_map]
  refine congrArg (· <$> _) (funext fun u => ?_)
  dsimp only [Function.comp_apply, getRep]
  generalize List.take e.replyBound u = v
  rcases v with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, r⟩⟩⟩ <;> rfl

-- Closed multi-SID advantage values (0, 3/4 > 1/2, 37/64, and echo-spawn 3/4 at κ = 1).
private example :
    let D := dummyAdversary 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    let A := dynDoublingAdv 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    let X1 := composeDyn dynForwardProto (dynBernInitProto (fun _ => 1))
    let X2 := composeDyn dynForwardProto (dynBernInitProto (fun _ => 2))
    let F := composeDyn dynForwardProto falseStepProto
    advantage X1 F D D ∅ (dynPollEnv (fun _ => 0)) 0 [] = 0 ∧
      advantage X1 F D D ∅ (dynPollEnv (fun _ => 2)) 0 [] = 3 / 4 ∧
      (1 / 2 : ℝ≥0) < advantage X1 F D D ∅ (dynPollEnv (fun _ => 2)) 0 [] ∧
      advantage X2 F D D ∅ (dynPollEnv (fun _ => 3)) 0 [] = 37 / 64 ∧
      advantage X1 F A A ∅ dynEchoSpawnEnv 1 [] = 3 / 4 := by
  have hval (L m : ℕ) (r : ℝ≥0) (hr : (1 : ℝ) - (1 - 1 / 2 ^ L) ^ m = r) :
      (1 : ℝ≥0) - (1 - 1 / 2 ^ L) ^ m = r := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (div_le_self zero_le (one_le_pow₀ (by norm_num)))]
    simpa using hr
  have h2 := (advantage_dynForward_bernInit_poll_eq (fun _ => 1) (fun _ => 2)
    (dummyAdversary 1 _ _) (dummyAdversary 1 _ _) 0 []).trans (hval 1 2 (3 / 4) (by norm_num))
  exact ⟨(advantage_dynForward_bernInit_poll_eq (fun _ => 1) (fun _ => 0) _ _ 0 []).trans
      (hval 1 0 0 (by norm_num)), h2, h2.symm ▸ by norm_num,
    (advantage_dynForward_bernInit_poll_eq (fun _ => 2) (fun _ => 3) _ _ 0 []).trans
      (hval 2 3 (37 / 64) (by norm_num)),
    (advantage_dynForward_bernInit_echoSpawn_eq (fun _ => 1) _ 1 []).trans
      (hval 1 2 (3 / 4) (by norm_num))⟩

-- `ExecCap` half-independence at `C = {0}`: `ProtocolCap` holds while `AdversaryCap` fails.
private example :
    let A := dynDoublingAdv 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    ProtocolCap dynForwardPartyPort
        (WordPort.dynNet Decoder.unary unitPort (WordPort.sum unitPartyPort unitPort))
        (composeDyn dynForwardProto (dynBernInitProto id)) A {0} (dynFeedbackEnv 1 ℕ Bool) ∧
      ¬ AdversaryCap dynForwardPartyPort dynForwardOuterPort dynEchoBitsPort A {0}
        (dynFeedbackEnv 1 ℕ Bool) :=
  let hc := dynForward_bernInit_replyCaps id
  ⟨protocolCap_composeDyn_of_repliesWithin Decoder.unary hc.hybrid hc.real (.const _) _ {0} _,
    not_adversaryCap_dynFeedbackEnv dynForwardPartyPort dynForwardOuterPort {0}
      (fun _ _ _ => ⟨_, rfl⟩)⟩

-- `RuntimeBudget` non-vacuity under a scaling auxiliary-input sampler `κ ↦ pure (encUnary κ)`.
private example (C : Finset (Fin 1)) :
    let draw : Sampler := fun κ => pure (encUnary κ)
    let X := composeDyn dynForwardProto (dynBernInitProto id)
    let F := composeDyn dynForwardProto falseStepProto
    let D := dummyAdversary 1 _ _
    let Z : Environment 1 ℕ Bool _ _ := dynPollEnv (fun k => k + 1)
    let t := dynComposeExecCutRuntimeTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort
      unitPort dynForwardOuterPort (fun _ => 11) F
    ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧ ∀ κ,
      t.tester κ (budget κ) (compSim (dynHybridSimWord (dummyAdversary 1 _ _)) D) C Z draw ∧
        Game.advantage (sampled (exec X D C Z) draw κ)
          (sampled (exec F (compSim (dynHybridSimWord (dummyAdversary 1 _ _)) D) C Z) draw κ) ≤
          ((ucAbsorbBound (ucAbsorbBound (2 * (budget κ).env.steps) 1) 1 + 1 : ℕ) : ℝ≥0) *
            ((1 : ℝ≥0) / 2 ^ κ) := by
  have hc := dynForward_bernInit_replyCaps id
  have hD := dynComposeExecCutRuntimeSource_adversary_dummy Decoder.unary dynForwardPartyPort
    unitPort unitPartyPort unitPort (qA := fun _ => 1) (netCap := fun _ => 11)
    (minCap := fun _ => 11) (fun _ => le_rfl) (fun _ => le_rfl)
    (composeDyn dynForwardProto (dynBernInitProto id))
  have hw := composeDyn_execCut_concreteWitness_runtime_of_uniform Decoder.unary
    dynForwardProto_isBounded (Adversary.isPPT_dummyAdversary 1 _) (Machine.isReplyBounded_id _)
    hc (.const _) (fun _ => le_rfl) (advantage_dynBernInitProto_falseStepProto_le id) hD
  have hdraw : IsPPTOn encUnary encBits (fun κ => pure (encUnary κ)) :=
    (show ComputableInPolyTime (fun κ : ℕ => encUnary κ) encUnary encBits by polytime).isPPTOn
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_polyRuntimeSchedule
    (dynPollEnv_isPPT dynForwardOuterPort (m := fun k => k + 1) (by polytime)) hdraw
    (fun _ => 11) (.const 11)
  have hcap := (hc.execCap_compSim (.const _) (Machine.isReplyBounded_id _)
    (adversaryCap_dummy dynForwardPartyPort dynForwardOuterPort C
      (dynPollEnv (fun k => k + 1)))).1
  exact ⟨budget, hbp, fun κ => ⟨hw.carry κ (budget κ) C _ _ ⟨hcap, hrc κ, hwr κ⟩,
    hw.bound κ (budget κ) C _ _ ⟨hcap, hrc κ, hwr κ⟩⟩⟩

-- `ProtocolCap` echo-doubling: strict-PPT `echoSubProto` fails `execCut` at `∅` and `{0}`.
private example :
    let P := composeDyn dynForwardProto echoSubProto
    let D := dummyAdversary 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit (List Bool))))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool)))
    echoSubProto.IsPPT unitPartyPort dynEchoBitsPort ∧
      ¬ (dynComposeExecCutSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort
          dynEchoBitsPort echoOuterPort P).Tests dynForwardPartyPort echoOuterPort D ∅
          subFeedbackEnv ∧
      ¬ (dynComposeExecCutTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort
          dynEchoBitsPort echoOuterPort P).Tests dynForwardPartyPort echoOuterPort D ∅
          subFeedbackEnv ∧
      ¬ ProtocolCap dynForwardPartyPort
          (WordPort.dynNet Decoder.unary unitPort (WordPort.sum unitPartyPort dynEchoBitsPort))
          (composeDynWord dynForwardProto echoSubProto) D {0} subFeedbackEnv := by
  have hno (C : Finset (Fin 1)) : ¬ ProtocolCap dynForwardPartyPort
      (WordPort.dynNet Decoder.unary unitPort (WordPort.sum unitPartyPort dynEchoBitsPort))
      (composeDyn dynForwardProto echoSubProto) (dummyAdversary 1 _ _) C subFeedbackEnv := by
    rintro ⟨cap, hcap, hreach⟩
    refine not_polyCap_of_doubling WordInterface.empty
      (WordInterface.exec dynForwardPartyPort echoOuterPort) (fun w => .inr (.sub 0 (.inr w)))
      (fun w => .inr (.inr (.inr w))) echoGetR (fun _ => rfl) (fun w => Nat.le_add_right _ 3) hcap
      (fun κ => corruptRouter C (composeDyn dynForwardProto echoSubProto κ C))
      (fun κ w ⟨⟨⟩, tbl⟩ => ⟨(PUnit.unit, Function.update tbl 0 (some PUnit.unit)), by
        simp only [corruptRouter_handle_inr_inr, composeDyn, Machine.comp, dynHybridWrap,
          hybridWrapWith, DynNetQ.split, StateT.run_lift, Machine.runFrom_bind,
          Machine.runFrom_map, Machine.runFrom_query, Machine.runFrom_pure, dynSessionRouter,
          SSP.parFinLazy]
        dsimp only [StateT.run, Functor.map, StateT.map, corruptRouter, echoSubProto]
        cases tbl 0 <;> rfl⟩) fun κ s₀ hs₀ => by
      simpa only [absorbAdversary_dummy, subFeedbackEnv, echoOuterPort, dynOuterNetPort] using
        hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀
  exact ⟨echoSubProto_isPPT, fun ⟨_, _, hp⟩ => hno ∅ hp, fun ⟨_, _, hp⟩ => hno ∅ hp,
    fun hp => hno {0} ((protocolCap_composeDynWord_iff Decoder.unary _ {0} _).mp hp)⟩

-- Contrast: `dynComposeSource` and `dynComposeTarget` DO admit `(dummyAdversary, subFeedbackEnv)`.
private example (C : Finset (Fin 1)) :
    let D := dummyAdversary 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit (List Bool))))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool)))
    (dynComposeSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort dynEchoBitsPort
        echoOuterPort).Tests dynForwardPartyPort echoOuterPort D C subFeedbackEnv ∧
      (dynComposeTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort dynEchoBitsPort
        echoOuterPort).Tests dynForwardPartyPort echoOuterPort D C subFeedbackEnv := by
  have hZq : subFeedbackEnv.PolyBounded (Polynomial.X + 1) := fun κ _ => by
    let step (u : List Bool) : ProbOracleComp (execSpec 1 ℕ Bool
        (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit (List Bool))))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool)))) (List Bool) :=
      echoGetR <$> ProbOracleComp.query (spec := execSpec 1 ℕ Bool _ _)
        (.inr (.inr (.sub 0 (.inr u))))
    have hiter : ∀ k w, OracleComp.IsQueryBounded (OracleComp.iterate k step w) k := by
      intro k
      induction k with
      | zero => exact fun w => .pure w 0
      | succ k ih =>
        intro w
        rw [OracleComp.iterate_succ_bind]
        exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind ih).mono (by omega)
    simpa [subFeedbackEnv, step] using ((hiter (κ + 1) [true]).bind fun _ => .pure true 0)
  exact ⟨dynComposeSource_tests_dummy Decoder.unary _ _ _ _ C subFeedbackEnv_isPPT hZq,
    ⟨subFeedbackEnv_isPPT, ⟨trivial, adversaryCap_dummy dynForwardPartyPort _ C _⟩, _, hZq⟩⟩

-- Closed real/ideal `IsPPT encBool` over infinite `SID = ℕ` contrasted with `¬ X.IsPPT`.
private example (C : Finset (Fin 1)) :
    let X := composeDyn dynForwardProto (dynBernInitProto id)
    let F := composeDyn dynForwardProto falseStepProto
    let A := dynDoublingAdv 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    let Z : Environment 1 ℕ Bool (List Bool) (List Bool) := dynPollEnv (fun κ => κ + 1)
    IsPPT encBool (fun κ z => exec X A C Z κ z) ∧
      IsPPT encBool (fun κ z => exec F (compSim (dynHybridSimWord (dummyAdversary 1 _ _)) A)
        C Z κ z) ∧
      ¬ X.IsPPT dynForwardPartyPort
        (WordPort.dynNet Decoder.unary unitPort (WordPort.sum unitPartyPort unitPort)) := by
  have hc := dynForward_bernInit_replyCaps id
  have hfin (P : Protocol 1 Unit Bool Unit Unit) :=
    Machine.isReplyBounded_protocol_of_finite P WordInterface.empty unitPartyPort unitPort
  have hA := dynDoublingAdv_isPPT 1 dynForwardOuterPort
  have hAst := dynDoublingAdv_steady 1 dynForwardOuterPort
  have hWX := composeDynWord_isPPT_of_replyBounded Decoder.unary subPartyIdx fwd_isPPT
    bernInitId_isPPT (hfin _) fwdBudget fwdBudget_poly fwd_requestCost
  have hWF := composeDynWord_isPPT_of_replyBounded Decoder.unary subPartyIdx fwd_isPPT
    falseStep_isPPT (hfin _) fwdBudget fwdBudget_poly fwd_requestCost
  have htest := And.intro (dynPollEnv_isPPT dynEchoBitsPort (m := fun κ => κ + 1) (by polytime))
    (execCap_composeDyn_of_cost Decoder.unary fwdPartyIdx hWX hA hAst.requestCostBounded C
      (poll_hasPolyRequestCost dynEchoBitsPort (m := fun κ => κ + 1) (by polytime)))
  have hw := composeDyn_execCut_witness_of_uniform Decoder.unary dynForwardProto_isBounded
    (.const 1) negligible_one_div_two_pow (Adversary.isPPT_dummyAdversary 1 _)
    (Machine.isReplyBounded_id (n := 1) _) hc.hybrid hc.ideal (.const _)
    (advantage_dynBernInitProto_falseStepProto_le id) ⟨hA, hAst.requestCostBounded⟩
  exact ⟨isPPT_real_exec_composeDyn_execCut Decoder.unary fwdPartyIdx subPartyIdx fwd_isPPT
      bernInitId_isPPT (hfin _) fwdBudget fwdBudget_poly fwd_requestCost hA htest,
    isPPT_ideal_exec_composeDyn_execCut Decoder.unary hw fwdPartyIdx hWF htest,
    not_isPPT_composeDyn_of_infinite dynForwardProto (dynBernInitProto id) _ _⟩

-- Non-vacuity of computational `composeDyn_execCut_emulatesOn` from pure component premises.
private example :
    let X := composeDyn dynForwardProto (dynBernInitProto id)
    let F := composeDyn dynForwardProto falseStepProto
    EmulatesOn dynForwardPartyPort dynEchoBitsPort
      (dynComposeExecCutSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort
        dynEchoBitsPort X)
      (dynComposeExecCutTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort unitPort
        dynEchoBitsPort F) X F :=
  composeDyn_execCut_emulatesOn Decoder.unary dynForwardProto_isBounded (.const 1) fwdPartyIdx
    subPartyIdx fwd_isPPT (Machine.isReplyBounded_protocol_of_finite dynForwardProto
      (WordInterface.net (WordPort.dynParty Decoder.unary unitPartyPort)) dynForwardPartyPort
      unitPort) bernInitId_isPPT
    (Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty unitPartyPort unitPort)
    falseStep_isPPT
    (Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty unitPartyPort unitPort)
    (Adversary.isPPT_dummyAdversary 1 _) (Machine.isReplyBounded_id (n := 1) _)
    (adversaryRequestCostBounded_dummyAdversary 1 _)
    (fun S D _ draw _ => negligible_of_le negligible_one_div_two_pow fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_dynBernInitProto_falseStepProto_le id S D κ z) dynEchoBitsPort

-- `echoSubProto` is not globally `Machine.IsReplyBounded` (so the steady path is needed below).
private example : ¬ Machine.IsReplyBounded echoSubProto WordInterface.empty
    (WordInterface.protocol unitPartyPort dynEchoBitsPort) := by
  rintro ⟨bound, _, hle⟩
  let w := List.replicate (bound ⟨0, 0, ∅⟩ + 1) true
  have h : (w ++ w).length ≤ bound ⟨0, 0, ∅⟩ := hle ⟨0, 0, ∅⟩ (.inr w) PUnit.unit
    (w ++ w, PUnit.unit) (by
      simp only [echoSubProto, StateT.run, OracleComp.support, ProbOracleComp.lowerWith_pure,
        OracleComp.supportWith_pure]
      rfl)
  simp only [w, List.length_append, List.length_replicate] at h
  omega

-- Steady-simulator non-vacuity and transitive chaining on non-reply-bounded `echoSubProto`.
private example (C : Finset (Fin 1)) :
    let P := composeDyn dynForwardProto echoSubProto
    let A := dynDoublingAdv 1 (RoutedNetQ 1 ℕ (DynNetQ ℕ Unit (RoutedNetQ 1 Unit (List Bool))))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool (List Bool)))
    EmulatesOn dynForwardPartyPort dynEchoBitsPort
        (dynComposeSteadyExecCutSource Decoder.unary dynForwardPartyPort unitPort unitPartyPort
          dynEchoBitsPort dynEchoBitsPort P)
        (dynComposeExecCutTarget Decoder.unary dynForwardPartyPort unitPort unitPartyPort
          dynEchoBitsPort dynEchoBitsPort P) P P ∧
      IsPPT encBool (fun κ z => exec P (compSim (dynHybridSimWord (dummyAdversary 1 _ _)) A) C
        (dynPollEnv (fun κ => κ + 1)) κ z) := by
  obtain ⟨certρ, hst⟩ := (Nonempty.some fwd_isPPT).exists_steady_of_subsingleton
    fun _ _ => inferInstanceAs (Subsingleton PUnit)
  have hWP := composeDynWord_isPPT_of_steady Decoder.unary subPartyIdx certρ hst fwdBudget
    fwdBudget_poly fwd_requestCost echoSubProto_isPPT
  have hSst := steadyAdversaryAdmissible_dummy 1 (WordPort.sum unitPartyPort dynEchoBitsPort)
  have hstat : ∀ S D κ z, advantage echoSubProto echoSubProto (dummyAdversary 1 _ _)
      (dummyAdversary 1 _ _) S D κ z ≤ (0 : ℝ≥0) := fun _ _ _ _ => by simp [advantage]
  have hA := dynDoublingAdv_isPPT 1 echoOuterPort
  have hAst := dynDoublingAdv_steady 1 echoOuterPort
  have hw := composeDyn_execCut_witness_of_steady_uniform Decoder.unary fwdPartyIdx subPartyIdx
    certρ hst fwdBudget fwdBudget_poly fwd_requestCost dynForwardProto_isBounded (.const 1)
    negligible_zero echoSubProto_isPPT hSst hstat ⟨hA, hAst⟩
  have hem1 := composeDyn_steadyExecCut_emulatesOn_of_uniform Decoder.unary fwdPartyIdx subPartyIdx
    certρ hst fwdBudget fwdBudget_poly fwd_requestCost dynForwardProto_isBounded (.const 1)
    negligible_zero echoSubProto_isPPT hSst hstat dynEchoBitsPort
  have hem2 := composeDyn_execCut_emulatesOn_of_steady_uniform Decoder.unary fwdPartyIdx subPartyIdx
    certρ hst fwdBudget fwdBudget_poly fwd_requestCost dynForwardProto_isBounded (.const 1)
    negligible_zero echoSubProto_isPPT hSst hstat dynEchoBitsPort
  have htest := dynComposeSteadyExecCutSource_tests_of_cost Decoder.unary fwdPartyIdx hWP hA
    hAst.requestCostBounded C (dynPollEnv_isPPT dynEchoBitsPort (m := fun κ => κ + 1) (by polytime))
    (poll_hasPolyRequestCost dynEchoBitsPort (m := fun κ => κ + 1) (by polytime))
  exact ⟨hem1.trans hem2,
    isPPT_ideal_exec_composeDyn_execCut Decoder.unary hw fwdPartyIdx hWP htest⟩

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
