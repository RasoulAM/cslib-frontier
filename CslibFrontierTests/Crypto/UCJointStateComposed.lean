/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrongBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# End-to-end tests for plain-model joint-state UC signature composition

Ordinary `module` client using standard public imports only (zero local option overrides)
exercising `JointStateSignature.Composed`:
1. Concrete `jucSigPlainNetPort` wire-tag check (`decide`).
2. Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `(hS : S.EUFCMA)`: a concrete
   non-dummy `SteadyAdversaryAdmissible` adversary (`dropTickVerifyAdv`, distinct from
   `dummyAdversary`) and interactive strict-PPT environment (`verifyRoundEnv`) admitted by
   `jucSigPlainSource 2 S` across all `C : Finset (Fin 2)` (with `ReplyCap` cap `8` for
   `sigProtocol S` uniformly in `S`), instantiating `jucSigPlain_emulatesOn_admissible_of_eufcma`
   and `jucSigPlain_dummy_witness`.
3. Unconditional execution/output-law checks on a non-cryptographic constant-output fixture (never
   assumed EUF-CMA):
   - an honest key-generation trace returning `true` with probability `1`;
   - an observed-output comparison invoking the non-dummy adversary's suppressed `.tickVerify`
     (`false` with probability `1` vs `true` with probability `1` under `dummyAdversary`);
   - regression checks for both `.tickSign` outcomes of `jucSigPlainDummySim` (`acceptsSig = true`
     clears `pendingSign` and resets `pendingSignLen` to `0`; `acceptsSig = false` preserves both).
4. Corrupt-signer (`0 ∈ C`) concrete `RuntimeBudget` realization on `dropTickVerifyAdv` and
   `verifyRoundEnv`, `ucWithinCalls` (`4`-query `verifyRoundEnv`) query bound, and `sigCutForger`
   bounds with strict oracle-PPT certification using the existential `cap` from
   `sigProtocolCap_of_noTickKeyGen`.
5. Per-session tagged EUF-CMA converse (`jucPlainForgerEnv` `9`-query bound, exact `= 1` advantage
   on `toyConstSig`, derived `(dyadicBrokenSig S 1 0).EUFCMA` and `< 1` bound from `S.EUFCMA`,
   concrete `untaggedBypassSig` honest-verifier instantiation on `dropTickVerifyAdv`), and
   parameterizable `< 1` (`1/2`) and `= 1` UC separations for `dyadicBrokenSig`.
6. Standalone `fsig_multiSession_isPPT` closed check on `fsig.multiSession (Fin 2)`:
   registers a `(κ, z)`-dependent key `z ++ List.replicate κ true` in session `0`, verifies
   session isolation against untouched session `1`, derives uniform strict-PPT closed execution
   via `fsig_multiSession_isPPT 2`, and checks distinct `(κ, z)`-dependent output laws.
7. Ideal-shared `jucSigProtocol 2` `Profile.execCut` hardening (#10521):
   - positive multi-session (`m = 2`, touching sessions `0` and `1`) `ExecCap`-admitted witness
     with `(κ, z)`-dependent key registration (`z ++ List.replicate κ true`), `(κ, z.length)`-
     dependent `requestCost` bound, and input-dependent output law
     `PMF.pure ((z ++ List.replicate κ true).headD false)` verified across distinct `z` and `κ`,
     instantiating `jucSig_execCut_dummy_witness`, `jucSig_emulatesOn_execCut_admissible`,
     `isPPT_ideal_exec_jucSig_execCut`, and `isPPT_real_exec_jucSig_execCut`;
   - negative `C = {0, 1}` self-echoing witness (`fsigEchoDoublingSim` against `silentUnitAdv`)
     passing uncapped `jucSigSource 2` to `jucSigTarget 2 Unit Unit` (`Profile.all`)
     as a valid `Computational.Witness` with advantage `0`, yet violating `ProtocolCap` on
     `fsig.multiSession (Fin 2)` and rejected by `jucSigExecCutTarget`.
8. Plain-model `jucSigPlainProtocol 2 S` `Profile.execCut` hardening (#10521):
   - exercises all 30 public declarations of `JointStateSignature.Composed.ExecCut` across all four
     corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`, including `jucSigPlainProtocolNetPort`,
     polymorphic `subNet` request-cost transport, minimal-hypothesis `*_of_childCap` real caps
     (without `HasPolyRequestCost` or `S.EUFCMA`), `*_of_cost` real/ideal caps, asymptotic
     `Witness` and `EmulatesOn` into `jucSigExecCutTarget` under abstract `S.EUFCMA`, zero-error
     `0 ∈ C` concrete `PPTEnvBudget` and `RuntimeBudget` wrappers, and closed ideal/real `IsPPT`
     output laws;
   - `(κ, z)`-scaling environment `plainScalingEnv` proved not bounded by any constant
     `requestCost`, paired with scaling sampler `plainScalingDraw` and distinct output laws on
     `toyConstSig`;
   - two non-steady adversaries failing `SteadyAdversaryAdmissible`: `plainStashKeyAdv`
     (`AdversaryRequestCostBounded`, proved non-steady via finite-word pigeonhole) and
     `plainEchoStateAdv` (failing both `AdversaryRequestCostBounded` and
     `SteadyAdversaryAdmissible`, certified via `isPPT_ideal_exec_jucSigPlain_compSim`);
   - `#10521` separation for `jucSigPlainProtocol 2 S` (`silentPlainUnitAdv` +
     `fsigEchoDoublingSim` pass uncapped `jucSigTarget 2 Unit Unit` yet are rejected by
     `jucSigExecCutTarget 2 plainUPort` on `(C = {0, 1}, jucPingEnv)`).
9. Multi-party commitment over Dolev–Strong and bit OT (`MultiHComWordOfDolevStrongBitOT` and its
   `ExecCut` companion, #1212, #10521), in a separate namespace at the end of the file: port round
   trips, explicit error values, an interactive environment that satisfies all hypotheses of the
   execution-capped results, a rejected corruption set, and a broken protocol that refutes the
   emulation statement.
10. Multi-party authenticated GMW over Dolev–Strong and bit OT (`AuthGMWWordOfDolevStrongBitOT`,
    #1212, #10521), in a separate namespace at the end of the file: exercises all 44 public
    declarations across `n = 0, 1, 2, 3, 4` and `C = ∅`, downward-closed, non-downward-closed, and
    `Finset.univ`, including port round trips and wire separation, exact `n ≤ 1` simulation,
    explicit `0 < err < 1` bounds at `κ = 60` and non-negligibility for `cap κ = 2 ^ κ`, a
    `(κ, z)`-scaling interactive environment (unbounded in `κ` alone and in `z.length` alone),
    threshold and call-budget rejections, a non-steady reply-stashing adversary, an echo-doubling
    `#10521` separation from `authGMWWordTarget`, and a broken-protocol refutation of both
    asymptotic and concrete execution-capped emulation.
-/

namespace CslibFrontierTests.Crypto.UCJointStateComposed

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Shared private test fixtures -/

private def toyConstSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private def dropTickVerifyAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ =>
  { State := PUnit
    init := pure ()
    handle
      | .inr (.inr (.inr .tickVerify)) => fun s => pure (.inr (.inr (.inr ())), s)
      | q => fun s => do
        let r ← ProbOracleComp.query (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR) q
        pure (r, s) }

private def keyGenRoundEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inr (.inr (.inr .tickKeyGen))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
  let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
  pure out.isSome

private def verifyRoundEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.submit 1 0))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inr (.inr (.inr .tickVerify))))
  let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
  pure out.isSome

/-! ### 1. Wire-port prefix tags -/

example :
    ((jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickKeyGen)))).take 3 =
      [true, true, true] := by
  decide

/-! ### 2. Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `S.EUFCMA` -/

private theorem dropTickVerifyAdv_ne_dummy :
    dropTickVerifyAdv ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR := by
  intro h
  have hq := congrArg (fun A => ProbOracleComp.sample (A 0 ∅).init >>= fun s =>
    Prod.fst <$> ((A 0 ∅).handle (.inr (.inr (.inr .tickVerify)))).run s) h
  simp only [dropTickVerifyAdv, dummyAdversary, ProbOracleComp.sample_pure, pure_bind] at hq
  exact nomatch hq

private theorem dropTickVerifyAdv_isPPT :
    dropTickVerifyAdv.IsPPT (jucSigPlainNetPort 2) (jucSigPlainNetPort 2) := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const []).isPPTOn
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := ?_
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx; exact le_rfl }⟩
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hw : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
      E encBits := by unfold E encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) E encUnary := by
    unfold E encHandlerCall; fun_prop
  have hdec := (jucSigPlainNetPort 2).queryDecoder.computableInPolyTime.comp hw
  let htv := (jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickVerify)))
  have hisTv : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        decide ((jucSigPlainNetPort 2).query
          ((jucSigPlainNetPort 2).queryDecoder.decode x.2.1.2) = htv)) E encBool :=
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool).comp (hdec.encoding_comp.prod (.const htv))
  have hdrop : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) (fun _ =>
      pure ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])) :=
    (ComputableInPolyTime.const
      ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])).isOraclePPTOn
  have hfwd : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) _ :=
    (IsOraclePPTOn.query_take () hdec.encoding_comp hlim).map
      (((jucSigPlainNetPort 2).replyDecoder.computableInPolyTime.encoding_comp).prod
        (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
  exact (IsOraclePPTOn.cond hisTv hdrop hfwd).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, punitWordCodec, ProbOracleComp.lowerWith, htv, Function.comp_def]
    rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
    rcases hq : (jucSigPlainNetPort 2).queryDecoder.decode w with
      pr | jq | (sp | (_ | _ | _))
    case inr.inr.inr.tickVerify =>
      have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w =
          .inr (.inr (.inr .tickVerify)) := hq
      rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
      simp only [ProbOracleComp.simulate_pure, decide_true, ↓reduceIte]; rfl
    all_goals
      rw [ite_eq_right_iff.mpr fun heq => by
        have := (jucSigPlainNetPort 2).query.injective (of_decide_eq_true heq); cases this]
      have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w = _ := hq
      rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.net,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      have hmb : ∀ {α β γ : Type} (f : β → γ) (p : FunctionOracleComp Unit α) (g : α → β),
          @bind (FunctionOracleComp Unit) PFunctor.FreeM.instMonad.toBind _ _ p
            (fun x => pure (f (g x))) =
          f <$> (p >>= fun x => pure (g x)) := fun f p g => by simp
      exact hmb (fun result : JucPlainRoutedR × PUnit =>
        ((jucSigPlainNetPort 2).reply result.1, punitWordCodec.enc result.2)) _
        (fun x : List Bool =>
          ((jucSigPlainNetPort 2).replyDecoder.decode (List.take p.replyBound x), ()))

private theorem dropTickVerifyAdv_admissible :
    SteadyAdversaryAdmissible (jucSigPlainNetPort 2) (jucSigPlainNetPort 2) dropTickVerifyAdv where
  steady := by
    obtain ⟨a⟩ := dropTickVerifyAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ req =>
      ((jucSigPlainNetPort 2).query ((jucSigPlainNetPort 2).queryDecoder.decode req)).length + 1,
    (ComputableInPolyTime.length_bits.comp
      ((jucSigPlainNetPort 2).queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))).unary_add'
      (ComputableInPolyTime.const 1),
    fun _ req _ => by
      rcases hq : (jucSigPlainNetPort 2).queryDecoder.decode req with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify =>
        exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      all_goals
        refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _)
          (fun _ => OracleComp.IsCostBounded.pure _ 0)).mono ?_
        simp only [WordInterface.requestCost, WordInterface.net, Sum.elim_inr,
          Nat.add_zero, hq, le_rfl]⟩

private theorem dropTickVerifyAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR) :
    Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) dropTickVerifyAdv C Z := by
  apply Computational.ReplyCap.of_global
  obtain ⟨B, hB, hfit⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.net (jucSigPlainNetPort 2))
  refine Machine.IsReplyBounded.liftRight (iL := WordInterface.net (jucPartyPort 2))
    ⟨fun p => B p + 3, hB.add (.const 3), fun p q s x hx => ?_⟩
  rcases q with pr | jq | (sp | (_ | _ | _))
  case inr.inr.inr.tickVerify =>
    dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
    rw [ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    have h3 : ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length = 3 := rfl
    change ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length ≤ B p + 3; omega
  all_goals
    dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
    have hx1 : x ∈ OracleComp.support
        (((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound _) >>=
          fun r => ProbOracleComp.simulate
            ((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound)
            (pure (r, ()))) :=
      (congrArg (fun prog => x ∈ OracleComp.support prog)
        ((ProbOracleComp.simulate_bind _ _ _).trans
          (congrArg (fun q => q >>= _) (ProbOracleComp.simulate_query _ _)))).mp hx
    obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx1
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    exact (hfit p _ w).trans (Nat.le_add_right _ _)

private theorem verifyRoundEnv_isPPT :
    verifyRoundEnv.IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2),
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
        (fun e => List.take e.replyBound <$> ProbOracleComp.query (iE.channel q, iE.request q)) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have seq : ∀ {γ : Type} {encOut : γ ↪ List Bool}
      (p₁ : EnvParam → FunctionOracleComp iE.Channel (List Bool))
      (p₂ : EnvParam → FunctionOracleComp iE.Channel γ),
      IsOraclePPTOn encEnvParam encBits p₁ → IsOraclePPTOn encEnvParam encOut p₂ →
      IsOraclePPTOn encEnvParam encOut (fun e => p₁ e >>= fun _ => p₂ e) :=
    fun _ p₂ h₁ h₂ => h₁.bind_with (second := fun e _ => p₂ e) (h₂.preprocess (.fst _ _))
  have hres : ComputableInPolyTime
      (fun w => ((jucPartyPort 2).replyDecoder.decode w).isSome) encBits encBool :=
    (jucPartyPort 2).replyDecoder.computableInPolyTime.optionIsSome
  exact (seq _ _ (hq (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩)))
    (seq _ _ (hq (.inr (.inr (.inl (.submit 1 0)))))
    (seq _ _ (hq (.inr (.inr (.inr (.inr .tickVerify)))))
    ((hq (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))).map hres)))).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [verifyRoundEnv, iE, ProbOracleComp.lowerWith,
        WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      refine (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
        (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
          (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
            (Functor.map_map (f := PFunctor.FreeM _) _ _ _).trans
              (map_eq_bind_pure_comp (PFunctor.FreeM _) _ _))))

private theorem repliesFitOn_of_inv_queries {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (iE : WordInterface E) (b L : ℕ)
    (qPred : ιE → Prop) (inv : M.State → Prop)
    (step : ∀ q s (x : E q × M.State), qPred q → inv s →
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iE.reply q x.1).length ≤ L ∧ inv x.2)
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (hqs : prog.QueriesSatisfy qPred)
    (s0 : M.State) (h0 : inv s0) (s : State) :
    RepliesFitOn M iI iE b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl _ => exact .coin fun a => ih a (hqs.2 a) s0 h0 s
    | inr q =>
      exact .query
        (fun x hx => (step q s0 x.1 hqs.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 (hqs.2 x.1.1) x.1.2
          (step q s0 x.1 hqs.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

private theorem sigProtocolCap_of_noTickKeyGen (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hno : ∀ κ z, (Z κ z).QueriesSatisfy (· ≠ .inr (.inr .tickKeyGen))) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C Z := by
  refine ⟨fun _ => 8, ComputableInPolyTime.const 8, fun e _ o sO s0 hs0 => ?_⟩
  let inv : (corruptRouter C (sigProtocol S e.secParam C)).State → Prop :=
    fun s => s.2.2 = false ∧ s.1.sigOut = none
  have hinit : inv s0 := by
    simp only [corruptRouter, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp,
      ProbComp.eval_bind, ProbComp.eval_pure] at hs0
    obtain ⟨_, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
    obtain ⟨_, _, h1'⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨_, h2a, h2b⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    rw [PMF.mem_support_pure_iff] at h1' h2a
    have h2b' : (s0 : SigSlots × (List Bool × List Bool) × Bool) = _ :=
      (PMF.mem_support_pure_iff _ _).mp h2b
    subst h1' h2a
    exact ⟨congrArg (fun x => x.2.2) h2b', congrArg (fun x => x.1.sigOut) h2b'⟩
  have hon : ∀ (slots : SigSlots), slots.sigOut = none → ∀ (i : Fin 2) (inp : SigInput),
      let r := slots.onInput none i inp
      (sigPartyPort.reply r.1).length ≤ 7 ∧ r.2.sigOut = none := by
    intro slots hsig i inp
    have hsi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hvo : (sigPartyPort.reply (Option.map SigOutput.verified slots.verifyOut)).length ≤ 7 := by
      cases slots.verifyOut with | none => decide | some b => cases b <;> decide
    rcases hsi with rfl | rfl <;> rcases inp with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
      simp only [SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, hsig,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    all_goals try split_ifs
    all_goals try dsimp only
    all_goals exact ⟨by first | exact hvo | decide, by first | exact hsig | rfl | trivial⟩
  refine repliesFitOn_of_inv_queries (corruptRouter C (sigProtocol S e.secParam C))
    WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound 8
    (· ≠ .inr (.inr .tickKeyGen)) inv (fun q st x hq hinv hx => ?_) o (Z e.secParam e.aux)
    (hno e.secParam e.aux) s0 hinit sO
  rcases st with ⟨slots, keys, reg⟩
  rcases hinv with ⟨rfl, hsig⟩
  have hnone : (sigPartyPort.reply none).length ≤ 8 := by decide
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ 8 := by decide
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | tk)
  · by_cases hc : i ∈ C
    · simp only [corruptRouter, hc, ↓reduceIte, StateT.run, ProbOracleComp.lowerWith] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hnone, rfl, hsig⟩
    · simp only [corruptRouter, hc, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
        Functor.map, ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_pure, pure_bind] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      have ⟨hl, hs'⟩ := hon slots hsig i inp
      exact ⟨by change (sigPartyPort.reply (slots.onInput none i inp).1).length ≤ 8; omega,
        rfl, hs'⟩
  · by_cases hc : i ∈ C
    · simp only [corruptRouter, routeNet, hc, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
        Functor.map, StateT.map, ProbOracleComp.lowerWith, Machine.runFrom_bind,
        Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      have ⟨hl, hs'⟩ := hon slots hsig i inp
      exact ⟨by change (false :: sigPartyPort.reply (slots.onInput none i inp).1).length ≤ 8
                simp only [List.length_cons]; omega, rfl, hs'⟩
    · simp only [corruptRouter, routeNet, hc, ↓reduceIte, StateT.run,
        ProbOracleComp.lowerWith] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by change (false :: sigPartyPort.reply none).length ≤ 8; decide, rfl, hsig⟩
  · cases tk with
    | tickKeyGen => exact (hq rfl).elim
    | tickSign =>
      cases hp : slots.pendingSign <;>
        · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
            HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
            Functor.map, StateT.map, hp, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith,
            Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩
    | tickVerify =>
      cases hp : slots.pendingVerify <;>
        · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
            HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
            Functor.map, StateT.map, hp, ProbOracleComp.lowerWith, Machine.runFrom_bind,
            Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩

private theorem interpret_queriesSatisfy {ι₁ ι₂ α : Type} {O₁ : ι₁ → Type} {O₂ : ι₂ → Type}
    {p₁ : ι₁ → Prop} {p₂ : ι₂ → Prop} {handler : ∀ q, OracleComp O₂ (O₁ q)}
    (h : ∀ q, p₁ q → (handler q).QueriesSatisfy p₂) {prog : OracleComp O₁ α}
    (hprog : prog.QueriesSatisfy p₁) : (OracleComp.interpret handler prog).QueriesSatisfy p₂ := by
  induction prog with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    change (OracleComp.interpret handler (OracleComp.query q >>= cont)).QueriesSatisfy p₂
    rw [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact (h q hq).bind fun a => ih a (hcont a)

private theorem runFrom_queriesSatisfy_of_handle {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (pE : ιE → Prop) (pI : ιI → Prop)
    (hstep : ∀ q s, pE q → ((M.handle q).run s).QueriesSatisfy pI)
    (prog : ProbOracleComp E α) (hprog : prog.QueriesSatisfy pE) (s : M.State) :
    (M.runFrom prog s).QueriesSatisfy pI := by
  induction prog generalizing s with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hprog
    cases op with
    | inl k =>
      change (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).QueriesSatisfy pI
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u (hprog.2 u) s
    | inr q =>
      change (M.runFrom (ProbOracleComp.query q >>= cont) s).QueriesSatisfy pI
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      exact (hstep q s hprog.1).bind fun y => ih y.1 (hprog.2 y.1) y.2

private theorem verifyRoundEnv_inner_noTickKeyGen (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      (JucPlainRoutedQ 2) JucPlainRoutedR)
    (hA : ∀ q s, q ≠ .inr (.inr (.inr .tickKeyGen)) →
      ((A κ C |>.handle q).run s).QueriesSatisfy (· ≠ .inr (.inr (.inr .tickKeyGen)))) :
    (Computational.innerTester (jucSigHybrid 2) C A verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr .tickKeyGen)) := by
  have hEnv : (verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr (.inr (.inr .tickKeyGen)))) :=
    (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
        (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
          (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
            OracleComp.QueriesSatisfy.pure _
  have hAbs : (absorbAdversary C A verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr (.inr (.inr .tickKeyGen)))) := by
    simp only [absorbAdversary, Machine.link]
    refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun s =>
      (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
    refine runFrom_queriesSatisfy_of_handle _ _ _ (fun q s hq => ?_) _ hEnv s
    rcases q with pq | nq
    · simp only [liftAdversary, Machine.liftRight, StateT.run, ProbOracleComp.QueriesSatisfy]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))))
          (fun h => by cases h))
    · have hnq : nq ≠ .inr (.inr (.inr .tickKeyGen)) := fun h => hq (congrArg Sum.inr h)
      have hqs := hA nq s hnq
      dsimp only [liftAdversary, Machine.liftRight, StateT.run, Machine.liftRightProgram]
      refine interpret_queriesSatisfy (fun op hop => ?_) hqs
      cases op with
      | inl k => exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
      | inr r => exact ProbOracleComp.QueriesSatisfy.query fun he => hop (Sum.inr.inj he)
  have hparty : ∀ {α : Type} (prog : ProbOracleComp (partySpec 2 SigInput SigOutput) α),
      (liftParty (NetQ := RoutedNetQ 2 SigInput SigNetQ) (NetR := RoutedNetR SigOutput Unit)
        prog).QueriesSatisfy (· ≠ .inr (.inr .tickKeyGen)) := fun prog =>
    interpret_queriesSatisfy (fun op _ => by
      cases op with
      | inl k => exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
      | inr _ =>
        exact ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr SigNetQ.tickKeyGen))
          (fun h => by cases h))
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog)
  simp only [Computational.innerTester, absorbHybrid, Machine.link]
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun s =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
  refine runFrom_queriesSatisfy_of_handle _ _ _ (fun q s hq => ?_) _ hAbs s
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | t | nq)
  · dsimp only [routeCorrupt]; split_ifs
    · exact OracleComp.QueriesSatisfy.pure _
    · exact hparty _
  · dsimp only [routeCorrupt, routeNet]; split_ifs
    · exact (hparty _).bind fun _ => OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.pure _
  · exact (hparty _).bind fun _ => OracleComp.QueriesSatisfy.pure _
  · dsimp only [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map,
      liftM, monadLift, MonadLift.monadLift, StateT.lift]
    have hnq : nq ≠ .inr .tickKeyGen := fun h => hq (by rw [h])
    refine (((OracleComp.queriesSatisfy_map_iff _ _).mpr ?_).bind fun _ =>
      OracleComp.QueriesSatisfy.pure _).bind fun _ => OracleComp.QueriesSatisfy.pure _
    exact ProbOracleComp.QueriesSatisfy.query
      (p := fun q => q ≠ Sum.inr (Sum.inr SigNetQ.tickKeyGen))
      fun h => hnq (Sum.inr.inj h)

/-- Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `S.EUFCMA`: across all four
static corruption sets `C`, there exist an eligible non-dummy adversary `A` and an interactive
strict-PPT environment `Z` admitted by `jucSigPlainSource 2 S` for both `A` and `dummyAdversary`,
yielding concrete `Computational.Close` witnesses from
`jucSigPlain_emulatesOn_admissible_of_eufcma` and `jucSigPlain_dummy_witness`. -/
public theorem jucSigPlain_joint_nonvacuity_of_eufcma (S : WordSignatureScheme) (hS : S.EUFCMA)
    (C : Finset (Fin 2)) :
    ∃ (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
        (JucPlainRoutedQ 2) JucPlainRoutedR)
      (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR),
      A ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR ∧
      (∃ T, Computational.Witness (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 S (jucSigPlainNetPort 2)) (jucSigTarget 2 _ _)
          (jucSigPlainProtocol 2 S) (fsig.multiSession (Fin 2)).toProtocol A T ∧
        Computational.Close
          (exec (jucSigPlainProtocol 2 S) A C Z)
          (exec (fsig.multiSession (Fin 2)).toProtocol T C Z)) ∧
      Computational.Close
        (exec (jucSigPlainProtocol 2 S) (dummyAdversary 2 _ _) C Z)
        (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigPlainDummySim 2 S) C Z) := by
  have hDropElig : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) dropTickVerifyAdv :=
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hDropTests : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) dropTickVerifyAdv C verifyRoundEnv :=
    ⟨verifyRoundEnv_isPPT, dropTickVerifyAdv_cap C verifyRoundEnv,
      sigProtocolCap_of_noTickKeyGen S C _ fun κ z =>
        verifyRoundEnv_inner_noTickKeyGen C κ z dropTickVerifyAdv fun q _ hq => by
          rcases q with pr | jq | (sp | (_ | _ | _))
          case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
          all_goals
            exact (ProbOracleComp.QueriesSatisfy.query
              (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
              fun _ => OracleComp.QueriesSatisfy.pure _⟩
  have hDumCap : Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C verifyRoundEnv := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2))
  have hDumTests : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C verifyRoundEnv :=
    ⟨verifyRoundEnv_isPPT, hDumCap,
      sigProtocolCap_of_noTickKeyGen S C _ fun κ z =>
        verifyRoundEnv_inner_noTickKeyGen C κ z (dummyAdversary 2 _ _) fun q _ hq =>
          (ProbOracleComp.QueriesSatisfy.query
            (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
            fun _ => OracleComp.QueriesSatisfy.pure _⟩
  obtain ⟨T, hTwit⟩ :=
    jucSigPlain_emulatesOn_admissible_of_eufcma 2 S hS (jucSigPlainNetPort 2)
      dropTickVerifyAdv hDropElig
  exact ⟨dropTickVerifyAdv, verifyRoundEnv, dropTickVerifyAdv_ne_dummy,
    ⟨T, hTwit, hTwit.close C verifyRoundEnv hDropTests⟩,
    (jucSigPlain_dummy_witness 2 S hS).close C verifyRoundEnv hDumTests⟩

/-! ### 3. Unconditional execution/output-law checks & `.tickSign` accept/reject regressions -/

example :
    let eAcc : SigState := { signerCorrupt := false, vk := some [], pendingSign := some [true] }
    let eRej : SigState :=
      { signerCorrupt := false, vk := some [], pendingSign := some [true],
        verifyTable := [(false, [], [true], [])] }
    -- (a) Honest key-generation trace produces `true` with probability 1.
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        keyGenRoundEnv 0 []).eval true = 1 ∧
    -- (b) Observed output on suppressed `.tickVerify`: `false` vs `true`.
    (exec (jucSigPlainProtocol 2 toyConstSig) dropTickVerifyAdv ∅
        verifyRoundEnv 0 []).eval false = 1 ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        verifyRoundEnv 0 []).eval true = 1 ∧
    -- (c) `jucSigPlainDummySim` `.tickSign` acceptance clears `pendingSign` and `pendingSignLen`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ⟨eAcc, [], [], 2⟩ =
      pure (.inr (.inr (.inr ())),
        ⟨{ signerCorrupt := false, vk := some [], pendingSign := none, sigOut := some [],
            signedPairs := [([], [true])] }, [], [], 0⟩) ∧
    -- (d) `jucSigPlainDummySim` `.tickSign` rejection preserves `pendingSign` and `pendingSignLen`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ⟨eRej, [], [], 2⟩ =
      pure (.inr (.inr (.inr ())), ⟨eRej, [], [], 2⟩) := by
  intro eAcc eRej
  let P0 := corruptRouter (∅ : Finset (Fin 2)) (jucSigPlainProtocol 2 toyConstSig 0 ∅)
  let mkSt : JucState 2 → SigSlots → Bool → P0.State :=
    fun j sl reg => (j, sl, (([], []), reg))
  have hP0_init : P0.init = pure (mkSt {} {} false) := by
    simp only [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, jucSigHybrid, sigProtocol,
      HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
      toyConstSig, Machine.comp, pure_bind]
    rfl
  have hstep : ∀ {α : Type} (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2)
      (k : _ → ProbOracleComp _ α) (s : P0.State) (r) (s' : P0.State),
      (P0.handle q).run s = pure (r, s') →
      P0.runFrom (ProbOracleComp.query q >>= k) s = P0.runFrom (k r) s' :=
    fun q k s r s' h => by rw [Machine.runFrom_bind, Machine.runFrom_query, h, pure_bind]
  have hclose : ∀ {Q R : Type}
      (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
      (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Q R)
      (prog : ProbOracleComp _ Bool) (b : Bool) (sf : P0.State),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (A 0 ∅)).link (env 0 []) = prog →
      P0.runFrom prog (mkSt {} {} false) = pure (b, sf) →
      (exec (jucSigPlainProtocol 2 toyConstSig) A ∅ env 0 []).eval b = 1 := by
    intro Q R A env prog b sf hA hP
    rw [exec, execMachine, Machine.run, Machine.link_comp, hA, Machine.link, hP0_init]
    change (Machine.closeProgram (ProbOracleComp.sample (pure (mkSt {} {} false)) >>= fun s =>
      Prod.fst <$> P0.runFrom prog s)).eval b = 1
    rw [ProbOracleComp.sample_pure, pure_bind, hP, map_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_apply_self]
  have hDumLink : ∀ (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR 0 ∅)).link (env 0 []) =
        env 0 [] := fun env => by
    simp [dummyAdversary, liftAdversary, Machine.liftRight_id, Machine.link_id]
  have hDropLink :
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dropTickVerifyAdv 0 ∅)).link (verifyRoundEnv 0 []) = (do
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inr (.inr (.inl (.submit 1 0))))
          let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
          pure out.isSome) := by
    let D := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
      (dropTickVerifyAdv 0 ∅)
    let u0 : D.State := ()
    have hD1 : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput),
        (D.handle (Sum.inl q)).run u0 =
          (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inl q) := fun _ => rfl
    have hD2 : (D.handle (Sum.inr (.inr (.inl (.submit 1 0))))).run u0 =
        (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inr (.inr (.inl (.submit 1 0)))) := by
      dsimp only [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram,
        dropTickVerifyAdv, StateT.run, ProbOracleComp.query]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      simp only [OracleComp.interpret_pure]
      exact (map_eq_bind_pure_comp _ _ _).symm
    have hD3 : (D.handle (Sum.inr (.inr (.inr (.inr .tickVerify))))).run u0 =
        pure (.inr (.inr (.inr ())), u0) := by
      simp [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram, dropTickVerifyAdv,
        StateT.run, OracleComp.interpret_pure]
    change Prod.fst <$> (ProbOracleComp.sample (pure u0) >>= fun s =>
      D.runFrom (verifyRoundEnv 0 []) s) = _
    rw [ProbOracleComp.sample_pure, pure_bind]
    dsimp only [verifyRoundEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD2, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD3, pure_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_pure, map_pure]
  have hP0_party : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      (j : JucState 2) (sl : SigSlots) (reg : Bool),
      (P0.handle (.inl (i, req))).run (mkSt j sl reg) =
        let r1 := sl.onInput (if reg then some ([] : List Bool) else none) i (sigPoll i)
        let r2 := j.onParty r1.1 i req
        pure (r2.1, mkSt r2.2 r1.2 reg) := by
    intro i req j sl reg
    simp only [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, toyConstSig, Machine.comp, StateT.run, liftParty,
      Finset.notMem_empty, ↓reduceIte]
    rfl
  have hP0_tickKG : ∀ (j : JucState 2) (sl : SigSlots),
      sl.keyGenPending = true →
      (P0.handle (.inr (.inr (.inr (.inr .tickKeyGen))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())), mkSt j { sl with keyGenPending := false } true) := by
    rintro j ⟨_, ps, so, pv, vo⟩ rfl; rfl
  have hP0_tickVer : ∀ (j : JucState 2) (sl : SigSlots) (trip : List Bool × List Bool × List Bool),
      sl.pendingVerify = some trip →
      (P0.handle (.inr (.inr (.inr (.inr .tickVerify))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())),
          mkSt j { sl with pendingVerify := none, verifyOut := some true } false) := by
    rintro j ⟨kg, ps, so, _, vo⟩ trip rfl; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 0 ⟨0, .keyGen⟩).2
    let j1' : JucState 2 := j1.fetchKey none 0 none
    let j2 : JucState 2 := j1'.fetchKey none 0 (some [])
    let j3 : JucState 2 := (j2.onParty none 0 ⟨0, .pollKey⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) keyGenRoundEnv
      (keyGenRoundEnv 0 []) true (mkSt j3 {} true) (hDumLink keyGenRoundEnv) ?_
    have hk1 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j1' { keyGenPending := true } false) := rfl
    have hk2 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1' {} true) =
        pure (.inr (.inl ()), mkSt j2 {} true) := rfl
    have hp3 : (P0.handle (.inl (0, ⟨0, .pollKey⟩))).run (mkSt j2 {} true) =
        pure (some (.key []), mkSt j3 {} true) := rfl
    dsimp only [keyGenRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 0 ⟨0, .keyGen⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hk1, hstep _ _ _ _ _ (hP0_tickKG j1' _ rfl),
      hstep _ _ _ _ _ hk2, hstep _ _ _ _ _ hp3]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let j3 : JucState 2 := (j2.onParty none 1 ⟨0, .pollVerify⟩).2
    refine hclose dropTickVerifyAdv verifyRoundEnv _ false (mkSt j3 sl2 false) hDropLink ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl2 false) =
        pure (none, mkSt j3 sl2 false) := rfl
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let sl3 : SigSlots := { verifyOut := some true }
    let j3 : JucState 2 := (j2.onParty (some (.verified true)) 1 ⟨0, .pollVerify⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) verifyRoundEnv
      (verifyRoundEnv 0 []) true (mkSt j3 sl3 false) (hDumLink verifyRoundEnv) ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl3 false) =
        pure (some (.verified true), mkSt j3 sl3 false) := rfl
    dsimp only [verifyRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ (hP0_tickVer j2 sl2 _ rfl)]
    change P0.runFrom _ (mkSt j2 sl3 false) = _
    rw [hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eAcc, StateT.run, subReply,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, untagSession, splitSessionTag, ProbOracleComp.sample_pure]
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eRej, StateT.run, subReply,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, ProbOracleComp.sample_pure]

section

open Computational NNReal

/-! ### 4. Corrupt-signer and honest-signer concrete bounds -/

example :
    -- (a) Corrupt-signer (`0 ∈ {0}`) concrete `RuntimeBudget` instantiation on `dropTickVerifyAdv`
    -- and `verifyRoundEnv`, plus exact `0`-error execution and `IndistinguishableWithin`.
    ∃ sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR,
      Game.advantage
        (sampled (exec (jucSigPlainProtocol 2 toyConstSig) dropTickVerifyAdv {0} verifyRoundEnv)
          (fun _ => pure []) 0)
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol sim {0} verifyRoundEnv)
          (fun _ => pure []) 0) = 0 := by
  obtain ⟨sim, hw⟩ := jucSigPlain_corrupt_concreteEmulates_runtime 2 toyConstSig
    (jucSigPlainNetPort 2) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) dropTickVerifyAdv
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  obtain ⟨bR, -, hminR, hWinR⟩ := exists_polyRuntimeSchedule verifyRoundEnv_isPPT
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn (fun _ => 0)
    ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩
  have hle := hw.bound 0 (bR 0) {0} verifyRoundEnv (fun _ => pure [])
    ⟨by simp [jucSigPlainCorruptSource], hminR 0, hWinR 0⟩
  exact ⟨sim, le_antisymm (by simpa only [Pi.zero_apply] using hle) bot_le⟩

example (S : WordSignatureScheme) :
    -- (b) Honest-signer (`0 ∉ ∅`) `ucWithinCalls` (`4`-query `verifyRoundEnv`) bound and
    -- existential `cap` from `sigProtocolCap_of_noTickKeyGen` feeding both
    -- `advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn` and `isOraclePPT_jucPlainCutForger`.
    (∀ pk, ((ucForger S ∅ (innerTester (jucSigHybrid 2) ∅ (dummyAdversary 2 _ _)
        verifyRoundEnv) (fun _ => pure [])) 0 pk).IsQueryBounded
        (ucAbsorbBound (ucAbsorbBound 4 1) 3)) ∧
    (∃ cap : EnvParam → ℕ,
      Game.advantage
        (sampled (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv ∅ verifyRoundEnv)
          (fun _ => pure []) 0)
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigPlainDummySim 2 S) dropTickVerifyAdv) ∅ verifyRoundEnv)
          (fun _ => pure []) 0) ≤
        Game.succProbability (ProbComp.eval
          (S.eufCmaGame (sigCutForger S ∅ (innerTester (jucSigHybrid 2) ∅
            dropTickVerifyAdv verifyRoundEnv) (fun _ => pure []) cap cap) 0)) ∧
      IsOraclePPT (encProd encBits encBits) (sigCutForger S ∅
        (innerTester (jucSigHybrid 2) ∅ dropTickVerifyAdv verifyRoundEnv)
        (fun _ => pure []) cap cap)) := by
  have hZ4 : ucWithinCalls 0 4 ⟨∅, verifyRoundEnv, ([] : List Bool)⟩ := by
    dsimp only [ucWithinCalls, verifyRoundEnv, ProbOracleComp.query]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.pure _ 0 : OracleComp.IsCostBounded _ _ 0)).mono ?_
    decide
  have hA1 : (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR 0 ∅).IsBounded 1 :=
    Machine.isBounded_id _
  have hcalls := advantage_jucSigPlain_withinCalls_le 2 S (dummyAdversary 2 _ _)
    ⟨∅, verifyRoundEnv, []⟩ hA1 hZ4
  obtain ⟨cap, hcapPoly, hfit⟩ := sigProtocolCap_of_noTickKeyGen S ∅ _ fun κ z =>
    verifyRoundEnv_inner_noTickKeyGen ∅ κ z dropTickVerifyAdv fun q _ hq => by
      rcases q with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
      all_goals
        exact (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
          fun _ => OracleComp.QueriesSatisfy.pure _
  have hcut := advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn 2 S dropTickVerifyAdv ∅
    verifyRoundEnv (fun _ => pure []) cap (fun _ => hfit) 0
  have hCutPpt := isOraclePPT_jucPlainCutForger 2 S (jucSigPlainNetPort 2) dropTickVerifyAdv
    dropTickVerifyAdv_isPPT ∅ verifyRoundEnv verifyRoundEnv_isPPT
    (dropTickVerifyAdv_cap ∅ verifyRoundEnv) (fun _ => pure [])
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn cap cap hcapPoly hcapPoly
  exact ⟨hcalls.1, ⟨cap, hcut, hCutPpt⟩⟩

/-! ### 5. Converse, non-necessity of untagged EUFCMA, and `< 1` / `= 1` UC separations -/

example
    (sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR) :
    -- (a) Concrete `toyConstSig` checks (`untaggedBypassSig`, `tagForger`, `jucPlainForgerEnv`
    -- strict PPT, and `1` distinguishing advantage) without uninstantiated scheme hypotheses.
    (exec (jucSigPlainProtocol 2 (untaggedBypassSig 2 toyConstSig)) (dummyAdversary 2 _ _) ∅
      (jucPlainForgerEnv 2 0 zeroPairForger) 0 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol sim ∅
      (jucPlainForgerEnv 2 0 zeroPairForger) 0 []).eval = PMF.pure false ∧
    IsOraclePPT (encProd encBits encBits) (tagForger (0 : Fin 2) zeroPairForger) ∧
    (jucPlainForgerEnv 2 0 zeroPairForger).IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) ∧
    Game.advantage
      (ucDummyGame (jucSigPlainProtocol 2 toyConstSig)
        ⟨∅, jucPlainForgerEnv 2 0 zeroPairForger, []⟩ 0)
      (ucGame (fsig.multiSession (Fin 2)).toProtocol sim
        ⟨∅, jucPlainForgerEnv 2 0 zeroPairForger, []⟩ 0) = 1 := by
  refine ⟨?_, eval_exec_multiSig_jucPlainForgerEnv 2 0 sim zeroPairForger 0 [],
    isOraclePPT_tagForger 0 isOraclePPT_zeroPairForger,
    isPPT_jucPlainForgerEnv 2 0 isOraclePPT_zeroPairForger, ?_⟩
  · rw [eval_exec_jucSigPlain_untaggedBypassSig_eq 2 toyConstSig (dummyAdversary 2 _ _)
      (C := ∅) (by decide) (jucPlainForgerEnv 2 0 zeroPairForger) 0 [],
      eval_exec_jucSigPlain_jucPlainForgerEnv]
    simp [WordSignatureScheme.eufCmaGame, toyConstSig, tagForger, zeroPairForger]
  · rw [advantage_jucSigPlain_jucPlainForgerEnv]
    simp [WordSignatureScheme.eufCmaGame, toyConstSig, tagForger, zeroPairForger,
      Game.succProbability]

example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    -- (b) Derivable `(S, hS)` guarantees: honest-verifier `untaggedBypassSig` closeness on concrete
    -- `dropTickVerifyAdv` + `verifyRoundEnv` at `C = {0}`, `(dyadicBrokenSig S 1 0).EUFCMA`,
    -- and an asymptotic `< 1` (`1/2 + neg`) upper bound for `dyadicBrokenSig S 1 1`.
    (∃ sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR,
      Game.Indistinguishable
        (sampled (exec (jucSigPlainProtocol 2 (untaggedBypassSig 2 S)) dropTickVerifyAdv {0}
          verifyRoundEnv))
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol sim {0} verifyRoundEnv))
        (IsPPTOn encUnary encBits)) ∧
    (dyadicBrokenSig S 1 0).EUFCMA ∧
    (∀ forger, IsOraclePPT (encProd encBits encBits) forger →
      ∃ neg : ℕ → ℝ≥0, Negligible neg ∧ ∀ κ,
        Game.succProbability (ProbComp.eval ((dyadicBrokenSig S 1 1).eufCmaGame forger κ)) ≤
          (1 : ℝ≥0) / 2 + neg κ) := by
  obtain ⟨sim, hw⟩ := jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig 2 S hS
    (jucSigPlainNetPort 2) dropTickVerifyAdv ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hcap := sigProtocolCap_of_noTickKeyGen (untaggedBypassSig 2 S) {0} _ fun κ z =>
    verifyRoundEnv_inner_noTickKeyGen {0} κ z dropTickVerifyAdv fun q _ hq => by
      rcases q with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
      all_goals
        exact (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
          fun _ => OracleComp.QueriesSatisfy.pure _
  have h0eu : (dyadicBrokenSig S 1 0).EUFCMA := WordSignatureScheme.EUFCMA.of_negligible
    fun forger hf => negligible_of_le (hS.negligible (dyadicBranchForger forger)
      (isOraclePPT_dyadicBranchForger hf)) fun κ => by
      simpa using succProbability_eufCmaGame_dyadicBrokenSig_le S 1 0 forger κ
  refine ⟨⟨sim, hw.close {0} verifyRoundEnv ⟨verifyRoundEnv_isPPT,
      ⟨dropTickVerifyAdv_cap {0} verifyRoundEnv, hcap⟩, by decide⟩⟩, h0eu,
    fun forger hf => ⟨_, hS.negligible (dyadicBranchForger forger)
      (isOraclePPT_dyadicBranchForger hf), fun κ => by
      have hle := succProbability_eufCmaGame_dyadicBrokenSig_le S 1 1 forger κ
      simpa using hle⟩⟩

example
    (sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR)
    (minCap₁ minCap₂ : ℕ → ℕ) (hpoly : PolynomiallyBounded minCap₁)
    (Φppt : ℕ → PPTEnvBudget → PPTEnvBudget) (Φrun : ℕ → RuntimeBudget → RuntimeBudget) :
    -- Parameterized `< 1` (`1/2`) and `= 1` UC separations for `dyadicBrokenSig toyConstSig`
    -- (using `dyadicBrokenSig toyConstSig 1 1` at `< 1/4 < 1/2` refutation threshold via
    -- `zeroPairForger`, since `toyConstSig` is not `EUFCMA`, alongside the `(S, hS)` example above
    -- giving the genuine `< 1` asymptotic upper bound across `Within`, `PPTEnvBudget`,
    -- `RuntimeBudget`, and `EmulatesOn`).
    Game.succProbability
        (ProbComp.eval ((dyadicBrokenSig toyConstSig 1 1).eufCmaGame zeroPairForger 0)) =
      (1 : ℝ≥0) / 2 ∧
    Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig toyConstSig 1 1).eufCmaGame (tagForger (0 : Fin 2) zeroPairForger) 0)) =
      (1 : ℝ≥0) / 2 ∧
    Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig toyConstSig 1 2).eufCmaGame (tagForger (0 : Fin 2) zeroPairForger) 0)) =
      1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1)))
        (ucGame (fsig.multiSession (Fin 2)).toProtocol sim)
        (fun _ (_ : Unit) (t : UCTest 2 _ _ _ _) =>
          t.corrupted = ∅ ∧ (t.env 0 t.aux).IsQueryBounded 9)
        (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ ConcreteEmulates
        (ConcreteProfile.ofPPTBudget (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigTarget 2 _ _) minCap₂)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol Φppt (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2)) minCap₁)
        (ConcreteProfile.ofRuntime (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigTarget 2 _ _) minCap₂)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol Φrun (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ Computational.EmulatesOn (jucPartyPort 2) (jucSigPlainNetPort 2)
        (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2))
        (jucSigTarget 2 _ _)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol ∧
    ¬ Computational.EmulatesOn (jucPartyPort 2) (jucSigPlainNetPort 2)
        (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 2) (jucSigPlainNetPort 2))
        (jucSigTarget 2 _ _)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 2))
        (fsig.multiSession (Fin 2)).toProtocol := by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hZppt := isPPT_jucPlainForgerEnv 2 (0 : Fin 2) isOraclePPT_zeroPairForger
  obtain ⟨bP, -, hminP, hWinP⟩ := exists_polyPPTEnvSchedule hZppt hdraw minCap₁ hpoly
  obtain ⟨bR, -, hminR, hWinR⟩ := exists_polyRuntimeSchedule hZppt hdraw minCap₁ hpoly
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    not_jucSigPlain_emulatesOn_dyadic 2 toyConstSig 1 1 (by decide),
    not_jucSigPlain_emulatesOn_dyadic 2 toyConstSig 1 2 (by decide)⟩
  · rw [succProbability_eufCmaGame_dyadicBrokenSig]; norm_num
  · rw [succProbability_eufCmaGame_tagForger_dyadicBrokenSig]; norm_num
  · rw [succProbability_eufCmaGame_tagForger_dyadicBrokenSig]; norm_num
  · refine not_jucSigPlain_indistinguishableWithin_dyadic (κ := 0) (r := ()) 0 toyConstSig sim _
      ⟨rfl, jucPlainForgerEnv_isQueryBounded 2 0 zeroPairForger 0 0
        (fun _ => OracleComp.IsCostBounded.pure _ _) []⟩ (by norm_num)
  · exact not_jucSigPlain_concreteEmulates_ppt_dyadic 2 0 toyConstSig 1 1 0 minCap₁ minCap₂ Φppt
      (fun _ _ => (1 : ℝ≥0) / 4) (bP 0) (hWinP 0) (hminP 0) (by norm_num)
  · exact not_jucSigPlain_concreteEmulates_runtime_dyadic 2 0 toyConstSig 1 1 0 minCap₁ minCap₂
      Φrun (fun _ _ => (1 : ℝ≥0) / 4) (bR 0) (hWinR 0) (hminR 0) (by norm_num)

end

/-! ### 6. Standalone `fsig_multiSession_isPPT` closed execution check -/

section MultiSessionPPT

private def fsigDeliverKeyPrefix : List Bool :=
  (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩)

private theorem query_fsigDeliverKey_eq (u : List Bool) :
    (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverKeyGen u⟩) =
      fsigDeliverKeyPrefix ++ u := rfl

/-- Two-session (`Fin 2`) environment directly querying `fsig.multiSession (Fin 2)` (via
`dummyAdversary`): registers the `(κ, z)`-dependent key `z ++ List.replicate κ true` in session
`0`, verifies session `0` outputs that key while untouched session `1` stays `none`, and outputs
the key's leading bit. -/
private def fsigMultiKeyIsoEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucIdealQ 2) (RoutedNetR SigOutput SigBackR) :=
  fun κ z =>
    let key := z ++ List.replicate κ true
    do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen key⟩))
      let o0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      let o1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))
      pure (decide (o0 = some (.key key)) && decide (o1 = none) && key.headD false)

private theorem fsigMultiKeyIsoEnv_isPPT :
    fsigMultiKeyIsoEnv.IsPPT (jucPartyPort 2) (jucIdealNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  let keyOf (e : EnvParam) := e.aux ++ List.replicate e.secParam true
  let fin (e : EnvParam) (w0 w1 : List Bool) :=
    decide ((jucPartyPort 2).replyDecoder.decode w0 = some (.key (keyOf e))) &&
      decide ((jucPartyPort 2).replyDecoder.decode w1 = none) && (keyOf e).headD false
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hdeliv : ComputableInPolyTime
      (fun e : EnvParam => fsigDeliverKeyPrefix ++ keyOf e) encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend (.const fsigDeliverKeyPrefix)
      (ComputableInPolyTime.bitsAppend (by fun_prop)
        ((by fun_prop : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary).of_enc_eq
          fun _ => rfl))
  let qProg (q : _) (e : EnvParam) := List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
      (iE.channel q, iE.request q)
  let qKey (e : EnvParam) := List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
      (iE.channel (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩)), fsigDeliverKeyPrefix ++ keyOf e)
  have hq : ∀ q, IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits (qProg q) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have _ : ComputableInPolyTime (fun k : List Bool => some (SigOutput.key k))
      encBits (jucPartyPort 2).reply :=
    (ComputableInPolyTime.bitsAppend (.const [true, false]) .id').of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun k : List Bool => k.headD false) encBits encBool :=
    Decoder.bool.computableInPolyTime
  have _ := (jucPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      fin p.1.1 p.1.2 p.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [fin]
  let pTail (e : EnvParam) := qProg (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)) e >>= fun w0 =>
    qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1)
  have htail : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool pTail :=
    (hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))).bind_with
      (second := fun e w0 =>
        qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1))
      (((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))).preprocess (.fst _ _)).bind_with
        (second := fun p w1 => pure (fin p.1 p.2 w1)) hfin.isOraclePPTOn)
  have h2 := (IsOraclePPTOn.query_take (Operation := iE.Channel)
    (iE.channel (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩))) hdeliv hlim).bind_with
    (second := fun e _ => pTail e) (htail.preprocess (.fst _ _))
  exact ((hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))).bind_with
    (second := fun e _ => qKey e >>= fun _ => pTail e) (h2.preprocess (.fst _ _))).congr
    fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [pTail, qProg, qKey, keyOf, fin]
      simp only [fsigMultiKeyIsoEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, query_fsigDeliverKey_eq]
      rfl

private theorem fsigMultiKeyIsoEnv_replyCap :
    Computational.ReplyCap
      (fun κ C => corruptRouter C ((fsig.multiSession (Fin 2)).toProtocol κ C))
      WordInterface.empty (jucPartyPort 2) (jucIdealNetPort 2) ∅ fsigMultiKeyIsoEnv := by
  refine ⟨fun e => e.aux.length + e.secParam + 16, by realize_ppt,
    fun e State oracle sO sInit hs0 => ?_⟩
  let M := corruptRouter (∅ : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol e.secParam ∅)
  let s0 : M.State := { secParam := e.secParam, corrupted := ∅, sessions := fun _ => none }
  obtain rfl : sInit = s0 := (PMF.mem_support_pure_iff _ _).mp hs0
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  let L := e.aux.length + e.secParam + 16
  let key := e.aux ++ List.replicate e.secParam true
  have hIn (x : SubSessionInput (Fin 2) SigInput) (s : M.State) :
      (M.handle (.inl (0, x))).run s =
        pure ((jucMultiInput 0 x s).1, (jucMultiInput 0 x s).2) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty (0 : Fin 2))]
    change ProbOracleComp.sample (((fsig.multiSession (Fin 2)).onInput 0 x).run s) = _
    rw [multi_onInput_run 2 0 x s]
    rfl
  let s1 : M.State := (jucMultiInput 0 ⟨0, .keyGen⟩ s0).2
  let s2 : M.State := (jucMultiNet ∅ (.inr ⟨0, .deliverKeyGen key⟩) s1).2
  let s3 : M.State := (jucMultiInput 0 ⟨0, .pollKey⟩ s2).2
  have hNet : (M.handle (.inr (.inr ⟨0, .deliverKeyGen key⟩))).run s1 =
      pure (.inr .ack, s2) :=
    multi_router_net 2 e.secParam ∅ (.inr ⟨0, .deliverKeyGen key⟩) s1
  have hl3 : (iE.reply (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      (jucMultiInput 0 ⟨0, .pollKey⟩ s2).1).length = e.aux.length + e.secParam + 2 := by
    change (e.aux ++ List.replicate e.secParam true).length + 2 = _
    simp only [List.length_append, List.length_replicate]
  change RepliesFitOn M WordInterface.empty iE e.replyBound L oracle _ s0 sO
  refine RepliesFitOn.query_of_run_eq_pure _ s0 s1 (hIn ⟨0, .keyGen⟩ s0) (Nat.zero_le L) ?_
  refine RepliesFitOn.query_of_run_eq_pure _ s1 s2 hNet ?_ ?_
  · exact (by decide : ((jucIdealNetPort 2).reply (.inr .ack)).length ≤ 16).trans
      (Nat.le_add_left 16 _)
  refine RepliesFitOn.query_of_run_eq_pure _ s2 s3 (hIn ⟨0, .pollKey⟩ s2) (by omega) ?_
  exact RepliesFitOn.query_of_run_eq_pure _ s3 _ (hIn ⟨1, .pollKey⟩ s3) (Nat.zero_le L)
    (.pure _ _ _)

-- Closed check exercising `fsig_multiSession_isPPT 2` directly on `fsig.multiSession (Fin 2)`:
-- verifies uniform strict-PPT closed execution with `dummyAdversary`, session isolation between
-- sessions `0` and `1`, and distinct `(κ, z)`-dependent output laws across distinct inputs.
example :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv κ z) ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 0 []).eval = PMF.pure false ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 0 [true]).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 1 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 1 [false]).eval = PMF.pure false := by
  have hEval (κ : ℕ) (z : List Bool) :
      (exec (fsig.multiSession (Fin 2)).toProtocol
        (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
        fsigMultiKeyIsoEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
    rw [exec_dummyAdversary]
    change PMF.pure (decide (some (SigOutput.key (z ++ List.replicate κ true)) =
        some (SigOutput.key (z ++ List.replicate κ true))) &&
      decide ((none : Option SigOutput) = none) &&
      (z ++ List.replicate κ true).headD false) = _
    simp only [decide_true, Bool.true_and]
  exact ⟨(fsigMultiKeyIsoEnv_isPPT.isPPT_run_of_reachable
      ((fsig_multiSession_isPPT 2).toProtocol.corruptRouter
        (WordPort.computable_partyIndex (jucIOPort 2))) ∅ fsigMultiKeyIsoEnv_replyCap).congr
      fun κ z => by rw [exec_dummyAdversary],
    hEval 0 [], hEval 0 [true], hEval 1 [], hEval 1 [false]⟩

end MultiSessionPPT


/-! ### 7. Ideal-shared `jucSigProtocol` `Profile.execCut` hardening & `#10521` separation -/

section ExecCutHardening

/-- Two-session (`Fin 2`) interactive environment for `jucSigProtocol 2` that registers the
`(κ, z)`-dependent key `z ++ List.replicate κ true` in session `0`, propagates it to session `1`
via joint state, checks that both sessions output that key, and outputs its leading bit. -/
private def jucTwoSessionKeyEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun κ z =>
    let key := z ++ List.replicate κ true
    do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr (.deliverKeyGen key)))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 1))))
      let o0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      let o1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))
      pure (decide (o0 = some (.key key)) && decide (o1 = some (.key key)) && key.headD false)

private theorem jucTwoSessionKeyEnv_isPPT :
    jucTwoSessionKeyEnv.IsPPT (jucPartyPort 2) (jucRealNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)
  let keyOf (e : EnvParam) := e.aux ++ List.replicate e.secParam true
  let fin (e : EnvParam) (w0 w1 : List Bool) :=
    decide ((jucPartyPort 2).replyDecoder.decode w0 = some (.key (keyOf e))) &&
      decide ((jucPartyPort 2).replyDecoder.decode w1 = some (.key (keyOf e))) &&
      (keyOf e).headD false
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hkey : ComputableInPolyTime keyOf encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop)
      ((by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.secParam)
        encEnvParam encUnary).of_enc_eq fun _ => rfl)
  have hdeliv : ComputableInPolyTime
      (fun e : EnvParam => iE.request (.inr (.inr (.inr (.inr (.deliverKeyGen (keyOf e)))))))
      encEnvParam encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, true, true, false]) hkey).of_enc_eq
      fun _ => rfl
  let qProg (q : _) (e : EnvParam) :=
    List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
        (iE.channel q, iE.request q)
  have hq : ∀ q, IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits (qProg q) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have hqKey := IsOraclePPTOn.query_take (Operation := iE.Channel)
    (iE.channel (.inr (.inr (.inr (.inr (.deliverKeyGen [])))))) hdeliv hlim
  have _ : ComputableInPolyTime (fun k : List Bool => some (SigOutput.key k))
      encBits (jucPartyPort 2).reply :=
    (ComputableInPolyTime.bitsAppend (.const [true, false]) .id').of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun k : List Bool => k.headD false) encBits encBool :=
    Decoder.bool.computableInPolyTime
  have _ := (jucPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      fin p.1.1 p.1.2 p.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [fin]
  have htail := (hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))).bind_with
    (second := fun e w0 =>
      qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1))
    (((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))).preprocess
      (ComputableInPolyTime.fst encEnvParam encBits)).bind_with
      (second := fun p w1 => pure (fin p.1 p.2 w1)) hfin.isOraclePPTOn)
  exact ((hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))).seq
    ((hq (.inr (.inr (.inl (.key 0))))).seq
      (hqKey.seq
        ((hq (.inr (.inr (.inl (.key 0))))).seq
          ((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩))).seq
            ((hq (.inr (.inr (.inl (.key 1))))).seq htail)))))).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [qProg, keyOf, fin]
      simp only [jucTwoSessionKeyEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl

private theorem jucTwoSessionKeyEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).requestCost
        (jucTwoSessionKeyEnv κ z) (B (κ, z)) := by
  refine ⟨fun p => p.1 + p.2.length + 256, by realize_ppt, fun κ z => ?_⟩
  refine (((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0)).mono ?_
  have hdel : ((jucRealNetPort 2).query
      (.inr (.inr (.inr (.deliverKeyGen (z ++ List.replicate κ true)))))).length =
      z.length + κ + 5 := by
    change (true :: true :: true :: true :: false :: (z ++ List.replicate κ true)).length = _
    simp only [List.length_cons, List.length_append, List.length_replicate]
  dsimp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.elim_inl, Sum.elim_inr]
  rw [hdel]
  have hc : ((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩)).length + 1 +
      (((jucRealNetPort 2).query (.inr (.inl (.key 0)))).length + 1) +
      (((jucRealNetPort 2).query (.inr (.inl (.key 0)))).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩)).length + 1) +
      (((jucRealNetPort 2).query (.inr (.inl (.key 1)))).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)).length + 1) ≤ 200 := by
    decide
  omega

private theorem eval_exec_jucTwoSessionKeyEnv_dummy (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅
      jucTwoSessionKeyEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
  rw [exec_dummyAdversary]
  change PMF.pure (decide (some (SigOutput.key (z ++ List.replicate κ true)) =
      some (SigOutput.key (z ++ List.replicate κ true))) &&
    decide (some (SigOutput.key (z ++ List.replicate κ true)) =
      some (SigOutput.key (z ++ List.replicate κ true))) &&
    (z ++ List.replicate κ true).headD false) = _
  simp only [decide_true, Bool.true_and]

-- Positive multi-session (`m = 2`, sessions `0` and `1`) `ExecCap`-admitted witness on
-- `jucSigProtocol 2`: verifies `jucSigExecCutSource` admission with `(κ, z.length)`-dependent
-- `requestCost` bound, ideal-side `ExecCap` carry via `jucSig_execCut_dummy_witness`, hardened
-- emulation via `jucSig_emulatesOn_execCut_admissible`, uniform strict-PPT closed executions via
-- `isPPT_ideal_exec_jucSig_execCut` and `isPPT_real_exec_jucSig_execCut`, and distinct
-- input-dependent output laws across distinct `z` (`[]` vs `[true]`) and `κ` (`0` vs `1`).
example :
    (jucSigExecCutSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∧
    (jucSigExecCutTarget 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (jucSigSim 2) ∅ jucTwoSessionKeyEnv ∧
    (∃ S, (jucSigExecCutTarget 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2) S ∧
      (jucSigExecCutTarget 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        S ∅ jucTwoSessionKeyEnv ∧
      Computational.Close
        (exec (jucSigProtocol 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅
          jucTwoSessionKeyEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol S ∅ jucTwoSessionKeyEnv)) ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigSim 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR)) ∅
      jucTwoSessionKeyEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (jucSigProtocol 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅ jucTwoSessionKeyEnv κ z) ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 0 []).eval = PMF.pure false ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 0 [true]).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 1 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 1 [false]).eval = PMF.pure false := by
  have hA : (jucSigExecCutSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩
  have hZ : (jucSigExecCutSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅ jucTwoSessionKeyEnv :=
    ⟨jucTwoSessionKeyEnv_isPPT, jucTwoSessionKeyEnv_cost⟩
  obtain ⟨S, hW⟩ := jucSig_emulatesOn_execCut_admissible 2 (jucRealNetPort 2) _ hA
  have hEval (κ : ℕ) (z : List Bool) :
      (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
        jucTwoSessionKeyEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
    rw [← eval_exec_jucSig_eq 2 ∅ jucTwoSessionKeyEnv κ z, eval_exec_jucTwoSessionKeyEnv_dummy]
  exact ⟨hA, (jucSig_execCut_dummy_witness 2).carry ∅ jucTwoSessionKeyEnv hZ,
    ⟨S, hW.eligible, hW.carry ∅ jucTwoSessionKeyEnv hZ, hW.close ∅ jucTwoSessionKeyEnv hZ⟩,
    isPPT_ideal_exec_jucSig_execCut 2 (jucRealNetPort 2) hA ∅ hZ,
    isPPT_real_exec_jucSig_execCut 2 (jucRealNetPort 2) hA ∅ hZ,
    hEval 0 [], hEval 0 [true], hEval 1 [], hEval 1 [false]⟩

/-! #### Negative `#10521` self-echoing witness against `fsig.multiSession (Fin 2)` -/

/-- Silent adversary on the unit control port: keeps `PUnit` state, sends 0 network queries,
returns `()`. -/
private def silentUnitAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle _ _ := pure ((), PUnit.unit) }

private theorem silentUnitAdv_isPPT :
    silentUnitAdv.IsPPT (jucRealNetPort 2) ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem silentUnitAdv_admissible :
    JucSigAdversaryAdmissible 2 ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ silentUnitAdv where
  steady := by
    obtain ⟨a⟩ := silentUnitAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨0, 0, fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private def extractVerifySig : RoutedNetR SigOutput SigBackR → List Bool
  | .inr (.verifyPending (some (_, _, sig))) => sig
  | _ => []

private theorem extractVerifySig_eq (r : RoutedNetR SigOutput SigBackR) :
    extractVerifySig r = ((verifyRequest r).map fun t => t.2.2).getD [] := by
  rcases r with _ | (_ | _ | (_ | _) | _) <;> rfl

private theorem computable_extractVerifySig_decode :
    ComputableInPolyTime (fun u : List Bool =>
      extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)) encBits encBits := by
  have _ := (jucIdealNetPort 2).replyDecoder.computableInPolyTime
  have _ := computable_verifyRequest
  have _ : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.2)
      encSigVerifyTriple encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encBits (encProd encBits encBits))
  simp only [extractVerifySig_eq]
  realize_ppt

private theorem extractVerifySig_decode_length_le (u : List Bool) :
    (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)).length ≤ u.length := by
  rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_, rest⟩⟩⟩⟩⟩
  all_goals try exact Nat.zero_le _
  change (dropDelimited (dropDelimited rest)).length ≤ rest.length + 5
  exact ((length_dropDelimited_le _).trans (length_dropDelimited_le rest)).trans (by omega)

/-- One corrupt-verifier (`1 ∈ C`) self-echo doubling round in session `0` of
`fsig.multiSession (Fin 2)`: submits `.verify [] [] (w ++ w)`, polls `pollVerify` to read
`w ++ w` back uncut, and clears `pendingVerify` with `deliverVerify false`. -/
private def fsigVerifyEchoStep (w : List Bool) :
    ProbOracleComp (netSpec (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) (List Bool) := do
  let _ ← ProbOracleComp.query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] (w ++ w)⟩))
  let r ← ProbOracleComp.query (.inr ⟨(0 : Fin 2), .pollVerify⟩)
  let _ ← ProbOracleComp.query (.inr ⟨(0 : Fin 2), .deliverVerify false⟩)
  pure (extractVerifySig r)

/-- Zero-state (`PUnit`), constant-reply (`Unit`) simulator that stays silent when `C ≠ {0, 1}`
and performs `κ + 1` corrupt-verifier echo-doubling rounds against `fsig.multiSession (Fin 2)`
when `C = {0, 1}`. -/
private def fsigEchoDoublingSim :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR Unit Unit := fun κ C =>
  { State := PUnit
    init := pure PUnit.unit
    handle _ _ :=
      if C = ({0, 1} : Finset (Fin 2)) then do
        let _ ← OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]
        pure ((), PUnit.unit)
      else pure ((), PUnit.unit) }

private def verifyQueryPrefix : List Bool :=
  (jucIdealNetPort 2).query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))

private theorem query_verify_eq (u : List Bool) :
    (jucIdealNetPort 2).query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] u⟩)) =
      verifyQueryPrefix ++ u := rfl

private def fsigEchoLowerStep (a : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let _ ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), verifyQueryPrefix ++ (w ++ w))
  let u ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .pollVerify⟩))
  let _ ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverVerify false⟩))
  pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u))

private theorem fsigEchoDoublingSim_step_ppt :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits
      (fun pair => fsigEchoLowerStep pair.1 pair.2) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        pair.1.1.replyBound) (encProd EArg encBits) encUnary := by
    unfold EArg encHandlerCall
    fun_prop
  have hq1 := IsOraclePPTOn.query_take ()
    (ComputableInPolyTime.bitsAppend (.const verifyQueryPrefix)
      (ComputableInPolyTime.bitsAppend (.snd EArg encBits) (.snd EArg encBits))) hlim
  have hq2 := IsOraclePPTOn.query_take ()
    (.const (encIn := encProd EArg encBits)
      ((jucIdealNetPort 2).query (.inr ⟨0, .pollVerify⟩))) hlim
  have hq3 := IsOraclePPTOn.query_take ()
    (.const (encIn := encProd EArg encBits)
      ((jucIdealNetPort 2).query (.inr ⟨0, .deliverVerify false⟩))) hlim
  have h12 := hq1.bind_with
    (second := fun p _ => List.take p.1.1.replyBound <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (jucIdealNetPort 2).query (.inr ⟨0, .pollVerify⟩)))
    (hq2.preprocess (.fst _ _))
  have h123 := h12.bind_with
    (second := fun p u =>
      (List.take p.1.1.replyBound <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool =>
        List Bool) ((), (jucIdealNetPort 2).query (.inr ⟨0, .deliverVerify false⟩))) >>= fun _ =>
        pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)))
    ((hq3.preprocess (.fst _ _)).bind_with
      (second := fun p _ => pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode p.2)))
      ((computable_extractVerifySig_decode.comp (.snd (encProd EArg encBits) encBits)).comp
        (.fst _ _) |>.isOraclePPTOn))
  exact h123.congr fun p _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
    simp only [fsigEchoLowerStep, bind_assoc])

private theorem fsigEchoDoublingSim_isPPT :
    fsigEchoDoublingSim.IsPPT (jucIdealNetPort 2)
      ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.secParam + 1) EArg encUnary := by realize_ppt [EArg, encHandlerCall]
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by realize_ppt [EArg, encHandlerCall]
  have hisAll : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      decide (x.1.corrupted = ({0, 1} : Finset (Fin 2)))) EArg encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2))) (encOut := encBool)
      (fun C : Finset (Fin 2) => decide (C = ({0, 1} : Finset (Fin 2))))).comp
      (by realize_ppt [EArg, encHandlerCall])
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encBits) (step := fsigEchoLowerStep) hcnt (ComputableInPolyTime.const [true])
    fsigEchoDoublingSim_step_ppt
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun a _ next hnext => by
      simp only [fsigEchoLowerStep, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨_, _, _, ⟨w, -, rfl⟩, _, _, hEq⟩ := hnext
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hEq
      exact ((extractVerifySig_decode_length_le _).trans
        (List.length_take_le a.1.replyBound w)).trans (Nat.le_add_left _ _))
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (IsOraclePPTOn.cond hisAll
      (hloop.map (ComputableInPolyTime.const (([] : List Bool), [])))
      ((ComputableInPolyTime.const (encIn := EArg) (encOut := encProd encBits encBits)
        (([] : List Bool), [])).isOraclePPTOn (Operation := Unit))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, fsigEchoDoublingSim, punitWordCodec, StateT.run,
          ProbOracleComp.lowerWith]
        by_cases hC : x.1.corrupted = ({0, 1} : Finset (Fin 2))
        · simp only [hC, ↓reduceIte, decide_true, map_eq_bind_pure_comp, ProbOracleComp.simulate,
            OracleComp.substitute_eq_interpret, OracleComp.interpret_bind,
            OracleComp.interpret_pure, OracleComp.interpret_iterate, bind_assoc, pure_bind,
            Function.comp_def]
          refine congrArg (fun p => p >>= fun _ => pure (([] : List Bool), []))
            (congrArg (fun step => OracleComp.iterate (x.1.secParam + 1) step [true])
              (funext fun w => by
                rw [← OracleComp.substitute_eq_interpret]
                change _ = ProbOracleComp.simulate _ (fsigVerifyEchoStep w)
                simp only [fsigVerifyEchoStep, fsigEchoLowerStep, ProbOracleComp.simulate_bind,
                  ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
                  WordInterface.lowerQuery, WordInterface.net, query_verify_eq, bind_map_left]))
        · simp only [hC, ↓reduceIte, decide_false, ProbOracleComp.simulate_pure, map_pure]
          rfl)
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem multiSig_runFrom_echoIter (κ k : ℕ) (w : List Bool)
    (t : (corruptRouter ({0, 1} : Finset (Fin 2))
      ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})).State) :
    ∃ r t', (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})).runFrom
        (OracleComp.iterate k (fun u =>
          Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
            (fsigVerifyEchoStep u)) w) t =
      pure (r, t') := by
  let M := corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})
  have hnet (q : JucIdealQ 2) (s : M.State) :
      (M.handle (.inr q)).run s = pure (jucMultiNet {0, 1} q s : _ × M.State) :=
    multi_router_net 2 κ {0, 1} q s
  induction k generalizing w t with
  | zero => exact ⟨w, t, rfl⟩
  | succ k ih =>
    obtain ⟨r1, t1, h1⟩ := ih w t
    rw [OracleComp.iterate_succ, Machine.runFrom_bind, h1, pure_bind]
    simp only [fsigVerifyEchoStep, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure]
    change ∃ r t', (((M.handle (.inr _)).run t1 >>= fun x =>
      (M.handle (.inr _)).run x.2 >>= fun y => (M.handle (.inr _)).run y.2 >>= fun z =>
        pure (extractVerifySig y.1, z.2))) = pure (r, t')
    simp only [hnet]
    exact ⟨_, _, rfl⟩

private theorem fst_map_runFrom_eq_of_intertwine {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M1 M2 : Machine I E) (prog : ProbOracleComp E α)
    (hstep : ∀ q x y (k1 : E q × M1.State → ProbOracleComp I α)
      (k2 : E q × M2.State → ProbOracleComp I α),
      (∀ r x' y', k1 (r, x') = k2 (r, y')) →
      ((M1.handle q).run x >>= k1) = ((M2.handle q).run y >>= k2))
    (s1 : M1.State) (s2 : M2.State) :
    Prod.fst <$> M1.runFrom prog s1 = Prod.fst <$> M2.runFrom prog s2 := by
  refine (map_eq_pure_bind _ _).trans (Eq.trans ?_ (map_eq_pure_bind _ _).symm)
  exact Machine.runFrom_intertwine M1 M2 (fun _ => True) (fun _ _ => True) prog
    (.of_forall (fun q => by cases q <;> trivial) _) s1 s2 trivial (fun p => pure p.1)
    (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q x y k1 k2 _ _ hk =>
      hstep q x y k1 k2 fun r x' y' => hk r x' y' trivial

private theorem absorb_fsigEchoDoublingSim_of_ne {C : Finset (Fin 2)}
    (hC : C ≠ ({0, 1} : Finset (Fin 2)))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    absorbAdversary C fsigEchoDoublingSim Z κ z =
      absorbAdversary C (compSim (jucSigSim 2) silentUnitAdv) Z κ z := by
  let M1 := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (fsigEchoDoublingSim κ C)
  let M2 := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (compSim (jucSigSim 2) silentUnitAdv κ C)
  let s1 : M1.State := PUnit.unit
  let s2 : M2.State := (PUnit.unit, { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
  have hi1 : M1.init = pure s1 := rfl
  have hi2 : M2.init = pure s2 := by
    simp [M2, s2, liftAdversary, compSim, Machine.liftRight, Machine.comp, silentUnitAdv, jucSigSim]
  change M1.link (Z κ z) = M2.link (Z κ z)
  rw [Machine.link, Machine.link, hi1, hi2, ProbOracleComp.sample_pure,
    ProbOracleComp.sample_pure, pure_bind, pure_bind]
  refine fst_map_runFrom_eq_of_intertwine M1 M2 (Z κ z) (fun q x y k1 k2 hk => ?_) s1 s2
  rcases q with pq | ⟨⟩
  · simp only [M1, M2, liftAdversary, Machine.liftRight, StateT.run, StateT.lift]
    exact congrArg _ (funext fun r => hk r x y)
  · rcases y with ⟨⟨⟩, y2⟩
    simp only [M1, M2, liftAdversary, compSim, Machine.liftRight, Machine.comp,
      fsigEchoDoublingSim, silentUnitAdv, StateT.run, hC, ↓reduceIte, Machine.runFrom_pure,
      map_pure, Machine.liftRightProgram_pure]
    exact hk () x (PUnit.unit, y2)

private theorem eval_exec_fsigEchoDoublingSim_all
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) silentUnitAdv {0, 1} Z κ z).eval =
      (exec (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} Z κ z).eval := by
  let M1 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (silentUnitAdv κ {0, 1})).comp
    (corruptRouter ({0, 1} : Finset (Fin 2)) (jucSigProtocol 2 κ {0, 1}))
  let M2 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (fsigEchoDoublingSim κ {0, 1})).comp
    (corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
  have hrun (s1 : M1.State) (s2 : M2.State) :
      Prod.fst <$> M1.runFrom (Z κ z) s1 = Prod.fst <$> M2.runFrom (Z κ z) s2 := by
    refine fst_map_runFrom_eq_of_intertwine M1 M2 (Z κ z) (fun q x y k1 k2 hk => ?_) s1 s2
    rcases q with ⟨i, req⟩ | ⟨⟩
    · have hi : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
      rcases x with ⟨⟨⟩, x2⟩
      rcases y with ⟨⟨⟩, y2⟩
      simp only [M1, M2, Machine.comp, liftAdversary, Machine.liftRight, StateT.run, StateT.lift,
        Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
        Machine.runFrom_pure]
      exact hk none (PUnit.unit, x2) (PUnit.unit, y2)
    · rcases y with ⟨⟨⟩, y2⟩
      obtain ⟨_, t', ht'⟩ := multiSig_runFrom_echoIter κ (κ + 1) [true] y2
      let r0 : execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit (.inr ()) := ()
      let y' : M2.State := (PUnit.unit, t')
      have h1 : (M1.handle (.inr ())).run x = pure (r0, x) := by
        rcases x with ⟨⟨⟩, x2⟩
        simp only [M1, r0, Machine.comp, liftAdversary, Machine.liftRight, silentUnitAdv,
          StateT.run, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
        rfl
      have h2 : (M2.handle (.inr ())).run (PUnit.unit, y2) = pure (r0, y') := by
        simp only [M2, r0, y', Machine.comp, liftAdversary, Machine.liftRight, fsigEchoDoublingSim,
          StateT.run, ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
        rw [show Machine.liftRightProgram _ (OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]) =
            OracleComp.iterate (κ + 1) (fun u => Machine.liftRightProgram _ (fsigVerifyEchoStep u))
              [true] from OracleComp.interpret_iterate _ (κ + 1) fsigVerifyEchoStep [true],
          Machine.runFrom_bind, ht', pure_bind, Machine.runFrom_pure, map_pure]
        rfl
      rw [h1, h2, pure_bind, pure_bind]
      exact hk r0 x y'
  obtain ⟨s1, _⟩ := M1.init.eval.support_nonempty
  obtain ⟨s2, _⟩ := M2.init.eval.support_nonempty
  have he1 (s : M1.State) := congrArg (fun p => (Machine.closeProgram p).eval) (hrun s s2)
  have he2 (s : M2.State) := congrArg (fun p => (Machine.closeProgram p).eval)
    ((hrun s1 s).symm.trans (hrun s1 s2))
  change (Machine.closeProgram (M1.link (Z κ z))).eval =
    (Machine.closeProgram (M2.link (Z κ z))).eval
  simp only [Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, he1, he2, PMF.bind_const]

private theorem eval_exec_fsigEchoDoublingSim_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) silentUnitAdv C Z κ z).eval =
      (exec (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim C Z κ z).eval := by
  by_cases hC : C = ({0, 1} : Finset (Fin 2))
  · exact hC ▸ eval_exec_fsigEchoDoublingSim_all Z κ z
  · have hAbs : absorbAdversary C fsigEchoDoublingSim Z =
        absorbAdversary C (compSim (jucSigSim 2) silentUnitAdv) Z :=
      funext fun κ' => funext fun z' => absorb_fsigEchoDoublingSim_of_ne hC Z κ' z'
    rw [congrArg ProbComp.eval (exec_eq_exec_dummy _ silentUnitAdv C Z κ z),
      eval_exec_jucSig_eq 2 C (absorbAdversary C silentUnitAdv Z) κ z,
      ← congrArg ProbComp.eval (exec_compSim _ (jucSigSim 2) silentUnitAdv C Z κ z),
      congrArg ProbComp.eval
        (exec_eq_exec_dummy _ (compSim (jucSigSim 2) silentUnitAdv) C Z κ z),
      ← hAbs, ← congrArg ProbComp.eval (exec_eq_exec_dummy _ fsigEchoDoublingSim C Z κ z)]

/-- Single-query environment that pings the adversary once on the unit control port and outputs
`true`. -/
private def jucPingEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Unit Unit) (Sum.inr ())
  pure true

private theorem jucPingEnv_isPPT :
    jucPingEnv.IsPPT (jucPartyPort 2) ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  let uPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
  let iE := WordInterface.exec (jucPartyPort 2) uPort
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits) (uPort.query ()))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hq.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rw [Functor.map_map, map_eq_bind_pure_comp]
      simp only [jucPingEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr, Sum.elim_inr,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rfl)

private theorem repliesFitOn_fsigEchoStep (κ L : ℕ) (w : List Bool) {α : Type}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucIdealQ 2)
        (RoutedNetR SigOutput SigBackR)) α)
    (t : MultiSessionState 2 (Fin 2) SigState)
    (hpv0 : (jucCopy t 0).pendingVerify = none)
    (hfit : RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
      (fun q => q.1.elim)
      (Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
        (fsigVerifyEchoStep w) >>= cont) t PUnit.unit) :
    ∃ t', (jucCopy t' 0).pendingVerify = none ∧ (w ++ w).length + 7 ≤ L ∧
      RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
          ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
        WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
        (fun q => q.1.elim) (cont (w ++ w)) t' PUnit.unit := by
  let M := corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  have step : ∀ {q : JucIdealQ 2} {k : _ → ProbOracleComp _ α} {s0},
      RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim)
        (ProbOracleComp.query (.inr q) >>= k) s0 PUnit.unit →
      ((jucIdealNetPort 2).reply (jucMultiNet {0, 1} q s0).1).length ≤ L ∧
        RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim)
          (k (jucMultiNet {0, 1} q s0).1) (jucMultiNet {0, 1} q s0).2 PUnit.unit := by
    intro q k s0 h
    generalize hp : (ProbOracleComp.query (spec := protocolSpec 2 _ _ _ _) (Sum.inr q) >>= k) =
      prog at h
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hnet : (M.handle (.inr q)).run s0 = pure (jucMultiNet {0, 1} q s0 : _ × M.State) :=
        multi_router_net 2 κ {0, 1} q s0
      have hm : ((jucMultiNet {0, 1} q s0 : _ × M.State), PUnit.unit) ∈
          (ProbOracleComp.runWith (fun q => q.1.elim)
            (ProbOracleComp.lowerWith WordInterface.empty 0 ((M.handle (.inr q)).run s0))
            PUnit.unit).support := by
        rw [runWith_lowerWith_empty, hnet]
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨_, Machine.mem_support_closeEval_pure.mpr rfl, rfl⟩
      exact ⟨fits _ hm, next _ hm⟩
  simp only [fsigVerifyEchoStep, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, bind_assoc, pure_bind] at hfit
  let t1 := (jucMultiNet {0, 1} (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] (w ++ w)⟩)) t).2
  obtain ⟨hlen, hfit3⟩ := step (step hfit).2
  have hpv : (jucCopy t1 0).pendingVerify = some ([], [], w ++ w) := by
    simp only [t1, jucMultiNet_inl, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
      jucMultiInput, jucCopy_update, Function.update_self, fsigOnInput_one,
      SigSlots.onVerifier, hpv0, Option.isNone_none]
  have hrep : (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .pollVerify⟩) t1).1 =
      .inr (.verifyPending (some ([], [], w ++ w))) := by
    change Sum.inr (SigBackR.verifyPending (jucCopy t1 0).pendingVerify) = _
    rw [hpv]
  rw [hrep] at hlen
  have hlen7 : ((jucIdealNetPort 2).reply (.inr (.verifyPending (some ([], [], w ++ w))))).length =
      (w ++ w).length + 7 := rfl
  let t2 := (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .pollVerify⟩) t1).2
  have hpv2 : (jucCopy t2 0).pendingVerify = some ([], [], w ++ w) := by
    change (jucCopy { t1 with sessions := Function.update t1.sessions 0 (some (jucCopy t1 0)) }
      0).pendingVerify = _
    rw [jucCopy_update, Function.update_self, hpv]
  have hpv3 : (jucCopy (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .deliverVerify false⟩) t2).2
      0).pendingVerify = none := by
    let upd := Function.update t2.sessions 0
      (some (fsigOnBackdoor (.deliverVerify false) (jucCopy t2 0)).2)
    change (jucCopy { t2 with sessions := upd } 0).pendingVerify = none
    dsimp only [upd]
    rw [jucCopy_update, Function.update_self]
    simp only [fsigOnBackdoor, hpv2]
  exact ⟨_, hpv3, by omega, by
    simpa only [t1, t2, hrep, extractVerifySig] using (step hfit3).2⟩

private theorem repliesFitOn_fsigEchoIter (κ L k : ℕ) (w : List Bool) {α : Type}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucIdealQ 2)
        (RoutedNetR SigOutput SigBackR)) α)
    (t : MultiSessionState 2 (Fin 2) SigState)
    (hpv0 : (jucCopy t 0).pendingVerify = none)
    (hfit : RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
      (fun q => q.1.elim)
      (OracleComp.iterate k (fun u =>
        Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
          (fsigVerifyEchoStep u)) w >>= cont) t PUnit.unit)
    (hk : 0 < k) :
    2 ^ k * w.length + 7 ≤ L := by
  induction k generalizing w t with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    obtain ⟨t1, hpv1, hlen, hnext⟩ := repliesFitOn_fsigEchoStep κ L w _ t hpv0 hfit
    cases k with
    | zero =>
      simp only [List.length_append] at hlen ⊢
      omega
    | succ k' =>
      have hrec := ih (w ++ w) t1 hpv1 hnext (Nat.succ_pos k')
      simp only [List.length_append, pow_succ] at hrec ⊢
      linarith

private theorem not_protocolCap_fsigEchoDoublingSim :
    ¬ Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
        (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} jucPingEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hcap_le : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  let t0 : MultiSessionState 2 (Fin 2) SigState :=
    { secParam := κ, corrupted := {0, 1}, sessions := fun _ => none }
  have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun q => q.1.elim) PUnit.unit t0
    ((PMF.mem_support_pure_iff _ _).mpr rfl)
  have habs : absorbAdversary ({0, 1} : Finset (Fin 2)) fsigEchoDoublingSim jucPingEnv κ [] =
      OracleComp.iterate (κ + 1) (fun u =>
        Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
          (fsigVerifyEchoStep u)) [true] >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, jucPingEnv, fsigEchoDoublingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, ↓reduceIte,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
    rw [show Machine.liftRightProgram _ (OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]) =
        OracleComp.iterate (κ + 1) (fun u => Machine.liftRightProgram _ (fsigVerifyEchoStep u))
          [true] from OracleComp.interpret_iterate _ (κ + 1) fsigVerifyEchoStep [true]]
  rw [habs] at hfit
  have hlow := repliesFitOn_fsigEchoIter κ (cap ⟨κ, 0, []⟩) (κ + 1) [true]
    (fun _ => pure true) t0 rfl hfit (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hlow
  omega

-- Negative `#10521` self-echoing witness against `fsig.multiSession (Fin 2)`:
-- `fsigEchoDoublingSim` is a valid `Computational.Witness` for `jucSigSource 2` to uncapped
-- `jucSigTarget 2 Unit Unit` (`Profile.all`) against `silentUnitAdv` (advantage 0 for every
-- `C, Z, κ, z`, and `jucPingEnv` is tested by `jucSigSource 2`), yet fails `ProtocolCap` on
-- `fsig.multiSession (Fin 2)` and is rejected by `jucSigExecCutTarget 2` (`Profile.execCut`).
example :
    let uPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
    (jucSigSource 2 uPort).Eligible uPort silentUnitAdv ∧
    (jucSigSource 2 uPort).Tests (jucPartyPort 2) uPort silentUnitAdv {0, 1} jucPingEnv ∧
    Computational.Witness (jucPartyPort 2) uPort
      (jucSigSource 2 uPort) (jucSigTarget 2 Unit Unit)
      (jucSigProtocol 2) (fsig.multiSession (Fin 2)).toProtocol
      silentUnitAdv fsigEchoDoublingSim ∧
    ¬ Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
      (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} jucPingEnv ∧
    ¬ (jucSigExecCutTarget 2 uPort).Tests (jucPartyPort 2) uPort
      fsigEchoDoublingSim {0, 1} jucPingEnv :=
  ⟨⟨silentUnitAdv_isPPT, silentUnitAdv_admissible⟩,
    ⟨jucPingEnv_isPPT, trivial⟩,
    { eligible := ⟨fsigEchoDoublingSim_isPPT, trivial⟩
      carry _ _ h := ⟨h.1, trivial⟩
      close C Z _ := Computational.Close.of_eval_eq (eval_exec_fsigEchoDoublingSim_eq C Z) },
    not_protocolCap_fsigEchoDoublingSim,
    fun h => not_protocolCap_fsigEchoDoublingSim h.2.2⟩

end ExecCutHardening

/-! ### 8. Plain-model `jucSigPlainProtocol` `Profile.execCut` hardening (#10521) -/

section PlainExecCutHardening

open Computational (Witness EmulatesOn ConcreteProfile sampled exists_polyPPTEnvSchedule
  exists_polyRuntimeSchedule)

private def plainUPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def plainScalingDraw : ℕ → ProbComp (List Bool) := fun κ => pure (List.replicate κ true)

private theorem plainScalingDraw_isPPT : IsPPTOn encUnary encBits plainScalingDraw :=
  (show ComputableInPolyTime (fun κ => List.replicate κ true) encUnary encBits from
    (ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq fun _ => rfl).isPPTOn

/-- Two-query `(κ, z)`-scaling environment querying `sign (z ++ List.replicate κ true)` on session
`0` and `.tickVerify`, then returning `(z ++ List.replicate κ true).headD false`. -/
private def plainScalingEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun κ z => do
  let msg := z ++ List.replicate κ true
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign msg⟩))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inr (.inr (.inr .tickVerify))))
  pure (msg.headD false)

private theorem length_jucParty_sign0 (w : List Bool) :
    ((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .sign w⟩)).length = w.length + 5 := by
  change (false :: false :: true :: true :: false :: w).length = _
  simp only [List.length_cons]

private theorem plainScalingEnv_isPPT :
    plainScalingEnv.IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)
  let msgOf (e : EnvParam) := e.aux ++ List.replicate e.secParam true
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hmsg : ComputableInPolyTime msgOf encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop)
      ((by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.secParam)
        encEnvParam encUnary).of_enc_eq fun _ => rfl)
  have hq1 : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits fun e =>
      List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (Sum.inl (), iE.request (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign (msgOf e)⟩))) :=
    IsOraclePPTOn.query_take (Sum.inl ())
      ((ComputableInPolyTime.bitsAppend (.const [false, false, true, true, false]) hmsg).of_enc_eq
        fun _ => rfl) hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (Sum.inr ())
    (.const (encIn := encEnvParam) (iE.request (.inr (.inr (.inr (.inr .tickVerify)))))) hlim
  have hout : ComputableInPolyTime (fun p : EnvParam × List Bool => (msgOf p.1).headD false)
      (encProd encEnvParam encBits) encBool :=
    Decoder.bool.computableInPolyTime.comp (hmsg.comp (.fst encEnvParam encBits))
  exact (hq1.seq (hq2.bind_with (second := fun e _ => pure ((msgOf e).headD false))
    hout.isOraclePPTOn)).congr fun e _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (by
      simp only [plainScalingEnv, msgOf, iE, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr,
        Sum.elim_inl, Sum.elim_inr, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, bind_map_left]
      rfl)

private theorem plainScalingEnv_cost :
    HasPolyRequestCost (jucPartyPort 2) (jucSigPlainNetPort 2) plainScalingEnv := by
  refine ⟨fun p => p.1 + p.2.length + 32, by realize_ppt, fun κ z => ?_⟩
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.elim_inl, Sum.elim_inr]
  rw [length_jucParty_sign0, List.length_append, List.length_replicate]
  have ht : ((jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickVerify)))).length ≤ 16 := by
    decide
  omega

private theorem plainScalingEnv_not_const_cost (B : ℕ) :
    ∃ κ z, ¬ OracleComp.IsCostBounded
      (WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)).requestCost
      (plainScalingEnv κ z) B := by
  refine ⟨B, [], fun h => ?_⟩
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
  change ((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .sign (List.replicate B true)⟩)).length
    + 1 ≤ B at h1
  rw [length_jucParty_sign0, List.length_replicate] at h1
  omega

private theorem verifyRoundEnv_cost :
    HasPolyRequestCost (jucPartyPort 2) (jucSigPlainNetPort 2) verifyRoundEnv := by
  refine ⟨fun _ => 256, .const 256, fun _ _ => ?_⟩
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp only
  decide

private theorem verifyRoundEnv_drop_childCap (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C
      (Computational.innerTester (jucSigHybrid 2) C dropTickVerifyAdv verifyRoundEnv) :=
  sigProtocolCap_of_noTickKeyGen S C _ fun κ z =>
    verifyRoundEnv_inner_noTickKeyGen C κ z dropTickVerifyAdv fun q _ hq => by
      rcases q with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
      all_goals
        exact (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
          fun _ => OracleComp.QueriesSatisfy.pure _

private theorem jucPingEnv_cost : HasPolyRequestCost (jucPartyPort 2) plainUPort jucPingEnv := by
  refine ⟨fun _ => 8, .const 8, fun _ _ => ?_⟩
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  dsimp only
  decide

private theorem eval_exec_plainScalingEnv_toy (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol 2 toyConstSig)
      (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅ plainScalingEnv κ z).eval =
      PMF.pure ((z ++ List.replicate κ true).headD false) := by
  rw [exec_dummyAdversary]
  rfl

/-- Strict-PPT, `AdversaryRequestCostBounded` adversary on `plainUPort` that polls `pollKey` on
every activation and overwrites its state with the raw encoded reply word. It fails
`SteadyAdversaryAdmissible` because its reachable state grows with `replyBound`. -/
private def plainStashKeyAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      Unit Unit := fun _ _ =>
  { State := List Bool
    init := pure []
    handle _ _ := do
      let r ← ProbOracleComp.query (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      pure ((), (jucSigPlainNetPort 2).reply r) }

private theorem plainStashKeyAdv_isPPT :
    plainStashKeyAdv.IsPPT (jucSigPlainNetPort 2) plainUPort := by
  let net := jucSigPlainNetPort 2
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let q0 : JucPlainRoutedQ 2 := .inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const ()) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (([] : List Bool), w)) <$> (iN.reply q0 <$> ProbOracleComp.lowerWith iN
        x.1.replyBound (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun _ w => ([], w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := hmap.of_eq fun x => by
      dsimp only [wordHandle, plainStashKeyAdv, StateT.run, iN, net]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
    preserve := fun p _ _ y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [plainStashKeyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [ProbOracleComp.lowerWith_pure] at hzr
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  subst hyz
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem plainStashKeyAdv_costBounded :
    AdversaryRequestCostBounded (jucSigPlainNetPort 2) plainUPort plainStashKeyAdv :=
  ⟨fun _ _ => 6, .const 6, fun _ _ _ =>
    ((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono <| by
      dsimp only
      decide⟩

private theorem plainStashKeyAdv_not_steady :
    ¬ SteadyAdversaryAdmissible (jucSigPlainNetPort 2) plainUPort plainStashKeyAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := jucSigPlainNetPort 2
  let s0 : (plainStashKeyAdv 0 ∅).State := []
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let m := 2 * L + 1
  let keyR (f : Fin m → Bool) : JucPlainRoutedR := .inl (some (.key (List.ofFn f)))
  let replyOf (f : Fin m → Bool) : List Bool := net.reply (keyR f)
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  let req0 : (WordInterface.net plainUPort).Channel × List Bool := ((), [])
  have hlen (f : Fin m → Bool) : ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := by
    have hmem : (encUnit (), (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle plainStashKeyAdv (WordInterface.net net) (WordInterface.net plainUPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [plainStashKeyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨((), replyOf f),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨keyR f,
          (WordInterface.net net).mem_support_lowerWith_query
            (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)) (keyR f) cap
            (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f)), ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : (Fin m → Bool) → Fin (L + 1) × (Fin L → Bool) := fun f =>
    let w := (cert.codec 0 ∅).enc (replyOf f)
    (⟨w.length, Nat.lt_succ_of_le (hlen f)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun f₁ f₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf f₁)).length =
        ((cert.codec 0 ∅).enc (replyOf f₂)).length := congrArg (fun x => x.1.val) h
    have hw : (cert.codec 0 ∅).enc (replyOf f₁) = (cert.codec 0 ∅).enc (replyOf f₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen f₁)⟩
        simpa only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlenEq ▸ hi), Option.getD_some] using hbit
    have hdec := congrArg net.replyDecoder.decode ((cert.codec 0 ∅).enc.injective hw)
    simp only [replyOf, keyR, net.replyDecoder.decode_enc, Sum.inl.injEq,
      Option.some.injEq, SigOutput.key.injEq] at hdec
    exact List.ofFn_injective hdec
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  have hm : (L + 1) * 2 ^ L < 2 ^ m := calc
    (L + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Strict-PPT adversary echoing its accumulated `List Bool` state inside a corrupted-party `sign`
query while returning `()`. Unreachable states make it fail `AdversaryRequestCostBounded` and
`SteadyAdversaryAdmissible`, yet on `jucPingEnv` its state stays `[]` and
`isPPT_ideal_exec_jucSigPlain_compSim` certifies closed ideal strict PPT. -/
private def plainEchoStateAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      Unit Unit := fun _ _ =>
  { State := List Bool
    init := pure []
    handle _ st := do
      let _ ← ProbOracleComp.query (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign st⟩))
      pure ((), st) }

private theorem plainEchoStateAdv_isPPT :
    plainEchoStateAdv.IsPPT (jucSigPlainNetPort 2) plainUPort := by
  let net := jucSigPlainNetPort 2
  let iN := WordInterface.net net
  let Call := PPTParam 2 × (Unit × List Bool) × List Bool
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hst : ComputableInPolyTime (fun x : Call => x.2.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  have hlim : ComputableInPolyTime (fun x : Call => x.1.replyBound) EArg encUnary := by
    unfold EArg encHandlerCall
    fun_prop
  have hreq : ComputableInPolyTime
      (fun x : Call => net.query (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign x.2.2⟩))) EArg encBits :=
    (ComputableInPolyTime.bitsAppend (.const [false, false, false, true, true, false])
      hst).of_enc_eq fun _ => rfl
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign x.2.2⟩)) <$>
        ProbOracleComp.lowerWith iN x.1.replyBound
          (ProbOracleComp.query (spec := netSpec _ _)
            (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign x.2.2⟩))) :=
    iN.isOraclePPTOn_lowerWith_query (.const ()) hreq hlim
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) _ :=
    hq.map_with (f := fun x _ => (([] : List Bool), x.2.2)) (by realize_ppt)
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := hmap.of_eq fun x => by
      dsimp only [wordHandle, plainEchoStateAdv, StateT.run, iN, net]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [ProbOracleComp.lowerWith_pure, map_eq_bind_pure_comp]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hy => ?_ }⟩
  obtain ⟨_, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  dsimp only [plainEchoStateAdv, StateT.run] at hz
  rw [ProbOracleComp.lowerWith_bind] at hz
  obtain ⟨_, _, hp⟩ := OracleComp.mem_supportWith_freeMBind_iff.mp hz
  rw [ProbOracleComp.lowerWith_pure] at hp
  rw [OracleComp.eq_of_mem_supportWith_pure hp]
  exact Nat.le_refl _

private theorem plainEchoStateAdv_not_cost_not_steady :
    ¬ AdversaryRequestCostBounded (jucSigPlainNetPort 2) plainUPort plainEchoStateAdv ∧
      ¬ SteadyAdversaryAdmissible (jucSigPlainNetPort 2) plainUPort plainEchoStateAdv := by
  have hnc : ¬ AdversaryRequestCostBounded (jucSigPlainNetPort 2) plainUPort plainEchoStateAdv := by
    rintro ⟨budget, _, hbud⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    have h := (OracleComp.IsCostBounded.liftBind_iff.mp
      (hbud p [] (List.replicate (budget p []) true))).1
    change ((jucSigPlainNetPort 2).query
      (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .sign (List.replicate (budget p []) true)⟩))).length + 1 ≤
      budget p [] at h
    change (false :: false :: false :: true :: true :: false ::
      List.replicate (budget p []) true).length + 1 ≤ budget p [] at h
    simp only [List.length_cons, List.length_replicate] at h
    omega
  exact ⟨hnc, fun hs => hnc hs.requestCostBounded⟩

private theorem plainEchoStateAdv_cap (C : Finset (Fin 2)) :
    Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2) plainUPort
      plainEchoStateAdv C jucPingEnv := by
  apply Computational.ReplyCap.of_global
  exact Machine.IsReplyBounded.liftRight (iL := WordInterface.net (jucPartyPort 2))
    ⟨fun _ => 0, .const 0, fun _ _ _ x _ => by
      cases x.1
      exact le_rfl⟩

private theorem absorb_plainEchoStateAdv_ping_cost (C : Finset (Fin 2)) :
    HasPolyRequestCost (jucPartyPort 2) (jucSigPlainNetPort 2)
      (absorbAdversary C plainEchoStateAdv jucPingEnv) := by
  refine ⟨fun _ => 16, .const 16, fun _ _ => ?_⟩
  simp only [absorbAdversary, Machine.link, jucPingEnv, plainEchoStateAdv, liftAdversary,
    Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query, Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
    (by decide)

private def silentPlainUnitAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure ()
    handle _ _ := pure ((), ()) }

private def silentIdealUnitAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure ()
    handle _ _ := pure ((), ()) }

private theorem silentPlainUnitAdv_eligible :
    (jucSigPlainExecCutSource 2 plainUPort).Eligible plainUPort silentPlainUnitAdv := by
  have hppt : silentPlainUnitAdv.IsPPT (jucSigPlainNetPort 2) plainUPort := ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := .const 0
    preserve := fun _ _ _ _ hx => (OracleComp.mem_supportWith_map_iff.mp hx).elim
      fun _ ⟨_, h⟩ => h ▸ le_rfl }⟩
  obtain ⟨cert⟩ := hppt
  exact ⟨⟨cert⟩, cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

private theorem silentIdealUnitAdv_ppt_cost :
    silentIdealUnitAdv.IsPPT (jucIdealNetPort 2) plainUPort ∧
      AdversaryRequestCostBounded (jucIdealNetPort 2) plainUPort silentIdealUnitAdv :=
  ⟨⟨{ codec := fun _ _ => punitWordCodec
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      handle := (ComputableInPolyTime.const
        (([] : List Bool), ([] : List Bool))).isOraclePPTOn.congr
        fun _ _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) rfl
      normalize := ComputableInPolyTime.const []
      growth := fun _ _ => 0
      growth_poly := .const 0
      preserve := fun _ _ _ _ hx => (OracleComp.mem_supportWith_map_iff.mp hx).elim
        fun _ ⟨_, h⟩ => h ▸ le_rfl }⟩,
    fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

private theorem jucSig_compose_party_empty {NQ NR : Type} (Q : Protocol 2 SigInput SigOutput NQ NR)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hiC : i ∉ C) (req : SubSessionInput (Fin 2) SigInput)
    (j : JucState 2) (sq : (Q κ C).State)
    (hQ : ((Q κ C).handle (.inl (i, sigPoll i))).run sq = pure (none, sq)) :
    ((corruptRouter C (compose (jucSigHybrid 2) Q κ C)).handle (.inl (i, req))).run (j, sq) =
      pure ((j.onParty none i req).1, (j.onParty none i req).2, sq) := by
  dsimp only [corruptRouter, compose, hybridWrap, hybridWrapWith, jucSigHybrid, Machine.comp]
  simp only [hiC, ↓reduceIte]
  dsimp only [StateT.run]
  uc_norm [queryParty]
  simp only [hiC, ↓reduceIte]
  rw [hQ]
  uc_norm [Equiv.prodAssoc_apply]

/-- Without network activations, `jucSigPlainProtocol 2 S` under `silentPlainUnitAdv` produces the
exact same output law as `jucSigProtocol 2` under `silentUnitAdv` for every `S`, `C`, `Z`, `κ`, and
`z` (the untouched `sigProtocol S` and `fsig` instances both answer `sigPoll i` with `none`). -/
private theorem eval_exec_silentPlainUnitAdv_eq (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol 2 S) silentPlainUnitAdv C Z κ z).eval =
      (exec (jucSigProtocol 2) silentUnitAdv C Z κ z).eval := by
  let P1 := corruptRouter C (jucSigPlainProtocol 2 S κ C)
  let P2 := corruptRouter C (jucSigProtocol 2 κ C)
  let M1 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (silentPlainUnitAdv κ C)).comp P1
  let M2 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (silentUnitAdv κ C)).comp P2
  let s0 : SigState := { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
  let s2 : M2.State := ((), {}, s0)
  have hrun (keys : List Bool × List Bool) :
      Prod.fst <$> M1.runFrom (Z κ z) ((), {}, {}, keys, false) =
        Prod.fst <$> M2.runFrom (Z κ z) s2 := by
    refine (map_eq_pure_bind _ _).trans (Eq.trans ?_ (map_eq_pure_bind _ _).symm)
    refine Machine.runFrom_intertwine M1 M2 (fun _ => True)
      (fun x y => x.2.1 = y.2.1 ∧ x.2.2 = ({}, keys, false) ∧ y.2.2 = s0) (Z κ z)
      (.of_forall (fun q => by cases q <;> trivial) _) _ s2 ⟨rfl, rfl, rfl⟩
      (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q x y k1 k2 _ hi hk => ?_
    rcases x, y, hi with ⟨⟨⟨⟩, j, _⟩, ⟨⟨⟩, _, _⟩, rfl, rfl, rfl⟩
    rcases q with ⟨i, req⟩ | ⟨⟩
    · have hparty : ∃ r j', P1.handle (.inl (i, req)) (j, {}, keys, false) =
          pure (r, j', {}, keys, false) ∧ P2.handle (.inl (i, req)) (j, s0) = pure (r, j', s0) := by
        by_cases hiC : i ∈ C
        · exact ⟨none, j, congrFun (corruptRouter_handle_inl_of_mem C _ hiC req) _,
            congrFun (corruptRouter_handle_inl_of_mem C _ hiC req) _⟩
        · refine ⟨(j.onParty none i req).1, (j.onParty none i req).2,
            jucSig_compose_party_empty (sigProtocol S) κ hiC req j _ ?_,
            jucSig_compose_party_empty fsig.toProtocol κ hiC req j _ ?_⟩
          · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
              sigHybrid, sigResource, Machine.comp, StateT.run]
            fin_cases i <;> uc_norm [sigPoll, SigSlots.onInput, SigSlots.onSigner,
              SigSlots.onVerifier, queryAdv]
          · dsimp only [IdealFunctionality.toProtocol, s0, fsig, StateT.run]
            fin_cases i <;> uc_norm [sigPoll, fsigOnInput, SigSlots.onInput, SigSlots.onSigner,
              SigSlots.onVerifier]
      obtain ⟨r, j', hp1, hp2⟩ := hparty
      dsimp only [M1, M2, Machine.comp, liftAdversary, Machine.liftRight, StateT.run, StateT.lift]
      uc_norm
      dsimp only [StateT.run]
      refine (congrArg (· >>= _) hp1).trans (Eq.trans ?_ (congrArg (· >>= _) hp2).symm)
      uc_norm [Equiv.prodAssoc_apply]
      exact hk r ((), j', {}, keys, false) ((), j', s0) ⟨rfl, rfl, rfl⟩
    · uc_norm [M1, M2, silentPlainUnitAdv, silentUnitAdv]
      exact hk () ((), j, {}, keys, false) ((), j, s0) ⟨rfl, rfl, rfl⟩
  let mk1 (keys : List Bool × List Bool) : M1.State := ((), {}, {}, keys, false)
  have hi1 : M1.init.eval = (S.keyGen κ).eval.bind fun keys => PMF.pure (mk1 keys) := by
    simp only [M1, P1, mk1, Machine.comp, liftAdversary, Machine.liftRight, silentPlainUnitAdv,
      corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid, sigProtocol,
      HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hi2 : M2.init = pure s2 := by simp only [M2, P2, s2, s0, Machine.comp, liftAdversary,
    Machine.liftRight, silentUnitAdv, corruptRouter, jucSigProtocol, compose, hybridWrap,
    jucSigHybrid, IdealFunctionality.toProtocol, fsig, pure_bind]
  change (Machine.closeProgram (M1.link (Z κ z))).eval =
    (Machine.closeProgram (M2.link (Z κ z))).eval
  simp only [Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, hi1, hi2, ProbComp.eval_pure, PMF.pure_bind]
  rw [PMF.bind_bind]
  have hc k : (Machine.closeProgram (Prod.fst <$> M1.runFrom (Z κ z) (mk1 k))).eval = _ :=
    congrArg (fun p => (Machine.closeProgram p).eval) (hrun k)
  simp only [PMF.pure_bind, hc, PMF.bind_const]

-- (a) Port equation, dummy eligibility, polymorphic `subNet` request-cost transport, source
-- discharge, and minimal-hypothesis `*_of_childCap` real caps (no `S.EUFCMA` or
-- `HasPolyRequestCost` needed for `*_of_childCap`) across all four `C ⊆ Fin 2`.
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    WordPort.sum (jucPartyPort 2) (jucSigPlainProtocolNetPort 2) = jucSigPlainNetPort 2 ∧
    HasPolyRequestCost sigPartyPort (WordPort.sum sigPartyPort sigTickPort)
      (absorbHybrid C (jucSigHybrid 2) plainScalingEnv) ∧
    HasPolyRequestCost sigPartyPort (WordPort.sum sigPartyPort plainUPort)
      (Computational.innerTester (jucSigHybrid 2) C
        (dummyAdversary 2 _ _)
        (fun _ _ => pure true)) ∧
    Computational.ExecCap (jucPartyPort 2) (jucSigPlainProtocolNetPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainProtocol 2 S) dropTickVerifyAdv C verifyRoundEnv ∧
    (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Tests (jucPartyPort 2) (jucSigPlainNetPort 2)
      (dummyAdversary 2 _ _) C plainScalingEnv ∧
    (∃ κ z, ¬ OracleComp.IsCostBounded
      (WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)).requestCost
      (plainScalingEnv κ z) 42) := by
  have hD := jucSigPlainExecCutSource_eligible_dummy 2
  have hZ : (jucSigPlainExecCutSource 2 (jucSigPlainNetPort 2)).Tests (jucPartyPort 2)
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C plainScalingEnv :=
    ⟨plainScalingEnv_isPPT, plainScalingEnv_cost⟩
  have hTrivCost : HasPolyRequestCost (jucPartyPort 2)
      (Computational.outerNetPort (jucPartyPort 2) (jucTickPort 2) sigPartyPort plainUPort)
      (fun _ _ => pure true) := ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hDumU := adversaryRequestCostBounded_dummyAdversary 2
    (Computational.outerNetPort (jucPartyPort 2) (jucTickPort 2) sigPartyPort plainUPort)
  have hChild := verifyRoundEnv_drop_childCap S C
  have _ := protocolCap_jucSigPlainProtocol_of_childCap 2 S dropTickVerifyAdv C verifyRoundEnv
    hChild
  have _ := childProtocolCap_sigProtocol_innerTester_of_cost 2 S plainUPort
    plainStashKeyAdv_costBounded C jucPingEnv_cost
  exact ⟨rfl,
    hasPolyRequestCost_absorbHybrid_jucSigHybrid 2 sigTickPort C plainScalingEnv
      plainScalingEnv_cost,
    hasPolyRequestCost_innerTester_jucSigHybrid 2 plainUPort _ hDumU C hTrivCost,
    execCap_jucSigPlainProtocol_of_childCap 2 S (jucSigPlainNetPort 2) C
      (dropTickVerifyAdv_cap C verifyRoundEnv) hChild,
    jucSigPlainSource_tests_of_execCutSource 2 S (jucSigPlainNetPort 2) hD C hZ,
    plainScalingEnv_not_const_cost 42⟩

-- (b) All four `C ∈ {∅, {0}, {1}, {0, 1}}`: non-steady `plainStashKeyAdv` (cost-bounded) and
-- `plainEchoStateAdv` (not cost-bounded), plus `silentIdealUnitAdv` and `jucSigPlainDummySim` —
-- exercising every `*_of_cost` cap and every closed ideal/real `IsPPT` law without `S.EUFCMA` or
-- `SteadyAdversaryAdmissible`, plus distinct `(κ, z)` output laws of `plainScalingEnv` on
-- `toyConstSig`.
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    ¬ SteadyAdversaryAdmissible (jucSigPlainNetPort 2) plainUPort plainStashKeyAdv ∧
    (jucSigPlainSource 2 S plainUPort).Tests (jucPartyPort 2) plainUPort
      plainStashKeyAdv C jucPingEnv ∧
    Computational.ProtocolCap (jucPartyPort 2) (jucSigPlainProtocolNetPort 2)
      (jucSigPlainProtocol 2 S) plainStashKeyAdv C jucPingEnv ∧
    Computational.ExecCap (jucPartyPort 2) (jucSigPlainProtocolNetPort 2) plainUPort
      (jucSigPlainProtocol 2 S) plainStashKeyAdv C jucPingEnv ∧
    Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
      (fsig.multiSession (Fin 2)).toProtocol silentIdealUnitAdv C jucPingEnv ∧
    Computational.ExecCap (jucPartyPort 2) (jucBackPort 2) plainUPort
      (fsig.multiSession (Fin 2)).toProtocol silentIdealUnitAdv C jucPingEnv ∧
    Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
      (fsig.multiSession (Fin 2)).toProtocol (jucSigPlainDummySim 2 S) C plainScalingEnv ∧
    Computational.ExecCap (jucPartyPort 2) (jucBackPort 2) (jucSigPlainNetPort 2)
      (fsig.multiSession (Fin 2)).toProtocol (jucSigPlainDummySim 2 S) C plainScalingEnv ∧
    Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
      (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigPlainDummySim 2 S) plainStashKeyAdv) C jucPingEnv ∧
    Computational.ExecCap (jucPartyPort 2) (jucBackPort 2) plainUPort
      (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigPlainDummySim 2 S) plainStashKeyAdv) C jucPingEnv ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      silentIdealUnitAdv C jucPingEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (jucSigPlainDummySim 2 S) C plainScalingEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigPlainDummySim 2 S) plainEchoStateAdv) C jucPingEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigPlainDummySim 2 S) plainStashKeyAdv) C jucPingEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (jucSigPlainProtocol 2 S)
      (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) C plainScalingEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (jucSigPlainProtocol 2 S)
      plainStashKeyAdv C jucPingEnv κ z) ∧
    ¬ AdversaryRequestCostBounded (jucSigPlainNetPort 2) plainUPort plainEchoStateAdv ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
      (dummyAdversary 2 _ _) ∅ plainScalingEnv 0 []).eval = PMF.pure false ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
      (dummyAdversary 2 _ _) ∅ plainScalingEnv 0 [true]).eval = PMF.pure true ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
      (dummyAdversary 2 _ _) ∅ plainScalingEnv 1 []).eval = PMF.pure true ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
      (dummyAdversary 2 _ _) ∅ plainScalingEnv 1 [false]).eval = PMF.pure false :=
  ⟨plainStashKeyAdv_not_steady,
    jucSigPlainSource_tests_of_cost 2 S plainUPort plainStashKeyAdv_isPPT
      plainStashKeyAdv_costBounded C jucPingEnv_isPPT jucPingEnv_cost,
    protocolCap_jucSigPlainProtocol_of_cost 2 S plainUPort plainStashKeyAdv_costBounded C
      jucPingEnv_cost,
    execCap_jucSigPlainProtocol_of_cost 2 S plainUPort plainStashKeyAdv_isPPT
      plainStashKeyAdv_costBounded C jucPingEnv_cost,
    protocolCap_multiSig_of_cost 2 plainUPort silentIdealUnitAdv_ppt_cost.2 C jucPingEnv_cost,
    execCap_multiSig_of_cost 2 plainUPort silentIdealUnitAdv_ppt_cost.1
      silentIdealUnitAdv_ppt_cost.2 C jucPingEnv_cost,
    protocolCap_multiSig_jucSigPlainDummySim_of_cost 2 S C plainScalingEnv plainScalingEnv_cost,
    execCap_multiSig_jucSigPlainDummySim_of_cost 2 S C plainScalingEnv plainScalingEnv_cost,
    protocolCap_multiSig_compSim_plainDummySim_of_cost 2 S plainUPort plainStashKeyAdv_costBounded
      C jucPingEnv_cost,
    execCap_multiSig_compSim_plainDummySim_of_cost 2 S plainUPort plainStashKeyAdv_isPPT
      plainStashKeyAdv_costBounded C jucPingEnv_cost,
    isPPT_ideal_exec_multiSig_of_cost 2 plainUPort silentIdealUnitAdv_ppt_cost.1
      silentIdealUnitAdv_ppt_cost.2 C jucPingEnv_isPPT jucPingEnv_cost,
    isPPT_ideal_exec_jucSigPlain_dummy 2 S C plainScalingEnv_isPPT plainScalingEnv_cost,
    isPPT_ideal_exec_jucSigPlain_compSim 2 S plainUPort plainEchoStateAdv_isPPT C jucPingEnv_isPPT
      (plainEchoStateAdv_cap C) (absorb_plainEchoStateAdv_ping_cost C),
    isPPT_ideal_exec_jucSigPlain_of_cost 2 S plainUPort plainStashKeyAdv_isPPT
      plainStashKeyAdv_costBounded C jucPingEnv_isPPT jucPingEnv_cost,
    isPPT_real_exec_jucSigPlain_dummy 2 S C plainScalingEnv_isPPT plainScalingEnv_cost,
    isPPT_real_exec_jucSigPlain_of_cost 2 S plainUPort plainStashKeyAdv_isPPT
      plainStashKeyAdv_costBounded C jucPingEnv_isPPT jucPingEnv_cost,
    plainEchoStateAdv_not_cost_not_steady.1,
    eval_exec_plainScalingEnv_toy 0 [], eval_exec_plainScalingEnv_toy 0 [true],
    eval_exec_plainScalingEnv_toy 1 [], eval_exec_plainScalingEnv_toy 1 [false]⟩

-- (c) Asymptotic `Profile.execCut` witnesses and `EmulatesOn` under abstract `S.EUFCMA` across all
-- `C ∈ {∅, {0}, {1}, {0, 1}}`, instantiating `dummyAdversary` on `plainScalingEnv` and non-dummy
-- `dropTickVerifyAdv` on `verifyRoundEnv`, and closing `IsPPT` via `Witness.isPPT_ideal_exec` and
-- `Negligible` advantage on the scaling sampler `plainScalingDraw`.
example (S : WordSignatureScheme) (hS : S.EUFCMA) (C : Finset (Fin 2)) :
    (jucSigExecCutTarget 2 (jucSigPlainNetPort 2)).Tests (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainDummySim 2 S) C plainScalingEnv ∧
    (jucSigExecCutTarget 2 (jucSigPlainNetPort 2)).Tests (jucPartyPort 2) (jucSigPlainNetPort 2)
      (compSim (jucSigPlainDummySim 2 S) dropTickVerifyAdv) C verifyRoundEnv ∧
    Negligible (fun κ => Game.advantage
      (sampled (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv C plainScalingEnv)
        plainScalingDraw κ)
      (sampled (exec (fsig.multiSession (Fin 2)).toProtocol
        (compSim (jucSigPlainDummySim 2 S) dropTickVerifyAdv) C plainScalingEnv)
        plainScalingDraw κ)) ∧
    (∃ T, (jucSigExecCutTarget 2 (jucSigPlainNetPort 2)).Tests (jucPartyPort 2)
        (jucSigPlainNetPort 2) T C plainScalingEnv ∧
      Computational.Close
        (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv C plainScalingEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol T C plainScalingEnv)) := by
  have hDrop : (jucSigPlainExecCutSource 2 (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) dropTickVerifyAdv :=
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hDumW := jucSigPlain_execCut_dummy_witness 2 S hS
  have hAdmW := jucSigPlain_execCut_admissible_witness 2 S hS (jucSigPlainNetPort 2) hDrop
  obtain ⟨T, hTW⟩ := jucSigPlain_emulatesOn_execCut_admissible 2 S hS (jucSigPlainNetPort 2) _ hDrop
  have _ := hDumW.eligible
  have _ := dropTickVerifyAdv_ne_dummy
  have hEm : EmulatesOn (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainExecCutSource 2 (jucSigPlainNetPort 2))
      (jucSigExecCutTarget 2 (jucSigPlainNetPort 2))
      (jucSigPlainProtocol 2 S) (fsig.multiSession (Fin 2)).toProtocol :=
    jucSigPlain_emulatesOn_execCut_admissible 2 S hS (jucSigPlainNetPort 2)
  have _ := hEm
  exact ⟨hDumW.carry C plainScalingEnv ⟨plainScalingEnv_isPPT, plainScalingEnv_cost⟩,
    hAdmW.carry C verifyRoundEnv ⟨verifyRoundEnv_isPPT, verifyRoundEnv_cost⟩,
    hAdmW.close C plainScalingEnv ⟨plainScalingEnv_isPPT, plainScalingEnv_cost⟩
      plainScalingDraw plainScalingDraw_isPPT,
    ⟨T, hTW.carry C plainScalingEnv ⟨plainScalingEnv_isPPT, plainScalingEnv_cost⟩,
      hTW.close C plainScalingEnv ⟨plainScalingEnv_isPPT, plainScalingEnv_cost⟩⟩⟩

-- (d) Zero-error corrupt-signer (`0 ∈ C`, covering both `{0}` and `{0, 1}`) concrete `PPTEnvBudget`
-- and `RuntimeBudget` `Profile.execCut` wrappers on abstract `S` (no `S.EUFCMA`) with
-- `plainScalingEnv` + `plainScalingDraw`, `minCap₁ κ = κ`, `minCap₂ κ = 0`.
example (S : WordSignatureScheme) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C) (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv C plainScalingEnv)
        plainScalingDraw κ)
      (sampled (exec (fsig.multiSession (Fin 2)).toProtocol
        (compSim (jucSigPlainDummySim 2 S) dropTickVerifyAdv) C plainScalingEnv)
        plainScalingDraw κ) = 0 ∧
    (∃ sim, Game.advantage
      (sampled (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv C plainScalingEnv)
        plainScalingDraw κ)
      (sampled (exec (fsig.multiSession (Fin 2)).toProtocol sim C plainScalingEnv)
        plainScalingDraw κ) = 0) := by
  have hDrop : ((jucSigPlainExecCutSource 2 (jucSigPlainNetPort 2)).andTester
      fun _ set _ => (0 : Fin 2) ∈ set).Eligible (jucSigPlainNetPort 2) dropTickVerifyAdv :=
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hmin : ∀ k : ℕ, 0 ≤ k := fun _ => Nat.zero_le _
  have hP := jucSigPlain_corrupt_execCut_concreteWitness_ppt 2 S (jucSigPlainNetPort 2) id
    (fun _ => 0) hmin dropTickVerifyAdv hDrop
  obtain ⟨_, hPE⟩ := jucSigPlain_corrupt_execCut_concreteEmulates_ppt 2 S (jucSigPlainNetPort 2) id
    (fun _ => 0) hmin dropTickVerifyAdv hDrop
  obtain ⟨sim, hRE⟩ := jucSigPlain_corrupt_execCut_concreteEmulates_runtime 2 S
    (jucSigPlainNetPort 2) id (fun _ => 0) hmin dropTickVerifyAdv hDrop
  have hid : PolynomiallyBounded id := ⟨1, Filter.Eventually.of_forall fun k => by simp⟩
  obtain ⟨bP, -, hminP, hWinP⟩ := exists_polyPPTEnvSchedule plainScalingEnv_isPPT
    plainScalingDraw_isPPT id hid
  obtain ⟨bR, -, hminR, hWinR⟩ := exists_polyRuntimeSchedule plainScalingEnv_isPPT
    plainScalingDraw_isPPT id hid
  have _ := hPE.carry κ (bP κ) C plainScalingEnv plainScalingDraw
    ⟨⟨plainScalingEnv_cost, h0⟩, hminP κ, hWinP κ⟩
  have hp := hP.bound κ (bP κ) C plainScalingEnv plainScalingDraw
    ⟨⟨plainScalingEnv_cost, h0⟩, hminP κ, hWinP κ⟩
  have hr := hRE.bound κ (bR κ) C plainScalingEnv plainScalingDraw
    ⟨⟨plainScalingEnv_cost, h0⟩, hminR κ, hWinR κ⟩
  exact ⟨le_antisymm (by simpa only [Pi.zero_apply] using hp) bot_le,
    sim, le_antisymm (by simpa only [Pi.zero_apply] using hr) bot_le⟩

-- (e) `#10521` separation for `jucSigPlainProtocol 2 S`: `fsigEchoDoublingSim` is a valid
-- `Computational.Witness` from `jucSigPlainExecCutSource 2 plainUPort` to uncapped
-- `jucSigTarget 2 Unit Unit` (`Profile.all`) against `silentPlainUnitAdv` (exact advantage `0` for
-- every `S, C, Z, κ, z`, and `(silentPlainUnitAdv, {0, 1}, jucPingEnv)` is admitted), yet
-- `jucSigExecCutTarget 2 plainUPort` rejects `(fsigEchoDoublingSim, {0, 1}, jucPingEnv)`.
example (S : WordSignatureScheme) :
    (jucSigPlainExecCutSource 2 plainUPort).Eligible plainUPort silentPlainUnitAdv ∧
    (jucSigPlainExecCutSource 2 plainUPort).Tests (jucPartyPort 2) plainUPort
      silentPlainUnitAdv {0, 1} jucPingEnv ∧
    Witness (jucPartyPort 2) plainUPort
      (jucSigPlainExecCutSource 2 plainUPort) (jucSigTarget 2 Unit Unit)
      (jucSigPlainProtocol 2 S) (fsig.multiSession (Fin 2)).toProtocol
      silentPlainUnitAdv fsigEchoDoublingSim ∧
    ¬ (jucSigExecCutTarget 2 plainUPort).Tests (jucPartyPort 2) plainUPort
      fsigEchoDoublingSim {0, 1} jucPingEnv :=
  ⟨silentPlainUnitAdv_eligible,
    ⟨jucPingEnv_isPPT, jucPingEnv_cost⟩,
    { eligible := ⟨fsigEchoDoublingSim_isPPT, trivial⟩
      carry _ _ h := ⟨h.1, trivial⟩
      close C Z _ := Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_silentPlainUnitAdv_eq S C Z κ z).trans
          (eval_exec_fsigEchoDoublingSim_eq C Z κ z) },
    fun h => not_protocolCap_fsigEchoDoublingSim h.2.2⟩

end PlainExecCutHardening

end CslibFrontierTests.Crypto.UCJointStateComposed

/-! ## Multi-party commitment over Dolev–Strong and bit OT (`#1212`, `#10521`) -/

section

namespace CslibFrontierTests.Crypto.UCMultiHComWordOfDolevStrongBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def mhCap (κ : ℕ) : ℕ := κ + 1

private theorem mhCap_polyTime : ComputableInPolyTime mhCap encUnary encUnary := by
  realize_ppt [mhCap]

-- The protocol and both simulators are computable.
private def proto3 := multiHComWordProtocolOfDolevStrongBitOT 3 1 mhCap
private def tailSim3 := multiHComWordTailSimOfDolevStrongBitOT 3 mhCap
private def sim3 := multiHComWordSimOfDolevStrongBitOT 3 1 mhCap

private abbrev RQ := MultiHComOfDolevStrongBitOTRealQ
private abbrev RR := MultiHComOfDolevStrongBitOTRealR

/-- Advances the synchronous round of Dolev–Strong session `⟨0, i⟩` in slot `0`. -/
private def dsAdvance {n : ℕ} (i : Fin n) : RQ n :=
  .inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))

/-- Starts the committer setup of the bit-OT commitment protocol in session `0` of pair `{a, b}`. -/
private def otStart {n : ℕ} (a b : Fin n) (h : a ≠ b := by decide) : RQ n :=
  .inr (.sub (findPair a b h).succ (.inr (.sub 0 (.inr (.outer .startCommitterSetup)))))

/-- Queries to the scheduling network, to the Dolev–Strong slot, and to a bit-OT slot survive the
port round trip, also at `n = 1`, where only slot `0` exists. -/
private example :
    (multiHComOfDolevStrongBitOTRealNetPort 1).queryDecoder.decode
        ((multiHComOfDolevStrongBitOTRealNetPort 1).query (.inr (.outer (.step (.abort 0))))) =
        .inr (.outer (.step (.abort 0))) ∧
      (multiHComOfDolevStrongBitOTRealNetPort 1).queryDecoder.decode
        ((multiHComOfDolevStrongBitOTRealNetPort 1).query (dsAdvance 0)) = dsAdvance 0 ∧
      (multiHComOfDolevStrongBitOTRealNetPort 3).queryDecoder.decode
        ((multiHComOfDolevStrongBitOTRealNetPort 3).query (otStart 1 2)) = otStart 1 2 :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/-- The expansion of slot `0` holds beyond the corruption threshold and at `n = 0`. -/
private example (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) (RQ 0) (RR 0))
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (RQ 3) (RR 3)) :=
  And.intro
    (eval_exec_multiHComWordProtocolOfDolevStrongBitOT_eq_compose 0 mhCap
      (dummyAdversary 0 _ _) ∅ Z₀ κ z)
    (eval_exec_multiHComWordProtocolOfDolevStrongBitOT_eq_compose 1 mhCap
      (dummyAdversary 3 _ _) {0, 1} Z₃ κ z)

/-- Explicit pointwise bounds at `κ = 20`. For `n = 2`, `C = {0}` only the single crossing pair
contributes; for `n = 3`, `C = {0}` both error terms do. The tail hop alone is exact for `C = ∅`. -/
private example {Q R : Type} (z : List Bool)
    (A₂ : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComOfDolevStrongBitOTCompNetQ 2) (MultiHComOfDolevStrongBitOTCompNetR 2) Q R)
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2) Q R)
    (A₃ : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfDolevStrongBitOTCompNetQ 3) (MultiHComOfDolevStrongBitOTCompNetR 3) Q R)
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R)
    (Z₃' : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (RQ 3) (RR 3)) :
    advantage (multiHComWordProtocolOfDolevStrongBitOT 2 1 mhCap)
        (fMultiHComWord 2 mhCap).toProtocol A₂
        (compSim (multiHComWordSimOfDolevStrongBitOT 2 1 mhCap) A₂) {0} Z₂ 20 z ≤ 80 / 2 ^ 20 ∧
      advantage proto3 (fMultiHComWord 3 mhCap).toProtocol A₃ (compSim sim3 A₃) {0} Z₃ 20 z ≤
        341 / 2 ^ 21 ∧
      advantage proto3 (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (dummyAdversary 3 _ _)
        tailSim3 ∅ Z₃' 20 z = 0 := by
  refine ⟨(advantage_multiHComWordOfDolevStrongBitOT_compSim_le 1 mhCap A₂ (.inl (by decide))
      Z₂ 20 z).trans ?_,
    (advantage_multiHComWordOfDolevStrongBitOT_compSim_le 1 mhCap A₃ (.inl (by decide))
      Z₃ 20 z).trans ?_,
    nonpos_iff_eq_zero.mp
      ((advantage_multiHComWordOfDolevStrongBitOT_tail_le 1 mhCap ∅ Z₃' 20 z).trans_eq (by simp))⟩
  · rw [multiHComErr_of_le_two le_rfl]
    norm_num
  · have hc : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
    simp only [multiHComErr, hc, Finset.card_singleton, mhCap]
    norm_num

/-- Exact simulation for `C = ∅` and `C = Finset.univ`, also at threshold `t = 0` and `n = 0`. -/
private example (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) (RQ 0) (RR 0))
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (RQ 3) (RR 3)) :=
  And.intro (eval_exec_multiHComWordOfDolevStrongBitOT_dummy_eq 0 mhCap (.inl rfl) Z₀ κ z) <|
    And.intro (eval_exec_multiHComWordOfDolevStrongBitOT_dummy_eq 0 mhCap (.inl rfl) Z₃ κ z)
      (eval_exec_multiHComWordOfDolevStrongBitOT_dummy_eq 0 mhCap (.inr rfl) Z₃ κ z)

/-! ### A `(κ, z)`-dependent interactive environment -/

/-- Party `i` asks whether slot `κ` of party `j` is committed, and the output compares the answer
with the bit `z.headD false`. -/
private def probeEnv (n : ℕ) (i j : Fin n) {Q R : Type} :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ z =>
  queryParty i (.queryCommit j κ) >>= fun out =>
    pure (xor (decide (out = some (.committed j κ))) (z.headD false))

/-- Party `i` commits to the bit `z.headD false` at slot `κ`, the adversary receives the control
queries `q₁` and `q₂`, and `probeEnv n i i` decides the output. -/
private def commitProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q₁ q₂ : Q) :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ z =>
  queryParty i (.commit κ (z.headD false)) >>= fun _ =>
    queryAdv q₁ >>= fun _ =>
      queryAdv q₂ >>= fun _ => probeEnv n i i κ z

private theorem computable_queries (n : ℕ) [NeZero n] (i j : Fin n) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
        (fun a => (multiHComPartyPort n).query (i, .commit (κ a) ((z a).headD false)))
        enc encBits ∧
      ComputableInPolyTime (fun a => (multiHComPartyPort n).query (i, .queryCommit j (κ a)))
        enc encBits := by
  have hi := ComputableInPolyTime.const (encIn := enc) (encOut := encFinEnum (Fin n)) i
  have hκ' := ComputableInPolyTime.unary_to_binary.comp hκ
  exact ⟨(hi.prod (computable_multiHComInput_commit hκ'
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        hz))).encoding_comp,
    (hi.prod (computable_multiHComInput_queryCommit (.const j) hκ')).encoding_comp⟩

private theorem isPPT_probeEnv (n : ℕ) [NeZero n] (i j : Fin n) {Q R : Type}
    (port : WordPort Q R) : (probeEnv n i j).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hsec : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    realize_ppt
  have hprobe := (computable_queries n i j hsec
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).2
  have htgt : ComputableInPolyTime
      (fun e : EnvParam => (multiHComPartyPort n).reply (some (.committed j e.secParam)))
      encEnvParam encBits := by
    have _ := computable_multiHComOutput_committed (.const j)
      (ComputableInPolyTime.unary_to_binary.comp hsec)
    exact (show ComputableInPolyTime
      (fun e : EnvParam => (some (.committed j e.secParam) : Option (MultiHComOutput n)))
      encEnvParam (encSilentOption (encMultiHComOutput n)) by realize_ppt).encoding_comp
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        xor (decide (p.2 = (multiHComPartyPort n).reply (some (.committed j p.1.secParam))))
          (p.1.aux.headD false))
      (encProd encEnvParam encBits) encBool := by
    have _ := htgt.comp (ComputableInPolyTime.fst encEnvParam encBits)
    realize_ppt
  exact (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => Sum.inl (i, .queryCommit j e.secParam))
    (k := fun e w => pure (xor
      (decide (w = (multiHComPartyPort n).reply (some (.committed j e.secParam))))
      (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hprobe (by realize_ppt)
    (iface.isOraclePPTOn_lowerWith_pure hpost)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r =>
        congrArg (fun b => pure (xor b (e.aux.headD false)))
          (decide_eq_decide.mpr (multiHComPartyPort n).reply.injective.eq_iff)

private theorem hasPolyRequestCost_probeEnv (n : ℕ) [NeZero n] (i j : Fin n) {Q R : Type}
    (port : WordPort Q R) : HasPolyRequestCost (multiHComPartyPort n) port (probeEnv n i j) := by
  have _ := (computable_queries n i j
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).2
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .queryCommit j p.1)).length + 1 + 0,
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem isPPT_commitProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    (commitProbeEnv n i q₁ q₂).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hcommit := (computable_queries n i i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by
      realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).1
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (i, .commit e.secParam (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hcommit hlim
    (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₁)
      (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
      (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₂)
        (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
        (isPPT_probeEnv n i i port)))

private theorem hasPolyRequestCost_commitProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    HasPolyRequestCost (multiHComPartyPort n) port (commitProbeEnv n i q₁ q₂) := by
  obtain ⟨B, hB, hle⟩ := hasPolyRequestCost_probeEnv n i i port
  have _ := (computable_queries n i i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).1
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .commit p.1 (p.2.headD false))).length + 1 +
      ((port.query q₁).length + 1 + ((port.query q₂).length + 1 + B p)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => hle κ z⟩

/-- Strict-PPT auxiliary-input sampler whose output length is `κ`. -/
private def scalingDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem isPPTOn_scalingDraw : IsPPTOn encUnary encBits scalingDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

/-! ### Joint satisfiability of the hypotheses and conclusions -/

/-- All hypotheses of the execution-capped results hold together for `dummyAdversary` and an
interactive environment, and so do their conclusions: target acceptance, both execution caps, both
closed output laws, negligible advantage of both simulators, and a polynomial runtime budget at
which the concrete bound is below `1`. -/
private theorem execCut_closeout (n t : ℕ) [NeZero n] (i : Fin n) (q₂ : RQ n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ) (hlt : multiHComWordOfBitOTErr n mhCap 20 < 1) :
    let party := multiHComPartyPort n
    let port := multiHComOfDolevStrongBitOTRealNetPort n
    let D := dummyAdversary n (RQ n) (RR n)
    let S := multiHComWordSimOfDolevStrongBitOT n t mhCap
    let π := multiHComWordProtocolOfDolevStrongBitOT n t mhCap
    let φ := (fMultiHComWord n mhCap).toProtocol
    let Z := commitProbeEnv n i (R := RR n) (dsAdvance i) q₂
    (multiHComOfDolevStrongBitOTExecCutThresholdSource n t port).Tests party port D C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port S C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port (compSim S D) C Z ∧
      Computational.ExecCap party (multiHComOfDolevStrongBitOTCompNetPort n) port π D C Z ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) scalingDraw κ)
        (Computational.sampled (exec φ S C Z) scalingDraw κ)) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) scalingDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) scalingDraw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComExecCutRuntimeTarget n mhCap port).tester
          κ (budget κ) (compSim S D) C Z scalingDraw) ∧
        Game.advantage (Computational.sampled (exec π D C Z) scalingDraw 20)
          (Computational.sampled (exec φ (compSim S D) C Z) scalingDraw 20) < 1 := by
  intro party port D S π φ Z
  have hD := multiHComOfDolevStrongBitOTThresholdSource_eligible_dummy n t
  have hZ : Z.IsPPT party port := isPPT_commitProbeEnv n i port _ q₂
  have hcost : HasPolyRequestCost party port Z := hasPolyRequestCost_commitProbeEnv n i port _ q₂
  have hT : (multiHComOfDolevStrongBitOTExecCutThresholdSource n t port).Tests party port D C Z :=
    ⟨hZ, hC, hcost⟩
  have hdw := multiHComWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncAbort_of_card_le
    n t mhCap_polyTime
  have hgw := multiHComWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncAbort_of_card_le
    n t mhCap_polyTime port hD
  have hcw := multiHComWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncAbort_of_card_le
    n t mhCap_polyTime port hD
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ isPPTOn_scalingDraw (fun _ => 0) (.const 0)
  have hB (κ : ℕ) : (multiHComOfDolevStrongBitOTExecCutThresholdRuntimeSource n t port).tester
      κ (budget κ) D C Z scalingDraw := ⟨⟨hC, hcost⟩, Nat.zero_le _, hrun κ⟩
  exact ⟨hT, hdw.carry C Z hT, hgw.carry C Z hT,
    execCap_multiHComWordProtocolOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C Z hcost,
    isPPT_ideal_exec_multiHComWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    isPPT_real_exec_multiHComWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    hdw.close C Z hT scalingDraw isPPTOn_scalingDraw,
    hgw.close C Z hT scalingDraw isPPTOn_scalingDraw,
    budget, hbudget, fun κ => hcw.carry κ (budget κ) C Z scalingDraw (hB κ),
    (hcw.bound 20 (budget 20) C Z scalingDraw (hB 20)).trans_lt hlt⟩

private theorem err_lt_one {n : ℕ} (hn : n * 21 + pairCount n * 160 < 2 ^ 21) :
    multiHComWordOfBitOTErr n mhCap 20 < 1 := by
  have h : multiHComWordOfBitOTErr n mhCap 20 =
      ((n * 21 + pairCount n * 160 : ℕ) : ℝ≥0) / 2 ^ 21 := by
    simp only [multiHComWordOfBitOTErr, mhCap]
    push_cast
    norm_num
    ring
  rw [h, div_lt_one (by positivity)]
  exact_mod_cast hn

-- `n = 1` (no pairs), a singleton, `|C| = t` with two honest parties, and every `C` at `t = n - 1`.
-- For `n ≥ 2` the environment drives both the Dolev–Strong slot and a bit-OT slot.
private example :=
  And.intro (execCut_closeout 1 0 0 (dsAdvance 0) ∅ (.inl (by decide)) (err_lt_one (by decide))) <|
    And.intro (execCut_closeout 3 1 1 (otStart 0 1) {0} (.inl (by decide))
      (err_lt_one (by decide))) <|
      And.intro
        (execCut_closeout 4 2 2 (otStart 1 2) {0, 1} (.inl (by decide)) (err_lt_one (by decide)))
        fun C : Finset (Fin 3) =>
          execCut_closeout 3 2 2 (otStart 0 2) C (card_le_pred_or_eq_univ C)
            (err_lt_one (by decide))

/-- Emulation into the uncapped and the execution-capped target over an arbitrary control port. -/
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro (multiHComWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncAbort_of_card_le 3 1
    mhCap_polyTime control) <|
  And.intro (multiHComWordOfDolevStrongBitOT_concreteEmulates_of_syncAbort_of_card_le 3 1
    mhCap_polyTime control) <|
  And.intro (multiHComWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncAbort_of_card_le
    1 0 (cap := fun _ => 0) (.const 0) control)
    (multiHComWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncAbort_of_card_le 4 2
      mhCap_polyTime control)

/-- Beyond the threshold (`|C| = 2 > t = 1`, not every party corrupted) the source rejects the test,
while both execution caps still hold. -/
private example :
    let party := multiHComPartyPort 3
    let port := multiHComOfDolevStrongBitOTRealNetPort 3
    let D := dummyAdversary 3 (RQ 3) (RR 3)
    let Z := commitProbeEnv 3 2 (R := RR 3) (dsAdvance 2) (otStart 0 1)
    ¬ (multiHComOfDolevStrongBitOTExecCutThresholdSource 3 1 port).Tests party port D {0, 1} Z ∧
      Computational.ExecCap party (multiHComBackPort 3) port (fMultiHComWord 3 mhCap).toProtocol
        sim3 {0, 1} Z ∧
      Computational.ExecCap party (multiHComOfDolevStrongBitOTCompNetPort 3) port proto3 D
        {0, 1} Z := by
  intro party port D Z
  have hD := multiHComOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hcost : HasPolyRequestCost party port Z := hasPolyRequestCost_commitProbeEnv 3 2 port _ _
  have hbad : ¬(({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) := by
    decide
  exact ⟨fun h => hbad h.2.1,
    execCap_fMultiHComWord_of_cost 3 mhCap
      (multiHComWordSimOfDolevStrongBitOT_isPPT 3 1 mhCap_polyTime)
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT 3 1
        mhCap_polyTime).requestCostBounded {0, 1} Z hcost,
    execCap_multiHComWordProtocolOfDolevStrongBitOT_of_cost 3 1 mhCap_polyTime hD.1
      hD.2.requestCostBounded {0, 1} Z hcost⟩

/-! ### The execution-capped emulation statement is refutable -/

/-- Broken protocol that reports slot `κ` of party `0` as committed, although nobody committed. -/
private def forge3 : Protocol 3 (MultiHComInput 3) (MultiHComOutput 3)
    (MultiHComOfDolevStrongBitOTCompNetQ 3) (MultiHComOfDolevStrongBitOTCompNetR 3) := fun κ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => pure (some (.committed 0 κ))
      | .inr _ => pure (.inl .ack) }

private theorem eval_probeEnv_forge3 (κ : ℕ) (z : List Bool) :
    (exec forge3 (dummyAdversary 3 _ _) {0} (probeEnv 3 1 0) κ z).eval =
      PMF.pure (!z.headD false) := by
  let M := corruptRouter {0} (forge3 κ {0})
  let u₀ : M.State := ()
  have hs : (M.handle (.inl (1, .queryCommit 0 κ))).run u₀ =
      pure (some (.committed 0 κ), u₀) :=
    congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem {0} (forge3 κ {0})
      (by decide) (.queryCommit 0 κ))) ()
  rw [exec_dummyAdversary]
  change (M.run (probeEnv 3 1 0 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval,
    show M.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
  dsimp only [probeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

private theorem eval_probeEnv_ideal
    (S : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBackdoor 3) (Option (MultiHComOutput 3)) (RQ 3) (RR 3)) (κ : ℕ) (z : List Bool) :
    (exec (fMultiHComWord 3 mhCap).toProtocol S {0} (probeEnv 3 1 0) κ z).eval =
      PMF.pure (z.headD false) := by
  let M := execMachine (fMultiHComWord 3 mhCap).toProtocol S κ {0}
  let s₀ : MultiHComWordState :=
    MultiHComWordState.init (mhCap κ) (decide ({0} : Finset (Fin 3)).Nonempty)
  let mk (sA : (S κ {0}).State) : M.State := (sA, s₀)
  have hinit : M.init.eval = (S κ {0}).init.eval.map mk := by
    change (pure s₀ >>= fun sP => (S κ {0}).init >>= fun sA => pure (sA, sP)).eval = _
    rw [pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  have hs (sA) : (M.handle (.inl (1, .queryCommit 0 κ))).run (mk sA) = pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem (fMultiHComWord 3 mhCap).toProtocol S κ {0}
      (by decide) (.queryCommit 0 κ) (mk sA)).trans ?_
    change (fun p : Option (MultiHComOutput 3) × MultiHComWordState => (p.1, (sA, p.2))) <$>
      ProbOracleComp.sample (pure (s₀.stepInput 1 (.queryCommit 0 κ))) = _
    rw [show s₀.stepInput 1 (.queryCommit 0 κ) = (none, s₀) by
      simp [MultiHComWordState.stepInput, MultiHComWordState.init, s₀],
      ProbOracleComp.sample_pure, map_pure]
    rfl
  change (M.run (probeEnv 3 1 0 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ {0}).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, probeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

/-- No simulator makes `forge3` emulate `fMultiHComWord 3 mhCap` in the execution-capped profiles:
the admitted environment `probeEnv 3 1 0` distinguishes them with advantage `1`. -/
private theorem not_emulatesOn_forge3 :
    ¬ Computational.EmulatesOn (multiHComPartyPort 3) (multiHComOfDolevStrongBitOTRealNetPort 3)
      (multiHComOfDolevStrongBitOTExecCutThresholdSource 3 1
        (multiHComOfDolevStrongBitOTRealNetPort 3))
      (multiHComExecCutTarget 3 mhCap (multiHComOfDolevStrongBitOTRealNetPort 3))
      forge3 (fMultiHComWord 3 mhCap).toProtocol := by
  intro h
  let port := multiHComOfDolevStrongBitOTRealNetPort 3
  obtain ⟨S, w⟩ := h _ (multiHComOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1)
  refine not_negligible_const one_ne_zero (negligible_of_le (w.close {0} (probeEnv 3 1 0)
    ⟨isPPT_probeEnv 3 1 0 port, .inl (by decide), hasPolyRequestCost_probeEnv 3 1 0 port⟩
    scalingDraw isPPTOn_scalingDraw) fun κ => ?_)
  simp only [Computational.sampled, scalingDraw, ProbComp.eval_pure, PMF.pure_bind,
    eval_probeEnv_forge3, eval_probeEnv_ideal S]
  cases (encUnary κ).headD false <;> simp [Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.UCMultiHComWordOfDolevStrongBitOT

end

/-! ## Multi-party authenticated GMW over Dolev–Strong and bit OT (`#1212`, `#10521`) -/

section

namespace CslibFrontierTests.Crypto.UCAuthGMWWordOfDolevStrongBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCMultiHComWordOfDolevStrongBitOT
  (mhCap mhCap_polyTime scalingDraw isPPTOn_scalingDraw)
open scoped NNReal

private abbrev ARQ := AuthGMWOfDolevStrongBitOTRealQ
private abbrev ARR := AuthGMWOfDolevStrongBitOTRealR
private abbrev ACQ := AuthGMWOfDolevStrongBitOTCompNetQ
private abbrev ACR := AuthGMWOfDolevStrongBitOTCompNetR

private def agBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

-- The protocol, both simulators, and all three concrete profiles are computable Lean definitions.
private def agProto3 := authGMWWordProtocolOfDolevStrongBitOT 3 1 mhCap
private def agTailSim3 := authGMWWordTailSimOfDolevStrongBitOT 3 1 mhCap
private def agSim3 := authGMWWordSimOfDolevStrongBitOT 3 1 mhCap
private def agCallSrc3 := authGMWOfDolevStrongBitOTThresholdCallSource 3 1 agBitsPort
private def agExecCallSrc3 := authGMWOfDolevStrongBitOTExecCutThresholdCallSource 3 1 agBitsPort
private def agExecCallTgt3 := authGMWExecCutCallTarget 3 mhCap agBitsPort

private abbrev slot1 (n : ℕ) : Fin (pairCount n + 2) := (0 : Fin (pairCount n + 1)).succ

private def outerDSAdv {n : ℕ} (i : Fin n) : ARQ n :=
  .inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))

private def innerDSAdv {n : ℕ} (i : Fin n) : ARQ n :=
  .inr (.sub (slot1 n) (.inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))))

private def pairMulInit {n : ℕ} (a b : Fin n) (h : a ≠ b := by decide) : ARQ n :=
  .inr (.sub (findPair a b h).succ.succ (.inr (.outer (.initR 0))))

/-! ### Boundary `n = 0`, wire types, port round trips, and certificates -/

/-- At `n = 0`, both `Fin 0 × AuthGMWInput 0` and slot `0`'s backdoor query type are empty, so no
total `WordPort` exists for either; slot reply types match the three component families. -/
private example (R : Type) :
    let e0 : Fin (pairCount 2) := ⟨0, by decide⟩
    IsEmpty (WordPort (Fin 0 × AuthGMWInput 0) R) ∧
      IsEmpty (WordPort (AuthGMWOfDolevStrongBitOTSubBackQ 0 0) R) ∧
      AuthGMWOfDolevStrongBitOTSubBackR 0 0 = DSFullNetR 0 (List Bool) ∧
      AuthGMWOfDolevStrongBitOTSubBackR 2 (slot1 2) = MultiHComOfDolevStrongBitOTCompNetR 2 ∧
      AuthGMWOfDolevStrongBitOTSubBackR 2 e0.succ.succ = HComMulOfBitOTCompNetR :=
  ⟨⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (multiDSFullNetQEquiv 0 (p.queryDecoder.decode [])).1.sender.elim0⟩,
    rfl, rfl, rfl⟩

/-- Queries and replies on the outer network, outer Dolev–Strong slot `0`, inner slot `1`
(`MultiHComWordOfDolevStrongBitOT`), and pairwise slot `e.succ.succ` (`HComMulWordOfBitOT`) survive
`SubBackPort`, `CompNetPort`, and `RealNetPort` round trips, with distinct encodings across the two
separate Dolev–Strong slots. -/
private example :
    let p1 := authGMWOfDolevStrongBitOTRealNetPort 1
    let p3 := authGMWOfDolevStrongBitOTRealNetPort 3
    let c3 := authGMWOfDolevStrongBitOTCompNetPort 3
    let e0 : Fin (pairCount 3) := findPair (1 : Fin 3) 2 (by decide)
    let sb0 := authGMWOfDolevStrongBitOTSubBackPort 1 0
    let sb1 := authGMWOfDolevStrongBitOTSubBackPort 1 (slot1 1)
    let sb2 := authGMWOfDolevStrongBitOTSubBackPort 3 e0.succ.succ
    let q0 : AuthGMWOfDolevStrongBitOTSubBackQ 1 0 := .inr (.inr (⟨0, 0⟩, .advanceRound))
    let q1 : AuthGMWOfDolevStrongBitOTSubBackQ 1 (slot1 1) := .outer (.step (.abort 0))
    let q2 : AuthGMWOfDolevStrongBitOTSubBackQ 3 e0.succ.succ := .outer (.initR 0)
    let cq : ACQ 3 := .outer (.step .abort)
    let cr : ACR 3 := .inl .ack
    sb0.queryDecoder.decode (sb0.query q0) = q0 ∧
      sb1.queryDecoder.decode (sb1.query q1) = q1 ∧
      sb2.queryDecoder.decode (sb2.query q2) = q2 ∧
      c3.queryDecoder.decode (c3.query cq) = cq ∧
      c3.replyDecoder.decode (c3.reply cr) = cr ∧
      p1.queryDecoder.decode (p1.query (.inr (.outer (.step .abort)))) =
        .inr (.outer (.step .abort)) ∧
      p1.queryDecoder.decode (p1.query (outerDSAdv 0)) = outerDSAdv 0 ∧
      p1.queryDecoder.decode (p1.query (innerDSAdv 0)) = innerDSAdv 0 ∧
      p3.queryDecoder.decode (p3.query (pairMulInit 1 2)) = pairMulInit 1 2 ∧
      p1.query (outerDSAdv 0) ≠ p1.query (innerDSAdv 0) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    fun h => by
      have heq := (authGMWOfDolevStrongBitOTRealNetPort 1).query.injective h
      simp only [outerDSAdv, innerDSAdv, Sum.inr.injEq] at heq
      cases heq⟩

/-- Uniform strict-PPT, steadiness, and composed-simulator certificates, plus expansion of both
Dolev–Strong slots at `n = 0` and above threshold at `(n = 3, t = 1, C = {0, 1})`, and exact
simulation at `n = 0` and `n = 1` (for arbitrary `C` and `t = 0`). -/
private example (κ : ℕ) (z : List Bool) (C₁ : Finset (Fin 1))
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (ARQ 0) (ARR 0))
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput (ARQ 1) (ARR 1))
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput (ARQ 3) (ARR 3)) :=
  let hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  And.intro (authGMWWordProtocolOfDolevStrongBitOT_isPPT 3 1 mhCap_polyTime) <|
  And.intro (steadyAdversaryAdmissible_authGMWWordTailSimOfDolevStrongBitOT 3 1 mhCap_polyTime) <|
  And.intro (steadyAdversaryAdmissible_authGMWWordSimOfDolevStrongBitOT 3 1 mhCap_polyTime) <|
  And.intro (authGMWWordSimOfDolevStrongBitOT_isPPT 3 1 mhCap_polyTime) <|
  And.intro (isPPT_compSim_authGMWWordSimOfDolevStrongBitOT 3 1 mhCap_polyTime hD.2) <|
  And.intro (eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose 0 mhCap
    (dummyAdversary 0 _ _) ∅ Z₀ κ z) <|
  And.intro (eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose 1 mhCap
    (dummyAdversary 3 _ _) {0, 1} Z₃ κ z) <|
  And.intro (eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one (Nat.zero_le 1) 0 mhCap
    ∅ Z₀ κ z)
    (eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one le_rfl 0 mhCap C₁ Z₁ κ z)

/-! ### Explicit error bounds, pointwise theorems, and negligibility -/

private theorem err_60_lt (n : ℕ) (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    0 < authGMWOfDolevStrongBitOTErr n mhCap 60 4 ∧
      authGMWOfDolevStrongBitOTErr n mhCap 60 4 < 1 := by
  have hp1 : pairCount 1 = 0 := by decide
  have hp2 : pairCount 2 = 1 := by decide
  have hp3 : pairCount 3 = 3 := by decide
  have hp4 : pairCount 4 = 6 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    (simp only [authGMWOfDolevStrongBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, mhCap, hp1, hp2, hp3, hp4]
     norm_num)

/-- Error-bound boundary facts: `0` at `n = 0`; positive call-independent `n = 1` bound equal to
`authGMWMultiCap 1 mhCap 60 * 2⁻¹ ^ 61` despite exact `n = 1` simulation; strict ordering
`empty/univ < base < total < 1` at `n = 3, κ = 60, q = 4`; negligibility at `n = 0` and `n = 3`;
and non-negligibility when `cap κ = 2 ^ κ` at `n = 3`. -/
private example (κ q : ℕ) :
    authGMWOfDolevStrongBitOTErr 0 mhCap κ q = 0 ∧
      authGMWOfDolevStrongBitOTErr 1 mhCap 60 4 = authGMWOfBitOTBaseErr 1 mhCap 60 ∧
      authGMWOfBitOTBaseErr 1 mhCap 60 =
        (authGMWMultiCap 1 mhCap 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 61 ∧
      0 < authGMWOfBitOTBaseErr 1 mhCap 60 ∧
      (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap mhCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) <
        authGMWOfBitOTBaseErr 3 mhCap 60 ∧
      authGMWOfBitOTBaseErr 3 mhCap 60 < authGMWOfDolevStrongBitOTErr 3 mhCap 60 4 ∧
      Negligible (fun k => authGMWOfDolevStrongBitOTErr 0 mhCap k (k + 1)) ∧
      Negligible (fun k => authGMWOfDolevStrongBitOTErr 3 mhCap k (k + 1)) ∧
      ¬ Negligible (fun k => authGMWOfDolevStrongBitOTErr 3 (fun m => 2 ^ m) k 0) := by
  have hpoly : PolynomiallyBounded mhCap := mhCap_polyTime.polynomiallyBounded
  have hq : PolynomiallyBounded (fun k : ℕ => k + 1) := by fun_prop
  have hp0 : pairCount 0 = 0 := by decide
  have hp1 : pairCount 1 = 0 := by decide
  have hp3 : pairCount 3 = 3 := by decide
  refine ⟨by simp [authGMWOfDolevStrongBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, hp0],
    by simp [authGMWOfDolevStrongBitOTErr, hp1],
    by simp [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr,
      hp1],
    by simpa [authGMWOfDolevStrongBitOTErr, hp1] using (err_60_lt 1 (by decide)).1,
    ?_, ?_, negligible_authGMWOfDolevStrongBitOTErr 0 hpoly hq,
    negligible_authGMWOfDolevStrongBitOTErr 3 hpoly hq, fun hneg => ?_⟩
  · simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr,
      hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap,
      mpGMWPairStride, mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp3, mhCap]
    norm_num
  · simp only [authGMWOfDolevStrongBitOTErr, hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls,
      hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget, authGMWHybridBudget, hp3]
    exact lt_add_of_pos_right _ (by norm_num)
  · refine not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun k => ?_)
    have hpow : (2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1) = (2 : ℝ≥0)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hk : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (k + 5))
    have hle : (15 : ℝ≥0) ≤ authGMWWordErr 3 (fun m => 2 ^ m) k := by
      calc (15 : ℝ≥0) = 30 * ((2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1)) := by
              rw [hpow]
              norm_num
        _ ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) *
              ((2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1)) := mul_le_mul_of_nonneg_right hk zero_le
        _ = authGMWWordErr 3 (fun m => 2 ^ m) k := by
              simp only [authGMWWordErr, Nat.cast_pow, Nat.cast_ofNat]
              ring
    exact hle.trans ((le_add_of_nonneg_left zero_le).trans
      ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)))

/-- Pointwise tail, general (`C = {1}`), downward-closed (`C = {0}`), and `∅`/`univ` (at `t = 0`)
bounds, including zero tail advantage at `n = 1` and zero `∅` bound at `n = 1`. -/
private example {Q R : Type} (z : List Bool)
    (A₁ : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (ACQ 1) (ACR 1) Q R)
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput Q R)
    (Z₁' : Environment 1 (AuthGMWInput 1) AuthGMWOutput (ARQ 1) (ARR 1))
    (hZ₁' : ProbOracleComp.IsQueryBounded (Z₁' 60 z) 4)
    (A₃ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (ACQ 3) (ACR 3) Q R)
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R)
    (hZ₃ : ProbOracleComp.IsQueryBounded (absorbAdversary {1} A₃ Z₃ 60 z) 4)
    (Z₃' : Environment 3 (AuthGMWInput 3) AuthGMWOutput (ARQ 3) (ARR 3))
    (hZ₃' : ProbOracleComp.IsQueryBounded (Z₃' 60 z) 4) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT 1 0 mhCap)
        (authGMWWordProtocolOfDolevStrong 1 0 mhCap) (dummyAdversary 1 _ _)
        (authGMWWordTailSimOfDolevStrongBitOT 1 0 mhCap) ∅ Z₁' 60 z = 0 ∧
      advantage (authGMWWordProtocolOfDolevStrongBitOT 1 0 mhCap)
        (fAuthGMWWord 1 mhCap).toProtocol A₁
        (compSim (authGMWWordSimOfDolevStrongBitOT 1 0 mhCap) A₁) ∅ Z₁ 60 z = 0 ∧
      advantage agProto3 (authGMWWordProtocolOfDolevStrong 3 1 mhCap) (dummyAdversary 3 _ _)
        agTailSim3 {1} Z₃' 60 z ≤
        multiHComErr 3 (authGMWMultiCap 3 mhCap) {1} 60 +
          ((({1} : Finset (Fin 3)).card * (3 - ({1} : Finset (Fin 3)).card) *
            (2 * max (60 + 1) (2 * 60)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60 +
          (pairCount 3 : ℝ≥0) * hComMulOfBitOTTotalErr (authGMWPairCap mhCap) 60
            (ucAbsorbBound 4 (authGMWBCHybridBudget 3)) ∧
      advantage agProto3 (fAuthGMWWord 3 mhCap).toProtocol A₃ (compSim agSim3 A₃) {1} Z₃ 60 z < 1 ∧
      advantage agProto3 (fAuthGMWWord 3 mhCap).toProtocol A₃ (compSim agSim3 A₃) {0} Z₃ 60 z ≤
        authGMWOfBitOTBaseErr 3 mhCap 60 ∧
      advantage (authGMWWordProtocolOfDolevStrongBitOT 3 0 mhCap)
        (fAuthGMWWord 3 mhCap).toProtocol A₃
        (compSim (authGMWWordSimOfDolevStrongBitOT 3 0 mhCap) A₃) ∅ Z₃ 60 z ≤
        (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap mhCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) ∧
      advantage (authGMWWordProtocolOfDolevStrongBitOT 3 0 mhCap)
        (fAuthGMWWord 3 mhCap).toProtocol A₃
        (compSim (authGMWWordSimOfDolevStrongBitOT 3 0 mhCap) A₃) Finset.univ Z₃ 60 z ≤
        (pairCount 3 : ℝ≥0) *
          ((mulExtCap (authGMWPairCap mhCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) := by
  have hp1 : pairCount 1 = 0 := by decide
  refine ⟨nonpos_iff_eq_zero.mp
      ((advantage_authGMWWordOfDolevStrongBitOT_tail_le 0 mhCap (.inl (by decide))
        Z₁' 60 4 z hZ₁').trans_eq (by simp [hp1])),
    nonpos_iff_eq_zero.mp
      ((advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ 0 mhCap A₁ (.inl rfl)
        Z₁ 60 z).trans_eq (by simp [hp1])),
    advantage_authGMWWordOfDolevStrongBitOT_tail_le 1 mhCap (.inl (by decide)) Z₃' 60 4 z hZ₃',
    (advantage_authGMWWordOfDolevStrongBitOT_compSim_le 1 mhCap A₃ (.inl (by decide))
      Z₃ 60 4 z hZ₃).trans_lt (err_60_lt 3 (by decide)).2,
    advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact 1 mhCap A₃ (.inl (by decide))
      (by decide) Z₃ 60 z,
    advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ 0 mhCap A₃ (.inl rfl)
      Z₃ 60 z,
    advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ 0 mhCap A₃ (.inr rfl)
      Z₃ 60 z⟩

/-! ### `(κ, z)`-scaling interactive environment -/

/-- Party `i` queries `.queryOpen (κ + z.length)` and XORs `out.isSome` with `z.headD false`. -/
private def agProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z =>
  queryParty i (.queryOpen (κ + z.length)) >>= fun out =>
    pure (xor out.isSome (z.headD false))

/-- Four-query interactive environment: sends `.openTo (κ + z.length) i`, sends two control queries
`q₁` and `q₂`, and finishes with `agProbeEnv n i`. -/
private def agOpenProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q₁ q₂ : Q) :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z =>
  queryParty i (.openTo (κ + z.length) i) >>= fun _ =>
    queryAdv q₁ >>= fun _ =>
      queryAdv q₂ >>= fun _ => agProbeEnv n i κ z

private theorem computable_agQueries (n : ℕ) [NeZero n] (i : Fin n) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
        (fun a => (authGMWPartyPort n).query (i, .openTo (κ a + (z a).length) i)) enc encBits ∧
      ComputableInPolyTime
        (fun a => (authGMWPartyPort n).query (i, .queryOpen (κ a + (z a).length))) enc encBits := by
  have hi := ComputableInPolyTime.const (encIn := enc) (encOut := encFinEnum (Fin n)) i
  have hw : ComputableInPolyTime (fun a => κ a + (z a).length) enc encNat := by realize_ppt
  exact ⟨(hi.prod (computable_authGMWInput_openTo hw hi)).encoding_comp,
    (hi.prod (computable_authGMWInput_queryOpen hw)).encoding_comp⟩

private theorem isPPT_agProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) : (agProbeEnv n i).IsPPT (authGMWPartyPort n) port := by
  let iface := WordInterface.exec (authGMWPartyPort n) port
  have hq := (computable_agQueries n i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).2
  let wNone := (authGMWPartyPort n).reply none
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool => xor (!decide (p.2 = wNone)) (p.1.aux.headD false))
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => Sum.inl (i, .queryOpen (e.secParam + e.aux.length)))
    (k := fun e w => pure (xor (!decide (w = wNone)) (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hq (by realize_ppt)
    (iface.isOraclePPTOn_lowerWith_pure hpost)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r => by
        change pure (xor (!decide ((authGMWPartyPort n).reply r = (authGMWPartyPort n).reply none))
          (e.aux.headD false)) = pure (xor r.isSome (e.aux.headD false))
        cases r <;> simp [(authGMWPartyPort n).reply.injective.eq_iff]

private theorem hasPolyRequestCost_agProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) : HasPolyRequestCost (authGMWPartyPort n) port (agProbeEnv n i) := by
  have _ := (computable_agQueries n i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).2
  exact ⟨fun p => ((authGMWPartyPort n).query (i, .queryOpen (p.1 + p.2.length))).length + 1 + 0,
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem isPPT_agOpenProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    (agOpenProbeEnv n i q₁ q₂).IsPPT (authGMWPartyPort n) port := by
  let iface := WordInterface.exec (authGMWPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hopen := (computable_agQueries n i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).1
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (i, .openTo (e.secParam + e.aux.length) i))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hopen hlim
    (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₁)
      (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
      (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₂)
        (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
        (isPPT_agProbeEnv n i port)))

private theorem hasPolyRequestCost_agOpenProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    HasPolyRequestCost (authGMWPartyPort n) port (agOpenProbeEnv n i q₁ q₂) := by
  obtain ⟨B, hB, hle⟩ := hasPolyRequestCost_agProbeEnv n i port
  have _ := (computable_agQueries n i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).1
  exact ⟨fun p => ((authGMWPartyPort n).query (i, .openTo (p.1 + p.2.length) i)).length + 1 +
      ((port.query q₁).length + 1 + ((port.query q₂).length + 1 + B p)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => hle κ z⟩

private theorem isQueryBounded_agOpenProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q₁ q₂ : Q)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (agOpenProbeEnv n i (R := R) q₁ q₂ κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `agOpenProbeEnv`'s request cost is unbounded by any constant in `κ` alone (`z = []`) and
independently in `z.length` alone (`κ = 0`). -/
private example (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (port : WordPort Q R) (q₁ q₂ : Q) :
    (¬ ∃ B : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) port).requestCost
      (agOpenProbeEnv n i (R := R) q₁ q₂ κ []) B) ∧
    (¬ ∃ B : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) port).requestCost
      (agOpenProbeEnv n i (R := R) q₁ q₂ 0 z) B) := by
  have hbad (B κ : ℕ) (z : List Bool) (hsum : κ + z.length = 2 ^ B)
      (h : OracleComp.IsCostBounded (WordInterface.exec (authGMWPartyPort n) port).requestCost
        (agOpenProbeEnv n i (R := R) q₁ q₂ κ z) B) : False := by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    change ((authGMWPartyPort n).query (i, .openTo (κ + z.length) i)).length + 1 ≤ B at h1
    rw [hsum] at h1
    have hlen := length_authGMWPartyPort_query_openTo_le n i (2 ^ B) i
    have hpow : (encNat (2 ^ B)).length = B + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    omega
  exact ⟨fun ⟨B, hB⟩ => hbad B (2 ^ B) [] (by simp) (hB (2 ^ B)),
    fun ⟨B, hB⟩ => hbad B 0 (List.replicate (2 ^ B) false) (by simp) (hB _)⟩

/-! ### Positive joint closeout, polymorphic emulation, and rejections -/

private def agCloseEnv (n : ℕ) (i : Fin n) (q₂ : AuthGMWOfDolevStrongBitOTRealQ n) :
    Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n) :=
  agOpenProbeEnv n i (R := AuthGMWOfDolevStrongBitOTRealR n) (outerDSAdv i) q₂

private theorem ag_uncapped_closeout (n t κ₀ : ℕ) [NeZero n] (i : Fin n)
    (q₂ : AuthGMWOfDolevStrongBitOTRealQ n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (hlt : authGMWOfDolevStrongBitOTErr n mhCap κ₀ 4 < 1) :
    (authGMWOfDolevStrongBitOTThresholdSource n t (authGMWOfDolevStrongBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
        (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
        C (agCloseEnv n i q₂) ∧
      (authGMWWordTarget n (AuthGMWOfDolevStrongBitOTRealQ n)
        (AuthGMWOfDolevStrongBitOTRealR n)).Tests (authGMWPartyPort n)
        (authGMWOfDolevStrongBitOTRealNetPort n)
        (authGMWWordSimOfDolevStrongBitOT n t mhCap) C (agCloseEnv n i q₂) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (authGMWWordSimOfDolevStrongBitOT n t mhCap) C (agCloseEnv n i q₂)) scalingDraw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
            (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n)
              (AuthGMWOfDolevStrongBitOTRealR n)))
          C (agCloseEnv n i q₂)) scalingDraw κ)) ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ₀)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
            (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n)
              (AuthGMWOfDolevStrongBitOTRealR n)))
          C (agCloseEnv n i q₂)) scalingDraw κ₀) < 1 := by
  have hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy n t
  have hZ : (agCloseEnv n i q₂).IsPPT (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n) :=
    isPPT_agOpenProbeEnv n i (authGMWOfDolevStrongBitOTRealNetPort n) (outerDSAdv i) q₂
  have hq : ∀ κ z, ProbOracleComp.IsQueryBounded
      (absorbAdversary C
        (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
        (agCloseEnv n i q₂) κ z) 4 := fun κ z => by
    rw [absorbAdversary_dummy]
    exact isQueryBounded_agOpenProbeEnv n i (outerDSAdv i) q₂ κ z
  have hU : (authGMWOfDolevStrongBitOTThresholdSource n t
      (authGMWOfDolevStrongBitOTRealNetPort n)).Tests (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      C (agCloseEnv n i q₂) :=
    ⟨hZ, hC, .inr ⟨Polynomial.C 4, fun κ z => by
      rw [Polynomial.eval_C]
      exact hq κ z⟩⟩
  have wU := authGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le n t mhCap_polyTime
  have wUA := authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t
    mhCap_polyTime (authGMWOfDolevStrongBitOTRealNetPort n) hD
  have wUC := authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t
    mhCap_polyTime (authGMWOfDolevStrongBitOTRealNetPort n) hD
  have hb := wUC.bound κ₀ 4 C (agCloseEnv n i q₂) scalingDraw ⟨hC, .inr fun z _ => hq κ₀ z⟩
  exact ⟨hU, wU.carry C (agCloseEnv n i q₂) hU,
    wU.close C (agCloseEnv n i q₂) hU scalingDraw isPPTOn_scalingDraw,
    wUA.close C (agCloseEnv n i q₂) hU scalingDraw isPPTOn_scalingDraw,
    hb.trans_lt hlt⟩

private theorem ag_execCut_closeout (n t κ₀ : ℕ) [NeZero n] (i : Fin n)
    (q₂ : AuthGMWOfDolevStrongBitOTRealQ n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (hlt : authGMWOfDolevStrongBitOTErr n mhCap κ₀ 4 < 1) :
    (authGMWOfDolevStrongBitOTExecCutThresholdSource n t
        (authGMWOfDolevStrongBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
        (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
        C (agCloseEnv n i q₂) ∧
      (authGMWExecCutTarget n mhCap (authGMWOfDolevStrongBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
        (authGMWWordSimOfDolevStrongBitOT n t mhCap) C (agCloseEnv n i q₂) ∧
      (authGMWExecCutTarget n mhCap (authGMWOfDolevStrongBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
        (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n)))
        C (agCloseEnv n i q₂) ∧
      (authGMWExecCutCallTarget n mhCap (authGMWOfDolevStrongBitOTRealNetPort n)).tester κ₀ 4
        (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n)))
        C (agCloseEnv n i q₂) scalingDraw ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n)
        (authGMWOfDolevStrongBitOTRealNetPort n)
        (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
        (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
        C (agCloseEnv n i q₂) ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n)
        (authGMWOfDolevStrongBitOTRealNetPort n) (fAuthGMWWord n mhCap).toProtocol
        (authGMWWordSimOfDolevStrongBitOT n t mhCap) C (agCloseEnv n i q₂) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n mhCap).toProtocol
        (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n)))
        C (agCloseEnv n i q₂) κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
        (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
        C (agCloseEnv n i q₂) κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (authGMWWordSimOfDolevStrongBitOT n t mhCap) C (agCloseEnv n i q₂)) scalingDraw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
            (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n)
              (AuthGMWOfDolevStrongBitOTRealR n)))
          C (agCloseEnv n i q₂)) scalingDraw κ)) ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap)
          (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
          C (agCloseEnv n i q₂)) scalingDraw κ₀)
        (Computational.sampled (exec (fAuthGMWWord n mhCap).toProtocol
          (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap)
            (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n)
              (AuthGMWOfDolevStrongBitOTRealR n)))
          C (agCloseEnv n i q₂)) scalingDraw κ₀) < 1 := by
  have hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy n t
  have hZ : (agCloseEnv n i q₂).IsPPT (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n) :=
    isPPT_agOpenProbeEnv n i (authGMWOfDolevStrongBitOTRealNetPort n) (outerDSAdv i) q₂
  have hcost : HasPolyRequestCost (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n) (agCloseEnv n i q₂) :=
    hasPolyRequestCost_agOpenProbeEnv n i (authGMWOfDolevStrongBitOTRealNetPort n) (outerDSAdv i) q₂
  have hE : (authGMWOfDolevStrongBitOTExecCutThresholdSource n t
      (authGMWOfDolevStrongBitOTRealNetPort n)).Tests (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      C (agCloseEnv n i q₂) := ⟨hZ, hC, hcost⟩
  have wED := authGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le n t
    mhCap_polyTime
  have wEA := authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le n t
    mhCap_polyTime (authGMWOfDolevStrongBitOTRealNetPort n) hD
  have wEC := authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le n t
    mhCap_polyTime (authGMWOfDolevStrongBitOTRealNetPort n) hD
  have hECt : (authGMWOfDolevStrongBitOTExecCutThresholdCallSource n t
      (authGMWOfDolevStrongBitOTRealNetPort n)).tester κ₀ 4
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      C (agCloseEnv n i q₂) scalingDraw := ⟨hE, .inr fun z _ => by
    rw [absorbAdversary_dummy]
    exact isQueryBounded_agOpenProbeEnv n i (outerDSAdv i) q₂ κ₀ z⟩
  have hb := wEC.bound κ₀ 4 C (agCloseEnv n i q₂) scalingDraw hECt
  exact ⟨hE, wED.carry C (agCloseEnv n i q₂) hE, wEA.carry C (agCloseEnv n i q₂) hE,
    wEC.carry κ₀ 4 C (agCloseEnv n i q₂) scalingDraw hECt,
    execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C (agCloseEnv n i q₂) hcost,
    execCap_fAuthGMWWord_of_cost n mhCap
      (authGMWWordSimOfDolevStrongBitOT_isPPT n t mhCap_polyTime) C (agCloseEnv n i q₂) hcost,
    isPPT_ideal_exec_authGMWWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    isPPT_real_exec_authGMWWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    wED.close C (agCloseEnv n i q₂) hE scalingDraw isPPTOn_scalingDraw,
    wEA.close C (agCloseEnv n i q₂) hE scalingDraw isPPTOn_scalingDraw,
    hb.trans_lt hlt⟩

/-- Joint execution-capped closeout across `n = 1, 2, 3, 4`, including `∅`, `Finset.univ`,
downward-closed `{0}`, non-downward-closed `{1}`, all `C` at `(n = 3, t = 2)`, and
`(n = 4, t = 2, {0, 1})`. -/
private example (C₃ : Finset (Fin 3)) :=
  let h1 := (err_60_lt 1 (by decide)).2
  let h2 := (err_60_lt 2 (by decide)).2
  let h3 := (err_60_lt 3 (by decide)).2
  let h4 := (err_60_lt 4 (by decide)).2
  And.intro (ag_execCut_closeout 1 0 60 0 (innerDSAdv 0) ∅ (.inl (by decide)) h1) <|
  And.intro (ag_execCut_closeout 1 0 60 0 (innerDSAdv 0) Finset.univ (.inr rfl) h1) <|
  And.intro (ag_execCut_closeout 2 1 60 0 (pairMulInit 0 1) {0} (.inl (by decide)) h2) <|
  And.intro (ag_execCut_closeout 2 1 60 0 (pairMulInit 0 1) {1} (.inl (by decide)) h2) <|
  And.intro (ag_execCut_closeout 3 1 60 0 (innerDSAdv 0) ∅ (.inl (by decide)) h3) <|
  And.intro (ag_execCut_closeout 3 1 60 0 (pairMulInit 1 2) {0} (.inl (by decide)) h3) <|
  And.intro (ag_execCut_closeout 3 1 60 0 (pairMulInit 0 2) {1} (.inl (by decide)) h3) <|
  And.intro (ag_execCut_closeout 3 1 60 0 (pairMulInit 1 2) Finset.univ (.inr rfl) h3) <|
  And.intro (ag_execCut_closeout 3 2 60 0 (pairMulInit 1 2) C₃
    (DolevStrong.card_le_pred_or_eq_univ C₃) h3)
    (ag_execCut_closeout 4 2 60 0 (pairMulInit 2 3) {0, 1} (.inl (by decide)) h4)

/-- Joint uncapped closeout at `(1, 0, ∅)`, `(3, 1, {0})`, and non-downward-closed `(3, 1, {1})`. -/
private example :=
  let h1 := (err_60_lt 1 (by decide)).2
  let h3 := (err_60_lt 3 (by decide)).2
  And.intro (ag_uncapped_closeout 1 0 60 0 (innerDSAdv 0) ∅ (.inl (by decide)) h1) <|
  And.intro (ag_uncapped_closeout 3 1 60 0 (pairMulInit 1 2) {0} (.inl (by decide)) h3)
    (ag_uncapped_closeout 3 1 60 0 (pairMulInit 0 2) {1} (.inl (by decide)) h3)

/-- All four `EmulatesOn` / `ConcreteEmulates` theorems hold over an arbitrary control `WordPort`,
and real-side `ExecCap` holds for an arbitrary (not assumed PPT) zero-query environment
`fun κ _ => pure (P κ)` and arbitrary `C`. -/
private example {Q R : Type} (control : WordPort Q R) (P : ℕ → Bool) (C : Finset (Fin 3)) :=
  let hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  let ZP : Environment 3 (AuthGMWInput 3) AuthGMWOutput (ARQ 3) (ARR 3) := fun κ _ => pure (P κ)
  let hcostP : HasPolyRequestCost (authGMWPartyPort 3)
      (authGMWOfDolevStrongBitOTRealNetPort 3) ZP :=
    ⟨fun _ => 0, .const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  And.intro (authGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le 3 1
    mhCap_polyTime control) <|
  And.intro (authGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le 3 1
    mhCap_polyTime control) <|
  And.intro (authGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le 3 1
    mhCap_polyTime control) <|
  And.intro (authGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
    3 1 mhCap_polyTime control) <|
  And.intro (authGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le 3 1
    mhCap_polyTime agBitsPort : Computational.ConcreteEmulates agCallSrc3
      (authGMWWordCallTarget 3 agBitsPort) agProto3 (fAuthGMWWord 3 mhCap).toProtocol
      (fun _ q => q) (authGMWOfDolevStrongBitOTErr 3 mhCap)) <|
  And.intro (authGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le 3 1
    mhCap_polyTime agBitsPort : Computational.ConcreteEmulates agExecCallSrc3 agExecCallTgt3
      agProto3 (fAuthGMWWord 3 mhCap).toProtocol (fun _ q => q)
      (authGMWOfDolevStrongBitOTErr 3 mhCap))
    (execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost 3 1 mhCap_polyTime hD.1
      hD.2.requestCostBounded C ZP hcostP)

/-- Threshold rejection at `(3, 1, {0, 1})` and `(2, 0, {0})` across all four source profiles,
call-budget `q = 0` rejection at non-downward-closed `{1}` versus acceptance at downward-closed
`{0}`, while real/ideal `ExecCap` and both closed output laws still hold above threshold at
`(3, 1, {0, 1})`. -/
private example :
    let p3 := authGMWOfDolevStrongBitOTRealNetPort 3
    let p2 := authGMWOfDolevStrongBitOTRealNetPort 2
    let D3 := dummyAdversary 3 (ARQ 3) (ARR 3)
    let D2 := dummyAdversary 2 (ARQ 2) (ARR 2)
    let Z3 := agOpenProbeEnv 3 0 (R := ARR 3) (outerDSAdv 0) (innerDSAdv 0)
    let Z2 := agOpenProbeEnv 2 0 (R := ARR 2) (outerDSAdv 0) (innerDSAdv 0)
    ¬ (authGMWOfDolevStrongBitOTThresholdSource 3 1 p3).Tests (authGMWPartyPort 3) p3 D3 {0, 1} Z3 ∧
    ¬ (authGMWOfDolevStrongBitOTThresholdCallSource 3 1 p3).tester 60 4 D3 {0, 1} Z3 scalingDraw ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdSource 3 1 p3).Tests
        (authGMWPartyPort 3) p3 D3 {0, 1} Z3 ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdCallSource 3 1 p3).tester
        60 4 D3 {0, 1} Z3 scalingDraw ∧
    ¬ (authGMWOfDolevStrongBitOTThresholdSource 2 0 p2).Tests (authGMWPartyPort 2) p2 D2 {0} Z2 ∧
    ¬ (authGMWOfDolevStrongBitOTThresholdCallSource 2 0 p2).tester 60 4 D2 {0} Z2 scalingDraw ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdSource 2 0 p2).Tests
        (authGMWPartyPort 2) p2 D2 {0} Z2 ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdCallSource 2 0 p2).tester
        60 4 D2 {0} Z2 scalingDraw ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdCallSource 3 1 p3).tester
        60 0 D3 {1} Z3 scalingDraw ∧
    (authGMWOfDolevStrongBitOTExecCutThresholdCallSource 3 1 p3).tester
        60 0 D3 {0} Z3 scalingDraw ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWOfDolevStrongBitOTCompNetPort 3) p3
        agProto3 D3 {0, 1} Z3 ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) p3
        (fAuthGMWWord 3 mhCap).toProtocol (compSim agSim3 D3) {0, 1} Z3 ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 mhCap).toProtocol
        (compSim agSim3 D3) {0, 1} Z3 κ z) ∧
    IsPPT encBool (fun κ z => exec agProto3 D3 {0, 1} Z3 κ z) := by
  intro p3 p2 D3 D2 Z3 Z2
  have hb3 : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) := by
    decide
  have hb2 : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨ ({0} : Finset (Fin 2)) = Finset.univ) := by
    decide
  have hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hZ := isPPT_agOpenProbeEnv 3 0 p3 (outerDSAdv 0) (innerDSAdv 0)
  have hcost := hasPolyRequestCost_agOpenProbeEnv 3 0 p3 (outerDSAdv 0) (innerDSAdv 0)
  have hS := authGMWWordSimOfDolevStrongBitOT_isPPT 3 1 mhCap_polyTime
  refine ⟨fun ⟨_, hC, _⟩ => hb3 hC, fun ⟨hC, _⟩ => hb3 hC,
    fun ⟨_, hC, _⟩ => hb3 hC, fun ⟨⟨_, hC, _⟩, _⟩ => hb3 hC,
    fun ⟨_, hC, _⟩ => hb2 hC, fun ⟨hC, _⟩ => hb2 hC,
    fun ⟨_, hC, _⟩ => hb2 hC, fun ⟨⟨_, hC, _⟩, _⟩ => hb2 hC,
    fun ⟨_, hq⟩ => ?_, ⟨⟨hZ, .inl (by decide), hcost⟩, .inl (by decide)⟩,
    execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost 3 1 mhCap_polyTime hD.1
      hD.2.requestCostBounded {0, 1} Z3 hcost,
    execCap_fAuthGMWWord_compSim_of_cost 3 mhCap hS hD.1 hD.2.requestCostBounded {0, 1} Z3 hcost,
    isPPT_ideal_exec_authGMWWordOfDolevStrongBitOT_of_cost 3 1 mhCap_polyTime hD.1
      hD.2.requestCostBounded {0, 1} hZ hcost,
    isPPT_real_exec_authGMWWordOfDolevStrongBitOT_of_cost 3 1 mhCap_polyTime hD.1
      hD.2.requestCostBounded {0, 1} hZ hcost⟩
  rcases hq with hdown | h0
  · exact absurd (hdown 0 1 (by decide) (by decide)) (by decide)
  · have hmem : encUnary 60 ∈ (scalingDraw 60).eval.support := by simp [scalingDraw]
    have hq0 := h0 (encUnary 60) hmem
    rw [absorbAdversary_dummy] at hq0
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hq0).1
    exact Nat.not_succ_le_zero 0 h1

/-! ### Non-steady reply-stashing adversary witness (`#5293`) -/

/-- Stateful adversary returning its previously stored word and storing the encoded reply to a fixed
network query `q` across activations. -/
private def agStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem agStashAdv_isPPT {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    (agStashAdv (n := n) net q).IsPPT net agBitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net agBitsPort).Channel)
    encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, agStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, agStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem agStashAdv_cost {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net agBitsPort (agStashAdv (n := n) net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_agStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q)
    {r : ℕ → R} (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net agBitsPort (agStashAdv (n := n) net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (agStashAdv (n := n) net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (agStashAdv (n := n) net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net agBitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (agStashAdv (n := n) net q) (WordInterface.net net)
        (WordInterface.net agBitsPort) cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [agStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

private theorem ag_stash_witness (n t : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let net := authGMWOfDolevStrongBitOTRealNetPort n
    let q : ARQ n := .inr (.sub (slot1 n) (.inl (0, .queryCommit 0 0)))
    let A := agStashAdv (n := n) net q
    let Z := agOpenProbeEnv n 0 (R := List Bool) ([] : List Bool) [true]
    ¬ SteadyAdversaryAdmissible net agBitsPort A ∧
      ¬ (authGMWOfDolevStrongBitOTThresholdSource n t agBitsPort).Eligible agBitsPort A ∧
      ¬ (authGMWOfDolevStrongBitOTExecCutThresholdSource n t agBitsPort).Eligible agBitsPort A ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n)
        agBitsPort (authGMWWordProtocolOfDolevStrongBitOT n t mhCap) A C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) agBitsPort
        (fAuthGMWWord n mhCap).toProtocol
        (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n mhCap).toProtocol
        (compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfDolevStrongBitOT n t mhCap) A C Z κ z) :=
  by
  intro net q A Z
  have hns : ¬ SteadyAdversaryAdmissible net agBitsPort A :=
    not_steady_agStashAdv net q
      (r := fun k => (.inr (.inr ⟨slot1 n, .inl (some (.committed 0 k))⟩) : ARR n))
      fun a b h => by
        have h1 := Sum.inr.inj (Sum.inr.inj h)
        have h2 : (Sum.inl (some (.committed 0 a)) :
            RoutedNetR (MultiHComOutput n) (MultiHComOfDolevStrongBitOTCompNetR n)) =
            Sum.inl (some (.committed 0 b)) := eq_of_heq (Sigma.mk.inj h1).2
        cases h2
        rfl
  have hA := agStashAdv_isPPT (n := n) net q
  have hcostA := agStashAdv_cost (n := n) net q
  have hZ := isPPT_agOpenProbeEnv n 0 agBitsPort [] [true]
  have hcost := hasPolyRequestCost_agOpenProbeEnv n 0 agBitsPort [] [true]
  exact ⟨hns, fun h => hns h.2, fun h => hns h.2,
    execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost n t mhCap_polyTime hA hcostA C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost n mhCap
      (authGMWWordSimOfDolevStrongBitOT_isPPT n t mhCap_polyTime) hA hcostA C Z hcost,
    isPPT_ideal_exec_authGMWWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hA hcostA C hZ hcost,
    isPPT_real_exec_authGMWWordOfDolevStrongBitOT_of_cost n t mhCap_polyTime hA hcostA C hZ hcost⟩

/-- Non-steady adversary check at `n = 1` and above-threshold `(n = 3, t = 1, C = {0, 1})`. -/
private example :=
  And.intro (ag_stash_witness 1 0 ∅) (ag_stash_witness 3 1 {0, 1})

/-! ### Echo-doubling separation from uncapped `authGMWWordTarget` (`#10521`) -/

/-- Stateless adversary ignoring the network and doubling every control word `w ↦ w ++ w`. -/
private def agDoublingAdv (n : ℕ) {NQ NR : Type} (_net : WordPort NQ NR) :
    Adversary n (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem agDoublingAdv_isPPT (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    (agDoublingAdv n net).IsPPT net agBitsPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem agDoublingAdv_steady (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net agBitsPort (agDoublingAdv n net) where
  steady := by
    obtain ⟨a⟩ := agDoublingAdv_isPPT n net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds. -/
private def agFeedbackEnv (n : ℕ) :
    Environment n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query
      (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem agFeedbackEnv_isPPT (n : ℕ) [NeZero n] :
    (agFeedbackEnv n).IsPPT (authGMWPartyPort n) agBitsPort := by
  let iE := WordInterface.exec (authGMWPartyPort n) agBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [agFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_agRepliesFitOn {n : ℕ} [NeZero n] {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool →
      ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (authGMWPartyPort n) agBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr u)) w >>=
        cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query
      (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr w) >>= _) =
      prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_agFeedbackEnv (n : ℕ) [NeZero n] {NQ NR : Type}
    {net : WordPort NQ NR} {S : Adversary n (List Bool) (List Bool) NQ NR} (C : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (authGMWPartyPort n) net agBitsPort S C (agFeedbackEnv n) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_mul_le_of_agRepliesFitOn (n := n) (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem ag_doubling_separation (n t : ℕ) [NeZero n] (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ) (hdown : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C) :
    let port := authGMWOfDolevStrongBitOTRealNetPort n
    let A := agDoublingAdv n port
    let S := compSim (authGMWWordSimOfDolevStrongBitOT n t mhCap) A
    let fb := agFeedbackEnv n
    (authGMWOfDolevStrongBitOTExecCutThresholdSource n t agBitsPort).Eligible agBitsPort A ∧
    (authGMWOfDolevStrongBitOTThresholdSource n t agBitsPort).Tests
      (authGMWPartyPort n) agBitsPort A C fb ∧
    Computational.Witness (authGMWPartyPort n) agBitsPort
      (authGMWOfDolevStrongBitOTThresholdSource n t agBitsPort)
      (authGMWWordTarget n (List Bool) (List Bool))
      (authGMWWordProtocolOfDolevStrongBitOT n t mhCap) (fAuthGMWWord n mhCap).toProtocol A S ∧
    (authGMWWordTarget n (List Bool) (List Bool)).Tests (authGMWPartyPort n) agBitsPort S C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) port agBitsPort A C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) agBitsPort S C fb ∧
    ¬ Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) agBitsPort
      (fAuthGMWWord n mhCap).toProtocol S C fb ∧
    ¬ (authGMWExecCutTarget n mhCap agBitsPort).Tests (authGMWPartyPort n) agBitsPort S C fb ∧
    ¬ (authGMWOfDolevStrongBitOTExecCutThresholdSource n t agBitsPort).Tests
      (authGMWPartyPort n) agBitsPort A C fb ∧
    ¬ Nonempty (Computational.Witness (authGMWPartyPort n) agBitsPort
      (authGMWOfDolevStrongBitOTThresholdSource n t agBitsPort)
      (authGMWExecCutTarget n mhCap agBitsPort)
      (authGMWWordProtocolOfDolevStrongBitOT n t mhCap) (fAuthGMWWord n mhCap).toProtocol A S) := by
  intro port A S fb
  have hA : (authGMWOfDolevStrongBitOTExecCutThresholdSource n t agBitsPort).Eligible
      agBitsPort A := ⟨agDoublingAdv_isPPT n port, agDoublingAdv_steady n port⟩
  have hfb := agFeedbackEnv_isPPT n
  have hU : (authGMWOfDolevStrongBitOTThresholdSource n t agBitsPort).Tests
      (authGMWPartyPort n) agBitsPort A C fb := ⟨hfb, hC, .inl hdown⟩
  have hNoReal := not_adversaryCap_agFeedbackEnv (net := port) (S := A) n C fun _ _ s => ⟨s, rfl⟩
  have hNoIdeal := not_adversaryCap_agFeedbackEnv (net := authGMWIdealNetPort n) (S := S) n C
    fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, agDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (authGMWExecCutTarget n mhCap agBitsPort).Tests
      (authGMWPartyPort n) agBitsPort S C fb :=
    fun h => hNoIdeal ((tests_authGMWExecCutTarget_iff n mhCap agBitsPort S C fb).mp h).2
  exact ⟨hA, hU,
    authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t mhCap_polyTime
      agBitsPort hA,
    ⟨hfb, trivial⟩, hNoReal, hNoIdeal, fun h => hNoIdeal h.1, hNoTarget,
    fun h => hNoTarget
      ((authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le n t
        mhCap_polyTime agBitsPort hA).carry C fb h),
    fun ⟨w⟩ => hNoTarget (w.carry C fb hU)⟩

/-- Echo-doubling `#10521` separation at `(n = 1, t = 0, C = ∅)` and `(n = 3, t = 1, C = {0})`. -/
private example :=
  And.intro (ag_doubling_separation 1 0 ∅ (.inl (by decide)) (by decide))
    (ag_doubling_separation 3 1 {0} (.inl (by decide)) (by decide))

/-- Concrete call-indexed `#10521` separation at `(n = 3, t = 1, C = {0}, q = 0)`: `agCallSrc3`
admits `(agDoublingAdv, agFeedbackEnv 3)` while `agExecCallTgt3` and `agExecCallSrc3` reject it. -/
private example :
    let A := agDoublingAdv 3 (authGMWOfDolevStrongBitOTRealNetPort 3)
    let S := compSim agSim3 A
    agCallSrc3.adversary A ∧
      agCallSrc3.tester 60 0 A {0} (agFeedbackEnv 3) scalingDraw ∧
      (authGMWWordTarget 3 (List Bool) (List Bool)).Tests
        (authGMWPartyPort 3) agBitsPort S {0} (agFeedbackEnv 3) ∧
      ¬ agExecCallTgt3.tester 60 0 S {0} (agFeedbackEnv 3) scalingDraw ∧
      ¬ agExecCallSrc3.tester 60 0 A {0} (agFeedbackEnv 3) scalingDraw := by
  intro A S
  have hA : agCallSrc3.adversary A :=
    ⟨agDoublingAdv_isPPT 3 _, agDoublingAdv_steady 3 _⟩
  have hNoIdeal := not_adversaryCap_agFeedbackEnv (net := authGMWIdealNetPort 3) (S := S) 3 {0}
    fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, agDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTgt : ¬ agExecCallTgt3.tester 60 0 S {0} (agFeedbackEnv 3) scalingDraw :=
    fun h => hNoIdeal ((tests_authGMWExecCutTarget_iff 3 mhCap agBitsPort S {0}
      (agFeedbackEnv 3)).mp h).2
  exact ⟨hA, ⟨.inl (by decide), .inl (by decide)⟩, ⟨agFeedbackEnv_isPPT 3, trivial⟩, hNoTgt,
    fun h => hNoTgt
      ((authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le 3 1
        mhCap_polyTime agBitsPort hA).carry 60 0 {0} (agFeedbackEnv 3) scalingDraw h)⟩

/-! ### Broken-protocol refutation -/

/-- Broken protocol claiming every queried wire opened to `true`. -/
private def agForge3 : Protocol 3 (AuthGMWInput 3) AuthGMWOutput (ACQ 3) (ACR 3) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl (_, .queryOpen _) => pure (some (.opened true))
      | .inl _ => pure none
      | .inr _ => pure (.inl .ack) }

private theorem eval_agProbeEnv_forge3 (κ : ℕ) (z : List Bool) :
    (exec agForge3 (dummyAdversary 3 _ _) {0} (agProbeEnv 3 1) κ z).eval =
      PMF.pure (xor true (z.headD false)) := by
  let M := corruptRouter ({0} : Finset (Fin 3)) (agForge3 κ {0})
  let u₀ : M.State := ()
  have hs : (M.handle (.inl (1, .queryOpen (κ + z.length)))).run u₀ =
      pure (some (.opened true), u₀) :=
    congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem {0} (agForge3 κ {0})
      (by decide) (.queryOpen (κ + z.length)))) ()
  rw [exec_dummyAdversary]
  change (M.run (agProbeEnv 3 1 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval,
    show M.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
  dsimp only [agProbeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem eval_agProbeEnv_ideal
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (ARQ 3) (ARR 3)) (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 3 mhCap).toProtocol S {0} (agProbeEnv 3 1) κ z).eval =
      PMF.pure (z.headD false) := by
  rw [eval_exec_fAuthGMWWord_eq]
  let M := execMachine (fAuthGMW 3 mhCap).toProtocol S κ {0}
  let s₀ : AuthGMWState 3 := { cap := mhCap κ, canAbort := decide ({0} : Finset (Fin 3)).Nonempty }
  let mk (sA : (S κ {0}).State) : M.State := (sA, s₀)
  have hinit : M.init.eval = (S κ {0}).init.eval.map mk := by
    change ((S κ {0}).init >>= fun sA => pure (sA, s₀)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  have hs (sA) : (M.handle (.inl (1, .queryOpen (κ + z.length)))).run (mk sA) =
      pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem (fAuthGMW 3 mhCap).toProtocol S κ {0}
      (by decide) (.queryOpen (κ + z.length)) (mk sA)).trans ?_
    change (fun p : Option AuthGMWOutput × AuthGMWState 3 => (p.1, (sA, p.2))) <$>
      ProbOracleComp.sample (pure (s₀.onInput 1 (.queryOpen (κ + z.length)))) = _
    rw [show s₀.onInput 1 (.queryOpen (κ + z.length)) = (none, s₀) by
      simp [s₀, AuthGMWState.onInput], ProbOracleComp.sample_pure, map_pure]
    rfl
  change (M.run (agProbeEnv 3 1 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ {0}).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, agProbeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

/-- `agForge3` achieves advantage `1` against every simulator under `agProbeEnv 3 1`, refuting both
asymptotic and concrete execution-capped emulation of `fAuthGMWWord 3 mhCap` at `(3, 1, {0})`. -/
private example :
    let port := authGMWOfDolevStrongBitOTRealNetPort 3
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port
        (authGMWOfDolevStrongBitOTExecCutThresholdSource 3 1 port)
        (authGMWExecCutTarget 3 mhCap port) agForge3 (fAuthGMWWord 3 mhCap).toProtocol ∧
      ¬ Computational.ConcreteEmulates
        (authGMWOfDolevStrongBitOTExecCutThresholdCallSource 3 1 port)
        (authGMWExecCutCallTarget 3 mhCap port) agForge3 (fAuthGMWWord 3 mhCap).toProtocol
        (fun _ q => q) (authGMWOfDolevStrongBitOTErr 3 mhCap) := by
  intro port
  have hD := authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hE : (authGMWOfDolevStrongBitOTExecCutThresholdSource 3 1 port).Tests
      (authGMWPartyPort 3) port (dummyAdversary 3 _ _) {0} (agProbeEnv 3 1) :=
    ⟨isPPT_agProbeEnv 3 1 port, .inl (by decide), hasPolyRequestCost_agProbeEnv 3 1 port⟩
  have hadv (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (ARQ 3) (ARR 3)) (κ : ℕ) : Game.advantage
      (Computational.sampled (exec agForge3 (dummyAdversary 3 _ _) {0} (agProbeEnv 3 1))
        scalingDraw κ)
      (Computational.sampled (exec (fAuthGMWWord 3 mhCap).toProtocol S {0} (agProbeEnv 3 1))
        scalingDraw κ) = 1 := by
    simp only [Computational.sampled, scalingDraw, ProbComp.eval_pure, PMF.pure_bind,
      eval_agProbeEnv_forge3, eval_agProbeEnv_ideal S]
    cases (encUnary κ).headD false <;> simp [Game.advantage, Game.succProbability]
  have hlt3 := (err_60_lt 3 (by decide)).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} (agProbeEnv 3 1) hE scalingDraw isPPTOn_scalingDraw)
      fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 60 4 {0} (agProbeEnv 3 1) scalingDraw ⟨hE, .inl (by decide)⟩
    rw [hadv S 60] at hle
    exact not_lt_of_ge hle hlt3

end CslibFrontierTests.Crypto.UCAuthGMWWordOfDolevStrongBitOT

end
