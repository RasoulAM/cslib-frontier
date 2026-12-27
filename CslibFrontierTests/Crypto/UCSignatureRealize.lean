/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-! # Tests for the realization of the signature functionality

The statements of `UCSignature/Realize.lean` quantify over the tests that the profile `sigSource`
accepts. The test below exhibits an accepted test in which the signature protocol runs: both
parties are honest, the adversary is the dummy adversary, and the environment has the verifier
check a signature and outputs the verdict that the protocol returns. The conditions of an
accepted test hold for every signature scheme. For an unforgeable scheme the test then applies
`sig_dummy_witness`, `sig_witness` and the simulator that `sig_emulatesOn` gives for the dummy
adversary. The environment and the adversary are concrete; the scheme is arbitrary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureRealizeTests

open Turing.MultiTapeTM Cslib.Probability

/-- An accepted test in which the protocol runs, and the witnesses on it. Both parties are honest.
The environment sends `verify [] [] []` to the verifier `1`, has the adversary schedule the
verification (`tickVerify`), polls the verifier (`pollVerify`), and outputs `true` exactly when
the reply is the verdict `true`. Its output is thus the verdict that the protocol returns.

The conditions of an accepted test of `sigSource S` hold for every scheme `S`. The environment is
strict polynomial time: it makes three calls, reads each reply up to the reply bound, and
compares the last one. The replies of the dummy adversary are capped because it only forwards.
The replies of the protocol fit the constant cap `4` (`Computational.ProtocolCap`), whatever its
state: the encoded reply to the input has `0` bits, the one to the scheduling query has `1` bit,
and the one to the poll has `0` bits (no verdict) or `4` bits (a verdict).

For an unforgeable scheme, the execution of the signature protocol is therefore close to the
execution of `fsig` with the simulator `sigSim S` (`sig_dummy_witness`), with that simulator
composed with the dummy adversary (`sig_witness`), and with the simulator that `sig_emulatesOn`
gives for the dummy adversary, which is eligible for the profile of `fsig`. -/
example (S : WordSignatureScheme)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hZ : Z = fun _ _ => do
      let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify [] [] []))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify))
      let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
      return decide (r = some (SigOutput.verified true))) :
    (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort (dummyAdversary 2 _ _) ∅ Z ∧
      (S.EUFCMA →
        Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (sigSim S) ∅ Z) ∧
          Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) ∅ Z) ∧
          ∃ Sim, (sigTarget _ _).Eligible sigRealNetPort Sim ∧
            Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
              (exec fsig.toProtocol Sim ∅ Z)) := by
  have htest : (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ Z := by
    subst hZ
    refine ⟨?_, ?_, ?_⟩
    · -- The environment is strict polynomial time: three lowered calls and one comparison.
      let get (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) (e : EnvParam) :=
        ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound
          (ProbOracleComp.query q)
      have hget (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) :
          IsOraclePPTOn (Operation := (WordInterface.exec sigPartyPort sigRealNetPort).Channel)
            encEnvParam ((WordInterface.exec sigPartyPort sigRealNetPort).reply q) (get q) :=
        IsOraclePPTOn.iff_encoded.mpr <|
          (WordInterface.exec sigPartyPort sigRealNetPort).isOraclePPTOn_lowerWith_query
            (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
            (by fun_prop)
      have hthen (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          {rest : EnvParam →
            FunctionOracleComp (WordInterface.exec sigPartyPort sigRealNetPort).Channel Bool}
          (hrest : IsOraclePPTOn encEnvParam encBool rest) :
          IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
        (hget q).bind_with (second := fun e _ => rest e)
          (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
      have hpoll := (hget (Sum.inl (1, SigInput.pollVerify))).map
        (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
          sigPartyPort.reply encBool from
          ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
      refine (hthen (Sum.inl (1, SigInput.verify [] [] []))
        (hthen (Sum.inr (Sum.inr SigNetQ.tickVerify)) hpoll)).congr
          fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
      simp [get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
    · -- The replies of the dummy adversary to the environment are capped.
      apply Computational.ReplyCap.of_global
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
        (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
    · -- The replies of the routed protocol to the environment fit the cap `4`.
      dsimp only [Computational.ProtocolCap]
      rw [absorbAdversary_dummy]
      refine ⟨fun _ => 4, ComputableInPolyTime.const 4, fun e State oracle sO s0 _ => ?_⟩
      -- An activation that returns `r` without sampling replies with the encoding of `r`.
      have hdet (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          (s : (corruptRouter ∅ (sigProtocol S e.secParam ∅)).State) (t : State)
          (h : ∃ r s', ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s =
              pure (r, s') ∧
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ 4) :
          ∀ x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
              e.replyBound (((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s))
              t).support,
            let (reply, _) := x.1
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q reply).length ≤ 4 := by
        obtain ⟨r, s', hrun, hlen⟩ := h
        intro x hx
        have hpure : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
            e.replyBound (pure (r, s'))) t = PMF.pure ((r, s'), t) :=
          ProbOracleComp.runWith_pure _ _ _
        rw [hrun, hpure] at hx
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
        exact hlen
      refine RepliesFitOn.query (hdet _ _ _ ?_) fun x _ =>
        RepliesFitOn.query (hdet _ _ _ ?_) fun y _ =>
          RepliesFitOn.query (hdet _ _ _ ?_) fun _ _ => .pure _ _ _
      · -- The input `verify [] [] []` to the honest verifier is stored; the reply is `none`.
        obtain ⟨_, ⟨_, _⟩, _⟩ := s0
        exact ⟨none, _, by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
          (Nat.zero_le 4 : 0 ≤ 4)⟩
      · -- The scheduling query runs the verification, if one is requested; the reply is `()`.
        obtain ⟨⟨_, ⟨_, _, _, pv, _⟩, _⟩, _⟩ := x
        rcases pv with _ | ⟨_, _, _⟩ <;> exact ⟨Sum.inr (), _, rfl, (by decide : 1 ≤ 4)⟩
      · -- The poll returns the stored verdict, if there is one.
        obtain ⟨⟨_, ⟨_, _, _, _, vo⟩, ⟨_, _⟩, _⟩, _⟩ := y
        rcases vo with _ | b
        · exact ⟨none, _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.zero_le 4 : 0 ≤ 4)⟩
        · exact ⟨some (.verified b), _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.le_refl 4 : 4 ≤ 4)⟩
  refine ⟨htest, fun hS => ⟨(sig_dummy_witness S hS).close ∅ Z htest,
    (sig_witness S hS sigRealNetPort _
      ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩).close ∅ Z htest, ?_⟩⟩
  obtain ⟨Sim, w⟩ := sig_emulatesOn S hS sigRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩
  exact ⟨Sim, w.eligible, w.close ∅ Z htest⟩

/-! ### `Profile.execCut` target hardening and separation tests (`#10521`) -/

/-- Scaling auxiliary-input sampler emitting `1^κ` for `sigExecCutSource` tests. -/
def sigExecCutDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem sigExecCutDraw_isPPT : IsPPTOn encUnary encBits sigExecCutDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

/-- Input-reading interactive test environment for `sigExecCutSource`: reads `(κ, z)`, submits a
verification request `SigInput.verify (List.replicate κ false) z []` to party `1`, schedules
verification via `tickVerify`, polls the verifier, and outputs whether the verdict is `true`. -/
def sigExecCutEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify (List.replicate κ false) z []))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify))
    let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
    return decide (r = some (SigOutput.verified true))

private theorem sigExecCutEnv_isPPT : sigExecCutEnv.IsPPT sigPartyPort sigRealNetPort := by
  let iE := WordInterface.exec sigPartyPort sigRealNetPort
  have hver : ComputableInPolyTime
      (fun e : EnvParam =>
        ((1 : Fin 2), SigInput.verify (List.replicate e.secParam false) e.aux []))
      encEnvParam sigPartyPort.query := by
    change ComputableInPolyTime _ encEnvParam (encProd (encFinEnum (Fin 2)) encSigInput)
    realize_ppt
  have hq1 : IsOraclePPTOn (Operation := iE.Channel) encEnvParam sigPartyPort.reply
      (fun e : EnvParam => ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query
          (Sum.inl (1, SigInput.verify (List.replicate e.secParam false) e.aux [])))) :=
    IsOraclePPTOn.iff_encoded.mpr <|
      iE.isOraclePPTOn_lowerWith_query
        (query := fun e : EnvParam =>
          Sum.inl (1, SigInput.verify (List.replicate e.secParam false) e.aux []))
        (limit := EnvParam.replyBound) (.const (Sum.inl ())) hver.encoding_comp (by fun_prop)
  have hget (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) :
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam (iE.reply q)
        (fun e => ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query q)) :=
    IsOraclePPTOn.iff_encoded.mpr <|
      iE.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
        (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
  have hq2 := hget (Sum.inr (Sum.inr SigNetQ.tickVerify))
  have hpoll := (hget (Sum.inl (1, SigInput.pollVerify))).map
    (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
      sigPartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
  have hpoll' : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify)) >>= fun r =>
            pure (decide (r = some (SigOutput.verified true))))) :=
    hpoll.congr fun e _ o s => congrArg (fun p => ProbOracleComp.runWith o p s) (by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_pure_bind])
  have h23 : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify)) >>= fun _ =>
            ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify)) >>= fun r =>
              pure (decide (r = some (SigOutput.verified true))))) :=
    (hq2.bind_with (second := fun e _ =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify)) >>= fun r =>
            pure (decide (r = some (SigOutput.verified true)))))
        (hpoll'.preprocess (ComputableInPolyTime.fst encEnvParam _))).congr
      fun e _ o s => congrArg (fun p => ProbOracleComp.runWith o p s) (by
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query])
  refine (hq1.bind_with (second := fun e _ =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify)) >>= fun _ =>
          ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify)) >>= fun r =>
            pure (decide (r = some (SigOutput.verified true)))))
    (h23.preprocess (ComputableInPolyTime.fst encEnvParam _))).congr
    fun e _ o s => congrArg (fun p => ProbOracleComp.runWith o p s) ?_
  simp only [sigExecCutEnv, iE, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query]

private theorem length_verify_query_cpt :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (sigPartyPort.query (1, SigInput.verify (List.replicate p.1 false) p.2 [])).length)
      (encProd encUnary encBits) encUnary := by
  have hver : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((1 : Fin 2), SigInput.verify (List.replicate p.1 false) p.2 []))
      (encProd encUnary encBits) (encProd (encFinEnum (Fin 2)) encSigInput) := by
    realize_ppt
  exact ComputableInPolyTime.length_bits.comp hver.encoding_comp

private theorem sigExecCutEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (sigExecCutEnv κ z)
        (B (κ, z)) := by
  let c1 := (sigRealNetPort.query (.inr SigNetQ.tickVerify)).length + 1
  let c2 := (sigPartyPort.query (1, SigInput.pollVerify)).length + 1
  let B (p : ℕ × List Bool) : ℕ :=
    (sigPartyPort.query (1, SigInput.verify (List.replicate p.1 false) p.2 [])).length + 1 +
      c1 + c2
  have hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary := by
    have _ := length_verify_query_cpt
    realize_ppt [B]
  refine ⟨B, hB, fun κ z => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change (sigPartyPort.query
      (1, SigInput.verify (List.replicate κ false) z [])).length + 1 ≤ B (κ, z)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change c1 ≤ B (κ, z) -
      ((sigPartyPort.query (1, SigInput.verify (List.replicate κ false) z [])).length + 1)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  change c2 ≤ B (κ, z) -
    ((sigPartyPort.query (1, SigInput.verify (List.replicate κ false) z [])).length + 1) - c1
  dsimp only [B]
  omega

/-- Input-reading ideal-network companion test environment for instantiating
`execCap_fsig_of_cost`: reads `(κ, z)`, submits `SigInput.verify (List.replicate κ false) z []`
to party `1`, delivers the verification verdict on the ideal backdoor port, polls the verifier, and
outputs whether the returned verdict is `true`. -/
def sigExecCutIdealEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify (List.replicate κ false) z []))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))
    let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
    return decide (r = some (SigOutput.verified true))

private theorem sigExecCutIdealEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigIdealNetPort).requestCost
        (sigExecCutIdealEnv κ z) (B (κ, z)) := by
  let c1 := (sigIdealNetPort.query (.inr (.deliverVerify true))).length + 1
  let c2 := (sigPartyPort.query (1, SigInput.pollVerify)).length + 1
  let B (p : ℕ × List Bool) : ℕ :=
    (sigPartyPort.query (1, SigInput.verify (List.replicate p.1 false) p.2 [])).length + 1 +
      c1 + c2
  have hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary := by
    have _ := length_verify_query_cpt
    realize_ppt [B]
  refine ⟨B, hB, fun κ z => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change (sigPartyPort.query
      (1, SigInput.verify (List.replicate κ false) z [])).length + 1 ≤ B (κ, z)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change c1 ≤ B (κ, z) -
      ((sigPartyPort.query (1, SigInput.verify (List.replicate κ false) z [])).length + 1)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  change c2 ≤ B (κ, z) -
    ((sigPartyPort.query (1, SigInput.verify (List.replicate κ false) z [])).length + 1) - c1
  dsimp only [B]
  omega

private theorem length_verify_query_ge (κ : ℕ) (z : List Bool) :
    κ + z.length ≤
      (sigPartyPort.query (1, SigInput.verify (List.replicate κ false) z [])).length := by
  change κ + z.length ≤ (encProd (encFinEnum (Fin 2)) encSigInput
    (1, SigInput.verify (List.replicate κ false) z [])).length
  have hk := (List.length_replicate (n := κ) (a := false)).symm
  have h1 : κ ≤ (encBits (List.replicate κ false)).length := by
    rw [encBits_apply]
    omega
  have h2 : z.length ≤ (encBits z).length := by
    rw [encBits_apply]
  have h3 : (encBits (List.replicate κ false)).length + (encBits z).length ≤
      (encSigInput (SigInput.verify (List.replicate κ false) z [])).length := by
    change _ ≤ (true :: true :: true :: true :: false ::
      encProd encBits (encProd encBits encBits) (List.replicate κ false, z, [])).length
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
      length_encProd, length_encProd]
    dsimp only
    omega
  rw [length_encProd]
  dsimp only
  omega

/-- Positive non-vacuity (`#10521`): `sigExecCutSource` is inhabited for arbitrary static
corruption sets (including honest `C = ∅` and corrupted signer `C = {0}`) by `dummyAdversary` and
the genuinely `(κ, z)`-dependent environment `sigExecCutEnv` (alongside scaling sampler
`sigExecCutDraw` and non-constant scaling budgets, witnessing no constant request-cost bound exists
for either `sigExecCutEnv` or `sigExecCutIdealEnv`), instantiating every `ExecCap` theorem
(`execCap_fsig_of_cost`, `execCap_fsig_sigSim_of_cost`, `execCap_fsig_compSim_sigSim_of_cost`,
`execCap_sigProtocol_of_cost`), the `Profile.execCut` witnesses, closed `IsPPT` output laws, and
`Negligible` distinguishing advantage against `sigExecCutDraw`. -/
theorem sigExecCut_positive_nonvacuity (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)
    let D_ideal := dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)
    IsPPTOn encUnary encBits sigExecCutDraw ∧
    (¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (sigExecCutEnv κ z) B0) ∧
    (¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec sigPartyPort sigIdealNetPort).requestCost
      (sigExecCutIdealEnv κ z) B0) ∧
    (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort D ∧
    (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort D C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigIdealNetPort
      fsig.toProtocol D_ideal C sigExecCutIdealEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort
      fsig.toProtocol (sigSim S) C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort
      fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigTickPort sigRealNetPort
      (sigProtocol S) D C sigExecCutEnv ∧
    IsPPT encBool (fun κ z => exec fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (sigProtocol S) D C sigExecCutEnv κ z) ∧
    (S.EUFCMA →
      Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
          (exec fsig.toProtocol (sigSim S) C sigExecCutEnv) ∧
        Negligible (fun κ => Game.advantage
          (Computational.sampled (exec (sigProtocol S) D C sigExecCutEnv) sigExecCutDraw κ)
          (Computational.sampled (exec fsig.toProtocol (sigSim S) C sigExecCutEnv)
            sigExecCutDraw κ)) ∧
        Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
          (exec fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv) ∧
        Negligible (fun κ => Game.advantage
          (Computational.sampled (exec (sigProtocol S) D C sigExecCutEnv) sigExecCutDraw κ)
          (Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv)
            sigExecCutDraw κ)) ∧
        ∃ Sim, (sigExecCutTarget sigRealNetPort).Eligible sigRealNetPort Sim ∧
          (sigExecCutTarget sigRealNetPort).Tests sigPartyPort sigRealNetPort Sim C sigExecCutEnv ∧
          Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
            (exec fsig.toProtocol Sim C sigExecCutEnv) ∧
          Negligible (fun κ => Game.advantage
            (Computational.sampled (exec (sigProtocol S) D C sigExecCutEnv) sigExecCutDraw κ)
            (Computational.sampled (exec fsig.toProtocol Sim C sigExecCutEnv)
              sigExecCutDraw κ)) ∧
          IsPPT encBool (fun κ z => exec fsig.toProtocol Sim C sigExecCutEnv κ z)) := by
  intro D D_ideal
  have hnoConstReal : ¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (sigExecCutEnv κ z) B0 := by
    rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have hlen := length_verify_query_ge (B0 + 1) []
    change (sigPartyPort.query
      (1, SigInput.verify (List.replicate (B0 + 1) false) [] [])).length + 1 ≤ B0 at hle
    omega
  have hnoConstIdeal : ¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec sigPartyPort sigIdealNetPort).requestCost
      (sigExecCutIdealEnv κ z) B0 := by
    rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have hlen := length_verify_query_ge (B0 + 1) []
    change (sigPartyPort.query
      (1, SigInput.verify (List.replicate (B0 + 1) false) [] [])).length + 1 ≤ B0 at hle
    omega
  have hD : (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort D :=
    sigExecCutSource_eligible_dummy
  have htest : (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort D C
      sigExecCutEnv := ⟨sigExecCutEnv_isPPT, sigExecCutEnv_cost⟩
  refine ⟨sigExecCutDraw_isPPT, hnoConstReal, hnoConstIdeal, hD, htest,
    execCap_fsig_of_cost (Adversary.isPPT_dummyAdversary 2 sigIdealNetPort)
      (adversaryRequestCostBounded_dummyAdversary 2 sigIdealNetPort)
      C sigExecCutIdealEnv sigExecCutIdealEnv_cost,
    execCap_fsig_sigSim_of_cost S C sigExecCutEnv sigExecCutEnv_cost,
    execCap_fsig_compSim_sigSim_of_cost S hD.1 hD.2 C sigExecCutEnv sigExecCutEnv_cost,
    execCap_sigProtocol_of_cost S hD.1 hD.2 C sigExecCutEnv sigExecCutEnv_cost,
    isPPT_ideal_exec_sig_execCut S sigRealNetPort hD C htest,
    isPPT_real_exec_sig_execCut S sigRealNetPort hD C htest, fun hS => ?_⟩
  obtain ⟨Sim, w⟩ := sig_emulatesOn_execCut S hS sigRealNetPort D hD
  have hcd := (sig_execCut_dummy_witness S hS).close C sigExecCutEnv htest
  have hcw := (sig_execCut_witness S hS sigRealNetPort hD).close C sigExecCutEnv htest
  have hcs := w.close C sigExecCutEnv htest
  exact ⟨hcd, hcd sigExecCutDraw sigExecCutDraw_isPPT,
    hcw, hcw sigExecCutDraw sigExecCutDraw_isPPT,
    Sim, w.eligible, w.carry C sigExecCutEnv htest, hcs,
    hcs sigExecCutDraw sigExecCutDraw_isPPT,
    w.isPPT_ideal_exec rfl
      (fun h => ((Computational.Profile.tests_execCut_iff sigPartyPort sigBackPort sigRealNetPort
        fsig.toProtocol Sim C sigExecCutEnv).mp h).2)
      (WordPort.computable_partyIndex sigIOPort) fsig_isPPT.toProtocol htest⟩

-- Negative separation (#10521): `sigExecCutTarget` strictly strengthens `sigTarget`.
private def sigBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless adversary issuing zero network queries and echoing every control word `w` as
`w ++ w`. -/
private def sigDoublingAdv :
    ExecAdversary 2 SigInput SigOutput SigNetQ Unit (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem sigDoublingAdv_isPPT : sigDoublingAdv.IsPPT sigRealNetPort sigBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx; exact le_rfl }⟩

private theorem sigDoublingAdv_cost :
    AdversaryRequestCostBounded sigRealNetPort sigBitsPort sigDoublingAdv :=
  ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds. -/
private def sigFeedbackEnv :
    Environment 2 SigInput SigOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem sigFeedbackEnv_isPPT : sigFeedbackEnv.IsPPT sigPartyPort sigBitsPort := by
  let iE := WordInterface.exec sigPartyPort sigBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [sigFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem sig_two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 SigInput SigOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 SigInput SigOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec sigPartyPort sigBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 SigInput SigOutput (List Bool) (List Bool)) (.inr u)) w >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 SigInput SigOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']; exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem sig_not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap sigPartyPort net sigBitsPort S C sigFeedbackEnv := by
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
  have h := sig_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Negative separation (#10521): `sigDoublingAdv` is eligible for `sigExecCutSource sigBitsPort`
-- and `sigTarget` accepts `(compSim (sigSim S) sigDoublingAdv, C, sigFeedbackEnv)`, whereas
-- `sigExecCutTarget sigBitsPort` rejects it (`¬ AdversaryCap`), hence `sigExecCutSource` rejects
-- `sigFeedbackEnv`. Also confirms that `fsig.toProtocol` is not globally `Machine.IsReplyBounded`
-- and that `sigSim S` is not globally `AdversaryRequestCostBounded` (motivating the reachable
-- invariant in `execCap_fsig_sigSim_of_cost`).
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let Sim := compSim (sigSim S) sigDoublingAdv
    (sigExecCutSource sigBitsPort).Eligible sigBitsPort sigDoublingAdv ∧
    (sigTarget (List Bool) (List Bool)).Tests sigPartyPort sigBitsPort Sim C sigFeedbackEnv ∧
    ¬ (sigExecCutTarget sigBitsPort).Tests sigPartyPort sigBitsPort Sim C sigFeedbackEnv ∧
    ¬ (sigExecCutSource sigBitsPort).Tests sigPartyPort sigBitsPort sigDoublingAdv C
        sigFeedbackEnv ∧
    ¬ Machine.IsReplyBounded fsig.toProtocol WordInterface.empty
        (WordInterface.protocol sigPartyPort sigBackPort) ∧
    ¬ AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S) := by
  intro Sim
  have hA : (sigExecCutSource sigBitsPort).Eligible sigBitsPort sigDoublingAdv :=
    ⟨sigDoublingAdv_isPPT, sigDoublingAdv_cost⟩
  have hrej : ¬ (sigExecCutTarget sigBitsPort).Tests sigPartyPort sigBitsPort Sim C
      sigFeedbackEnv := fun h =>
    sig_not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [Sim, compSim, Machine.comp, sigDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]; rfl⟩)
      ((Computational.Profile.tests_execCut_iff sigPartyPort sigBackPort sigBitsPort
        fsig.toProtocol Sim C sigFeedbackEnv).mp h).2.1
  have hnoRB : ¬ Machine.IsReplyBounded fsig.toProtocol WordInterface.empty
      (WordInterface.protocol sigPartyPort sigBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let pk : List Bool := List.replicate (bound p + 1) false
    let st : SigState := { signerCorrupt := false, vk := some pk }
    let res : protocolSpec 2 SigInput SigOutput SigBackQ SigBackR (.inl (0, .pollKey)) ×
        (fsig.toProtocol 0 ∅).State := (some (.key pk), st)
    have hmem : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (((fsig.toProtocol 0 ∅).handle (.inl (0, .pollKey))).run st)) := by
      have hrun : ((fsig.toProtocol 0 ∅).handle (.inl (0, .pollKey))).run st = pure res := rfl
      rw [hrun, ProbOracleComp.lowerWith_pure]; simp [OracleComp.support]
    have hle := hbound p (.inl (0, .pollKey)) st res hmem
    change (sigPartyPort.reply (some (.key pk))).length ≤ bound p at hle
    have hlen : (sigPartyPort.reply (some (.key pk))).length = pk.length + 2 := rfl
    have hpk : pk.length = bound p + 1 := List.length_replicate
    omega
  have hnoCost : ¬ AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let qW : List Bool := sigRealNetPort.query (.inr .tickKeyGen)
    let pk : List Bool := List.replicate (bound p qW + 1) false
    have hc := hbound p qW (pk, [])
    rw [sigRealNetPort.queryDecoder.decode_enc] at hc
    simp only [sigSim, queryNet, StateT.run] at hc
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    have hlen : (WordInterface.net sigIdealNetPort).requestCost
        (.inr (.inr (.deliverKeyGen pk))) = pk.length + 4 := rfl
    have hpk : pk.length = bound p qW + 1 := List.length_replicate
    omega
  exact ⟨hA, ⟨sigFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ⟨h.1, execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C sigFeedbackEnv h.2⟩,
    hnoRB, hnoCost⟩

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests
