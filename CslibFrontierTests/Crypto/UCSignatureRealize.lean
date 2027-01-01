/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrongExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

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
private def sigDoublingAdv {n : ℕ} {NQ NR : Type} :
    Adversary n (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem sigDoublingAdv_isPPT {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    (sigDoublingAdv (n := n) (NQ := NQ) (NR := NR)).IsPPT net sigBitsPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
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

private theorem sigDoublingAdv_cost {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    AdversaryRequestCostBounded net sigBitsPort (sigDoublingAdv (n := n)) :=
  ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds. -/
private def sigFeedbackEnv {n : ℕ} {In Out : Type} :
    Environment n In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem sigFeedbackEnv_isPPT {n : ℕ} {In Out : Type}
    {party : WordPort (Fin n × In) (Option Out)} :
    (sigFeedbackEnv (n := n) (In := In) (Out := Out)).IsPPT party sigBitsPort := by
  let iE := WordInterface.exec party sigBitsPort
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

private theorem sig_two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {party : WordPort (Fin n × In) (Option Out)} {iI : WordInterface I}
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party sigBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n In Out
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

private theorem sig_not_adversaryCap_feedbackEnv {n : ℕ} {In Out NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (C : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net sigBitsPort S C sigFeedbackEnv := by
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

/-! ### Dolev–Strong broadcast from EUF-CMA signatures (`#1212`) -/

open DolevStrong

/-- Typed interface of an environment for `dsWordProtocolOfEUFCMA` with the dummy adversary. -/
abbrev dsSigExecSpec (n : ℕ) :=
  execSpec n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
    (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
    (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))

/-- Word interface of an environment for `dsWordProtocolOfEUFCMA` with the dummy adversary. -/
abbrev dsSigIface (n : ℕ) [NeZero n] :=
  WordInterface.exec (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)

/-- Run a fixed list of network activations and ignore the replies. -/
def dsSigRunActs {n : ℕ} : List (DSSigFullNetQ n) → ProbOracleComp (dsSigExecSpec n) Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← ProbOracleComp.query (.inr (.inr a))
    dsSigRunActs rest

/-- Environment that submits the message `0^κ ++ z` to `sender`, runs the network activations
`acts`, and outputs whether party `target` delivers this message. -/
def dsSigEnv (n : ℕ) (sender target : Fin n) (acts : List (DSSigFullNetQ n)) :
    Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (.inl (sender, .broadcast (List.replicate κ false ++ z)))
    dsSigRunActs acts
    let out ← ProbOracleComp.query (spec := dsSigExecSpec n) (.inl (target, .poll))
    pure (decide (out = some (.delivered (some (List.replicate κ false ++ z)))))

/-- Complete schedule for three parties and threshold `2`: in each of the rounds `0`, `1`, `2` all
parties act and the network advances, and in round `3` all parties decide. -/
def dsSigActs : List (DSSigFullNetQ 3) :=
  let round : List (DSSigFullNetQ 3) :=
    [.inl (.stepParty 0), .inl (.stepParty 1), .inl (.stepParty 2)]
  let advance : DSSigFullNetQ 3 := .inr (.inr (.inr (.inr .advanceRound)))
  round ++ [advance] ++ round ++ [advance] ++ round ++ [advance] ++ round

private theorem computable_dsSig_broadcast (n : ℕ) [NeZero n] (sender : Fin n) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
        (broadcastPartyPort n .bits).query (sender, .broadcast (List.replicate p.1 false ++ p.2)))
      (encProd encUnary encBits) encBits :=
  (show ComputableInPolyTime (fun p : ℕ × List Bool =>
      (sender, some (List.replicate p.1 false ++ p.2)))
    (encProd encUnary encBits) (encProd (encFinEnum (Fin n)) (encSilentOption encBits)) by
      realize_ppt).encoding_comp

private theorem dsSigEnv_isPPT (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) :
    (dsSigEnv n sender target acts).IsPPT (broadcastPartyPort n .bits) (dsSigRoutedNetPort n) := by
  let party := broadcastPartyPort n .bits
  let msg (e : EnvParam) := List.replicate e.secParam false ++ e.aux
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hacts : ∀ l : List (DSSigFullNetQ n), IsOraclePPTOn encEnvParam encUnit fun e =>
      ProbOracleComp.lowerWith (dsSigIface n) e.replyBound (dsSigRunActs l) := by
    intro l
    induction l with
    | nil => exact (dsSigIface n).isOraclePPTOn_lowerWith_pure (.const ())
    | cons a rest ih =>
      exact (dsSigIface n).isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.inr a))
        (.const _) (.const _) hlim ih
  have hexp : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      party.reply (some (.delivered (some (msg p.1))))) (encProd encEnvParam encBits) encBits :=
    (show ComputableInPolyTime (fun p : EnvParam × List Bool => some (some (msg p.1)))
      (encProd encEnvParam encBits) (encSilentOption (encSilentOption encBits)) by
        realize_ppt [msg]).encoding_comp
  have hpoll : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (dsSigIface n) e.replyBound
        (ProbOracleComp.query (spec := dsSigExecSpec n) (.inl (target, .poll)) >>= fun out =>
          pure (decide (party.reply out = party.reply (some (.delivered (some (msg e))))))) :=
    (dsSigIface n).isOraclePPTOn_lowerWith_queryBind (q := fun _ => Sum.inl (target, .poll))
      (k := fun e w => pure (decide (w = party.reply (some (.delivered (some (msg e)))))))
      (.const _) (.const _) hlim ((dsSigIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  have hpoll' : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (dsSigIface n) e.replyBound
        (ProbOracleComp.query (spec := dsSigExecSpec n) (.inl (target, .poll)) >>= fun out =>
          pure (decide (out = some (.delivered (some (msg e)))))) :=
    hpoll.congr fun e _ o s => congrArg (fun m => ProbOracleComp.runWith o m s) <|
      congrArg (ProbOracleComp.lowerWith (dsSigIface n) e.replyBound) <| bind_congr fun out =>
        congrArg pure (decide_eq_decide.mpr party.reply.injective.eq_iff)
  exact (dsSigIface n).isOraclePPTOn_lowerWith_queryIgnore
    (fun e => .inl (sender, .broadcast (msg e))) (.const (Sum.inl () : (dsSigIface n).Channel))
    ((computable_dsSig_broadcast n sender).comp
      (g := fun e : EnvParam => (e.secParam, e.aux)) (by realize_ppt)) hlim <|
    (dsSigIface n).isOraclePPTOn_lowerWith_bind
      (k := fun e _ => ProbOracleComp.query (spec := dsSigExecSpec n) (.inl (target, .poll)) >>=
        fun out => pure (decide (out = some (.delivered (some (msg e))))))
      (hacts acts) (hpoll'.preprocess (ComputableInPolyTime.fst encEnvParam encUnit))

private theorem dsSigEnv_cost (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) :
    HasPolyRequestCost (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      (dsSigEnv n sender target acts) := by
  let party := broadcastPartyPort n .bits
  have hacts : ∃ B, OracleComp.IsCostBounded (dsSigIface n).requestCost (dsSigRunActs acts) B := by
    induction acts with
    | nil => exact ⟨0, .pure () 0⟩
    | cons a rest ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨_, (OracleComp.IsCostBounded.query (cost := (dsSigIface n).requestCost)
        (Sum.inr (.inr (.inr a)))).bind fun _ => hB⟩
  obtain ⟨B, hB⟩ := hacts
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (party.query (sender, .broadcast (List.replicate p.1 false ++ p.2))).length)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (computable_dsSig_broadcast n sender)
  refine ⟨fun p =>
    ((party.query (sender, .broadcast (List.replicate p.1 false ++ p.2))).length + 1) +
      (B + ((party.query (target, .poll)).length + 1 + 0)), by realize_ppt, fun κ z => ?_⟩
  exact (OracleComp.IsCostBounded.query (cost := (dsSigIface n).requestCost)
    (Sum.inr (.inl (sender, .broadcast (List.replicate κ false ++ z))))).bind fun _ =>
      hB.bind fun _ => (OracleComp.IsCostBounded.query (cost := (dsSigIface n).requestCost)
        (Sum.inr (.inl (target, .poll)))).bind fun _ => .pure _ 0

/-- The request cost of `dsSigEnv` grows with the security parameter. -/
private theorem dsSigEnv_cost_unbounded (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) (B : ℕ) :
    ¬ OracleComp.IsCostBounded (dsSigIface n).requestCost
      (dsSigEnv n sender target acts B []) B := fun h => by
  obtain ⟨hle, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  have hlen : B ≤ ((broadcastPartyPort n .bits).query
      (sender, .broadcast (List.replicate B false ++ []))).length := by
    change B ≤ (encProd (encFinEnum (Fin n)) (encSilentOption encBits)
      (sender, some (List.replicate B false ++ []))).length
    enc_len
  change ((broadcastPartyPort n .bits).query _).length + 1 ≤ B at hle
  omega

/-- Non-vacuity of the Dolev–Strong theorems over EUF-CMA signatures, for an arbitrary signature
scheme `S` and three parties. The environment broadcasts a message whose length grows with `κ` and
runs the complete schedule `dsSigActs`; its request cost has no constant bound. The real-side
`ExecCap` and the closed strict-PPT law of the real execution hold for every corruption set. Under
`S.EUFCMA`, the real and ideal executions are close for every corruption set at threshold
`2 = 3 - 1`, with negligible advantage on the growing auxiliary input `1^κ`, and for corruption sets
of at most one party at threshold `1`. -/
theorem dsWordOfEUFCMA_nonvacuity (S : WordSignatureScheme) (C : Finset (Fin 3)) :
    let D := dummyAdversary 3 (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSSigFullNetQ 3))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR 3))
    let Z := dsSigEnv 3 0 2 dsSigActs
    let real (t : ℕ) := exec (dsWordProtocolOfEUFCMA S 3 0 t) D C Z
    let ideal (t : ℕ) := exec (fbc 3 0 (List Bool)).toProtocol
      (compSim (dsWordSimOfEUFCMA S 3 0 t) D) C Z
    (¬ ∃ B, ∀ κ z, OracleComp.IsCostBounded (dsSigIface 3).requestCost (Z κ z) B) ∧
      Computational.ExecCap (broadcastPartyPort 3 .bits) (dsSigFullNetPort 3)
        (dsSigRoutedNetPort 3) (dsWordProtocolOfEUFCMA S 3 0 2) D C Z ∧
      IsPPT encBool (real 2) ∧
      (S.EUFCMA → Computational.Close (real 2) (ideal 2) ∧
        Negligible (fun κ => Game.advantage (Computational.sampled (real 2) sigExecCutDraw κ)
          (Computational.sampled (ideal 2) sigExecCutDraw κ)) ∧
        (C.card ≤ 1 → Computational.Close (real 1) (ideal 1))) := by
  intro D Z real ideal
  have hD := Adversary.isPPT_dummyAdversary 3 (dsSigRoutedNetPort 3)
  have hDc := adversaryRequestCostBounded_dummyAdversary 3 (dsSigRoutedNetPort 3)
  have hZ := dsSigEnv_isPPT 3 0 2 dsSigActs
  have hZc := dsSigEnv_cost 3 0 2 dsSigActs
  refine ⟨fun ⟨B, hB⟩ => dsSigEnv_cost_unbounded 3 0 2 dsSigActs B (hB B []),
    execCap_dsWordProtocolOfEUFCMA_of_cost S 0 2 hD hDc C hZc,
    isPPT_real_exec_dsWordOfEUFCMA S 0 2 hD hDc C hZ hZc, fun hS => ?_⟩
  have hclose := dsWordOfEUFCMA_close S hS 0 hD hDc C hZ hZc
  exact ⟨hclose, hclose sigExecCutDraw sigExecCutDraw_isPPT, fun hC =>
    dsWordOfEUFCMA_close_of_card_le S hS 0 1 hD hDc C (.inl hC) hZ hZc⟩

-- Concrete bounds without efficiency or security hypotheses: loss `2` for one corrupted party out
-- of three at threshold `1`, and advantage zero for every scheme when all parties are corrupted.
-- `dsHybrid` alone is strict PPT, including the boundary case `n = 1`, `t = 0`.
example (S : WordSignatureScheme) (acts : List (DSSigFullNetQ 3)) (draw : Computational.Sampler)
    (κ : ℕ) :
    let D := dummyAdversary 3 (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSSigFullNetQ 3))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR 3))
    let Z := dsSigEnv 3 0 2 acts
    let adv (t : ℕ) (C : Finset (Fin 3)) := Game.advantage
      (Computational.sampled (exec (dsWordProtocolOfEUFCMA S 3 0 t) D C Z) draw κ)
      (Computational.sampled (exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S 3 0 t) D) C Z) draw κ)
    adv 1 {1} ≤ 2 * Game.succProbability (S.eufCmaGame (syncSigForger S 3 0 2 {1}
        (absorbHybrid {1} (dsHybrid 3 0 1 (List Bool)) (absorbAdversary {1} D Z)) draw) κ).eval ∧
      adv 2 Finset.univ = 0 ∧
      (dsHybrid 1 0 0 (List Bool)).IsPPT (broadcastPartyPort 1 .bits) (dsNetPort 1)
        (syncSigPartyPort 1) := by
  intro D Z adv
  refine ⟨?_, ?_, dsHybrid_isPPT 1 0 0⟩
  · simpa using advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le S 0 1 D {1} (.inl (by simp)) Z
      draw κ
  · exact nonpos_iff_eq_zero.mp
      ((advantage_dsWordProtocolOfEUFCMA_le_eufCma S 0 D Finset.univ Z draw κ).trans (by simp))

private theorem dsSig_cost_of_query_bind {q : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2}
    {cont : execSpec 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool)) (SyncSigRealQ 2)
      (SyncSigRealR 2) q → ProbOracleComp (execSpec 2 (SyncSigIn 2 (List Bool))
        (SyncSigOut 2 (List Bool)) (SyncSigRealQ 2) (SyncSigRealR 2)) Bool} {b : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).requestCost
      (ProbOracleComp.query q >>= cont) b) :
    ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).request q).length + 1 ≤ b ∧
      ∀ a, ∃ b' ≤ b, OracleComp.IsCostBounded
        (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).requestCost (cont a) b' :=
  have h := OracleComp.IsCostBounded.liftBind_iff.mp h
  ⟨h.1, fun a => ⟨_, Nat.sub_le _ _, h.2 a⟩⟩

-- Negative separation (#1212): the absorbed environment that `syncSig_close` sees does not satisfy
-- `HasPolyRequestCost`, even when the outer environment only steps party `1` twice. In round `1`
-- the party forwards a received message of any length. This is why `replyCaps_compose_dsHybrid`
-- counts active round steps instead of applying `HasPolyRequestCost` to the absorbed environment.
example : ¬ HasPolyRequestCost (syncSigPartyPort 2) (syncSigRealNetPort 2)
    (absorbHybrid ∅ (dsHybrid 2 0 1 (List Bool)) fun _ _ => do
      let _ ← ProbOracleComp.query (spec := dsSigExecSpec 2) (.inr (.inr (.inl (.stepParty 1))))
      let _ ← ProbOracleComp.query (spec := dsSigExecSpec 2) (.inr (.inr (.inl (.stepParty 1))))
      pure true) := by
  rintro ⟨B, -, hB⟩
  let m := List.replicate (B (0, [])) false
  obtain ⟨-, h⟩ := dsSig_cost_of_query_bind (q := .inl (1, .readInbox)) (hB 0 [])
  obtain ⟨b₁, hb₁, h⟩ := h (some (.inbox 0 ∅))
  obtain ⟨-, h⟩ := dsSig_cost_of_query_bind (q := .inl (1, .sendRound 0 ∅)) h
  obtain ⟨b₂, hb₂, h⟩ := h none
  obtain ⟨-, h⟩ := dsSig_cost_of_query_bind (q := .inl (1, .readInbox)) h
  obtain ⟨b₃, hb₃, h⟩ := h (some (.inbox 1 {⟨m, [0]⟩}))
  obtain ⟨hle, -⟩ := dsSig_cost_of_query_bind
    (q := .inl (1, .sendRound 1 (relayNew 1 {⟨m, [0]⟩} ∅))) h
  have hrelay : relayNew (1 : Fin 2) {(⟨m, [0]⟩ : SyncSigChain 2 (List Bool))} ∅ =
      {⟨m, [0, 1]⟩} := by
    simp [relayNew]
  have hq := length_syncSigPartyPort_query_sendRound_le (1 : Fin 2) 1
    {(⟨m, [0, 1]⟩ : SyncSigChain 2 (List Bool))}
  rw [encChainSet, length_encSortedFinset, Finset.sum_singleton, length_encSyncSigChain] at hq
  have hm : m.length = B (0, []) := List.length_replicate
  rw [hrelay] at hle
  change ((syncSigPartyPort 2).query (1, .sendRound 1 {⟨m, [0, 1]⟩})).length + 1 ≤ b₃ at hle
  dsimp only at hq
  omega

-- Support-scoped premise of `RepliesFitPost.sample_bind`: sampling uniformly from `{[], [true]}`
-- and querying `sigDoublingAdv` fits in cap `2` with postcondition `r.length ≤ 2`, even though the
-- continuation fails the cap outside the sample's support (at `[true, true]`, echoed as 4 bits).
example :
    let p : ProbComp (List Bool) := (fun b : Fin 2 => List.replicate b.val true) <$>
      ProbComp.unifFin 1
    let m := sigDoublingAdv (n := 2) (NQ := RoutedNetQ 2 SigInput SigNetQ)
      (NR := RoutedNetR SigOutput Unit) 0 ∅
    let iI := WordInterface.net sigRealNetPort
    let iE := WordInterface.net sigBitsPort
    RepliesFitPost m iI iE 0 2 (ProbOracleComp.sample p >>= ProbOracleComp.query) PUnit.unit
        (fun r _ => r.length ≤ 2) ∧
      ¬ RepliesFitPost m iI iE 0 2 (ProbOracleComp.query [true, true]) PUnit.unit
        (fun _ _ => True) := by
  intro p m iI iE
  refine ⟨RepliesFitPost.sample_bind fun a ha => .query fun y hy => ?_, fun hbad => ?_⟩
  · simp only [p, ProbComp.eval_map, PMF.mem_support_map_iff] at ha
    obtain ⟨b, -, rfl⟩ := ha
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith iI 0
      (pure (List.replicate b.val true ++ List.replicate b.val true, PUnit.unit))) at hy
    rw [ProbOracleComp.lowerWith_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hlen : (List.replicate b.val true ++ List.replicate b.val true).length ≤ 2 := by
      rw [List.length_append, List.length_replicate]
      omega
    exact ⟨hlen, hlen⟩
  · have hno : ∀ (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) (List Bool))
        (s₀ : m.State) (sO : Bool),
        RepliesFitOn m iI iE 0 2 (fun _ => pure []) prog s₀ sO →
        prog = ProbOracleComp.query [true, true] → False := by
      intro prog s₀ sO hfit hp
      cases hfit with
      | pure _ _ _ | coin _ => cases hp
      | query fits _ =>
        cases hp
        exact (by decide : ¬ (4 ≤ 2)) (fits (([true, true, true, true], PUnit.unit), sO)
          ((PMF.mem_support_pure_iff _ _).mpr rfl))
    exact hno _ PUnit.unit false (hbad.1 Bool (fun _ => pure []) false) rfl

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests

namespace Cslib.Crypto.Protocols.UC.SignatureRealizeTests.AuthGMWWordOfDolevStrongExecCut

/-! ### Tests for `AuthGMWWordOfDolevStrongExecCut` (`#1212`, `#10521`) -/

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def agCap (κ : ℕ) : ℕ := κ + 1

private theorem agCap_polyTime : ComputableInPolyTime agCap encUnary encNat := by
  realize_ppt [agCap]

private theorem agCap_polyBounded : PolynomiallyBounded agCap :=
  ⟨2, Filter.eventually_atTop.mpr ⟨2, fun κ hκ => by
    dsimp only [agCap]
    nlinarith⟩⟩

private def agDSAdvQ (n : ℕ) (i : Fin n) : AuthGMWOfDolevStrongRealQ n :=
  .inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))

private theorem agBitsUnary_polyTime :
    ComputableInPolyTime (fun κ => sigBitsPort.query (encUnary κ)) encUnary encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Interactive `(κ, z)`-scaling environment: sends party `i` `.openTo (κ + z.length) i`, forwards
`q κ` to the adversary, polls `.queryOpen (κ + z.length)`, and XORs `isSome` with `z.headD false`.
-/
private def agScaleEnv (n : ℕ) (i : Fin n) {Q R : Type} (q : ℕ → Q) :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (i, .openTo (κ + z.length) i))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inr (q κ))
  let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (i, .queryOpen (κ + z.length)))
  pure (o.isSome ^^ z.headD false)

private theorem agScaleEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {control : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => control.query (q κ)) encUnary encBits) :
    (agScaleEnv n i (R := R) q).IsPPT (authGMWPartyPort n) control := by
  let iE := WordInterface.exec (authGMWPartyPort n) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encNat := by realize_ppt
  have hi : ComputableInPolyTime (fun _ : EnvParam => i) encEnvParam (encFinEnum (Fin n)) :=
    .const i
  have hp1 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (i, .openTo (e.secParam + e.aux.length) i))
      encEnvParam encBits :=
    (hi.prod (computable_authGMWInput_openTo hw hi)).encoding_comp
  have hp2 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (i, .queryOpen (e.secParam + e.aux.length)))
      encEnvParam encBits :=
    (hi.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp1 hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hq.comp (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by
      fun_prop)) hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp2 hlim
  have _ := (authGMWPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort n).replyDecoder.decode p.2).isSome ^^ p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq1.seq (hq2.seq (hq3.bind_with
    (second := fun e u => pure (((authGMWPartyPort n).replyDecoder.decode u).isSome ^^
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [agScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem agScaleEnv_cost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {control : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => control.query (q κ)) encUnary encBits) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost
        (agScaleEnv n i (R := R) q κ z) (B (κ, z)) := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hi : ComputableInPolyTime (fun _ : ℕ × List Bool => i)
      (encProd encUnary encBits) (encFinEnum (Fin n)) := .const i
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (i, .openTo (p.1 + p.2.length) i))
      (encProd encUnary encBits) encBits :=
    (hi.prod (computable_authGMWInput_openTo hw hi)).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (q p.1))
      (encProd encUnary encBits) encBits := hq.comp (.fst encUnary encBits)
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (i, .queryOpen (p.1 + p.2.length)))
      (encProd encUnary encBits) encBits :=
    (hi.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  exact ⟨fun p =>
      ((authGMWPartyPort n).query (i, .openTo (p.1 + p.2.length) i)).length + 1 +
      ((control.query (q p.1)).length + 1 +
      (((authGMWPartyPort n).query (i, .queryOpen (p.1 + p.2.length))).length + 1 + 0)),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- `agScaleEnv` has genuinely scaling request cost in both `κ` (at `z = []`) and `z.length`
(at fixed `κ = 0`), exceeding every constant `B`. -/
private example (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (control : WordPort Q R) (q : ℕ → Q) :
    (¬ ∃ B : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) control).requestCost
      (agScaleEnv n i (R := R) q κ []) B) ∧
    (¬ ∃ B : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) control).requestCost
      (agScaleEnv n i (R := R) q 0 z) B) := by
  have hgt (B : ℕ) : B < ((authGMWPartyPort n).query (i, .openTo (2 ^ B) i)).length + 1 := by
    have hlen := length_authGMWPartyPort_query_openTo_le n i (2 ^ B) i
    have hpow : (encNat (2 ^ B)).length = B + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    omega
  refine ⟨fun ⟨B, hB⟩ => ?_, fun ⟨B, hB⟩ => ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (2 ^ B))).1
    change ((authGMWPartyPort n).query (i, .openTo (2 ^ B) i)).length + 1 ≤ B at h1
    exact not_lt_of_ge h1 (hgt B)
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (List.replicate (2 ^ B) false))).1
    change ((authGMWPartyPort n).query
      (i, .openTo (0 + (List.replicate (2 ^ B) false).length) i)).length + 1 ≤ B at h1
    rw [List.length_replicate, Nat.zero_add] at h1
    exact not_lt_of_ge h1 (hgt B)

private def AgPositiveSpec (n t : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n)) : Prop :=
  let port := authGMWOfDolevStrongRealNetPort n
  let D := dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n)
  let SD := authGMWWordSimOfDolevStrong n t agCap
  let P := authGMWWordProtocolOfDolevStrong n t agCap
  let F := (fAuthGMWWord n agCap).toProtocol
  let Z := agScaleEnv n i (fun _ => agDSAdvQ n i)
  (authGMWOfDolevStrongExecCutThresholdSource n t port).Eligible port D ∧
  (authGMWOfDolevStrongExecCutThresholdSource n t port).Tests (authGMWPartyPort n) port D C Z ∧
  (authGMWExecCutTarget n agCap port).Tests (authGMWPartyPort n) port SD C Z ∧
  (authGMWExecCutTarget n agCap port).Tests (authGMWPartyPort n) port (compSim SD D) C Z ∧
  (∃ b, (authGMWOfDolevStrongExecCutThresholdRuntimeSource n t port).tester 20 b D C Z
      sigExecCutDraw ∧
    (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) port
      (authGMWExecCutTarget n agCap port) (fun _ => 0)).tester 20 b (compSim SD D) C Z
      sigExecCutDraw ∧
    Game.advantage (Computational.sampled (exec P D C Z) sigExecCutDraw 20)
      (Computational.sampled (exec F (compSim SD D) C Z) sigExecCutDraw 20) ≤
      authGMWWordErr n agCap 20) ∧
  Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongCompNetPort n) port P D C Z ∧
  IsPPT encBool (fun κ z => exec F SD C Z κ z) ∧
  IsPPT encBool (fun κ z => exec F (compSim SD D) C Z κ z) ∧
  IsPPT encBool (fun κ z => exec P D C Z κ z) ∧
  Negligible (fun κ => Game.advantage
    (Computational.sampled (exec P D C Z) sigExecCutDraw κ)
    (Computational.sampled (exec F SD C Z) sigExecCutDraw κ)) ∧
  Negligible (fun κ => Game.advantage
    (Computational.sampled (exec P D C Z) sigExecCutDraw κ)
    (Computational.sampled (exec F (compSim SD D) C Z) sigExecCutDraw κ))

private theorem agPositive (n t : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ) : AgPositiveSpec n t i C := by
  let port := authGMWOfDolevStrongRealNetPort n
  let Z := agScaleEnv n i (R := AuthGMWOfDolevStrongRealR n) (fun _ => agDSAdvQ n i)
  have hD : (authGMWOfDolevStrongExecCutThresholdSource n t port).Eligible port
      (dummyAdversary n _ _) := authGMWOfDolevStrongThresholdSource_eligible_dummy n t
  have hq : ComputableInPolyTime (fun _ : ℕ => port.query (agDSAdvQ n i)) encUnary encBits :=
    .const _
  have hZp := agScaleEnv_isPPT n i hq
  have hZc := agScaleEnv_cost n i hq
  have hZ : (authGMWOfDolevStrongExecCutThresholdSource n t port).Tests (authGMWPartyPort n) port
      (dummyAdversary n _ _) C Z := ⟨hZp, hC, hZc⟩
  have hdw := authGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le n t
    agCap_polyTime agCap_polyBounded
  have haw := authGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le n t
    agCap_polyTime agCap_polyBounded port hD
  have hcw := authGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t
    agCap_polyTime port hD
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZp sigExecCutDraw_isPPT (fun _ => 0) (.const 0)
  have hrt : (authGMWOfDolevStrongExecCutThresholdRuntimeSource n t port).tester 20 (budget 20)
      (dummyAdversary n _ _) C Z sigExecCutDraw := ⟨⟨hC, hZc⟩, Nat.zero_le _, hrun 20⟩
  exact ⟨hD, hZ, hdw.carry C Z hZ, haw.carry C Z hZ,
    ⟨budget 20, hrt, hcw.carry 20 (budget 20) C Z sigExecCutDraw hrt,
      hcw.bound 20 (budget 20) C Z sigExecCutDraw hrt⟩,
    execCap_authGMWWordProtocolOfDolevStrong_of_cost n t agCap hD.1 hD.2.requestCostBounded C Z hZc,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort n))
      (fAuthGMWWord_isPPT n agCap_polyTime).toProtocol hZ,
    isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost n t agCap_polyTime hD.1
      hD.2.requestCostBounded C hZp hZc,
    isPPT_real_exec_authGMWWordOfDolevStrong_of_cost n t agCap_polyTime hD.1
      hD.2.requestCostBounded C hZp hZc,
    hdw.close C Z hZ sigExecCutDraw sigExecCutDraw_isPPT,
    haw.close C Z hZ sigExecCutDraw sigExecCutDraw_isPPT⟩

/-- Positive non-vacuity across `n = 1, 2, 3, 4` (including `n = 1` with zero error, `n = 3, t = 2`
for arbitrary `C`, and `κ = 20` concrete advantage strictly below `1`). -/
private example :
    (∀ κ, authGMWWordErr 1 agCap κ = 0) ∧
    0 < authGMWWordErr 3 agCap 20 ∧
    authGMWWordErr 3 agCap 20 < 1 ∧
    authGMWWordErr 4 agCap 20 < 1 ∧
    AgPositiveSpec 1 0 0 ∅ ∧
    AgPositiveSpec 1 0 0 Finset.univ ∧
    AgPositiveSpec 2 1 1 {0} ∧
    AgPositiveSpec 3 1 1 {0} ∧
    AgPositiveSpec 3 1 1 Finset.univ ∧
    (∀ C : Finset (Fin 3), AgPositiveSpec 3 2 2 C) ∧
    AgPositiveSpec 4 2 2 {0, 1} :=
  ⟨fun _ => by simp [authGMWWordErr],
    by norm_num [authGMWWordErr, agCap],
    by norm_num [authGMWWordErr, agCap],
    by norm_num [authGMWWordErr, agCap],
    agPositive 1 0 0 ∅ (.inl (by decide)),
    agPositive 1 0 0 Finset.univ (.inr rfl),
    agPositive 2 1 1 {0} (.inl (by decide)),
    agPositive 3 1 1 {0} (.inl (by decide)),
    agPositive 3 1 1 Finset.univ (.inr rfl),
    fun C => agPositive 3 2 2 C (DolevStrong.card_le_pred_or_eq_univ C),
    agPositive 4 2 2 {0, 1} (.inl (by decide))⟩

/-- Polymorphic `EmulatesOn` at `agCap` and `cap = 0`, plus `ConcreteEmulates` at the
super-polynomial schedule `cap κ = 2 ^ κ` where `authGMWWordErr 3` is non-negligible. -/
private example {Q R : Type} (control : WordPort Q R) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    Computational.EmulatesOn (authGMWPartyPort 1) control
      (authGMWOfDolevStrongExecCutThresholdSource 1 0 control)
      (authGMWExecCutTarget 1 agCap control)
      (authGMWWordProtocolOfDolevStrong 1 0 agCap) (fAuthGMWWord 1 agCap).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 3) control
      (authGMWOfDolevStrongExecCutThresholdSource 3 1 control)
      (authGMWExecCutTarget 3 agCap control)
      (authGMWWordProtocolOfDolevStrong 3 1 agCap) (fAuthGMWWord 3 agCap).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 3) control
      (authGMWOfDolevStrongExecCutThresholdSource 3 1 control)
      (authGMWExecCutTarget 3 (fun _ => 0) control)
      (authGMWWordProtocolOfDolevStrong 3 1 (fun _ => 0)) (fAuthGMWWord 3 (fun _ => 0)).toProtocol ∧
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongExecCutThresholdRuntimeSource 1 0 control)
      (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 1) control
        (authGMWExecCutTarget 1 expCap control) (fun _ => 0))
      (authGMWWordProtocolOfDolevStrong 1 0 expCap) (fAuthGMWWord 1 expCap).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 1 expCap κ) ∧
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongExecCutThresholdRuntimeSource 3 1 control)
      (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 3) control
        (authGMWExecCutTarget 3 expCap control) (fun _ => 0))
      (authGMWWordProtocolOfDolevStrong 3 1 expCap) (fAuthGMWWord 3 expCap).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 3 expCap κ) ∧
    (∀ κ, authGMWWordErr 1 expCap κ = 0) ∧
    ¬ Negligible (authGMWWordErr 3 expCap) := by
  intro expCap
  have h0 : PolynomiallyBounded (fun _ : ℕ => 0) :=
    ⟨0, Filter.Eventually.of_forall fun _ => Nat.zero_le _⟩
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  refine ⟨authGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le 1 0
      agCap_polyTime agCap_polyBounded control,
    authGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le 3 1
      agCap_polyTime agCap_polyBounded control,
    authGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le 3 1
      (.const 0) h0 control,
    authGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le 1 0 hexp control,
    authGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le 3 1 hexp control,
    fun _ => by simp [authGMWWordErr], fun hneg => ?_⟩
  refine not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun κ => ?_)
  have hpow : (2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ (κ + 1) = (2 : ℝ≥0)⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hκ : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) := by
    exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (κ + 5))
  calc (15 : ℝ≥0) = 30 * (2 : ℝ≥0)⁻¹ := by norm_num
    _ ≤ ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hκ zero_le
    _ = authGMWWordErr 3 expCap κ := by
      dsimp only [authGMWWordErr, expCap]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- Beyond-threshold rejection (`n = 3, t = 1, C = {0, 1}`) and zero-state `RuntimeBudget`
rejections, while `ExecCap` and both closed `IsPPT` laws still hold at `cap κ = 2 ^ κ`; plus the
`n = 0` empty-port boundary. -/
private example (b : Computational.RuntimeBudget) {R : Type} :
    let port := authGMWOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 (AuthGMWOfDolevStrongRealQ 3) (AuthGMWOfDolevStrongRealR 3)
    let Z := agScaleEnv 3 2 (fun _ => agDSAdvQ 3 2)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let C : Finset (Fin 3) := {0, 1}
    ¬ (authGMWOfDolevStrongExecCutThresholdSource 3 1 port).Tests (authGMWPartyPort 3) port D C Z ∧
    ¬ (authGMWOfDolevStrongExecCutThresholdRuntimeSource 3 1 port).tester 20 b D C Z
        sigExecCutDraw ∧
    ¬ (authGMWOfDolevStrongExecCutThresholdRuntimeSource 3 1 port).tester 0
        ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
        D {0} Z sigExecCutDraw ∧
    ¬ (authGMWOfDolevStrongExecCutThresholdRuntimeSource 3 1 port).tester 0
        ⟨{ tapes := 1, states := 1, steps := 1 }, { tapes := 1, states := 0, steps := 1 }, 0, 0⟩
        D {0} Z sigExecCutDraw ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) port
      (fAuthGMWWord 3 expCap).toProtocol (authGMWWordSimOfDolevStrong 3 1 expCap) C Z ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWOfDolevStrongCompNetPort 3) port
      (authGMWWordProtocolOfDolevStrong 3 1 expCap) D C Z ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 expCap).toProtocol
      (compSim (authGMWWordSimOfDolevStrong 3 1 expCap) D) C Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (authGMWWordProtocolOfDolevStrong 3 1 expCap) D C Z κ z) ∧
    IsEmpty (WordPort (Fin 0 × AuthGMWInput 0) R) ∧
    IsEmpty (WordPort (AuthGMWOfDolevStrongSubBackQ 0 0) R) := by
  intro port D Z expCap C
  have hD := authGMWOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hq : ComputableInPolyTime (fun _ : ℕ => port.query (agDSAdvQ 3 2)) encUnary encBits :=
    .const _
  have hZp := agScaleEnv_isPPT 3 2 hq
  have hZc := agScaleEnv_cost 3 2 hq
  have hbad : ¬ (C.card ≤ 1 ∨ C = Finset.univ) := by decide
  exact ⟨fun h => hbad h.2.1, fun h => hbad h.1.1,
    fun ⟨_, _, hr, _⟩ => Computational.not_withinEnvControlTime_zero_states hr,
    fun ⟨_, _, _, hs, _⟩ => Computational.not_withinSamplerControlTime_zero_states hs,
    execCap_fAuthGMWWord_of_cost 3 expCap (authGMWWordSimOfDolevStrong_isPPT 3 1 hexp) C Z hZc,
    execCap_authGMWWordProtocolOfDolevStrong_of_cost 3 1 expCap hD.1 hD.2.requestCostBounded C Z
      hZc,
    isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost 3 1 hexp hD.1 hD.2.requestCostBounded C hZp
      hZc,
    isPPT_real_exec_authGMWWordOfDolevStrong_of_cost 3 1 hexp hD.1 hD.2.requestCostBounded C hZp
      hZc,
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (DolevStrong.multiDSFullNetQEquiv 0 (p.queryDecoder.decode [])).1.sender.elim0⟩⟩

/-- `execCap_authGMWWordProtocolOfDolevStrong_of_cost` applies to arbitrary `cap : ℕ → ℕ`, including
the doubly exponential schedule `fun κ => 2 ^ 2 ^ κ` (not `ComputableInPolyTime _ encUnary encNat`),
and to environments with no `Environment.IsPPT` assumption. -/
private example (cap : ℕ → ℕ) (P : ℕ → Bool) (C : Finset (Fin 3)) :
    let port := authGMWOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 (AuthGMWOfDolevStrongRealQ 3) (AuthGMWOfDolevStrongRealR 3)
    let Z := agScaleEnv 3 0 (fun _ => agDSAdvQ 3 0)
    let Zarb : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfDolevStrongRealQ 3) (AuthGMWOfDolevStrongRealR 3) := fun κ _ => pure (P κ)
    ¬ ComputableInPolyTime (fun κ => 2 ^ 2 ^ κ) encUnary encNat ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWOfDolevStrongCompNetPort 3) port
      (authGMWWordProtocolOfDolevStrong 3 1 (fun κ => 2 ^ 2 ^ κ)) D C Z ∧
    Computational.ExecCap (authGMWPartyPort 3) (authGMWOfDolevStrongCompNetPort 3) port
      (authGMWWordProtocolOfDolevStrong 3 1 cap) D C Zarb := by
  intro port D Z Zarb
  have hD := authGMWOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hZc := agScaleEnv_cost 3 0 (control := port) (q := fun _ => agDSAdvQ 3 0) (.const _)
  refine ⟨fun hcomp => ?_,
    execCap_authGMWWordProtocolOfDolevStrong_of_cost 3 1 _ hD.1 hD.2.requestCostBounded C Z hZc,
    execCap_authGMWWordProtocolOfDolevStrong_of_cost 3 1 cap hD.1 hD.2.requestCostBounded C Zarb
      ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩⟩
  obtain ⟨c, d, hcd⟩ := hcomp.polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle := hcd κ
  rw [encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len,
    Nat.size_pow] at hle
  omega

/-! #### Non-steady `AdversaryRequestCostBounded` witness (`#5293`) -/

private def agPollSlot1 (n : ℕ) [NeZero n] : AuthGMWOfDolevStrongRealQ n :=
  .inr (.sub (0 : Fin (pairCount n + 1)).succ (.inl (0, .queryCommit 0 0)))

/-- Adversary issuing one fixed slot-`1` query per activation and storing the encoded reply as its
state, so its state growth depends on `PPTParam.replyBound`. -/
private noncomputable def agStashAdv (n : ℕ) [NeZero n] :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n)
      (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query
        (spec := netSpec (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
        (agPollSlot1 n)
      return (s, (authGMWOfDolevStrongRealNetPort n).reply r) }

private theorem agStashAdv_isPPT (n : ℕ) [NeZero n] :
    (agStashAdv n).IsPPT (authGMWOfDolevStrongRealNetPort n) sigBitsPort := by
  let iN := WordInterface.net (authGMWOfDolevStrongRealNetPort n)
  let EArg := encHandlerCall (encPPTParam n)
    (encFinite (WordInterface.net sigBitsPort).Channel) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := n)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply (agPollSlot1 n) <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) (agPollSlot1 n)) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel (agPollSlot1 n)))
      (.const (iN.request (agPollSlot1 n))) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (output := encProd encBits encBits) (f := fun x w => (x.2.2, w))
    (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
              dsimp only [agStashAdv]
              rw [map_pure]
              rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, agStashAdv, StateT.run, iN]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
              fun x => hcd x.1
            preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [agStashAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ :=
    iN.exists_word_of_mem_support_lowerWith_query p.replyBound (agPollSlot1 n) hr
  have hb := hbound_le p (agPollSlot1 n) u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem agStashAdv_cost (n : ℕ) [NeZero n] :
    AdversaryRequestCostBounded (authGMWOfDolevStrongRealNetPort n) sigBitsPort (agStashAdv n) :=
  ⟨fun _ _ => ((authGMWOfDolevStrongRealNetPort n).query (agPollSlot1 n)).length + 1 + 0, .const _,
    fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem agStashAdv_not_steady (n : ℕ) [NeZero n] :
    ¬ SteadyAdversaryAdmissible (authGMWOfDolevStrongRealNetPort n) sigBitsPort (agStashAdv n) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := authGMWOfDolevStrongRealNetPort n
  let r : ℕ → AuthGMWOfDolevStrongRealR n := fun k =>
    .inr (.inr ⟨(0 : Fin (pairCount n + 1)).succ, .inl (some (.committed 0 k))⟩)
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (net.reply (r k))
  let s₀ : (agStashAdv n 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net sigBitsPort).Channel × List Bool := ((), [])
  have hle (k : ℕ) :
      (st k).length ≤ ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ [] := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle (agStashAdv n) (WordInterface.net net) (WordInterface.net sigBitsPort)
          cert.codec ⟨0, (net.reply (r k)).length, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [agStashAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], net.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net net).mem_support_lowerWith_query (agPollSlot1 n) (r k) _ le_rfl,
          ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve _ req s₀ _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  refine Set.infinite_range_of_injective (f := st) (fun a b h => ?_)
    ((List.finite_length_le Bool _).subset (Set.range_subset_iff.mpr hle))
  have hr : r a = r b := net.reply.injective ((cert.codec 0 ∅).enc.injective h)
  have hs := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hr))).2
  exact (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj hs))).2

private def AgStashSpec (n t : ℕ) [NeZero n] (cap : ℕ → ℕ) (C : Finset (Fin n)) : Prop :=
  let Z := agScaleEnv n 0 (R := List Bool) encUnary
  let SD := authGMWWordSimOfDolevStrong n t cap
  ¬ SteadyAdversaryAdmissible (authGMWOfDolevStrongRealNetPort n) sigBitsPort (agStashAdv n) ∧
  ¬ (authGMWOfDolevStrongExecCutThresholdSource n t sigBitsPort).Eligible sigBitsPort
      (agStashAdv n) ∧
  Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongCompNetPort n) sigBitsPort
    (authGMWWordProtocolOfDolevStrong n t cap) (agStashAdv n) C Z ∧
  Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) sigBitsPort
    (fAuthGMWWord n cap).toProtocol (compSim SD (agStashAdv n)) C Z ∧
  IsPPT encBool (fun κ z =>
    exec (fAuthGMWWord n cap).toProtocol (compSim SD (agStashAdv n)) C Z κ z) ∧
  IsPPT encBool (fun κ z =>
    exec (authGMWWordProtocolOfDolevStrong n t cap) (agStashAdv n) C Z κ z)

/-- `agStashAdv` fails `SteadyAdversaryAdmissible` and source eligibility, yet satisfies the real
`ExecCap`, the reused `execCap_fAuthGMWWord_compSim_of_cost`, and both closed `IsPPT` output laws at
`n = 1` (`agCap`) and `n = 3` (`2 ^ κ`) for every static corruption set `C`. -/
private example (C1 : Finset (Fin 1)) (C3 : Finset (Fin 3)) :
    AgStashSpec 1 0 agCap C1 ∧ AgStashSpec 3 1 (fun κ => 2 ^ κ) C3 := by
  have hmk (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
      (C : Finset (Fin n)) : AgStashSpec n t cap C :=
    let hA := agStashAdv_isPPT n
    let hc := agStashAdv_cost n
    let hZp := agScaleEnv_isPPT n 0 agBitsUnary_polyTime
    let hZc := agScaleEnv_cost n 0 agBitsUnary_polyTime
    ⟨agStashAdv_not_steady n, fun h => agStashAdv_not_steady n h.2,
      execCap_authGMWWordProtocolOfDolevStrong_of_cost n t cap hA hc C _ hZc,
      execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWWordSimOfDolevStrong_isPPT n t hcap)
        hA hc C _ hZc,
      isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost n t hcap hA hc C hZp hZc,
      isPPT_real_exec_authGMWWordOfDolevStrong_of_cost n t hcap hA hc C hZp hZc⟩
  exact ⟨hmk 1 0 agCap_polyTime C1, hmk 3 1 ComputableInPolyTime.binary_two_pow C3⟩

/-! #### `#10521` echo-doubling separation and broken-protocol refutation -/

private def AgEchoSepSpec (n t : ℕ) [NeZero n] (C : Finset (Fin n)) : Prop :=
  let party := authGMWPartyPort n
  let A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
    (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n)
    (List Bool) (List Bool) := sigDoublingAdv
  let S := compSim (authGMWWordSimOfDolevStrong n t agCap) A
  let Z := agScaleEnv n 0 (R := List Bool) encUnary
  let E : Environment n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool) := sigFeedbackEnv
  (authGMWOfDolevStrongExecCutThresholdSource n t sigBitsPort).Eligible sigBitsPort A ∧
  (authGMWExecCutTarget n agCap sigBitsPort).Tests party sigBitsPort S C Z ∧
  (authGMWOfDolevStrongThresholdSource n t sigBitsPort).Tests party sigBitsPort A C E ∧
  (authGMWWordTarget n (List Bool) (List Bool)).Tests party sigBitsPort S C E ∧
  Nonempty (Computational.Witness party sigBitsPort
    (authGMWOfDolevStrongThresholdSource n t sigBitsPort) (authGMWWordTarget n _ _)
    (authGMWWordProtocolOfDolevStrong n t agCap) (fAuthGMWWord n agCap).toProtocol A S) ∧
  ¬ Computational.AdversaryCap party (authGMWOfDolevStrongRealNetPort n) sigBitsPort A C E ∧
  ¬ Computational.AdversaryCap party (authGMWIdealNetPort n) sigBitsPort S C E ∧
  ¬ Computational.ExecCap party (authGMWBackPort n) sigBitsPort
      (fAuthGMWWord n agCap).toProtocol S C E ∧
  ¬ (authGMWExecCutTarget n agCap sigBitsPort).Tests party sigBitsPort S C E ∧
  ¬ (authGMWOfDolevStrongExecCutThresholdSource n t sigBitsPort).Tests party sigBitsPort A C E ∧
  ¬ Nonempty (Computational.Witness party sigBitsPort
    (authGMWOfDolevStrongThresholdSource n t sigBitsPort) (authGMWExecCutTarget n agCap sigBitsPort)
    (authGMWWordProtocolOfDolevStrong n t agCap) (fAuthGMWWord n agCap).toProtocol A S)

/-- Echo-doubling separation (`#10521`) at `n = 1` and `n = 3`, reusing the parameterized
`sigDoublingAdv` and `sigFeedbackEnv` helpers above: eligible and accepted on `agScaleEnv`, accepted
by the uncapped profiles on `sigFeedbackEnv`, and rejected by both execution-capped profiles. -/
private example : AgEchoSepSpec 1 0 ∅ ∧ AgEchoSepSpec 3 1 {0} := by
  have hmk (n t : ℕ) [NeZero n] (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ) :
      AgEchoSepSpec n t C := by
    let net := authGMWOfDolevStrongRealNetPort n
    let A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n)
      (List Bool) (List Bool) := sigDoublingAdv
    have hAp : A.IsPPT net sigBitsPort := sigDoublingAdv_isPPT
    have ⟨c⟩ := hAp
    have hAs : SteadyAdversaryAdmissible net sigBitsPort A :=
      ⟨c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
        ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩⟩
    have hA : (authGMWOfDolevStrongExecCutThresholdSource n t sigBitsPort).Eligible sigBitsPort A :=
      ⟨hAp, hAs⟩
    have hE : (sigFeedbackEnv (n := n)).IsPPT (authGMWPartyPort n) sigBitsPort :=
      sigFeedbackEnv_isPPT
    have hnoA : ¬ Computational.AdversaryCap (authGMWPartyPort n) net sigBitsPort A C
        sigFeedbackEnv := sig_not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
    have hnoS : ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n)
        sigBitsPort (compSim (authGMWWordSimOfDolevStrong n t agCap) A) C sigFeedbackEnv :=
      sig_not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
        simp only [compSim, Machine.comp, A, sigDoublingAdv, StateT.run, Machine.runFrom_pure,
          map_pure]
        rfl⟩
    have hw := authGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le n t
      agCap_polyTime agCap_polyBounded sigBitsPort hA
    exact ⟨hA,
      hw.carry C _ ⟨agScaleEnv_isPPT n 0 agBitsUnary_polyTime, hC,
        agScaleEnv_cost n 0 agBitsUnary_polyTime⟩,
      ⟨hE, hC⟩, ⟨hE, trivial⟩,
      ⟨authGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le n t agCap_polyTime
        agCap_polyBounded sigBitsPort hA⟩,
      hnoA, hnoS, fun h => hnoS h.1, fun h => hnoS h.2.1,
      fun h => hnoS (hw.carry C _ h).2.1,
      fun ⟨w⟩ => hnoS (w.carry C _ ⟨hE, hC⟩).2.1⟩
  exact ⟨hmk 1 0 ∅ (.inl (by decide)), hmk 3 1 {0} (.inl (by decide))⟩

/-- Broken 3-party protocol returning `some (.opened true)` on every `.queryOpen` call. -/
private def agForgeProto :
    Protocol 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ 3) (AuthGMWOfDolevStrongCompNetR 3) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (_, .queryOpen _) => pure (some (.opened true))
      | .inl _ => pure none
      | .inr _ => pure (.inl .ack) }

private def agProbeEnv :
    Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfDolevStrongRealQ 3) (AuthGMWOfDolevStrongRealR 3) := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl (1, .queryOpen 0))
  pure o.isSome

private theorem agProbeEnv_isPPT :
    agProbeEnv.IsPPT (authGMWPartyPort 3) (authGMWOfDolevStrongRealNetPort 3) := by
  let iE := WordInterface.exec (authGMWPartyPort 3) (authGMWOfDolevStrongRealNetPort 3)
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((authGMWPartyPort 3).query (1, .queryOpen 0)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (authGMWPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun u : List Bool =>
      ((authGMWPartyPort 3).replyDecoder.decode u).isSome) encBits encBool := by realize_ppt
  exact (hq.map hfin).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [agProbeEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
      WordInterface.net, Sum.map_inl, Sum.elim_inl]
    rfl

private theorem agProbeEnv_adv_eq_one
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (AuthGMWOfDolevStrongRealQ 3) (AuthGMWOfDolevStrongRealR 3)) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec agForgeProto (dummyAdversary 3 _ _) {0} agProbeEnv) sigExecCutDraw κ)
      (Computational.sampled
        (exec (fAuthGMWWord 3 agCap).toProtocol S {0} agProbeEnv) sigExecCutDraw κ) = 1 := by
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hreal (z : List Bool) :
      (exec agForgeProto (dummyAdversary 3 _ _) {0} agProbeEnv κ z).eval = PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (agForgeProto κ {0})
    let u : MF.State := ()
    have hs : (MF.handle (.inl (1, .queryOpen 0))).run u = pure (some (.opened true), u) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (agForgeProto κ {0}) h1 (.queryOpen 0))) ()
    rw [exec_dummyAdversary]
    change (MF.run (agProbeEnv κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [agProbeEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hideal (z : List Bool) :
      (exec (fAuthGMWWord 3 agCap).toProtocol S {0} agProbeEnv κ z).eval = PMF.pure false := by
    rw [eval_exec_fAuthGMWWord_eq]
    let MI := execMachine (fAuthGMW 3 agCap).toProtocol S κ {0}
    let s₀ : AuthGMWState 3 :=
      { cap := agCap κ, canAbort := decide ({0} : Finset (Fin 3)).Nonempty }
    let mk (sA : (S κ {0}).State) : MI.State := (sA, s₀)
    have hinit : MI.init.eval = (S κ {0}).init.eval.map mk := by
      change ((S κ {0}).init >>= fun sA => pure (sA, s₀)).eval = _
      rw [ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
      rfl
    change (MI.run (agProbeEnv κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
    refine Eq.trans (congrArg (PMF.bind (S κ {0}).init.eval) (funext fun sA => ?_))
      (PMF.bind_const _ _)
    have hs : (MI.handle (.inl (1, .queryOpen 0))).run (mk sA) = pure (none, mk sA) := by
      refine (execMachine_handle_inl_of_notMem (fAuthGMW 3 agCap).toProtocol S κ {0} h1
        (.queryOpen 0) (mk sA)).trans ?_
      change (fun p : Option AuthGMWOutput × AuthGMWState 3 => (p.1, (sA, p.2))) <$>
        ProbOracleComp.sample (pure (s₀.onInput 1 (.queryOpen 0))) = _
      simp only [s₀, AuthGMWState.onInput, ProbOracleComp.sample_pure, map_pure]
      rfl
    dsimp only [Function.comp_apply, agProbeEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  simp only [Computational.sampled, sigExecCutDraw, ProbComp.eval_pure, PMF.pure_bind,
    hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- Refuted `EmulatesOn` and `ConcreteEmulates` into the execution-capped targets: `agForgeProto` is
distinguished from `(fAuthGMWWord 3 agCap).toProtocol` with advantage `1` against every simulator
at `n = 3, t = 1, C = {0}`. -/
private example :
    let port := authGMWOfDolevStrongRealNetPort 3
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port
        (authGMWOfDolevStrongExecCutThresholdSource 3 1 port) (authGMWExecCutTarget 3 agCap port)
        agForgeProto (fAuthGMWWord 3 agCap).toProtocol ∧
    ¬ Computational.ConcreteEmulates
        (authGMWOfDolevStrongExecCutThresholdRuntimeSource 3 1 port)
        (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 3) port
          (authGMWExecCutTarget 3 agCap port) (fun _ => 0))
        agForgeProto (fAuthGMWWord 3 agCap).toProtocol (fun _ r => r)
        (fun κ _ => authGMWWordErr 3 agCap κ) := by
  intro port
  have hD := authGMWOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hC : ({0} : Finset (Fin 3)).card ≤ 1 ∨ ({0} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  have hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 3) port).requestCost (agProbeEnv κ z) (B (κ, z)) :=
    ⟨fun _ => ((authGMWPartyPort 3).query (1, .queryOpen 0)).length + 1 + 0, .const _,
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} agProbeEnv ⟨agProbeEnv_isPPT, hC, hcost⟩ sigExecCutDraw sigExecCutDraw_isPPT)
      fun κ => (agProbeEnv_adv_eq_one S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    obtain ⟨budget, _, _, hrun⟩ :=
      Computational.exists_polyRuntimeSchedule agProbeEnv_isPPT sigExecCutDraw_isPPT
        (fun _ => 0) (.const 0)
    have hle := w.bound 20 (budget 20) {0} agProbeEnv sigExecCutDraw
      ⟨⟨hC, hcost⟩, Nat.zero_le _, hrun 20⟩
    rw [agProbeEnv_adv_eq_one S 20] at hle
    exact not_lt_of_ge hle (by norm_num [authGMWWordErr, agCap])

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests.AuthGMWWordOfDolevStrongExecCut
