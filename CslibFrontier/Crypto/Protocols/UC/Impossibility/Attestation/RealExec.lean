/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.SupportEval

/-!
# Exact Real-World Execution Laws and Bayes-Optimal Host-State Reconstruction

This module proves exact real-world execution equations at `C = empty` for `honestAttestEnv` and
`forgeAttestEnv` against `PlainAttestProtocol.toProtocol` and `dummyAdversary` using the shared
execution laws in `CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain`, lifts two-party
transcript factorization (`eval_runDirectSchedTrace_eq_mul`) to `keyGenPrefixComp`, and constructs
the zero-query deterministic host-state reconstruction `optimalHostState` certifying
`P.acceptProb <= P.forgeProb ... (optimalHostState ...)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.optimalHostState`, `optForgeAttestEnv`: Bayes-optimal
  deterministic host-state reconstruction from `(tau, pk, hk)` and the resulting optimal
  forgery/MITM environment.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.eval_exec_real_honestAttestEnv`: exact real-world
  execution equality with `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.Attestation.eval_exec_real_forgeAttestEnv`: exact real-world
  execution equality with `P.forgeGame`.
* `Cslib.Crypto.Protocols.UC.Attestation.acceptProb_le_forgeProb_optimalHostState`: exact
  zero-loss inequality `P.acceptProb <= P.forgeProb ... (optimalHostState ...)`.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

section RealExec

variable {S0 S1 Msg : Type}

private theorem eval_exec_keyGenPrefix (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (z : List Bool)
    (k : List (Option Msg) → Option AttestOutput →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg))) Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty 0 .keyGen
          let τ ← runHonestSchedTrace Msg keyGenSched
          let rParams ← queryParty 0 .pollParams
          k τ rParams) κ z).eval =
      (keyGenPrefixComp P κ keyGenSched).eval.bind fun q =>
        (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k q.1 q.2.1) (plainSt P κ q.2.2.1 q.2.2.2))).map Prod.fst := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainSt P κ s0 s1)) from rfl]
  simp only [keyGenPrefixComp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
  rw [runFrom_runHonestSchedTrace, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨τ, s0'', s1'⟩ => ?_)
  dsimp only
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]

/-- Exact real-world execution law of `honestAttestEnv` against `P.toProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_honestAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out) κ z).eval =
      P.acceptGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) := by
  rw [PlainAttestProtocol.acceptGame, ProbComp.eval_bind]
  refine (eval_exec_keyGenPrefix P κ (keyGenSched κ) z _).trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨_, rParams, s0, s1⟩ => ?_)
  rcases rParams with _ | o
  · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · cases o with
    | params pk hk =>
      simp only [attestTailComp, ProbComp.eval_bind]
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
      rw [runFrom_runHonestSched, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨s0''', s1'⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨rQuote, s0''''⟩ => ?_)
      rcases rQuote with _ | o'
      · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      · cases o' with
        | quote sig =>
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            ProbComp.eval_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
          rw [runFrom_runHonestSched, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1'''⟩ => ?_)
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            Machine.runFrom_pure, Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
        | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of `forgeAttestEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `P.forgeGame`. -/
public theorem eval_exec_real_forgeAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost)
        κ z).eval =
      P.forgeGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) (chooseHost κ) := by
  rw [PlainAttestProtocol.forgeGame, ProbComp.eval_bind]
  refine (eval_exec_keyGenPrefix P κ (keyGenSched κ) z _).trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨τ, rParams, s0Unused, s1⟩ => ?_)
  rcases rParams with _ | o
  · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · cases o with
    | params pk hk =>
      simp only [attestTailComp, ProbComp.eval_bind]
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
      rw [runFrom_runVirtual0Sched, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨s0''', s1'⟩ => ?_)
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨rQuote, s0''''⟩ => ?_)
      rcases rQuote with _ | o'
      · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      · cases o' with
        | quote sig =>
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            ProbComp.eval_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
          rw [runFrom_runVirtual0Sched, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1'''⟩ => ?_)
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            Machine.runFrom_pure, Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
        | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

end RealExec

/-! ### Prefix transcript factorization and Bayes-optimal host-state reconstruction -/

section TranscriptFactor

variable {S0 S1 Msg : Type}

private noncomputable def keyGenHostMass (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg))
    (rParams : Option AttestOutput) (s0' : S0) : ℝ≥0∞ :=
  ∑' s0, (P.init0 κ).eval s0 *
    ∑' p : Option AttestOutput × S0, (P.onInput0 κ .keyGen s0).eval p *
      ∑' s0Mid, (party0TraceProb P κ keyGenSched τ p.2 s0Mid : ℝ≥0∞) *
        (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')

private noncomputable def keyGenVerifierMass (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (s1' : S1) : ℝ≥0∞ :=
  ∑' s1, (P.init1 κ).eval s1 * (party1TraceProb P κ keyGenSched τ s1 s1' : ℝ≥0∞)

private theorem eval_keyGenPrefixComp_eq_mul (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (rParams : Option AttestOutput)
    (s0' : S0) (s1' : S1) :
    (keyGenPrefixComp P κ keyGenSched).eval (τ, rParams, s0', s1') =
      keyGenHostMass P κ keyGenSched τ rParams s0' *
        keyGenVerifierMass P κ keyGenSched τ s1' := by
  classical
  have hinner (s0 : S0) (s1 : S1) :
      ((runDirectSchedTrace P κ keyGenSched s0 s1).eval.bind fun q =>
        (P.onInput0 κ .pollParams q.2.1).eval.bind fun r =>
          PMF.pure (q.1, r.1, r.2, q.2.2)) (τ, rParams, s0', s1') =
        (∑' s0Mid, (party0TraceProb P κ keyGenSched τ s0 s0Mid : ℝ≥0∞) *
          (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')) *
          (party1TraceProb P κ keyGenSched τ s1 s1' : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_prod', tsum_eq_single τ]
    · rw [tsum_prod']
      refine (tsum_congr fun s0Mid => ?_).trans (ENNReal.tsum_mul_right ..)
      rw [tsum_eq_single s1']
      · rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), eval_runDirectSchedTrace_eq_mul,
          ENNReal.coe_mul, PMF.bind_apply, tsum_eq_single (rParams, s0')]
        · simp [PMF.pure_apply, mul_assoc, mul_comm, mul_left_comm]
        · rintro ⟨r1, r2⟩ hr
          simp [PMF.pure_apply, show (τ, rParams, s0', s1') ≠ (τ, r1, r2, s1') from
            fun h => hr (by simp_all)]
      · intro s1Mid hs1
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun r => by
          simp [PMF.pure_apply, show (τ, rParams, s0', s1') ≠ (τ, r.1, r.2, s1Mid) from
            fun h => hs1 (by simp_all)], mul_zero]
    · intro τq hτ
      refine tsum_eq_zero_iff.mpr fun p => ?_
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun r => by
        simp [PMF.pure_apply, show (τ, rParams, s0', s1') ≠ (τq, r.1, r.2, p.2) from
          fun h => hτ (by simp_all)], mul_zero]
  simp only [keyGenPrefixComp, ProbComp.eval_bind, ProbComp.eval_pure, keyGenHostMass,
    keyGenVerifierMass]
  rw [PMF.bind_apply]
  refine (tsum_congr fun s0 => ?_).trans (ENNReal.tsum_mul_right ..)
  simp only [PMF.bind_apply, hinner]
  rw [mul_assoc]
  congr 1
  simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun s1 => ?_
  rw [mul_comm ((P.init1 κ).eval s1), mul_assoc,
    mul_comm _ ((party1TraceProb _ _ _ _ _ _ : ℝ≥0∞)), ← mul_assoc]

private noncomputable def forgeHostScore (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out pk hk : List Bool) (τ : List (Option Msg)) (s0' : S0) : ℝ≥0∞ :=
  ∑' s1', keyGenVerifierMass P κ keyGenSched τ s1' *
    (attestTailComp P κ attestSched verifySched eid prog inp out pk hk s0' s1').eval true

/-- Zero-query deterministic host-state reconstruction maximizing posterior verifier acceptance
score over the finite set of host states reachable in `keyGenPrefixComp`. -/
public noncomputable def optimalHostState (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) (τ : List (Option Msg)) (pk hk : List Bool) : S0 :=
  Classical.choose <|
    Set.exists_max_image
      ((fun x : List (Option Msg) × Option AttestOutput × S0 × S1 => x.2.2.1) ''
        (keyGenPrefixComp P κ keyGenSched).eval.support)
      (forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ)
      ((ProbComp.eval_support_finite (keyGenPrefixComp P κ keyGenSched)).image _)
      (((keyGenPrefixComp P κ keyGenSched).eval.support_nonempty).image _)

/-- Optimal statistical forgery/MITM environment instantiating `forgeAttestEnv` with
`optimalHostState`. -/
@[expose] public noncomputable def optForgeAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out
    (fun κ => optimalHostState P κ (keyGenSched κ) (attestSched κ) (verifySched κ)
      (eid κ) (prog κ) (inp κ) (out κ))

/-- **Zero-loss Bayes-optimal forgery lower bound:** deterministic host-state reconstruction
`optimalHostState` achieves forgery probability at least `P.acceptProb`. -/
public theorem acceptProb_le_forgeProb_optimalHostState (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) :
    P.acceptProb κ keyGenSched attestSched verifySched eid prog inp out ≤
      P.forgeProb κ keyGenSched attestSched verifySched eid prog inp out
        (optimalHostState P κ keyGenSched attestSched verifySched eid prog inp out) := by
  let f := optimalHostState P κ keyGenSched attestSched verifySched eid prog inp out
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_
  simp only [PlainAttestProtocol.acceptGame, PlainAttestProtocol.forgeGame, ProbComp.eval_bind,
    PMF.bind_apply, tsum_prod']
  refine tsum_le_tsum fun τ => tsum_le_tsum fun rParams => ?_
  rcases rParams with _ | o
  · exact le_rfl
  · cases o with
    | params pk hk =>
      refine tsum_le_tsum fun s0' => ?_
      simp_rw [eval_keyGenPrefixComp_eq_mul, mul_assoc, ENNReal.tsum_mul_left]
      change keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' *
          forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ s0' ≤
        keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' *
          forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ
            (f τ pk hk)
      by_cases hW0 : keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' = 0
      · simp [hW0]
      · by_cases hW1 : ∃ s1', keyGenVerifierMass P κ keyGenSched τ s1' ≠ 0
        · obtain ⟨s1', hs1'⟩ := hW1
          have hmem : (τ, some (.params pk hk), s0', s1') ∈
              (keyGenPrefixComp P κ keyGenSched).eval.support := by
            rw [PMF.mem_support_iff, eval_keyGenPrefixComp_eq_mul]
            exact mul_ne_zero hW0 hs1'
          have hmax := (Classical.choose_spec <| Set.exists_max_image
            ((fun x : List (Option Msg) × Option AttestOutput × S0 × S1 => x.2.2.1) ''
              (keyGenPrefixComp P κ keyGenSched).eval.support)
            (forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ)
            ((ProbComp.eval_support_finite (keyGenPrefixComp P κ keyGenSched)).image _)
            (((keyGenPrefixComp P κ keyGenSched).eval.support_nonempty).image _)).2
          exact mul_le_mul_right (hmax s0' ⟨_, hmem, rfl⟩) _
        · push Not at hW1
          simp [forgeHostScore, hW1]
    | _ => exact le_rfl

end TranscriptFactor

end Cslib.Crypto.Protocols.UC.Attestation
