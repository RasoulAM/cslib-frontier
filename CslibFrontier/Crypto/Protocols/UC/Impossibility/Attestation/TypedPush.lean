/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Attestation Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative forgery/MITM trade-offs for `fplatQuoteWith checkEpoch` (`fplatQuote` and
`fplatQuoteNoCounter`) from `CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation` into the
statically typed three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.TypedPush.eval_run_honestAttestEnv_real_typedPush`: exact
  completion law for `honestAttestEnv` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel (2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7) 1`.
* `Cslib.Crypto.Protocols.UC.Attestation.TypedPush.eval_run_forgeAttestEnv_real_typedPush`: exact
  real completion law for `forgeAttestEnv` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel (2 * |keyGen| + |attest| + |verify| + 4) 1`.
* `Cslib.Crypto.Protocols.UC.Attestation.TypedPush.eval_run_forgeAttestEnv_ideal_typedPush_eq`:
  exact ideal `PMF.pure (some false)` completion law against `fplatQuoteWith checkEpoch` at
  sufficient fuel `ucPullBridgeFuel (2 * |keyGen| + |attest| + |verify| + 4) tS` for any
  `tS`-external-query-bounded simulator `S` (`Machine.IsExtQueryBounded`).
* `not_plainAttest_typedPush_indistinguishableWithin_of_lt`: concrete `ucTypedPushGame` refutation
  for arbitrary unbounded simulators `S` and arbitrary ideal fuel schedules `fuelI`, using
  unconditional `false`-output transfer (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`).
* `Cslib.Crypto.Protocols.UC.Attestation.TypedPush.not_plainAttest_typedPush_negligible`: sharp
  asymptotic per-`(C, Z)` impossibility against `fplatQuoteWith checkEpoch` in `ucTypedPushGame`
  under `not Negligible` completeness and eventual query and real-fuel bounds.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.Attestation`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Attestation
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {S0 S1 Msg : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestAttestEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7) 1 <= fuelR`. -/
public theorem eval_run_honestAttestEnv_real_typedPush (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel
      (2 * (keyGenSched κ).length + 2 * (attestSched κ).length +
        2 * (verifySched κ).length + 7) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out) κ)
        z fuelR).eval =
      (P.acceptGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestAttestEnv Msg keyGenSched attestSched verifySched
        eid prog inp out κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestAttestEnv]

/-- Exact real `C = empty` completion law for `forgeAttestEnv` in `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel (2 * |keyGen| + |attest| + |verify| + 4) 1 <= fuelR`. -/
public theorem eval_run_forgeAttestEnv_real_typedPush (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel
      (2 * (keyGenSched κ).length + (attestSched κ).length +
        (verifySched κ).length + 4) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost) κ)
        z fuelR).eval =
      (P.forgeGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) (chooseHost κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_forgeAttestEnv P keyGenSched attestSched verifySched
        eid prog inp out chooseHost κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeAttestEnv]

/-- Exact ideal `C = empty` completion law for `forgeAttestEnv` against `fplatQuoteWith
checkEpoch` with a `tS`-external-query-bounded simulator `S` (required here because `run`
distinguishes timeout `none` from `some false`). -/
public theorem eval_run_forgeAttestEnv_ideal_typedPush_eq (checkEpoch : Bool)
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel
      (2 * (keyGenSched κ).length + (attestSched κ).length +
        (verifySched κ).length + 4) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fplatQuoteWith checkEpoch).toProtocol S ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost) κ)
        z fuelI).eval = PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem (fplatQuoteWith checkEpoch).toProtocol S ∅ _ κ z
      (isExtQueryBounded_forgeAttestEnv P keyGenSched attestSched verifySched
        eid prog inp out chooseHost κ z) hS hfuelI,
    eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false, PMF.pure_map]

/-! ### 2. Concrete and sharp asymptotic `ucTypedPushGame` refutations -/

/-- Concrete `ucTypedPushGame` statistical refutation: on any test class `Within` admitting
`optForgeAttestEnv` at `(kappa, r, z)` with sufficient real fuel, no simulator `S` (even
unbounded) and no ideal fuel schedule `fuelI` achieves error `eps kappa r < P.acceptProb kappa
...`. -/
public theorem not_plainAttest_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r
      ⟨∅, optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out, z⟩)
    (hfR : ucPullBridgeFuel
      (2 * (keyGenSched κ).length + (attestSched κ).length +
        (verifySched κ).length + 4) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (keyGenSched κ) (attestSched κ) (verifySched κ)
      (eid κ) (prog κ) (inp κ) (out κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fplatQuoteWith checkEpoch).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fplatQuoteWith checkEpoch).toProtocol S fuelI
      ⟨∅, optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out, z⟩ κ =
      PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
      (fplatQuoteWith checkEpoch).toProtocol S ∅ _ κ z
      (eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false checkEpoch P
        keyGenSched attestSched verifySched eid prog inp out _ S κ z) (fuelI κ z)
  have hZExt : ProbOracleComp.IsQueryBounded
      (optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out κ z)
      (2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4) :=
    isExtQueryBounded_forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out _ κ z
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary 2 _ _) fuelR
      hZExt (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, optForgeAttestEnv, eval_exec_real_forgeAttestEnv] at hbd
  have hacc := acceptProb_le_forgeProb_optimalHostState P κ
    (keyGenSched κ) (attestSched κ) (verifySched κ) (eid κ) (prog κ) (inp κ) (out κ)
  exact not_lt_of_ge (hacc.trans hbd) hlt

/-- Sharp asymptotic per-`(C, Z)` statistical impossibility in `ucTypedPushGame`: for every
unbounded simulator `S` and arbitrary ideal fuel schedule `fuelI`, no polynomial-call-bounded
environment class admits negligible distinguishing advantage against `fplatQuoteWith checkEpoch`
whenever honest completeness is non-negligible (`not Negligible`). -/
public theorem not_plainAttest_typedPush_negligible
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (pStep pB : Polynomial ℕ)
    (hInst : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ (.install (eid κ) (prog κ)) s).IsQueryBounded (pStep.eval κ))
    (hAtt : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s).IsQueryBounded (pStep.eval κ))
    (hPollQ : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ᶠ κ in Filter.atTop, .toVerifier ∈ attestSched κ ++ verifySched κ →
      ∀ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ᶠ κ in Filter.atTop, .toHost ∈ attestSched κ ++ verifySched κ →
      ∀ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop,
      2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4 ≤
        pB.eval κ)
    (fuelR : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel (2 * (keyGenSched κ).length + (attestSched κ).length +
        (verifySched κ).length + 4) 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ =>
      P.acceptProb κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ)) :
    ∀ (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg)))
      (fuelI : ℕ → List Bool → ℕ),
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 AttestInput AttestOutput
          (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
          (RoutedNetR AttestOutput (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fplatQuoteWith checkEpoch).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤
            ν κ := by
  intro S fuelI hall
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    (hInst.and (hAtt.and (hPollQ.and (hS0.and (hR0.and (hpB.and hfR))))))
  let Z : Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
    fun κ z =>
      if κ₀ ≤ κ then
        optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out κ z
      else pure false
  have hZ : Z.PolyBounded (pB * (pStep + 1)) :=
    polyBounded_threshold_optForgeAttestEnv P keyGenSched attestSched verifySched
      eid prog inp out pStep pB κ₀ fun κ hκ => by
        obtain ⟨hI, hA, hP, hS, hR, hB, -⟩ := hκ₀ κ hκ
        exact ⟨hI, hA, hP, hS, hR, hB⟩
  obtain ⟨ν, hν, hbd⟩ := hall ∅ Z (pB * (pStep + 1)) hZ
  refine hacc (negligible_of_eventually_le hν (Filter.eventually_atTop.mpr ⟨κ₀, fun κ hκ => ?_⟩))
  obtain ⟨-, -, -, -, -, -, hfuel⟩ := hκ₀ κ hκ
  have hle := hbd κ []
  have hZeq : Z κ [] =
      optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out κ [] := by
    simp only [Z, hκ, ↓reduceIte]
  have hid : ucTypedPushGame (fplatQuoteWith checkEpoch).toProtocol S fuelI ⟨∅, Z, []⟩ κ =
      PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
      (fplatQuoteWith checkEpoch).toProtocol S ∅ Z κ []
      (by
        simp only [exec, hZeq]
        exact eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false checkEpoch P
          keyGenSched attestSched verifySched eid prog inp out _ S κ [])
      (fuelI κ [])
  have hZExt : ProbOracleComp.IsQueryBounded (Z κ [])
      (2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4) := by
    rw [hZeq, optForgeAttestEnv]
    exact isExtQueryBounded_forgeAttestEnv P keyGenSched attestSched verifySched
      eid prog inp out _ κ []
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, Z, []⟩) P.toProtocol (dummyAdversary 2 _ _) fuelR
      hZExt (Machine.isExtQueryBounded_id _) hfuel,
    hid, Game.advantage_pure_false, ucGame] at hle
  have hreal : (exec P.toProtocol (dummyAdversary 2 _ _) ∅ Z κ []).eval =
      P.forgeGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ)
        (optimalHostState P κ (keyGenSched κ) (attestSched κ) (verifySched κ)
          (eid κ) (prog κ) (inp κ) (out κ)) := by
    simp only [exec, hZeq]
    exact eval_exec_real_forgeAttestEnv P keyGenSched attestSched verifySched
      eid prog inp out _ κ []
  rw [hreal] at hle
  exact (acceptProb_le_forgeProb_optimalHostState P κ
    (keyGenSched κ) (attestSched κ) (verifySched κ) (eid κ) (prog κ) (inp κ) (out κ)).trans hle

end Lift

/-! ### 3. Distinct closed non-vacuous witnesses -/

private def statelessTypedPushAttestProtocol :
    PlainAttestProtocol Unit Unit Bool where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ x s :=
    match x with
    | .pollParams => pure (some (.params [true] []), s)
    | .pollQuote => pure (some (.quote [true]), s)
    | _ => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .pollVerify => pure (some (.verified true), s)
    | _ => pure (none, s)
  send0 _ s := pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private noncomputable def thirdTypedPushAttestProtocol :
    PlainAttestProtocol Unit Unit Bool where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ x s :=
    match x with
    | .pollParams => pure (some (.params [false] []), s)
    | .pollQuote => do
      let j ← ProbComp.unifFin 2
      pure (if j.val = 0 then some (.quote [false]) else none, s)
    | _ => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .pollVerify => pure (some (.verified true), s)
    | _ => pure (none, s)
  send0 _ s := pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private theorem thirdTypedPushAttestProtocol_acceptProb (κ : ℕ) :
    thirdTypedPushAttestProtocol.acceptProb κ [] [] [] [] [] [] [] = (1 / 3 : ℝ≥0) := by
  have h : thirdTypedPushAttestProtocol.acceptGame κ [] [] [] [] [] [] [] =
      (ProbComp.unifFin 2).eval.bind (fun j : Fin 3 => PMF.pure (decide (j.val = 0))) := by
    rw [PlainAttestProtocol.acceptGame]
    simp only [keyGenPrefixComp, attestTailComp, thirdTypedPushAttestProtocol, runDirectSchedTrace,
      UC.runDirectSchedTrace, UC.runDirectSched, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun j => ?_)
    fin_cases j <;> simp
  rw [PlainAttestProtocol.acceptProb, h, Game.succProbability, PMF.bind_apply,
    tsum_eq_single (0 : Fin 3)]
  · simp [ProbComp.eval_unifFin, ENNReal.toNNReal_ofNat, one_div]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp
    · simp

-- Honest-run completion at `fuelR = 29 = ucPullBridgeFuel 7 1`.
private example :
    (run (ucTypedPushSystem statelessTypedPushAttestProtocol.toProtocol
        (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Bool (fun _ => []) (fun _ => []) (fun _ => [])
          (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])) 0)
      [] 29).eval = PMF.pure (some true) := by
  rw [eval_run_honestAttestEnv_real_typedPush statelessTypedPushAttestProtocol
      (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
      (fun _ => []) (fun _ => []) 0 [] (by decide),
    PlainAttestProtocol.acceptGame]
  simp [keyGenPrefixComp, attestTailComp, statelessTypedPushAttestProtocol, runDirectSchedTrace,
    UC.runDirectSchedTrace, UC.runDirectSched]

-- Closed concrete `ucTypedPushGame` refutation on fractional `thirdTypedPushAttestProtocol`
-- (`0 < 1/3 < 1`, `eps = 1/4 < 1/3`, `fuelR = 17 = ucPullBridgeFuel 4 1`, arbitrary `S`, `fuelI`).
private example :
    0 < thirdTypedPushAttestProtocol.acceptProb 0 [] [] [] [] [] [] [] ∧
      thirdTypedPushAttestProtocol.acceptProb 0 [] [] [] [] [] [] [] < 1 ∧
      ∀ (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
          (RoutedNetQ 2 AttestInput (PlainAttestNetQ Bool))
          (RoutedNetR AttestOutput (Option Bool)))
        (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame thirdTypedPushAttestProtocol.toProtocol (dummyAdversary 2 _ _)
            (fun _ _ => 17))
          (ucTypedPushGame fplatQuote.toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by norm_num [thirdTypedPushAttestProtocol_acceptProb],
   by norm_num [thirdTypedPushAttestProtocol_acceptProb],
   fun S fuelI =>
     not_plainAttest_typedPush_indistinguishableWithin_of_lt true thirdTypedPushAttestProtocol
       (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
       (fun _ => []) (fun _ => []) S (κ := 0) (r := ()) (z := []) trivial (by decide)
       (by norm_num [thirdTypedPushAttestProtocol_acceptProb])⟩

end Cslib.Crypto.Protocols.UC.Attestation.TypedPush
