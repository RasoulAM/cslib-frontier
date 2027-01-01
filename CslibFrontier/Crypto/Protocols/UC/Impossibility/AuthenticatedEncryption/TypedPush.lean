/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC AE Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative trade-offs for `fae` / `faeFixedLen` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption` into the statically typed
three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.AE.TypedPush.eval_run_honestAEEnv_real_typedPush`: exact completion
  law for `honestAEEnv` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel (2 * (preSched kappa).length + 2 * (postSched kappa).length + 2) 1`.
* `Cslib.Crypto.Protocols.UC.AE.TypedPush.eval_run_forgeAEEnv_real_typedPush`: exact real
  completion law for `forgeAEEnv` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel ((preSched kappa).length + (postSched kappa).length + 1) 1`.
* `Cslib.Crypto.Protocols.UC.AE.TypedPush.eval_run_forgeAEEnv_ideal_typedPush_eq`: exact ideal
  `PMF.pure (some false)` completion law against `fae validMsg` at sufficient fuel
  `ucPullBridgeFuel ((preSched kappa).length + (postSched kappa).length + 1) tS` (where `run`
  distinguishes timeout `none` from `some false`).
* `Cslib.Crypto.Protocols.UC.AE.TypedPush.not_plainAE_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation for arbitrary unbounded simulators `S` and arbitrary ideal
  fuel schedules `fuelI`, using unconditional `false`-output transfer
  (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`).
* `Cslib.Crypto.Protocols.UC.AE.TypedPush.not_plainAE_typedPush_negligible`: asymptotic per-`(C,
  Z)` impossibility against `fae validMsg` in `ucTypedPushGame`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.AuthenticatedEncryption`. The `ucPullBridgeFuel` bounds are sufficient rather than
per-instance minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.AE.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.AE
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {S0 S1 Msg : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestAEEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (2 * (preSched kappa).length + 2 * (postSched kappa).length + 2) 1 <= fuelR`. -/
public theorem eval_run_honestAEEnv_real_typedPush (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (preSched κ).length + 2 * (postSched κ).length + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAEEnv Msg preSched postSched msg) κ) z fuelR).eval =
      (P.acceptGame κ (preSched κ) (postSched κ) (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestAEEnv Msg preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestAEEnv]

/-- Exact real `C = empty` completion law for `forgeAEEnv` in `ucTypedPushSystem` at sufficient
fuel `ucPullBridgeFuel ((preSched kappa).length + (postSched kappa).length + 1) 1 <= fuelR`. -/
public theorem eval_run_forgeAEEnv_real_typedPush (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAEEnv P preSched postSched msg) κ) z fuelR).eval =
      (P.acceptGame κ (preSched κ) (postSched κ) (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_forgeAEEnv P preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeAEEnv]

/-- Exact ideal `C = empty` completion law for `forgeAEEnv` against `fae validMsg` with a
`tS`-external-query-bounded simulator `S` (required here because `run` distinguishes timeout `none`
from `some false`). -/
public theorem eval_run_forgeAEEnv_ideal_typedPush_eq (validMsg : ℕ → List Bool → Bool)
    (P : PlainAEProtocol S0 S1 Msg) (preSched postSched : ℕ → List AERelayDir)
    (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fae validMsg).toProtocol S ∅
        (forgeAEEnv P preSched postSched msg) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem (fae validMsg).toProtocol S ∅ _ κ z
      (isExtQueryBounded_forgeAEEnv P preSched postSched msg κ z) hS hfuelI,
    eval_exec_fae_forgeAEEnv_eq_pure_false, PMF.pure_map]

/-! ### 2. Concrete and asymptotic `ucTypedPushGame` refutations -/

/-- Concrete `ucTypedPushGame` statistical refutation: on any test class `Within` admitting
`forgeAEEnv` at `(kappa, r, z)` with sufficient real fuel, no simulator `S` (even unbounded) and no
ideal fuel schedule `fuelI` achieves error `eps kappa r < P.acceptProb kappa (preSched kappa)
(postSched kappa) (msg kappa)`. -/
public theorem not_plainAE_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨∅, forgeAEEnv P preSched postSched msg, z⟩)
    (hfR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fae validMsg).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fae validMsg).toProtocol S fuelI
      ⟨∅, forgeAEEnv P preSched postSched msg, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fae validMsg).toProtocol S ∅
      (forgeAEEnv P preSched postSched msg) κ z
      (eval_exec_fae_forgeAEEnv_eq_pure_false validMsg P preSched postSched msg S κ z) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeAEEnv P preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, eval_exec_real_forgeAEEnv] at hbd
  exact not_lt_of_ge hbd hlt

/-- Asymptotic per-`(C, Z)` statistical impossibility in `ucTypedPushGame`: for every unbounded
simulator `S` and arbitrary ideal fuel schedule `fuelI`, no polynomial-query-bounded environment
class admits negligible distinguishing advantage against `fae validMsg`. -/
public theorem not_plainAE_typedPush_negligible
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ s, (P.onInput0 κ (.send (msg κ)) s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ [])
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ))
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 AEInput AEOutput
          (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fae validMsg).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (forgeAEEnv P preSched postSched msg) (p0 + pB * (pStep + 1))
    (fun κ z => (isQueryBounded_forgeAEEnv P preSched postSched msg κ z
      (h0 κ) (hIn0 κ) (hS0 κ) (hR0 κ)).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ)) _)
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, hfuel, h2⟩ := (hacc.and (hfR.and hsmall)).exists
  have hle := hbd κ []
  have hid : ucTypedPushGame (fae validMsg).toProtocol S fuelI
      ⟨∅, forgeAEEnv P preSched postSched msg, []⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fae validMsg).toProtocol S ∅
      (forgeAEEnv P preSched postSched msg) κ []
      (eval_exec_fae_forgeAEEnv_eq_pure_false validMsg P preSched postSched msg S κ []) (fuelI κ [])
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, []⟩) P.toProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeAEEnv P preSched postSched msg κ [])
      (Machine.isExtQueryBounded_id _) hfuel,
    hid, Game.advantage_pure_false, ucGame, eval_exec_real_forgeAEEnv] at hle
  exact not_lt_of_ge (h1.trans hle) h2

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private def plainForwardAEProtocol :
    PlainAEProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, some m)
    | .poll => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .poll => pure (s.map fun m => .received (some m), none)
    | .send _ => pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

private noncomputable def halfAEProtocol :
    PlainAEProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, some m)
    | .poll => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .poll => pure (s.map fun m => .received (some m), none)
    | .send _ => pure (none, s)
  send0 _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

open Cslib.Probability in
private theorem halfAEProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    halfAEProtocol.acceptProb κ [] [.toRecv] m = (1 / 2 : ℝ≥0) := by
  rw [PlainAEProtocol.acceptProb, PlainAEProtocol.acceptGame]
  have h : (ProbComp.eval do
      let s0 ← halfAEProtocol.init0 κ
      let s1 ← halfAEProtocol.init1 κ
      let (s0, s1) ← runDirectSched halfAEProtocol κ [] s0 s1
      let (_, s0) ← halfAEProtocol.onInput0 κ (.send m) s0
      let (_, s1) ← runDirectSched halfAEProtocol κ [.toRecv] s0 s1
      let (out, _) ← halfAEProtocol.onInput1 κ .poll s1
      pure (decide (out = some (.received (some m))))) =
      (ProbComp.uniform Bool).eval := by
    simp only [halfAEProtocol, runDirectSched, UC.runDirectSched, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp
  rw [h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion at `fuelR = 17 = ucPullBridgeFuel 4 1`.
private example :
    (run (ucTypedPushSystem plainForwardAEProtocol.toProtocol
        (dummyAdversary 2 _ _) ∅
        (honestAEEnv (List Bool) (fun _ => []) (fun _ => [.toRecv]) (fun _ => [])) 0)
      [] 17).eval = PMF.pure (some true) := by
  rw [eval_run_honestAEEnv_real_typedPush plainForwardAEProtocol
      (fun _ => []) (fun _ => [.toRecv]) (fun _ => []) 0 [] (by decide)]
  rw [PlainAEProtocol.acceptGame]
  simp [plainForwardAEProtocol, runDirectSched, UC.runDirectSched]

-- Closed concrete `ucTypedPushGame` refutation on fractional `halfAEProtocol` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary simulator `S` and `fuelI`).
private example :
    0 < halfAEProtocol.acceptProb 0 [] [.toRecv] [] ∧
      halfAEProtocol.acceptProb 0 [] [.toRecv] [] < 1 ∧
      ∀ (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
          (RoutedNetQ 2 AEInput (PlainAENetQ (List Bool)))
          (RoutedNetR AEOutput (Option (List Bool))))
        (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame halfAEProtocol.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 9))
          (ucTypedPushGame faeFixedLen.toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by rw [halfAEProtocol_acceptProb]; norm_num,
   by rw [halfAEProtocol_acceptProb]; norm_num,
   fun S fuelI =>
     not_plainAE_typedPush_indistinguishableWithin_of_lt _ halfAEProtocol
       (fun _ => []) (fun _ => [.toRecv]) (fun κ => List.replicate κ false) S
       (κ := 0) (r := ()) (z := []) trivial (by decide)
       (by rw [halfAEProtocol_acceptProb]; norm_num)⟩

end Cslib.Crypto.Protocols.UC.AE.TypedPush
