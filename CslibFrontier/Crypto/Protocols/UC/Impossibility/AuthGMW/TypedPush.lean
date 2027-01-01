/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.TypedPush
import CslibFrontier.Tactic.UpdateSimp

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC `fAuthGMW` Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative trade-offs for `fAuthGMW n cap` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`, specializing
`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/TypedPush.lean` (which also
provides the polymorphic real completion laws `eval_run_honestEnv_real_typedPush`,
`eval_run_forgeEnv_real_typedPush`, and `eval_run_mitmEnv_real_typedPush`).

## Main results

* Unconditional concrete refutations in `ucTypedPushGame` for arbitrary unbounded simulators and
  arbitrary ideal fuel schedules (via `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`):
  `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.TypedPush`:
  `not_plainAuthGMW_forge_typedPush_indistinguishableWithin_of_lt`,
  `not_plainAuthGMW_equiv_typedPush_indistinguishableWithin_of_lt`.
* Unconditional sharp asymptotic per-`(C, Z)` impossibilities with non-negligible completeness
  and eventual bounds for arbitrary unbounded simulators and arbitrary ideal fuel schedules:
  `not_plainAuthGMW_forge_typedPush_negligible`,
  `not_plainAuthGMW_equiv_typedPush_negligible`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.AuthGMW`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Crypto.Protocols.UC.AuthGMWImpossibility Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {n : ℕ} {S Msg : Type}

/-! ### 1. Concrete and sharp asymptotic `ucTypedPushGame` refutations -/

/-- Unconditional concrete `ucTypedPushGame` wire/opening impersonation refutation for arbitrary
unbounded simulators `Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainAuthGMW_forge_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (cap : ℕ → ℕ) (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : Fin n)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    {Within : ℕ → Resource → UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : peer ≠ (sc κ).target) (hpred : (sc κ).pred none = false)
    (hW : Within κ r ⟨∅, forgeEnv P sc, z⟩)
    (hfR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (sc κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fAuthGMW n cap).toProtocol Sim fuelI) Within ε :=
  MultiPartyPlain.TypedPush.not_forgeEnv_typedPush_indistinguishableWithin_of_lt
    (fAuthGMW n cap) P sc Sim
    (eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P sc peer Sim κ z hne hpred) hW hfR hlt

/-- Unconditional concrete `ucTypedPushGame` two-session MITM wire-bit equivocation refutation for
arbitrary unbounded simulators `Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainAuthGMW_equiv_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (cap : ℕ → ℕ) (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    {Within : ℕ → Resource → UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : owner ≠ target) (hb : b₁ ≠ b₀) (htB : (scB κ).target = target)
    (hpollB : (scB κ).poll = .queryOpen w) (hpredB : (scB κ).pred = hasOpenedBit b₁)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo w owner b₀ q.2)
    (hPollA : (scA κ).target = owner → WireCommittedTo w owner b₀ (scA κ).poll)
    (hW : Within κ r ⟨∅, mitmEnv P owner target scA scB, z⟩)
    (hfR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fAuthGMW n cap).toProtocol Sim fuelI) Within ε :=
  MultiPartyPlain.TypedPush.not_mitmEnv_typedPush_indistinguishableWithin_of_lt
    (fAuthGMW n cap) P hne scA scB Sim
    (eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target scA scB w b₀ b₁ Sim κ z
      hne hb htB hpollB hpredB hA hPollA) hW hfR hlt

/-- Unconditional sharp asymptotic per-`(C, Z)` statistical impossibility against `fAuthGMW n cap`
in `ucTypedPushGame` via single-session impersonation (`forgeEnv`), for arbitrary unbounded `Sim`
and arbitrary `fuelI`. -/
public theorem not_plainAuthGMW_forge_typedPush_negligible (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : ℕ → Fin n)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ᶠ κ in Filter.atTop, peer κ ≠ (sc κ).target)
    (hpred : ∀ᶠ κ in Filter.atTop, (sc κ).pred none = false)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ))
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg))) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n (AuthGMWInput n) AuthGMWOutput
          (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
          (RoutedNetR AuthGMWOutput (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fAuthGMW n cap).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  MultiPartyPlain.TypedPush.not_forgeEnv_typedPush_negligible
    (fAuthGMW n cap) P sc pInit pStep pB hInit hStep hpB fuelR fuelI hfR hacc Sim
    (by
      filter_upwards [hne, hpred] with κ h1 h2
      exact eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P sc (peer κ) Sim κ [] h1 h2)

/-- Unconditional sharp asymptotic per-`(C, Z)` statistical impossibility against `fAuthGMW n cap`
in `ucTypedPushGame` via two-session MITM wire-bit equivocation (`mitmEnv`), for arbitrary
unbounded `Sim` and arbitrary `fuelI`. -/
public theorem not_plainAuthGMW_equiv_typedPush_negligible (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ → ℕ) (b₀ b₁ : ℕ → Bool)
    (pInit pStep pB : Polynomial ℕ) (hne : owner ≠ target)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (hb : ∀ᶠ κ in Filter.atTop, b₁ κ ≠ b₀ κ)
    (htB : ∀ᶠ κ in Filter.atTop, (scB κ).target = target)
    (hpollB : ∀ᶠ κ in Filter.atTop, (scB κ).poll = .queryOpen (w κ))
    (hpredB : ∀ᶠ κ in Filter.atTop, (scB κ).pred = hasOpenedBit (b₁ κ))
    (hA : ∀ᶠ κ in Filter.atTop,
      ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo (w κ) owner (b₀ κ) q.2)
    (hPollA : ∀ᶠ κ in Filter.atTop,
      (scA κ).target = owner → WireCommittedTo (w κ) owner (b₀ κ) (scA κ).poll)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ))
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg))) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n (AuthGMWInput n) AuthGMWOutput
          (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
          (RoutedNetR AuthGMWOutput (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fAuthGMW n cap).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  MultiPartyPlain.TypedPush.not_mitmEnv_typedPush_negligible
    (fAuthGMW n cap) P hne scA scB pInit pStep pB hInitA hInitB hStepA hStepB hpB
    fuelR fuelI hfR hacc Sim
    (by
      filter_upwards [hb, htB, hpollB, hpredB, hA, hPollA] with κ h1 h2 h3 h4 h5 h6
      exact eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target scA scB (w κ)
        (b₀ κ) (b₁ κ) Sim κ [] hne h1 h2 h3 h4 h5 h6)

end Lift

/-! ### 2. Closed non-vacuous witness -/

private noncomputable def coinWireProtocol : PlainAuthGMWProtocol 2 Bool Bool where
  init _ _ := pure false
  onInput _ _ x s :=
    match x with
    | .commitInput _ _ b => pure (none, b)
    | .queryWire _ => pure (if s then some .wireReady else none, s)
    | _ => pure (none, s)
  send _ _ _ s := do
    let c ← ProbComp.uniform Bool
    pure (if s && c then some true else none, s)
  recv _ _ _ m d := pure (d || m)

private def wireSc : AuthGMWScenario 2 :=
  { preSched := []
    inputs := [(0, .commitInput 0 0 true)]
    postSched := [(0, 1)]
    target := 1
    poll := .queryWire 0
    pred := hasWireReady }

private theorem coinWireProtocol_acceptProb :
    coinWireProtocol.acceptProb 0 wireSc = (1 / 2 : ℝ≥0) := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [wireSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs,
      pure_bind]
    rw [initMap_pure_eq _ 0 false (fun _ => rfl)]
    simp only [coinWireProtocol, List.mem_finRange, ↓reduceIte, pure_bind, bind_assoc]
    update_simp
    simp only [Bool.true_and, bind_assoc, ProbComp.eval_bind]
    refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_pure _)
    cases c <;> simp [hasWireReady]
  · simp only [Game.succProbability, ProbComp.eval_uniform,
      Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Closed concrete `ucTypedPushGame` refutation on fractional `coinWireProtocol` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 17 = ucPullBridgeFuel 4 1`, arbitrary unbounded `Sim` and `fuelI`).
private example :
    0 < coinWireProtocol.acceptProb 0 wireSc ∧
      coinWireProtocol.acceptProb 0 wireSc < 1 ∧
      ∀ (Sim : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
          (RoutedNetQ 2 (AuthGMWInput 2) (PlainAuthGMWNetQ 2 Bool))
          (RoutedNetR AuthGMWOutput (Option Bool)))
        (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame coinWireProtocol.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 17))
          (ucTypedPushGame (fAuthGMW 2 fun _ => 1).toProtocol Sim fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨?_, ?_, fun Sim fuelI =>
    not_plainAuthGMW_forge_typedPush_indistinguishableWithin_of_lt (fun _ => 1) coinWireProtocol
      (fun _ => wireSc) 0 Sim (κ := 0) (r := ()) (z := []) (by decide) rfl trivial (by decide) ?_⟩
  all_goals
    rw [coinWireProtocol_acceptProb]
    norm_num

end Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.TypedPush
