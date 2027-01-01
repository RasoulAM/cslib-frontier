/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Real
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Polymorphic Typed-Push (`UC.TypedPush`) Lift of Plain-Model Impossibility

This module lifts the `(In Out : Type)`-polymorphic plain-model unauthenticated-network UC
impossibility engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain.lean`) into
the embedded three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`).

## Main results

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.TypedPush.eval_run_honestEnv_real_typedPush`,
  `eval_run_forgeEnv_real_typedPush`, `eval_run_mitmEnv_real_typedPush`: exact real completion laws
  in `ucTypedPushSystem` at sufficient `ucPullBridgeFuel`.
* `not_forgeEnv_typedPush_indistinguishableWithin_of_lt`,
  `not_mitmEnv_typedPush_indistinguishableWithin_of_lt`,
  `not_forgeEnv_typedPush_negligible`, `not_mitmEnv_typedPush_negligible`: unconditional concrete
  and sharp asymptotic `ucTypedPushGame` refutations for arbitrary unbounded simulators and
  arbitrary ideal fuel schedules.
-/

namespace Cslib.Crypto.Protocols.UC.MultiPartyPlain.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {n : ℕ} {In Out BackQ BackR S Msg : Type}

/-! ### 1. Sufficient-fuel real `run` equivalences in `ucTypedPushSystem` -/

/-- Exact real `C = empty` completion law for `honestEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (sc kappa).queryBound 1 <= fuelR`. -/
public theorem eval_run_honestEnv_real_typedPush (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (honestEnv Msg sc) κ) z fuelR).eval =
      (P.acceptGame κ (sc κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_honestEnv Msg sc κ z) (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestEnv]

/-- Exact real `C = empty` completion law for `forgeEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (sc kappa).queryBound 1 <= fuelR`. -/
public theorem eval_run_forgeEnv_real_typedPush (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (forgeEnv P sc) κ) z fuelR).eval =
      (P.acceptGame κ (sc κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_forgeEnv P sc κ z) (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeEnv]

/-- Exact real `C = empty` completion law for `mitmEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel ((scA kappa).queryBound + (scB kappa).queryBound) 1 <= fuelR`. -/
public theorem eval_run_mitmEnv_real_typedPush (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (mitmEnv P owner target scA scB) κ) z fuelR).eval =
      ((P.acceptGame κ (scA κ)).bind fun a =>
        (P.acceptGame κ (scB κ)).bind fun b => PMF.pure (a && b)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_mitmEnv P owner target scA scB κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_mitmEnv P hne]

/-! ### 2. Concrete and sharp asymptotic `ucTypedPushGame` refutations -/

/-- Generic concrete `ucTypedPushGame` refutation from pull-model real success probability and
ideal `PMF.pure false` at arbitrary ideal fuel schedules `fuelI`. -/
private theorem not_typedPush_indistinguishableWithin_of_pull {Resource : Type*}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    {Within : ℕ → Resource → UCTest n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource}
    {Z : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))}
    {z : List Bool} {b : ℕ} {realProb : ℝ≥0}
    (hExt : ProbOracleComp.IsQueryBounded (Z κ z) b)
    (hfR : ucPullBridgeFuel b 1 ≤ fuelR κ z)
    (hReal : Game.succProbability (exec P.toProtocol (dummyAdversary n _ _) ∅ Z κ z).eval =
      realProb)
    (hIdeal : (exec F.toProtocol Sim ∅ Z κ z).eval = PMF.pure false)
    (hW : Within κ r ⟨∅, Z, z⟩) (hlt : ε κ r < realProb) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame F.toProtocol Sim fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame F.toProtocol Sim fuelI ⟨∅, Z, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false F.toProtocol Sim ∅
      Z κ z hIdeal (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      hExt (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, hReal] at hbd
  exact not_lt_of_ge hbd hlt

/-- Generic sharp asymptotic per-`(C, Z)` `ucTypedPushGame` refutation from eventual call bounds,
sufficient real fuel, non-negligible real acceptance, and eventual ideal `PMF.pure false`. -/
private theorem not_typedPush_negligible_of_eventually_pull
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (Z : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (q : Polynomial ℕ) (bExt : ℕ → ℕ) (f : ℕ → ℝ≥0) (fuelR fuelI : ℕ → List Bool → ℕ)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (hq : ∀ᶠ κ in Filter.atTop, ∀ z, OracleComp.IsQueryBounded (Z κ z) (q.eval κ))
    (hExt : ∀ κ, ProbOracleComp.IsQueryBounded (Z κ []) (bExt κ))
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (bExt κ) 1 ≤ fuelR κ [])
    (hReal : ∀ κ, Game.succProbability (exec P.toProtocol (dummyAdversary n _ _) ∅ Z κ []).eval =
      f κ)
    (hIdeal : ∀ᶠ κ in Filter.atTop, (exec F.toProtocol Sim ∅ Z κ []).eval = PMF.pure false)
    (hf : ¬ Negligible f) :
    ¬ ∀ (C : Finset (Fin n))
        (Z' : Environment n In Out
          (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
        (pZ : Polynomial ℕ), Z'.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z', z⟩ κ)
            (ucTypedPushGame F.toProtocol Sim fuelI ⟨C, Z', z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp hq
  let Z' : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) :=
    fun κ z => if κ₀ ≤ κ then Z κ z else pure false
  have hZ' : Z'.PolyBounded q := fun κ z => by
    by_cases h : κ₀ ≤ κ
    · simpa only [Z', h, ↓reduceIte] using hκ₀ κ h z
    · simp only [Z', h, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  obtain ⟨ν, hν, hbd⟩ := hall ∅ Z' q hZ'
  refine hf (negligible_of_eventually_le hν ?_)
  filter_upwards [Filter.eventually_ge_atTop κ₀, hfR, hIdeal] with κ hge hfuel hidPull
  have hle := hbd κ []
  have hExt' : ProbOracleComp.IsQueryBounded (Z' κ []) (bExt κ) := by
    simpa only [Z', hge, ↓reduceIte] using hExt κ
  have hid' : (exec F.toProtocol Sim ∅ Z' κ []).eval = PMF.pure false := by
    simpa only [exec, Z', hge, ↓reduceIte] using hidPull
  have hidPush : ucTypedPushGame F.toProtocol Sim fuelI ⟨∅, Z', []⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false F.toProtocol Sim ∅
      Z' κ [] hid' (fuelI κ [])
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, []⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      hExt' (Machine.isExtQueryBounded_id _) hfuel,
    hidPush, Game.advantage_pure_false, ucGame] at hle
  have hreal' : Game.succProbability
      (exec P.toProtocol (dummyAdversary n _ _) ∅ Z' κ []).eval = f κ := by
    simpa only [exec, Z', hge, ↓reduceIte] using hReal κ
  exact hreal' ▸ hle

/-- Concrete `ucTypedPushGame` refutation via `forgeEnv`. -/
public theorem not_forgeEnv_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    {Within : ℕ → Resource → UCTest n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hIdeal : (exec F.toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false)
    (hW : Within κ r ⟨∅, forgeEnv P sc, z⟩)
    (hfR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (sc κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame F.toProtocol Sim fuelI) Within ε :=
  not_typedPush_indistinguishableWithin_of_pull F P Sim
    (isExtQueryBounded_forgeEnv P sc κ z) hfR
    (congrArg Game.succProbability (eval_exec_real_forgeEnv P sc κ z)) hIdeal hW hlt

/-- Concrete `ucTypedPushGame` refutation via two-session `mitmEnv`. -/
public theorem not_mitmEnv_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    {Within : ℕ → Resource → UCTest n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hIdeal : (exec F.toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval = PMF.pure false)
    (hW : Within κ r ⟨∅, mitmEnv P owner target scA scB, z⟩)
    (hfR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame F.toProtocol Sim fuelI) Within ε :=
  not_typedPush_indistinguishableWithin_of_pull F P Sim
    (isExtQueryBounded_mitmEnv P owner target scA scB κ z) hfR
    (succProbability_exec_real_mitmEnv P hne scA scB κ z) hIdeal hW hlt

/-- Sharp asymptotic per-`(C, Z)` `ucTypedPushGame` refutation via `forgeEnv`. -/
public theorem not_forgeEnv_typedPush_negligible
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out) (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ))
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (hIdeal : ∀ᶠ κ in Filter.atTop,
      (exec F.toProtocol Sim ∅ (forgeEnv P sc) κ []).eval = PMF.pure false) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n In Out
          (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame F.toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  not_typedPush_negligible_of_eventually_pull F P (forgeEnv P sc)
    (Polynomial.C (n - 1) * pInit + pB * (pStep + 1)) (fun κ => (sc κ).queryBound)
    (fun κ => P.acceptProb κ (sc κ)) fuelR fuelI Sim
    (by
      filter_upwards [hInit, hStep, hpB] with κ hi hs hb z
      exact (isQueryBounded_forgeEnv P sc κ z hi hs).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
    (fun κ => isExtQueryBounded_forgeEnv P sc κ []) hfR
    (fun κ => congrArg Game.succProbability (eval_exec_real_forgeEnv P sc κ [])) hIdeal hacc

/-- Sharp asymptotic per-`(C, Z)` `ucTypedPushGame` refutation via two-session `mitmEnv`. -/
public theorem not_mitmEnv_typedPush_negligible
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : ℕ → PlainNetScenario n In Out)
    (pInit pStep pB : Polynomial ℕ)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ))
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (hIdeal : ∀ᶠ κ in Filter.atTop,
      (exec F.toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ []).eval = PMF.pure false) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n In Out
          (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame F.toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  not_typedPush_negligible_of_eventually_pull F P (mitmEnv P owner target scA scB)
    (2 * (Polynomial.C (n - 1) * pInit) + pB * (pStep + 1))
    (fun κ => (scA κ).queryBound + (scB κ).queryBound)
    (fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) fuelR fuelI Sim
    (by
      filter_upwards [hInitA, hInitB, hStepA, hStepB, hpB] with κ hiA hiB hsA hsB hpb z
      exact (isQueryBounded_mitmEnv P owner target scA scB κ z hiA hiB hsA hsB).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hpb) _)
    (fun κ => isExtQueryBounded_mitmEnv P owner target scA scB κ []) hfR
    (fun κ => succProbability_exec_real_mitmEnv P hne scA scB κ []) hIdeal hacc

end Lift

end Cslib.Crypto.Protocols.UC.MultiPartyPlain.TypedPush
