/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Tactic.Negligible

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Random-Oracle Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative consistency-vs-unpredictability trade-offs for `fro` / `froDyadic` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle` into the statically
typed three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.RO.TypedPush.one_sub_le_advantage_typedPush_splitView_add_predict`:
  concrete `1 - pMax` quantitative trade-off in `ucTypedPushGame` for arbitrary unbounded
  simulators `S` and arbitrary ideal fuel schedules `fuelI` (using
  `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false` for `splitViewROEnv` and
  `eval_run_ucTypedPushSystem_some_le` for `predictROEnv`).
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.not_plainRO_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation for arbitrary unbounded simulators `S` and arbitrary ideal
  fuel schedules `fuelI`.
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.not_plainRO_typedPush_negligible`,
  `not_plainRO_typedPush_negligible_froDyadic`: asymptotic statistical impossibility at
  `C = empty` (simulators `S` and ideal fuel schedules `fuelI` fixed before `(C, Z)`) against
  `fro 2 sample` (when `fun kappa => 1 - pMax kappa` is non-negligible) and
  `froDyadic 2 Query bits` (`1 <= bits kappa` infinitely often) in `ucTypedPushGame`, with no
  `P`-call-budget hypotheses (via zero-coin 2-query `directSplitROEnv` and 1-query classical-mode
  `guessROEnv`).

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.RandomOracle.RandomOracle`. The `ucPullBridgeFuel` bounds are sufficient rather than
per-instance minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.RO.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.RO
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {Query Value S0 S1 Msg : Type}

/-! ### 1. Unconditional `ucTypedPushGame` trade-off and refutations -/

/-- **Concrete `ucTypedPushGame` quantitative trade-off**: at sufficient real fuel for
`splitViewROEnv` (which also covers `predictROEnv`), for every unbounded simulator `S` and every
ideal fuel schedule `fuelI`, the sum of `ucTypedPushGame` distinguishing advantages on
`splitViewROEnv` and `predictROEnv` against `fro 2 sample` is at least `1 - pMax`. -/
public theorem one_sub_le_advantage_typedPush_splitView_add_predict [BEq Query] [LawfulBEq Query]
    [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) {pMax : ℝ≥0}
    (hfR : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) 1 ≤ fuelR κ z)
    (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ) +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ) := by
  let gSR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ
  let gSI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ
  let gPR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, predictROEnv P preSched midSched q, z⟩ κ
  let gPI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, predictROEnv P preSched midSched q, z⟩ κ
  have hsplitId : gSI = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fro 2 sample).toProtocol S ∅
      (splitViewROEnv P preSched midSched q) κ z
      (eval_exec_fro_splitViewROEnv_eq_pure_false sample P preSched midSched q S κ z) (fuelI κ z)
  have hsplitAdv :
      Game.advantage gSR gSI = splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ) := by
    rw [show gSR = ucGame P.toProtocol (dummyAdversary 2 _ _)
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_splitViewROEnv P preSched midSched q κ z)
          (Machine.isExtQueryBounded_id _) hfR,
      hsplitId, Game.advantage_pure_false, ucGame, eval_exec_real_splitViewROEnv, splitDisagreeProb]
  have hpredReal : gPR = splitAgreeGame P κ (preSched κ) (midSched κ) (q κ) := by
    rw [show gPR = ucGame P.toProtocol (dummyAdversary 2 _ _)
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_predictROEnv P preSched midSched q κ z)
          (Machine.isExtQueryBounded_id _) ((ucPullBridgeFuel_mono (by omega) le_rfl).trans hfR),
      ucGame, eval_exec_real_predictROEnv]
  have hpredId : Game.succProbability gPI ≤ pMax := by
    refine (Game.succProbability_mono ?_).trans
      (succProbability_exec_fro_predictROEnv_le sample P preSched midSched q S κ z hpMax)
    rw [show gPI true = (run (ucTypedPushSystem (fro 2 sample).toProtocol S ∅
          (predictROEnv P preSched midSched q) κ) z (fuelI κ z)).eval (some true) from
        eval_typedPushGame_true _ z (fuelI κ z)]
    exact eval_run_ucTypedPushSystem_some_le (fro 2 sample).toProtocol S ∅
      (predictROEnv P preSched midSched q) κ z (fuelI κ z) true
  have hpred :
      splitAgreeProb P κ (preSched κ) (midSched κ) (q κ) ≤ pMax + Game.advantage gPR gPI := by
    rw [splitAgreeProb, ← hpredReal]
    exact (Game.succProbability_le_add_of_advantage_le (g₀ := gPR) (g₁ := gPI) le_rfl).trans
      (add_le_add hpredId le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = splitAgreeProb P κ (preSched κ) (midSched κ) (q κ) +
        splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ)).symm
    _ ≤ (pMax + Game.advantage gPR gPI) + Game.advantage gSR gSI := add_le_add hpred hsplitAdv.ge
    _ = Game.advantage gSR gSI + Game.advantage gPR gPI + pMax := by ring

/-- Concrete `ucTypedPushGame` statistical refutation: on any test class `Within` admitting
`splitViewROEnv` at `(kappa, rSplit, z)` and `predictROEnv` at `(kappa, rPred, z)` with sufficient
real fuel, no simulator `S` (even unbounded) and no ideal fuel schedule `fuelI` achieves
`eps kappa rSplit + eps kappa rPred + pMax < 1`. -/
public theorem not_plainRO_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {rSplit rPred : Resource} {z : List Bool} {pMax : ℝ≥0}
    (hWSplit : Within κ rSplit ⟨∅, splitViewROEnv P preSched midSched q, z⟩)
    (hWPred : Within κ rPred ⟨∅, predictROEnv P preSched midSched q, z⟩)
    (hfR : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) 1 ≤ fuelR κ z)
    (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax)
    (hlt : ε κ rSplit + ε κ rPred + pMax < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI) Within ε := fun hInd => by
  have h1 := hInd κ rSplit _ hWSplit
  have h2 := hInd κ rPred _ hWPred
  have htr := tsub_le_iff_right.mp
    (one_sub_le_advantage_typedPush_splitView_add_predict sample P preSched midSched q S
      fuelR fuelI κ z hfR hpMax)
  exact not_lt_of_ge (htr.trans (add_le_add (add_le_add h1 h2) le_rfl)) hlt

private theorem one_sub_le_advantage_typedPush_directSplit_add_guess [BEq Query] [LawfulBEq Query]
    [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) {pMax : ℝ≥0}
    (hfR : ucPullBridgeFuel 2 1 ≤ fuelR κ z)
    (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, directSplitROEnv q, z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, directSplitROEnv q, z⟩ κ) +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, guessROEnv q (party0OutMode P q), z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, guessROEnv q (party0OutMode P q), z⟩ κ) := by
  let gSR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, directSplitROEnv q, z⟩ κ
  let gSI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, directSplitROEnv q, z⟩ κ
  let gGR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, guessROEnv q (party0OutMode P q), z⟩ κ
  let gGI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, guessROEnv q (party0OutMode P q), z⟩ κ
  have hsplitId : gSI = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fro 2 sample).toProtocol S ∅
      (directSplitROEnv q) κ z
      (eval_exec_fro_directSplitROEnv_eq_pure_false sample q S κ z) (fuelI κ z)
  have hsplitAdv : Game.advantage gSR gSI = splitDisagreeProb P κ [] [] (q κ) := by
    rw [show gSR = ucGame P.toProtocol (dummyAdversary 2 _ _) ⟨∅, directSplitROEnv q, z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_directSplitROEnv (Value := Value) (Msg := Msg) q κ z)
          (Machine.isExtQueryBounded_id _) hfR,
      hsplitId, Game.advantage_pure_false, ucGame, eval_exec_real_directSplitROEnv,
      splitDisagreeProb]
  have hguessReal : splitAgreeProb P κ [] [] (q κ) ≤ Game.succProbability gGR := by
    rw [show gGR = ucGame P.toProtocol (dummyAdversary 2 _ _)
          ⟨∅, guessROEnv q (party0OutMode P q), z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_guessROEnv (Msg := Msg) q (party0OutMode P q) κ z)
          (Machine.isExtQueryBounded_id _) ((ucPullBridgeFuel_mono (by omega) le_rfl).trans hfR),
      ucGame]
    rw [splitAgreeProb, splitAgreeGame]
    exact succProbability_optionAgree_le_of_forall_le (party0Out P κ [] (q κ))
      (party1Out P κ [] [] (q κ)) _ fun v =>
      (succProbability_party0Out_eq_some_le_mode P q κ v).trans_eq <|
        congrArg Game.succProbability (eval_exec_real_guessROEnv P q _ κ z).symm
  have hguessId : Game.succProbability gGI ≤ pMax := by
    refine (Game.succProbability_mono ?_).trans
      (succProbability_exec_fro_guessROEnv_le sample q (party0OutMode P q) S κ z hpMax)
    rw [show gGI true = (run (ucTypedPushSystem (fro 2 sample).toProtocol S ∅
          (guessROEnv q (party0OutMode P q)) κ) z (fuelI κ z)).eval (some true) from
        eval_typedPushGame_true _ z (fuelI κ z)]
    exact eval_run_ucTypedPushSystem_some_le (fro 2 sample).toProtocol S ∅
      (guessROEnv q (party0OutMode P q)) κ z (fuelI κ z) true
  have hguess : splitAgreeProb P κ [] [] (q κ) ≤ pMax + Game.advantage gGR gGI :=
    hguessReal.trans <|
      (Game.succProbability_le_add_of_advantage_le (g₀ := gGR) (g₁ := gGI) le_rfl).trans
        (add_le_add hguessId le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = splitAgreeProb P κ [] [] (q κ) + splitDisagreeProb P κ [] [] (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ [] [] (q κ)).symm
    _ ≤ (pMax + Game.advantage gGR gGI) + Game.advantage gSR gSI := add_le_add hguess hsplitAdv.ge
    _ = Game.advantage gSR gSI + Game.advantage gGR gGI + pMax := by ring

/-- Asymptotic statistical impossibility in `ucTypedPushGame` at `C = empty`: for every unbounded
simulator `S` and arbitrary ideal fuel schedule `fuelI` (fixed before `(C, Z)`), no
polynomial-query-bounded environment class admits negligible distinguishing advantage against
`fro 2 sample` whenever `fun kappa => 1 - pMax kappa` is non-negligible (no call-budget
hypotheses on `P`). -/
public theorem not_plainRO_typedPush_negligible [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (q : ℕ → Query)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel 2 1 ≤ fuelR κ [])
    (pMax : ℕ → ℝ≥0)
    (hpMax : ∀ᶠ κ in Filter.atTop, ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax κ)
    (hgap : ¬ Negligible (fun κ => 1 - pMax κ))
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 Query Value
          (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fro 2 sample).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  classical
  intro hall
  obtain ⟨ν₁, hν₁, hbd₁⟩ := hall ∅ (directSplitROEnv q) (2 : Polynomial ℕ) fun κ z => by
    simpa only [Polynomial.eval_ofNat] using
      isQueryBounded_directSplitROEnv (Value := Value) (Msg := Msg) q κ z
  obtain ⟨ν₂, hν₂, hbd₂⟩ := hall ∅ (guessROEnv q (party0OutMode P q)) (1 : Polynomial ℕ)
    fun κ z => by
      simpa only [Polynomial.eval_one] using
        isQueryBounded_guessROEnv (Msg := Msg) q (party0OutMode P q) κ z
  have hle : (fun κ => 1 - pMax κ) ≤ᶠ[Filter.atTop] (fun κ => ν₁ κ + ν₂ κ) := by
    filter_upwards [hfR, hpMax] with κ hfuel hpm
    exact (one_sub_le_advantage_typedPush_directSplit_add_guess sample P q S fuelR fuelI κ []
      hfuel hpm).trans (add_le_add (hbd₁ κ []) (hbd₂ κ []))
  exact hgap (by negligible eventually hle)

/-- Sharp asymptotic statistical impossibility in `ucTypedPushGame` at `C = empty` (simulators
`S` and ideal fuel schedules `fuelI` fixed before `(C, Z)`) against `froDyadic 2 Query bits`
whenever `1 <= bits kappa` infinitely often (exact negation `bits kappa = 0` eventually makes
`froDyadic` eventually deterministic and constant `0`). -/
public theorem not_plainRO_typedPush_negligible_froDyadic [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (P : TwoPartyPlainProtocol Query ℕ S0 S1 Msg) (q : ℕ → Query)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel 2 1 ≤ fuelR κ [])
    (hbits : ∃ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (S : ExecAdversary 2 Query ℕ Query ℕ
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR ℕ (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 Query ℕ
          (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR ℕ (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (froDyadic 2 Query bits).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  not_plainRO_typedPush_negligible (fun κ _ => dyadicSample bits κ) P q fuelR fuelI hfR
    (fun κ => ((2 : ℝ≥0) ^ bits κ)⁻¹)
    (Filter.Eventually.of_forall fun κ y => dyadicSample_eval_toNNReal_le bits κ y)
    (not_negligible_one_sub_inv_two_pow bits hbits) S

end Lift

/-! ### 2. Closed non-vacuous witnesses -/

-- Closed concrete `ucTypedPushGame` refutation on `constZeroROProtocol` against 1-bit `froDyadic`
-- at `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary unbounded `S` and `fuelI`.
private example :
    ∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
        (RoutedNetQ 2 Unit (TwoPartyPlainNetQ Unit)) (RoutedNetR ℕ (Option Unit)))
      (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame (constZeroROProtocol Unit).toProtocol (dummyAdversary 2 _ _)
            (fun _ _ => 9))
          (ucTypedPushGame (froDyadic 2 Unit (fun _ => 1)).toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) := fun S fuelI =>
  not_plainRO_typedPush_indistinguishableWithin_of_lt (fun κ _ => dyadicSample (fun _ => 1) κ)
    (constZeroROProtocol Unit) (fun _ => []) (fun _ => []) (fun _ => ()) S
    (κ := 0) (rSplit := ()) (rPred := ()) (z := []) (pMax := (1 / 2 : ℝ≥0))
    trivial trivial (by decide)
    (fun y => (dyadicSample_eval_toNNReal_le (fun _ => 1) 0 y).trans (by norm_num))
    (by norm_num)

-- Closed concrete `ucTypedPushGame` refutation on `halfConstROProtocol` against 3-bit `froDyadic`
-- at `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary unbounded `S` and `fuelI`.
private example :
    ∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
        (RoutedNetQ 2 Unit (TwoPartyPlainNetQ Unit)) (RoutedNetR ℕ (Option Unit)))
      (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame (halfConstROProtocol Unit).toProtocol (dummyAdversary 2 _ _)
            (fun _ _ => 9))
          (ucTypedPushGame (froDyadic 2 Unit (fun _ => 3)).toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := fun S fuelI =>
  not_plainRO_typedPush_indistinguishableWithin_of_lt (fun κ _ => dyadicSample (fun _ => 3) κ)
    (halfConstROProtocol Unit) (fun _ => []) (fun _ => []) (fun _ => ()) S
    (κ := 0) (rSplit := ()) (rPred := ()) (z := []) (pMax := (1 / 8 : ℝ≥0))
    trivial trivial (by decide)
    (fun y => (dyadicSample_eval_toNNReal_le (fun _ => 3) 0 y).trans (by norm_num))
    (by norm_num)

-- Closed asymptotic `ucTypedPushGame` impossibility witness on `constZeroROProtocol` against 1-bit
-- `froDyadic` at `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary unbounded `S` and `fuelI`.
private example :
    ∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
        (RoutedNetQ 2 Unit (TwoPartyPlainNetQ Unit)) (RoutedNetR ℕ (Option Unit)))
      (fuelI : ℕ → List Bool → ℕ),
      ¬ ∀ (C : Finset (Fin 2))
          (Z : Environment 2 Unit ℕ
            (RoutedNetQ 2 Unit (TwoPartyPlainNetQ Unit)) (RoutedNetR ℕ (Option Unit)))
          (pZ : Polynomial ℕ), Z.PolyBounded pZ →
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
            ∀ κ z, Game.advantage
              (ucTypedPushGame (constZeroROProtocol Unit).toProtocol (dummyAdversary 2 _ _)
                (fun _ _ => 9) ⟨C, Z, z⟩ κ)
              (ucTypedPushGame (froDyadic 2 Unit (fun _ => 1)).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤
              ν κ := fun S fuelI =>
  not_plainRO_typedPush_negligible_froDyadic (fun _ => 1) (constZeroROProtocol Unit) (fun _ => ())
    (fun _ _ => 9) fuelI (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently S

end Cslib.Crypto.Protocols.UC.RO.TypedPush
