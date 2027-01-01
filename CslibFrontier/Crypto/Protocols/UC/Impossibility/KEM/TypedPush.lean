/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# `UC.TypedPush` Lift for Plain-Model UC KEM Impossibility

This module lifts the statistical call-bounded UC impossibility trade-off of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM.lean` into the statically typed three-role
push embedding `UC.TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` and `PullBridgeConcrete.lean`).

## Scope and fuel bounds

- `keyPredictEnv guess` makes at most `6` external UC queries (private coin draws inside `setup`
  and `guess` cost `0` external queries).
- Under `UC.dummyAdversary` (`tA = 1`), the sufficient pull-to-push scheduler step budget is
  `kemDummyFuel := ucPullBridgeFuel 6 1 = 25`.
- Every accepting path of `keyPredictEnv guess` under `UC.dummyAdversary` requires at least `16`
  scheduler steps before its final deciding activation (`hasMinDummyStepsFor_keyPredictEnv`), so
  any run with `fuel <= 16` decides `some true` with probability `0`
  (`eval_run_ucTypedPush_keyPredictEnv_lowFuel`). This gives a `16`-step low-fuel lower bound
  (matching the exact `HasMinDummyStepsFor` count) with zero timeout at `kemDummyFuel = 25`.
- All security lifts quantify strictly over embedded pull-model wrappers (`ucAdvComp`, `ucEnvComp`);
  arbitrary native push components are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.kemDummyFuel`: sufficient dummy-adversary scheduler fuel
  `ucPullBridgeFuel 6 1 = 25` for `keyPredictEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPush_sessionGuess`: exact output
  equivalence between `UC.TypedPush.exec` and `UC.exec` for `kemSessionGuessEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_sessionGuess_none_eq_zero`: zero
  timeout probability at `ucPullBridgeFuel 6 tA <= fuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPush_keyPredictEnv`:
  reachable-run sampling-call budget.
* `Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_maxAtom_add_typedPush_advantage`:
  quantitative `UC.TypedPush` trade-off for `toProtocol` via MAP prediction.
* `Cslib.Crypto.Protocols.UC.TypedPush.hasMinDummyStepsFor_keyPredictEnv`,
  `eval_run_ucTypedPush_keyPredictEnv_lowFuel`: `16`-step low-fuel lower bound (matching the exact
  `HasMinDummyStepsFor` count) with zero timeout at `kemDummyFuel = 25`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Sufficient pull-to-push scheduler fuel `ucPullBridgeFuel 6 1 = 25` for `keyPredictEnv` against
`UC.dummyAdversary`. -/
abbrev kemDummyFuel : ℕ := ucPullBridgeFuel 6 1

private example : kemDummyFuel = 25 := rfl

/-- Exact output-distribution equivalence between `UC.TypedPush.exec` and `UC.exec` for
`kemSessionGuessEnv` whenever `A` makes at most `tA` external queries per activation and
`ucPullBridgeFuel 6 tA <= fuel`. -/
theorem eval_exec_ucTypedPush_sessionGuess {NetQ NetR AdvQ AdvR stZ : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {tA fuel : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ ∅).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel 6 tA ≤ fuel) :
    (exec (ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ) z fuel).eval =
      (UC.exec π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval :=
  eval_exec_ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z
    (isExtQueryBounded_kemSessionGuessEnv κ z) hA hfuel

/-- Zero timeout probability for `ucTypedPushSystem` running `kemSessionGuessEnv` once
`ucPullBridgeFuel 6 tA <= fuel`. -/
theorem eval_run_ucTypedPush_sessionGuess_none_eq_zero {NetQ NetR AdvQ AdvR stZ : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {tA fuel : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ ∅).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel 6 tA ≤ fuel) :
    (run (ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ) z fuel).eval
      none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z
    (isExtQueryBounded_kemSessionGuessEnv κ z) hA hfuel

/-- Reachable-run sampling-call budget for `ucTypedPushSystem` running `keyPredictEnv guess`. -/
theorem isQueryBounded_run_ucTypedPush_keyPredictEnv {NetQ NetR : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (guess : List Bool → List Bool → List Bool)
    {κ tP tA : ℕ} (z : List Bool)
    (hπ : (π κ ∅).IsBounded tP) (hA : (A κ ∅).IsBounded tA) (fuel : ℕ) :
    (run (ucTypedPushSystem π A ∅ (keyPredictEnv guess) κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max 6 (max tA tP)) :=
  isQueryBounded_run_ucTypedPushSystem hπ hA (isQueryBounded_keyPredictEnv guess κ z) fuel

/-- Quantitative `UC.TypedPush` trade-off for `scheme.toProtocol` via MAP prediction. -/
theorem correctProb_le_maxAtom_add_typedPush_advantage {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (S : UC.ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {tS fuel : ℕ} {ε : ℝ≥0}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelR : kemDummyFuel ≤ fuel)
    (hfuelI : ucPullBridgeFuel 6 tS ≤ fuel)
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤ ε +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
            (keyPredictEnv guess) κ) z fuel).eval
          (exec (ucTypedPushSystem (fkem sampleKey).toProtocol S ∅
            (keyPredictEnv guess) κ) z fuel).eval := by
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_advantage scheme sampleKey S κ z hBound
  refine ⟨guess, ?_⟩
  dsimp only [keyPredictEnv]
  rw [eval_exec_ucTypedPush_sessionGuess scheme.toProtocol (UC.dummyAdversary 2 _ _)
      _ _ _ _ κ z (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPush_sessionGuess (fkem sampleKey).toProtocol S
      _ _ _ _ κ z hS hfuelI]
  exact hle

/-- Every accepting path of `keyPredictEnv guess` under `UC.dummyAdversary` requires at least `16`
scheduler steps before its final deciding activation. -/
theorem hasMinDummyStepsFor_keyPredictEnv (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    HasMinDummyStepsFor id (keyPredictEnv guess κ z) 16 := by
  dsimp only [keyPredictEnv, kemSessionGuessEnv, queryParty, queryAdv]
  rw [show ProbOracleComp.sample (pure () : ProbComp Unit) = pure () from rfl, pure_bind]
  refine HasMinDummyStepsFor.query_party fun _ => ?_
  refine HasMinDummyStepsFor.query_adv fun _ => ?_
  refine HasMinDummyStepsFor.query_party fun out0 => ?_
  rcases out0 with _ | (pkOut | _ | _)
  · exact trivial
  · refine HasMinDummyStepsFor.query_party fun _ => ?_
    refine HasMinDummyStepsFor.query_adv fun _ => ?_
    refine HasMinDummyStepsFor.query_party fun out1 => ?_
    rcases out1 with _ | (_ | ⟨c, k⟩ | _)
    · exact trivial
    · exact trivial
    · change bif decide (some (guess pkOut c) = some k) then (0 : ℕ) = 0 else True
      cases decide (some (guess pkOut c) = some k) <;> trivial
    · exact trivial
  · exact trivial
  · exact trivial

/-- **16-step low-fuel lower bound for `keyPredictEnv`:** at any `fuel <= 16` (matching the exact
`HasMinDummyStepsFor` count), `ucTypedPushSystem` under `UC.dummyAdversary` decides `some true`
with probability `0`, with zero timeout at `kemDummyFuel = 25`. -/
theorem eval_run_ucTypedPush_keyPredictEnv_lowFuel
    (π : UC.Protocol 2 KEMInput KEMOutput PlainKEMNetQ PlainKEMNetR)
    (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : fuel ≤ 16) :
    (run (ucTypedPushSystem π (UC.dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ) z fuel).eval
      (some true) = 0 :=
  eval_run_ucTypedPushSystem_dummy_some_eq_zero π ∅ (keyPredictEnv guess) κ z
    (hasMinDummyStepsFor_keyPredictEnv guess κ z) rfl hfuel

/-! ### Closed non-vacuous `UC.TypedPush` witnesses -/

/-- Non-vacuous `UC.TypedPush` witness: for `echoKEMScheme.toProtocol` against
`fkemUniform (fun _ => 2)` at `fuel = kemDummyFuel = 25` with any `1`-query simulator `S`, some
predictor `guess` achieves typed-push advantage at least `3/4`. -/
private example (S : UC.ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
    (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 ∅).handle q).run s) 1) :
    ∃ guess : List Bool → List Bool → List Bool,
      (3 / 4 : ℝ≥0) ≤
        Game.advantage
          (exec (ucTypedPushSystem echoKEMScheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
            (keyPredictEnv guess) 0) [] kemDummyFuel).eval
          (exec (ucTypedPushSystem (fkemUniform (fun _ => 2)).toProtocol S ∅
            (keyPredictEnv guess) 0) [] kemDummyFuel).eval := by
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_typedPush_advantage
    echoKEMScheme (fun _ => BitString.uniformBits 2) S 0 [] hS le_rfl le_rfl
    (ε := ((2 : ℝ≥0) ^ 2)⁻¹) (uniformBits_atom_le 2)
  rw [echoKEMScheme_correctProb] at hle
  refine ⟨guess, ?_⟩
  have h1 : (1 : ℝ≥0) ≤ (4 : ℝ≥0)⁻¹ +
      Game.advantage
        (exec (ucTypedPushSystem echoKEMScheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
          (keyPredictEnv guess) 0) [] kemDummyFuel).eval
        (exec (ucTypedPushSystem (fkemUniform (fun _ => 2)).toProtocol S ∅
          (keyPredictEnv guess) 0) [] kemDummyFuel).eval := by
    simpa only [show ((2 : ℝ≥0) ^ 2) = 4 by norm_num] using hle
  have h2 := tsub_le_iff_left.mpr h1
  refine le_trans (le_of_eq ?_) h2
  rw [eq_tsub_iff_add_eq_of_le (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

/-- Low-fuel witness: at `fuel = 16`, `keyPredictEnv` returns `some true` with probability `0`,
while at `fuel = kemDummyFuel = 25` its timeout probability is `0`. -/
private example (guess : List Bool → List Bool → List Bool) :
    (run (ucTypedPushSystem echoKEMScheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
      (keyPredictEnv guess) 0) [] 16).eval (some true) = 0 ∧
    (run (ucTypedPushSystem echoKEMScheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
      (keyPredictEnv guess) 0) [] kemDummyFuel).eval none = 0 := by
  refine ⟨eval_run_ucTypedPush_keyPredictEnv_lowFuel echoKEMScheme.toProtocol guess 0 [] le_rfl,
    ?_⟩
  dsimp only [keyPredictEnv]
  exact eval_run_ucTypedPush_sessionGuess_none_eq_zero echoKEMScheme.toProtocol
    (UC.dummyAdversary 2 _ _) _ _ _ _ 0 [] (Machine.isExtQueryBounded_id _) le_rfl

end Cslib.Crypto.Protocols.UC.TypedPush
