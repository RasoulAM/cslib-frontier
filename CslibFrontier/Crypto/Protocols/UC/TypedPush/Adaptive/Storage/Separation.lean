/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Game.Eval

/-!
# Unconditional `≥ 1 / 2` `.nonErasing` Coin-Exposure Separation in `UC.TypedPush.Adaptive`

This module derives the exact `11`-step real scheduler-fuel threshold and the unconditional
ideal-side `≤ 1 / 2` upper bound and `≥ 1 / 2` distinguishing advantage separation for
`UC.otpReal.withWriteOnce .nonErasing` vs. `UC.otpIdeal.withWriteOnce .nonErasing` against
`UC.otpSepEnv` in `adaptiveTypedPushSystem`, directly via the adaptive pull-bridge transfer lemmas
in `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`:

* `eval_run_adaptiveTypedPushSystem_otpSep_real`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: deterministic timeout
  (`PMF.pure none`, success probability `0`) for `fuel < 11` and deterministic acceptance
  (`PMF.pure (some true)`, success probability `1`) for `11 ≤ fuel`, via
  `eval_run_adaptiveTypedPushSystem_dummy_eq_none` and
  `eval_run_adaptiveTypedPushSystem_of_cost`.
* `succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half`,
  `advantage_adaptiveTypedPushSystem_otpSep_ge_half`: ideal success probability at most `1 / 2`
  against every unbounded simulator and every ideal fuel, via
  `eval_run_adaptiveTypedPushSystem_some_le` and `UC.succProbability_otpSep_ideal_le_half`, giving
  `≥ 1 / 2` separation.

## Model and scope

All theorems are original library infrastructure (no cited theorem) in the wrapper-only,
fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`) and pull-bridge wrappers (`adaptiveAdvComp`, `adaptiveEnvComp`); under
`.nonErasing`, `UC.adaptiveRouter` populates `CorruptionReport.history`. No PPT or Word-RAM claim
is made.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpSep_real`: exact
  `11`-step real `Option Bool` execution law against `UC.otpSepEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: exact real success-probability
  threshold at `11` scheduler steps.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half`
  and `advantage_adaptiveTypedPushSystem_otpSep_ge_half`: unconditional `≤ 1 / 2` ideal-side bound
  and `≥ 1 / 2` coin-exposure separation under `.nonErasing`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- **Exact `11`-step real execution law for `otpSepEnv`:** running `otpReal.withWriteOnce
.nonErasing` with the empty-initial-corruption adaptive dummy adversary against `otpSepEnv` times
out deterministically for every `fuel < 11` and outputs `some true` deterministically for every
`11 ≤ fuel`. -/
theorem eval_run_adaptiveTypedPushSystem_otpSep_real (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval =
      if fuel < 11 then PMF.pure none else PMF.pure (some true) := by
  split_ifs with hf
  · refine eval_run_adaptiveTypedPushSystem_dummy_eq_none .adaptive
      (UC.otpReal.withWriteOnce .nonErasing) (fun _ => ∅) UC.otpSepEnv κ z (k := 10) ?_
      (by omega)
    exact fun _ _ _ _ => rfl
  · have hZ : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
        (UC.otpSepEnv κ z) 10 := by
      dsimp only [UC.otpSepEnv]
      exact (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    have hA : ∀ q s, ProbOracleComp.IsQueryBounded
        (((UC.adaptiveDummyAdversary (n := 2) (In := Bool) (Out := Bool)
          (View := UC.WriteOnceView Bool Bool Unit) (fun _ => ∅) Unit Unit).machine κ).handle q
          |>.run s) 1 := fun q s => by
      have h := (UC.adaptiveDummyAdversary_polyBounded (n := 2) (In := Bool) (Out := Bool)
        (View := UC.WriteOnceView Bool Bool Unit) (fun _ => ∅) Unit Unit κ).2 q s
      rw [Polynomial.eval_one] at h
      exact h.of_le fun q' => by cases q' <;> simp
    have hpull : (UC.adaptiveExec .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ z).eval =
        PMF.pure true :=
      Game.succProbability_eq_one_iff.mp (UC.succProbability_otpSep_real_eq_one κ z)
    rw [eval_run_adaptiveTypedPushSystem_of_cost .adaptive (UC.otpReal.withWriteOnce .nonErasing)
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ z hZ hA (by omega),
      hpull, PMF.pure_map]

/-- For `11 ≤ fuel`, `otpSepEnv` accepts `otpReal.withWriteOnce .nonErasing` with probability
`1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : 11 ≤ fuel) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 1 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel,
    ite_eq_right (not_lt_of_ge hf), PMF.pure_map]
  simp [Game.succProbability]

/-- For `fuel < 11`, `otpSepEnv` times out and `exec` returns `false` with probability `1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 11) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 0 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel, ite_eq_left hf,
    PMF.pure_map]
  simp [Game.succProbability]

/-- **Unconditional ideal-side upper bound for ALL simulators and ALL ideal fuels:** against
`otpIdeal.withWriteOnce .nonErasing`, every simulator `S` (even computationally unbounded, with no
query or polynomial bound) and every ideal scheduler fuel `fuel : ℕ` achieves success probability
at most `1 / 2` on `otpSepEnv`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half
    (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit))) (fuel : ℕ) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ) z fuel).eval ≤ 1 / 2 := by
  have hle := eval_run_adaptiveTypedPushSystem_some_le .adaptive
    (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ z fuel true
  rw [← ENNReal.coe_le_coe]
  refine le_trans ?_ ((ENNReal.coe_le_coe.mpr
    (UC.succProbability_otpSep_ideal_le_half κ z S)))
  simp only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [eval_exec, PMF.map_apply]
  refine (le_of_eq ?_).trans hle
  rw [tsum_eq_single (some true)]
  · simp
  · intro a ha
    cases a with
    | none => simp
    | some b => cases b <;> simp_all

/-- **Unconditional `≥ 1 / 2` coin-exposure separation in `adaptiveTypedPushSystem`:** under
`withWriteOnce .nonErasing`, `otpSepEnv` achieves distinguishing advantage at least `1 / 2` at any
real fuel `f₁ ≥ 11` against *every* simulator `S` (unbounded) and *every* ideal fuel `f₂ : ℕ`. -/
theorem advantage_adaptiveTypedPushSystem_otpSep_ge_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit)))
    {f₁ : ℕ} (hf₁ : 11 ≤ f₁) (f₂ : ℕ) :
    1 / 2 ≤ Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z f₁).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing)
        S UC.otpSepEnv κ) z f₂).eval := by
  have h1 := succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one κ z hf₁
  have h2 := succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half κ z S f₂
  have h2R : (Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
      (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ) z f₂).eval : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [← NNReal.coe_le_coe, Game.coe_advantage, h1, NNReal.coe_one, abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith

end Cslib.Crypto.Protocols.UC.TypedPush
