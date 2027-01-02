/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushOfBC.Budgets
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Statically Typed Push-Bridge Lift of Reactive SFE over Explicit-Broadcast GMW

Original library formalization (no cited external theorem; intermediate step toward `#1212`,
`#5285`, and `#5293`) lifting `reactiveSFEProtocolOfBC` and `reactiveSFESimOfBC`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/ReactiveSFE/OfBC.lean`) into the
statically typed three-role pull-to-push embedding `UC.TypedPush.ucTypedPushSystem` with separate
real/ideal scheduler-fuel thresholds, using the `κ`-independent query/call budgets, tightness,
single-query fuel-gap sharpness, and single-party latch environment re-exported from
`TypedPushOfBC.Budgets`.

## Model and scope

* **Embedded pull bridge (not native push or ITM UC, `#5285`).** All theorems quantify strictly
  over `ucProtoComp`, `ucAdvComp`, and `ucEnvComp` inside `ucTypedPushSystem`. Native
  `PushComponent`/`EnvComponent` parties, adaptive corruptions, multi-session execution, and
  equivalence with interactive Turing machine UC [Canetti2020] are out of scope.
* **Inherited synchronous barriers and local hybrids (`#1212`).** `_of_syncBarrier` marks the
  retained monolithic `AuthGMWNetQ.finalizeWire` barrier (direct `i ∈ Cset` branching, implicit
  `mpGMWPairLinIn` relay) and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barrier of
  `authGMWHybridWordOfBC`, over local (non-global) ideal slot-`0` `fMultiBCWord`, slot-`1`
  `fMultiHComWord`, and pairwise `fHComMulWord` with zero computational hardness assumptions.
  Neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` is proved.
* **Tight hypotheses and `IsPPT` scope (`#5293`).** Hybrid-hop equality, pointwise advantage, exact
  `Cset = ∅ ∨ Cset = Finset.univ` equalities, `Game.IndistinguishableWithin`, and standalone
  `Computational.Close` hold for all `n : ℕ` (including `n = 0`) with no PPT, steadiness, or
  `HasPolyRequestCost` premise; `Close` needs `PolynomiallyBounded (reactiveSFECap n cfg C)` only
  when `Cset ≠ ∅` and `Cset ≠ Finset.univ`. `RuntimeBudget` (via `ucTypedPushSampled`, uncapped,
  reply-cap floor `0`, bounding only `(Z, draw)`), `Profile.execCut` (with `HasPolyRequestCost`),
  and closed `IsPPT` fix constant `n ≥ 1` (`[NeZero n]`); the first two inherit
  `SteadyAdversaryAdmissible` (`dummyAdversary` has direct witnesses). Closed `IsPPT encBool` laws
  need no steadiness (binary `cfg.maxRounds` on the real side; unary on the ideal side, no separate
  `F` computability premise) and transfer distributions via `isPPT_typedPush_of_eq` (wrapping
  `IsPPT.congr`), not a TM compilation of the scheduler. Explicit `bZ`, `tA` avoid inflating fuel by
  encoded request lengths and supply the uniform bound absent from `AdversaryRequestCostBounded`.
* **Direct library entry points (not re-wrapped).** Combine `reactiveSFEProtocolOfBC_isBounded` (or
  `reactiveSFESimOfBC_isBounded` with `fReactiveSFE_polyBounded`) with
  `TypedPush.isQueryBounded_run_ucTypedPushSystem` for real/dummy-ideal sampling budgets,
  `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero` for zero-timeout completion,
  `corruptSet_empty_or_univ_of_le_one` for `n ≤ 1`, and `Computational.Close.of_eval_eq` on exact
  equalities. Generic 1-query real `4`-vs-`5` sharpness is reused from `UC.TypedPush.Concrete`
  (`pushProbeEnv`, `advantage_ucTypedPushGame_pushProbeEnv`).
* **Honest completion and mismatch scope.** `eval_run_reactiveSFEOfBCLatch1_honest_complete` gives
  2-round stateful completion, exact real weighted threshold `181`, and sufficient ideal threshold
  `353` for the single-party (`n = 1`, `Cset = ∅`) 1-bit latch (all `κ`, `b₀`, `b₁`, `z`; not
  general `n ≥ 2` circuits). `advantage_reactiveSFEOfBCLatch1_mismatch_eq_one` shows `hCeval` is
  essential: any `F` disagreeing on round `0` or `1` gives advantage `1` against every simulator
  (no query bound) and every `fuelI` whenever `181 ≤ fuelR`.

## Main results

In `Cslib.Crypto.Protocols.UC` (all public definitions are re-exported from
`TypedPushOfBC.Budgets`):

* Statistical and concrete lifts: `advantage_reactiveSFEOfBC_typedPush_eq_authGMWWordOfBC`,
  `advantage_reactiveSFEOfBC_typedPush_dummy_le_of_syncBarrier`,
  `advantage_reactiveSFEOfBC_typedPush_compSim_le_of_syncBarrier`,
  `eval_exec_reactiveSFEOfBC_typedPush_dummy_eq_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfBC_typedPush_eq_of_empty_or_univ`,
  `reactiveSFEOfBC_typedPush_dummy_indistinguishableWithin_of_syncBarrier`,
  `reactiveSFEOfBC_typedPush_indistinguishableWithin_of_syncBarrier`,
  `close_reactiveSFEOfBC_typedPush_dummy_of_syncBarrier`,
  `close_reactiveSFEOfBC_typedPush_of_syncBarrier`.
* `RuntimeBudget`, `Profile.execCut`, and closed `IsPPT` lifts:
  `isPPT_real_exec_reactiveSFEOfBC_typedPush_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfBC_typedPush_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfBC_dummy_typedPush_of_cost`,
  `reactiveSFEOfBC_typedPush_runtime_dummy_of_syncBarrier`,
  `reactiveSFEOfBC_typedPush_runtime_of_syncBarrier`,
  `reactiveSFEOfBC_typedPush_execCut_dummy_of_syncBarrier`,
  `reactiveSFEOfBC_typedPush_execCut_of_syncBarrier`.
* Honest completion and mismatch separation: `eval_exec_reactiveSFEOfBCLatch1_eq_true`,
  `eval_run_reactiveSFEOfBCLatch1_honest_complete`,
  `advantage_reactiveSFEOfBCLatch1_mismatch_eq_one`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.3:
  single-token activation, UC emulation, and composition context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party Boolean-circuit evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.TypedPush hiding exec run
open scoped NNReal

/-! ### 1. Hybrid-hop, pointwise, exact-regime, and concrete `ucTypedPushGame` lifts -/

section StatisticalLifts

variable (n : ℕ) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}

section Pointwise

variable (κ : ℕ)
  (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
include hCeval

/-- Exact pointwise hybrid-hop advantage transfer in `ucTypedPushSystem` (all `n : ℕ`, single `κ`):
reduces `reactiveSFEProtocolOfBC` against `fReactiveSFE` to `authGMWWordProtocolOfBC` against
`fAuthGMWWord` with `reactiveSFEHybrid` and `A` absorbed (query bound
`max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)`). -/
theorem advantage_reactiveSFEOfBC_typedPush_eq_authGMWWordOfBC
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuelR fuelI subFuelR subFuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI)
    (hsubR : ucPullBridgeFuel
      (max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)) 1 ≤ subFuelR)
    (hsubI : ucPullBridgeFuel (max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ))
      (authGMWSimWordOfBCExtBudget n Cset) ≤ subFuelI) :
    let Zsub := absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)
    let cap := reactiveSFECap n cfg C
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ)
          z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
          (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z fuelI).eval =
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (authGMWWordProtocolOfBC n cap)
          (dummyAdversary n _ _) Cset Zsub κ) z subFuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fAuthGMWWord n cap).toProtocol
          (authGMWSimWordOfBC n cap) Cset Zsub κ) z subFuelI).eval := by
  intro Zsub cap
  have hZsub : ProbOracleComp.IsQueryBounded (Zsub κ z)
      (max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)) :=
    isExtQueryBounded_absorbHybrid (isBounded_reactiveSFEHybrid n cfg C κ Cset).isExtQueryBounded
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem _ (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z hZ
      (hA.comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset)) hfuelI,
    eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) Cset Zsub κ z hZsub
      (Machine.isExtQueryBounded_id _) hsubR,
    eval_exec_ucTypedPushSystem _ (authGMWSimWordOfBC n cap) Cset Zsub κ z hZsub
      (authGMWSimWordOfBC_isExtQueryBounded n cap κ Cset) hsubI]
  exact advantage_reactiveSFECompose_compSim_eq n cfg C (authGMWWordProtocolOfBC n cap)
    (authGMWSimWordOfBC n cap) κ hCeval A Cset Z z

/-- Intermediate synchronous-barrier `#1212` step (embedded `ucTypedPushSystem`, local hybrids, not
ITM UC [Canetti2020]): pointwise dummy-adversary advantage bound at a single `κ` (all `n : ℕ`). -/
theorem advantage_reactiveSFEOfBC_typedPush_dummy_le_of_syncBarrier (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n)))
    (z : List Bool) {bZ fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C)
          (dummyAdversary n _ _) Cset Z κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
          (reactiveSFESimOfBC n cfg C) Cset Z κ) z fuelI).eval ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) Cset Z κ z hZ
        (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem _ (reactiveSFESimOfBC n cfg C) Cset Z κ z hZ
      (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset) hfuelI]
  exact advantage_reactiveSFEOfBC_dummy_le n cfg C κ hCeval Cset Z z

/-- Intermediate synchronous-barrier `#1212` step (embedded `ucTypedPushSystem`, local hybrids, not
ITM UC [Canetti2020]): pointwise general-adversary advantage bound at a single `κ` (all `n : ℕ`). -/
theorem advantage_reactiveSFEOfBC_typedPush_compSim_le_of_syncBarrier
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ)
          z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
          (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z fuelI).eval ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem _ (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z hZ
      (hA.comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset)) hfuelI]
  exact advantage_reactiveSFEOfBC_compSim_le n cfg C κ hCeval A Cset Z z

/-- Exact zero-error dummy-adversary `PMF Bool` equality in `ucTypedPushSystem` for `Cset = ∅` or
`Cset = Finset.univ` (all `n : ℕ`; pair with `corruptSet_empty_or_univ_of_le_one` for `n ≤ 1`). -/
theorem eval_exec_reactiveSFEOfBC_typedPush_dummy_eq_of_empty_or_univ
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n)))
    (z : List Bool) {bZ fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C)
        (dummyAdversary n _ _) Cset Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
        (reactiveSFESimOfBC n cfg C) Cset Z κ) z fuelI).eval := by
  have hle := advantage_reactiveSFEOfBC_typedPush_dummy_le_of_syncBarrier n cfg C κ hCeval
    Cset Z z hZ hfuelR hfuelI
  rcases hCset with rfl | rfl <;>
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin, Nat.sub_self, zero_mul,
      mul_zero, Nat.cast_zero] at hle <;>
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)

/-- Exact zero-error general-adversary `PMF Bool` equality in `ucTypedPushSystem` for `Cset = ∅` or
`Cset = Finset.univ` (all `n : ℕ`; pair with `corruptSet_empty_or_univ_of_le_one` for `n ≤ 1`). -/
theorem eval_exec_reactiveSFEOfBC_typedPush_eq_of_empty_or_univ
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ)
        z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem _ (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z hZ
      (hA.comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset)) hfuelI]
  exact eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ n cfg C κ hCeval A hCset Z z

end Pointwise

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
include hCeval

/-- Intermediate synchronous-barrier `#1212` step: concrete dummy-adversary
`Game.IndistinguishableWithin` in `ucTypedPushGame` over arbitrary `{Resource : Type*}` and
`Within` with error `authGMWWordErr n (reactiveSFECap n cfg C) κ` (all `n : ℕ`, no PPT premise). -/
theorem reactiveSFEOfBC_typedPush_dummy_indistinguishableWithin_of_syncBarrier {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test → ∃ bZ,
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
      ucPullBridgeFuel bZ 1 ≤ fuelR κ test.aux ∧
      ucPullBridgeFuel bZ (reactiveSFESimOfBCExtBudget n test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveSFEProtocolOfBC n cfg C) (dummyAdversary n _ _) fuelR)
      (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol (reactiveSFESimOfBC n cfg C) fuelI)
      Within (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => (advantage_reactiveSFEOfBC_dummy_le n cfg C κ (hCeval κ) t.corrupted t.env
      t.aux).trans (corruptErr_le_authGMWWordErr _ t.corrupted κ))
    (fun κ r t hw => let ⟨bZ, hZ, hfR, _⟩ := hsuff κ r t hw
      ⟨bZ, 1, hZ, Machine.isExtQueryBounded_id _, hfR⟩)
    (fun κ r t hw => let ⟨bZ, hZ, _, hfI⟩ := hsuff κ r t hw
      ⟨bZ, _, hZ, reactiveSFESimOfBC_isExtQueryBounded n cfg C κ t.corrupted, hfI⟩)

/-- Intermediate synchronous-barrier `#1212` step: concrete general-adversary
`Game.IndistinguishableWithin` in `ucTypedPushGame` over arbitrary `{Resource : Type*}` and
`Within` with per-test external-query bounds on `Z` and `A` (all `n : ℕ`, no PPT/steadiness). -/
theorem reactiveSFEOfBC_typedPush_indistinguishableWithin_of_syncBarrier {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
      (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuelR κ test.aux ∧
      ucPullBridgeFuel bZ (tA * reactiveSFESimOfBCExtBudget n test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveSFEProtocolOfBC n cfg C) A fuelR)
      (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBC n cfg C) A) fuelI)
      Within (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => (advantage_reactiveSFEOfBC_compSim_le n cfg C κ (hCeval κ) A t.corrupted t.env
      t.aux).trans (corruptErr_le_authGMWWordErr _ t.corrupted κ))
    (fun κ r t hw => let ⟨bZ, tA, hZ, hA, hfR, _⟩ := hsuff κ r t hw
      ⟨bZ, tA, hZ, hA, hfR⟩)
    (fun κ r t hw => let ⟨bZ, _, hZ, hA, _, hfI⟩ := hsuff κ r t hw
      ⟨bZ, _, hZ, hA.comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ t.corrupted), hfI⟩)

/-- Intermediate synchronous-barrier `#1212` step: standalone `Computational.Close` for
`dummyAdversary` vs. `reactiveSFESimOfBC` (all `n : ℕ`, no PPT/`[NeZero n]`/`HasPolyRequestCost`;
`PolynomiallyBounded` capacity needed only when `Cset ≠ ∅` and `Cset ≠ Finset.univ`). -/
theorem close_reactiveSFEOfBC_typedPush_dummy_of_syncBarrier (Cset : Finset (Fin n))
    (hcap : Cset ≠ ∅ → Cset ≠ Finset.univ → PolynomiallyBounded (reactiveSFECap n cfg C))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n)))
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C)
        (dummyAdversary n _ _) Cset Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
        (reactiveSFESimOfBC n cfg C) Cset Z κ) z (fuelI κ z)) := by
  by_cases h0 : Cset = ∅ ∨ Cset = Finset.univ
  · exact Computational.Close.of_eval_eq fun κ z =>
      eval_exec_reactiveSFEOfBC_typedPush_dummy_eq_of_empty_or_univ n cfg C κ (hCeval κ) h0 Z z
        (hZ κ z) (hfuelR κ z) (hfuelI κ z)
  · obtain ⟨hne, hnu⟩ := not_or.mp h0
    exact typedPush_of_close_two_fuel (fun draw _ =>
      negligible_of_le (negligible_authGMWWordErr n (hcap hne hnu)) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          (advantage_reactiveSFEOfBC_dummy_le n cfg C κ (hCeval κ) Cset Z z).trans
            (corruptErr_le_authGMWWordErr _ Cset κ))
      hZ (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset) hfuelR hfuelI

/-- Intermediate synchronous-barrier `#1212` step: standalone `Computational.Close` for any
external-query-bounded `A` vs. `compSim (reactiveSFESimOfBC n cfg C) A` (all `n : ℕ`, no PPT,
steadiness, `[NeZero n]`, or `HasPolyRequestCost`; capacity bound only if `Cset` is proper
nonempty). -/
theorem close_reactiveSFEOfBC_typedPush_of_syncBarrier (Cset : Finset (Fin n))
    (hcap : Cset ≠ ∅ → Cset ≠ Finset.univ → PolynomiallyBounded (reactiveSFECap n cfg C))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hA : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ)
        z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z (fuelI κ z)) := by
  by_cases h0 : Cset = ∅ ∨ Cset = Finset.univ
  · exact Computational.Close.of_eval_eq fun κ z =>
      eval_exec_reactiveSFEOfBC_typedPush_eq_of_empty_or_univ n cfg C κ (hCeval κ) A h0 Z z
        (hZ κ z) (hA κ) (hfuelR κ z) (hfuelI κ z)
  · obtain ⟨hne, hnu⟩ := not_or.mp h0
    exact typedPush_of_close_two_fuel (fun draw _ =>
      negligible_of_le (negligible_authGMWWordErr n (hcap hne hnu)) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          (advantage_reactiveSFEOfBC_compSim_le n cfg C κ (hCeval κ) A Cset Z z).trans
            (corruptErr_le_authGMWWordErr _ Cset κ))
      hZ hA (fun κ => (hA κ).comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset))
      hfuelR hfuelI

end StatisticalLifts

/-! ### 2. `RuntimeBudget`, `Profile.execCut`, and closed strict-PPT output-law lifts -/

section ComputationalLifts

/-- Uniform closed strict-PPT output law for fueled real `ucTypedPushSystem` runs of
`reactiveSFEProtocolOfBC` (binary `cfg.maxRounds`, no steadiness, real-only fuel). Transferred
distributionally via `isPPT_typedPush_of_eq`, not a Turing-machine compilation of the scheduler. -/
theorem isPPT_real_exec_reactiveSFEOfBC_typedPush_of_cost (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCRealNetPort n) ctl A)
    (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuelR : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ) z (fuelR κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_reactiveSFEOfBC_of_cost n C hR hwS hwI hC hA hcostA Cset hZ hcostZ)
    hZq hAq hfuelR

section Unary

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hR hwS hwI hC hCeval

/-- Uniform closed strict-PPT output law for fueled ideal `ucTypedPushSystem` runs of `fReactiveSFE`
with `compSim (reactiveSFESimOfBC n cfg C) A` (no steadiness, no separate `F` computability premise,
ideal-only fuel). Transferred via `isPPT_typedPush_of_eq`, not a scheduler compilation. -/
theorem isPPT_ideal_exec_reactiveSFEOfBC_typedPush_of_cost {AdvQ AdvR : Type}
    {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCRealNetPort n) ctl A)
    (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z (fuelI κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_reactiveSFEOfBC_of_cost n C hR hwS hwI hC hCeval hA hcostA Cset hZ hcostZ)
    hZq (fun κ => (hAq κ).comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset)) hfuelI

/-- Uniform closed strict-PPT output law for fueled ideal `ucTypedPushSystem` runs of `fReactiveSFE`
with the direct dummy-adversary simulator `reactiveSFESimOfBC n cfg C` (no `compSim`, no separate
`F` computability premise, ideal-only fuel). Transferred via `isPPT_typedPush_of_eq`. -/
theorem isPPT_ideal_exec_reactiveSFEOfBC_dummy_typedPush_of_cost (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) (reactiveSFEOfBCRealNetPort n))
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) (reactiveSFEOfBCRealNetPort n) Z)
    {bZ fuelI : ℕ → List Bool → ℕ} (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (reactiveSFESimOfBC n cfg C) Cset Z κ) z (fuelI κ z)) :=
  let ⟨hD, hDs⟩ := reactiveSFEOfBCSource_eligible_dummy n
  isPPT_typedPush_of_eq
    ((isPPT_ideal_exec_reactiveSFEOfBC_of_cost n C hR hwS hwI hC hCeval hD hDs.requestCostBounded
      Cset hZ hcostZ).congr fun κ z => by rw [exec_compSim, absorbAdversary_dummy])
    hZq (fun κ => reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset) hfuelI

/-- Intermediate synchronous-barrier `#1212` step (uncapped `RuntimeBudget` target, reply-cap floor
`0`, bounding only `(Z, draw)`): lifts `reactiveSFEOfBC_dummy_concreteWitness_of_syncBarrier` into
`ucTypedPushSystem`, requiring query and fuel bounds only on `(draw κ).eval.support`. -/
theorem reactiveSFEOfBC_typedPush_runtime_dummy_of_syncBarrier :
    let ctl := reactiveSFEOfBCRealNetPort n
    let D := dummyAdversary n (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))
    (reactiveSFERuntimeTarget n ctl).adversary (reactiveSFESimOfBC n cfg C) ∧
      ∀ κ b Cset Z draw, (reactiveSFEOfBCRuntimeSource n ctl).tester κ b D Cset Z draw →
        (reactiveSFERuntimeTarget n ctl).tester κ b (reactiveSFESimOfBC n cfg C) Cset Z draw ∧
          ∀ {bZ fuelR fuelI : List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuelR z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI z) →
            Game.advantage
              (ucTypedPushSampled (reactiveSFEProtocolOfBC n cfg C) D Cset Z (fun _ => fuelR)
                draw κ)
              (ucTypedPushSampled (fReactiveSFE n cfg F).toProtocol (reactiveSFESimOfBC n cfg C)
                Cset Z (fun _ => fuelI) draw κ) ≤
              authGMWWordErr n (reactiveSFECap n cfg C) κ := by
  have hw := reactiveSFEOfBC_dummy_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval
  refine ⟨hw.eligible, fun κ b Cset Z draw ht => ⟨hw.carry κ b Cset Z draw ht,
    fun hZq hfR hfI => ?_⟩⟩
  rw [ucTypedPushSampled_eq_sampled _ (dummyAdversary n _ _) Cset Z _ draw
        (Machine.isExtQueryBounded_id _) (fun z hz => ⟨_, hZq z hz, hfR z hz⟩),
    ucTypedPushSampled_eq_sampled _ (reactiveSFESimOfBC n cfg C) Cset Z _ draw
      (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset) (fun z hz => ⟨_, hZq z hz, hfI z hz⟩)]
  exact hw.bound κ b Cset Z draw ht

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`, uncapped
`RuntimeBudget` target, reply-cap floor `0`, bounding only `(Z, draw)`): lifts
`reactiveSFEOfBC_concreteWitness_of_syncBarrier` into `ucTypedPushSystem`, requiring environment
query and fuel bounds only on `(draw κ).eval.support`. -/
theorem reactiveSFEOfBC_typedPush_runtime_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBCSource n ctl).Eligible ctl A) :
    (reactiveSFERuntimeTarget n ctl).adversary (compSim (reactiveSFESimOfBC n cfg C) A) ∧
      ∀ κ b Cset Z draw, (reactiveSFEOfBCRuntimeSource n ctl).tester κ b A Cset Z draw →
        (reactiveSFERuntimeTarget n ctl).tester κ b
            (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z draw ∧
          ∀ {tA : ℕ} {bZ fuelR fuelI : List Bool → ℕ}, (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI z) →
            Game.advantage
              (ucTypedPushSampled (reactiveSFEProtocolOfBC n cfg C) A Cset Z (fun _ => fuelR)
                draw κ)
              (ucTypedPushSampled (fReactiveSFE n cfg F).toProtocol
                (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z (fun _ => fuelI) draw κ) ≤
              authGMWWordErr n (reactiveSFECap n cfg C) κ := by
  have hw := reactiveSFEOfBC_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA
  refine ⟨hw.eligible, fun κ b Cset Z draw ht => ⟨hw.carry κ b Cset Z draw ht,
    fun hAq hZq hfR hfI => ?_⟩⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z _ draw hAq (fun z hz => ⟨_, hZq z hz, hfR z hz⟩),
    ucTypedPushSampled_eq_sampled _ (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z _ draw
      (hAq.comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset))
      (fun z hz => ⟨_, hZq z hz, hfI z hz⟩)]
  exact hw.bound κ b Cset Z draw ht

/-- Intermediate synchronous-barrier `#1212` step (embedded `ucTypedPushSystem`,
`HasPolyRequestCost` environments, not ITM UC [Canetti2020]): lifts
`reactiveSFEOfBC_execCut_dummy_witness_of_syncBarrier` into `Profile.execCut` of `fReactiveSFE` with
separate real/ideal fuels. -/
theorem reactiveSFEOfBC_typedPush_execCut_dummy_of_syncBarrier :
    let ctl := reactiveSFEOfBCRealNetPort n
    let tgt := Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol
    let D := dummyAdversary n (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))
    tgt.Eligible ctl (reactiveSFESimOfBC n cfg C) ∧
      ∀ (Cset : Finset (Fin n)) Z,
        (reactiveSFEOfBCExecCutSource n ctl).Tests (reactiveSFEPartyPort n) ctl D Cset Z →
        tgt.Tests (reactiveSFEPartyPort n) ctl (reactiveSFESimOfBC n cfg C) Cset Z ∧
          ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) D Cset Z κ) z (fuelR κ z))
              (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
                (reactiveSFESimOfBC n cfg C) Cset Z κ) z (fuelI κ z)) := by
  let h := reactiveSFEOfBC_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hC hCeval
  exact ⟨h.eligible, fun Cset Z hZ => ⟨h.carry Cset Z hZ, fun hZq hfR hfI =>
    typedPush_of_close_two_fuel (h.close Cset Z hZ) hZq (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset) hfR hfI⟩⟩

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`,
`HasPolyRequestCost` environments, embedded `ucTypedPushSystem`, not ITM UC [Canetti2020]): lifts
`reactiveSFEOfBC_execCut_witness_of_syncBarrier` into `Profile.execCut` of `fReactiveSFE` with
separate real/ideal fuels, fixing `compSim (reactiveSFESimOfBC n cfg C) A` before `Cset` and `Z`. -/
theorem reactiveSFEOfBC_typedPush_execCut_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBCExecCutSource n ctl).Eligible ctl A) :
    let tgt := Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol
    tgt.Eligible ctl (compSim (reactiveSFESimOfBC n cfg C) A) ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR),
        (reactiveSFEOfBCExecCutSource n ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z →
        tgt.Tests (reactiveSFEPartyPort n) ctl (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z ∧
          ∀ {tA : ℕ → ℕ} {bZ fuelR fuelI : ℕ → List Bool → ℕ},
            (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z)
              (tA κ * reactiveSFESimOfBCExtBudget n Cset) ≤ fuelI κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ) z (fuelR κ z))
              (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
                (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z (fuelI κ z)) := by
  have hw := reactiveSFEOfBC_execCut_witness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA
  exact ⟨hw.eligible, fun Cset Z hZ => ⟨hw.carry Cset Z hZ, fun hAq hZq hfR hfI =>
    typedPush_of_close_two_fuel (hw.close Cset Z hZ) hZq hAq
      (fun κ => (hAq κ).comp (reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Cset)) hfR hfI⟩⟩

end Unary

end ComputationalLifts

/-! ### 3. Single-party 2-round stateful honest completion and `hCeval` separation -/

section Latch1

private abbrev Latch1Q := RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1)
private abbrev Latch1R := RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1)
private abbrev Latch1Spec := execSpec 1 ReactiveSFEInput (SFEOutput (List Bool)) Latch1Q Latch1R
private abbrev latch1Proto :=
  reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit

private abbrev latch1Send (qs : List (AuthGMWNetQ 1)) (k : ProbOracleComp Latch1Spec Bool) :
    ProbOracleComp Latch1Spec Bool :=
  qs.foldr (fun q acc => queryAdv (.inr (.inr (.inr (.outer (.step q))))) >>= fun _ => acc) k

private def latch1OkQ : AuthGMWNetQ 1 → Bool
  | .startWire _ _ (.gate (.and _ _)) | .finalizeWire _ (.gate (.and _ _)) => false
  | .initZero _ | .finishInputShare _ _ | .startOpen _ _ _ | .finalizeOpen _ _
  | .startWire _ _ _ | .finalizeWire _ _ => true | _ => false

private def latch1Const {α : Type} (a : α) : ProbOracleComp (AuthGMWBCSubSpec 1) α → Prop
  | .pure x => x = a | .liftBind (.inl _) _ => False
  | .liftBind (.inr _) k => ∀ r, latch1Const a (k r)

private abbrev latch1M (κ : ℕ) := corruptRouter (∅ : Finset (Fin 1))
  (compose (reactiveSFEHybrid 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit)
    (authGMWWordProtocolOfBC 1 (fun _ => 16)) κ ∅)

private def latch1Pure : ProbComp Bool → Bool | .pure b => b | _ => false

private def latch1OkProg : ProbOracleComp Latch1Spec Bool → Prop
  | .pure _ => True | .liftBind (.inl _) _ => False
  | .liftBind (.inr (.inl _)) k => ∀ o, latch1OkProg (k o)
  | .liftBind (.inr (.inr (.inr (.inr (.inr (.outer (.step q))))))) k =>
    latch1OkQ q = true ∧ ∀ r, latch1OkProg (k r) | .liftBind (.inr (.inr _)) _ => False

open AuthGMWWordState AuthGMWBCKey AuthGMWBCWordState AuthGMWNetQ Finset PubState Bool List in
private theorem latch1_net_const (q) (hq : latch1OkQ q = true) (st : AuthGMWBCWordState 1) :
    ∃ st', ∀ k, latch1Const (.ack, st') (authGMWBCNetHandle k 16 ∅ (.step q) st) := by
  rcases q with i | ⟨i, w, o | (_ | _ | _ | _)⟩ | ⟨i, w⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | ⟨w, o | (_ | _ | _ | _)⟩ | ⟨i, w, r⟩ | _ | ⟨w, r⟩ | _ <;> cases hq
  all_goals dsimp only [authGMWBCNetHandle, bcKey, sender, valid, recordAt, record]
  all_goals simp only [actor?, localState, PubState.get, pure_bind, netHandleWord, netInitZero,
    netStartWire, netFinishInput, netFinalizeWire, partyCanFinalize, netStartOpen, netFinalizeOpen,
    wireOpAsInput, wireOpAsAnd, mpGMWGateOpen, authGMWForPeers, authGMWQueryPairAllPeers,
    notMem_empty, not_false_eq_true, _root_.true_and, ne_eq, not_true_eq_false, ↓reduceIte,
    ↓reduceDIte, show ∀ a b : Fin 1, (a = b) = True from fun a b => eq_true (Subsingleton.elim a b),
    finRange_succ, finRange_zero, map_nil, foldlM_cons, foldlM_nil, Option.isSome_none]
  all_goals split_ifs <;> (try simp only [show ∀ x : AuthGMWNetR × HybridState 1,
      liftAuthGMWSubs (n := 1) (pure x) = pure x from fun _ => rfl, pure_bind]) <;>
    (try contradiction) <;> (try split_ifs) <;> (try dsimp only) <;>
    try first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ => rfl⟩ | exact ⟨_, fun _ _ _ => rfl⟩
  rcases (st.party i).wireCmdAt 16 w with _ | (_ | _) <;>
    first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ => rfl⟩

private theorem latch1_prog_kappa (p : ProbOracleComp Latch1Spec Bool) (hp : latch1OkProg p) h st :
    ∃ b, ∀ k s, ∃ t, (latch1M k).runFrom p (h, (st, s)) = pure (b, t) := by
  let rec hrunC {k} {a : AuthGMWNetR × AuthGMWBCWordState 1} (q) (hq : latch1Const a q) (s) :
      ∃ s', (hetSessionRouter ∅ fun j => authGMWBCSubFamily 1 (fun _ => 16) j k ∅).runFrom
        (liftHetMultiParty (q >>= fun y => pure ((Sum.inl y.1 : AuthGMWBCCompNetR 1), y.2))) s =
        pure ((Sum.inl a.1, a.2), s') := match q, hq with
    | .pure _, hq => ⟨s, hq ▸ rfl⟩ | .liftBind (.inl _) _, hq => hq.elim
    | .liftBind (.inr ⟨⟨0, _⟩, _, _⟩) c, hq => hrunC (c _) (hq _) _
    | .liftBind (.inr ⟨⟨1, _⟩, _, _⟩) c, hq => hrunC (c _) (hq _) _
  let rec hparty {α} (q : ProbOracleComp (partySpec 1 (AuthGMWInput 1) AuthGMWOutput) α)
      (hq : q.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) 0) (st : AuthGMWBCWordState 1) :
      ∃ a st', ∀ k s, (corruptRouter ∅ (authGMWWordProtocolOfBC 1 (fun _ => 16) k ∅)).runFrom
        (liftParty q) (st, s) = pure (a, (st', s)) := match q, hq with
    | .pure a, _ => ⟨a, st, fun _ _ => rfl⟩ | .liftBind (.inl _) _, hq => nomatch hq
    | .liftBind (.inr (i, cmd)) c, hq => hparty (c ((st.party i).stepInput 16 i cmd).1)
        ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 _)
        { st with party := Function.update st.party i ((st.party i).stepInput 16 i cmd).2 }
  induction p generalizing h st with
  | pure b => exact ⟨b, fun _ _ => ⟨_, rfl⟩⟩
  | liftBind u c ih =>
    rcases u with _ | (⟨i, x⟩ | q)
    · exact hp.elim
    · obtain ⟨⟨o, h'⟩, st', hs⟩ := hparty ((reactiveSFEHybridHandle 1 reactiveSFEOfBCLatch1Cfg
        reactiveSFEOfBCLatch1Circuit 0 (.inl (i, x))).run h) (by cases x <;> dsimp only
          [reactiveSFEHybridHandle, StateT.run] <;> split_ifs <;> first | exact .pure _ 0 |
          exact ((OracleComp.IsCostBounded.mapM (n := 0) fun _ _ => .query (Sum.inr _)).bind
            fun _ => .pure _ 0).mono (by simp)) st
      obtain ⟨b, hb⟩ := ih o (hp o) h' st'
      exact ⟨b, fun k s => ⟨(hb k s).choose, (congrArg (fun m => (Equiv.prodAssoc _ _ _ <$> m) >>=
        fun y => (latch1M k).runFrom (c y.1) y.2) (hs k s)).trans (hb k s).choose_spec⟩⟩
    · rcases q with _ | (_ | (_ | (⟨q | _⟩ | _))) <;> try exact hp.elim
      obtain ⟨st', hnc⟩ := latch1_net_const q hp.1 st
      obtain ⟨b, hb⟩ := ih (.inr (.inr (.inr (.inl .ack)))) (hp.2 _) h st'
      exact ⟨b, fun k s => let ⟨s', hs'⟩ := hrunC _ (hnc k) s
        let S := (corruptRouter ∅ (authGMWWordProtocolOfBC 1 (fun _ => 16) k ∅)).State
        ⟨(hb k s').choose, (congrArg (fun m : ProbOracleComp _ (AuthGMWBCCompNetR 1 × S) =>
          ((Equiv.prodAssoc _ _ S <$> ((m >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun p =>
            pure ((Sum.inr p.1, h), p.2))) >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun y =>
            (latch1M k).runFrom (c y.1) y.2) (congrArg _ hs')).trans (hb k s').choose_spec⟩⟩

/-- Pull-model single-party (`n = 1`, `Cset = ∅`) honest 2-round stateful completeness for
`reactiveSFEOfBCLatch1Env b₀ b₁` across all `b₀`, `b₁`, `κ`, and `z` (does not cover `n ≥ 2`
multiparty circuits). -/
theorem eval_exec_reactiveSFEOfBCLatch1_eq_true (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit)
      (dummyAdversary 1 _ _) ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) κ z).eval = PMF.pure true := by
  let rec hokS : ∀ qs k, qs.all latch1OkQ = true → latch1OkProg k → latch1OkProg (latch1Send qs k)
    | [], _, _, hk => hk | _ :: _, _, h, hk =>
      ⟨((Bool.and_eq_true _ _).mp h).1, fun _ => hokS _ _ ((Bool.and_eq_true _ _).mp h).2 hk⟩
  obtain ⟨b, hb⟩ := latch1_prog_kappa (reactiveSFEOfBCLatch1Env b₀ b₁ 0 []) (fun _ =>
    hokS _ _ (by decide) fun _ _ => hokS _ _ (by decide) fun _ => trivial) [] {}
  have hex k z' : (UC.exec latch1Proto (dummyAdversary 1 _ _) ∅
      (reactiveSFEOfBCLatch1Env b₀ b₁) k z').eval = PMF.pure b := by
    rw [exec_dummyAdversary, latch1Proto, reactiveSFEProtocolOfBC,
      show reactiveSFECap 1 _ _ = fun _ => 16 from funext fun _ => rfl]
    change ((latch1M k).run (reactiveSFEOfBCLatch1Env b₀ b₁ 0 [])).eval = PMF.pure b
    obtain ⟨s, hs⟩ : ∃ s, (latch1M k).init = pure (([], ({}, s)) : (latch1M k).State) := ⟨_, rfl⟩
    let st0 : (latch1M k).State := ([], ({}, s))
    rw [Machine.eval_run_eq_bind_closeEval, show (latch1M k).init = pure st0 from hs,
      ProbComp.eval_pure, PMF.pure_bind, (hb k s).choose_spec, Machine.closeEval_pure, PMF.pure_map]
  have hv := (show ∀ x y : Bool, latch1Pure (UC.exec latch1Proto (dummyAdversary 1 _ _) ∅
    (reactiveSFEOfBCLatch1Env x y) 0 []) = true by decide +kernel) b₀ b₁
  cases he : UC.exec latch1Proto (dummyAdversary 1 _ _) ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) 0 [] <;>
    simp only [he, latch1Pure, Bool.false_eq_true] at hv
  exact (hex κ z).trans ((hex 0 []).symm.trans (he ▸ hv ▸ ProbComp.eval_pure true))

/-- Single-party (`n = 1`, `Cset = ∅`) honest 2-round stateful completion and exact real-side
weighted fuel threshold for `reactiveSFEOfBCLatch1Env b₀ b₁` (all `κ`, `b₀`, `b₁`, `z`; does not
cover `n ≥ 2` multiparty circuits): the real run times out for every `fuelR < 181` and outputs
`some true` (round `0` gives `[false]`, round `1` gives `[b₀]`) for every `fuelR ≥ 181`, and the
ideal run under `reactiveSFESimOfBC` outputs `some true` for every `fuelI ≥ 353` (sufficient
weighted threshold `4 * 2 + 43 * 8 + 1`, tighter than `ucPullBridgeFuel 47 3 = 377`). -/
theorem eval_run_reactiveSFEOfBCLatch1_honest_complete (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let F : ℕ × List Bool → List Bool := fun p => [p.2.getD 1 false, p.2.getD 0 false]
    let SR := ucTypedPushSystem
      (reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit)
      (dummyAdversary 1 _ _) ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) κ
    let SI := ucTypedPushSystem (fReactiveSFE 1 reactiveSFEOfBCLatch1Cfg F).toProtocol
      (reactiveSFESimOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit) ∅
      (reactiveSFEOfBCLatch1Env b₀ b₁) κ
    (∀ fuelR < 181, (TypedPush.run SR z fuelR).eval = PMF.pure none) ∧
      (∀ fuelR ≥ 181, (TypedPush.run SR z fuelR).eval = PMF.pure (some true)) ∧
      (∀ fuelI ≥ 353, (TypedPush.run SI z fuelI).eval = PMF.pure (some true)) := by
  intro F SR SI
  have hreal := eval_exec_reactiveSFEOfBCLatch1_eq_true b₀ b₁ κ z
  have heq := eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ 1 reactiveSFEOfBCLatch1Cfg
    reactiveSFEOfBCLatch1Circuit (F := F) κ (fun _ j => by fin_cases j <;> rfl)
    (dummyAdversary 1 _ _) (.inl rfl) (reactiveSFEOfBCLatch1Env b₀ b₁) z
  rw [exec_compSim, absorbAdversary_dummy] at heq
  have hS := (show reactiveSFESimOfBCExtBudget 1 (∅ : Finset (Fin 1)) = 3 by decide) ▸
    reactiveSFESimOfBC_isExtQueryBounded 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit κ ∅
  refine ⟨fun _ hf => eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ _ κ z
      (hasMinDummySteps_reactiveSFEOfBCLatch1Env b₀ b₁ κ z) (Nat.lt_succ_iff.mp hf),
    fun _ hf => by rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 1 _ _) ∅ _ κ z
      (isCostBounded_reactiveSFEOfBCLatch1Env b₀ b₁ κ z 2 4 _ (fun _ => le_rfl) (fun _ => le_rfl))
      (Machine.isExtQueryBounded_id _) hf, hreal, PMF.pure_map],
    fun _ hf => by rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z
      (isCostBounded_reactiveSFEOfBCLatch1Env b₀ b₁ κ z 2 8 _ (fun _ => le_rfl) (fun _ => le_rfl))
      hS hf, heq.symm.trans hreal, PMF.pure_map]⟩

private def latch1Bit (b₀ b₁ : Bool) (r : ℕ) : Bool := if r = 0 then b₀ else b₁

private def latch1InputsOk (κ : ℕ) (b₀ b₁ : Bool) (s : ReactiveSFEState 1) : Prop :=
  s.secParam = κ ∧ ∀ p ∈ s.inputs, match p with | ((r, _), v) => v = [latch1Bit b₀ b₁ r]

private def latch1GoodRep (F : ℕ × List Bool → List Bool) (κ : ℕ) (b₀ b₁ : Bool) :
    ReactiveSFEInput → Option (SFEOutput (List Bool)) → Prop
  | .query 0, o => o = some (.output [false]) → (F (κ, [false, b₀])).getD 1 false = false
  | .query 1, o => o = some (.output [b₀]) →
      (F (κ, [(F (κ, [false, b₀])).getD 0 false, b₁])).getD 1 false = b₀ | _, _ => True

private def latch1SafeProg (F : ℕ × List Bool → List Bool) (κ : ℕ) (b₀ b₁ : Bool) :
    ProbOracleComp Latch1Spec Bool → Prop
  | .pure b => b = false | .liftBind (.inl _) _ => False
  | .liftBind (.inr (.inl (_, x))) k => (match x with
      | .input r v => v = [latch1Bit b₀ b₁ r] | .query _ => True) ∧
      ∀ o, latch1GoodRep F κ b₀ b₁ x o → latch1SafeProg F κ b₀ b₁ (k o)
  | .liftBind (.inr (.inr _)) k => ∀ r, latch1SafeProg F κ b₀ b₁ (k r)

private theorem latch1_onInput_ok {F κ b₀ b₁ s x} (hs : latch1InputsOk κ b₀ b₁ s)
    (hx : match x with | .input r v => v = [latch1Bit b₀ b₁ r] | .query _ => True) :
    latch1InputsOk κ b₀ b₁ (s.onInput reactiveSFEOfBCLatch1Cfg F 0 x).2 ∧
      latch1GoodRep F κ b₀ b₁ x (s.onInput reactiveSFEOfBCLatch1Cfg F 0 x).1 := by
  rcases x with ⟨r, v⟩ | r <;> dsimp only [ReactiveSFEState.onInput]
  · split_ifs <;> first
      | exact ⟨⟨hs.1, List.forall_mem_cons.mpr ⟨hx, hs.2⟩⟩, trivial⟩ | exact ⟨hs, trivial⟩
  · refine ⟨by split_ifs <;> exact hs, ?_⟩
    have hri t (ht : (s.inputs.lookup (t, 0)).isSome) : s.roundInputs t 0 = [latch1Bit b₀ b₁ t] :=
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
      let ⟨_, _, hl, _⟩ := List.lookup_eq_some_iff.mp hv
      by simpa [ReactiveSFEState.roundInputs, hv] using hs.2 ((t, 0), v) (by simp [hl])
    rcases r with _ | _ | _ <;> split_ifs with _ _ hp <;>
      simp only [latch1GoodRep, Option.some.injEq, reduceCtorEq, false_implies,
        reactiveSFEOfBCLatch1Cfg, hs.1, reactiveSFEEvalAt, reactiveSFEStateAt,
        reactiveSFENextState, List.ofFn_succ]
    · exact fun ho => by
        simpa [latch1Bit, hri 0 ((s.prefixSubmitted_eq_true 0).mp hp 0 le_rfl 0)] using ho
    · have hp' := (s.prefixSubmitted_eq_true 1).mp hp
      exact fun ho => by
        simpa [latch1Bit, hri 0 (hp' 0 (Nat.zero_le 1) 0), hri 1 (hp' 1 le_rfl 0)] using ho

/-- Necessity of `hCeval` (and stateful cross-round semantics) on `reactiveSFEOfBCLatch1Env`: for
every `F` disagreeing with the 1-bit latch on round `0`'s or round `1`'s output bit, **every**
ideal-world simulator `Sim` (no `IsExtQueryBounded` premise), every `fuelR ≥ 181`, and every
`fuelI : ℕ`, the distinguishing advantage is `1`. -/
theorem advantage_reactiveSFEOfBCLatch1_mismatch_eq_one (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool)
    (F : ℕ × List Bool → List Bool) (hF : (F (κ, [false, b₀])).getD 1 false = true ∨
      (F (κ, [(F (κ, [false, b₀])).getD 0 false, b₁])).getD 1 false ≠ b₀)
    (Sim : ExecAdversary 1 ReactiveSFEInput (SFEOutput (List Bool)) (ReactiveSFEBackdoor 1)
      (SFEBackdoorReply 1) (RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1)))
    {fuelR : ℕ} (hfuelR : 181 ≤ fuelR) (fuelI : ℕ) :
    Game.advantage (TypedPush.exec (ucTypedPushSystem
        (reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit)
        (dummyAdversary 1 _ _) ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) κ) z fuelR).eval
      (TypedPush.exec (ucTypedPushSystem (fReactiveSFE 1 reactiveSFEOfBCLatch1Cfg F).toProtocol
        Sim ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) κ) z fuelI).eval = 1 := by
  let φ := (fReactiveSFE 1 reactiveSFEOfBCLatch1Cfg F).toProtocol
  let M := execMachine φ Sim κ ∅
  have hss qs k (hk : latch1SafeProg F κ b₀ b₁ k) : latch1SafeProg F κ b₀ b₁ (latch1Send qs k) :=
    List.rec hk (fun _ _ ih _ => ih) qs
  have hsafe : latch1SafeProg F κ b₀ b₁ (reactiveSFEOfBCLatch1Env b₀ b₁ κ z) :=
    ⟨rfl, fun _ _ => hss _ _ ⟨trivial, fun r₀ h₀ => ⟨rfl, fun _ _ => hss _ _ ⟨trivial,
      fun r₁ h₁ => match r₀, r₁ with
      | some (.output _), some (.output _) => decide_eq_false fun ⟨a, b⟩ =>
          hF.elim (fun h => nomatch (h₀ (a ▸ rfl)).symm.trans h) (· (h₁ (b ▸ rfl)))
      | some (.output _), none | some (.output _), some .aborted
      | none, _ | some .aborted, _ => rfl⟩⟩⟩⟩
  have hlb {q c} (s : M.State) : M.runFrom (α := Bool) (.liftBind (.inr q) c) s =
      (M.handle q).run s >>= fun y => M.runFrom (c y.1) y.2 := rfl
  have hrun (p : ProbOracleComp Latch1Spec Bool) (hp : latch1SafeProg F κ b₀ b₁ p)
      (st : M.State) (hs : latch1InputsOk κ b₀ b₁ st.2) :
      (Machine.closeEval (M.runFrom p st)).map Prod.fst = PMF.pure false := by
    induction p generalizing st with
    | pure b => exact (show b = false from hp) ▸ PMF.pure_map Prod.fst (false, st)
    | liftBind u c ih =>
      rcases u with _ | (⟨j, x⟩ | q)
      · exact hp.elim
      · obtain rfl := Fin.eq_zero j
        rw [hlb, execMachine_handle_inl_of_notMem φ Sim κ ∅ (Finset.notMem_empty 0)]
        obtain ⟨hP', hR'⟩ := latch1_onInput_ok hs (x := x) (by cases x <;> exact hp.1)
        exact ih _ (hp.2 _ hR') (st.1, _) hP'
      · rw [hlb, execMachine_handle_inr, Machine.closeEval_bind, Machine.closeEval_map,
          closeEval_runFrom_liftNet, PMF.map_bind, PMF.bind_map]
        refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟨r, sA'⟩, sP'⟩ hy =>
          ih r (hp r) (sA', sP') (ProbOracleComp.runWith_invariant _ (latch1InputsOk κ b₀ b₁)
            (fun rq t ht _ t' hmem => ?_) _ st.2 hs (r, sA') sP' hy)
        rcases rq with ⟨_, _⟩ | bq
        · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty _)] at hmem
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ ht
        · rw [corruptRouter_handle_inr_inr] at hmem
          obtain rfl := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2
          cases bq <;> dsimp only [ReactiveSFEState.onBackdoor] <;> (try split_ifs) <;> exact ht
  have hpull : (UC.exec φ Sim ∅ (reactiveSFEOfBCLatch1Env b₀ b₁) κ z).eval = PMF.pure false := by
    rw [eval_exec_eq_bind_closeProgram]
    refine PMF.bind_eq_pure_of_forall_mem_support fun sA _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun sP hsP => by
        rw [(PMF.mem_support_pure_iff _ _).mp hsP]
        simpa only [ProbComp.eval_map, Machine.closeEval] using hrun _ hsafe (sA, _) ⟨rfl, by simp⟩
  obtain ⟨_, hR, _⟩ := eval_run_reactiveSFEOfBCLatch1_honest_complete b₀ b₁ κ z
  rw [eval_exec, hR fuelR hfuelR, PMF.pure_map,
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false φ Sim ∅ _ κ z hpull fuelI]
  exact Game.advantage_pure_of_ne (by decide)

end Latch1

/-! ### 4. Inline non-vacuity, boundary, and separation witnesses -/

section BoundaryWitnesses

private abbrev rProbe3 : Environment 3 ReactiveSFEInput (SFEOutput (List Bool))
    (RoutedNetQ 3 ReactiveSFEInput (ReactiveSFEOfBCNetQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 3)) :=
  pushProbeEnv (.inr (.inl ()))

private abbrev rD3 := dummyAdversary 3 (RoutedNetQ 3 ReactiveSFEInput (ReactiveSFEOfBCNetQ 3))
  (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 3))

private theorem rProbe3_ok :
    rProbe3.IsPPT (reactiveSFEPartyPort 3) (reactiveSFEOfBCRealNetPort 3) ∧
      HasPolyRequestCost (reactiveSFEPartyPort 3) (reactiveSFEOfBCRealNetPort 3) rProbe3 ∧
      ∀ κ z, ProbOracleComp.IsQueryBounded (rProbe3 κ z) 1 := by
  let ctl := reactiveSFEOfBCRealNetPort 3
  refine ⟨(((WordInterface.exec (reactiveSFEPartyPort 3) ctl).isOraclePPTOn_lowerWith_query
      (input := encEnvParam) (query := fun _ => .inr (.inr (.inl ())))
      (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)).map
      (.const true)).of_eq fun _ => ?_,
    ⟨fun _ => (ctl.query (.inr (.inl ()))).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩,
    fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)⟩
  simp only [rProbe3, pushProbeEnv, queryAdv, ProbOracleComp.lowerWith_map, Functor.map_map]
  rfl

-- 1. Dishonest-majority, non-downward-closed (`n = 3`, `Cset = {1, 2}`), growing `κ + 1` witness
-- reusing `pushProbeEnv` (including `execCut` target-test carry without supplying `tA`).
private example :
    let cfg : ReactiveSFEParams := ⟨(· + 1), (· + 1), (· + 1), (· + 1)⟩
    let F : ℕ × List Bool → List Bool := fun p => p.2.map (!·)
    let ctl := reactiveSFEOfBCRealNetPort 3
    ∃ C : ReactiveSFECircuitFamily 3 cfg,
      let φ := (fReactiveSFE 3 cfg F).toProtocol
      let S := reactiveSFESimOfBC 3 cfg C
      let eR κ z := TypedPush.exec
        (ucTypedPushSystem (reactiveSFEProtocolOfBC 3 cfg C) rD3 {1, 2} rProbe3 κ) z 5
      let eI κ z := TypedPush.exec (ucTypedPushSystem φ S {1, 2} rProbe3 κ) z 9
      (Computational.Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3) ctl φ).Tests
          (reactiveSFEPartyPort 3) ctl (compSim S rD3) {1, 2} rProbe3 ∧
        Computational.Close eR eI ∧ IsPPT encBool eR ∧ IsPPT encBool eI ∧
        IsPPT encBool (fun κ z =>
          TypedPush.exec (ucTypedPushSystem φ (compSim S rD3) {1, 2} rProbe3 κ) z 9) := by
  intro cfg F ctl
  have h1 : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily 3 (cfg := cfg) (F := F)
    h1 h1 h1 (by realize_ppt [F])
  obtain ⟨hZ, hZc, hZq⟩ := rProbe3_ok
  obtain ⟨hD, hDs⟩ := reactiveSFEOfBCSource_eligible_dummy 3
  obtain ⟨_, hcut⟩ :=
    reactiveSFEOfBC_typedPush_execCut_dummy_of_syncBarrier 3 C h1 h1 h1 hcode hCeval
  obtain ⟨_, hcutA⟩ :=
    reactiveSFEOfBC_typedPush_execCut_of_syncBarrier 3 C h1 h1 h1 hcode hCeval ctl ⟨hD, hDs⟩
  have hb : reactiveSFESimOfBCExtBudget 3 ({1, 2} : Finset (Fin 3)) = 3 := by decide
  exact ⟨C, (hcutA {1, 2} rProbe3 ⟨hZ, hZc⟩).1,
    (hcut {1, 2} rProbe3 ⟨hZ, hZc⟩).2 hZq (fun _ _ => le_rfl)
      (fun _ _ => by simp [ucPullBridgeFuel, hb]),
    isPPT_real_exec_reactiveSFEOfBC_typedPush_of_cost 3 C (by polytime) h1 h1 hcode hD
      hDs.requestCostBounded {1, 2} hZ hZc (fun _ => Machine.isExtQueryBounded_id _) hZq
      (fun _ _ => le_rfl),
    isPPT_ideal_exec_reactiveSFEOfBC_dummy_typedPush_of_cost 3 C h1 h1 h1 hcode hCeval {1, 2}
      hZ hZc hZq (fun _ _ => by simp [ucPullBridgeFuel, hb]),
    isPPT_ideal_exec_reactiveSFEOfBC_typedPush_of_cost 3 C h1 h1 h1 hcode hCeval hD
      hDs.requestCostBounded {1, 2} hZ hZc (fun _ => Machine.isExtQueryBounded_id _) hZq
      (fun _ _ => by simp [ucPullBridgeFuel, hb])⟩

-- 2. Exponential `maxRounds κ = 2 ^ κ` binary-only real `IsPPT` witness.
private example :
    let expCfg : ReactiveSFEParams := ⟨fun κ => 2 ^ κ, fun _ => 1, fun _ => 1, fun _ => 1⟩
    ∃ C : ReactiveSFECircuitFamily 3 expCfg, IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (reactiveSFEProtocolOfBC 3 expCfg C) rD3 {1, 2} rProbe3 κ) z 5) := by
  intro expCfg
  obtain ⟨C, hcode, _⟩ := exists_reactiveSFECircuitFamily 3 (cfg := expCfg) (F := Prod.snd)
    (.const 1) (.const 1) (.const 1) (by realize_ppt)
  obtain ⟨hZ, hZc, hZq⟩ := rProbe3_ok
  obtain ⟨hD, hDs⟩ := reactiveSFEOfBCSource_eligible_dummy 3
  exact ⟨C, isPPT_real_exec_reactiveSFEOfBC_typedPush_of_cost 3 C (by realize_ppt) (.const 1)
    (.const 1) hcode hD hDs.requestCostBounded {1, 2} hZ hZc
    (fun _ => Machine.isExtQueryBounded_id _) hZq (fun _ _ => le_rfl)⟩

-- 3. `n = 0` exact equality, 4-vs-5 reuse, equal-fuel refutations, and stateless-`F` mismatch.
private example (κ : ℕ) (z : List Bool) (cfg : ReactiveSFEParams)
    (C0 : ReactiveSFECircuitFamily 0 cfg)
    (Sim : ExecAdversary 1 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor 1) (SFEBackdoorReply 1) Latch1Q Latch1R) (fuelI : ℕ) :
    let q1 : Latch1Q := .inr (.inr (.inr (.outer (.step (.startOpen 0 0 0)))))
    let Fs : ℕ × List Bool → List Bool := fun p => [false, p.2.getD 1 false]
    let φ1 := (fReactiveSFE 1 reactiveSFEOfBCLatch1Cfg Fs).toProtocol
    let S1 := reactiveSFESimOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit
    (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBC 0 cfg C0)
        (dummyAdversary 0 _ _) ∅ (pushProbeEnv (.inr (.inl ()))) κ) z 5).eval =
      (TypedPush.exec (ucTypedPushSystem (fReactiveSFECircuitFamily 0 cfg C0).toProtocol
        (reactiveSFESimOfBC 0 cfg C0) ∅ (pushProbeEnv (.inr (.inl ()))) κ) z 3).eval ∧
    Game.advantage (ucTypedPushGame latch1Proto (dummyAdversary 1 _ _) (fun _ _ => 4)
        ⟨∅, pushProbeEnv q1, z⟩ κ) (ucGame φ1 S1 ⟨∅, pushProbeEnv q1, z⟩ κ) = 1 ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem latch1Proto (dummyAdversary 1 _ _) ∅
        (pushProbeEnv q1) κ) z 6).eval
      (TypedPush.exec (ucTypedPushSystem φ1 S1 ∅ (pushProbeEnv q1) κ) z 6).eval = 1 ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem latch1Proto (dummyAdversary 1 _ _) ∅
        (reactiveSFEOfBCLatch1Env true false) κ) z 181).eval
      (TypedPush.exec (ucTypedPushSystem φ1 Sim ∅
        (reactiveSFEOfBCLatch1Env true false) κ) z fuelI).eval = 1 := by
  intro q1 Fs φ1 S1
  obtain ⟨_, _, hgap⟩ := reactiveSFEOfBC_one_startOpen_ideal_fuel_sharpness
    reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit Fs κ Nat.zero_lt_two z
  dsimp only [q1, φ1, S1, Latch1Q, Latch1R, latch1Proto] at hgap ⊢
  refine ⟨?_, (advantage_ucTypedPushGame_pushProbeEnv
      (reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit)
      (fReactiveSFE 1 reactiveSFEOfBCLatch1Cfg Fs).toProtocol
      (reactiveSFESimOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit) ∅ _ κ z).1,
    hgap 6 (by omega) 6 (by omega),
    advantage_reactiveSFEOfBCLatch1_mismatch_eq_one true false κ z Fs (.inl rfl) Sim le_rfl fuelI⟩
  exact eval_exec_reactiveSFEOfBC_typedPush_dummy_eq_of_empty_or_univ 0 cfg C0
    (F := fun p => Cslib.Complexity.evalCircuitOutputs (C0 p.1).code p.2) κ
    (reactiveSFECircuitFamily_eval_eq C0 κ) (.inl rfl) (pushProbeEnv (.inr (.inl ()))) z (bZ := 1)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    le_rfl (by decide)

-- 4. Echo-doubling `execCut` separation reusing `DynamicMultiSessionExecCut.Separations`.
private example (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (C : ReactiveSFECircuitFamily 3 cfg) (Cset : Finset (Fin 3)) :
    let Z := dynFeedbackEnv 3 ReactiveSFEInput (SFEOutput (List Bool))
    let A := dynDoublingAdv 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 3))
    (reactiveSFEOfBCSource 3 dynEchoBitsPort).Eligible dynEchoBitsPort A ∧
      (reactiveSFEOfBCSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A Cset Z ∧
      ¬ (reactiveSFEOfBCExecCutSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A Cset Z ∧
      ¬ (Computational.Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3)
          dynEchoBitsPort (fReactiveSFE 3 cfg F).toProtocol).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort
        (compSim (reactiveSFESimOfBC 3 cfg C) A) Cset Z := by
  intro Z A
  have hZ := dynFeedbackEnv_isPPT (reactiveSFEPartyPort 3)
  exact ⟨⟨dynDoublingAdv_isPPT 3 _, dynDoublingAdv_steady 3 _⟩, ⟨hZ, trivial⟩,
    fun ⟨_, hc⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3)
      (reactiveSFEOfBCRealNetPort 3) Cset (fun _ _ _ => ⟨_, rfl⟩)
      ((dynDoublingAdv_isPPT 3 _).liftAdversary.replyCapOn_of_cost Cset Z hc),
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3)
      (reactiveSFEIdealNetPort 3) (T := compSim (reactiveSFESimOfBC 3 cfg C) A) Cset
      (fun _ _ ⟨⟨⟩, s⟩ => ⟨(PUnit.unit, s), rfl⟩) hc⟩

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC

end
