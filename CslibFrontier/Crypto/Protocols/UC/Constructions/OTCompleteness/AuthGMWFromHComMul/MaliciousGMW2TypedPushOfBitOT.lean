/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2TypedPushOfBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfBitOTExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2TypedPushOfBitOT.Sharpness
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Probability.PMF.Support

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of Two-Party Malicious GMW over Bit OT

Transfers the two-party malicious GMW protocol `maliciousGMW2WordProtocolOfBitOT wIn wOut C` and
its emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over ideal bit OT
`fot Bool` into the statically typed three-role pull-to-push bridge `ucTypedPushSystem`
(`ucTypedPushGame`), using the per-activation external-query budgets and pre-state sharpness from
`MaliciousGMW2TypedPushOfBitOT.Budgets` and `MaliciousGMW2TypedPushOfBitOT.Sharpness`.

## Model and scope

Every result is an original intermediate step in the statically typed pull-bridge UC stack,
neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. All headlines
with the suffix `_of_syncBarrier` inherit the stand-ins of `maliciousGMW2WordProtocolOfBitOT`:

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A Cset Z κ`, wrapping pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and equivalence with the interactive Turing machine model of [Canetti2020] are
  outside scope.
* **Inherited protocol stand-ins:** two parties, fixed circuit `(wIn, wOut, C)` (no runtime
  uniform in `|C|`), single session, static corruption `Cset : Finset (Fin 2)`, local (non-global)
  ideal 1-out-of-2 bit OT `fot Bool` (including `(fot Bool).embedPair 1 0 _`; no OT reversal),
  `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` synchronous barrier and
  `Cset.Nonempty`-gated `AGMWNetQ.abort`, and inline authenticated channels. No computational
  hardness assumption is used.
* **Fuel budgets and sharpness (sampling-call bounds omitted):** when `Z κ z` makes at most `bZ`
  external queries and each activation of `A κ Cset` makes at most `tA`, the real run completes by
  `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut Cset)` (`0` at `Cset = univ`,
  `2` at `Cset = ∅`, `5` for singleton `Cset` with `wOut = 0`, and `6` for singleton `Cset` with
  `0 < wOut`). Sharpness holds over arbitrary simulator pre-states (reachability from `init` is not
  claimed). Total sampling-call `Machine.IsBounded` bounds are omitted because `hComMulSimWord`
  and lower subroutine simulators are not bounded here.
* **Pointwise bounds and profile transfers:** pointwise bounds hold for arbitrary (possibly
  unbounded) adversaries and environments with coin-free external-query counting (via
  `exists_isQueryBounded_env_advantage_le`), giving `maliciousGMW2WordOfBitOTErr` generally,
  `authGMW2OfBitOTErr` when `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset`, and
  `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
  `(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset` (both strictly positive; no exact simulation is
  claimed). Profile transfers inherit `SteadyAdversaryAdmissible`, uniform strict-PPT
  auxiliary-input samplers, and (for `execCut`) `HasPolyRequestCost` over all reply sequences.
  Adversary external-query bounds (`{tA}` and `∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)`) appear
  only as hypotheses on the `Computational.Close` conjunct and never gate target test admission
  (`Tests`). `Computational.ExecCap` is certified on the
  pull-model execution, and the steadiness-free `IsPPT encBool` output laws transfer by equality
  of output distributions rather than by a Turing machine executing the push scheduler.
* **Fuel-timeout thresholds:** reusing `TypedPush.pushProbeEnv`, two initial-state separations
  exhibit opposite real/ideal fuel orderings between full corruption (ideal `2` vs. `3`, real `4`
  vs. `5`) and singleton corruption on `.abort` (real `5`, ideal `6` vs. `7`). All timeout gaps are
  scheduler timeouts, not protocol attacks.

## Main results

* `ucTypedPush_maliciousGMW2WordOfBitOT_concrete_bound_of_syncBarrier`,
  `ucTypedPush_maliciousGMW2WordOfBitOT_indistinguishableWithin_of_syncBarrier`,
  `ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_exact_of_syncBarrier`,
  `ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_iff_of_syncBarrier`:
  pointwise statistical and `Game.IndistinguishableWithin` transfers.
* `ucTypedPush_maliciousGMW2WordOfBitOT_callSource_bound_of_syncBarrier`,
  `ucTypedPush_maliciousGMW2WordOfBitOT_source_witness_of_syncBarrier`,
  `ucTypedPush_maliciousGMW2WordOfBitOT_execCut_witness_of_syncBarrier`,
  `isPPT_real_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut`,
  `isPPT_ideal_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut`:
  call-indexed, uncapped, and `Profile.execCut` transfers plus steadiness-free `IsPPT` output laws.
* `eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_univ_probe_threshold`,
  `eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_abort_threshold`:
  asymmetric initial-state fuel-timeout separations.

All results are original to this library; no cited source states them.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and emulation, as context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Pointwise statistical and `Game.IndistinguishableWithin` transfers -/

private theorem isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    {κ tA : ℕ} {Cset : Finset (Fin 2)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) κ Cset).IsExtQueryBounded
      (tA * maliciousGMW2SimOfBitOTExtBound wOut Cset) :=
  hA.comp (isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset)

private theorem advantage_maliciousGMW2OfBitOT_of_extBounded (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    {κ q : ℕ} {z : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      maliciousGMW2WordOfBitOTErr wIn wOut C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  exact hle.trans (advantage_maliciousGMW2WordOfBitOT_dummy_le wIn wOut C Cset
    (fun _ _ => prog) κ q z hprog)

/-- Synchronous-barrier, static-corruption, fixed-circuit, pull-bridge
`ucTypedPushSystem` step (not native `PushComponent`/`EnvComponent`, not adaptive,
not unrestricted `Computational.Realizes` or ITM UC [Canetti2020]; local `fot Bool` with inline
authenticated channels): once `fuel₁` and `fuel₂` meet `ucPullBridgeFuel bZ tA` and
`ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut Cset)`, both runs have zero timeout
probability, their distinguishing advantage is at most
`maliciousGMW2WordOfBitOTErr wIn wOut C κ (max tA 1 * bZ)` (with private coins uncharged), drops to
`authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ` when `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset`, and
tightens to `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`. -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_concrete_bound_of_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        maliciousGMW2WordOfBitOTErr wIn wOut C κ (max tA 1 * bZ) ∧
      (((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ) ∧
      (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro real ideal
  have hS := isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C hA
  have hr := eval_exec_ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z
    κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
    (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_, fun hC => ?_,
    fun hIff => ?_⟩
  · rw [hr, hi]
    exact advantage_maliciousGMW2OfBitOT_of_extBounded wIn wOut C A Cset Z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [hr, hi]
    exact advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact wIn wOut C A hC Z κ z
  · rw [hr, hi]
    exact advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff wIn wOut C A hIff Z κ z

/-- Synchronous-barrier, static-corruption, fixed-circuit, pull-bridge
`Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with error
`maliciousGMW2WordOfBitOTErr` (not native `PushComponent`/`EnvComponent`, not adaptive, not ITM UC
[Canetti2020]; local `fot Bool` with inline authenticated channels). -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_indistinguishableWithin_of_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut test.corrupted) ≤
          fuel₂ κ test.aux ∧
        (((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) fuel₂)
      Within (fun κ r => maliciousGMW2WordOfBitOTErr wIn wOut C κ (q κ r)) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂, hq⟩ := hsuff κ r test hw
  have hS := isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C hA
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [eval_exec_ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A
      test.corrupted test.env κ test.aux hZ hA hf₁,
    eval_exec_ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol _
      test.corrupted test.env κ test.aux hZ hS hf₂]
  rcases hq with hC | hq
  · refine (advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact wIn wOut C A hC
      test.env κ test.aux).trans ?_
    change authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ ≤
      authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ + _
    exact le_self_add
  · exact advantage_maliciousGMW2OfBitOT_of_extBounded wIn wOut C A test.corrupted test.env hq

/-- Synchronous-barrier, static-corruption, fixed-circuit, pull-bridge
`Game.IndistinguishableWithin` transfer with call-independent error
`authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ` when `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset` (not
native `PushComponent`/`EnvComponent`, not adaptive, not ITM UC [Canetti2020]). -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_exact_of_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) fuel₂)
      Within (fun κ _ => authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ) := by
  intro κ r test hw
  obtain ⟨hC, bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  have hS := isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C hA
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [eval_exec_ucTypedPushSystem _ A test.corrupted test.env κ test.aux hZ hA hf₁,
    eval_exec_ucTypedPushSystem _ _ test.corrupted test.env κ test.aux hZ hS hf₂]
  exact advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact wIn wOut C A hC
    test.env κ test.aux

/-- Synchronous-barrier, static-corruption, fixed-circuit, pull-bridge
`Game.IndistinguishableWithin` transfer with tightened call-independent error
`mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset` (not native `PushComponent`/`EnvComponent`, not adaptive,
not ITM UC [Canetti2020]). -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_iff_of_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ((0 : Fin 2) ∈ test.corrupted ↔ (1 : Fin 2) ∈ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) fuel₂)
      Within (fun κ _ =>
        (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro κ r test hw
  obtain ⟨hIff, bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  have hS := isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C hA
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [eval_exec_ucTypedPushSystem _ A test.corrupted test.env κ test.aux hZ hA hf₁,
    eval_exec_ucTypedPushSystem _ _ test.corrupted test.env κ test.aux hZ hS hf₂]
  exact advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff wIn wOut C A hIff
    test.env κ test.aux

/-! ### Profile, `Profile.execCut`, and strict-PPT output-law transfers -/

/-- Synchronous-barrier, static-corruption, fixed-circuit, `SteadyAdversaryAdmissible`,
pull-bridge concrete call-indexed transfer into `ucTypedPushSampled` (not native
`PushComponent`/`EnvComponent`, not adaptive, not ITM UC [Canetti2020]): environment query and fuel
bounds are required only on `(draw κ).eval.support`. -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_callSource_bound_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTSource wIn wOut control).Eligible control A)
    {κ q : ℕ} {Cset : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    {draw : Computational.Sampler}
    (hT : (maliciousGMW2WordOfBitOTCallSource wIn wOut control).tester κ q A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * maliciousGMW2SimOfBitOTExtBound wOut Cset) ≤ fuel₂ κ z) :
    let S := compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A
    (maliciousGMW2WordOfBitOTCallTarget wIn wOut control).adversary S ∧
      (maliciousGMW2WordOfBitOTCallTarget wIn wOut control).tester κ q S Cset Z draw ∧
      Game.advantage
        (ucTypedPushSampled (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z fuel₁ draw κ)
        (ucTypedPushSampled (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol S Cset Z
          fuel₂ draw κ) ≤
        maliciousGMW2WordOfBitOTErr wIn wOut C κ q := by
  have w := maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier C control hA
  refine ⟨w.eligible, w.carry κ q Cset Z draw hT, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
      (isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C hAq)
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₂ z hz⟩)]
  exact w.bound κ q Cset Z draw hT

/-- Synchronous-barrier, static-corruption, fixed-circuit, `SteadyAdversaryAdmissible`,
pull-bridge asymptotic transfer from `maliciousGMW2WordOfBitOTSource` to
`maliciousGMWAuthTarget` (not native `PushComponent`/`EnvComponent`, not adaptive, not ITM UC
[Canetti2020]). Query and fuel bounds (`{tA}` and `∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)`)
appear only as hypotheses on the `Computational.Close` conjunct and never gate target test
admission (`Tests`). -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_source_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTSource wIn wOut control).Eligible control A) :
    let S := compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A
    (maliciousGMWAuthTarget 2 wIn wOut Q R).Eligible control S ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R),
        (maliciousGMW2WordOfBitOTSource wIn wOut control).Tests
          (sfePartyPort 2 wIn wOut) control A Cset Z →
        (maliciousGMWAuthTarget 2 wIn wOut Q R).Tests
          (sfePartyPort 2 wIn wOut) control S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z,
            ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimOfBitOTExtBound wOut Cset) ≤
              fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ)
              z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol S Cset
                Z κ) z (fuel₂ κ z)) := by
  have w := maliciousGMW2WordOfBitOTWitness_of_syncBarrier C control hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C (hAq κ))
    hf₁ hf₂

/-- Synchronous-barrier, static-corruption, fixed-circuit, `SteadyAdversaryAdmissible`,
pull-bridge `Computational.Profile.execCut` transfer into
`maliciousGMWAuthExecCutTarget` (not native `PushComponent`/`EnvComponent`, not adaptive, not ITM
UC [Canetti2020]). Query and fuel bounds (`{tA}` and `∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)`)
appear only as hypotheses on the `Computational.Close` conjunct and never gate target test
admission (`Tests`); `Computational.ExecCap` is certified on the
pull-model ideal execution. -/
theorem ucTypedPush_maliciousGMW2WordOfBitOT_execCut_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Eligible control A) :
    let S := compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A
    (maliciousGMWAuthExecCutTarget 2 wIn wOut C control).Eligible control S ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R),
        (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
          (sfePartyPort 2 wIn wOut) control A Cset Z →
        (maliciousGMWAuthExecCutTarget 2 wIn wOut C control).Tests
          (sfePartyPort 2 wIn wOut) control S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z,
            ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimOfBitOTExtBound wOut Cset) ≤
              fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ)
              z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol S Cset
                Z κ) z (fuel₂ κ z)) := by
  have w := maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier C control hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C (hAq κ))
    hf₁ hf₂

/-- Steadiness-free strict-PPT output law of the real `ucTypedPushSystem` execution at sufficient
real-side fuel, transferred from `isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut` by equality of
output distributions (not a Turing machine executing the push scheduler directly). -/
theorem isPPT_real_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ)
      z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut wIn wOut C control hA hcostA Cset hZ)
    hZq hAq hfuel

/-- Steadiness-free strict-PPT output law of the ideal `ucTypedPushSystem` execution with
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` at sufficient ideal-side fuel,
transferred from `isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut` by equality of output
distributions (not a Turing machine executing the push scheduler directly). -/
theorem isPPT_ideal_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimOfBitOTExtBound wOut Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ)
      z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut wIn wOut C control hA hcostA Cset hZ)
    hZq (fun κ => isExtQueryBounded_compSim_maliciousGMW2WordDummySimOfBitOT wIn wOut C (hAq κ))
    hfuel

/-! ### Asymmetric initial-state fuel-timeout thresholds -/

/-- **Full-corruption asymmetric fuel threshold:** at `Cset = Finset.univ`, on
`TypedPush.pushProbeEnv q`, the ideal run with `maliciousGMW2WordDummySimOfBitOT` times out for
every `fuel ≤ 2` and outputs `some true` from `3 = ucPullBridgeFuel 1 0` on, while the real run
with `dummyAdversary` times out for `fuel ≤ 4` and outputs `some true` from `5` on. Thus for every
`3 ≤ fuel₂`, the advantage is `1` when `fuel₁ ≤ 4` and `0` otherwise; the gap is a scheduler
timeout, not an attack. -/
theorem eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_univ_probe_threshold (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (q : RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
    (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (dummyAdversary 2 _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (maliciousGMW2WordDummySimOfBitOT wIn wOut C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  have hS : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Finset.univ).IsExtQueryBounded 0 := by
    simpa only [maliciousGMW2SimOfBitOTExtBound, ↓reduceIte] using
      isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Finset.univ
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none := by
    refine eval_run_ucTypedPushSystem_eq_pure_of_init fun sA _ sP _ => ?_
    rw [runFrom_env_ucSysState rfl rfl rfl,
      runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
      map_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
    cases out <;> simp [runFrom_zero, SchedulerState.stepNode, SchedulerState.stepEnv,
      SchedulerState.initial]
  have hilo (fuel) (hf : fuel ≤ 2) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf hi2
  have hihi (fuel) (hf : 3 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      hS hf, eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hihi fuel₂ hf₂, PMF.pure_map, Option.getD_some]
  split_ifs with hf₁
  · rw [eval_run_eq_pure_none_of_le real z hf₁ (eval_run_typedPush_pushProbeEnv_four _ _ q κ z),
      PMF.pure_map, Option.getD_none]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [eval_run_typedPush_pushProbeEnv_five _ Finset.univ q κ z (by omega),
      PMF.pure_map, Option.getD_some, Game.advantage_self]

private theorem handle_abort_maliciousGMW2WordDummySimOfBitOT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (sA : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).State) :
    ∃ f : GMWAuthIdealR 2 wOut → (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).State,
      ((maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).handle
        (maliciousGMW2OfBitOTOuterQ (wIn := wIn) .abort)).run sA =
      ProbOracleComp.query (.inr .query) >>= fun r₁ =>
        ProbOracleComp.query (.inr .abort) >>= fun _ =>
          pure (.inr (.inr (.inr (.inl .ack))), f r₁) := by
  have hor : (0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∈ Cset :=
    let ⟨⟨k, hk⟩, hr⟩ := hne0
    match k, hk with | 0, _ => .inl hr | 1, _ => .inr hr
  have hnotboth : ¬ ((0 : Fin 2) ∈ Cset ∧ (1 : Fin 2) ∈ Cset) := fun ⟨h0, h1⟩ =>
    hneU (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption)
  obtain ⟨⟨(sMul : (hComMulWordSimOfBitOT (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ Cset).State),
    (sAG : AGMWSimWordState)⟩, b⟩ := sA
  let sAG' := { sAG with parties := agmwSetAbortWord Cset sAG.parties }
  let b' (r₁ : GMWAuthIdealR 2 wOut) := BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
    { gmwSimSyncHonest C Cset (match r₁ with
        | .inr (.status st) => st.submitted | _ => fun _ => false) b.toAuthState with
      aborted := true }
  refine ⟨fun r₁ => ((sMul, sAG'), b' r₁), ?_⟩
  have hinner : (maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
      (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
        (NetQ := Unit) (NetR := Unit)
        ((fun sAG' =>
          ((Sum.inr (Sum.inl AGMWNetR.ack) :
            RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR)), sAG')) <$>
          agmwSimNetWord (gmwCapVal 2 wIn wOut C) Cset .abort sAG)) b =
      ProbOracleComp.query (.inr .query) >>= fun r₁ =>
        ProbOracleComp.query (.inr .abort) >>= fun _ =>
          pure ((.inr (.inl .ack), sAG'), b' r₁) := by
    dsimp only [agmwSimNetWord, agmwSimAbortWord, qAGMWIdealBack, liftSubNet, queryNet,
      ProbOracleComp.query]
    simp only [hor, hnotboth, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, subReply, bind_assoc, bind_map_left,
      map_bind, map_pure]
    refine (Machine.runFrom_bind (maliciousGMWAuthSim 2 wIn wOut C κ Cset)
      (ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))) _ b).trans ?_
    rw [Machine.runFrom_query]
    simp only [maliciousGMWAuthSim, StateT.run, hneU, hne0, ↓reduceIte, gmwPollSFEStatus,
      queryNet, bind_assoc, pure_bind]
    exact bind_congr fun r₁ => by rcases r₁ with _ | (_ | st) <;> rfl
  refine (maliciousGMW2OfBitOT_handle_outer wIn wOut C κ Cset .abort sMul sAG b).trans ?_
  refine (congrArg (Functor.map _) hinner).trans ?_
  exact (map_bind _ _ _).trans (bind_congr fun r₁ =>
    (map_bind _ _ _).trans (bind_congr fun _ =>
      (map_pure _ _).trans (by rcases r₁ with _ | (_ | st) <;> rfl)))

/-- **Partial-corruption asymmetric fuel threshold (reversing full corruption):** for every
singleton corruption set `Cset`, on `TypedPush.pushProbeEnv (maliciousGMW2OfBitOTOuterQ .abort)`,
the ideal run with `maliciousGMW2WordDummySimOfBitOT` issues two ideal backdoor queries (`.query`
then `.abort`), so it times out for every `fuel ≤ 6` and outputs `some true` from `7` on, whereas
the real run with `dummyAdversary` already outputs `some true` at `5`. Thus for every `5 ≤ fuel₁`,
the advantage is `1` when `fuel₂ ≤ 6` and `0` otherwise; the gap is a scheduler timeout, not an
attack. -/
theorem eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_abort_threshold (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := maliciousGMW2OfBitOTOuterQ (wIn := wIn) .abort
    let real := ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (maliciousGMW2WordDummySimOfBitOT wIn wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro q real ideal
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v := by
    refine eval_run_ucTypedPushSystem_eq_pure_of_init fun sA _ sP _ => ?_
    obtain ⟨f, hf⟩ := handle_abort_maliciousGMW2WordDummySimOfBitOT wIn wOut C hne0 hneU κ sA
    have hadv1 : (ucAdvComp (maliciousGMW2WordDummySimOfBitOT wIn wOut C) κ Cset).handle
        ⟨.advQuery, q⟩ (.idle sA) = pure (.emit .netQuery (.inr .query), .waiting _) :=
      (congrArg (fun p => ucAdvAction <$> UC.advance p) hf).trans rfl
    have hq (bq) (s : ((fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol κ Cset).State) :
        ∃ (r : _) (s' : ((fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol κ Cset).State),
          (ucProtoComp (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol κ Cset).handle
            ⟨.netQuery, .inr bq⟩ s = pure (.emit .netReply r, s') := ⟨_, _, rfl⟩
    obtain ⟨_, sP₁, hp₁⟩ := hq .query sP
    obtain ⟨_, _, hp₂⟩ := hq .abort sP₁
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_env_ucSysState rfl rfl rfl, runFrom_adv_ucSysState rfl rfl (hne _) hadv1,
      runFrom_proto_ucSysState rfl rfl (hne _) hp₁, runFrom_adv_ucSysState rfl rfl (hne _) rfl,
      runFrom_proto_ucSysState rfl rfl (hne _) hp₂, runFrom_adv_ucSysState rfl rfl (hne _) rfl]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runFrom_zero, map_pure, ProbComp.eval_pure]
      rfl
    · rw [runFrom_env_ucSysState rfl rfl rfl, runFrom_zero, map_pure, ProbComp.eval_pure]
      rfl
  have hilo (fuel) (hf : fuel ≤ 6) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf (hi 0 none (.inl ⟨rfl, rfl⟩))
  have hihi (fuel) (hf : 7 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero ideal z (by simp [hi 1 (some true) (.inr ⟨rfl, rfl⟩)]) hf).trans
      (hi 1 (some true) (.inr ⟨rfl, rfl⟩))
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec,
    eval_run_typedPush_pushProbeEnv_five _ Cset q κ z hf₁, PMF.pure_map, Option.getD_some]
  split_ifs with hf₂
  · rw [hilo fuel₂ hf₂, PMF.pure_map, Option.getD_none]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [hihi fuel₂ (by omega), PMF.pure_map, Option.getD_some, Game.advantage_self]

/-! ### Non-vacuous closed instances -/

private abbrev idCircuit2 : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  Circuit.wiring Boolean.signature id

/-- Non-vacuity of `ucTypedPush_maliciousGMW2WordOfBitOT_execCut_witness_of_syncBarrier` and both
steadiness-free `IsPPT` output laws at `Cset = {1}` with the non-trivial querying environment
`pushProbeEnv (maliciousGMW2OfBitOTOuterQ .abort)` (1 real adversary query; fuels `5` and `15`). -/
private example :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfBitOTNetR)
    let qA := maliciousGMW2OfBitOTOuterQ (wIn := 1) .abort
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ := pushProbeEnv qA
    let S := compSim (maliciousGMW2WordDummySimOfBitOT 1 1 idCircuit2) D
    let rE κ z := TypedPush.exec
      (ucTypedPushSystem (maliciousGMW2WordProtocolOfBitOT 1 1 idCircuit2) D {1} Z κ) z 5
    let iE κ z := TypedPush.exec
      (ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 1 1 idCircuit2)).toProtocol S {1} Z κ)
      z 15
    (maliciousGMWAuthExecCutTarget 2 1 1 idCircuit2 port).Tests (sfePartyPort 2 1 1) port S {1} Z ∧
      Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  intro port D qA Z S rE iE
  have hD := maliciousGMW2WordOfBitOTSource_eligible_dummy 1 1
  have hZ : Z.IsPPT (sfePartyPort 2 1 1) port :=
    ((IsOraclePPTOn.query_take ((WordInterface.exec (sfePartyPort 2 1 1) port).channel (.inr qA))
      (ComputableInPolyTime.const
        ((WordInterface.exec (sfePartyPort 2 1 1) port).request (.inr qA)))
      (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)).map
      (ComputableInPolyTime.const true)).congr fun _ _ _ _ => by
        simp only [Z, pushProbeEnv, queryAdv, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
          Function.comp_def]
        rfl
  have hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 1 1) port).requestCost (Z κ z) (B (κ, z)) :=
    ⟨fun _ => (WordInterface.exec (sfePartyPort 2 1 1) port).requestCost
        (Sum.inr (Sum.inr qA) : ℕ ⊕ (Fin 2 × SFEInput (BitString 1)) ⊕ _), .const _,
      fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query _ (Sum.inr qA))⟩
  obtain ⟨_, hwit⟩ :=
    ucTypedPush_maliciousGMW2WordOfBitOT_execCut_witness_of_syncBarrier idCircuit2 port hD
  obtain ⟨hT, hcl⟩ := hwit {1} Z ⟨hZ, hcost⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hDq : ∀ κ, (D κ {1}).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  exact ⟨hT, hcl hZq hDq (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut 1 1 idCircuit2 port hD.1
      hD.2.requestCostBounded {1} ⟨hZ, hcost⟩ hZq hDq fun _ _ => by decide,
    isPPT_ideal_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut 1 1 idCircuit2 port hD.1
      hD.2.requestCostBounded {1} ⟨hZ, hcost⟩ hZq hDq fun _ _ => by decide⟩

/-- External-query budget values across all four cases, one external-query pre-state sharpness
refutation (`¬ (S 0 {1}).IsExtQueryBounded 5`), non-trivial error `< 1`,
`Game.IndistinguishableWithin` on a 1-query environment at `{1}`, one fuel-4 push-vs-pull
indistinguishability refutation, and reversed equal-fuel timeout separations (`4` at
`Finset.univ` vs. `6` and `7` at `{1}` on `.abort`). -/
private example (z : List Bool) :
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 idCircuit2
    let F := (fsfe (MPC.circuitFunctionality 2 1 1 idCircuit2)).toProtocol
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 idCircuit2
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfBitOTNetR)
    let qA := maliciousGMW2OfBitOTOuterQ (wIn := 1) .abort
    let adv Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem π D Cset (pushProbeEnv qA) 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem F S Cset (pushProbeEnv qA) 0) z f).eval
    maliciousGMW2SimOfBitOTExtBound 1 (Finset.univ : Finset (Fin 2)) = 0 ∧
      maliciousGMW2SimOfBitOTExtBound 1 (∅ : Finset (Fin 2)) = 2 ∧
      maliciousGMW2SimOfBitOTExtBound 0 ({1} : Finset (Fin 2)) = 5 ∧
      maliciousGMW2SimOfBitOTExtBound 1 ({1} : Finset (Fin 2)) = 6 ∧
      ¬ (S 0 {1}).IsExtQueryBounded 5 ∧
      (∃ κ, maliciousGMW2WordOfBitOTErr 1 1 idCircuit2 κ 1 < 1) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame π D fun _ _ => ucPullBridgeFuel 1 1)
        (ucTypedPushGame F (compSim S D) fun _ _ => ucPullBridgeFuel 1 6)
        (fun κ (_ : Unit) test => test.corrupted = {1} ∧
          ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1)
        (fun κ _ => maliciousGMW2WordOfBitOTErr 1 1 idCircuit2 κ 1) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π D fun _ _ => 4) (ucGame F S)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      adv Finset.univ 4 = 1 ∧ adv {1} 6 = 1 ∧ adv {1} 7 = 0 := by
  intro π F S D qA adv
  have hneg := negligible_maliciousGMW2WordOfBitOTErr 1 1 idCircuit2 (.const 1)
  have hlt : ∃ κ, maliciousGMW2WordOfBitOTErr 1 1 idCircuit2 κ 1 < 1 := by
    simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists
  have hind := ucTypedPush_maliciousGMW2WordOfBitOT_indistinguishableWithin_of_syncBarrier 1 1
    idCircuit2 D (Within := fun κ (_ : Unit) test => test.corrupted = {1} ∧
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1)
    (q := fun _ _ => 1)
    (fuel₁ := fun _ _ => ucPullBridgeFuel 1 1) (fuel₂ := fun _ _ => ucPullBridgeFuel 1 6)
    fun κ _ test ⟨hC, hZ⟩ =>
      ⟨1, 1, hZ, Machine.isExtQueryBounded_id _, le_rfl,
        (by
          rw [hC]
          decide),
        .inr (by
          have h := Machine.isExtQueryBounded_link
            (Machine.isExtQueryBounded_liftRight _ (Machine.isExtQueryBounded_id _ :
              (D κ test.corrupted).IsExtQueryBounded 1)) hZ
          have h' : ProbOracleComp.IsQueryBounded
              (absorbAdversary test.corrupted D test.env κ test.aux) (max 1 1 * 1) := h
          simpa only [max_self, Nat.one_mul] using h')⟩
  obtain ⟨_, _, hu⟩ := eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_univ_probe_threshold
    1 1 idCircuit2 qA 0 z
  obtain ⟨_, _, ha⟩ := eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_abort_threshold
    1 1 idCircuit2 (Cset := {1}) (by decide) (by decide) 0 z
  refine ⟨by decide, by decide, by decide, by decide,
    fun h => absurd ((isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff 1 1 idCircuit2 0
      {1} 5).mp h) (by decide), hlt, hind,
    not_ucTypedPushGame_indistinguishableWithin_four π F S (κ := 0) (r := ()) (C := {1}) (q := qA)
      (z := z) trivial (by norm_num), ?_, ?_, ?_⟩
  · simpa only [adv, π, F, S, D, qA] using (hu 4 4 (by decide)).trans (ite_eq_left (by decide))
  · simpa only [adv, π, F, S, D, qA] using (ha 6 6 (by decide)).trans (ite_eq_left (by decide))
  · simpa only [adv, π, F, S, D, qA] using (ha 7 7 (by decide)).trans (ite_eq_right (by decide))

end Cslib.Crypto.Protocols.UC
