/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Machine.RunsTo
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Realization of `fHComMul`

This module transfers the two-party XOR-homomorphic commitment functionality with cross-party
committed multiplication `fHComMul cap` and its realization by `hComMulProtocol cap` from the
pull-based UC model into the statically typed three-role pull-to-push bridge `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`). It treats both the function-valued
pair (`hComMulProtocol cap`, `fHComMul cap`) and its word-state counterpart
(`hComMulWordProtocol cap`, `fHComMulWord cap`), which carries the strict-PPT certificates.

## Model and scope

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A C Z κ`, which wraps a pull-model protocol, adversary, and environment.
  Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive corruptions, and
  equivalence with the interactive Turing machine model of [Canetti2020] are outside scope.
* **Hybrid model:** two parties, one session of the outer protocol, static corruption
  `C : Finset (Fin 2)`, over ideal `fHComAnd (mulExtCap cap)` and
  `(fotFixedLen mulOTLen).multiSession MulOTSID` (or their word-state versions). The end-to-end
  bit-OT instantiation `hComMulProtocolOfFot` is not lifted here.
* **Unconditional error:** the distinguishing advantage is at most
  `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for every adversary and environment meeting the stated
  external-query bounds, and exactly `0` when both parties are honest or both are corrupted. No
  hardness assumption is used.
* **Fuel:** if the environment makes at most `bZ` external queries and each adversary activation at
  most `tA`, the real run is decided by `ucPullBridgeFuel bZ tA` steps and the ideal run by
  `ucPullBridgeFuel bZ (4 * tA)` steps, since each simulator activation makes at most `4` external
  queries. The constant `4` cannot be lowered to `3` for `hComMulSim`.
* **Honest-run completion covers the commitment interface:** `hComMulXorOpenEnv` drives two
  commitments and the homomorphic opening of their XOR. It does not drive a multiplication session;
  pull-model completeness of a full session is `eval_exec_hComMulHonestEnv` in
  `HComMulCompleteness.lean`.
* **Execution-capped layer:** the `Computational.Profile.execCut` statements inherit the source
  profile `hComMulExecCutSource` (`SteadyAdversaryAdmissible` adversaries, environments with a
  polynomial-time computable unary request-cost bound, uniform auxiliary-input samplers). `ExecCap`
  is certified for the pull-model execution, and the strict-PPT output laws are transferred through
  equality of output distributions rather than by a machine running `TypedPush` directly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulXorOpenEnv`: five-query honest environment in which party `0`
  commits `a` and `b`, opens their XOR, and party `1` checks the delivered value.

## Main results

* `isExtQueryBounded_hComMulSim`, `isExtQueryBounded_hComMulSimWord`,
  `not_isExtQueryBounded_hComMulSim_three`: external-query budget `4` of both simulators, sharp for
  `hComMulSim`.
* `isQueryBounded_run_ucTypedPushSystem_hComMul`: sampling-call budgets of real and ideal runs at
  every fuel.
* `ucTypedPush_hComMul_concrete_bound`, `ucTypedPush_hComMul_indistinguishableWithin`: zero timeout
  probability, statistical bound, and exact equality for `∅` and `{0, 1}`.
* `ucTypedPush_hComMulWord_execCut_concrete_bound`, `ucTypedPush_hComMulWord_execCut_witness`:
  `Computational.RuntimeBudget`-indexed and asymptotic transfers into the `Profile.execCut` target.
* `isPPT_exec_ucTypedPushSystem_hComMulWord_execCut`: strict-PPT output laws of both runs.
* `eval_run_ucTypedPushSystem_hComMul_xorOpen_threshold`,
  `eval_run_ucTypedPushSystem_hComMulWord_xorOpen_threshold`: `hComMulXorOpenEnv` times out with
  probability `1` at every fuel up to `12` and outputs `true` with probability `1` from `13` on.

All results are original to this library; no cited source states them.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on UC realization.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: background
  on the UC commitment interface extended by `fHComMul`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
  HComMulSimWord HComMulSimWord.Internal
open scoped NNReal

/-! ### External-query and sampling budgets -/

/-- Each activation of `hComMulSim cap` makes at most `4` external queries, for every capacity,
security parameter, and corruption set. -/
theorem isExtQueryBounded_hComMulSim (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComMulSim cap κ C).IsExtQueryBounded 4 :=
  Machine.IsBounded.isExtQueryBounded (by simpa using hComMulSim_polyBounded cap κ C)

private theorem extBounded_qIdealBack_bind {β : Type} {bq : HComMulBackdoor}
    {k : HComMulBackR → ProbOracleComp HComMulIdealNetSpec β} {n : ℕ}
    (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) n) :
    ProbOracleComp.IsQueryBounded (qIdealBack bq >>= k) (n + 1) :=
  (((ProbOracleComp.IsQueryBounded.query (spec := HComMulIdealNetSpec) (.inr bq)).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0).bind hk).mono (Nat.add_comm 1 n).le

private theorem extBounded_qIdealHComBack_bind {β : Type} {bq : HComAndBackdoor}
    {k : Option HComAndOutput → ProbOracleComp HComMulIdealNetSpec β} {n : ℕ}
    (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) n) :
    ProbOracleComp.IsQueryBounded (qIdealHComBack bq >>= k) (n + 1) :=
  (((extBounded_qIdealBack_bind (n := 0) fun r => by cases r <;> exact .pure _ 0)).bind hk).mono
    (Nat.add_comm 1 n).le

private theorem extBounded_qIdealParty_bind {β : Type} {i : Fin 2} {x : HComMulInput}
    {k : Option HComMulOutput → ProbOracleComp HComMulIdealNetSpec β} {n : ℕ}
    (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) n) :
    ProbOracleComp.IsQueryBounded (qIdealParty i x >>= k) (n + 1) :=
  (((ProbOracleComp.IsQueryBounded.query (spec := HComMulIdealNetSpec)
    (.inl (i, x))).bind_zero_right fun r => by cases r <;> exact .pure _ 0).bind hk).mono
      (Nat.add_comm 1 n).le

/-- Each activation of the word-state simulator `hComMulSimWord cap` makes at most `4` external
queries, for every capacity, security parameter, and corruption set. -/
theorem isExtQueryBounded_hComMulSimWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComMulSimWord cap κ C).IsExtQueryBounded 4 := fun q s => by
  have hs (K : ℕ) (o : Option (List Bool)) :
      ProbOracleComp.IsQueryBounded (sampleOrPure K o) 0 := by
    cases o with
    | some bs => exact .pure bs 0
    | none => exact .sample _
  rcases q with _ | q | ⟨j, ⟨i, x⟩ | bq⟩
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases q
    all_goals dsimp only [simNetWord, simInitRWord, simRespondChal1Word, simSendChal2Word,
      simVerifyChal2Word, simOpenDWord, simCommitUWord, simFinish0Word, simStartOT1Word,
      simCommitOT1Word, simCheck0ComWord, simSendChal1Word, simVerifyChal1Word,
      simRespondChal2Word, simOpenEWord, simCommitVWord, simFinish1Word, simAbortPartyWord]
    all_goals repeat' first
      | with_reducible exact .pure _ _
      | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | with_reducible refine extBounded_qIdealBack_bind fun _ => ?_
      | with_reducible refine extBounded_qIdealHComBack_bind fun _ => ?_
      | with_reducible refine extBounded_qIdealParty_bind fun _ => ?_
      | with_reducible refine (hs _ _).bind_zero_left fun _ => ?_
      | split
  · fin_cases j <;> refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    · cases x
      all_goals
        dsimp only [simSub0Word, simSub0PartyWord]
        repeat' first
          | with_reducible exact .pure _ _
          | with_reducible refine extBounded_qIdealHComBack_bind fun _ => ?_
          | with_reducible refine extBounded_qIdealParty_bind fun _ => ?_
          | split
    · dsimp only [simSub1Word]
      split_ifs <;> exact .pure _ _
  · fin_cases j <;> refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    · rcases bq with ⟨_, _ | _ | _ | _ | _⟩ | _ | _ | _
      all_goals
        dsimp only [simSub0Word, simSub0BackWord]
        repeat' first
          | with_reducible exact .pure _ _
          | with_reducible refine extBounded_qIdealBack_bind fun _ => ?_
          | with_reducible refine extBounded_qIdealHComBack_bind fun _ => ?_
          | split
    · dsimp only [simSub1Word, simSub1BackWord]
      repeat' first
        | with_reducible exact .pure _ _
        | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        | with_reducible refine (hs _ _).bind_zero_left fun _ => ?_
        | split

/-- The external-query budget `4` of `isExtQueryBounded_hComMulSim` cannot be lowered to `3`: at
`C = {0}`, `commitV` polls the output slot, submits `reqMul` for the corrupted party, and issues
`computeMul` and `commitMulOut`. -/
theorem not_isExtQueryBounded_hComMulSim_three (κ : ℕ) :
    ¬ (hComMulSim (fun _ => 4) κ {0}).IsExtQueryBounded 3 := fun h => by
  have h0 := h (.inr (.outer (.commitV 0)))
    { hyb := { p1 := { req := fun _ => some ⟨0, 1, 2, 3⟩, beaverE := fun _ => some false } }
      hcom := { hcom := { bank := fun _ =>
        { cap := 0, opened := fun _ => some false, openDelivered := fun _ => true } } }
      ot := fun _ => { msgLen := 0 } }
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 (Sum.inr (.hcomAnd none))
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (Sum.inl none)
  have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).2 (Sum.inr .ack)
  exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h3).1 (by simp)

private theorem isExtQueryBounded_compSim_four {Q R : Type}
    {S : Adversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR) (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR)}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    {κ : ℕ} {C : Finset (Fin 2)} {tA : ℕ} (hS : (S κ C).IsExtQueryBounded 4)
    (hA : (A κ C).IsExtQueryBounded tA) :
    ((compSim S A) κ C).IsExtQueryBounded (4 * tA) := by
  rw [Nat.mul_comm]
  exact hA.comp hS

/-- Sampling-call budgets of the real and ideal `ucTypedPushSystem` runs of `hComMulProtocol cap`
and `fHComMul cap` at every fuel, including fuel below `ucPullBridgeFuel`, when each adversary
activation makes at most `qA` calls and the environment at most `qZ` calls in total. -/
theorem isQueryBounded_run_ucTypedPushSystem_hComMul (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    {κ qA qZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel₁ fuel₂ : ℕ) :
    (TypedPush.run (ucTypedPushSystem (hComMulProtocol cap) A C Z κ) z fuel₁).IsQueryBounded
        (qA + (4 * κ + 9) + fuel₁ * max qZ (max qA (4 * κ + 9))) ∧
      (TypedPush.run (ucTypedPushSystem (fHComMul cap).toProtocol
          (compSim (hComMulSim cap) A) C Z κ) z fuel₂).IsQueryBounded
        (ucCompSimBound 4 qA + 1 + fuel₂ * max qZ (max (ucCompSimBound 4 qA) 1)) := by
  have hP : (hComMulProtocol cap κ C).IsBounded (4 * κ + 9) := by
    simpa using hComMulProtocol_polyBounded cap κ C
  have hF : ((fHComMul cap).toProtocol κ C).IsBounded 1 := by
    simpa using fHComMul_polyBounded cap κ C
  have hS : (hComMulSim cap κ C).IsBounded 4 := by simpa using hComMulSim_polyBounded cap κ C
  have hSA : ((compSim (hComMulSim cap) A) κ C).IsBounded (ucCompSimBound 4 qA) := hA.comp hS
  exact ⟨isQueryBounded_run_ucTypedPushSystem hP hA hZ fuel₁,
    isQueryBounded_run_ucTypedPushSystem hF hSA hZ fuel₂⟩

/-! ### Concrete statistical transfer for `hComMulProtocol` -/

/-- **Concrete `UC.TypedPush` realization of `fHComMul cap`:** for every adversary, environment, and
static corruption set, once the fuels meet `ucPullBridgeFuel bZ tA` and
`ucPullBridgeFuel bZ (4 * tA)`, both runs have zero timeout probability and their outputs have
distinguishing advantage at most `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. The output distributions are
equal when both parties are honest or both are corrupted. -/
theorem ucTypedPush_hComMul_concrete_bound (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂) :
    let real := ucTypedPushSystem (hComMulProtocol cap) A C Z κ
    let ideal := ucTypedPushSystem (fHComMul cap).toProtocol (compSim (hComMulSim cap) A) C Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
      (((0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C) →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := isExtQueryBounded_compSim_four (isExtQueryBounded_hComMulSim cap κ C) hA
  have hr : (TypedPush.exec real z fuel₁).eval =
      (UC.exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C (absorbAdversary C A Z) κ
        z).eval := by
    rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁, exec_eq_exec_dummy _ A C Z κ z]
  have hi : (TypedPush.exec ideal z fuel₂).eval =
      (UC.exec (fHComMul cap).toProtocol (hComMulSim cap) C (absorbAdversary C A Z) κ z).eval := by
    rw [eval_exec_ucTypedPushSystem _ _ C Z κ z hZ hS hfuel₂, exec_compSim _ _ A C Z κ z]
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuel₂, ?_, fun hC => ?_⟩
  · rw [hr, hi]
    exact advantage_hComMul_dummy_le cap C (absorbAdversary C A Z) κ z
  · rw [hr, hi]
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact eval_exec_hComMul_bothCorrupt cap κ h0 (hC.mp h0) _ z
    · exact eval_exec_hComMul_bothHonest cap κ h0 (fun h1 => h0 (hC.mpr h1)) _ z

/-- `Game.IndistinguishableWithin` form of `ucTypedPush_hComMul_concrete_bound`, over any resource
type and admission predicate whose tests meet the external-query and fuel bounds. -/
theorem ucTypedPush_hComMul_indistinguishableWithin (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 HComMulInput HComMulOutput Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComMulProtocol cap) A fuel₁)
      (ucTypedPushGame (fHComMul cap).toProtocol (compSim (hComMulSim cap) A) fuel₂) Within
      (fun κ _ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  have ⟨_, _, hadv, _⟩ := ucTypedPush_hComMul_concrete_bound cap A test.corrupted test.env κ
    test.aux hZ hA hf₁ hf₂
  exact hadv

/-! ### `Profile.execCut` transfer for `hComMulWordProtocol` -/

/-- **Concrete `Computational.RuntimeBudget` transfer:** a test admitted by
`hComMulExecCutRuntimeSource` at budget `b` is admitted by `hComMulExecCutRuntimeTarget` at the same
budget, and its sampled `ucTypedPushSystem` executions have distinguishing advantage at most
`cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` once the fuels meet the pull-bridge budgets on the sampler's
support. `PolynomiallyBounded cap` is not required. -/
theorem ucTypedPush_hComMulWord_execCut_concrete_bound {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulExecCutSource control).Eligible control A) {κ : ℕ}
    {b : Computational.RuntimeBudget} {C : Finset (Fin 2)}
    {Z : Environment 2 HComMulInput HComMulOutput Q R} {draw : Computational.Sampler}
    (hT : (hComMulExecCutRuntimeSource control).tester κ b A C Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (4 * tA) ≤ fuel₂ z) :
    (hComMulExecCutRuntimeTarget cap control).tester κ b (compSim (hComMulSimWord cap) A) C Z
        draw ∧
      Game.advantage
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (hComMulWordProtocol cap) A C Z κ') z (fuel₁ z)) draw κ)
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (fHComMulWord cap).toProtocol (compSim (hComMulSimWord cap) A) C Z κ')
          z (fuel₂ z)) draw κ) ≤
        (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have hS := isExtQueryBounded_compSim_four (isExtQueryBounded_hComMulSimWord cap κ C) hAq
  refine ⟨(hComMulWord_execCut_concreteWitness hcap control hA).carry κ b C Z draw hT,
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_⟩
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z (hZq z hz) hAq (hfuel₁ z hz),
    eval_exec_ucTypedPushSystem _ _ C Z κ z (hZq z hz) hS (hfuel₂ z hz)]
  exact advantage_hComMulWord_compSim_le cap A C Z κ z

/-- **Asymptotic `Computational.Profile.execCut` transfer:** for each eligible adversary `A`, the
single simulator `compSim (hComMulSimWord cap) A` is eligible for
`hComMulExecCutTarget cap control`, every admitted test stays admitted (including
`Computational.ExecCap` on the pull-model ideal execution), and the `ucTypedPushSystem` executions
are `Computational.Close` at every fuel schedule meeting `ucPullBridgeFuel (bZ κ z) (4 * tA κ)`. -/
theorem ucTypedPush_hComMulWord_execCut_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulExecCutSource control).Eligible control A) :
    (hComMulExecCutTarget cap control).Eligible control (compSim (hComMulSimWord cap) A) ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R),
        (hComMulExecCutSource control).Tests hcomMulPartyPort control A C Z →
        (hComMulExecCutTarget cap control).Tests hcomMulPartyPort control
          (compSim (hComMulSimWord cap) A) C Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (4 * tA κ) ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (hComMulWordProtocol cap) A C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem (fHComMulWord cap).toProtocol
              (compSim (hComMulSimWord cap) A) C Z κ) z (fuel κ z)) := by
  have w := hComMulWord_execCut_admissible_witness hcap hcapPoly control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun {bZ tA fuel} hZq hAq hfuel => ?_⟩⟩
  exact typedPush_of_close (w.close C Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_four (isExtQueryBounded_hComMulSimWord cap κ C) (hAq κ))
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z)) hfuel

/-- Strict-PPT output laws of the real and ideal `ucTypedPushSystem` executions at sufficient fuel,
transferred from the pull model through equality of output distributions. Neither
`SteadyAdversaryAdmissible` nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_exec_ucTypedPushSystem_hComMulWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : A.IsPPT hcomMulRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hcomMulRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComMulInput HComMulOutput Q R}
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (4 * tA κ) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
        (ucTypedPushSystem (hComMulWordProtocol cap) A C Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fHComMulWord cap).toProtocol
        (compSim (hComMulSimWord cap) A) C Z κ) z (fuel₂ κ z)) :=
  ⟨(isPPT_real_exec_hComMulWord_execCut hcap hA hAcost C hZ hcost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ A C Z κ z (hZq κ z) (hAq κ) (hfuel₁ κ z)).symm,
    (isPPT_ideal_exec_hComMulWord_execCut hcap hA hAcost C hZ hcost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZq κ z)
        (isExtQueryBounded_compSim_four (isExtQueryBounded_hComMulSimWord cap κ C) (hAq κ))
        (hfuel₂ κ z)).symm⟩

/-! ### Honest homomorphic-opening run and its exact fuel threshold -/

/-- Honest five-query environment: party `0` commits `a` to slot `0` and `b` to slot `1` and opens
the linear combination `[0, 1]`, the network delivers the opening, and party `1` accepts when it
receives `a ^^ b`. -/
@[expose] def hComMulXorOpenEnv (a b : Bool) :
    Environment 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := HComMulExecSpec) (.inl (0, .commit 0 a))
  let _ ← ProbOracleComp.query (spec := HComMulExecSpec) (.inl (0, .commit 1 b))
  let _ ← ProbOracleComp.query (spec := HComMulExecSpec) (.inl (0, .openLin [0, 1]))
  let _ ← ProbOracleComp.query (spec := HComMulExecSpec)
    (.inr (.inr (.sub 0 (.inr (.hcom ⟨0, .deliverOpen [0, 1]⟩)))))
  let out ← ProbOracleComp.query (spec := HComMulExecSpec) (.inl (1, .queryOpen [0, 1]))
  return out == some (.openedLin [0, 1] (a ^^ b))

private theorem eval_exec_fHComMul_xorOpen (cap : ℕ → ℕ) (κ : ℕ) (hcap : 2 ≤ cap κ) (a b : Bool)
    (z : List Bool) :
    (UC.exec (fHComMul cap).toProtocol (hComMulSim cap) ∅ (hComMulXorOpenEnv a b) κ z).eval =
      PMF.pure true := by
  let M := execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ ∅
  have hP {sS : HComMulSimState} {sF : HComMulState} (i : Fin 2) (x : HComMulInput)
      {k : Option HComMulOutput → ProbOracleComp HComMulExecSpec Bool}
      (hk : M.RunsTo (sS, (sF.stepInput i x).2) (k (sF.stepInput i x).1) fun y => y.1 = true) :
      M.RunsTo (sS, sF) (ProbOracleComp.query (spec := HComMulExecSpec) (.inl (i, x)) >>= k)
        fun y => y.1 = true :=
    Machine.RunsTo.query_bind_of_eq ((closeEval_sim_inl cap κ ∅ i x sS sF).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte]
      rfl)) hk
  have h0 : 0 < cap κ := by omega
  have h1 : 1 < cap κ := by omega
  refine Machine.RunsTo.eval_run_of_init_pure
    (s₀ := (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) ∅)) rfl ?_
  refine hP 0 (.commit 0 a) (hP 0 (.commit 1 b) (hP 0 (.openLin [0, 1]) ?_))
  refine Machine.RunsTo.query_bind_of_eq (closeEval_sim_sub0 cap κ ∅
    (.inr (.hcom ⟨0, .deliverOpen [0, 1]⟩)) _ _ ?_) ?_
  · simp [HComMulState.init, HComMulState.stepInput, HComMulState.stepHComAnd, HComMulState.cap,
      HComAndState.init, HCom2State.init, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepSender, HComState.allCommitted, h0, h1]
  refine hP 1 (.queryOpen [0, 1]) (Machine.RunsTo.pure ?_)
  simp [HComMulState.init, HComMulState.stepInput, HComMulState.stepHComAnd, HComMulState.cap,
    HComAndState.init, HCom2State.init, HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepSender, HComState.stepReceiver, HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, HComState.stepBackdoor, HComState.allCommitted, xorBits,
    HComOutput.toAnd, HComAndOutput.toMul, h0, h1]

private theorem xorOpen_threshold_of_exec {NQ NR : Type}
    {π : Protocol 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR}
    {φ : Protocol 2 HComMulInput HComMulOutput NQ NR}
    {S : ExecAdversary 2 HComMulInput HComMulOutput NQ NR
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR)}
    {κ : ℕ} {a b : Bool} {z : List Bool} (hS : (S κ ∅).IsExtQueryBounded 4)
    (hπ : (UC.exec π (dummyAdversary 2 _ _) ∅ (hComMulXorOpenEnv a b) κ z).eval = PMF.pure true)
    (hφ : (UC.exec φ S ∅ (hComMulXorOpenEnv a b) κ z).eval = PMF.pure true) :
    let real := ucTypedPushSystem π (dummyAdversary 2 _ _) ∅ (hComMulXorOpenEnv a b) κ
    let ideal := ucTypedPushSystem φ S ∅ (hComMulXorOpenEnv a b) κ
    (∀ fuel, fuel ≤ 12 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 13 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 19 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 19 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 12 then 1 else 0 := by
  intro real ideal
  have hcost (t : ℕ) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (t + 1))))
      (hComMulXorOpenEnv a b κ z) (2 * (t + 1) + 8) :=
    (ProbOracleComp.isCostBounded_query_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono (by simp; omega)
  have hlo (fuel) (hf : fuel ≤ 12) : (TypedPush.run real z fuel).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none π ∅ _ κ z (k := 12) (fun _ _ _ _ _ => rfl) hf
  have hhi (fuel) (hf : 13 ≤ fuel) :
      (TypedPush.run real z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ _ κ z (hcost 1)
      (Machine.isExtQueryBounded_id _) hf, hπ, PMF.pure_map]
  have hid (fuel) (hf : 19 ≤ fuel) :
      (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z (hcost 4) hS hf, hφ, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hid fuel₂ hf₂, PMF.pure_map, Option.getD_some]
  split_ifs with hf
  · rw [hlo fuel₁ hf, PMF.pure_map, Option.getD_none]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [hhi fuel₁ (by omega), PMF.pure_map, Option.getD_some, Game.advantage_self]

/-- **Honest completion and exact fuel threshold of the homomorphic opening:** when `2 ≤ cap κ`, the
run of `hComMulProtocol cap` under `hComMulXorOpenEnv a b` with the dummy adversary at `C = ∅` times
out with probability `1` at every fuel up to `12` and outputs `true` with probability `1` at every
fuel from `13` on (below the generic budget `ucPullBridgeFuel 5 1 = 21`). The ideal run with
`hComMulSim cap` outputs `true` from fuel `19` on, so the advantage drops from `1` to `0` exactly at
real fuel `13`; the gap below it is a scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPushSystem_hComMul_xorOpen_threshold (cap : ℕ → ℕ) {κ : ℕ}
    (hcap : 2 ≤ cap κ) (a b : Bool) (z : List Bool) :
    let real := ucTypedPushSystem (hComMulProtocol cap) (dummyAdversary 2 _ _) ∅
      (hComMulXorOpenEnv a b) κ
    let ideal := ucTypedPushSystem (fHComMul cap).toProtocol (hComMulSim cap) ∅
      (hComMulXorOpenEnv a b) κ
    (∀ fuel, fuel ≤ 12 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 13 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 19 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 19 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 12 then 1 else 0 :=
  have hi := eval_exec_fHComMul_xorOpen cap κ hcap a b z
  xorOpen_threshold_of_exec (isExtQueryBounded_hComMulSim cap κ ∅)
    ((eval_exec_hComMul_bothHonest cap κ (Finset.notMem_empty 0) (Finset.notMem_empty 1) _ z).trans
      hi) hi

/-- Word-state counterpart of `eval_run_ucTypedPushSystem_hComMul_xorOpen_threshold`: honest
completion and the exact fuel threshold `12` versus `13` for `hComMulWordProtocol cap` against
`fHComMulWord cap` with `hComMulSimWord cap`, when `2 ≤ cap κ`. -/
theorem eval_run_ucTypedPushSystem_hComMulWord_xorOpen_threshold (cap : ℕ → ℕ) {κ : ℕ}
    (hcap : 2 ≤ cap κ) (a b : Bool) (z : List Bool) :
    let real := ucTypedPushSystem (hComMulWordProtocol cap) (dummyAdversary 2 _ _) ∅
      (hComMulXorOpenEnv a b) κ
    let ideal := ucTypedPushSystem (fHComMulWord cap).toProtocol (hComMulSimWord cap) ∅
      (hComMulXorOpenEnv a b) κ
    (∀ fuel, fuel ≤ 12 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 13 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 19 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 19 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 12 then 1 else 0 :=
  have hi := (eval_exec_fHComMulWord_hComMulSimWord_eq cap ∅ (hComMulXorOpenEnv a b) κ z).trans
    (eval_exec_fHComMul_xorOpen cap κ hcap a b z)
  xorOpen_threshold_of_exec (isExtQueryBounded_hComMulSimWord cap κ ∅)
    ((eval_exec_hComMulWord_bothHonest cap κ (Finset.notMem_empty 0) (Finset.notMem_empty 1) _
      z).trans hi) hi

/-! ### Closed instances -/

/-- At capacity `4`, one scheduler step separates certain timeout from certain acceptance, and both
thresholds lie strictly below the generic pull-bridge budgets. -/
private example (κ : ℕ) (a b : Bool) (z : List Bool) :
    (TypedPush.run (ucTypedPushSystem (hComMulProtocol fun _ => 4) (dummyAdversary 2 _ _) ∅
        (hComMulXorOpenEnv a b) κ) z 12).eval = PMF.pure none ∧
      (TypedPush.run (ucTypedPushSystem (hComMulProtocol fun _ => 4) (dummyAdversary 2 _ _) ∅
        (hComMulXorOpenEnv a b) κ) z 13).eval = PMF.pure (some true) ∧
      13 < ucPullBridgeFuel 5 1 ∧ 19 < ucPullBridgeFuel 5 4 := by
  obtain ⟨hlo, hhi, _⟩ := eval_run_ucTypedPushSystem_hComMul_xorOpen_threshold (fun _ => 4)
    (κ := κ) (by decide) a b z
  exact ⟨hlo 12 le_rfl, hhi 13 le_rfl, by decide, by decide⟩

/-- The hypotheses of `ucTypedPush_hComMulWord_execCut_witness` are met at capacity `4` by the dummy
adversary and a constant environment, for every corruption set. -/
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let Z : Environment 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => pure true
    (hComMulExecCutTarget (fun _ => 4) hcomMulRealNetPort).Tests hcomMulPartyPort
        hcomMulRealNetPort (compSim (hComMulSimWord fun _ => 4) D) C Z ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (hComMulWordProtocol fun _ => 4) D C Z κ) z 1)
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fHComMulWord fun _ => 4).toProtocol
          (compSim (hComMulSimWord fun _ => 4) D) C Z κ) z 1) := by
  intro D Z
  obtain ⟨_, h⟩ := ucTypedPush_hComMulWord_execCut_witness (cap := fun _ => 4) (.const 4)
    (.const 4) hcomMulRealNetPort hComMulSource_eligible_dummy
  obtain ⟨hT, hclose⟩ := h C Z
    ⟨(ComputableInPolyTime.const true).isOraclePPTOn,
      fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  exact ⟨hT, hclose (bZ := fun _ _ => 0) (tA := fun _ => 1) (fun _ _ => .pure _ 0)
    (fun _ => Machine.isExtQueryBounded_id _) fun _ _ => le_rfl⟩

/-- Five-query environments against the dummy adversary at capacity `4` need fuel `21` and `51`, and
the statistical error at `κ = 9` is `11 / 256`. -/
private example :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComMulProtocol fun _ => 4) (dummyAdversary 2 _ _)
        (fun _ _ => ucPullBridgeFuel 5 1))
      (ucTypedPushGame (fHComMul fun _ => 4).toProtocol
        (compSim (hComMulSim fun _ => 4) (dummyAdversary 2 _ _)) (fun _ _ => ucPullBridgeFuel 5 4))
      (fun κ (_ : Unit) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 5)
      (fun κ _ => ((4 : ℕ) : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    ((4 : ℕ) : ℝ≥0) * ((9 + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (9 + 1) = 11 / 256 :=
  ⟨ucTypedPush_hComMul_indistinguishableWithin (fun _ => 4) _
    fun _ _ _ hw => ⟨5, 1, hw, Machine.isExtQueryBounded_id _, le_rfl, le_rfl⟩, by norm_num⟩

end Cslib.Crypto.Protocols.UC
