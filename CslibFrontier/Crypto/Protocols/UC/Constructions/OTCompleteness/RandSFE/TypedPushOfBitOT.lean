/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.Machine.RunsTo
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `randSFEProtocolOfBitOT`

Transfers the randomized Boolean circuit-family SFE protocol `randSFEProtocolOfBitOT` and its
realization of `fsfeRandCircuitFamily` over local ideal bit OT `fot Bool`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/RandSFE/OfBitOT.lean`) into the
statically typed three-role pull-to-push bridge `ucTypedPushSystem` (`ucTypedPushGame`), using the
external-query budgets and outer-query reduction of `RandSFE.TypedPushOfBitOT.Budgets`.

## Model and scope

Every result is an original intermediate step toward `#1212` (supporting `#5285` and `#5293`),
neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. All results
with the suffix `_of_syncBarrier` inherit the stand-ins of
`maliciousGMWCircuitFamilyProtocolOfBitOT`:

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A Cset Z κ`, wrapping pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and equivalence with the interactive Turing machine model of [Canetti2020] are
  outside scope.
* **Inherited protocol stand-ins:** fixed constant party count `n`, single session, static
  corruption `Cset : Finset (Fin n)`, local (non-global) ideal bit OT `fot Bool` in nested dynamic
  sessions in both directions per unordered pair (no OT reversal), monolithic synchronous barriers
  and abort activations, implicit non-equivocating authenticated broadcast, and inline authenticated
  point-to-point channels. No computational hardness assumption is used.
* **Fuel budgets (sampling-call bounds omitted):** when `Z κ z` makes at most `bZ` external queries
  and each activation of `A κ Cset` makes at most `tA`, the real run completes by
  `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset)` (`0` at `Cset = Finset.univ`, `2` at
  `Cset = ∅` for `n ≥ 1`, and `2 * Cset.card + 4` under partial corruption; see
  `TypedPushOfBitOT.Budgets` for subroutine-query collapse and pre-state sharpness). Total
  sampling-call `Machine.IsBounded` bounds are omitted because `multiHComSimWord` is not
  `@[expose]` and exports no public `IsBounded` lemma.
* **Pointwise, hybrid-hop, and strict-PPT layers:** pointwise bounds hold for all `n : ℕ`
  (including `0`), all (possibly unbounded) adversaries, and arbitrary circuit families, with
  separate real and ideal fuels, coin-free external-query counting (via
  `exists_isQueryBounded_env_advantage_le`), call-independent `authGMWOfBitOTBaseErr` when `Cset`
  is downward closed, and exact equality when `Cset = Finset.univ` or `n ≤ 1`. The profile
  transfers (`[NeZero n]`, uniform `wIn`, `wRand`, `C`) inherit `SteadyAdversaryAdmissible`
  (`#5293`), `HasPolyRequestCost` (for `randSFEOfBitOTExecCutSource`, over all reply sequences),
  and uniform strict-PPT auxiliary-input samplers; `Computational.ExecCap` is certified on the
  pull-model ideal execution, and the steadiness-free `IsPPT encBool` output laws transfer through
  equality of output distributions rather than a Turing machine running the push scheduler.
* **Honest-run and fuel-threshold scope:** `randSFEOfBitOTHonestEnv` drives an 18-query honest run
  of `randSFEProtocolOfBitOT` for the single-party 1-bit identity circuit (`n = 1`, `wIn = 1`,
  `wRand = 0`, `wOut = 1`, `Cset = ∅`), proving exact real threshold `68` vs. `69` and ideal
  completion from `101` on; because `pairCount 1 = 0` and `wRand = 0`, it does not exercise
  pairwise bit-OT traffic, random-tape XORing, or AND-gate sacrifice. Reusing
  `TypedPush.pushProbeEnv` (whose generic 1-query `4`-vs.-`5` real-side threshold is recorded as
  `uc-typedpush-pullbridge-fuel-sharpness`), two initial-state separations exhibit the opposite
  real/ideal fuel ordering between full corruption (ideal `2` vs. `3`, real `4` vs. `5`) and
  partial corruption on `.abort` (real `5`, ideal `6` vs. `7`). All timeout gaps are scheduler
  timeouts, not protocol attacks.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFEOfBitOTHonestEnv`: 18-query single-party honest environment for
  the 1-bit identity circuit.

## Main results

* `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_concrete_bound_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_indistinguishableWithin_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_indist_of_exact_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_hybrid_hop_of_syncBarrier`: concrete
  statistical, `Game.IndistinguishableWithin`, and modular coin-sharing hybrid-hop transfers.
* `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_callSource_bound_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_source_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_execCut_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost`:
  call-indexed, uncapped, and `Profile.execCut` transfers plus steadiness-free `IsPPT` output laws.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_univ_probe_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_abort_threshold`: asymmetric
  initial-state fuel-timeout separations.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFEOfBitOTHonestEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBitOT_honest`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_honest_threshold`: call
  budget, pull-model completeness, and exact real-side fuel threshold of the single-party honest
  run.

All results are original to this library; no cited source states them.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and emulation, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM AuthGMWSimWordState
open AuthGMWSim (pivot?)
open scoped NNReal

/-! ### Concrete statistical and modular hybrid-hop transfers -/

private theorem isExtQueryBounded_compSim_randSFEOfBitOT {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}
    {κ tA : ℕ} {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (randSFESimOfBitOT n wIn wRand wOut C) A) κ Cset).IsExtQueryBounded
      (tA * randSFESimOfBitOTExtBound Cset) :=
  hA.comp (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset)

section Pointwise

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR)

private theorem advantage_randSFEOfBitOT_of_extBounded (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    {κ q : ℕ} {z : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfBitOTErr n wIn wRand wOut C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  have h := advantage_randSFEOfBitOT_compSim_le n wIn wRand wOut C (dummyAdversary n _ _) Cset
    (fun _ _ => prog) κ q z (by rwa [absorbAdversary_dummy])
  rw [advantage_compSim, absorbAdversary_dummy] at h
  exact hle.trans h

private theorem eval_exec_randSFEOfBitOT_eq_of_le_one (hn : n ≤ 1) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (UC.exec (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ z).eval =
      (UC.exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z).eval := by
  refine eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun hne => ?_
  have hE : Cset = ∅ := Cset.eq_empty_or_nonempty.resolve_right fun ⟨i, hi⟩ =>
    hne (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi)
  subst hE
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage (maliciousGMWCircuitFamilyComposeProtocol n _ wOut _ _) _ _
    (maliciousGMWCircuitFamilyComposeSim n _ wOut _ _) ∅ _ κ z ≤ 0
  rw [advantage_maliciousGMWCircuitFamilyCompose_dummy_eq, advantage_compSim_dummy]
  set cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C)
  refine (advantage_triangle _ (authGMWWordProtocolOfHCom2OT n cap) _ _
    (authGMWWordSlotSimOfBitOT n cap) _ ∅ _ κ z).trans ?_
  dsimp only [authGMWWordSimOfBitOT, authGMWWordSimOfHCom2OT]
  rw [advantage_compSim]
  refine (add_le_add (advantage_authGMWWordProtocolOfBitOT_slotSim_le n cap ∅ _ κ z)
    ((advantage_triangle _ (authGMWWordProtocol n cap) _ _
      (compSim (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap)) _ ∅ _ κ z).trans
        (add_le_add (b := 0) (d := 0) ?_ ?_))).trans_eq (by simp [authGMWBitOTComErr, hp])
  · refine (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _
      (authGMWWordTailSimOfHCom2OT n cap) _ ∅ _ κ z).trans ?_
    rw [advantage_compSim]
    exact (add_le_add
      (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap (C := ∅)
        (fun _ _ _ hj => (Finset.notMem_empty _ hj).elim) _ κ z)
      (advantage_authGMWWordOfHCom2_slot0_le n cap ∅ _ κ z)).trans_eq (by simp [hp])
  · rw [advantage_compSim]
    exact (advantage_authGMWWord_dummy_le n cap ∅ _ κ z).trans_eq (by simp)

/-- **Concrete `UC.TypedPush` realization of `fsfeRandCircuitFamily` over local bit OT**
(synchronous-barrier and implicit-broadcast stand-ins, `#1212`): for every `n : ℕ` (including `0`),
circuit family, adversary, environment, and static corruption set, once `fuel₁` and `fuel₂` meet
`ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset)`, both runs
have zero timeout probability, their advantage is at most
`randSFEOfBitOTErr … κ (max tA 1 * bZ)` (with private coins uncharged), drops to the
call-independent `authGMWOfBitOTBaseErr` when `Cset` is downward closed, and vanishes with equal
output distributions when `Cset = Finset.univ` or `n ≤ 1`. -/
theorem ucTypedPush_randSFEOfBitOT_concrete_bound_of_syncBarrier
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        randSFEOfBitOTErr n wIn wRand wOut C κ (max tA 1 * bZ) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C)) κ) ∧
      (Cset = Finset.univ ∨ n ≤ 1 →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C hA
  have hr := eval_exec_ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ z
    hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_, fun hex => ?_,
    fun h0 => ?_⟩
  · rw [hr, hi]
    exact advantage_randSFEOfBitOT_of_extBounded n wIn wRand wOut C A Cset Z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [hr, hi]
    exact advantage_randSFEOfBitOT_compSim_le_of_exact n wIn wRand wOut C A hex Z κ z
  · rw [hr, hi]
    exact h0.elim
      (fun hu => eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun hne => absurd hu hne)
      (fun hn => eval_exec_randSFEOfBitOT_eq_of_le_one n wIn wRand wOut C A hn Cset Z κ z)

/-- `Game.IndistinguishableWithin` transfer of `randSFEProtocolOfBitOT` into `ucTypedPushGame` over
an arbitrary resource type and admission predicate, with call-indexed error `randSFEOfBitOTErr`
(synchronous-barrier and implicit-broadcast stand-ins, `#1212`). -/
theorem ucTypedPush_randSFEOfBitOT_indistinguishableWithin_of_syncBarrier
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound test.corrupted) ≤ fuel₂ κ test.aux ∧
        ((∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBitOT n wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) fuel₂)
      Within (fun κ r => randSFEOfBitOTErr n wIn wRand wOut C κ (q κ r)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨_, _, _, _, _, _, hq⟩ := hsuff κ r test hw
      exact hq.elim
        (fun hex => (advantage_randSFEOfBitOT_compSim_le_of_exact n wIn wRand wOut C A hex
          test.env κ test.aux).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
        (advantage_randSFEOfBitOT_of_extBounded n wIn wRand wOut C A test.corrupted test.env))
    (fun κ r test hw => by
      obtain ⟨bZ, tA, hZ, hA, hf₁, _, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨bZ, _, hZ, hA, _, hf₂, _⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C hA, hf₂⟩)

/-- Downward-closed `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with the
call-independent error `authGMWOfBitOTBaseErr` (synchronous-barrier and implicit-broadcast
stand-ins, `#1212`). -/
theorem ucTypedPush_randSFEOfBitOT_indist_of_exact_of_syncBarrier
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBitOT n wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) fuel₂)
      Within (fun κ _ => authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => advantage_randSFEOfBitOT_compSim_le_of_exact n wIn wRand wOut C A
      (hsuff κ r test hw).1 test.env κ test.aux)
    (fun κ r test hw => by
      obtain ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C hA, hf₂⟩)

/-- **Modular hybrid-hop transfer** (synchronous-barrier and implicit-broadcast stand-ins, `#1212`):
whenever some party is honest (`Cset ≠ Finset.univ`), factoring `randSFEProtocolOfBitOT` through the
intermediate coin-sharing hybrid `randSFEProtocol` uses the same ideal fuel threshold
`ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset)`. Because
`isExtQueryBounded_absorbHybrid_randSFEHybrid` does not charge private coins, the first hop incurs
at most `maliciousGMWCircuitFamilyOfBitOTErr … κ (max tA 1 * bZ)` (without `ucAbsorbBound _ 2`),
and the second (coin-sharing) hop to `fsfeRandCircuitFamily` is exact. -/
theorem ucTypedPush_randSFEOfBitOT_hybrid_hop_of_syncBarrier
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂) :
    let midSim := hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))
    let real := ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ
    let mid := ucTypedPushSystem (randSFEProtocol n wIn wRand wOut C) (compSim midSim A) Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ
    Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec mid z fuel₂).eval ≤
        maliciousGMWCircuitFamilyOfBitOTErr n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ (max tA 1 * bZ) ∧
      (TypedPush.exec mid z fuel₂).eval = (TypedPush.exec ideal z fuel₂).eval := by
  intro midSim real mid ideal
  have hM : ((compSim midSim A) κ Cset).IsExtQueryBounded
      (tA * randSFESimOfBitOTExtBound Cset) :=
    hA.comp (isExtQueryBounded_randSFEOfBitOT_midSim wIn wRand wOut C κ hC)
  have hS := isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C hA
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim midSim A) Cset Z κ z hZ hM hfuel₂,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hS hfuel₂]
  refine ⟨?_, ?_⟩
  · change advantage (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (randSFEProtocol n wIn wRand wOut C) A (compSim midSim A) Cset Z κ z ≤ _
    rw [advantage_compSim, randSFEProtocolOfBitOT, randSFEProtocol, advantage_compose]
    have hq := isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset
      (Z := absorbAdversary Cset A Z) (κ := κ) (z := z)
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
    obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
    exact hle.trans (advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le n _ wOut _ Cset
      (fun _ _ => prog) κ _ z hprog)
  · rw [exec_compSim, exec_compSim, randSFESimOfBitOT, exec_fullCorruptionSim_of_ne _ _ _ hC,
      exec_compSim, ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hC, ← exec_eq_exec_dummy]

end Pointwise

/-! ### Uniform strict-PPT, call-indexed, and `Profile.execCut` transfers -/

section Efficient

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBitOTNetQ n) (RandSFEOfBitOTNetR n) AdvQ AdvR}

include hwIn hwRand hC

/-- **Concrete call-indexed profile transfer** (synchronous-barrier and implicit-broadcast
stand-ins, `#1212`): lifts `randSFEOfBitOT_concreteWitness_of_syncBarrier` into
`ucTypedPushSampled`, requiring environment query and fuel bounds only on
`(draw κ).eval.support`. -/
theorem ucTypedPush_randSFEOfBitOT_callSource_bound_of_syncBarrier
    (hA : (randSFEOfBitOTSource n ctl).Eligible ctl A) {κ q : ℕ} {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hT : (randSFEOfBitOTCallSource n ctl).tester κ q A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) :
    let S := compSim (randSFESimOfBitOT n wIn wRand wOut C) A
    (maliciousGMWCircuitFamilyCallTarget n ctl).adversary S ∧
      (maliciousGMWCircuitFamilyCallTarget n ctl).tester κ q S Cset Z draw ∧
      Game.advantage
        (ucTypedPushSampled (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z fuel₁ draw κ)
        (ucTypedPushSampled (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z fuel₂
          draw κ) ≤
        randSFEOfBitOTErr n wIn wRand wOut C κ q := by
  have w := randSFEOfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  refine ⟨w.eligible, w.carry κ q Cset Z draw hT, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
      (isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C hAq)
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₂ z hz⟩)]
  exact w.bound κ q Cset Z draw hT

/-- **Asymptotic uncapped profile transfer** (synchronous-barrier and implicit-broadcast stand-ins,
`#1212`): for each eligible adversary `A` of `randSFEOfBitOTSource`, the single simulator
`compSim (randSFESimOfBitOT …) A` (fixed before `Cset` and `Z`) is eligible for
`maliciousGMWCircuitFamilyTarget`, preserves tester admission, and achieves `Computational.Close`
between `ucTypedPushSystem` runs at any separate fuel schedules meeting the pull-bridge budgets. -/
theorem ucTypedPush_randSFEOfBitOT_source_witness_of_syncBarrier
    (hA : (randSFEOfBitOTSource n ctl).Eligible ctl A) :
    let S := compSim (randSFESimOfBitOT n wIn wRand wOut C) A
    (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Eligible ctl S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR),
        (randSFEOfBitOTSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z →
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ)
              z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z κ)
              z (fuel₂ κ z)) := by
  have w := randSFEOfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨w.eligible, fun Cset Z hZ => ⟨⟨hZ.1, trivial⟩, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  have hclose : Computational.Close
      (UC.exec (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z)
      (UC.exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z) := fun draw _ => by
    obtain hex | ⟨pZ, hpZ⟩ := hZ.2
    · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hex)
    · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
        w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)
  exact typedPush_of_close_two_fuel hclose hZq hAq
    (fun κ => isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C (hAq κ)) hf₁ hf₂

/-- **Asymptotic `Computational.Profile.execCut` transfer** (synchronous-barrier and
implicit-broadcast stand-ins, `#1212`): for each eligible adversary `A` of
`randSFEOfBitOTExecCutSource`, the single simulator `compSim (randSFESimOfBitOT …) A` (fixed before
`Cset` and `Z`) is eligible for `randSFEExecCutTarget`, carries every admitted test (including
pull-model `Computational.ExecCap` on the ideal execution), and gives `Computational.Close` between
`ucTypedPushSystem` runs at any separate fuel schedules meeting the pull-bridge budgets. -/
theorem ucTypedPush_randSFEOfBitOT_execCut_witness_of_syncBarrier
    (hA : (randSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :
    let S := compSim (randSFESimOfBitOT n wIn wRand wOut C) A
    (randSFEExecCutTarget n wIn wRand wOut C ctl).Eligible ctl S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR),
        (randSFEOfBitOTExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z →
        (randSFEExecCutTarget n wIn wRand wOut C ctl).Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ)
              z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z κ)
              z (fuel₂ κ z)) := by
  have w := randSFEOfBitOT_execCut_witness_of_syncBarrier C hwIn hwRand hC hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C (hAq κ)) hf₁ hf₂

/-- Steadiness-free strict-PPT output law of the real `ucTypedPushSystem` execution at sufficient
real-side fuel, transferred from `isPPT_real_exec_randSFEOfBitOT_of_cost` through equality of output
distributions (not a Turing machine executing the push scheduler directly). -/
theorem isPPT_real_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost
    (hA : A.IsPPT (randSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C) A Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_randSFEOfBitOT_of_cost C hwIn hwRand hC hA hcostA Cset hZ hcostZ) hZq hAq hfuel

/-- Steadiness-free strict-PPT output law of the ideal `ucTypedPushSystem` execution with
`compSim (randSFESimOfBitOT …) A` at sufficient ideal-side fuel, transferred from
`isPPT_ideal_exec_randSFEOfBitOT_of_cost` through equality of output distributions (not a Turing
machine executing the push scheduler directly). -/
theorem isPPT_ideal_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost
    (hA : A.IsPPT (randSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBitOT n wIn wRand wOut C) A) Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_randSFEOfBitOT_of_cost C hwIn hwRand hC hA hcostA Cset hZ hcostZ) hZq
    (fun κ => isExtQueryBounded_compSim_randSFEOfBitOT wIn wRand wOut C (hAq κ)) hfuel

end Efficient

/-! ### Asymmetric initial-state fuel-timeout thresholds -/

/-- **Full-corruption asymmetric fuel threshold:** at `Cset = Finset.univ` (all `n`, including `0`),
on `TypedPush.pushProbeEnv q`, the ideal run with `randSFESimOfBitOT` times out for every `fuel ≤ 2`
and outputs `some true` from `3 = ucPullBridgeFuel 1 0` on (because `localSim` makes `0` external
queries), while the real run with `dummyAdversary` times out for `fuel ≤ 4` and outputs `some true`
from `5` on. Thus for every `3 ≤ fuel₂`, the advantage is `1` when `fuel₁ ≤ 4` (including equal
fuels `3` and `4`) and `0` otherwise; the gap is a scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPushSystem_randSFEOfBitOT_univ_probe_threshold
    (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (q : RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n)) (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfBitOT n wIn wRand wOut C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    rw [runFrom_succ_env_of_pure ideal 1 rfl rfl rfl,
      runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
      ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
    cases out <;> simp [runFrom_zero, SchedulerState.stepNode, SchedulerState.stepEnv,
      SchedulerState.initial]
  have hilo (fuel) (hf : fuel ≤ 2) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf hi2
  have hihi (fuel) (hf : 3 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hS : (randSFESimOfBitOT n wIn wRand wOut C κ Finset.univ).IsExtQueryBounded 0 := by
      simpa [randSFESimOfBitOTExtBound] using
        isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Finset.univ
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

private noncomputable abbrev RandSFEHonestSimOfBitOT {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :=
  compSim (randSFEHonestSim n wIn wRand)
    (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))

/-- **Partial-corruption asymmetric fuel threshold (reversing full corruption):** for every nonempty
proper corruption set `Cset`, on `TypedPush.pushProbeEnv (randSFEOfBitOTOuterQ .abort)`, the ideal
run with `randSFESimOfBitOT` issues two ideal backdoor queries (`.query` then `.abort`), so it times
out for every `fuel ≤ 6` and outputs `some true` from `7` on, whereas the real run with
`dummyAdversary` already outputs `some true` at `5`. Thus for every `5 ≤ fuel₁`, the advantage is
`1` when `fuel₂ ≤ 6` (including equal fuels `5` and `6`) and `0` otherwise; the ideal simulator
factor cannot drop to `1` even from the initial state. -/
theorem eval_run_ucTypedPushSystem_randSFEOfBitOT_abort_threshold
    {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFEOfBitOTOuterQ (n := n) .abort
    let real := ucTypedPushSystem (randSFEProtocolOfBitOT n wIn wRand wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfBitOT n wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro q real ideal
  have hpiv : (pivot? Cset).isNone = false := by
    simp [pivot?, Finset.sdiff_nonempty.mpr fun hs =>
      hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))]
  let S := RandSFEHonestSimOfBitOT wIn wRand wOut C
  let Sys := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    S Cset (pushProbeEnv q) κ
  have hmk {In Out NQ NR AQ AR} (A : ExecAdversary n In Out NQ NR AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  have hideal : ideal = Sys := congrArg (fun c => execSystem _ c _) <| (hmk _).trans <|
    (congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset)
      (ite_eq_right hneU : randSFESimOfBitOT n wIn wRand wOut C κ Cset = S κ Cset)).trans
      (hmk S).symm
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v := by
    rw [hideal, eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨⟨⟨⟨sSlot, ⟨sTail, sMH⟩, sAG⟩, sD⟩, ⟨⟩⟩, -, sP, -, rfl⟩
    have ha := randSFEOfBitOT_honest_handle_back (C := C) hneU (nq := .abort) (bq := .abort)
      (by simp) sSlot sTail sMH sAG sD (by
        dsimp only [simNetWord, simAbortWord, AuthGMWSim.qIdealBack]
        simp only [hne0, hpiv, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc]
        rfl)
    simp only [hne0, ↓reduceIte] at ha
    have hadv1 : (Sys.comp .adv).handle ⟨.advQuery, q⟩
        (UCAdvState.idle (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit)) =
        pure (.emit .netQuery (.inr .query), .waiting _) :=
      (congrArg (fun p => ucAdvAction <$> UC.advance p) ha).trans rfl
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_succ_env_of_pure Sys (rem + 5) rfl rfl rfl,
      runFrom_succ_node_of_pure Sys (rem + 4) (i := .adv) rfl rfl (hne _) hadv1,
      runFrom_succ_node_of_pure Sys (rem + 3) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (rem + 2) (i := .adv) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (rem + 1) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys rem (i := .adv) rfl rfl (hne _) rfl]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · rw [runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure,
        PMF.pure_map]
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

/-! ### Single-party honest completion and exact fuel threshold -/

private def honestSchedule1 : List (AuthGMWNetQ 1) :=
  [.initZero 0,
   .startWire 0 0 (.input 0), .finishInputShare 0 0, .finalizeWire 0 (.input 0),
   .startWire 0 1 (.gate (.const false)), .finalizeWire 1 (.gate (.const false)),
   .startWire 0 2 (.gate (.xor 1 0)), .finalizeWire 2 (.gate (.xor 1 0)),
   .startWire 0 3 (.gate (.xor 2 2)), .finalizeWire 3 (.gate (.xor 2 2)),
   .startWire 0 7 (.gate (.xor 0 3)), .finalizeWire 7 (.gate (.xor 0 3)),
   .startOpen 0 3 0, .finalizeOpen 3 0, .startOpen 0 7 0, .finalizeOpen 7 0]

/-- Honest 18-query single-party environment (2 party queries, 16 outer network queries, 0 coins)
for the 1-bit identity circuit (`n = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`): party `0` submits
`[b]`, the network schedules input wire `0`, barrier wires `1, 2, 3`, masked output wire `7`, and
the openings of `3` and `7`, and party `0` accepts iff it receives `some (.output [b])`. -/
@[expose] def randSFEOfBitOTHonestEnv (b : Bool) :
    Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 1 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 1)) := fun _ _ =>
  queryParty (0 : Fin 1) (.input [b]) >>= fun _ =>
    ([.initZero 0,
      .startWire 0 0 (.input 0), .finishInputShare 0 0, .finalizeWire 0 (.input 0),
      .startWire 0 1 (.gate (.const false)), .finalizeWire 1 (.gate (.const false)),
      .startWire 0 2 (.gate (.xor 1 0)), .finalizeWire 2 (.gate (.xor 1 0)),
      .startWire 0 3 (.gate (.xor 2 2)), .finalizeWire 3 (.gate (.xor 2 2)),
      .startWire 0 7 (.gate (.xor 0 3)), .finalizeWire 7 (.gate (.xor 0 3)),
      .startOpen 0 3 0, .finalizeOpen 3 0, .startOpen 0 7 0, .finalizeOpen 7 0] :
      List (AuthGMWNetQ 1)).foldr
      (fun q acc => queryAdv (randSFEOfBitOTOuterQ q) >>= fun _ => acc)
      (queryParty (0 : Fin 1) .query >>= fun out => pure (out == some (.output [b])))

private abbrev HonestSpec1 := execSpec 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
  (RoutedNetQ 1 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 1))
  (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 1))

private abbrev honestFold1 (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp HonestSpec1 Bool) :
    ProbOracleComp HonestSpec1 Bool :=
  l.foldr (fun q acc => queryAdv (randSFEOfBitOTOuterQ q) >>= fun _ => acc) k

private theorem isCostBounded_honestEnv (b : Bool) (κ : ℕ) (z : List Bool) (cS cP cA : ℕ) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (randSFEOfBitOTHonestEnv b κ z) (16 * cA + 2 * cP) := by
  let cost := Sum.elim (fun _ : ℕ => cS)
    (Sum.elim (fun _ : Fin 1 × SFEInput (List Bool) => cP)
      (fun _ : RoutedNetQ 1 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 1) => cA))
  have hfold (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp HonestSpec1 Bool) {m : ℕ}
      (hk : OracleComp.IsCostBounded cost k m) :
      OracleComp.IsCostBounded cost (honestFold1 l k) (l.length * cA + m) := by
    induction l with
    | nil => simpa using hk
    | cons q l ih =>
      refine ((OracleComp.IsCostBounded.query (cost := cost)
        (Sum.inr (Sum.inr (randSFEOfBitOTOuterQ q)))).bind fun _ => ih).mono ?_
      simp [cost, Nat.succ_mul]
      omega
  have htail : OracleComp.IsCostBounded cost
      (queryParty (0 : Fin 1) .query >>= fun out => pure (out == some (.output [b])) :
        ProbOracleComp HonestSpec1 Bool) cP :=
    ((OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (Sum.inl (0, .query)))).bind
      fun _ => .pure _ 0).mono (by simp [cost])
  refine ((OracleComp.IsCostBounded.query (cost := cost)
    (Sum.inr (Sum.inl (0, .input [b])))).bind fun _ => hfold honestSchedule1 _ htail).mono ?_
  simp [cost, honestSchedule1]
  omega

/-- `randSFEOfBitOTHonestEnv b` makes at most `18` total calls (and draws no private coins). -/
theorem isQueryBounded_randSFEOfBitOTHonestEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (randSFEOfBitOTHonestEnv b κ z) 18 :=
  (isCostBounded_honestEnv b κ z 1 1 1).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

private abbrev idCircuit1 : Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
  Circuit.wiring Boolean.signature id

private abbrev honestD1 :=
  xorRandCircuit 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) fun _ => idCircuit1
private abbrev honestCap1 := gmwCircuitFamilyCap 1 (fun _ => 1 + 0) (fun _ => 1) honestD1
private abbrev honestF1 :=
  (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) fun _ => idCircuit1).toProtocol
private noncomputable abbrev honestS1 :=
  RandSFEHonestSimOfBitOT (fun _ => 1) (fun _ => 0) (fun _ => 1) fun _ => idCircuit1
private def honestCode1 := (honestD1 0).code

private structure HonestSt1 where
  sAG : AuthGMWSimWordState 1
  sD : DenseAuthState 1
  del : Bool

private structure HonestSub1 (κ : ℕ) where
  slot : (authGMWWordSlotSimOfBitOT 1 honestCap1 κ ∅).State
  tail : (authGMWWordTailSimOfHCom2OT 1 honestCap1 κ ∅).State
  mh : (authGMWWordSimOfHCom2 1 honestCap1 κ ∅).State

private def honestFState1 (b : Bool) (κ : ℕ) (del : Bool) : RandSFEFamilyState 1 :=
  { base := { secParam := κ, sfe := { inputs := fun _ => some [b], delivered := fun _ => del } }
    tape := [] }

private abbrev mkHonestMS (b : Bool) (κ : ℕ) (sub : HonestSub1 κ) (st : HonestSt1) :
    (execMachine honestF1 honestS1 κ ∅).State :=
  ((((sub.slot, (sub.tail, sub.mh), st.sAG), st.sD), PUnit.unit), honestFState1 b κ st.del)

private def honestWireSpec1 : List (ℕ × AuthGMWWireOp 1) :=
  [(0, .input 0), (1, .gate (.const false)), (2, .gate (.xor 1 0)),
   (3, .gate (.xor 2 2)), (6, .gate (.const false)), (7, .gate (.xor 0 3))]

private def honestSync1 : DenseAuthState 1 → DenseAuthState 1
  | ⟨wires, _, _, _, opened, aborted, canAbort⟩ =>
    { wires, opened, aborted, canAbort
      inputVal := (List.range 8).map fun w _ => if w < 1 then some false else none
      wireCmd := (List.range 8).map fun w _ =>
        ((honestWireSpec1.find? (·.1 == w)).map Prod.snd).filter (·.inBounds 8)
      openVote := (List.range 8).map fun w _ _ => ([3, 7] : List ℕ).contains w }

private def honest1Go (bq : AuthGMWBackQ 1) (s₁ s₂ : DenseAuthState 1) : Bool :=
  match bq with
  | .deliverOpen w r =>
    (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
      ([3, 7] : List ℕ).all (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
  | _ => false

private def honest1Br (bq : AuthGMWBackQ 1) (br : AuthGMWBackR 1) : AuthGMWBackR 1 :=
  match bq with
  | .deliverOpen _ _ => .ack
  | _ => br

private def isAbortBack1 : AuthGMWBackQ 1 → Bool
  | .abort => true
  | _ => false

private def runSim1 (κ : ℕ) (st : HonestSt1) (nq : AuthGMWNetQ 1) : Option HonestSt1 :=
  match simNetWord κ 8 ∅ nq st.sAG with
  | .pure (_, sAG') => some ⟨sAG', st.sD, st.del⟩
  | .liftBind (.inr (.inr bq)) k =>
    if isAbortBack1 bq then none
    else
      let s₁ := honestSync1 st.sD
      let (br, s₂) := s₁.stepBackdoor 8 bq
      match k (.inr (honest1Br bq br)) with
      | .pure (_, sAG') => some ⟨sAG', s₂, st.del || honest1Go bq s₁ s₂⟩
      | _ => none
  | _ => none

private noncomputable abbrev honestM1 (κ : ℕ) := execMachine honestF1 honestS1 κ ∅
private abbrev honestR1 (κ : ℕ) := corruptRouter ∅ (honestF1 κ ∅)
private abbrev HonestRuns (b : Bool) (κ : ℕ) (sub : HonestSub1 κ) (st : HonestSt1)
    (p : ProbOracleComp HonestSpec1 Bool) : Prop :=
  (honestM1 κ).RunsTo (mkHonestMS b κ sub st) p fun y => y.1 = true

private abbrev honestInit1 (κ : ℕ) : HonestSt1 := ⟨.init 1 κ 8 ∅, .empty 8 false, false⟩
private abbrev outerR1 (r : AuthGMWNetR) :
    RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 1) :=
  .inr (.inr (.inr (.inr (.inr (.inl r)))))

private theorem honest1_cap (κ : ℕ) :
    gmwCircuitFamilyCap 1 (fun _ => 1 + 0) (fun _ => 1) honestD1 κ = 8 ∧
      gmwCodeCap 1 (1 + 0) (honestD1 κ).code = 8 ∧ (honestD1 κ).code = honestCode1 ∧
      gmwCodeWireSpec 1 1 honestCode1 = honestWireSpec1 ∧
      gmwCodePartyOpenWires 1 1 honestCode1 0 = [3, 7] := by
  have h : gmwCircuitFamilyCap 1 (fun _ => 1 + 0) (fun _ => 1) honestD1 κ = 8 := by
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    rfl
  exact ⟨h, (gmwCircuitFamilyCap_eq_code 1 _ _ honestD1 κ).symm.trans h, rfl, rfl, rfl⟩

private theorem honest1_outer_step {b κ} {sub : HonestSub1 κ} {st st' nq c} (hv : st.sD.Valid 8)
    (hrun : runSim1 κ st nq = some st') (hc : st'.sD.Valid 8 → HonestRuns b κ sub st' c) :
    HonestRuns b κ sub st (queryAdv (randSFEOfBitOTOuterQ nq) >>= fun _ => c) := by
  obtain ⟨hcap, hcode, hcd, hws, how⟩ := honest1_cap κ
  cases hsim : simNetWord κ 8 ∅ nq st.sAG with
  | pure res =>
    cases (by simpa only [runSim1, hsim, Option.some.injEq] using hrun : _ = st')
    refine .query_bind_of_eq (r := outerR1 res.1) ?_ (hc hv)
    rw [execMachine_handle_inr, show ((honestS1 κ ∅).handle _).run _ = _ from
      randSFEOfBitOT_honest_handle_outer _ _ _ (fun _ => idCircuit1) κ ∅ nq _ _ _ _ _, hcap, hsim]
    rfl
  | liftBind q k =>
    rcases q with _ | (_ | bq) <;> simp only [runSim1, hsim, reduceCtorEq] at hrun
    split_ifs at hrun with hab
    cases hk : k (.inr (honest1Br bq ((honestSync1 st.sD).stepBackdoor 8 bq).1)) with
    | liftBind _ _ => simp only [hk, reduceCtorEq] at hrun
    | pure res =>
      cases (by simpa only [hk, Option.some.injEq] using hrun : _ = st')
      have hsync : st.sD.syncHonest 8 (1 + 0) (gmwCodeWireSpec 1 (1 + 0) honestCode1)
          (gmwCodePartyOpenWires 1 (1 + 0) honestCode1) ∅ (fun _ => true) = honestSync1 st.sD := by
        cases st.sD
        simp [DenseAuthState.syncHonest_eq, hws, honestSync1, how, funext_iff, Fin.forall_fin_one]
      have hq := randSFEOfBitOT_honest_handle_back (C := fun _ => idCircuit1) (by decide)
        (fun _ _ _ => rfl) sub.slot sub.tail sub.mh st.sAG st.sD (hcap.symm ▸ hsim)
      have hnet {α} (bd) (f : _ → ProbOracleComp _ α) (sF) : (honestR1 κ).runFrom
          (liftNet (queryNet (.inr bd) >>= f)) sF = (honestR1 κ).runFrom (liftNet (f (.inr
            (RandSFEFamilyState.backdoor bd sF).1))) (RandSFEFamilyState.backdoor bd sF).2 := rfl
      refine .query_bind_of_eq (r := outerR1 res.1) ?_
        (hc ((hsync ▸ hv.syncHonest _ _ _ _ _).stepBackdoor bq))
      rw [execMachine_handle_inr, show ((honestS1 κ ∅).handle _).run _ = _ from hq, hnet]
      dsimp only [mkHonestMS, RandSFEFamilyState.backdoor, SFEFamilyState.backdoor,
        SFEState.backdoor, SFEState.status, honestFState1, Option.isSome_some]
      rw [hcode, DenseAuthState.normalizeCap_eq_self_of_valid hv, hcd, hsync]
      cases bq with
      | abort => exact (hab rfl).elim
      | deliverOpen w r =>
        dsimp only [honest1Br, honest1Go] at hk ⊢
        rw [show gmwCodePartyOpenWires 1 (1 + 0) _ r = _ from Fin.eq_zero r ▸ how]
        split_ifs with hgo
        · simp only [hgo, Bool.or_true, hk]
          exact congrArg (fun sF : RandSFEFamilyState 1 => PMF.pure (outerR1 res.1, _, sF)) (show
            (RandSFEFamilyState.backdoor (.deliver r) (honestFState1 b κ st.del)).2 =
            honestFState1 b κ true by simp [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor,
              SFEState.backdoor, SFEState.allSubmitted, honestFState1, funext_iff, Fin.eq_zero])
        · simp only [Bool.eq_false_iff.mpr hgo, Bool.or_false, hk]
          rfl
      | _ =>
        dsimp only [honest1Br, honest1Go] at hk ⊢
        simp only [Bool.or_false, hk]
        rfl

private theorem honest1_fold_del (κ : ℕ) :
    (honestSchedule1.foldlM (runSim1 κ) (honestInit1 κ)).map HonestSt1.del = some true := rfl

/-- Pull-model single-party honest completeness of `randSFEProtocolOfBitOT` on the 1-bit identity
circuit (`n = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`, `Cset = ∅`): both the real run with
`dummyAdversary` and the ideal run with `randSFESimOfBitOT` accept (delivering
`some (.output [b])`) with probability `1` for every `b`, `κ`, and `z`. -/
theorem eval_exec_randSFEOfBitOT_honest (b : Bool) (κ : ℕ) (z : List Bool) :
    let C : (κ : ℕ) → Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature id
    (UC.exec (randSFEProtocolOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C)
        (dummyAdversary 1 _ _) ∅ (randSFEOfBitOTHonestEnv b) κ z).eval = PMF.pure true ∧
      (UC.exec (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C).toProtocol
        (randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C) ∅
        (randSFEOfBitOTHonestEnv b) κ z).eval = PMF.pure true := by
  suffices hi : (UC.exec honestF1 (randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun _ => idCircuit1)) ∅ (randSFEOfBitOTHonestEnv b) κ z).eval = PMF.pure true from
    ⟨(eval_exec_randSFEOfBitOT_eq_of_le_one 1 _ _ _ (fun _ => idCircuit1) _ le_rfl ∅ _ κ z).trans
      (by rwa [exec_compSim, absorbAdversary_dummy]), hi⟩
  obtain ⟨hcap, hcode, _⟩ := honest1_cap κ
  rw [randSFESimOfBitOT, exec_fullCorruptionSim_of_ne _ _ _ (by decide), UC.exec,
    Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ms hms => ?_
  obtain ⟨hsA, hsF⟩ := mem_support_execMachine_init hms
  rcases ms with ⟨sA, sF⟩
  have hinitF : (sF : RandSFEFamilyState 1) = { base := { secParam := κ } } :=
    (PMF.mem_support_pure_iff _ _).mp ((ProbComp.eval_pure _ : (honestF1 κ ∅).init.eval = _) ▸ hsF)
  simp only [compSim, Machine.comp, hybridSim, hybridSimMachine, maliciousGMWCircuitFamilySim,
    maliciousGMWCircuitFamilySimOfBitOT, maliciousGMWCircuitFamilyComposeSim, authGMWSimWord,
    authGMWWordSimOfBitOT, authGMWWordSimOfHCom2OT, randSFEHonestSim, hcap, hcode,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind] at hsA
  replace hsA := (PMF.mem_support_iff _ _).mpr hsA
  supp_cases hsA with ⟨mh, -, tl, -, sl, -, rfl⟩
  let rec hloop : ∀ l {st st' k}, st.sD.Valid 8 → l.foldlM (runSim1 κ) st = some st' →
      HonestRuns b κ ⟨sl, tl, mh⟩ st' k → HonestRuns b κ ⟨sl, tl, mh⟩ st (honestFold1 l k)
    | [], _, _, _, _, hl, hk => Option.some.inj hl ▸ hk
    | _ :: l, _, _, _, hv, hl, hk => (Option.bind_eq_some_iff.mp hl).elim fun _ ⟨h1, h2⟩ =>
      honest1_outer_step hv h1 fun hv₁ => hloop l hv₁ h2 hk
  rw [← PMF.bind_pure_comp]
  refine Machine.RunsTo.run (Q := fun y => y.1 = true) ?_ _ fun _ hy => congrArg PMF.pure hy
  refine .query_bind_of_eq (r := none) (s' := mkHonestMS b κ ⟨sl, tl, mh⟩ (honestInit1 κ)) ?_ ?_
  · refine (congrArg _ (execMachine_handle_inl_of_notMem _ honestS1 κ ∅ (by decide) _ _)).trans ?_
    simp [hinitF, IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
      SFEFamilyState.submit, SFEFamilyState.inputWith, SFEState.input, SFEState.allSubmitted,
      BitString.uniformBits, BitString.lowBits_eq_ofFn, StateT.run, honestFState1, honestF1,
      mkHonestMS, Probability.PMF.map_eq_pure_iff, show Function.update (fun _ : Fin 1 => none)
        0 (some [b]) = fun _ => some [b] from funext fun i => by simp [Fin.eq_zero i]]
    rfl
  · obtain ⟨st', hfl, hdel⟩ := Option.map_eq_some_iff.mp (honest1_fold_del κ)
    refine hloop honestSchedule1 (DenseAuthState.valid_empty 8 false) hfl (.query_bind_of_eq
      (r := some (.output [b])) (s' := mkHonestMS b κ ⟨sl, tl, mh⟩ st') ?_ (.pure (by simp)))
    have hout : randCircuitEval 1 1 0 1 idCircuit1 [] (fun _ => [b]) 0 = [b] := b.rec rfl rfl
    refine (congrArg _ (execMachine_handle_inl_of_notMem _ honestS1 κ ∅ (by decide) _ _)).trans ?_
    simp [honestF1, IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
      StateT.run, SFEState.partyOutput, SFEState.eval?, honestFState1, mkHonestMS, hdel, hout]

/-- **Single-party honest completion and exact real-side fuel threshold:** for the 1-bit identity
circuit (`n = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`) at `Cset = ∅`, `randSFEOfBitOTHonestEnv b`
times out with probability `1` on the real `randSFEProtocolOfBitOT` run at every `fuel ≤ 68` and
outputs `some true` (confirming delivery of `some (.output [b])`) at every `fuel ≥ 69` (below
`ucPullBridgeFuel 18 1 = 73`). The ideal run with `randSFESimOfBitOT` outputs `some true` from fuel
`101` on (below `ucPullBridgeFuel 18 2 = 109`), so the advantage drops from `1` to `0` at exact real
fuel `69`. Because `pairCount 1 = 0` and `wRand = 0`, this witness does not exercise pairwise
bit-OT traffic, random-tape XORing, or AND-gate sacrifice. -/
theorem eval_run_ucTypedPushSystem_randSFEOfBitOT_honest_threshold
    (b : Bool) (κ : ℕ) (z : List Bool) :
    let C : (κ : ℕ) → Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature id
    let real := ucTypedPushSystem (randSFEProtocolOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      C) (dummyAdversary 1 _ _) ∅ (randSFEOfBitOTHonestEnv b) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      C).toProtocol (randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C) ∅
      (randSFEOfBitOTHonestEnv b) κ
    (∀ fuel, fuel ≤ 68 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 69 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 101 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 101 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 68 then 1 else 0 := by
  intro C real ideal
  obtain ⟨hr, hi⟩ := eval_exec_randSFEOfBitOT_honest b κ z
  have hlo (fuel) (hf : fuel ≤ 68) : (TypedPush.run real z fuel).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ (randSFEOfBitOTHonestEnv b) κ z (k := 68)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hf
  have hhi (fuel) (hf : 69 ≤ fuel) : (TypedPush.run real z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 1 _ _) ∅ _ κ z
      (isCostBounded_honestEnv b κ z 0 2 4) (Machine.isExtQueryBounded_id _) hf, hr, PMF.pure_map]
  have hid (fuel) (hf : 101 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
    have hS : (randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C κ ∅).IsExtQueryBounded
        2 := by
      simpa only [randSFESimOfBitOTExtBound, hne, ↓reduceIte] using
        isExtQueryBounded_randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C κ ∅
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z
      (isCostBounded_honestEnv b κ z 0 2 6) hS hf, hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hid fuel₂ hf₂, PMF.pure_map, Option.getD_some]
  split_ifs with hf₁
  · rw [hlo fuel₁ hf₁, PMF.pure_map, Option.getD_none]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [hhi fuel₁ (by omega), PMF.pure_map, Option.getD_some, Game.advantage_self]

/-! ### Closed instances -/

private abbrev coinCircuit2 : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) :=
  Circuit.wiring Boolean.signature fun _ => ⟨2, by decide⟩

/-- Non-vacuity of `ucTypedPush_randSFEOfBitOT_execCut_witness_of_syncBarrier` and both
steadiness-free `IsPPT` output laws at `n = 2`, non-downward-closed `{1}`, shared-coin circuit. -/
private example :
    let w : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => coinCircuit2
    let port := randSFEOfBitOTRealNetPort 2
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2))
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    let S := compSim (randSFESimOfBitOT 2 w w w C2) D
    let rE κ z := TypedPush.exec
      (ucTypedPushSystem (randSFEProtocolOfBitOT 2 w w w C2) D {1} Z κ) z 1
    let iE κ z := TypedPush.exec
      (ucTypedPushSystem (fsfeRandCircuitFamily 2 w w w C2).toProtocol S {1} Z κ) z 1
    (randSFEExecCutTarget 2 w w w C2 port).Tests (sfeFamilyPartyPort 2) port S {1} Z ∧
      Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  intro w C2 port D Z S rE iE
  have hw : ComputableInPolyTime w encUnary encUnary := .const 1
  have hC : ComputableInPolyTime (fun κ => (C2 κ).code) encUnary Boolean.encCode :=
    .const coinCircuit2.code
  have hD : (randSFEOfBitOTExecCutSource 2 port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 port, steadyAdversaryAdmissible_dummy 2 port⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) port := (ComputableInPolyTime.const true).isOraclePPTOn
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨_, hwit⟩ :=
    ucTypedPush_randSFEOfBitOT_execCut_witness_of_syncBarrier C2 hw hw hC hD
  obtain ⟨hT, hcl⟩ := hwit {1} Z ⟨hZ, hcost⟩
  have hZq := fun (_ : ℕ) (_ : List Bool) =>
    (OracleComp.IsCostBounded.pure true 0 : ProbOracleComp.IsQueryBounded (Z 0 []) 0)
  have hDq : ∀ κ, (D κ {1}).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  exact ⟨hT, hcl hZq hDq (fun _ _ => le_rfl) (fun _ _ => le_rfl),
    isPPT_real_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost C2 hw hw hC hD.1
      hD.2.requestCostBounded {1} hZ hcost hZq hDq fun _ _ => le_rfl,
    isPPT_ideal_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost C2 hw hw hC hD.1
      hD.2.requestCostBounded {1} hZ hcost hZq hDq fun _ _ => le_rfl⟩

/-- Two-party budget values, sharpness at `{1}`, non-trivial error `< 1`, and generic `4`-step
refutation via `not_ucTypedPushGame_indistinguishableWithin_four`
(`uc-typedpush-pullbridge-fuel-sharpness`). -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => coinCircuit2
    let π := randSFEProtocolOfBitOT 2 w w w C2
    let F := (fsfeRandCircuitFamily 2 w w w C2).toProtocol
    let S := randSFESimOfBitOT 2 w w w C2
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2))
    randSFESimOfBitOTExtBound (∅ : Finset (Fin 2)) = 2 ∧
      randSFESimOfBitOTExtBound ({1} : Finset (Fin 2)) = 6 ∧
      randSFESimOfBitOTExtBound (Finset.univ : Finset (Fin 2)) = 0 ∧
      ¬ (S 0 {1}).IsExtQueryBounded 5 ∧
      (∃ κ, randSFEOfBitOTErr 2 w w w C2 κ 1 < 1) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π D fun _ _ => 4) (ucGame F S)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro w C2 π F S D
  have hneg := negligible_randSFEOfBitOTErr C2
    (polynomiallyBounded_randSFECap C2 (.const 1) (.const 1)
      (.const coinCircuit2.code)) (.const 1)
  have hlt : ∃ κ, randSFEOfBitOTErr 2 w w w C2 κ 1 < 1 := by
    simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨by decide, by decide, by decide,
    not_isExtQueryBounded_randSFESimOfBitOT_pred w w w C2
      (by decide) (by decide) (by decide), hlt,
    not_ucTypedPushGame_indistinguishableWithin_four π F S (κ := 0) (r := ()) (C := {1})
      (q := randSFEOfBitOTOuterQ .abort) (z := z) trivial (by norm_num)⟩

/-- Reversed equal-fuel timeout separations at `n = 2` (`4` at `Finset.univ` vs. `6` and `7` at
`{1}` on `.abort`). -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => coinCircuit2
    let π := randSFEProtocolOfBitOT 2 w w w C2
    let F := (fsfeRandCircuitFamily 2 w w w C2).toProtocol
    let S := randSFESimOfBitOT 2 w w w C2
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 2))
    let qA := randSFEOfBitOTOuterQ (n := 2) .abort
    let adv Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem π D Cset (pushProbeEnv qA) 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem F S Cset (pushProbeEnv qA) 0) z f).eval
    adv Finset.univ 4 = 1 ∧ adv {1} 6 = 1 ∧ adv {1} 7 = 0 := by
  intro w C2 π F S D qA adv
  obtain ⟨_, _, hu⟩ := eval_run_ucTypedPushSystem_randSFEOfBitOT_univ_probe_threshold 2 w w w
    C2 qA 0 z
  obtain ⟨_, _, ha⟩ := eval_run_ucTypedPushSystem_randSFEOfBitOT_abort_threshold w w w C2
    (Cset := {1}) (by decide) (by decide) 0 z
  dsimp only [adv, π, F, S, D, qA]
  rw [hu 4 4 (by decide), ha 6 6 (by decide), ha 7 7 (by decide)]
  exact ⟨ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩

/-- Boundary witness at `n = 0` (exact equality at `(5, 3)`) and `n = 1` (honest-run threshold
`68` vs. `69 < 73` and ideal `101 < 109` for every bit `b`, plus sharpness at `Cset = ∅`). -/
private example (b : Bool) (κ : ℕ) (z : List Bool) :
    let w0 : ℕ → ℕ := fun _ => 0
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 0) (0 * 0) :=
      fun _ => Circuit.wiring Boolean.signature id
    let D0 := dummyAdversary 0 (RoutedNetQ 0 (SFEInput (List Bool)) (RandSFEOfBitOTNetQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 0))
    let Z0 := pushProbeEnv (n := 0) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (AdvR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR 0)) (.inr (.inl ()))
    (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBitOT 0 w0 w0 w0 C0) D0 ∅ Z0 κ) z 5).eval =
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily 0 w0 w0 w0 C0).toProtocol
          (compSim (randSFESimOfBitOT 0 w0 w0 w0 C0) D0) ∅ Z0 κ) z 3).eval ∧
      69 < ucPullBridgeFuel 18 1 ∧ 101 < ucPullBridgeFuel 18 2 ∧
      ¬ (randSFESimOfBitOT 1 (fun _ => 1) w0 (fun _ => 1) (fun _ => idCircuit1) κ
          ∅).IsExtQueryBounded 1 ∧
      (TypedPush.run (ucTypedPushSystem (randSFEProtocolOfBitOT 1 (fun _ => 1) w0 (fun _ => 1)
        (fun _ => idCircuit1)) (dummyAdversary 1 _ _) ∅ (randSFEOfBitOTHonestEnv b) κ) z 69).eval =
        PMF.pure (some true) := by
  intro w0 C0 D0 Z0
  obtain ⟨_, _, _, _, heq⟩ := ucTypedPush_randSFEOfBitOT_concrete_bound_of_syncBarrier 0 w0 w0 w0
    C0 D0 ∅ Z0 κ z (bZ := 1) (tA := 1) (fuel₁ := 5) (fuel₂ := 3)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) (by decide) (by decide)
  obtain ⟨_, hhi, _⟩ := eval_run_ucTypedPushSystem_randSFEOfBitOT_honest_threshold b κ z
  exact ⟨heq (.inr (by decide)), by decide, by decide,
    not_isExtQueryBounded_randSFESimOfBitOT_empty_one _ _ _ _ κ, hhi 69 le_rfl⟩

end Cslib.Crypto.Protocols.UC
