/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBCBitOTBudgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls

/-!
# Statically Typed Push-Bridge Lift of `RandSFE/OfBCBitOT`

Lifts `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/RandSFE/OfBCBitOT.lean`
(`randSFEProtocolOfBCBitOT`, randomized Boolean circuit-family SFE with abort over local explicit
broadcast `fMultiBCWord` and local bidirectional bit OT `fot Bool`) across the statically typed
three-role pull-to-push bridge `UC.TypedPush.ucTypedPushSystem`.

## Model boundary and simulator note

Every result is an original intermediate step toward `#1212` (supporting `#5285` and `#5293`),
neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. The suffix
`_of_syncBarrier` marks the stand-ins inherited from `maliciousGMWCircuitFamilyProtocolOfBCBitOT`
and `OfBCBitOT.lean`:

* **Embedded pull-bridge wrapper model:** All theorems target `UC.TypedPush.ucTypedPushSystem`
  (`ucEnvComp`, `ucAdvComp`, `ucProtoComp` only; arbitrary native `PushComponent` adversaries and
  `EnvComponent` environments, adaptive corruptions, and equivalence with interactive Turing
  machine UC `[Canetti2020]` are out of scope).
* **Retained stand-ins from `OfBCBitOT.lean` (`#1212`):** Synchronous barriers
  `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` remain as
  monolithic activations that branch on the corruption set; broadcast consists of two separate local
  ideal `fMultiBCWord` subroutines (not realized from point-to-point channels); point-to-point
  channels are authenticated inline; bit OT (`fot Bool`) is local and used in nested dynamic
  sessions in both directions per unordered pair (no OT reversal); `n` is a fixed constant, single
  session, static corruption, no corruption threshold, and no computational hardness assumption.
* **Verbatim protocol and simulator lift:** Both `randSFEProtocolOfBCBitOT` and the strict-PPT
  word-state five-layer simulator `randSFESimOfBCBitOT` are lifted verbatim into `ucTypedPushSystem`
  using `randSFESimOfBCBitOT_isExtQueryBounded` (proved via subroutine-query collapse in
  `TypedPushOfBCBitOTBudgets.lean`, reusing `RandSFE.TypedPushOfBitOT.Budgets` without modifying or
  unfolding lower-layer simulators). The ideal-side budget `randSFESimOfBCBitOTExtBudget Cset` is
  `0` at `Cset = Finset.univ`, `3` at `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and
  `2 * Cset.card + 4` for nonempty proper `Cset`.
* **Profile witnesses and closed output laws:** Both asymptotic profile witnesses (`[NeZero n]`,
  uniform `wIn`, `wRand`, and circuit code) take `src.Eligible ctl A` (inheriting
  `SteadyAdversaryAdmissible`, `#5293`), fix `compSim (randSFESimOfBCBitOT …) A` before `Cset` and
  `Z`, certify target `Eligible` and `Tests` (including pull-model `Computational.ExecCap` on the
  ideal execution for `randSFEExecCutTarget`, under `HasPolyRequestCost` over all reply sequences)
  without query-bound or fuel premises, and place `{bZ}`, `{tA}`, and fuel thresholds strictly
  inside the `Computational.Close` conjunct (over uniform strict-PPT auxiliary-input samplers).
  Steadiness-free closed `IsPPT encBool` output laws transfer distributionally via
  `isPPT_typedPush_of_eq` (certifying output distributions rather than a Turing-machine compilation
  of the `TypedPush` scheduler).
* **Fuel-sharpness reuse:** General 1-query 4-vs-5 scheduler sharpness (`pushProbeEnv`,
  `eval_run_typedPush_pushProbeEnv_four`, `eval_run_typedPush_pushProbeEnv_five`) is reused directly
  from `CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean` (registered separately as
  `uc-typedpush-pullbridge-fuel-sharpness`). The construction-specific separations here are:
  (1) `randSFEOfBCBitOT_univ_fuel_separation` (ideal `localSim` completes in `3` steps vs. real
  `dummyAdversary` timing out at `4` and completing at `5` when `Cset = Finset.univ`);
  (2) `fsfeRandCircuitFamily_honest_party_fuel_sharp` and
  (3) `fsfeRandCircuitFamily_deliver_fuel_sharp`, both about the ideal functionality only, live in
  `TypedPushOfBCBitOTHonest.lean`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `advantage_randSFEOfBCBitOT_typedPush_le_of_syncBarrier`,
  `advantage_randSFEOfBCBitOT_typedPush_le_of_exact_of_syncBarrier`,
  `advantage_randSFEOfBCBitOT_typedPush_le_of_empty_of_syncBarrier`,
  `eval_exec_randSFEOfBCBitOT_typedPush_eq_of_univ`,
  `eval_exec_randSFEOfBCBitOT_typedPush_eq_of_le_one`: pointwise pull-to-push bounds and exact
  cases.
* `isQueryBounded_run_fsfeRandCircuitFamily_typedPush`: reachable-run sampling budget for the
  ideal `ucTypedPushSystem` with `dummyAdversary`.
* `randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_syncBarrier`,
  `randSFEOfBCBitOT_typedPush_indist_of_exact_of_syncBarrier`,
  `randSFEOfBCBitOT_typedPush_indist_of_empty_of_syncBarrier`,
  `randSFEOfBCBitOT_typedPush_indist_of_univ_of_syncBarrier`: concrete
  `Game.IndistinguishableWithin` transfers.
* `randSFEOfBCBitOT_typedPush_source_witness_of_syncBarrier`,
  `randSFEOfBCBitOT_typedPush_execCut_witness_of_syncBarrier`,
  `isPPT_real_exec_randSFEOfBCBitOT_typedPush_of_cost`,
  `isPPT_ideal_exec_randSFEOfBCBitOT_typedPush_of_cost`: asymptotic uncapped and `Profile.execCut`
  profile witnesses and steadiness-free closed `IsPPT encBool` output laws.
* `randSFEOfBCBitOT_univ_fuel_separation`: full-corruption ideal-vs-real fuel separation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Internal pull-to-push bridge helpers -/

private theorem extBudget_univ (n : ℕ) :
    randSFESimOfBCBitOTExtBudget (Finset.univ : Finset (Fin n)) = 0 := by
  simp only [randSFESimOfBCBitOTExtBudget, randSFESimOfBitOTExtBound,
    maliciousGMWCircuitFamilySimExtBound, ↓reduceIte, ite_eq_right_iff, and_imp]
  rintro rfl he
  exact absurd he Finset.univ_nonempty.ne_empty

private theorem fuel_ideal_bound {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
    (κ : ℕ) (Cset : Finset (Fin n)) {tA : ℕ}
    (hA : (A κ Cset).IsExtQueryBounded tA) :
    (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A κ Cset).IsExtQueryBounded
      (tA * randSFESimOfBCBitOTExtBudget Cset) :=
  hA.comp (randSFESimOfBCBitOT_isExtQueryBounded n wIn wRand wOut C κ Cset)

private theorem eval_exec_typedPush_pair {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        A Cset Z κ) z fuelR).eval =
      (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ z).eval ∧
    (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ) z fuelI).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z).eval :=
  ⟨eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuelR,
   eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ
      (fuel_ideal_bound wIn wRand wOut C A κ Cset hA) hfuelI⟩

/-! ### Pointwise pull-to-push bounds and exact cases -/

section Pointwise

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)

/-- Intermediate synchronous-barrier step toward `#1212` (retaining the synchronous-barrier, local
explicit-broadcast, and local bit-OT stand-ins of `OfBCBitOT.lean`): pointwise pull-to-push
distinguishing bound matching `advantage_randSFEOfBCBitOT_compSim_le`, with separate explicit
`ucPullBridgeFuel` thresholds on the real and ideal executions. -/
theorem advantage_randSFEOfBCBitOT_typedPush_le_of_syncBarrier (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          A Cset Z κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ) z fuelI).eval ≤
      randSFEOfBCBitOTErr n wIn wRand wOut C κ q := by
  obtain ⟨hR, hId⟩ := eval_exec_typedPush_pair wIn wRand wOut C A Cset Z κ z hZ hA hfuelR hfuelI
  rw [hR, hId]
  exact advantage_randSFEOfBCBitOT_compSim_le n wIn wRand wOut C A Cset Z κ q z hq

/-- Intermediate synchronous-barrier step toward `#1212` (retaining the synchronous-barrier, local
explicit-broadcast, and local bit-OT stand-ins of `OfBCBitOT.lean`): call-independent
pull-to-push bound when `Cset` is downward closed. -/
theorem advantage_randSFEOfBCBitOT_typedPush_le_of_exact_of_syncBarrier {Cset : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          A Cset Z κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ) z fuelI).eval ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ := by
  obtain ⟨hR, hId⟩ := eval_exec_typedPush_pair wIn wRand wOut C A Cset Z κ z hZ hA hfuelR hfuelI
  rw [hR, hId]
  exact advantage_randSFEOfBCBitOT_compSim_le_of_exact n wIn wRand wOut C A hdown Z κ z

/-- Intermediate synchronous-barrier step toward `#1212` (retaining the synchronous-barrier, local
explicit-broadcast, and local bit-OT stand-ins of `OfBCBitOT.lean`): pull-to-push bound when
no party is corrupted, leaving only the `pairCount n` committed-AND soundness terms. Exact
simulation is not claimed for `n ≥ 2`. -/
theorem advantage_randSFEOfBCBitOT_typedPush_le_of_empty_of_syncBarrier
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ ∅).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ
      (tA * randSFESimOfBCBitOTExtBudget (∅ : Finset (Fin n))) ≤ fuelI) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          A ∅ Z κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) ∅ Z κ) z fuelI).eval ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  obtain ⟨hR, hId⟩ := eval_exec_typedPush_pair wIn wRand wOut C A ∅ Z κ z hZ hA hfuelR hfuelI
  rw [hR, hId]
  exact advantage_randSFEOfBCBitOT_compSim_le_of_empty n wIn wRand wOut C A Z κ z

/-- Full-corruption exact simulation for the synchronous-barrier protocol `randSFEProtocolOfBCBitOT`
(`#1212`): when every party is corrupted, `localSim` makes `0` external queries, so exact `PMF Bool`
equality holds once `ucPullBridgeFuel bZ tA ≤ fuelR` and `ucPullBridgeFuel bZ 0 ≤ fuelI`. -/
theorem eval_exec_randSFEOfBCBitOT_typedPush_eq_of_univ
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Finset.univ).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ 0 ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        A Finset.univ Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Finset.univ Z κ) z fuelI).eval :=
  let ⟨hR, hId⟩ := eval_exec_typedPush_pair wIn wRand wOut C A Finset.univ Z κ z hZ hA hfuelR
    (by simpa only [extBudget_univ, Nat.mul_zero] using hfuelI)
  hR.trans ((eval_exec_randSFEOfBCBitOT_eq_of_univ n wIn wRand wOut C A Z κ z).trans hId.symm)

variable {n} in
/-- With at most one party, the pull-to-push simulation of the synchronous-barrier protocol
`randSFEProtocolOfBCBitOT` (`#1212`) is exact for every corruption set. -/
theorem eval_exec_randSFEOfBCBitOT_typedPush_eq_of_le_one (hn : n ≤ 1) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        A Cset Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ) z fuelI).eval := by
  obtain ⟨hR, hId⟩ := eval_exec_typedPush_pair wIn wRand wOut C A Cset Z κ z hZ hA hfuelR hfuelI
  rw [hR, hId]
  exact eval_exec_randSFEOfBCBitOT_eq_of_le_one wIn wRand wOut C A hn Cset Z κ z

/-- Reachable-run sampling budget for `fsfeRandCircuitFamily` against `dummyAdversary` inside
`ucTypedPushSystem`, using `fsfeRandCircuitFamily_isBounded` (`tP = 1`, `tA = 1`). -/
theorem isQueryBounded_run_fsfeRandCircuitFamily_typedPush (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))
    (κ : ℕ) (z : List Bool) {tZ : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) Cset Z κ) z fuel).IsQueryBounded
      (2 + fuel * max tZ 1) := by
  have h := isQueryBounded_run_ucTypedPushSystem
    (A := dummyAdversary n _ _)
    (fsfeRandCircuitFamily_isBounded n wIn wRand wOut C κ Cset)
    (Machine.isBounded_id _) hZ fuel
  simpa only [max_self] using h

end Pointwise

/-! ### Concrete `Game.IndistinguishableWithin` transfers -/

section ConcreteGame

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type} {Resource : Type*}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)
  {Within : ℕ → Resource → UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
  {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}

/-- Intermediate synchronous-barrier step toward `#1212` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, slot-`1` `MultiHComNetQ.abort`, local `fMultiBCWord`, and local `fot Bool`):
concrete `Game.IndistinguishableWithin` transfer for `ucTypedPushGame` over arbitrary
`{Resource : Type*}` and `Within`, with separate real and ideal `ucPullBridgeFuel` bounds. -/
theorem randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_syncBarrier {q : ℕ → Resource → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ProbOracleComp.IsQueryBounded (test.env κ test.aux)
      (bZ κ r))
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (hq : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (absorbAdversary test.corrupted A test.env κ test.aux)
        (q κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * randSFESimOfBCBitOTExtBudget test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A fuelR)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) fuelI)
      Within (fun κ r => randSFEOfBCBitOTErr n wIn wRand wOut C κ (q κ r)) :=
  fun κ r test hw =>
    advantage_randSFEOfBCBitOT_typedPush_le_of_syncBarrier n wIn wRand wOut C A test.corrupted
      test.env κ (q κ r) test.aux (hZ κ r test hw) (hA κ r test hw) (hq κ r test hw)
      (hfuelR κ r test hw) (hfuelI κ r test hw)

/-- Intermediate synchronous-barrier step toward `#1212` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, slot-`1` `MultiHComNetQ.abort`, local `fMultiBCWord`, and local `fot Bool`):
call-independent concrete `Game.IndistinguishableWithin` transfer when every admissible test uses a
downward-closed corruption set. -/
theorem randSFEOfBCBitOT_typedPush_indist_of_exact_of_syncBarrier
    (hdown : ∀ κ r test, Within κ r test →
      ∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted)
    (hZ : ∀ κ r test, Within κ r test → ProbOracleComp.IsQueryBounded (test.env κ test.aux)
      (bZ κ r))
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * randSFESimOfBCBitOTExtBudget test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A fuelR)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) fuelI)
      Within (fun κ _ => authGMWOfBitOTBaseErr n
        (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C)) κ) :=
  fun κ r test hw =>
    advantage_randSFEOfBCBitOT_typedPush_le_of_exact_of_syncBarrier n wIn wRand wOut C A
      (hdown κ r test hw) test.env κ test.aux (hZ κ r test hw) (hA κ r test hw)
      (hfuelR κ r test hw) (hfuelI κ r test hw)

/-- Intermediate synchronous-barrier step toward `#1212` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, slot-`1` `MultiHComNetQ.abort`, local `fMultiBCWord`, and local `fot Bool`):
concrete `Game.IndistinguishableWithin` transfer when every admissible test has no corrupted parties
(`test.corrupted = ∅`). -/
theorem randSFEOfBCBitOT_typedPush_indist_of_empty_of_syncBarrier
    (hempty : ∀ κ r test, Within κ r test → test.corrupted = ∅)
    (hZ : ∀ κ r test, Within κ r test → ProbOracleComp.IsQueryBounded (test.env κ test.aux)
      (bZ κ r))
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * randSFESimOfBCBitOTExtBudget (∅ : Finset (Fin n))) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A fuelR)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) fuelI)
      Within (fun κ _ => (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) :=
  fun κ r test hw => by
    have hE := hempty κ r test hw
    have h := advantage_randSFEOfBCBitOT_typedPush_le_of_empty_of_syncBarrier n wIn wRand wOut C A
      test.env κ test.aux (hZ κ r test hw) (hE ▸ hA κ r test hw) (hfuelR κ r test hw)
      (hfuelI κ r test hw)
    simpa only [ucTypedPushGame, typedPushGame, hE] using h

/-- Intermediate synchronous-barrier step toward `#1212` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, slot-`1` `MultiHComNetQ.abort`, local `fMultiBCWord`, and local `fot Bool`):
zero-error concrete `Game.IndistinguishableWithin` transfer when every admissible test corrupts
every party (`test.corrupted = Finset.univ`), at tight ideal fuel `ucPullBridgeFuel (bZ κ r) 0`. -/
theorem randSFEOfBCBitOT_typedPush_indist_of_univ_of_syncBarrier
    (huniv : ∀ κ r test, Within κ r test → test.corrupted = Finset.univ)
    (hZ : ∀ κ r test, Within κ r test → ProbOracleComp.IsQueryBounded (test.env κ test.aux)
      (bZ κ r))
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 0 ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A fuelR)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) fuelI)
      Within (fun _ _ => 0) :=
  fun κ r test hw => by
    have hU := huniv κ r test hw
    have heq := eval_exec_randSFEOfBCBitOT_typedPush_eq_of_univ n wIn wRand wOut C A test.env κ
      test.aux (hZ κ r test hw) (hU ▸ hA κ r test hw) (hfuelR κ r test hw) (hfuelI κ r test hw)
    simp only [ucTypedPushGame, typedPushGame, hU, heq, Game.advantage_self, le_rfl]

end ConcreteGame

/-! ### Asymptotic profile witnesses, `Profile.execCut`, and closed output laws -/

section AsymptoticAndExecCut

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR}

include hwIn hwRand hC

/-- **Asymptotic uncapped profile witness** (synchronous-barrier, local explicit-broadcast, and
local bit-OT stand-ins, `#1212`; `SteadyAdversaryAdmissible`, `#5293`; not interactive Turing
machine UC): for each eligible adversary `A` of `randSFEOfBCBitOTSource`, the single simulator
`compSim (randSFESimOfBCBitOT …) A` (fixed before `Cset` and `Z`) is eligible for
`maliciousGMWCircuitFamilyTarget`, carries every admitted test without query-bound premises, and
achieves `Computational.Close` between `ucTypedPushSystem` runs at any separate fuel schedules
meeting the pull-bridge budgets. -/
theorem randSFEOfBCBitOT_typedPush_source_witness_of_syncBarrier
    (hA : (randSFEOfBCBitOTSource n ctl).Eligible ctl A) :
    let S := compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A
    (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Eligible ctl S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR),
        (randSFEOfBCBitOTSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z →
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
          (∀ κ z,
            ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ)
              z (fuelR κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z κ)
              z (fuelI κ z)) := by
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfBCBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨w.eligible, fun Cset Z hZ => ⟨⟨hZ.1, trivial⟩, fun hZb hAb hfuelR hfuelI => ?_⟩⟩
  have hclose : Computational.Close
      (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z) := fun draw _ => by
    obtain hdown | ⟨pZ, hpZ⟩ := hZ.2
    · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hdown)
    · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
        w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)
  exact typedPush_of_close_two_fuel hclose hZb hAb
    (fun κ => fuel_ideal_bound wIn wRand wOut C A κ Cset (hAb κ)) hfuelR hfuelI

/-- **Asymptotic `Computational.Profile.execCut` profile witness** (synchronous-barrier, local
explicit-broadcast, and local bit-OT stand-ins, `#1212`; `SteadyAdversaryAdmissible`, `#5293`; not
interactive Turing machine UC): for each eligible adversary `A` of `randSFEOfBCBitOTExecCutSource`,
the single simulator `compSim (randSFESimOfBCBitOT …) A` (fixed before `Cset` and `Z`) is eligible
for `randSFEExecCutTarget`, carries every admitted `HasPolyRequestCost` test (including pull-model
`Computational.ExecCap` on the ideal execution) without query-bound premises, and achieves
`Computational.Close` between `ucTypedPushSystem` runs at any separate fuel schedules meeting the
pull-bridge budgets. -/
theorem randSFEOfBCBitOT_typedPush_execCut_witness_of_syncBarrier
    (hA : (randSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    let S := compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A
    (randSFEExecCutTarget n wIn wRand wOut C ctl).Eligible ctl S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR),
        (randSFEOfBCBitOTExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z →
        (randSFEExecCutTarget n wIn wRand wOut C ctl).Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
          (∀ κ z,
            ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ)
              z (fuelR κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z κ)
              z (fuelI κ z)) := by
  have w := randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hZ.2⟩,
    fun hZb hAb hfuelR hfuelI => ?_⟩⟩
  have hclose : Computational.Close
      (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z) := fun draw hdraw => by
    obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
      (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBCBitOTRealNetPort n)
        ctl hA.2.requestCostBounded Cset Z hZ.2) hdraw
    exact negligible_of_le (negligible_randSFEOfBCBitOTErr C
        (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
      w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩
  exact typedPush_of_close_two_fuel hclose hZb hAb
    (fun κ => fuel_ideal_bound wIn wRand wOut C A κ Cset (hAb κ)) hfuelR hfuelI

/-- Steadiness-free uniform closed `IsPPT encBool` output law for the fueled real
`ucTypedPushSystem` execution of `randSFEProtocolOfBCBitOT` (`#1212`), transferring
`isPPT_real_exec_randSFEOfBCBitOT_of_cost` distributionally via `isPPT_typedPush_of_eq` (not a
Turing machine executing the push scheduler directly). -/
theorem isPPT_real_exec_randSFEOfBCBitOT_typedPush_of_cost
    {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfBCBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBCBitOTRealNetPort n) ctl A)
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuelR : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ)
      z (fuelR κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_randSFEOfBCBitOT_of_cost C hwIn hwRand hC hA hcostA Cset hZ hcostZ)
    hZb hAb hfuelR

/-- Steadiness-free uniform closed `IsPPT encBool` output law for the fueled ideal
`ucTypedPushSystem` execution with `randSFESimOfBCBitOT` (`#1212`), transferring
`isPPT_ideal_exec_randSFEOfBCBitOT_of_cost` distributionally via `isPPT_typedPush_of_eq` (not a
Turing machine executing the push scheduler directly). -/
theorem isPPT_ideal_exec_randSFEOfBCBitOT_typedPush_of_cost
    {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfBCBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfBCBitOTRealNetPort n) ctl A)
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuelI : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuelI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBCBitOTExtBudget Cset) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ) z (fuelI κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_randSFEOfBCBitOT_of_cost C hwIn hwRand hC hA hcostA Cset hZ hcostZ)
    hZb (fun κ => fuel_ideal_bound wIn wRand wOut C A κ Cset (hAb κ)) hfuelI

end AsymptoticAndExecCut

/-! ### Full-corruption ideal-vs-real fuel separation -/

/-- **Full-corruption ideal-vs-real fuel separation** (reusing `pushProbeEnv`,
`eval_run_typedPush_pushProbeEnv_four`, and `eval_run_typedPush_pushProbeEnv_five` from
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`): at `Cset = Finset.univ`,
`randSFESimOfBCBitOT` answers `q` via `localSim` with `0` external queries and completes at
`fuelI = 3 = ucPullBridgeFuel 1 0`, while `randSFEProtocolOfBCBitOT` with `dummyAdversary` times out
at `fuelR = 4` and completes at `5`. Thus advantage is `1` at `(4, 3)` and equal fuels `(4, 4)`
(scheduler timeout alone, not a protocol attack), and `0` at `(5, 3)`. -/
theorem randSFEOfBCBitOT_univ_fuel_separation {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (q : RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ) z 4).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _))
          Finset.univ (pushProbeEnv q) κ) z 3).eval = 1 ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ) z 4).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _))
          Finset.univ (pushProbeEnv q) κ) z 4).eval = 1 ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ) z 5).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _))
          Finset.univ (pushProbeEnv q) κ) z 3).eval = 0 := by
  have hZ1 : ProbOracleComp.IsQueryBounded
      (pushProbeEnv (n := n) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (AdvR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n)) q κ z)
      1 := by
    dsimp only [pushProbeEnv, queryAdv]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hR4 := eval_run_typedPush_pushProbeEnv_four (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
    Finset.univ q κ z
  have hR5 := eval_run_typedPush_pushProbeEnv_five (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
    Finset.univ q κ z le_rfl
  have hS0 : (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _)
      κ Finset.univ).IsExtQueryBounded 0 := by
    simpa only [extBudget_univ, Nat.mul_zero] using
      fuel_ideal_bound wIn wRand wOut C (dummyAdversary n _ _) κ Finset.univ
        (Machine.isExtQueryBounded_id _)
  have hI (f : ℕ) (hf : 3 ≤ f) :
      (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _))
        Finset.univ (pushProbeEnv q) κ) z f).eval = PMF.pure true := by
    rw [eval_exec_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z hZ1 hS0
      (show ucPullBridgeFuel 1 0 ≤ f by simpa [ucPullBridgeFuel] using hf),
      eval_exec_pushProbeEnv]
  rw [hI 3 le_rfl, hI 4 (by decide), TypedPush.eval_exec, hR4, PMF.pure_map, Option.getD_none,
    TypedPush.eval_exec, hR5, PMF.pure_map, Option.getD_some]
  exact ⟨Game.advantage_pure_of_ne (by decide), Game.advantage_pure_of_ne (by decide),
    Game.advantage_self _⟩

/-! ### Closed non-vacuous sanity checks -/

private example :
    let C : (κ : ℕ) → Circuit Boolean.signature (1 * 1 + 1) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩)
    (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT 1 (fun _ => 1) (fun _ => 1)
        (fun _ => 1) C) (dummyAdversary 1 _ _) ∅
        (pushProbeEnv (Sum.inr (Sum.inl ()))) 0) [] (ucPullBridgeFuel 1 1)).eval =
      (TypedPush.exec (ucTypedPushSystem
        (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) C).toProtocol
        (compSim (randSFESimOfBCBitOT 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) C)
          (dummyAdversary 1 _ _)) ∅ (pushProbeEnv (Sum.inr (Sum.inl ()))) 0) []
        (ucPullBridgeFuel 1 (1 * randSFESimOfBCBitOTExtBudget (∅ : Finset (Fin 1))))).eval := by
  intro C
  exact eval_exec_randSFEOfBCBitOT_typedPush_eq_of_le_one (fun _ => 1) (fun _ => 1) (fun _ => 1)
    C (dummyAdversary 1 _ _) (by decide) ∅ (pushProbeEnv (Sum.inr (Sum.inl ()))) 0 []
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) le_rfl le_rfl

private example :
    let w : ℕ → ℕ := fun _ => 1
    let c0 : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) :=
      Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩)
    let C : (κ : ℕ) → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => c0
    randSFESimOfBCBitOTExtBudget (∅ : Finset (Fin 1)) = 3 ∧
      randSFESimOfBCBitOTExtBudget (∅ : Finset (Fin 2)) = 2 ∧
      randSFESimOfBCBitOTExtBudget ({1} : Finset (Fin 2)) = 6 ∧
      randSFESimOfBCBitOTExtBudget (Finset.univ : Finset (Fin 2)) = 0 ∧
      (∃ κ, randSFEOfBCBitOTErr 2 w w w C κ 1 < 1) ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT 2 w w w C)
          (dummyAdversary 2 _ _) Finset.univ (pushProbeEnv (Sum.inr (Sum.inl ()))) 0) [] 4).eval
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily 2 w w w C).toProtocol
          (compSim (randSFESimOfBCBitOT 2 w w w C) (dummyAdversary 2 _ _)) Finset.univ
          (pushProbeEnv (Sum.inr (Sum.inl ()))) 0) [] 3).eval = 1 := by
  intro w c0 C
  have hneg := negligible_randSFEOfBCBitOTErr C
    (polynomiallyBounded_randSFECap C (.const 1) (.const 1) (.const c0.code)) (.const 1)
  have hlt : ∃ κ, randSFEOfBCBitOTErr 2 w w w C κ 1 < 1 := by
    simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨hsep, _, _⟩ := randSFEOfBCBitOT_univ_fuel_separation w w w C (Sum.inr (Sum.inl ())) 0 []
  exact ⟨by decide, by decide, by decide, by decide, hlt, hsep⟩

end Cslib.Crypto.Protocols.UC
