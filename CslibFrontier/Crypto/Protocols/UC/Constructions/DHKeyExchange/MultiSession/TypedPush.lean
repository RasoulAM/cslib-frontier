/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.TypedPush.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.TypedPush.Sharpness
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Typed-Push (`UC.TypedPush`) Lift of Multi-Session UC Diffie-Hellman Key Exchange

Original library infrastructure (independent formulation; no cited quantitative theorem) lifting
multi-session Diffie-Hellman Key Exchange (`dhMultiReal F gen SID`, `fkeGroupMulti F gen SID`,
and `dhMultiSim F SID`) from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/MultiSession.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/MultiSession/Concrete.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Concrete.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/ExecCut.lean` into the statically
typed three-role pull-to-push bridge `ucTypedPushSystem` (`TypedPush.PullBridge`,
`TypedPush.PullBridgeConcrete`, `TypedPush.Concrete`).

Re-exports `MultiSession.TypedPush.Budgets` (exact external-query budget `dhMultiSimExtQueries` and
the `dhMultiSim_isExtQueryBounded_iff` pre-state tightness characterization).
`MultiSession.TypedPush.Sharpness`
(asymmetric and symmetric `repeatPushProbeEnv` thresholds plus the reachable `2`-query `C = {0}`
`3`-hop release probe `dhMultiCorruptReleaseEnv`) is imported non-publicly for the closed examples.

## Main results

* **Exact corrupted-session lifts (nonempty `C`):**
  `eval_exec_dhMulti_dummy_typedPush_eq_of_nonempty`,
  `eval_exec_dhMulti_typedPush_eq_of_nonempty`,
  `dhMulti_corrupt_dummy_typedPush_indistinguishableWithin`,
  `dhMulti_corrupt_typedPush_indistinguishableWithin`.
* **Pointwise DDH advantage bounds and `Game.IndistinguishableWithin` transfers (`C = ∅`):**
  `advantage_dhMulti_dummy_typedPush_le_of_queryBounded`,
  `advantage_dhMulti_typedPush_le_of_queryBounded`,
  `dhMulti_dummy_typedPush_indistinguishableWithin_of_ddh_of_reduction_within`,
  `dhMulti_typedPush_indistinguishableWithin_of_ddh_of_reduction_within`,
  `exists_withinDDHControl_dhMulti_typedPush_le`,
  `exists_withinDDHControl_dhMulti_dummy_typedPush_le`.
* **`Profile.execCut` and DDH-free closed `IsPPT` lifts:**
  `dhMulti_typedPush_dummy_execCut_of_ddh`, `dhMulti_typedPush_execCut_of_ddh`,
  `isPPT_real_exec_dhMulti_typedPush_execCut`,
  `isPPT_ideal_exec_dhMulti_corrupt_typedPush_execCut`.
* **`7`-query `ucWithinCalls` separation:**
  `not_dhMulti_typedPush_indistinguishableWithin_ucWithinCalls`.

## Scope and model boundary

* **Embedded pull bridge only:** every theorem quantifies strictly over embedded pull-model
  wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) in `ucTypedPushSystem`, not arbitrary native
  `PushComponent` or `EnvComponent` participants, and claims no equivalence with polynomial-time
  ITM UC [Canetti2020].
* **Static corruption and profile caveats:** fixed two-party (`Fin 2`), static corruption
  `C : Finset (Fin 2)` shared across all `SID` sessions. The `Profile.execCut` lifts inherit
  `dhMultiExecCutSource` (`DhMultiAdversaryAdmissible` / `SteadyAdversaryAdmissible` on general
  adversaries and `HasPolyRequestCost` on environments; `dhMulti_typedPush_dummy_execCut_of_ddh`
  discharges admissibility for `dummyAdversary`). In `dhMulti_typedPush_execCut_of_ddh` and
  `dhMulti_typedPush_dummy_execCut_of_ddh`, query bounds `{bZ}`, `{tA}`, `hZq`, `hAq`, and fuel
  schedules appear strictly inside the `Computational.Close` claim and never gate target
  eligibility or test admission.
* **Reduction and `IsPPT` caveats:**
  `dhMulti_typedPush_indistinguishableWithin_of_ddh_of_reduction_within`
  and its dummy specialization retain the conditional `hMap` (`WithinDDH`) premise from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Concrete.lean`
  (`dhMulti*_indistinguishableWithin_of_ddh_of_reduction_within`); the general version
  also retains `Machine.IsBounded` and `ucWithinCalls` for `ucAbsorbBound`. The
  `exists_withinDDHControl_dhMulti*_typedPush_le` theorems (lifting the `WithinDDHControl`
  framework of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/MultiSession/Concrete.lean`)
  eliminate `hMap` via uniform `ProbOracleComp.lowerWith` adaptation and `AdversaryCap`, hoisting
  `(Q, B)` ahead of `gen`, `εDDH`, `κ`, and fuel schedules (still existential over uniform
  strict-PPT certificates rather than a single-`κ` budget compiler). Closed `IsPPT encBool` laws
  transfer `ProbComp.eval` via `eval_exec_ucTypedPushSystem`, not a TM simulating the push
  scheduler directly.
* **Query-bound and sharpness caveats:** `dhMultiSimExtQueries` (`1` on `{0, 1}`, `3` otherwise)
  counts external backdoor queries only (private `dhResolveExps` coin draws are uncharged).
  Pre-state tightness refutations for `2` queries use explicit pre-states;
  `dhMultiCorruptReleaseEnv`
  reaches the `3`-query path from `[]` at `C = {0}`. Fuel-deficit gaps reflect scheduler timeout,
  not a protocol attack.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 10.5 and 10.11.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Exact zero-error corrupted-session lifts (`C.Nonempty`) -/

/-- Exact `PMF Bool` equality for `dhMultiReal F gen SID` (`dummyAdversary`) vs.
`(fkeGroupMulti F gen SID).toProtocol` (`dhMultiSim F SID`) in `ucTypedPushSystem` whenever
`C.Nonempty`, with separate real and ideal `ucPullBridgeFuel` thresholds (`1` at `C = {0, 1}`,
`3` at `C = {0}` or `{1}`). -/
theorem eval_exec_dhMulti_dummy_typedPush_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (dhMultiSimExtQueries C) ≤ fuelI) :
    (exec (ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) C Z κ)
        z fuelR).eval =
      (exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z κ)
        z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (dhMultiReal F gen SID) (dummyAdversary 2 _ _) C Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z κ z hZ
      (dhMultiSim_isExtQueryBounded F SID κ C) hfuelI]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_dhMulti_eq_of_nonempty F gen C hC (dummyAdversary 2 _ _) Z κ z

/-- Exact `PMF Bool` equality for `dhMultiReal F gen SID` vs. `fkeGroupMulti` against any
`tA`-external-query-bounded adversary `A` whenever `C.Nonempty`, with separate real and ideal
`ucPullBridgeFuel` thresholds. -/
theorem eval_exec_dhMulti_typedPush_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * dhMultiSimExtQueries C) ≤ fuelI) :
    (exec (ucTypedPushSystem (dhMultiReal F gen SID) A C Z κ) z fuelR).eval =
      (exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
        (compSim (dhMultiSim F SID) A) C Z κ) z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (dhMultiReal F gen SID) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
      (compSim (dhMultiSim F SID) A) C Z κ z hZ
      (hA.comp (dhMultiSim_isExtQueryBounded F SID κ C)) hfuelI,
    eval_exec_dhMulti_eq_of_nonempty F gen C hC A Z κ z]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `Game.IndistinguishableWithin` transfer for
`dummyAdversary` and `dhMultiSim F SID` in `ucTypedPushGame` (external-query bounds only). -/
theorem dhMulti_corrupt_dummy_typedPush_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type)
    [DecidableEq SID] {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test → test.corrupted.Nonempty)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (dhMultiSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) fuelI)
      Within (fun _ _ => 0) := fun κ r test hw => by
  simp only [ucTypedPushGame, typedPushGame,
    eval_exec_dhMulti_dummy_typedPush_eq_of_nonempty F gen SID (hC κ r test hw) test.env κ
      test.aux (hZ κ r test hw) (hfuelR κ r test hw) (hfuelI κ r test hw),
    Game.advantage_self, le_rfl]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `Game.IndistinguishableWithin` transfer for
any `tA`-external-query-bounded adversary `A` and `compSim (dhMultiSim F SID) A` in
`ucTypedPushGame`. -/
theorem dhMulti_corrupt_typedPush_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type)
    [DecidableEq SID] {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, C.Nonempty → (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test → test.corrupted.Nonempty)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * dhMultiSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dhMultiReal F gen SID) A fuelR)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) fuelI)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => dhMulti_corrupt_indistinguishableWithin F gen SID A (Resource := Resource)
      κ r test (hC κ r test hw))
    (fun κ r test hw => ⟨bZ κ r, tA κ, hZ κ r test hw, hA κ _ (hC κ r test hw),
      hfuelR κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, _, hZ κ r test hw,
      (hA κ _ (hC κ r test hw)).comp (dhMultiSim_isExtQueryBounded F SID κ _),
      hfuelI κ r test hw⟩)

/-! ### 2. Pointwise DDH advantage bounds and `Game.IndistinguishableWithin` transfers -/

/-- Pointwise concrete factor-`1` DDH reduction bound for all-honest (`C = ∅`) multi-session DHKE
with `dummyAdversary` and `dhMultiSim F SID` in `ucTypedPushSystem`. -/
theorem advantage_dhMulti_dummy_typedPush_le_of_queryBounded
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ) (aux : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ)
    (hQ : ProbOracleComp.IsQueryBounded (Z κ aux) (Q κ))
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ 3 ≤ fuelI) :
    let dummy := dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)
    let D := dhMultiDistinguisherOfQueryBounded F SID Q dummy Z aux
    Game.advantage
        (exec (ucTypedPushSystem (dhMultiReal F gen SID) dummy ∅ Z κ) aux fuelR).eval
        (exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
          (dhMultiSim F SID) ∅ Z κ) aux fuelI).eval ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval) D κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval) D κ) +
        (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  intro dummy D
  rw [← toNNReal_tsum_invOrder F.toPrimeOrderGroupFamily (gen κ).eval,
    eval_exec_ucTypedPushSystem (dhMultiReal F gen SID) dummy ∅ Z κ aux hZ
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) ∅ Z κ aux
      hZ (dhMultiSim_isExtQueryBounded_three F SID κ ∅) hfuelI]
  simpa only [advantage, exec_compSim, absorbAdversary_dummy, dummy, D] using
    advantage_dhMulti_le_of_queryBounded F gen Q dummy Z κ aux
      (by simpa only [dummy, absorbAdversary_dummy] using hQ)

/-- Pointwise concrete factor-`1` DDH reduction bound for all-honest (`C = ∅`) multi-session DHKE
with a general `tA`-external-query-bounded adversary `A` and `compSim (dhMultiSim F SID) A` in
`ucTypedPushSystem`. -/
theorem advantage_dhMulti_typedPush_le_of_queryBounded
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ)
    (hA : (A κ ∅).IsExtQueryBounded tA)
    (hQ : ProbOracleComp.IsQueryBounded (absorbAdversary ∅ A Z κ aux) (Q κ))
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * 3) ≤ fuelI) :
    let D := dhMultiDistinguisherOfQueryBounded F SID Q A Z aux
    Game.advantage
        (exec (ucTypedPushSystem (dhMultiReal F gen SID) A ∅ Z κ) aux fuelR).eval
        (exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
          (compSim (dhMultiSim F SID) A) ∅ Z κ) aux fuelI).eval ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval) D κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval) D κ) +
        (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  intro D
  rw [← toNNReal_tsum_invOrder F.toPrimeOrderGroupFamily (gen κ).eval,
    eval_exec_ucTypedPushSystem (dhMultiReal F gen SID) A ∅ Z κ aux hZ hA hfuelR,
    eval_exec_ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
      (compSim (dhMultiSim F SID) A) ∅ Z κ aux hZ
      (hA.comp (dhMultiSim_isExtQueryBounded_three F SID κ ∅)) hfuelI]
  exact advantage_dhMulti_le_of_queryBounded F gen Q A Z κ aux hQ

/-- Conditional `ucTypedPushGame` transfer of
`dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within` (retains the `hMap` premise on
`dhMultiDistinguisherOfQueryBounded`; see `exists_withinDDHControl_dhMulti_dummy_typedPush_le`
for the unconditional uniform finite-control reduction). -/
theorem dhMulti_dummy_typedPush_indistinguishableWithin_of_ddh_of_reduction_within
    {UCRes DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID]
    {WithinUC : ℕ → UCRes → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (qZ : ℕ → UCRes → ℕ) (mapRes : ℕ → UCRes → DDHRes)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hQ : ∀ κ r test, WithinUC κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (qZ κ r))
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => qZ κ r)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) test.env test.aux))
    (hfuelR : ∀ κ r test, WithinUC κ r test → ucPullBridgeFuel (qZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, WithinUC κ r test →
      ucPullBridgeFuel (qZ κ r) (dhMultiSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) fuelI)
      WithinUC
      (fun κ r =>
        εDDH κ (mapRes κ r) +
          (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
          (10 * (qZ κ r + 1) : ℝ≥0) / 2 ^ κ) := by
  simpa only [toNNReal_tsum_invOrder F.toPrimeOrderGroupFamily] using
    ucTypedPushGame_indistinguishableWithin
      (dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within F gen SID qZ mapRes
        (fun κ r test hw _ => hQ κ r test hw) hDDH hMap)
      (fun κ r test hw => ⟨qZ κ r, 1, hQ κ r test hw, Machine.isExtQueryBounded_id _,
        hfuelR κ r test hw⟩)
      (fun κ r test hw => ⟨qZ κ r, _, hQ κ r test hw, dhMultiSim_isExtQueryBounded F SID κ _,
        hfuelI κ r test hw⟩)

/-- Conditional `ucTypedPushGame` transfer of
`dhMulti_indistinguishableWithin_of_ddh_of_reduction_within` (retains `Machine.IsBounded (qA κ)`,
`ucWithinCalls` for `ucAbsorbBound`, and `hMap`; see
`exists_withinDDHControl_dhMulti_typedPush_le` for the unconditional uniform finite-control
reduction). -/
theorem dhMulti_typedPush_indistinguishableWithin_of_ddh_of_reduction_within
    {UCRes DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {WithinUC : ℕ → UCRes → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      AdvQ AdvR → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (qZ : ℕ → UCRes → ℕ) (mapRes : ℕ → UCRes → DDHRes)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hQ : ∀ κ r test, WithinUC κ r test → ucWithinCalls κ (qZ κ r) test)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhMultiDistinguisherOfQueryBounded F SID
          (fun _ => ucAbsorbBound (qZ κ r) (qA κ)) A test.env test.aux))
    (hfuelR : ∀ κ r test, WithinUC κ r test → ucPullBridgeFuel (qZ κ r) (qA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, WithinUC κ r test →
      ucPullBridgeFuel (qZ κ r) (qA κ * dhMultiSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dhMultiReal F gen SID) A fuelR)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) fuelI)
      WithinUC
      (fun κ r =>
        εDDH κ (mapRes κ r) +
          (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
          (10 * (ucAbsorbBound (qZ κ r) (qA κ) + 1) : ℝ≥0) / 2 ^ κ) := by
  simpa only [toNNReal_tsum_invOrder F.toPrimeOrderGroupFamily] using
    ucTypedPushGame_indistinguishableWithin
      (dhMulti_indistinguishableWithin_of_ddh_of_reduction_within F gen SID A (fun κ => hA κ ∅)
        qZ mapRes (fun κ r test hw _ => hQ κ r test hw) hDDH hMap)
      (fun κ r test hw => ⟨qZ κ r, qA κ,
        machineWithinCalls_imp_queries (D := fun k => test.env k test.aux) (hQ κ r test hw),
        (hA κ _).isExtQueryBounded, hfuelR κ r test hw⟩)
      (fun κ r test hw => ⟨qZ κ r, _,
        machineWithinCalls_imp_queries (D := fun k => test.env k test.aux) (hQ κ r test hw),
        (hA κ _).isExtQueryBounded.comp (dhMultiSim_isExtQueryBounded F SID κ _),
        hfuelI κ r test hw⟩)

/-- Uniform finite-control all-honest (`C = ∅`) DDH reduction lifted into `ucTypedPushSampled`:
hoists `(Q, B)` ahead of `gen`, `εDDH`, `κ`, query bounds, and fuel schedules from
`exists_withinDDHControl_dhMulti_le` (no `hMap` premise). -/
theorem exists_withinDDHControl_dhMulti_typedPush_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw).IsPPT ∧
      (∀ κ, F.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw)) ∧
      (∀ (gen : ℕ → ProbComp F.Desc) {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
        ∀ (κ descBits elemBits tA : ℕ) {bZ : List Bool → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
          (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
          dhMultiDummyReplyCap descBits elemBits ≤ L κ →
          (A κ ∅).IsExtQueryBounded tA →
          (∀ aux ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ aux) (bZ aux)) →
          (∀ aux ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ aux) tA ≤ fuelR κ aux) →
          (∀ aux ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ aux) (tA * 3) ≤ fuelI κ aux) →
          Game.advantage
              (ucTypedPushSampled (dhMultiReal F gen SID) A ∅ Z fuelR draw κ)
              (ucTypedPushSampled (fkeGroupMulti F gen SID).toProtocol
                (compSim (dhMultiSim F SID) A) ∅ Z fuelI draw κ) ≤
            εDDH κ B +
              (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
              (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, _, hddhLe⟩ :=
    exists_withinDDHControl_dhMulti_le F descDecoder sidDecoder control hL A Z draw
      hA hZ hcapA hdraw
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl,
    fun gen {_} hDDH κ descBits elemBits tA {bZ fuelR fuelI} hDesc hElem hcap hAq hZq hfR hfI => ?_⟩
  rw [ucTypedPushSampled_eq_sampled (dhMultiReal F gen SID) A ∅ Z fuelR draw hAq
      (fun aux haux => ⟨bZ aux, hZq aux haux, hfR aux haux⟩),
    ucTypedPushSampled_eq_sampled (fkeGroupMulti F gen SID).toProtocol
      (compSim (dhMultiSim F SID) A) ∅ Z fuelI draw
      (hAq.comp (dhMultiSim_isExtQueryBounded_three F SID κ ∅))
      (fun aux haux => ⟨bZ aux, hZq aux haux, hfI aux haux⟩)]
  exact hddhLe gen hDDH κ descBits elemBits hDesc hElem hcap

/-- Dummy-adversary specialization of `exists_withinDDHControl_dhMulti_typedPush_le`, pairing
`dummyAdversary` directly with `dhMultiSim F SID` and discharging `A.IsPPT` and `AdversaryCap`. -/
theorem exists_withinDDHControl_dhMulti_dummy_typedPush_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F))
    (draw : Computational.Sampler)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder))
    (hdraw : IsPPTOn encUnary encBits draw) :
    let dummy := dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q dummy Z draw).IsPPT ∧
      (∀ κ, F.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q dummy Z draw)) ∧
      (∀ (gen : ℕ → ProbComp F.Desc) {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
        ∀ (κ descBits elemBits : ℕ) {bZ : List Bool → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
          (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
          dhMultiDummyReplyCap descBits elemBits ≤ L κ →
          (∀ aux ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ aux) (bZ aux)) →
          (∀ aux ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ aux) 1 ≤ fuelR κ aux) →
          (∀ aux ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ aux) 3 ≤ fuelI κ aux) →
          Game.advantage
              (ucTypedPushSampled (dhMultiReal F gen SID) dummy ∅ Z fuelR draw κ)
              (ucTypedPushSampled (fkeGroupMulti F gen SID).toProtocol
                (dhMultiSim F SID) ∅ Z fuelI draw κ) ≤
            εDDH κ B +
              (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
              (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) := by
  intro dummy
  obtain ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, hddhLe⟩ :=
    exists_withinDDHControl_dhMulti_dummy_le F descDecoder sidDecoder hL Z draw hZ hdraw
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl,
    fun gen {_} hDDH κ descBits elemBits {bZ fuelR fuelI} hDesc hElem hcap hZq hfR hfI => ?_⟩
  rw [ucTypedPushSampled_eq_sampled (dhMultiReal F gen SID) dummy ∅ Z fuelR draw
      (Machine.isExtQueryBounded_id _)
      (fun aux haux => ⟨bZ aux, hZq aux haux, hfR aux haux⟩),
    ucTypedPushSampled_eq_sampled (fkeGroupMulti F gen SID).toProtocol
      (dhMultiSim F SID) ∅ Z fuelI draw
      (dhMultiSim_isExtQueryBounded_three F SID κ ∅)
      (fun aux haux => ⟨bZ aux, hZq aux haux, hfI aux haux⟩)]
  exact hddhLe gen hDDH κ descBits elemBits hDesc hElem hcap

/-! ### 3. `Profile.execCut` `Computational.Close` and closed `IsPPT` lifts -/

/-- Execution-capped dummy-adversary lift of `dhMulti_execCut_dummy_witness_of_ddh` into
`ucTypedPushSystem`. Query bounds `{bZ}`, `hZq`, and fuel schedules appear strictly inside the
`Computational.Close` claim and never gate target eligibility or test admission. -/
theorem dhMulti_typedPush_dummy_execCut_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F))
    (hZ : (dhMultiExecCutSource F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder)).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z) :
    let tgt := dhMultiExecCutTarget F descDecoder sidDecoder gen
      (dhMultiRealNetPort F descDecoder sidDecoder)
    tgt.Eligible (dhMultiRealNetPort F descDecoder sidDecoder) (dhMultiSim F SID) ∧
      tgt.Tests (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder) (dhMultiSim F SID) C Z ∧
      ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (dhMultiSimExtQueries C) ≤ fuelI κ z) →
        Computational.Close
          (fun κ z => exec (ucTypedPushSystem (dhMultiReal F gen SID)
            (dummyAdversary 2 _ _) C Z κ) z (fuelR κ z))
          (fun κ z => exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
            (dhMultiSim F SID) C Z κ) z (fuelI κ z)) :=
  let w := dhMulti_execCut_dummy_witness_of_ddh F descDecoder sidDecoder gen hgen hddh
  ⟨w.eligible, w.carry C Z hZ, fun {_ _ _} hZq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun κ => dhMultiSim_isExtQueryBounded F SID κ C)
      hfR hfI⟩

/-- Execution-capped general-adversary lift of `dhMulti_execCut_witness_of_ddh` into
`ucTypedPushSystem`. Query bounds `{bZ}`, `{tA}`, `hZq`, `hAq`, and fuel schedules appear strictly
inside the `Computational.Close` claim and never gate target eligibility or test admission. -/
theorem dhMulti_typedPush_execCut_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiExecCutSource F descDecoder sidDecoder control).Eligible control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hZ : (dhMultiExecCutSource F descDecoder sidDecoder control).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) control A C Z) :
    let tgt := dhMultiExecCutTarget F descDecoder sidDecoder gen control
    tgt.Eligible control (compSim (dhMultiSim F SID) A) ∧
      tgt.Tests (keGroupMultiPartyPort F descDecoder sidDecoder) control
        (compSim (dhMultiSim F SID) A) C Z ∧
      ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * dhMultiSimExtQueries C) ≤ fuelI κ z) →
        Computational.Close
          (fun κ z => exec (ucTypedPushSystem (dhMultiReal F gen SID) A C Z κ) z (fuelR κ z))
          (fun κ z => exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
            (compSim (dhMultiSim F SID) A) C Z κ) z (fuelI κ z)) :=
  let w := dhMulti_execCut_witness_of_ddh F descDecoder sidDecoder gen hgen control hddh A hA
  ⟨w.eligible, w.carry C Z hZ, fun {_ _ _ _} hZq hAq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp (dhMultiSim_isExtQueryBounded F SID κ C)) hfR hfI⟩

/-- DDH-free closed uniform strict-PPT output law (`IsPPT encBool`) for fueled real
`dhMultiReal F gen SID` runs in `ucTypedPushSystem` (transferred via `eval_exec_ucTypedPushSystem`,
not a TM simulating the push scheduler directly). -/
theorem isPPT_real_exec_dhMulti_typedPush_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (dhMultiReal F gen SID) A C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_dhMulti_execCut F descDecoder sidDecoder gen hgen control hA hAcost C hZ hcost)
    hZq hAq hfuel

/-- DDH-free closed uniform strict-PPT output law (`IsPPT encBool`) for fueled corrupted
(`C.Nonempty`) ideal `fkeGroupMulti` runs with `compSim (dhMultiSim F SID) A` in
`ucTypedPushSystem` (transferred via `eval_exec_ucTypedPushSystem`, not a TM simulating the push
scheduler directly). -/
theorem isPPT_ideal_exec_dhMulti_corrupt_typedPush_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * dhMultiSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fkeGroupMulti F gen SID).toProtocol
        (compSim (dhMultiSim F SID) A) C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_dhMulti_corrupt_execCut F descDecoder sidDecoder gen hgen control hA hAcost
      hC hZ hcost)
    hZq (fun κ => (hAq κ).comp (dhMultiSim_isExtQueryBounded F SID κ C)) hfuel

/-! ### 4. Multi-session `7`-query `ucWithinCalls` separation in `ucTypedPushGame` -/

open Classical in
/-- **Multi-session `7`-query `ucWithinCalls` impossibility in `ucTypedPushGame`:** for every
`F, gen, SID, sid₀`, every (even computationally and query-unbounded) simulator `S`, every ideal
fuel schedule `fuelI`, and every `qZ ≥ 7` with `ε κ qZ + E[1 / |G|] < 1`, once
`fuelR κ [] ≥ ucPullBridgeFuel 7 1`, `dhMultiReal F gen SID` cannot be `ε`-indistinguishable from
`(fkeGroupMulti F gen SID).toProtocol` under `ucWithinCalls` in `ucTypedPushGame`. -/
theorem not_dhMulti_typedPush_indistinguishableWithin_ucWithinCalls
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ}
    (hq : 7 ≤ qZ) (hfR : ucPullBridgeFuel 7 1 ≤ fuelR κ [])
    (hε : ε κ qZ + (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol S fuelI)
      ucWithinCalls ε := by
  intro hInd
  let check : F.Desc → List Bool → List Bool → List Bool → Bool := fun d u v w =>
    decide (∃ a b : ZMod (F.order d),
      u = F.encode d (a • F.generator d) ∧
      v = F.encode d (b • F.generator d) ∧
      w = F.encode d ((a * b) • F.generator d))
  have hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true :=
    fun _ _ a b => decide_eq_true ⟨a, b, rfl, rfl, rfl⟩
  have huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂ := by
    intro d _ u v w₁ w₂ h1 h2
    obtain ⟨a₁, b₁, rfl, hv₁, rfl⟩ := of_decide_eq_true h1
    obtain ⟨a₂, b₂, hu₂, hv₂, rfl⟩ := of_decide_eq_true h2
    rw [F.smul_generator_injective d (F.encode_injective d hu₂),
      F.smul_generator_injective d (F.encode_injective d (hv₁.symm.trans hv₂))]
  let Z := dhMultiKeyCheckEnv F SID sid₀ check
  have hZ : ProbOracleComp.IsQueryBounded (Z κ []) 7 :=
    (dhMultiKeyCheckEnv_isQueryBounded F SID sid₀ check κ []).of_le fun q => by cases q <;> simp
  have hle := hInd κ qZ ⟨∅, Z, []⟩ (dhMultiKeyCheckEnv_withinCalls F SID sid₀ check ∅ [] hq)
  have hR_eq : ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _)
      fuelR ⟨∅, Z, []⟩ κ =
      ucGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) ⟨∅, Z, []⟩ κ :=
    eval_exec_ucTypedPushSystem _ _ ∅ Z κ [] hZ (Machine.isExtQueryBounded_id _) hfR
  have hI_le : (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol S fuelI
        ⟨∅, Z, []⟩ κ).succProbability ≤
      (ucGame (fkeGroupMulti F gen SID).toProtocol S ⟨∅, Z, []⟩ κ).succProbability := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_
    rw [ucTypedPushGame, eval_typedPushGame_true]
    exact eval_run_ucTypedPushSystem_some_le _ S ∅ Z κ [] (fuelI κ []) true
  have hs1 : (ucGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _)
      ⟨∅, Z, []⟩ κ).succProbability = 1 :=
    succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal
  have hs2 := succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq
  have hlt : ε κ qZ < Game.advantage
      (ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR ⟨∅, Z, []⟩ κ)
      (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol S fuelI ⟨∅, Z, []⟩ κ) := by
    rw [← NNReal.coe_lt_coe, Game.coe_advantage]
    have hdiff := le_abs_self
      (((ucTypedPushGame (dhMultiReal F gen SID) (dummyAdversary 2 _ _) fuelR ⟨∅, Z, []⟩
          κ).succProbability : ℝ) -
        (ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol S fuelI ⟨∅, Z, []⟩
          κ).succProbability)
    rw [hR_eq, hs1, NNReal.coe_one] at hdiff ⊢
    have hs2r : ((ucTypedPushGame (fkeGroupMulti F gen SID).toProtocol S fuelI ⟨∅, Z, []⟩
        κ).succProbability : ℝ) ≤
        ((∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (hI_le.trans (by
        simpa only [toNNReal_tsum_invOrder F.toPrimeOrderGroupFamily (gen κ).eval] using hs2))
    have hεr : (ε κ qZ : ℝ) +
        ((∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < 1 := by
      exact_mod_cast hε
    linarith
  exact hlt.not_ge hle

end Cslib.Crypto.Protocols.UC.TypedPush

end

/-! ### Closed inline non-vacuity and boundary witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.TypedPush
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev demoG := schnorrDecodableGroups
private noncomputable def demoD23 : demoG.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable def demoD47 : demoG.Desc :=
  ⟨47, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable def demoPick (b : Bool) : demoG.Desc := if b then demoD23 else demoD47
private theorem demoPick_pt : ComputableInPolyTime demoPick encBool demoG.encDesc := by
  realize_ppt [demoPick]

/-- Two-descriptor Schnorr subfamily (orders `11` and `23`, `Decoder.bool`) for unconditional
closed witnesses (never paired with asymptotic DDH hardness). -/
private noncomputable def demoPair : DecodablePrimeOrderGroupFamily where
  Desc := Bool
  encDesc := encBool
  order b := demoG.order (demoPick b)
  prime_order b := demoG.prime_order (demoPick b)
  Carrier b := demoG.Carrier (demoPick b)
  addCommGroup b := demoG.addCommGroup (demoPick b)
  module b := demoG.module (demoPick b)
  generator b := demoG.generator (demoPick b)
  card_carrier b := demoG.card_carrier (demoPick b)
  generator_ne_zero b := demoG.generator_ne_zero (demoPick b)
  encode b := demoG.encode (demoPick b)
  encode_injective b := demoG.encode_injective (demoPick b)
  add p := demoG.add (demoPick p.1, p.2)
  add_encode b := demoG.add_encode (demoPick b)
  smul p := demoG.smul (demoPick p.1, p.2)
  smul_encode b := demoG.smul_encode (demoPick b)
  computableInPolyTime_order := demoG.computableInPolyTime_order.comp demoPick_pt
  computableInPolyTime_generator := demoG.computableInPolyTime_generator.comp demoPick_pt
  computableInPolyTime_add :=
    demoG.computableInPolyTime_add.comp ((demoPick_pt.comp (.fst encBool _)).prod (.snd encBool _))
  computableInPolyTime_smul :=
    demoG.computableInPolyTime_smul.comp ((demoPick_pt.comp (.fst encBool _)).prod (.snd encBool _))
  decode b := demoG.decode (demoPick b)
  decode_encode b := demoG.decode_encode (demoPick b)
  encode_eq_of_decode_eq_some h := demoG.encode_eq_of_decode_eq_some h
  computableInPolyTime_isElem :=
    demoG.computableInPolyTime_isElem.comp
      ((demoPick_pt.comp (.fst encBool _)).prod (.snd encBool _))

private noncomputable abbrev demoGen : ℕ → ProbComp demoPair.Desc := fun _ => pure true
private noncomputable abbrev demoPP := keGroupMultiPartyPort demoPair Decoder.bool Decoder.bool
private noncomputable abbrev demoRP := dhMultiRealNetPort demoPair Decoder.bool Decoder.bool

-- Witness 1a: exact external-query counts on all four corruption sets and pre-state tightness
-- refutations.
private example :
    dhMultiSimExtQueries {0, 1} = 1 ∧ dhMultiSimExtQueries {0} = 3 ∧
      dhMultiSimExtQueries {1} = 3 ∧ dhMultiSimExtQueries ∅ = 3 ∧
      ¬ (dhMultiSim demoPair Bool 1 {0, 1}).IsExtQueryBounded 0 ∧
      ¬ (dhMultiSim demoPair Bool 1 {0}).IsExtQueryBounded 2 ∧
      ¬ (dhMultiSim demoPair Bool 1 ∅).IsExtQueryBounded 2 :=
  ⟨by decide, by decide, by decide, by decide,
    mt (dhMultiSim_isExtQueryBounded_iff demoPair ⟨true⟩ Bool 1 {0, 1} 0).mp (by decide),
    mt (dhMultiSim_isExtQueryBounded_iff demoPair ⟨true⟩ Bool 1 {0} 2).mp (by decide),
    mt (dhMultiSim_isExtQueryBounded_iff demoPair ⟨true⟩ Bool 1 ∅ 2).mp (by decide)⟩

-- Witness 1b: reachable 2-query `C = {0}` release sharpness (`12` vs `13`, real `9`).
private example :
    let d0 : demoPair.Desc := true
    let gen : ℕ → ProbComp demoPair.Desc := fun _ => pure d0
    let Zrel := dhMultiCorruptReleaseEnv demoPair Bool false d0
    let D := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR demoPair)
    let SR := ucTypedPushSystem (dhMultiReal demoPair gen Bool) D {0} Zrel 1
    let SI := ucTypedPushSystem (fkeGroupMulti demoPair gen Bool).toProtocol
      (dhMultiSim demoPair Bool) {0} Zrel 1
    (run SI [] 12).eval = PMF.pure none ∧ (run SI [] 13).eval = PMF.pure (some true) ∧
      (run SR [] 9).eval = PMF.pure (some true) ∧
      Game.advantage (exec SR [] 12).eval (exec SI [] 12).eval = 1 := by
  intro d0 gen Zrel D SR SI
  obtain ⟨h12, h13, h9, _⟩ :=
    dhMulti_typedPush_corruptRelease_fuel_sharpness demoPair false d0 1 []
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h12 12 le_rfl
  · exact h13 13 le_rfl
  · exact h9 9 le_rfl
  · rw [Game.advantage_comm]
    convert advantage_typedPushGame_of_eval_run_eq_pure (h12 12 le_rfl) (h9 12 (by omega)) using 2
    all_goals rfl

-- Witness 2: asymmetric 2-query party-probe threshold (`5` vs `9`, equal fuel `8` gives adv `1`)
-- and 7-query `0`-error `ucWithinCalls` impossibility with `dhMultiSim` (`fuelR = 29`, arbitrary
-- `fuelI`).
private example :
    let Zp : Environment 2 (SubSessionInput Bool KeGroupInput) (demoPair.Desc ⊕ List Bool)
        (DhMultiRealQ Bool) (DhMultiRealR demoPair) :=
      repeatPushProbeEnv (.inl (0, ⟨false, .params⟩)) 2
    Game.advantage
        (exec (ucTypedPushSystem (dhMultiReal demoPair demoGen Bool) (dummyAdversary 2 _ _) ∅ Zp 1)
          [] 8).eval
        (exec (ucTypedPushSystem (fkeGroupMulti demoPair demoGen Bool).toProtocol
          (dhMultiSim demoPair Bool) ∅ Zp 1) [] 8).eval = 1 ∧
      ∀ fuelI : ℕ → List Bool → ℕ,
        ¬ Game.IndistinguishableWithin
          (ucTypedPushGame (dhMultiReal demoPair demoGen Bool) (dummyAdversary 2 _ _)
            fun _ _ => 29)
          (ucTypedPushGame (fkeGroupMulti demoPair demoGen Bool).toProtocol
            (dhMultiSim demoPair Bool) fuelI)
          ucWithinCalls (fun _ _ => 0) := by
  intro Zp
  refine ⟨(dhMulti_typedPush_party_fuel_sharpness demoPair demoGen Bool ∅
      (0, ⟨false, .params⟩) 2 1 []).2.2.2.2 8 8 (by decide) (by decide), fun fuelI => ?_⟩
  have hord :
      (∑' d : demoPair.Desc, ((demoGen 1).eval d).toNNReal * (demoPair.order d : ℝ≥0)⁻¹) < 1 := by
    let d0 : demoPair.Desc := true
    have hpt : (demoGen 1).eval = PMF.pure d0 := ProbComp.eval_pure d0
    have hts :
        (∑' d : demoPair.Desc, ((demoGen 1).eval d).toNNReal * (demoPair.order d : ℝ≥0)⁻¹) =
          ((demoGen 1).eval d0).toNNReal * (demoPair.order d0 : ℝ≥0)⁻¹ :=
      tsum_eq_single d0 fun b hb => by
        rw [hpt, PMF.pure_apply_of_ne _ _ hb, ENNReal.toNNReal_zero, zero_mul]
    have h11 : demoPair.order d0 = 11 := rfl
    rw [hts, hpt, PMF.pure_apply_self, ENNReal.toNNReal_one, one_mul, h11]
    exact show (11 : ℝ≥0)⁻¹ < 1 by norm_num
  exact not_dhMulti_typedPush_indistinguishableWithin_ucWithinCalls demoPair demoGen Bool false
    (dhMultiSim demoPair Bool) (fuelI := fuelI) (κ := 1) (qZ := 7) le_rfl (by decide)
    (by simpa only [zero_add] using hord)

-- Witness 3: non-trivial 1-query network environment (`repeatPushProbeEnv (.inr (.inl ())) 1`),
-- unconditional `dhMultiExecCutTarget.Tests` admission, exact corrupted equality (`fuel = 5`),
-- and DDH-free closed `IsPPT encBool` real & ideal output laws.
private example :
    let Z : Environment 2 (SubSessionInput Bool KeGroupInput) (demoPair.Desc ⊕ List Bool)
        (DhMultiRealQ Bool) (DhMultiRealR demoPair) :=
      repeatPushProbeEnv (.inr (.inl ())) 1
    let D := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR demoPair)
    (dhMultiExecCutTarget demoPair Decoder.bool Decoder.bool demoGen demoRP).Tests demoPP demoRP
        (dhMultiSim demoPair Bool) {0, 1} Z ∧
      (exec (ucTypedPushSystem (dhMultiReal demoPair demoGen Bool) D {0, 1} Z 1) [] 5).eval =
        (exec (ucTypedPushSystem (fkeGroupMulti demoPair demoGen Bool).toProtocol
          (dhMultiSim demoPair Bool) {0, 1} Z 1) [] 5).eval ∧
      IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (dhMultiReal demoPair demoGen Bool) D ∅ Z κ) z 5) ∧
      IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (fkeGroupMulti demoPair demoGen Bool).toProtocol
          (compSim (dhMultiSim demoPair Bool) D) {0, 1} Z κ) z 5) := by
  intro Z D
  let iface := WordInterface.exec demoPP demoRP
  let q : (Fin 2 × SubSessionInput Bool KeGroupInput) ⊕ DhMultiRealQ Bool :=
    .inr (.inr (.inl ()))
  have hgen : IsPPTOn encUnary demoPair.encDesc demoGen :=
    (.const true : ComputableInPolyTime ..).isPPTOn
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hZppt : Z.IsPPT demoPP demoRP := by
    have hq := iface.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _) hlim
    exact ((IsOraclePPTOn.iff_encoded.mpr hq).map (.const true)).congr fun _ _ _ _ => by
      simp only [Z, repeatPushProbeEnv, queryAdv, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, map_eq_bind_pure_comp, q]
      rfl
  have hZcost : HasPolyRequestCost demoPP demoRP Z :=
    ⟨fun _ => (iface.request q).length + 1, .const _, fun _ _ =>
      ((OracleComp.IsCostBounded.query (cost := iface.requestCost) (.inr q)).bind
        fun _ => .pure true 0).mono (Nat.add_zero _).le⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun κ z =>
    (repeatPushProbeEnv_isQueryBounded _ 1 κ z).of_le fun op => by cases op <;> simp
  have hAcost := adversaryRequestCostBounded_dummyAdversary 2 demoRP
  exact ⟨⟨hZppt, execCap_fkeGroupMulti_of_cost demoPair Decoder.bool Decoder.bool demoGen hgen
      (isPPT_dhMultiSim demoPair Decoder.bool Decoder.bool) {0, 1} Z hZcost⟩,
    eval_exec_dhMulti_dummy_typedPush_eq_of_nonempty demoPair demoGen Bool (by decide) Z 1 []
      (hZq 1 []) (by decide) (by decide),
    isPPT_real_exec_dhMulti_typedPush_execCut demoPair Decoder.bool Decoder.bool demoGen hgen
      demoRP (Adversary.isPPT_dummyAdversary 2 _) hAcost ∅ hZppt hZcost hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide),
    isPPT_ideal_exec_dhMulti_corrupt_typedPush_execCut demoPair Decoder.bool Decoder.bool demoGen
      hgen demoRP (Adversary.isPPT_dummyAdversary 2 _) hAcost (by decide) hZppt hZcost hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide)⟩

end Witnesses
