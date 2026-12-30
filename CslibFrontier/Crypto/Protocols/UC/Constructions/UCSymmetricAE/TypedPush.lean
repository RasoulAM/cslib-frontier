/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics (`UC.TypedPush`) Realization of UC Symmetric Authenticated Encryption

This module lifts the static-corruption, single-session, fixed-party (`Fin 2`), pull-based
symmetric authenticated encryption UC realization (`aeProtocol E` realizing `faeFixedLen.toProtocol`
via `compSim (aeSim E) A` and `aeSim E`) into the statically typed three-role push embedding
`UC.TypedPush.ucTypedPushSystem` (`#8377`, `#11047`). All definitions and theorems are original
library results built additively on `UCSymmetricAE`, `UCSymmetricAE.Concrete`,
`UCSymmetricAE.ExecCut`, `TypedPush.PullBridge`, `TypedPush.PullBridgeConcrete`, and
`TypedPush.Concrete` (no cited quantitative theorem; motivated by [Canetti2020],
[KatzLindell2020] §5.2.1 Definition 5.4 and Theorem 5.5, and [BonehShoup2023] Theorem 9.2).

## Model and scope

* **Statically typed pull-to-push embedding (not ITM UC):** statements quantify over embedded
  pull-model wrappers (`ucAdvComp`, `ucEnvComp`) inside `ucTypedPushSystem`, retaining the `Fin 2`,
  single-session, static-corruption (`C : Finset (Fin 2)`), fixed-`κ`-bit plaintext, uniform
  strict-PPT word-port model of `UCSymmetricAE` and `UCSymmetricAE.ExecCut`. Native `PushComponent`
  adversaries, native `EnvComponent` environments, adaptive corruptions, key exchange, forward
  secrecy, and [Canetti2020] cumulative-import ITM UC equivalence are out of scope.
* **Explicit fuel and query budgets:** `aeProtocol E` and `faeFixedLen.toProtocol` make zero
  external queries, `aeSimOf E keyBound` / `aeSim E` make at most `2` per activation, and
  `compSim (aeSim E) A` makes at most `2 * tA` when `A` makes at most `tA`. At
  `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`, timeout mass vanishes and distributions match
  pull-model `UC.exec`. Asymptotic `UC.Computational.Close` lifts require explicit per-run query
  bounds on `Z` and per-activation bounds on `A` (strict-PPT eligibility alone supplies none).
* **Hardness assumptions:** completion, sampling budgets, corrupted exact-`0` equality, honest
  `1:1` advantage equality, and fuel sharpness are unconditional. Concrete transfers assume
  `Game.WithinQueries` AE security (which counts external oracle queries only and leaves finite
  control and local runtime unbounded, so fixed-key computational ciphers can be broken by
  unbounded-time key search; the non-trivial regime is information-theoretic bounded-query AE
  ahead of `#5285`); asymptotic lifts assume `SymmetricCipher.RealIdealAE` (or
  `PseudorandomFunction` for `prfEncryptThenMAC`).
* **Exact fuel-timeout sharpness (`ucTypedPushSystem_aeProtocol_fuel_sharpness`):** `aeGetKeyEnv`
  (`bZ = 1`) with `dummyAdversary` (`tA = 1`, `ucPullBridgeFuel 1 1 = 5`) times out with prob `1`
  at `fuel = 4` and finishes with prob `0` at `fuel = 5` on `aeProtocol E`, whereas `aeSim E`
  answers `.getKey` without a network hop and decides `true` in `3` steps (advantage `1` at
  `fuel = 4`, even for `C.Nonempty` where pull-model `UC.exec` advantage is `0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEUCTypedPushWithin`: tester admissibility pairing `AEUCQueryWithin`
  with per-sample external-query and `ucPullBridgeFuel` budgets.
* `Cslib.Crypto.Protocols.UC.aeGetKeyEnv`: single-query `.getKey` environment witnessing exact
  `ucPullBridgeFuel 1 1 = 5` timeout sharpness.

## Main results

* `aeProtocol_isBounded`, `aeSimOf_extQueryBounded`, `aeSim_extQueryBounded`, `aeSimOf_isBounded`,
  `aeSim_isBounded`, `compSim_aeSim_extQueryBounded`: external-query (`Machine.IsExtQueryBounded`)
  and total-call (`Machine.IsBounded`) budgets for `aeProtocol`, `aeSim`, and
  `compSim (aeSim E) A`.
* `eval_run_ucTypedPushSystem_faeFixedLen_compSim_none_eq_zero`,
  `isQueryBounded_run_ucTypedPushSystem_aeProtocol`,
  `isQueryBounded_run_ucTypedPushSystem_faeFixedLen_compSim`: completion and sampling budgets.
* `eval_exec_ucTypedPushSystem_aeProtocol_of_nonempty`,
  `eval_exec_ucTypedPushSystem_aeProtocol_dummy_of_nonempty`: corrupted exact-`0` equality.
* `advantage_ucTypedPushSystem_aeProtocol_eq_realIdealAE`,
  `closeTo_ucTypedPushSystem_aeProtocol_of_advantage_le`,
  `ucTypedPush_ae_indistinguishableWithin_of_queryWithin`,
  `ucTypedPushGame_aeProtocol_indistinguishableWithin_of_queryWithin`: `1:1` advantage equality,
  TV-distance (`CloseTo`), and concrete `Game.IndistinguishableWithin` transfers.
* `close_ucTypedPushSystem_aeProtocol_of_realIdealAE`,
  `close_ucTypedPushSystem_aeProtocol_dummy_of_realIdealAE`,
  `close_ucTypedPushSystem_prfEncryptThenMAC`: asymptotic `UC.Computational.Close` lifts.
* `ucTypedPushSystem_aeProtocol_fuel_sharpness`: advantage-`1` separation at `fuel = 4`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §4.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1,
  Definition 5.4 and Theorem 5.5.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Theorem 9.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Private budget helpers -/

private theorem ucPullBridgeFuel_mono {b₁ b₂ t₁ t₂ : ℕ} (hb : b₁ ≤ b₂) (ht : t₁ ≤ t₂) :
    TypedPush.ucPullBridgeFuel b₁ t₁ ≤ TypedPush.ucPullBridgeFuel b₂ t₂ := by
  dsimp only [TypedPush.ucPullBridgeFuel]
  nlinarith

/-! ### Call and external-query budgets for `aeProtocol`, `aeSim`, and `compSim (aeSim E) A` -/

/-- Total-call budget (`Machine.IsBounded`) for `aeProtocol E` from `keyGen` and `encrypt`
sampling budgets. -/
theorem aeProtocol_isBounded (E : SymmetricCipher) {κ tK tE : ℕ} (C : Finset (Fin 2))
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hE : ∀ k m, (E.encrypt κ k m).IsQueryBounded tE) :
    (aeProtocol E κ C).IsBounded (max tK tE) := by
  refine ⟨((hK.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)), fun q s => ?_⟩
  cases q with
  | inl p =>
    rcases p with ⟨i, inp⟩
    exact OracleComp.IsCostBounded.pure _ (max tK tE)
  | inr nq =>
    refine Machine.isQueryBounded_sample ?_
    dsimp only [RealAEState.netStep]
    cases nq with
    | deliverSend =>
      cases s.pending0 with
      | none => exact OracleComp.IsCostBounded.pure _ (max tK tE)
      | some m =>
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hE s.key m)).mono (le_max_right tK tE)
    | deliverRecv _ => exact OracleComp.IsCostBounded.pure _ (max tK tE)
    | getKey => exact OracleComp.IsCostBounded.pure _ (max tK tE)

/-- `aeSimOf E keyBound` issues at most `2` external queries per activation. -/
theorem aeSimOf_extQueryBounded (E : SymmetricCipher) (keyBound : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) : (aeSimOf E keyBound κ C).IsExtQueryBounded 2 := by
  intro q k
  cases q with
  | inl p =>
    rcases p with ⟨i, inp⟩
    refine (ProbOracleComp.isCostBounded_query_bind
      (cost := fun _ : RoutedNetQ 2 AEInput AEBackQ => 1) fun r => ?_).mono
        (show 0 + 1 ≤ 2 by omega)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  | inr nq =>
    cases nq with
    | deliverSend =>
      refine (ProbOracleComp.isCostBounded_query_bind
        (cost := fun _ : RoutedNetQ 2 AEInput AEBackQ => 1) fun r => ?_).mono
          (show 1 + 1 ≤ 2 by omega)
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure _ 1
      | inr br =>
        cases br with
        | ack => exact OracleComp.IsCostBounded.pure _ 1
        | pendingSend po =>
          cases po with
          | none => exact OracleComp.IsCostBounded.pure _ 1
          | some _ =>
            dsimp only
            split
            · split_ifs
              · refine (ProbOracleComp.IsQueryBounded.sample _).bind_zero_left fun _ => ?_
                exact ProbOracleComp.isCostBounded_query_bind
                  (cost := fun _ : RoutedNetQ 2 AEInput AEBackQ => 1) fun _ =>
                    OracleComp.IsCostBounded.pure _ 0
              · exact OracleComp.IsCostBounded.pure _ 1
            · exact OracleComp.IsCostBounded.pure _ 1
    | deliverRecv c =>
      exact (ProbOracleComp.isCostBounded_query_bind
        (cost := fun _ : RoutedNetQ 2 AEInput AEBackQ => 1) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (show 0 + 1 ≤ 2 by omega)
    | getKey =>
      exact OracleComp.IsCostBounded.pure _ 2

/-- The canonical simulator `aeSim E` issues at most `2` external queries per activation. -/
theorem aeSim_extQueryBounded (E : SymmetricCipher) (κ : ℕ) (C : Finset (Fin 2)) :
    (aeSim E κ C).IsExtQueryBounded 2 :=
  aeSimOf_extQueryBounded E (keyLenBound E) κ C

/-- Total-call budget (`Machine.IsBounded`) for `aeSimOf E keyBound` from `keyGen` and `encrypt`
sampling budgets. -/
theorem aeSimOf_isBounded (E : SymmetricCipher) (keyBound : ℕ → ℕ) {κ tK tE : ℕ}
    (C : Finset (Fin 2)) (hK : (E.keyGen κ).IsQueryBounded tK)
    (hE : ∀ k m, (E.encrypt κ k m).IsQueryBounded tE) :
    (aeSimOf E keyBound κ C).IsBounded (max tK (tE + 2)) := by
  refine ⟨hK.mono (by omega), fun q k => ?_⟩
  cases q with
  | inl p =>
    rcases p with ⟨i, inp⟩
    refine ((OracleComp.IsCostBounded.query _).bind fun r => ?_).mono (show 1 + 0 ≤ _ by omega)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  | inr nq =>
    cases nq with
    | deliverSend =>
      refine ((OracleComp.IsCostBounded.query _).bind fun r => ?_).mono
        (show 1 + (tE + 1) ≤ _ by omega)
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure _ (tE + 1)
      | inr br =>
        cases br with
        | ack => exact OracleComp.IsCostBounded.pure _ (tE + 1)
        | pendingSend po =>
          cases po with
          | none => exact OracleComp.IsCostBounded.pure _ (tE + 1)
          | some _ =>
            dsimp only
            split
            · split_ifs
              · refine (Machine.isQueryBounded_sample (hE k _)).bind fun _ => ?_
                exact (OracleComp.IsCostBounded.query _).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
              · exact OracleComp.IsCostBounded.pure _ (tE + 1)
            · exact OracleComp.IsCostBounded.pure _ (tE + 1)
    | deliverRecv c =>
      exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | getKey =>
      exact OracleComp.IsCostBounded.pure _ (max tK (tE + 2))

/-- Total-call budget (`Machine.IsBounded`) for the canonical simulator `aeSim E`. -/
theorem aeSim_isBounded (E : SymmetricCipher) {κ tK tE : ℕ} (C : Finset (Fin 2))
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hE : ∀ k m, (E.encrypt κ k m).IsQueryBounded tE) :
    (aeSim E κ C).IsBounded (max tK (tE + 2)) :=
  aeSimOf_isBounded E (keyLenBound E) C hK hE

/-- Black-box simulator external-query budget: if each activation of `A κ C` issues at most `tA`
external queries, then each activation of `compSim (aeSim E) A κ C` issues at most `2 * tA`. -/
theorem compSim_aeSim_extQueryBounded (E : SymmetricCipher) {Q R : Type}
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) {κ tA : ℕ} (C : Finset (Fin 2))
    (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (aeSim E) A κ C).IsExtQueryBounded (2 * tA) := by
  simpa only [compSim, Nat.mul_comm] using hA.comp (aeSim_extQueryBounded E κ C)

/-! ### Zero-timeout completion, reachable-run sampling budgets, and corrupted exact equality -/

/-- Zero timeout probability for ideal `ucTypedPushSystem faeFixedLen.toProtocol
(compSim (aeSim E) A) C Z κ` once `fuel` meets `ucPullBridgeFuel bZ (2 * tA)`. -/
theorem eval_run_ucTypedPushSystem_faeFixedLen_compSim_none_eq_zero {Q R : Type}
    (E : SymmetricCipher) (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : TypedPush.ucPullBridgeFuel bZ (2 * tA) ≤ fuel) :
    (TypedPush.run
      (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ) z fuel).eval
      none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero faeFixedLen.toProtocol (compSim (aeSim E) A)
    C Z κ z hZ (compSim_aeSim_extQueryBounded E A C hA) hfuel

/-- Reachable-run sampling budget for real `ucTypedPushSystem (aeProtocol E) A C Z κ`. -/
theorem isQueryBounded_run_ucTypedPushSystem_aeProtocol {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput Q R) {κ tK tE tA tZ : ℕ} {z : List Bool}
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hE : ∀ k m, (E.encrypt κ k m).IsQueryBounded tE)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem (aeProtocol E) A C Z κ) z fuel).IsQueryBounded
      (tA + max tK tE + fuel * max tZ (max tA (max tK tE))) :=
  TypedPush.isQueryBounded_run_ucTypedPushSystem (aeProtocol_isBounded E C hK hE) hA hZ fuel

/-- Reachable-run sampling budget for ideal `ucTypedPushSystem faeFixedLen.toProtocol
(compSim (aeSim E) A) C Z κ`, using `fae_isBounded` (`tP = 0`) and `ucCompSimBound`. -/
theorem isQueryBounded_run_ucTypedPushSystem_faeFixedLen_compSim {Q R : Type}
    (E : SymmetricCipher) (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R) {κ tK tE tA tZ : ℕ}
    {z : List Bool} (hK : (E.keyGen κ).IsQueryBounded tK)
    (hE : ∀ k m, (E.encrypt κ k m).IsQueryBounded tE)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ)
      z fuel).IsQueryBounded
      (ucCompSimBound (max tK (tE + 2)) tA +
        fuel * max tZ (ucCompSimBound (max tK (tE + 2)) tA)) := by
  have hS : (compSim (aeSim E) A κ C).IsBounded (ucCompSimBound (max tK (tE + 2)) tA) :=
    hA.comp (aeSim_isBounded E C hK hE)
  simpa only [Nat.add_zero, Nat.max_zero] using
    TypedPush.isQueryBounded_run_ucTypedPushSystem
      (fae_isBounded (fun κ m => m.length == κ) κ C) hS hZ fuel

/-- Exact `PMF Bool` equality (advantage `0` and TV distance `0`) in `ucTypedPushSystem` whenever
either party is statically corrupted (`C.Nonempty`), with no cryptographic assumption on `E` and no
PPT or reply-cap hypotheses on `A` or `Z`. -/
theorem eval_exec_ucTypedPushSystem_aeProtocol_of_nonempty {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    {C : Finset (Fin 2)} (hC : C.Nonempty) (Z : Environment 2 AEInput AEOutput Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : TypedPush.ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : TypedPush.ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A C Z κ) z fuelR).eval =
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ) z
        fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (aeProtocol E) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ z hZ
      (compSim_aeSim_extQueryBounded E A C hA) hfuelI]
  exact eval_exec_aeProtocol_of_nonempty E A hC Z κ z

/-- Dummy-adversary specialization of `eval_exec_ucTypedPushSystem_aeProtocol_of_nonempty` against
`aeSim E` (`tA = 1`, `tS = 2`). -/
theorem eval_exec_ucTypedPushSystem_aeProtocol_dummy_of_nonempty (E : SymmetricCipher)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : TypedPush.ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : TypedPush.ucPullBridgeFuel bZ 2 ≤ fuelI) :
    (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E)
        (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
        C Z κ) z fuelR).eval =
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C Z κ) z fuelI).eval := by
  have hd : (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) κ
      C).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  rw [TypedPush.eval_exec_ucTypedPushSystem (aeProtocol E) _ C Z κ z hZ hd hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C Z κ z hZ
      (aeSim_extQueryBounded E κ C) hfuelI]
  rw [eval_exec_aeProtocol_of_nonempty E _ hC Z κ z, exec_compSim, absorbAdversary_dummy]

/-! ### Concrete `1:1` advantage equality, TV distance (`CloseTo`), and `IndistinguishableWithin` -/

/-- Loss-free `1:1` honest-case (`C = ∅`) advantage equality lifting
`advantage_uc_ae_eq_realIdealAE` into sampled `ucTypedPushSystem` executions. -/
theorem advantage_ucTypedPushSystem_aeProtocol_eq_realIdealAE {Q R : Type} (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ ∅).IsExtQueryBounded tA)
    (hfuelR : ∀ z ∈ (draw κ).eval.support, TypedPush.ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, TypedPush.ucPullBridgeFuel (bZ z) (2 * tA) ≤ fuelI z) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A ∅ Z κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z κ) z
            (fuelI z)).eval) =
      Game.advantage
        (ProbComp.eval (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ))
        (ProbComp.eval (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ)) := by
  have hR : ((draw κ).eval.bind fun z =>
      (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A ∅ Z κ) z (fuelR z)).eval) =
      Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem (aeProtocol E) A ∅ Z κ z (hZ z hz) hA (hfuelR z hz)
  have hI : ((draw κ).eval.bind fun z =>
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z κ) z
        (fuelI z)).eval) =
      Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z κ z
        (hZ z hz) (compSim_aeSim_extQueryBounded E A ∅ hA) (hfuelI z hz)
  rw [hR, hI]
  exact advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw κ

/-- Concrete total-variation (`CloseTo`) bound on `ucTypedPushSystem` for any static corruption
set `C : Finset (Fin 2)`: exact `0` when `C.Nonempty`, and `ε` when `C = ∅` and the
`ucToAEAdversary` AE advantage is at most `ε`. -/
theorem closeTo_ucTypedPushSystem_aeProtocol_of_advantage_le {Q R : Type} (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : List Bool → ℕ} {ε : ℝ≥0}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ∀ z ∈ (draw κ).eval.support, TypedPush.ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, TypedPush.ucPullBridgeFuel (bZ z) (2 * tA) ≤ fuelI z)
    (hAE : C = ∅ →
      Game.advantage
        (ProbComp.eval (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ))
        (ProbComp.eval (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ)) ≤ ε) :
    CloseTo
      ((draw κ).eval.bind fun z =>
        (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A C Z κ) z (fuelR z)).eval)
      ((draw κ).eval.bind fun z =>
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ) z
          (fuelI z)).eval)
      (if C = ∅ then ε else 0) := by
  by_cases hC : C.Nonempty
  · have hEq : ((draw κ).eval.bind fun z =>
        (TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A C Z κ) z (fuelR z)).eval) =
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ) z
            (fuelI z)).eval) :=
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_ucTypedPushSystem_aeProtocol_of_nonempty E A hC Z κ z (hZ z hz) hA
          (hfuelR z hz) (hfuelI z hz)
    simp only [Finset.ne_empty_iff_nonempty.mpr hC, ↓reduceIte, hEq]
    exact CloseTo.refl _
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCe
    simp only [↓reduceIte]
    rw [Game.closeTo_iff_advantage_le,
      advantage_ucTypedPushSystem_aeProtocol_eq_realIdealAE E ctBound hct A Z draw κ
        hZ hA hfuelR hfuelI]
    exact hAE rfl

/-- Tester admissibility predicate for concrete query-bounded `ucTypedPushSystem` UC AE security:
combines `AEUCQueryWithin` with per-sample external-query bounds meeting `ucPullBridgeFuel` on both
real (`tA κ`) and ideal (`2 * tA κ`) executions. -/
@[expose] def AEUCTypedPushWithin {Q R : Type}
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (tA : ℕ → ℕ) (C : Finset (Fin 2)) (fuelR fuelI : ℕ → List Bool → ℕ)
    (κ q : ℕ) (tester : Environment 2 AEInput AEOutput Q R × Computational.Sampler) : Prop :=
  AEUCQueryWithin A C κ q tester ∧
    ∀ z ∈ (tester.2 κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (tester.1 κ z) bZ ∧
        TypedPush.ucPullBridgeFuel bZ (tA κ) ≤ fuelR κ z ∧
        TypedPush.ucPullBridgeFuel bZ (2 * tA κ) ≤ fuelI κ z

/-- Concrete `1:1` (`q ↦ q`) `Game.IndistinguishableWithin` transfer lifting
`uc_ae_indistinguishableWithin_of_queryWithin` into sampled `ucTypedPushSystem` executions
(`εQ κ q` when `C = ∅`, and unconditional `0` when `C.Nonempty`). -/
theorem ucTypedPush_ae_indistinguishableWithin_of_queryWithin {Q R : Type} {E : SymmetricCipher}
    {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (tA : ℕ → ℕ)
    (C : Finset (Fin 2)) (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (fuelR fuelI : ℕ → List Bool → ℕ) :
    Game.IndistinguishableWithin
      (fun tester κ =>
        (tester.2 κ).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem (aeProtocol E) A C tester.1 κ) z (fuelR κ z)).eval)
      (fun tester κ =>
        (tester.2 κ).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1 κ)
            z (fuelI κ z)).eval)
      (AEUCTypedPushWithin A tA C fuelR fuelI) (fun κ q => if C = ∅ then εQ κ q else 0) := by
  intro κ q tester ⟨hQ, hF⟩
  have hR : ((tester.2 κ).eval.bind fun z =>
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (aeProtocol E) A C tester.1 κ) z (fuelR κ z)).eval) =
      Computational.sampled (exec (aeProtocol E) A C tester.1) tester.2 κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz => by
      obtain ⟨bZ, hZ, hfR, _⟩ := hF z hz
      exact TypedPush.eval_exec_ucTypedPushSystem (aeProtocol E) A C tester.1 κ z hZ (hA κ) hfR
  have hI : ((tester.2 κ).eval.bind fun z =>
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1 κ) z
        (fuelI κ z)).eval) =
      Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1)
        tester.2 κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz => by
      obtain ⟨bZ, hZ, _, hfI⟩ := hF z hz
      exact TypedPush.eval_exec_ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C
        tester.1 κ z hZ (compSim_aeSim_extQueryBounded E A C (hA κ)) hfI
  dsimp only
  rw [hR, hI]
  exact uc_ae_indistinguishableWithin_of_queryWithin hAE A C κ q tester hQ

/-- Deterministic-auxiliary-input `ucTypedPushGame` corollary of
`ucTypedPush_ae_indistinguishableWithin_of_queryWithin`, instantiating `draw := fun _ => pure
test.aux`. -/
theorem ucTypedPushGame_aeProtocol_indistinguishableWithin_of_queryWithin {Q R : Type}
    {E : SymmetricCipher} {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (tA : ℕ → ℕ)
    (C : Finset (Fin 2)) (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (fuelR fuelI : ℕ → List Bool → ℕ) :
    Game.IndistinguishableWithin
      (TypedPush.ucTypedPushGame (aeProtocol E) A fuelR)
      (TypedPush.ucTypedPushGame faeFixedLen.toProtocol (compSim (aeSim E) A) fuelI)
      (fun κ q test =>
        test.corrupted = C ∧
        (C = ∅ → (absorbAdversary ∅ A test.env κ test.aux).IsQueryBounded q) ∧
        ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
          TypedPush.ucPullBridgeFuel bZ (tA κ) ≤ fuelR κ test.aux ∧
          TypedPush.ucPullBridgeFuel bZ (2 * tA κ) ≤ fuelI κ test.aux)
      (fun κ q => if C = ∅ then εQ κ q else 0) := by
  intro κ q test ⟨hcor, hQ, bZ, hZ, hfR, hfI⟩
  let draw : Computational.Sampler := fun _ => pure test.aux
  have hmem : ∀ z ∈ (draw κ).eval.support, z = test.aux := fun z hz => by
    dsimp only [draw] at hz
    supp_cases hz
    rfl
  have hadm : AEUCTypedPushWithin A tA C fuelR fuelI κ q (test.env, draw) :=
    ⟨fun hCe z hz => (hmem z hz) ▸ hQ hCe, fun z hz => (hmem z hz) ▸ ⟨bZ, hZ, hfR, hfI⟩⟩
  have hbound := ucTypedPush_ae_indistinguishableWithin_of_queryWithin hAE A tA C hA fuelR fuelI
    κ q (test.env, draw) hadm
  simpa only [TypedPush.ucTypedPushGame, TypedPush.typedPushGame, hcor, draw, ProbComp.eval_pure,
    PMF.pure_bind] using hbound

/-! ### Asymptotic `UC.Computational.Close` lifts via `typedPush_of_close` and `ExecCut` -/

/-- Lift `witness_aeProtocol_execCut` into `UC.Computational.Close` between embedded
`ucTypedPushSystem` executions via `TypedPush.typedPush_of_close`, conditional on explicit
external-query bounds on `Z` and `A` and `fuel` meeting `ucPullBridgeFuel (bZ κ z) (2 * tA κ)`.
Covers both `C = ∅` and `C.Nonempty` in the fixed-party static-corruption word-port model. -/
theorem close_ucTypedPushSystem_aeProtocol_of_realIdealAE {Q R : Type} (E : SymmetricCipher)
    (control : WordPort Q R) (hAE : E.RealIdealAE)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : (aeExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R)
    (hZ : (aeExecCutSource control).Tests aePartyPort control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, TypedPush.ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E) A C Z κ) z (fuel κ z))
      (fun κ z =>
        TypedPush.exec
          (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ) z
          (fuel κ z)) :=
  TypedPush.typedPush_of_close ((witness_aeProtocol_execCut E control hAE A hA).close C Z hZ)
    hZq hAq (fun κ => compSim_aeSim_extQueryBounded E A C (hAq κ))
    (fun κ z => (ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel

/-- Dummy-adversary `UC.Computational.Close` lift from `witness_aeProtocol_execCut_dummy`,
admitting every uniform strict-PPT environment `Z` via `aeExecCutSource_tests_dummy` under
`ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z`. -/
theorem close_ucTypedPushSystem_aeProtocol_dummy_of_realIdealAE (E : SymmetricCipher)
    (hAE : E.RealIdealAE) (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (hZ : Z.IsPPT aePartyPort aeRealNetPort)
    {bZ : ℕ → List Bool → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, TypedPush.ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (TypedPush.ucTypedPushSystem (aeProtocol E)
        (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
        C Z κ) z (fuel κ z))
      (fun κ z =>
        TypedPush.exec
          (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C Z κ) z (fuel κ z)) :=
  TypedPush.typedPush_of_close
    ((witness_aeProtocol_execCut_dummy E hAE).close C Z (aeExecCutSource_tests_dummy C hZ))
    hZq (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => aeSim_extQueryBounded E κ C)
    (fun κ z => (ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel

/-- End-to-end PRF Encrypt-then-MAC instantiation of
`close_ucTypedPushSystem_aeProtocol_of_realIdealAE` via
`PseudorandomFunction.authenticatedEncryption_prfEncryptThenMAC`. -/
theorem close_ucTypedPushSystem_prfEncryptThenMAC {Q R : Type}
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (control : WordPort Q R)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : (aeExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Q R)
    (hZ : (aeExecCutSource control).Tests aePartyPort control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, TypedPush.ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    Computational.Close
      (fun κ z =>
        TypedPush.exec (TypedPush.ucTypedPushSystem
          (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq)) A C Z κ)
          z (fuel κ z))
      (fun κ z =>
        TypedPush.exec (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol
          (compSim (aeSim (prfEncryptThenMAC family hprf.polyTime hprf.length_eq)) A) C Z κ)
          z (fuel κ z)) :=
  close_ucTypedPushSystem_aeProtocol_of_realIdealAE _ control
    hprf.authenticatedEncryption_prfEncryptThenMAC.realIdealAE A hA C Z hZ hZq hAq hfuel

/-! ### Fuel-timeout sharpness separation witness -/

/-- Single-query environment issuing `.getKey` on the routed network port and deciding `true`. -/
@[expose] def aeGetKeyEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 AEInput AEOutput
        (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
      (.inr (.inr .getKey))
    pure true

private theorem eval_run_of_init_const {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : TypedPush.PortSig} {nSig : Node → TypedPush.PortSig}
    (S : TypedPush.TypedSystem eSig nSig) (aux : List Bool) (fuel : ℕ) {α : Type}
    (μ : PMF α) (f : α → TypedPush.SystemState S) (out : Option Bool)
    (hinit : (TypedPush.initSystem S).eval = μ.map f)
    (hrun : ∀ a, (fun x => x.1.output) <$>
      TypedPush.runFrom S fuel (TypedPush.SchedulerState.initial aux) (f a) = pure out) :
    (TypedPush.run S aux fuel).eval = PMF.pure out := by
  rw [TypedPush.eval_run, hinit, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def]
  rw [← ProbComp.eval_map, hrun a, ProbComp.eval_pure]

private theorem runFrom_aeProtocol_aeGetKeyEnv_four (E : SymmetricCipher)
    (C : Finset (Fin 2)) (κ : ℕ) (sP : RealAEState)
    (st₀ : TypedPush.SystemState
      (TypedPush.ucTypedPushSystem (aeProtocol E)
        (dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
        C aeGetKeyEnv κ))
    (hE : st₀.env = none) (hAdv : st₀.node .adv = .idle PUnit.unit) (hP : st₀.node .proto = sP) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let r : RoutedNetR AEOutput AENetR := .inr (if C.Nonempty then some sP.key else none)
    let W := TypedPush.ucWiring 2 AEInput AEOutput AENetQ AENetR
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let ts4 := TypedPush.SchedulerState.stepNode W .adv
      (TypedPush.SchedulerState.stepNode W .proto
        (TypedPush.SchedulerState.stepNode W .adv
          (TypedPush.SchedulerState.stepEnv W (TypedPush.SchedulerState.initial [])
            (.emit .advQuery (.inr .getKey)))
          (.emit .netQuery (.inr .getKey)))
        (.emit .netReply r))
      (.emit .advReply r)
    TypedPush.runFrom (TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv κ) 4
      (TypedPush.SchedulerState.initial []) st₀ =
      pure (ts4, TypedPush.SystemState.mk (some ⟨.inr (.inr .getKey), fun _ => pure true⟩)
          fun i => TypedPush.PushRole.rec (TypedPush.UCAdvState.idle PUnit.unit) sP i) := by
  intro D r W ts4
  let SR := TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv κ
  have h1 : SR.env.handle (.start []) st₀.env =
      pure (.emit .advQuery (.inr .getKey), some ⟨.inr (.inr .getKey), fun _ => pure true⟩) :=
    hE ▸ rfl
  have h2 : (SR.comp .adv).handle ⟨.advQuery, .inr .getKey⟩ (st₀.node .adv) =
      pure (.emit .netQuery (.inr .getKey), .waiting fun rr => pure (rr, PUnit.unit)) :=
    hAdv ▸ rfl
  have h3 : (SR.comp .proto).handle ⟨.netQuery, .inr .getKey⟩ sP =
      pure (.emit .netReply r, (sP : (SR.comp .proto).State)) := by
    simp only [SR, TypedPush.ucTypedPushSystem, TypedPush.execSystem, TypedPush.ucProtoComp,
      aeProtocol, UC.corruptRouter_handle_inr_inr, RealAEState.netStep, r]
    rfl
  have h4 : (SR.comp .adv).handle ⟨.netReply, r⟩ (.waiting fun rr => pure (rr, PUnit.unit)) =
      pure (.emit .advReply r, .idle PUnit.unit) := rfl
  rw [TypedPush.runFrom_succ_env_of_pure SR 3 rfl rfl h1,
    TypedPush.runFrom_succ_node_of_pure SR 2 rfl rfl
      (by simp [TypedPush.SchedulerState.initial]) (by exact h2),
    TypedPush.runFrom_succ_node SR 1 rfl rfl (by simp [TypedPush.SchedulerState.initial])]
  simp only [TypedPush.SystemState.updateNode, Function.update, reduceCtorEq, ↓reduceDIte, hP, h3]
  change TypedPush.runFrom SR 1
    (TypedPush.SchedulerState.stepNode SR.wiring .proto
      (TypedPush.SchedulerState.stepNode SR.wiring .adv
        (TypedPush.SchedulerState.stepEnv SR.wiring (TypedPush.SchedulerState.initial [])
          (.emit .advQuery (.inr .getKey)))
        (.emit .netQuery (.inr .getKey)))
      (.emit .netReply r))
    (TypedPush.SystemState.mk (some ⟨.inr (.inr .getKey), fun _ => pure true⟩)
      (Function.update
        (Function.update st₀.node .adv (.waiting fun rr => pure (rr, PUnit.unit)))
        .proto sP)) = _
  rw [TypedPush.runFrom_succ_node SR 0 rfl rfl (by simp [TypedPush.SchedulerState.initial])]
  simp only [Function.update, reduceCtorEq, ↓reduceDIte, h4, pure_bind, TypedPush.runFrom_zero]
  exact congrArg pure (Prod.ext rfl (congrArg (TypedPush.SystemState.mk _)
    (funext fun | .adv => rfl | .proto => rfl)))

/-- **Exact fuel-timeout sharpness in `ucTypedPushSystem`:** on `aeGetKeyEnv` (`bZ = 1`) paired
with `dummyAdversary` (`tA = 1`, so `ucPullBridgeFuel 1 1 = 5`):
1. at `fuel = 4`, the real run times out with probability `1` (hence `exec` returns `false`),
2. at `fuel = 5`, the real run completes with timeout probability `0` and returns `true`,
3. the ideal run with `aeSim E` answers `.getKey` with zero network hops and returns `true`
   already at `fuel = 3` (hence at `fuel = 4`),
4. thus at `fuel = 4`, real and ideal are separated with maximum distinguishing advantage `1`, even
   when `C.Nonempty` (where pull-model `UC.exec` advantage is identically `0`). -/
theorem ucTypedPushSystem_aeProtocol_fuel_sharpness (E : SymmetricCipher)
    (C : Finset (Fin 2)) (κ : ℕ) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let SR := TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv κ
    let SI := TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C aeGetKeyEnv κ
    ProbOracleComp.IsQueryBounded (aeGetKeyEnv κ []) 1 ∧
      TypedPush.ucPullBridgeFuel 1 1 = 5 ∧
      (TypedPush.run SR [] 4).eval none = 1 ∧
      (TypedPush.run SR [] 5).eval none = 0 ∧
      (TypedPush.exec SR [] 5).eval = PMF.pure true ∧
      (TypedPush.exec SI [] 3).eval = PMF.pure true ∧
      Game.advantage (TypedPush.exec SR [] 4).eval (TypedPush.exec SI [] 4).eval = 1 := by
  intro D SR SI
  have hinitR : (TypedPush.initSystem SR).eval = (E.keyGen κ).eval.map fun k =>
      TypedPush.SystemState.mk none fun i =>
        TypedPush.PushRole.rec (TypedPush.UCAdvState.idle PUnit.unit) ({ key := k } : RealAEState)
          i := by
    rw [TypedPush.eval_init_ucTypedPushSystem]
    simp only [aeProtocol, D, dummyAdversary, Machine.id, pmf_norm, PMF.pure_bind]
    rfl
  have hinitI : (TypedPush.initSystem SI).eval = (E.keyGen κ).eval.map fun k =>
      TypedPush.SystemState.mk none fun i =>
        TypedPush.PushRole.rec (TypedPush.UCAdvState.idle k)
          ({ secParam := κ, anyCorrupt := decide C.Nonempty } : AEState) i := by
    rw [TypedPush.eval_init_ucTypedPushSystem]
    simp only [faeFixedLen, fae, IdealFunctionality.toProtocol, aeSim, aeSimOf, pmf_norm]
    rfl
  have hreal4 : (TypedPush.run SR [] 4).eval = PMF.pure none :=
    eval_run_of_init_const SR [] 4 _ _ none hinitR fun k => by
      dsimp only [SR, D]
      rw [runFrom_aeProtocol_aeGetKeyEnv_four E C κ { key := k } _ rfl rfl rfl, map_pure]
      rfl
  have hreal5 : (TypedPush.run SR [] 5).eval = PMF.pure (some true) :=
    eval_run_of_init_const SR [] 5 _ _ (some true) hinitR fun k => by
      dsimp only [SR, D]
      have he : SR.env.handle (.deliver ⟨.advReply, .inr (if C.Nonempty then some k else none)⟩)
          (some ⟨.inr (.inr .getKey), fun _ => pure true⟩) = pure (.decide true, none) := rfl
      rw [show (5 : ℕ) = 4 + 1 from rfl, TypedPush.runFrom_add,
        runFrom_aeProtocol_aeGetKeyEnv_four E C κ { key := k } _ rfl rfl rfl,
        pure_bind, TypedPush.runFrom_succ_env_of_pure SR 0 rfl rfl he,
        TypedPush.runFrom_zero, map_pure]
      rfl
  have hideal : ∀ {m : ℕ}, 3 ≤ m → (TypedPush.run SI [] m).eval = PMF.pure (some true) := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    exact eval_run_of_init_const SI [] (m' + 3) _ _ (some true) hinitI fun k => by
      let r := if C.Nonempty && k.length ≤ keyLenBound E κ then some k else none
      have h1 : SI.env.handle (.start []) none =
          pure (.emit .advQuery (.inr .getKey), some ⟨.inr (.inr .getKey), fun _ => pure true⟩) :=
        rfl
      have h2 : (SI.comp .adv).handle ⟨.advQuery, .inr .getKey⟩ (.idle k) =
          pure (.emit .advReply (.inr r), .idle k) := rfl
      have h3 : SI.env.handle (.deliver ⟨.advReply, .inr r⟩)
          (some ⟨.inr (.inr .getKey), fun _ => pure true⟩) = pure (.decide true, none) := rfl
      rw [TypedPush.runFrom_succ_env_of_pure SI (m' + 2) rfl rfl h1,
        TypedPush.runFrom_succ_node_of_pure SI (m' + 1) rfl rfl
          (by simp [TypedPush.SchedulerState.initial]) h2,
        TypedPush.runFrom_succ_env_of_pure SI m' rfl rfl h3,
        TypedPush.runFrom_of_output_isSome SI m' (by simp), map_pure]
      rfl
  have hQ : ProbOracleComp.IsQueryBounded (aeGetKeyEnv κ []) 1 :=
    (ProbOracleComp.isCostBounded_query_bind
      (cost := fun _ : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AENetQ => 1)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (show 0 + 1 ≤ 1 by omega)
  refine ⟨hQ, rfl, by simp [hreal4], by simp [hreal5],
    (TypedPush.eval_exec SR [] 5).trans
      ((congrArg (PMF.map _) hreal5).trans (PMF.pure_map _ _)),
    (TypedPush.eval_exec SI [] 3).trans
      ((congrArg (PMF.map _) (hideal le_rfl)).trans (PMF.pure_map _ _)), ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hreal4, hideal (by omega),
    PMF.pure_map, PMF.pure_map, Game.advantage]
  simp [Game.succProbability]

/-! ### Closed non-vacuous inline witnesses -/

private noncomputable def demoOTPCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt _ k m := pure (List.zipWith xor k m)
  decrypt n k ct := if ct.length == n then some (List.zipWith xor k ct) else none
  ctSpace n ct := ct.length == n
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun n k hk m hm ct hct => by
    supp_cases hk [BitString.eval_sampleList]
    supp_cases hct
    have hklen := BitString.length_of_mem_support_uniformList hk
    simp only [List.length_zipWith, hklen, hm, min_self, beq_self_eq_true, ↓reduceIte]
    exact congrArg some (BitString.zipWith_xor_self_left k m (hklen.trans hm.symm))
  decrypt_eq_none_of_ctSpace_eq_false _ _ _ h := by simp [h]

/-- Non-vacuous witness: `demoOTPCipher` satisfies exact zero-timeout completion, a concrete
reachable-run sampling budget, and exact corrupted equality (`C = {0}`) at
`fuelR = ucPullBridgeFuel 1 1 = 5` and `fuelI = ucPullBridgeFuel 1 2 = 7`. -/
private example :
    let E := demoOTPCipher
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let C : Finset (Fin 2) := {0}
    let SR := TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv 1
    let SI := TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C aeGetKeyEnv 1
    (TypedPush.run SR [] 5).eval none = 0 ∧
      (TypedPush.run SR [] 5).IsQueryBounded (1 + 1 + 5 * max 1 (max 1 1)) ∧
      (TypedPush.exec SR [] 5).eval = (TypedPush.exec SI [] 7).eval := by
  intro E D C SR SI
  have hK : (E.keyGen 1).IsQueryBounded 1 := by
    change (BitString.sampleList 1).IsQueryBounded 1
    exact (BitString.isCostBounded_sampleList (fun _ => 1) 1).mono (by omega)
  have hE : ∀ k m, (E.encrypt 1 k m).IsQueryBounded 0 :=
    fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hD : (D 1 C).IsBounded 1 := Machine.isBounded_id _
  have hDext : (D 1 C).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  have hZ : OracleComp.IsQueryBounded (aeGetKeyEnv 1 []) 1 :=
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hZext : ProbOracleComp.IsQueryBounded (aeGetKeyEnv 1 []) 1 :=
    hZ.of_le fun q => by cases q <;> simp
  exact ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero (aeProtocol E) D C aeGetKeyEnv 1 []
      hZext hDext (by simp [TypedPush.ucPullBridgeFuel]),
    by simpa only [Nat.max_self, Nat.max_zero] using
      isQueryBounded_run_ucTypedPushSystem_aeProtocol E D C aeGetKeyEnv hK hE hD hZ 5,
    eval_exec_ucTypedPushSystem_aeProtocol_dummy_of_nonempty E (Finset.singleton_nonempty 0)
      aeGetKeyEnv 1 [] hZext (by simp [TypedPush.ucPullBridgeFuel])
      (by simp [TypedPush.ucPullBridgeFuel])⟩

/-- Non-vacuous witness: exact fuel-timeout sharpness on `demoOTPCipher` at `C = {0}`, `κ = 1`,
showing timeout probability `1` and real-vs-ideal advantage `1` at `fuel = 4`. -/
private example :
    let E := demoOTPCipher
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let C : Finset (Fin 2) := {0}
    let SR := TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv 1
    let SI := TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (aeSim E) C aeGetKeyEnv 1
    (TypedPush.run SR [] 4).eval none = 1 ∧
      (TypedPush.run SR [] 5).eval none = 0 ∧
      Game.advantage (TypedPush.exec SR [] 4).eval (TypedPush.exec SI [] 4).eval = 1 := by
  intro E D C SR SI
  obtain ⟨_, _, h4, h5, _, _, hadv⟩ := ucTypedPushSystem_aeProtocol_fuel_sharpness E C 1
  exact ⟨h4, h5, hadv⟩

/-- Non-vacuous witness: `AEUCTypedPushWithin` and
`ucTypedPush_ae_indistinguishableWithin_of_queryWithin` apply concretely to `demoOTPCipher` on
`aeGetKeyEnv` at `C = {0}` with error `0`. -/
private example :
    let E := demoOTPCipher
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let C : Finset (Fin 2) := {0}
    let fuelR : ℕ → List Bool → ℕ := fun _ _ => TypedPush.ucPullBridgeFuel 1 1
    let fuelI : ℕ → List Bool → ℕ := fun _ _ => TypedPush.ucPullBridgeFuel 1 2
    let draw : Computational.Sampler := fun _ => pure []
    Game.advantage
      ((draw 1).eval.bind fun z =>
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (aeProtocol E) D C aeGetKeyEnv 1) z (fuelR 1 z)).eval)
      ((draw 1).eval.bind fun z =>
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) D) C
            aeGetKeyEnv 1) z (fuelI 1 z)).eval) ≤ 0 := by
  intro E D C fuelR fuelI draw
  have hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) (fun _ _ => 1) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  have hDext : ∀ κ, (D κ C).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  have hZext : ProbOracleComp.IsQueryBounded (aeGetKeyEnv 1 []) 1 :=
    (ProbOracleComp.isCostBounded_query_bind
      (cost := fun _ : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AENetQ => 1)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (show 0 + 1 ≤ 1 by omega)
  have hCne : C ≠ ∅ := (Finset.singleton_nonempty 0).ne_empty
  have hadm : AEUCTypedPushWithin D (fun _ => 1) C fuelR fuelI 1 0 (aeGetKeyEnv, draw) :=
    ⟨fun h => absurd h hCne, fun z hz => by
      dsimp only [draw] at hz
      supp_cases hz
      exact ⟨1, hZext, le_rfl, le_rfl⟩⟩
  simpa only [hCne, ↓reduceIte] using
    ucTypedPush_ae_indistinguishableWithin_of_queryWithin hAE D (fun _ => 1) C hDext fuelR fuelI
      1 0 (aeGetKeyEnv, draw) hadm

/-- Two-query honest-case (`C = ∅`) forgery environment reading `κ` and auxiliary input `z`:
delivers `z` (when `z.length = κ`, otherwise `0^κ`) as an unregistered ciphertext to receiver `1`,
polls receiver `1`, and accepts iff receiver `1` outputs a plaintext. -/
private def aeForgeEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun κ z => do
    let c := if z.length == κ then z else List.replicate κ false
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 AEInput AEOutput
        (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
      (.inr (.inr (.deliverRecv c)))
    let r ← ProbOracleComp.query
      (spec := execSpec 2 AEInput AEOutput
        (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
      (.inl (1, .poll))
    pure (match r with | some (.received (some _)) => true | _ => false)

private theorem isQueryBounded_aeForgeEnv (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (aeForgeEnv κ z) 2 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem eval_exec_demoOTPCipher_real_aeForgeEnv (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    (exec (aeProtocol demoOTPCipher) D ∅ aeForgeEnv κ z).eval = PMF.pure true := by
  intro D
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  supp_cases hs [corruptRouter, aeProtocol, demoOTPCipher] with ⟨k, hk, rfl⟩
  supp_cases hk [BitString.eval_sampleList]
  have hklen := BitString.length_of_mem_support_uniformList hk
  let c := if z.length == κ then z else List.replicate κ false
  have hclen : c.length = κ := by
    dsimp only [c]
    split_ifs with h
    · exact eq_of_beq h
    · exact List.length_replicate
  let M := corruptRouter ∅ (aeProtocol demoOTPCipher κ ∅)
  let s0 : M.State := ({ key := k } : RealAEState)
  let s1 : M.State := ({ key := k, ready1 := some c } : RealAEState)
  have h1 : (M.handle (.inr (.inr (.deliverRecv c)))).run s0 = pure (.inr none, s1) := by
    simp only [M, s0, s1, aeProtocol, RealAEState.netStep, corruptRouter_handle_inr_inr,
      StateT.run, ProbOracleComp.sample_pure]
    rfl
  have h2 : (M.handle (.inl (1, .poll))).run s1 =
      pure (some (.received (some (List.zipWith xor k c))), s0) := by
    simp only [M, s0, s1, aeProtocol, RealAEState.partyStep, corruptRouter_handle_inl_of_notMem,
      Finset.notMem_empty, not_false_eq_true, SymmetricCipher.decryptChecked, demoOTPCipher,
      StateT.run, Fin.one_eq_zero_iff, ↓reduceIte, hclen, hklen, beq_self_eq_true,
      Option.filter_some, List.length_zipWith, min_self]
    rfl
  change Prod.fst <$> Machine.closeEval
    (M.runFrom
      (ProbOracleComp.query (.inr (.inr (.deliverRecv c))) >>= fun _ =>
        ProbOracleComp.query (.inl (1, .poll)) >>= fun r =>
          pure (match r with | some (.received (some _)) => true | _ => false))
      s0) = PMF.pure true
  rw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind, Machine.runFrom_pure]
  rw [Machine.closeEval_pure]
  exact PMF.pure_map Prod.fst (true, s0)

private theorem eval_exec_demoOTPCipher_ideal_aeForgeEnv (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    (exec faeFixedLen.toProtocol (compSim (aeSim demoOTPCipher) D) ∅ aeForgeEnv κ z).eval =
      PMF.pure false := by
  intro D
  rw [exec_compSim, absorbAdversary_dummy, eval_exec_eq_bind_closeProgram]
  refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun sP hsP => ?_).trans (PMF.bind_const _ _)
  supp_cases hsP [faeFixedLen, fae, IdealFunctionality.toProtocol]
  let c := if z.length == κ then z else List.replicate κ false
  let M := execMachine faeFixedLen.toProtocol (aeSim demoOTPCipher) κ ∅
  let s0 : M.State := (k, ({ secParam := κ, anyCorrupt := false } : AEState))
  let s1 : M.State :=
    (k, ({ secParam := κ, anyCorrupt := false, ready1 := some (.tableRef c) } : AEState))
  have h1 : (M.handle (.inr (.inr (.deliverRecv c)))).run s0 = pure (.inr none, s1) := by
    simp only [M, s0, s1, execMachine, aeSim, aeSimOf, faeFixedLen, fae,
      IdealFunctionality.toProtocol, AEState.backdoor, Machine.comp, Machine.liftRight,
      liftAdversary, StateT.run, ProbOracleComp.sample_pure]
    rfl
  have h2 : (M.handle (.inl (1, .poll))).run s1 = pure (some (.received none), s0) := by
    simp only [M, s0, s1, execMachine, faeFixedLen, fae, IdealFunctionality.toProtocol,
      AEState.input, AEReady1.resolve, Machine.comp, Machine.liftRight,
      liftAdversary, StateT.run, ProbOracleComp.sample_pure]
    rfl
  change (Prod.fst <$> Machine.closeProgram
    (M.runFrom
      (ProbOracleComp.query (.inr (.inr (.deliverRecv c))) >>= fun _ =>
        ProbOracleComp.query (.inl (1, .poll)) >>= fun r =>
          pure (match r with | some (.received (some _)) => true | _ => false))
      s0)).eval = PMF.pure false
  rw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind, Machine.runFrom_pure]
  simp only [Machine.closeProgram_pure, map_pure, ProbComp.eval_pure]

/-- Non-vacuous honest-case (`C = ∅`, `q = 2 ≥ 1`) witness: `aeForgeEnv` reading `κ = 1` and
`z = [true]` satisfies `AEUCTypedPushWithin` at `C = ∅, q = 2`, separates real and ideal
`demoOTPCipher` executions in `ucTypedPushSystem` with advantage `1`, and refutes every bound
`εQ 1 2 < 1` passed to `ucTypedPush_ae_indistinguishableWithin_of_queryWithin`. -/
private example :
    let E := demoOTPCipher
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let fuelR : ℕ → List Bool → ℕ := fun _ _ => TypedPush.ucPullBridgeFuel 2 1
    let fuelI : ℕ → List Bool → ℕ := fun _ _ => TypedPush.ucPullBridgeFuel 2 2
    let draw : Computational.Sampler := fun κ => pure (List.replicate κ true)
    AEUCTypedPushWithin D (fun _ => 1) ∅ fuelR fuelI 1 2 (aeForgeEnv, draw) ∧
      Game.advantage
        ((draw 1).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem (aeProtocol E) D ∅ aeForgeEnv 1) z (fuelR 1 z)).eval)
        ((draw 1).eval.bind fun z =>
          (TypedPush.exec
            (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) D) ∅
              aeForgeEnv 1) z (fuelI 1 z)).eval) = 1 ∧
      ∀ εQ : ℕ → ℕ → ℝ≥0,
        Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
          (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
          (Game.WithinQueries (α := Bool)) εQ →
        1 ≤ εQ 1 2 := by
  intro E D fuelR fuelI draw
  have hDext : ∀ κ, (D κ ∅).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  have hZext : ∀ z, ProbOracleComp.IsQueryBounded (aeForgeEnv 1 z) 2 := fun z =>
    (isQueryBounded_aeForgeEnv 1 z).of_le fun q => by cases q <;> simp
  have hadm : AEUCTypedPushWithin D (fun _ => 1) ∅ fuelR fuelI 1 2 (aeForgeEnv, draw) :=
    ⟨fun _ z _ => by
      dsimp only [D]
      simpa only [absorbAdversary_dummy] using hZext z,
      fun z _ => ⟨2, hZext z, le_rfl, le_rfl⟩⟩
  have hR : ((draw 1).eval.bind fun z =>
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (aeProtocol E) D ∅ aeForgeEnv 1) z (fuelR 1 z)).eval) =
      PMF.pure true := by
    refine (PMF.bind_congr_on_support _ _ _ fun z _ => ?_).trans (PMF.bind_const _ _)
    exact (TypedPush.eval_exec_ucTypedPushSystem (aeProtocol E) D ∅ aeForgeEnv 1 z (hZext z)
      (hDext 1) (fuel := fuelR 1 z) (by simp [fuelR, TypedPush.ucPullBridgeFuel])).trans
      (eval_exec_demoOTPCipher_real_aeForgeEnv 1 z)
  have hI : ((draw 1).eval.bind fun z =>
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) D) ∅
          aeForgeEnv 1) z (fuelI 1 z)).eval) = PMF.pure false := by
    refine (PMF.bind_congr_on_support _ _ _ fun z _ => ?_).trans (PMF.bind_const _ _)
    exact (TypedPush.eval_exec_ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) D) ∅
      aeForgeEnv 1 z (hZext z) (compSim_aeSim_extQueryBounded E D ∅ (hDext 1))
      (fuel := fuelI 1 z) (by simp [fuelI, TypedPush.ucPullBridgeFuel])).trans
      (eval_exec_demoOTPCipher_ideal_aeForgeEnv 1 z)
  have hadv : Game.advantage
      ((draw 1).eval.bind fun z =>
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (aeProtocol E) D ∅ aeForgeEnv 1) z (fuelR 1 z)).eval)
      ((draw 1).eval.bind fun z =>
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem faeFixedLen.toProtocol (compSim (aeSim E) D) ∅
            aeForgeEnv 1) z (fuelI 1 z)).eval) = 1 := by
    rw [hR, hI, Game.advantage]; simp [Game.succProbability]
  exact ⟨hadm, hadv, fun εQ hAE => by
    simpa only [↓reduceIte, hadv] using
      ucTypedPush_ae_indistinguishableWithin_of_queryWithin hAE D (fun _ => 1) ∅ hDext
        fuelR fuelI 1 2 (aeForgeEnv, draw) hadm⟩

end Cslib.Crypto.Protocols.UC
