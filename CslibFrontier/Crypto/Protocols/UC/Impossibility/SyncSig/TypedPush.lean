/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.SyncSig
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC `fsyncSig` Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative forgery and MITM trade-offs against `fsyncSig` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.SyncSig` into the statically typed
three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

In `Cslib.Crypto.Protocols.UC.SyncSig.TypedPush`:

* `eval_run_honestSyncSigEnv_real_typedPush`: exact completion law for `honestSyncSigEnv` in
  `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel (2 * (sched kappa).length + 1) 1`.
* `eval_run_forgeSyncSigEnv_real_typedPush`: exact real completion law for `forgeSyncSigEnv` at
  any `C` with `recv notin C` and fuel `ucPullBridgeFuel (2 * (sched kappa).length + 1) 1`.
* `eval_run_mitmSyncSigEnv_real_typedPush`: exact real completion law for `mitmSyncSigEnv` at any
  `C` with `recv notin C` and fuel `ucPullBridgeFuel (n + 2 * (sched kappa).length) 1`.
* `eval_run_forgeSyncSigEnv_ideal_typedPush_eq`, `eval_run_mitmSyncSigEnv_ideal_typedPush_eq`:
  exact ideal `PMF.pure (some false)` completion laws against `fsyncSig` at sufficient simulator
  fuel (where `run` distinguishes timeout `none` from `some false`).
* `not_plainSyncSig_typedPush_indistinguishableWithin_of_lt`,
  `not_plainSyncSig_mitm_typedPush_indistinguishableWithin_of_lt`: concrete `ucTypedPushGame`
  refutations for arbitrary unbounded simulators `Sim` and arbitrary ideal fuel schedules `fuelI`,
  using unconditional `false`-output transfer
  (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`).
* `not_plainSyncSig_typedPush_negligible`: asymptotic per-`(C, Z)` impossibility against
  `fsyncSig` in `ucTypedPushGame`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption, call-bounded statistical model of
`Impossibility.SyncSig`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  Section 4 (pp. 661-663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.SyncSig.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.SyncSig
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {n : ℕ} {M S Msg : Type} [DecidableEq M]

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestSyncSigEnv` in `ucTypedPushSystem` at `C = empty` and
sufficient fuel `ucPullBridgeFuel (2 * (sched kappa).length + 1) 1 <= fuelR`. -/
public theorem eval_run_honestSyncSigEnv_real_typedPush (P : PlainSyncSigProtocol n M S Msg)
    (recv : Fin n) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (sched κ).length + 1) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (honestSyncSigEnv n M Msg recv sched m) κ) z fuelR).eval =
      (P.acceptGame κ recv (sched κ) (m κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_honestSyncSigEnv n M Msg recv sched m κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestSyncSigEnv]

/-- Exact real completion law for `forgeSyncSigEnv` in `ucTypedPushSystem` at any `C` with
`recv notin C` and fuel `ucPullBridgeFuel (2 * (sched kappa).length + 1) 1 <= fuelR`. -/
public theorem eval_run_forgeSyncSigEnv_real_typedPush (P : PlainSyncSigProtocol n M S Msg)
    (C : Finset (Fin n)) {recv : Fin n} (hR : recv ∉ C)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (sched κ).length + 1) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) C
        (forgeSyncSigEnv P recv sched m) κ) z fuelR).eval =
      (P.acceptGame κ recv (sched κ) (m κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) C _ κ z
      (isExtQueryBounded_forgeSyncSigEnv P recv sched m κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeSyncSigEnv P C hR]

/-- Exact real completion law for `mitmSyncSigEnv` in `ucTypedPushSystem` at any `C` with
`recv notin C` and fuel `ucPullBridgeFuel (n + 2 * (sched kappa).length) 1 <= fuelR`. -/
public theorem eval_run_mitmSyncSigEnv_real_typedPush (P : PlainSyncSigProtocol n M S Msg)
    (C : Finset (Fin n)) (sender : Fin n) {recv : Fin n} (hR : recv ∉ C)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (n + 2 * (sched κ).length) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ) z fuelR).eval =
      (P.acceptGame κ recv (sched κ) (m₁ κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) C _ κ z
      (isExtQueryBounded_mitmSyncSigEnv P sender recv sched m₀ m₁ κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_mitmSyncSigEnv P C sender hR]

/-- Exact ideal completion law for `forgeSyncSigEnv` against `fsyncSig` whenever `sender notin C`
with a `tS`-external-query-bounded simulator `Sim` (required here because `run` distinguishes
timeout `none` from `some false`). -/
public theorem eval_run_forgeSyncSigEnv_ideal_typedPush_eq (sender : Fin n) (rounds : ℕ)
    (P : PlainSyncSigProtocol n M S Msg) {recv : Fin n} (hneq : recv ≠ sender)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C)
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hSim : (Sim κ C).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel (2 * (sched κ).length + 1) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fsyncSig n sender rounds M).toProtocol Sim C
        (forgeSyncSigEnv P recv sched m) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem (fsyncSig n sender rounds M).toProtocol Sim C _ κ z
      (isExtQueryBounded_forgeSyncSigEnv P recv sched m κ z) hSim hfuelI,
    eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false sender rounds P hneq sched m Sim hS,
    PMF.pure_map]

/-- Exact ideal completion law for `mitmSyncSigEnv` against `fsyncSig` whenever `sender notin C`
with a `tS`-external-query-bounded simulator `Sim` whenever `m0 kappa != m1 kappa`. -/
public theorem eval_run_mitmSyncSigEnv_ideal_typedPush_eq (sender : Fin n) (rounds : ℕ)
    (P : PlainSyncSigProtocol n M S Msg) {recv : Fin n} (hneq : recv ≠ sender)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {C : Finset (Fin n)} (hS : sender ∉ C)
    (κ : ℕ) (z : List Bool) (hm : m₀ κ ≠ m₁ κ) {tS fuelI : ℕ}
    (hSim : (Sim κ C).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel (n + 2 * (sched κ).length) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fsyncSig n sender rounds M).toProtocol Sim C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem (fsyncSig n sender rounds M).toProtocol Sim C _ κ z
      (isExtQueryBounded_mitmSyncSigEnv P sender recv sched m₀ m₁ κ z) hSim hfuelI,
    eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false sender rounds P hneq sched m₀ m₁ Sim hS
      κ z hm,
    PMF.pure_map]

/-! ### 2. Concrete and asymptotic `ucTypedPushGame` refutations -/

private theorem advantage_ucTypedPushGame_eq_of_real_ideal
    (P : PlainSyncSigProtocol n M S Msg) (sender : Fin n) (rounds : ℕ)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) {tZ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) tZ)
    (hfR : ucPullBridgeFuel tZ 1 ≤ fuelR κ z)
    (hid : (exec (fsyncSig n sender rounds M).toProtocol Sim C Z κ z).eval = PMF.pure false)
    {recv : Fin n} {sched : List (SyncSigSchedStep n M)} {m : M}
    (hreal : (exec P.toProtocol (dummyAdversary n _ _) C Z κ z).eval =
      P.acceptGame κ recv sched m) :
    Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
        (ucTypedPushGame (fsyncSig n sender rounds M).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) =
      P.acceptProb κ recv sched m := by
  have hidPush : ucTypedPushGame (fsyncSig n sender rounds M).toProtocol Sim fuelI
      ⟨C, Z, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
      (fsyncSig n sender rounds M).toProtocol Sim C Z κ z hid (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨C, Z, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      hZ (Machine.isExtQueryBounded_id _) hfR,
    hidPush, Game.advantage_pure_false, ucGame, hreal, PlainSyncSigProtocol.acceptProb]

/-- Concrete `ucTypedPushGame` statistical refutation via peer impersonation: on any test class
`Within` admitting `(C, forgeSyncSigEnv P recv sched m, z)` (with `sender notin C`, `recv notin C`)
at sufficient real fuel, no simulator `Sim` (even unbounded) and no ideal fuel schedule `fuelI`
achieves error `eps kappa r < P.acceptProb kappa recv (sched kappa) (m kappa)`. -/
public theorem not_plainSyncSig_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {C : Finset (Fin n)} (hS : sender ∉ C) (hR : recv ∉ C)
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨C, forgeSyncSigEnv P recv sched m, z⟩)
    (hfR : ucPullBridgeFuel (2 * (sched κ).length + 1) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ recv (sched κ) (m κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fsyncSig n sender rounds M).toProtocol Sim fuelI) Within ε :=
  fun hInd => by
  have hbd := hInd κ r _ hW
  rw [advantage_ucTypedPushGame_eq_of_real_ideal P sender rounds Sim C _ fuelR fuelI κ z
      (isExtQueryBounded_forgeSyncSigEnv P recv sched m κ z) hfR
      (eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false sender rounds P hneq sched m Sim hS
        κ z)
      (eval_exec_real_forgeSyncSigEnv P C hR sched m κ z)] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` statistical refutation via active MITM substitution: even when
honest `sender` signs `m0 kappa != m1 kappa` in round `0` and all peers `i notin {sender, recv}`
submit round `0`, no simulator `Sim` (even unbounded) and no ideal fuel schedule `fuelI` achieves
error `eps kappa r < P.acceptProb kappa recv (sched kappa) (m1 kappa)`. -/
public theorem not_plainSyncSig_mitm_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M)
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {C : Finset (Fin n)} (hS : sender ∉ C) (hR : recv ∉ C)
    {κ : ℕ} {r : Resource} {z : List Bool} (hm : m₀ κ ≠ m₁ κ)
    (hW : Within κ r ⟨C, mitmSyncSigEnv P sender recv sched m₀ m₁, z⟩)
    (hfR : ucPullBridgeFuel (n + 2 * (sched κ).length) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ recv (sched κ) (m₁ κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fsyncSig n sender rounds M).toProtocol Sim fuelI) Within ε :=
  fun hInd => by
  have hbd := hInd κ r _ hW
  rw [advantage_ucTypedPushGame_eq_of_real_ideal P sender rounds Sim C _ fuelR fuelI κ z
      (isExtQueryBounded_mitmSyncSigEnv P sender recv sched m₀ m₁ κ z) hfR
      (eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false sender rounds P hneq sched m₀ m₁ Sim hS
        κ z hm)
      (eval_exec_real_mitmSyncSigEnv P C sender hR sched m₀ m₁ κ z)] at hbd
  exact not_lt_of_ge hbd hlt

/-- Asymptotic per-`(C, Z)` statistical impossibility in `ucTypedPushGame`: no unbounded
simulator `Sim` and ideal fuel schedule `fuelI` achieves a per-`(C, Z)` negligible
distinguishing advantage against `fsyncSig n sender rounds M` across all
polynomial-query-bounded environments `Z`. -/
public theorem not_plainSyncSig_typedPush_negligible
    (sender : Fin n) (rounds : ℕ) (P : PlainSyncSigProtocol n M S Msg)
    {recv : Fin n} (hneq : recv ≠ sender)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ κ, ∀ i ≠ recv, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ, ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hSend : ∀ κ, ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded (pStep.eval κ))
    (hRecv : ∀ κ, ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (sched κ).length ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ) {z : List Bool}
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (2 * (sched κ).length + 1) 1 ≤ fuelR κ z)
    (hacc : ¬ Negligible (fun κ => P.acceptProb κ recv (sched κ) (m κ)))
    (Sim : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
          (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
          (RoutedNetR (SyncSigOut n M) (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fsyncSig n sender rounds M).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤
              ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (forgeSyncSigEnv P recv sched m)
    (Polynomial.C (n - 1) * pInit + 2 * pB * (pStep + 1) + 1)
    (fun κ z' => (isQueryBounded_forgeSyncSigEnv P recv sched m κ z'
      (hInit κ) (hIn κ) (hSend κ) (hRecv κ)).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        have hmul : 2 * (sched κ).length * (pStep.eval κ + 1) ≤
            2 * pB.eval κ * (pStep.eval κ + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hpB κ))
        omega)
  refine hacc (negligible_of_eventually_le hν (hfR.mono fun κ hfuel => ?_))
  have hle := hbd κ z
  rwa [advantage_ucTypedPushGame_eq_of_real_ideal P sender rounds Sim ∅
      (forgeSyncSigEnv P recv sched m) fuelR fuelI κ z
      (isExtQueryBounded_forgeSyncSigEnv P recv sched m κ z) hfuel
      (eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false sender rounds P hneq sched m Sim
        (Finset.notMem_empty sender) κ z)
      (eval_exec_real_forgeSyncSigEnv P ∅ (Finset.notMem_empty recv) sched m κ z)] at hle

end Lift

/-! ### 3. Closed non-vacuous private witnesses -/

private noncomputable def coinRelayTP :
    PlainSyncSigProtocol 2 ℕ (Option ℕ) ℕ where
  init _ _ := pure none
  onInput _ i x s :=
    match x with
    | .readInbox =>
      match s with
      | some m => pure (some (.inbox 1 {{ msg := m, signers := [0] }}), s)
      | none => pure (some (.inbox 0 ∅), none)
    | .sendRound _ chains =>
      if i = 0 then pure (some .ack, chains.toList.head?.map (·.msg))
      else pure (some .ack, s)
  send _ _ _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, s)
  recv _ _ _ m _ := pure (some m)

open Cslib.Probability in
private theorem coinRelayTP_acceptProb (κ m : ℕ) :
    coinRelayTP.acceptProb κ 1
        [.partyInput 0 (.sendRound 0 {{ msg := m, signers := [0] }}), .relay 0 1] m =
      (1 / 2 : ℝ≥0) := by
  have h : coinRelayTP.acceptGame κ 1
      [.partyInput 0 (.sendRound 0 {{ msg := m, signers := [0] }}), .relay 0 1] m =
      (ProbComp.uniform Bool).eval := by
    dsimp only [PlainSyncSigProtocol.acceptGame]
    simp only [coinRelayTP, OracleComp.pi_succ, OracleComp.pi_zero, runDirectSched,
      Finset.toList_singleton, List.head?_cons, Option.map_some, pure_bind, map_pure, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp [hasInboxMsg]
  rw [PlainSyncSigProtocol.acceptProb, h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion at `fuelR = 21 = ucPullBridgeFuel 5 1`.
open Cslib.Probability in
private example :
    (run (ucTypedPushSystem coinRelayTP.toProtocol (dummyAdversary 2 _ _) ∅
        (honestSyncSigEnv 2 ℕ ℕ 1
          (fun _ => [.partyInput 0 (.sendRound 0 {{ msg := 42, signers := [0] }}), .relay 0 1])
          (fun _ => 42)) 0) [] 21).eval =
      (ProbComp.uniform Bool).eval.map some := by
  rw [eval_run_honestSyncSigEnv_real_typedPush coinRelayTP 1 _ _ 0 [] (by decide)]
  congr 1
  dsimp only [PlainSyncSigProtocol.acceptGame]
  simp only [coinRelayTP, OracleComp.pi_succ, OracleComp.pi_zero, runDirectSched,
    Finset.toList_singleton, List.head?_cons, Option.map_some, pure_bind, map_pure, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
  cases b <;> simp [hasInboxMsg]

-- Closed concrete `ucTypedPushGame` refutations on fractional `coinRelayTP` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, arbitrary unbounded `Sim` and `fuelI`) for both peer impersonation
-- (`fuelR = 21 = ucPullBridgeFuel 5 1`) and active MITM substitution (`m0 = 0 != 1`,
-- `fuelR = 25 = ucPullBridgeFuel 6 1`).
private example :
    0 < coinRelayTP.acceptProb 0 1
        [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1] 1 ∧
      coinRelayTP.acceptProb 0 1
        [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1] 1 < 1 ∧
      ∀ (Sim : ExecAdversary 2 (SyncSigIn 2 ℕ) (SyncSigOut 2 ℕ)
          (SyncSigBackQ 2 ℕ) (SyncSigBackR 2 ℕ)
          (RoutedNetQ 2 (SyncSigIn 2 ℕ) (PlainSyncSigNetQ 2 ℕ))
          (RoutedNetR (SyncSigOut 2 ℕ) (Option ℕ)))
        (fuelI : ℕ → List Bool → ℕ),
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame coinRelayTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 21))
            (ucTypedPushGame (fsyncSig 2 0 1 ℕ).toProtocol Sim fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame coinRelayTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
            (ucTypedPushGame (fsyncSig 2 0 1 ℕ).toProtocol Sim fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by norm_num [coinRelayTP_acceptProb],
   by norm_num [coinRelayTP_acceptProb],
   fun Sim fuelI =>
     ⟨not_plainSyncSig_typedPush_indistinguishableWithin_of_lt 0 1 coinRelayTP (recv := 1)
        (by decide)
        (fun _ => [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1])
        (fun _ => 1) Sim (C := ∅) (Finset.notMem_empty 0) (Finset.notMem_empty 1)
        (κ := 0) (r := ()) (z := []) trivial (by decide)
        (by norm_num [coinRelayTP_acceptProb]),
      not_plainSyncSig_mitm_typedPush_indistinguishableWithin_of_lt 0 1 coinRelayTP (recv := 1)
        (by decide)
        (fun _ => [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1])
        (fun _ => 0) (fun _ => 1) Sim (C := ∅) (Finset.notMem_empty 0) (Finset.notMem_empty 1)
        (κ := 0) (r := ()) (z := []) (by decide) trivial (by decide)
        (by norm_num [coinRelayTP_acceptProb])⟩⟩

-- Closed asymptotic `ucTypedPushGame` impossibility witness exercising
-- `not_plainSyncSig_typedPush_negligible`.
private example
    (Sim : ExecAdversary 2 (SyncSigIn 2 ℕ) (SyncSigOut 2 ℕ)
      (SyncSigBackQ 2 ℕ) (SyncSigBackR 2 ℕ)
      (RoutedNetQ 2 (SyncSigIn 2 ℕ) (PlainSyncSigNetQ 2 ℕ))
      (RoutedNetR (SyncSigOut 2 ℕ) (Option ℕ)))
    (fuelI : ℕ → List Bool → ℕ) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 (SyncSigIn 2 ℕ) (SyncSigOut 2 ℕ)
          (RoutedNetQ 2 (SyncSigIn 2 ℕ) (PlainSyncSigNetQ 2 ℕ))
          (RoutedNetR (SyncSigOut 2 ℕ) (Option ℕ)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame coinRelayTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 21)
              ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fsyncSig 2 0 1 ℕ).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  not_plainSyncSig_typedPush_negligible 0 1 coinRelayTP (recv := 1) (by decide)
    (fun _ => [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1])
    (fun _ => 1) 0 1 2
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ x s => by
      rw [Polynomial.eval_one]
      cases x <;> dsimp [coinRelayTP]
      · cases s <;> exact OracleComp.IsCostBounded.pure _ 1
      · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ _ _ _ _ => by
      rw [Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ _ => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ => by simp) (fun _ _ => 21) fuelI (z := [])
    (Filter.Eventually.of_forall fun _ => by decide)
    (fun hneg => by
      have h := (by simpa only [pow_zero, one_mul] using
        (hneg 0).eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2) :
        ∀ᶠ κ in Filter.atTop, coinRelayTP.acceptProb κ 1
          [.partyInput 0 (.sendRound 0 {{ msg := 1, signers := [0] }}), .relay 0 1] 1 < 1 / 2)
      obtain ⟨κ, hlt⟩ := h.exists
      rw [coinRelayTP_acceptProb] at hlt
      exact lt_irrefl _ hlt)
    Sim

end Cslib.Crypto.Protocols.UC.SyncSig.TypedPush
