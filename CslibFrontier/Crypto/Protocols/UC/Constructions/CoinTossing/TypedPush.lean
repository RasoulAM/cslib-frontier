/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Concrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates

/-!
# Push-Semantics (`UC.TypedPush`) Realization of Commitment-Hybrid Coin Tossing

Lifts the commitment-hybrid Blum coin-tossing protocol (`coinTossProtocol`, [Blum1983]) and its
concrete vertical compositions (`CslibFrontier/Crypto/Protocols/UC/Constructions/CoinTossing/`,
`Concrete.lean`, `Certificates.lean`) into the statically typed pull-to-push bridge
`ucTypedPushSystem` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`PullBridgeConcrete.lean`, `Concrete.lean`; `#8377`, `#11047`).

All definitions and theorems reuse the existing `ucTypedPushSystem`, `ucTypedPushGame`,
`ucPullBridgeFuel`, `isQueryBounded_run_ucTypedPushSystem`,
`eval_run_ucTypedPushSystem_none_eq_zero`, `eval_exec_ucTypedPushSystem`,
`typedPush_of_emulatesWithin`, and `typedPush_of_emulates` infrastructure without duplicating
pull-model simulation proofs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.coinTossProbeEnv`: minimal 1-query environment issuing a
  single routed `readBit` adversary query and then deciding `true`, used for the exact
  fuel-timeout sharpness and real-vs-ideal truncation separation witness.

## Main results

* **Reachable-run sampling budgets and zero-timeout completion:**
  `isQueryBounded_run_coinToss_dummy_typedPush`, `isQueryBounded_run_fcoin_sim_typedPush`,
  `isQueryBounded_run_coinToss_typedPush`, `isQueryBounded_run_fcoin_compSim_typedPush`,
  `eval_run_coinToss_dummy_typedPush_none_eq_zero`,
  `eval_run_fcoin_sim_typedPush_none_eq_zero`.
* **Exact zero-error push-semantics realization:**
  `eval_exec_coinToss_dummy_typedPush_eq`, `eval_exec_coinToss_compSim_typedPush_eq` (taking only
  external-query bounds `Machine.IsExtQueryBounded qA` and simulator fuel `4 * qA`; sampled
  `UC.Computational.Close` follows immediately via `UC.Computational.Close.of_eval_eq`),
  `coinToss_dummy_typedPush_indistinguishableWithin`, and
  `coinToss_compSim_typedPush_indistinguishableWithin` (using external-query bounds
  `ProbOracleComp.IsQueryBounded` on the environment).
* **Concrete vertical composition through `coinTossHybrid`:**
  `coinToss_compose_dummy_typedPush_indistinguishableWithin`,
  `coinToss_compose_typedPush_indistinguishableWithin`,
  `coinToss_roCommit_dummy_typedPush_indistinguishableWithin`, and
  `coinToss_roCommit_typedPush_indistinguishableWithin`.
* **Asymptotic push-semantics lifts:**
  `coinToss_typedPush_of_emulatesWithin`, `coinToss_typedPush_of_emulates`,
  `coinToss_compose_typedPush_of_emulates`.
* **Exact fuel-timeout sharpness and truncation separation:**
  `coinToss_typedPush_fuel_sharpness` shows that for `coinTossProbeEnv` (`bZ = 1`, `tA = 1`,
  `ucPullBridgeFuel 1 1 = 5`) and `C = {1}`, running `coinTossProtocol` with `dummyAdversary` at
  `fuel = 4` times out with probability `1` and separates from `fcoin` with `coinTossSim` by
  maximal distinguishing advantage `1`, whereas `fuel = 5` achieves timeout probability `0` (and
  advantage `0` once both sides meet their sufficient fuel thresholds).

## Scope and model boundary

Every theorem is stated for the statically typed three-role pull-bridge embedding
`ucTypedPushSystem` over embedded pull-model components (`ucAdvComp`, `ucEnvComp`, `ucProtoComp`),
not arbitrary native `PushComponent` adversaries or native `EnvComponent` environments.
It covers a fixed two-party, single-session, static-corruption (`C : Finset (Fin 2)`) setting
over the ideal `fcom` commitment hybrid with selective delivery/abort and explicit scheduler fuel
(`ucPullBridgeFuel`) and query/sampling budgets (plus `froDyadic` local programmable random oracle
in the `roCommitProtocol` corollaries). No equivalence with polynomial-time ITM UC [Canetti2020] is
claimed.

## References

* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: commitment-hybrid coin tossing.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: §3.1.2 (single-token activation)
  and §4 (static-corruption UC execution; background only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

private theorem coinTossProtocol_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (coinTossProtocol κ C).IsBounded 4 := by
  simpa only [Polynomial.eval_ofNat] using coinTossProtocol_polyBounded κ C

private theorem coinTossSim_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (coinTossSim κ C).IsBounded 4 := by
  simpa only [Polynomial.eval_ofNat] using coinTossSim_polyBounded κ C

private theorem coinTossDummy_isBounded {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2)) :
    (dummyAdversary 2 NQ NR κ C).IsBounded 1 := by
  simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 NQ NR κ C

private theorem roCommitSim_isBounded (saltBits outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitSim saltBits outBits κ C).IsBounded 3 := by
  simpa only [Polynomial.eval_ofNat] using roCommitSim_polyBounded saltBits outBits κ C

private theorem coinTossComposedDummySim_isBounded {NQ NR : Type}
    {S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR)}
    {κ qS : ℕ} {C : Finset (Fin 2)} (hS : (S_com κ C).IsBounded qS) :
    ((coinTossComposedDummySim S_com) κ C).IsBounded (ucCompSimBound 4 (qS + 1)) :=
  (hybridSim_isBounded_at hS).comp (coinTossSim_isBounded κ C)

private theorem ucWithinCalls_ext {n : ℕ} {In Out AdvQ AdvR : Type}
    {κ bZ : ℕ} {test : UCTest n In Out AdvQ AdvR}
    (hZ : ucWithinCalls κ bZ test) :
    ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ :=
  hZ.of_le fun q => by cases q <;> simp

/-! ### Reachable-run sampling budgets and zero-timeout completion -/

/-- Reachable-run sampling budget for `ucTypedPushSystem` running `coinTossProtocol` with
`dummyAdversary`: at most `1 + 4 + fuel * max bZ 4` total sampling calls across any `fuel`. -/
theorem isQueryBounded_run_coinToss_dummy_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) {bZ : ℕ}
    (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) (fuel : ℕ) :
    (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C Z κ) z fuel).IsQueryBounded
      (1 + 4 + fuel * max bZ 4) := by
  simpa only [Nat.max_eq_right (by omega : 1 ≤ 4)] using
    isQueryBounded_run_ucTypedPushSystem (coinTossProtocol_isBounded κ C)
      (coinTossDummy_isBounded κ C) hZ fuel

/-- Reachable-run sampling budget for `ucTypedPushSystem` running `fcoin.toProtocol` with
`coinTossSim`: at most `4 + 1 + fuel * max bZ 4` total sampling calls across any `fuel`. -/
theorem isQueryBounded_run_fcoin_sim_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) {bZ : ℕ}
    (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) (fuel : ℕ) :
    (run (ucTypedPushSystem fcoin.toProtocol coinTossSim C Z κ) z fuel).IsQueryBounded
      (4 + 1 + fuel * max bZ 4) := by
  simpa only [Nat.max_eq_left (by omega : 1 ≤ 4)] using
    isQueryBounded_run_ucTypedPushSystem (fcoin_isBounded κ C)
      (coinTossSim_isBounded κ C) hZ fuel

/-- Reachable-run sampling budget for `ucTypedPushSystem` running `coinTossProtocol` with any
`qA`-bounded adversary `A`. -/
theorem isQueryBounded_run_coinToss_typedPush {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {qA bZ : ℕ}
    (hA : (A κ C).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) (fuel : ℕ) :
    (run (ucTypedPushSystem coinTossProtocol A C Z κ) z fuel).IsQueryBounded
      (qA + 4 + fuel * max bZ (max qA 4)) :=
  isQueryBounded_run_ucTypedPushSystem (coinTossProtocol_isBounded κ C) hA hZ fuel

/-- Reachable-run sampling budget for `ucTypedPushSystem` running `fcoin.toProtocol` with
`compSim coinTossSim A` for any `qA`-bounded adversary `A`. -/
theorem isQueryBounded_run_fcoin_compSim_typedPush {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {qA bZ : ℕ}
    (hA : (A κ C).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) (fuel : ℕ) :
    (run (ucTypedPushSystem fcoin.toProtocol (compSim coinTossSim A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound 4 qA + 1 + fuel * max bZ (max (ucCompSimBound 4 qA) 1)) :=
  isQueryBounded_run_ucTypedPushSystem (fcoin_isBounded κ C)
    (hA.comp (coinTossSim_isBounded κ C)) hZ fuel

/-- Zero timeout probability for `coinTossProtocol` with `dummyAdversary` in `ucTypedPushSystem`
across all static corruption sets `C : Finset (Fin 2)` once `ucPullBridgeFuel bZ 1 ≤ fuel`. -/
theorem eval_run_coinToss_dummy_typedPush_none_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ 1 ≤ fuel) :
    (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero coinTossProtocol (dummyAdversary 2 _ _) C Z κ z hZ
    (coinTossDummy_isBounded κ C).isExtQueryBounded hfuel

/-- Zero timeout probability for `fcoin.toProtocol` with `coinTossSim` in `ucTypedPushSystem`
across all static corruption sets `C : Finset (Fin 2)` once `ucPullBridgeFuel bZ 4 ≤ fuel`. -/
theorem eval_run_fcoin_sim_typedPush_none_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ 4 ≤ fuel) :
    (run (ucTypedPushSystem fcoin.toProtocol coinTossSim C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero fcoin.toProtocol coinTossSim C Z κ z hZ
    (coinTossSim_isBounded κ C).isExtQueryBounded hfuel

/-! ### Exact zero-error push-semantics realization -/

/-- Exact zero-error `PMF` equality between `coinTossProtocol` (with `dummyAdversary`) and
`fcoin.toProtocol` (with `coinTossSim`) inside `ucTypedPushSystem`, across all static corruption
sets `C : Finset (Fin 2)` once `fuel₁ ≥ ucPullBridgeFuel bZ 1` and
`fuel₂ ≥ ucPullBridgeFuel bZ 4` (embedded pull components only; not ITM UC [Canetti2020]). -/
theorem eval_exec_coinToss_dummy_typedPush_eq (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ 4 ≤ fuel₂) :
    (exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C Z κ) z fuel₁).eval =
      (exec (ucTypedPushSystem fcoin.toProtocol coinTossSim C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C Z κ z hZ
        (coinTossDummy_isBounded κ C).isExtQueryBounded hfuel₁,
      eval_exec_ucTypedPushSystem fcoin.toProtocol coinTossSim C Z κ z hZ
        (coinTossSim_isBounded κ C).isExtQueryBounded hfuel₂,
      eval_exec_coinToss_eq]

/-- Exact zero-error `PMF` equality between `coinTossProtocol` (with any adversary `A` making at
most `qA` external queries per activation) and `fcoin.toProtocol` (with `compSim coinTossSim A`,
making at most `4 * qA` external queries per activation) inside `ucTypedPushSystem`, across all
static corruption sets `C : Finset (Fin 2)` once `fuel₁ ≥ ucPullBridgeFuel bZ qA` and
`fuel₂ ≥ ucPullBridgeFuel bZ (4 * qA)` (embedded pull components only; not ITM UC [Canetti2020]).
Sampled `UC.Computational.Close` follows immediately via `UC.Computational.Close.of_eval_eq`. -/
theorem eval_exec_coinToss_compSim_typedPush_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {qA bZ fuel₁ fuel₂ : ℕ}
    (hA : (A κ C).IsExtQueryBounded qA) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ qA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (4 * qA) ≤ fuel₂) :
    (exec (ucTypedPushSystem coinTossProtocol A C Z κ) z fuel₁).eval =
      (exec (ucTypedPushSystem fcoin.toProtocol (compSim coinTossSim A) C Z κ) z fuel₂).eval := by
  have hS : ((compSim coinTossSim A) κ C).IsExtQueryBounded (4 * qA) := by
    simpa only [compSim, Nat.mul_comm] using hA.comp (coinTossSim_isBounded κ C).isExtQueryBounded
  rw [eval_exec_ucTypedPushSystem coinTossProtocol A C Z κ z hZ hA hfuel₁,
      eval_exec_ucTypedPushSystem fcoin.toProtocol (compSim coinTossSim A) C Z κ z hZ hS hfuel₂,
      eval_exec_coinToss_compSim_eq]

/-- Zero-error `Game.IndistinguishableWithin` realization of `fcoin` by `coinTossProtocol` against
`dummyAdversary` in `ucTypedPushGame` over arbitrary `{Resource : Type*}` and `Within`, requiring
only an external-query bound `ProbOracleComp.IsQueryBounded` on the environment (embedded pull
components only, fixed two-party static corruption, explicit fuel/query budgets; not ITM UC
[Canetti2020]). -/
theorem coinToss_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 4 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame coinTossProtocol (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcoin.toProtocol coinTossSim fuel₂) Within (fun _ _ => 0) := by
  intro κ r test hw
  have heq := eval_exec_coinToss_dummy_typedPush_eq test.corrupted test.env κ test.aux
    (hZ κ r test hw) (hfuel₁ κ r test hw) (hfuel₂ κ r test hw)
  simp only [ucTypedPushGame, typedPushGame, heq, Game.advantage_self, le_rfl]

/-- Zero-error `Game.IndistinguishableWithin` realization of `fcoin` by `coinTossProtocol` against
any `qA`-bounded adversary `A` with `compSim coinTossSim A` in `ucTypedPushGame`, returning the
simulator total-call budget `ucCompSimBound 4 (qA κ)`. The push-bridge side requires only the
external-query bound `ProbOracleComp.IsQueryBounded` on `Z` and ideal fuel
`ucPullBridgeFuel (bZ κ r) (4 * qA κ)`; `Machine.IsBounded` on `A` is used only for the returned
total-call budget (see `eval_exec_coinToss_compSim_typedPush_eq` for purely external-query-bounded
`A`; embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_compSim_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (4 * qA κ) ≤ fuel₂ κ test.aux) :
    (∀ κ C, ((compSim coinTossSim A) κ C).IsBounded (ucCompSimBound 4 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame coinTossProtocol A fuel₁)
        (ucTypedPushGame fcoin.toProtocol (compSim coinTossSim A) fuel₂)
        Within (fun _ _ => 0) := by
  refine ⟨fun κ C => (hA κ C).comp (coinTossSim_isBounded κ C), fun κ r test hw => ?_⟩
  have heq := eval_exec_coinToss_compSim_typedPush_eq A test.corrupted test.env κ test.aux
    (hA κ test.corrupted).isExtQueryBounded (hZ κ r test hw)
    (hfuel₁ κ r test hw) (hfuel₂ κ r test hw)
  simp only [ucTypedPushGame, typedPushGame, heq, Game.advantage_self, le_rfl]

/-! ### Concrete vertical composition through `coinTossHybrid` in `UC.TypedPush` -/

/-- Dummy-adversary vertical concrete composition through `coinTossHybrid` lifted into
`ucTypedPushGame`: replacing `fcom` by a concrete realization `(π, S_com, ε)` with `qS`-bounded
`S_com` gives `coinTossComposedDummySim S_com` with budget `ucCompSimBound 4 (qS κ + 1)` and zero
extra composition error (embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_compose_dummy_typedPush_indistinguishableWithin {NQ NR : Type} {Resource : Type*}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    {qS : ℕ → ℕ} (hS : ∀ κ C, (S_com κ C).IsBounded (qS κ))
    (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame fcom.toProtocol S_com)
      ucWithinCalls ε)
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR)) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (ucCompSimBound 4 (qS κ + 1)) ≤ fuel₂ κ test.aux) :
    (∀ κ C, ((coinTossComposedDummySim S_com) κ C).IsBounded (ucCompSimBound 4 (qS κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (compose coinTossHybrid π) (dummyAdversary 2 _ _) fuel₁)
        (ucTypedPushGame fcoin.toProtocol (coinTossComposedDummySim S_com) fuel₂)
        Within (fun κ r => ε κ (ucAbsorbBound (bZ κ r) 3)) := by
  have hScomp := fun κ C => coinTossComposedDummySim_isBounded (hS κ C)
  have hEm := coinToss_compose_dummy_indistinguishableWithin π S_com ε hπ Within bZ hZ
  refine ⟨hScomp, ucTypedPushGame_indistinguishableWithin hEm
    (fun κ r test hw => ⟨bZ κ r, 1, ucWithinCalls_ext (hZ κ r test hw),
      (coinTossDummy_isBounded κ test.corrupted).isExtQueryBounded, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, ucCompSimBound 4 (qS κ + 1), ucWithinCalls_ext (hZ κ r test hw),
      (hScomp κ test.corrupted).isExtQueryBounded, hfuel₂ κ r test hw⟩)⟩

/-- General-adversary vertical concrete composition through `coinTossHybrid` lifted into
`ucTypedPushGame` for any `qA`-bounded adversary `A` and `qS`-bounded dummy simulator `S_com`
(embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_compose_typedPush_indistinguishableWithin {NQ NR AdvQ AdvR : Type}
    {Resource : Type*}
    (π : Protocol 2 CommitmentInput CommitmentOutput NQ NR)
    (S_com : FcomAdversary (RoutedNetQ 2 CommitmentInput NQ) (RoutedNetR CommitmentOutput NR))
    {qS qA : ℕ → ℕ} (hS : ∀ κ C, (S_com κ C).IsBounded (qS κ))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (ε : ℕ → ℕ → ℝ≥0)
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame fcom.toProtocol S_com)
      ucWithinCalls ε)
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (ucCompSimBound (ucCompSimBound 4 (qS κ + 1)) (qA κ)) ≤
        fuel₂ κ test.aux) :
    (∀ κ C, ((compSim (coinTossComposedDummySim S_com) A) κ C).IsBounded
        (ucCompSimBound (ucCompSimBound 4 (qS κ + 1)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (compose coinTossHybrid π) A fuel₁)
        (ucTypedPushGame fcoin.toProtocol (compSim (coinTossComposedDummySim S_com) A) fuel₂)
        Within (fun κ r => ε κ (ucAbsorbBound (ucAbsorbBound (bZ κ r) (qA κ)) 3)) := by
  have hSfull := fun κ C => (hA κ C).comp (coinTossComposedDummySim_isBounded (hS κ C))
  have hEm := coinToss_compose_indistinguishableWithin π S_com A qA hA ε hπ Within bZ hZ
  refine ⟨hSfull, ucTypedPushGame_indistinguishableWithin hEm
    (fun κ r test hw => ⟨bZ κ r, qA κ, ucWithinCalls_ext (hZ κ r test hw),
      (hA κ test.corrupted).isExtQueryBounded, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, ucCompSimBound (ucCompSimBound 4 (qS κ + 1)) (qA κ),
      ucWithinCalls_ext (hZ κ r test hw),
      (hSfull κ test.corrupted).isExtQueryBounded, hfuel₂ κ r test hw⟩)⟩

/-- End-to-end concrete `ROCommitment -> CoinTossing` realization against `dummyAdversary` lifted
into `ucTypedPushGame` (local programmable `froDyadic` oracle, embedded pull components only,
fixed two-party static corruption, explicit fuel/query budgets; not ITM UC [Canetti2020]). -/
theorem coinToss_roCommit_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ))
      (RoutedNetR CoinTossOutput
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR)) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 24 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose coinTossHybrid (roCommitProtocol saltBits outBits))
        (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcoin.toProtocol
        (coinTossComposedDummySim (roCommitSim saltBits outBits)) fuel₂)
      Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ (ucAbsorbBound (bZ κ r) 3)) :=
  (coinToss_compose_dummy_typedPush_indistinguishableWithin
    (roCommitProtocol saltBits outBits) (roCommitSim saltBits outBits)
    (qS := fun _ => 3) (roCommitSim_isBounded saltBits outBits)
    (roCommitConcreteDummyError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls (fun _ q => q)
      (fun _ _ _ h => h))
    hZ hfuel₁ hfuel₂).2

/-- End-to-end concrete `ROCommitment -> CoinTossing` realization against any `qA`-bounded
adversary `A` lifted into `ucTypedPushGame` (local programmable `froDyadic` oracle, embedded pull
components only, fixed two-party static corruption, explicit fuel/query budgets; not ITM UC
[Canetti2020]). -/
theorem coinToss_roCommit_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (ucCompSimBound 24 (qA κ)) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose coinTossHybrid (roCommitProtocol saltBits outBits)) A fuel₁)
      (ucTypedPushGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (roCommitSim saltBits outBits)) A) fuel₂)
      Within
      (fun κ r =>
        roCommitConcreteDummyError saltBits outBits κ
          (ucAbsorbBound (ucAbsorbBound (bZ κ r) (qA κ)) 3)) :=
  (coinToss_compose_typedPush_indistinguishableWithin
    (roCommitProtocol saltBits outBits) (roCommitSim saltBits outBits)
    (qS := fun _ => 3) (roCommitSim_isBounded saltBits outBits)
    A hA (roCommitConcreteDummyError saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls (fun _ q => q)
      (fun _ _ _ h => h))
    hZ hfuel₁ hfuel₂).2

/-! ### Asymptotic push-semantics lifts -/

/-- Concrete call-bounded zero-error lift of `realizesWithin_coinToss` into `ucTypedPushSystem`
via `typedPush_of_emulatesWithin` (embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_typedPush_of_emulatesWithin {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : FcoinAdversary AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound (compSimPoly 4) pA pS ∧
        ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
          {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
            Game.advantage
                (exec (ucTypedPushSystem coinTossProtocol A C Z κ) z fuel).eval
                (exec (ucTypedPushSystem fcoin.toProtocol S C Z κ) z fuel).eval ≤ 0 :=
  typedPush_of_emulatesWithin realizesWithin_coinToss A hA

/-- Asymptotic call-bounded lift of `realizes_coinToss` into `ucTypedPushSystem` via
`typedPush_of_emulates` (embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_typedPush_of_emulates {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : FcoinAdversary AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
              Game.advantage
                  (exec (ucTypedPushSystem coinTossProtocol A C Z κ) z fuel).eval
                  (exec (ucTypedPushSystem fcoin.toProtocol S C Z κ) z fuel).eval ≤ ν κ :=
  typedPush_of_emulates realizes_coinToss A hA

/-- Asymptotic call-bounded step lifting `realizes_compose_coinToss hπ` into `ucTypedPushSystem`
for any commitment protocol `π` with `Emulates π fcom.toProtocol`, via `typedPush_of_emulates`
(embedded pull components only; not ITM UC [Canetti2020]). -/
theorem coinToss_compose_typedPush_of_emulates {NQ NR AdvQ AdvR : Type}
    {π : Protocol 2 CommitmentInput CommitmentOutput NQ NR} (hπ : Emulates π fcom.toProtocol)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput NQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput NR) AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : FcoinAdversary AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
              Game.advantage
                  (exec (ucTypedPushSystem (compose coinTossHybrid π) A C Z κ) z fuel).eval
                  (exec (ucTypedPushSystem fcoin.toProtocol S C Z κ) z fuel).eval ≤ ν κ :=
  typedPush_of_emulates (realizes_compose_coinToss hπ) A hA

/-! ### Fuel-timeout sharpness and truncation separation witness -/

/-- Minimal 1-query environment issuing one routed `readBit` adversary query and then deciding
`true` (`1` external query, `0` private draws). -/
@[expose] def coinTossProbeEnv :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inr (.inr (.inl .readBit)))
    return true

/-- `coinTossProbeEnv` makes at most `1` external query (and `1` total call) on every run. -/
theorem coinTossProbeEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (coinTossProbeEnv κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure true 0

private theorem eval_run_probe_real (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
        coinTossProbeEnv κ) z 4).eval = PMF.pure none ∧
      (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
        coinTossProbeEnv κ) z 5).eval = PMF.pure (some true) := by
  let S := ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1} coinTossProbeEnv κ
  let e1 : S.env.State := some ⟨.inr (.inr (.inl .readBit)), fun _ => pure true⟩
  let a0 : (S.comp .adv).State := UCAdvState.idle PUnit.unit
  let a1 : (S.comp .adv).State := UCAdvState.waiting fun r => pure (r, PUnit.unit)
  let p0 : (S.comp .proto).State := ((.idle, {}), .idle)
  let st sE sA sP : SystemState S := ⟨sE, fun i => PushRole.casesOn i sA sP⟩
  have hinit : (initSystem S).eval = PMF.pure (st none a0 p0) := by
    rw [eval_init_ucTypedPushSystem]
    simp only [dummyAdversary, Machine.id, corruptRouter, coinTossProtocol, compose, Machine.comp,
      hybridWrap, coinTossHybrid, fcom, fcomVal, IdealFunctionality.toProtocol, pure_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    exact congrArg PMF.pure (congrArg (SystemState.mk (S := S) none)
      (funext fun i => by cases i <;> rfl))
  have hA sE sA sA' sP : (st sE sA sP).updateNode .adv sA' = st sE sA' sP :=
    congrArg (SystemState.mk (S := S) sE) (funext fun | .adv => rfl | .proto => rfl)
  have hP sE sA sP sP' : (st sE sA sP).updateNode .proto sP' = st sE sA sP' :=
    congrArg (SystemState.mk (S := S) sE) (funext fun | .adv => rfl | .proto => rfl)
  have h4 (rem : ℕ) : (run S z (rem + 4)).eval = (runFrom S rem
      ((((SchedulerState.initial z).stepEnv S.wiring (.emit .advQuery (.inr (.inl .readBit))))
        |>.stepNode S.wiring .adv (.emit .netQuery (.inr (.inl .readBit))))
        |>.stepNode S.wiring .proto (.emit .netReply (.inr (.inl (.bitMsg none))))
        |>.stepNode S.wiring .adv (.emit .advReply (.inr (.inl (.bitMsg none)))))
      (st e1 a0 p0)).eval.map (·.1.output) := by
    rw [eval_run, hinit, PMF.pure_bind]
    have hE : S.env.handle (.start z) none = pure (.emit .advQuery (.inr (.inl .readBit)), e1) := by
      simp only [S, ucTypedPushSystem, execSystem, ucEnvComp, coinTossProbeEnv,
        ProbOracleComp.query, e1]
      rfl
    have hadv1 : (S.comp .adv).handle ⟨.advQuery, .inr (.inl .readBit)⟩ a0 =
        pure (.emit .netQuery (.inr (.inl .readBit)), a1) := by
      simp only [S, ucTypedPushSystem, execSystem, ucAdvComp, dummyAdversary, Machine.id,
        StateT.run, ProbOracleComp.query, a0, a1]
      rfl
    have hproto : (S.comp .proto).handle ⟨.netQuery, .inr (.inl .readBit)⟩ p0 =
        pure (.emit .netReply (.inr (.inl (.bitMsg none))), p0) := by
      simp only [S, ucTypedPushSystem, execSystem, ucProtoComp, UC.corruptRouter_handle_inr_inr,
        bind_pure_comp, coinTossProtocol, compose, Machine.comp, hybridWrap, coinTossHybrid,
        StateT.run, Finset.mem_singleton, ↓reduceIte, p0]
      rfl
    rw [runFrom_succ_env_of_pure S (rem + 3) (d := .start z) rfl rfl hE,
      show ({ env := e1, node := (st none a0 p0).node } : SystemState S) = st e1 a0 p0 from rfl,
      runFrom_succ_node_of_pure S (rem + 2) rfl rfl (by simp [SchedulerState.initial]) hadv1, hA,
      runFrom_succ_node_of_pure S (rem + 1) rfl rfl (by simp [SchedulerState.initial]) hproto, hP,
      runFrom_succ_node_of_pure S rem (i := .adv)
        (input := ⟨.netReply, .inr (.inl (.bitMsg none))⟩) rfl rfl
        (by simp [SchedulerState.initial])
        (show (S.comp .adv).handle _ a1 = pure (.emit .advReply _, a0) from rfl), hA]
  refine ⟨?_, ?_⟩
  · rw [h4 0, runFrom_zero]
    simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepNode_emit,
      SchedulerState.stepEnv_emit, SchedulerState.initial]
  · rw [h4 1, runFrom_succ_env_of_pure S 0
        (d := .deliver ⟨.advReply, .inr (.inl (.bitMsg none))⟩) rfl rfl rfl, runFrom_zero]
    simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide]

private theorem eval_run_probe_ideal_four (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem fcoin.toProtocol coinTossSim {1} coinTossProbeEnv κ) z 4).eval =
      PMF.pure (some true) := by
  let S := ucTypedPushSystem fcoin.toProtocol coinTossSim {1} coinTossProbeEnv κ
  have hinit : (initSystem S).eval = PMF.pure ⟨none, fun i => PushRole.casesOn i
      (UCAdvState.idle ({} : CoinTossSimState)) ({ corrupt0 := false, corrupt1 := true })⟩ := by
    rw [eval_init_ucTypedPushSystem]
    simp only [coinTossSim, fcoin, IdealFunctionality.toProtocol, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
    rfl
  have henv1 : S.env.handle (.start z) none = pure (.emit .advQuery (.inr (.inl .readBit)),
      some ⟨.inr (.inr (.inl .readBit)), fun _ => pure true⟩) := by
    simp only [S, ucTypedPushSystem, execSystem, ucEnvComp, coinTossProbeEnv, ProbOracleComp.query]
    rfl
  have hadv : (S.comp .adv).handle ⟨.advQuery, .inr (.inl .readBit)⟩ (UCAdvState.idle {}) =
      pure (.emit .advReply (.inr (.inl (.bitMsg none))), UCAdvState.idle {}) := by
    simp only [S, ucTypedPushSystem, execSystem, ucAdvComp, coinTossSim, StateT.run,
      Finset.mem_singleton, ↓reduceIte]
    rfl
  rw [eval_run, hinit, PMF.pure_bind, runFrom_succ_env_of_pure S 3 (d := .start z) rfl rfl henv1,
    runFrom_succ_node_of_pure S 2 rfl rfl (by simp [SchedulerState.initial]) hadv,
    runFrom_succ_env_of_pure S 1 (d := .deliver ⟨.advReply, .inr (.inl (.bitMsg none))⟩)
      rfl rfl rfl,
    runFrom_of_output_isSome S 1 (by simp)]
  simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide]

/-- **Exact fuel-timeout sharpness and truncation separation** in `ucTypedPushSystem`: for
`coinTossProbeEnv` (`bZ = 1`, `tA = 1`, `ucPullBridgeFuel 1 1 = 5`) and `C = {1}`, running
`coinTossProtocol` with `dummyAdversary` at `fuel = 4` times out with probability `1` and achieves
maximal distinguishing advantage `1` against `fcoin` with `coinTossSim` (which completes in `3`
steps), while `fuel = 5` completes with timeout probability `0`. -/
theorem coinToss_typedPush_fuel_sharpness (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
        coinTossProbeEnv κ) z 4).eval none = 1 ∧
      (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 5).eval none = 0 ∧
      Game.advantage
        (exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 4).eval
        (exec (ucTypedPushSystem fcoin.toProtocol coinTossSim {1}
          coinTossProbeEnv κ) z 4).eval = 1 := by
  obtain ⟨h4, h5⟩ := eval_run_probe_real κ z
  have hi4 := eval_run_probe_ideal_four κ z
  refine ⟨by simp [h4], by simp [h5], ?_⟩
  rw [eval_exec, eval_exec, h4, hi4, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-! ### Inline closed non-vacuity and sharpness witnesses -/

-- Non-vacuity: across every static corruption set `C`, `coinTossProbeEnv` meets zero timeout and
-- exact zero-error real-vs-ideal equality at `ucPullBridgeFuel 1 1 = 5` and
-- `ucPullBridgeFuel 1 4 = 11`, with bounded total sampling calls.
private example (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C
        coinTossProbeEnv κ) z (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      (exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C
          coinTossProbeEnv κ) z (ucPullBridgeFuel 1 1)).eval =
        (exec (ucTypedPushSystem fcoin.toProtocol coinTossSim C
          coinTossProbeEnv κ) z (ucPullBridgeFuel 1 4)).eval ∧
      (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C
          coinTossProbeEnv κ) z (ucPullBridgeFuel 1 1)).IsQueryBounded 25 := by
  have hZ := coinTossProbeEnv_isQueryBounded κ z
  have hZext : ProbOracleComp.IsQueryBounded (coinTossProbeEnv κ z) 1 :=
    hZ.of_le fun q => by cases q <;> simp
  refine ⟨eval_run_coinToss_dummy_typedPush_none_eq_zero C coinTossProbeEnv κ z hZext le_rfl,
    eval_exec_coinToss_dummy_typedPush_eq C coinTossProbeEnv κ z hZext le_rfl le_rfl,
    by simpa [ucPullBridgeFuel] using
      isQueryBounded_run_coinToss_dummy_typedPush C coinTossProbeEnv κ z hZ 5⟩

-- Fuel sharpness: dropping 1 step below `ucPullBridgeFuel 1 1 = 5` jumps timeout probability from
-- `0` to `1` and real-vs-ideal advantage from `0` to `1`.
private example (κ : ℕ) (z : List Bool) :
    ucPullBridgeFuel 1 1 = 5 ∧
      (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 4).eval none = 1 ∧
      (run (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 5).eval none = 0 ∧
      Game.advantage
        (exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 4).eval
        (exec (ucTypedPushSystem fcoin.toProtocol coinTossSim {1}
          coinTossProbeEnv κ) z 4).eval = 1 ∧
      Game.advantage
        (exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) {1}
          coinTossProbeEnv κ) z 5).eval
        (exec (ucTypedPushSystem fcoin.toProtocol coinTossSim {1}
          coinTossProbeEnv κ) z 11).eval = 0 := by
  obtain ⟨h4, h5, hsep⟩ := coinToss_typedPush_fuel_sharpness κ z
  have hZext : ProbOracleComp.IsQueryBounded (coinTossProbeEnv κ z) 1 :=
    (coinTossProbeEnv_isQueryBounded κ z).of_le fun q => by cases q <;> simp
  have heq := eval_exec_coinToss_dummy_typedPush_eq {1} coinTossProbeEnv κ z hZext
    (by decide : ucPullBridgeFuel 1 1 ≤ 5) (by decide : ucPullBridgeFuel 1 4 ≤ 11)
  exact ⟨rfl, h4, h5, hsep, by rw [heq, Game.advantage_self]⟩

-- Non-vacuity of the tightened `4 * qA` bound and `UC.Computational.Close.of_eval_eq` on
-- `coinTossProbeEnv` (`bZ = 1`, `qA = 1`, `ucPullBridgeFuel 1 1 = 5`,
-- `ucPullBridgeFuel 1 4 = 11`) across every static corruption set `C`.
private example (C : Finset (Fin 2)) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem coinTossProtocol (dummyAdversary 2 _ _) C
        coinTossProbeEnv κ) z 5)
      (fun κ z => exec (ucTypedPushSystem fcoin.toProtocol
        (compSim coinTossSim (dummyAdversary 2 _ _)) C coinTossProbeEnv κ) z 11) :=
  UC.Computational.Close.of_eval_eq fun κ z =>
    eval_exec_coinToss_compSim_typedPush_eq (dummyAdversary 2 _ _) C coinTossProbeEnv κ z
      (coinTossDummy_isBounded κ C).isExtQueryBounded
      ((coinTossProbeEnv_isQueryBounded κ z).of_le fun q => by cases q <;> simp)
      (by decide : ucPullBridgeFuel 1 1 ≤ 5) (by decide : ucPullBridgeFuel 1 (4 * 1) ≤ 11)

end Cslib.Crypto.Protocols.UC.TypedPush

end
