/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Step-Budget Security and Burst Transfers for `UC.TypedPush`

This module equips the statically typed single-token push runtime (`UC.TypedPush`) with concrete,
non-asymptotic `Game.IndistinguishableWithin` and `Game.SuccWithin` characterizations over
explicit step budgets `fuel` (`n : ℕ`) and arbitrary resource predicates `{Resource : Type*}`.

All theorems are original library infrastructure in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime (`CslibFrontier.Crypto.Protocols.UC.TypedPush.Link`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`; no cited quantitative theorem).
Concrete sharpness and boundary witnesses (sub-`k` burst scaling and exact `m / (d + 1)`
non-halting tail loss) are verified in the `UCTypedPushSimulation` test suite.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushGame`: concrete Boolean `(exec S aux fuel).eval`
  game for a closed `TypedSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushTimeoutGame`: concrete timeout-indicator game
  recording whether `(run S aux fuel).eval` has not yet decided (`none`).
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame`: `Game` adapter for `ucTypedPushSystem`
  embedded from pull-based `UC.exec` via
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushSampled`: auxiliary-averaged `Game` abbreviation
  over `UC.Computational.sampled` for `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushProbeEnv`: one-query environment witnessing sharpness of
  `ucPullBridgeFuel 1 1 = 5` against the dummy adversary.
* `Cslib.Crypto.Protocols.UC.TypedPush.repeatPushProbeEnv`: `bZ`-query environment repeating one
  adversary-port query, witnessing sharpness of `ucPullBridgeFuel bZ 0` and `ucPullBridgeFuel bZ 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_fuel_indistinguishableWithin`: two-fuel truncation
  bound over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_reindexSystem_indistinguishableWithin`: exact
  zero-error equivalence under node-index equivalences `e : Node₁ ≃ Node₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_burstSim_indistinguishableWithin`,
  `typedPush_burstSim_one_indistinguishableWithin`: concrete `k * n` step-budget scaling under
  `BurstSim S₁ S₂ k` with explicit timeout tail loss, and exact `k = 1` equivalence.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_indistinguishableWithin_ucGame`,
  `ucTypedPushGame_indistinguishableWithin`,
  `ucTypedPushGame_compSim_indistinguishableWithin`: concrete pull-to-push step transfers lifting
  `ucGame` and `compSim` realizations over
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` using `ucPullBridgeFuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_repeatPushProbeEnv_of_zero_ext`,
  `eval_run_repeatPushProbeEnv_of_reply`,
  `eval_run_repeatPushProbeEnv_of_forward`, `eval_run_repeatPushProbeEnv_dummy`: exact two-sided
  fuel thresholds on `repeatPushProbeEnv q bZ` for adversaries answering `q` with zero external
  queries (including pure replies) (`ucPullBridgeFuel bZ 0`), after exactly one network query
  (`ucPullBridgeFuel bZ 1`), and for `UC.dummyAdversary` over every protocol
  (`ucPullBridgeFuel bZ 1`).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_pushProbeEnv_four`,
  `eval_run_typedPush_pushProbeEnv_five`,
  `eval_run_typedPush_pushProbeEnv_zero_ext_threshold`,
  `eval_run_typedPush_pushProbeEnv_two_ext_threshold`,
  `advantage_ucTypedPushGame_pushProbeEnv`,
  `not_ucTypedPushGame_indistinguishableWithin_four`: protocol-generic sharpness of the scheduler
  step threshold `ucPullBridgeFuel 1 1 = 5` against `UC.dummyAdversary` (timeout with probability
  `1` at `4` steps, completion from `5` steps on, and advantage `1` vs. `0`; caused by the
  scheduler timeout alone, not by a protocol attack), the `2`-vs.-`3` against `4`-vs.-`5`
  asymmetric threshold for zero-external-query adversaries, and the `6`-vs.-`7` against `4`-vs.-`5`
  asymmetric threshold for two-external-query adversaries.

## Interface lemmas

`eval_typedPushGame_true`, `eval_typedPushTimeoutGame_true`, `succProbability_exec_le_of_run_eq`,
`one_sub_le_advantage_exec_of_run_eq`, `advantage_typedPushGame_of_eval_run_eq_pure`,
`ucTypedPushGame_eq_ucGame`, `ucTypedPushSampled_eq_sampled`, `eval_exec_pushProbeEnv`,
`repeatPushProbeEnv_isQueryBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* Original concrete `Game.IndistinguishableWithin` infrastructure over `UC.TypedPush`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section GamesAndTruncation

variable {Node : Type} [DecidableEq Node] [FinEnum Node]
  {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Concrete Boolean game view of a fuel-bounded `TypedSystem` run (`exec S aux fuel`). -/
@[expose] noncomputable def typedPushGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  (exec S aux fuel).eval

/-- Concrete timeout-indicator game: outputs `true` exactly when `run S aux fuel` remains undecided
(`none`). -/
@[expose] noncomputable def typedPushTimeoutGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$> run S aux fuel).eval

/-- Acceptance probability of `typedPushGame S aux fuel` equals `(run S aux fuel).eval (some true)`.
-/
@[simp, scoped grind =, typed_push_simps]
theorem eval_typedPushGame_true (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) :
    typedPushGame S aux fuel true = (run S aux fuel).eval (some true) := by
  rw [typedPushGame, eval_exec, PMF.map_apply, tsum_eq_single (some true)]
  · simp
  · rintro (_ | _ | _) hr <;> simp_all

/-- If `run` completes with the output distribution of a game `g` at some fuel `fuel₀`, then the
acceptance probability of `exec` at **every** fuel is at most that of `g`, since timeouts read as
`false`. -/
theorem succProbability_exec_le_of_run_eq (S : TypedSystem envSig nodeSig) (aux : List Bool)
    {fuel₀ : ℕ} {g : Game} (hrun : (run S aux fuel₀).eval = g.map some) (fuel : ℕ) :
    Game.succProbability (exec S aux fuel).eval ≤ Game.succProbability g := by
  have hstable := eval_run_eq_of_none_eq_zero S aux (fuel₀ := fuel₀)
    (by simp [hrun, PMF.map_apply]) (le_max_right fuel fuel₀)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  refine (eval_typedPushGame_true S aux fuel).trans_le
    ((eval_run_some_mono S aux (le_max_left fuel fuel₀) true).trans_eq ?_)
  rw [hstable, hrun, PMF.map_apply, tsum_eq_single true (fun _ hx => by simp [hx])]
  simp

/-- A run accepting with probability `1` has advantage at least `1 - b` over any run whose
acceptance probability is at most `b`. -/
theorem one_sub_le_advantage_exec_of_run_eq {Node₂ : Type} [DecidableEq Node₂] [FinEnum Node₂]
    {envSig₂ : PortSig} {nodeSig₂ : Node₂ → PortSig} {S : TypedSystem envSig nodeSig}
    {S₂ : TypedSystem envSig₂ nodeSig₂} {aux : List Bool} {fuel₁ fuel₂ : ℕ} {b : ℝ≥0}
    (hrun : (run S aux fuel₁).eval = PMF.pure (some true))
    (hb : Game.succProbability (exec S₂ aux fuel₂).eval ≤ b) :
    1 - b ≤ Game.advantage (exec S aux fuel₁).eval (exec S₂ aux fuel₂).eval := by
  rw [eval_exec S, hrun, PMF.pure_map, Option.getD_some, Game.advantage_pure_true_left,
    Game.failProbability_eq]
  exact tsub_le_tsub_left hb 1

/-- Timeout probability of `typedPushTimeoutGame S aux fuel` equals `(run S aux fuel).eval none`. -/
@[simp, scoped grind =, typed_push_simps]
theorem eval_typedPushTimeoutGame_true (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) :
    typedPushTimeoutGame S aux fuel true = (run S aux fuel).eval none := by
  rw [typedPushTimeoutGame, ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
  · simp
  · rintro (_ | _) hr <;> simp_all

private theorem advantage_le_of_timeout_bound {S : TypedSystem envSig nodeSig}
    {aux : List Bool} {n : ℕ} {G : Game} {bound : ℝ≥0}
    (h1 : typedPushGame S aux n true ≤ G true + (run S aux n).eval none)
    (h2 : G true ≤ typedPushGame S aux n true + (run S aux n).eval none)
    (hsucc : Game.succProbability (typedPushTimeoutGame S aux n) ≤ bound) :
    Game.advantage (typedPushGame S aux n) G ≤ bound := by
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top ((run S aux n).eval) none)]
  exact NNReal.coe_le_coe.mpr hsucc

/-- **Concrete two-fuel truncation bound**: enlarging fuel along `f` on admissible queries
(`∀ n r aux, Within n r aux → n ≤ f n`) shifts `typedPushGame S` by at most the timeout bound
`tail n r` across arbitrary `{Resource : Type*}` and `Within`. -/
theorem typedPush_fuel_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (S : TypedSystem envSig nodeSig) (f : ℕ → ℕ)
    (hf : ∀ n r aux, Within n r aux → n ≤ f n)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S)
      (fun aux n => typedPushGame S aux (f n)) Within tail := by
  intro n r aux hw
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact (eval_run_some_mono S aux (hf n r aux hw) true).trans le_self_add
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact eval_run_some_le_add_none S aux (hf n r aux hw) true

/-- Two runs with deterministic outcomes `o₁` and `o₂` have `typedPushGame` advantage `0` when the
outcomes decide the same bit (reading a timeout as `false`) and `1` otherwise. -/
theorem advantage_typedPushGame_of_eval_run_eq_pure {Node₂ : Type} [DecidableEq Node₂]
    [FinEnum Node₂] {envSig₂ : PortSig} {nodeSig₂ : Node₂ → PortSig}
    {S₁ : TypedSystem envSig nodeSig} {S₂ : TypedSystem envSig₂ nodeSig₂} {aux : List Bool}
    {fuel₁ fuel₂ : ℕ} {o₁ o₂ : Option Bool} (h₁ : (run S₁ aux fuel₁).eval = PMF.pure o₁)
    (h₂ : (run S₂ aux fuel₂).eval = PMF.pure o₂) :
    Game.advantage (typedPushGame S₁ aux fuel₁) (typedPushGame S₂ aux fuel₂) =
      if o₁.getD false = o₂.getD false then 0 else 1 := by
  rw [typedPushGame, typedPushGame, eval_exec, eval_exec, h₁, h₂, PMF.pure_map, PMF.pure_map]
  split_ifs with h
  · rw [h, Game.advantage_self]
  · exact Game.advantage_pure_of_ne h

end GamesAndTruncation

section ReindexingConcrete

/-- **Concrete node-reindexing invariance**: transport along `e : Node₁ ≃ Node₂` has exact zero
distinguishing advantage for any `{Resource : Type*}` and `Within`. -/
theorem typedPush_reindexSystem_indistinguishableWithin
    {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
    [DecidableEq Node₂] [FinEnum Node₂] {Resource : Type*}
    {envSig : PortSig} {nodeSig : Node₁ → PortSig}
    (e : Node₁ ≃ Node₂) (S : TypedSystem envSig nodeSig)
    (Within : ℕ → Resource → List Bool → Prop) :
    Game.IndistinguishableWithin (typedPushGame (reindexSystem e S)) (typedPushGame S)
      Within (fun _ _ => 0) := by
  intro n _ aux _
  simp only [typedPushGame, eval_exec_reindexSystem, Game.advantage_self, le_rfl]

end ReindexingConcrete

section BurstSimulationConcrete

variable {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
  [DecidableEq Node₂] [FinEnum Node₂]
  {eSig₁ : PortSig} {nSig₁ : Node₁ → PortSig}
  {eSig₂ : PortSig} {nSig₂ : Node₂ → PortSig}

/-- **Concrete `k`-burst simulation transfer**: a coupled `BurstSim S₁ S₂ k` induces
`Game.IndistinguishableWithin` between `S₁` at `n` steps and `S₂` at `k * n` steps with loss bounded
by `tail n r` across any `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_indistinguishableWithin {Resource : Type*} {k : ℕ}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (bs : BurstSim S₁ S₂ k)
    (hInit : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S₁) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S₁)
      (fun aux n => typedPushGame S₂ aux (k * n)) Within tail := by
  intro n r aux hw
  have hburst := eval_run_burst_le bs aux (hInit n r aux hw)
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm k n]
    exact (hburst.1 n true).trans le_self_add
  · rcases k with _ | k
    · rw [eval_typedPushGame_true, Nat.zero_mul, eval_run_zero]
      simp
    · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm (k + 1) n]
      have hle_mul : n ≤ n * (k + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos k)
      exact (hburst.2 (n * (k + 1)) true).trans (eval_run_some_le_add_none S₁ aux hle_mul true)

/-- **Factor-`1` concrete equivalence**: a `BurstSim S₁ S₂ 1` yields zero distinguishing error at
equal step budgets for arbitrary `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_one_indistinguishableWithin {Resource : Type*}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {Within : ℕ → Resource → List Bool → Prop}
    (bs : BurstSim S₁ S₂ 1)
    (hInit : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval) :
    Game.IndistinguishableWithin (typedPushGame S₁) (typedPushGame S₂)
      Within (fun _ _ => 0) := by
  intro n r aux hw
  simp only [typedPushGame, eval_exec, eval_run_burst_eq_of_one bs aux n (hInit n r aux hw),
    Game.advantage_self, le_rfl]

end BurstSimulationConcrete

section PullToPushConcrete

/-- Concrete `Game` adapter for `ucTypedPushSystem π A` from
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`. -/
@[expose] noncomputable def ucTypedPushGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    (test : UCTest m In Out AdvQ AdvR) (κ : ℕ) : Game :=
  typedPushGame (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test.aux)

/-- Pointwise pull-to-push game equality under external query bounds `bZ`, `tA` and sufficient
scheduler fuel `ucPullBridgeFuel bZ tA ≤ fuel κ test.aux`. -/
theorem ucTypedPushGame_eq_ucGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) {κ bZ tA : ℕ}
    {test : UCTest m In Out AdvQ AdvR}
    (hZ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    ucTypedPushGame π A fuel test κ = ucGame π A test κ :=
  eval_exec_ucTypedPushSystem π A test.corrupted test.env κ test.aux hZ hA hfuel

/-- Auxiliary-averaged `Game` view of `ucTypedPushSystem`, matching `UC.Computational.sampled`. -/
noncomputable abbrev ucTypedPushSampled {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z : UC.Environment m In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) : Game :=
  UC.Computational.sampled (fun κ' aux => exec (ucTypedPushSystem π A C Z κ') aux (fuel κ' aux))
    draw κ

/-- `ucTypedPushSampled` equals `UC.Computational.sampled` once fuel meets `ucPullBridgeFuel` on
every auxiliary input in `(draw κ).eval.support`. -/
theorem ucTypedPushSampled_eq_sampled {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z : UC.Environment m In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) {κ tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hsuff : ∀ aux ∈ (draw κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ aux) bZ ∧ ucPullBridgeFuel bZ tA ≤ fuel κ aux) :
    ucTypedPushSampled π A C Z fuel draw κ = UC.Computational.sampled (UC.exec π A C Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux haux => by
    obtain ⟨bZ, hZ, hfuel⟩ := hsuff aux haux
    exact eval_exec_ucTypedPushSystem π A C Z κ aux hZ hA hfuel

/-- Zero-error `Game.IndistinguishableWithin` equivalence between `ucTypedPushGame` and `ucGame`
over any `{Resource : Type*}` and `Within` whenever every admissible test admits external query
bounds `bZ`, `tA` meeting `ucPullBridgeFuel bZ tA ≤ fuel κ test.aux`. -/
theorem ucTypedPushGame_indistinguishableWithin_ucGame {m : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA) ∧
        ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfuel⟩ := hsuff κ r test hw
  rw [ucTypedPushGame_eq_ucGame π A fuel hZ hA hfuel, Game.advantage_self]

/-- Transfer any concrete `ucGame` security theorem over arbitrary `{Resource : Type*}` and
`Within` into `ucTypedPushGame` whenever every admissible test meets the pull-to-push external
query and step-budget thresholds for `(A, fuel₁)` and `(S, fuel₂)`. -/
theorem ucTypedPushGame_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary m In Out NetQ₂ NetR₂ AdvQ AdvR}
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within ε)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff₁ : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA) ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux)
    (hsuff₂ : ∀ κ r test, Within κ r test →
      ∃ bZ tS, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((S κ test.corrupted).handle q).run s) tS) ∧
        ucPullBridgeFuel bZ tS ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁) (ucTypedPushGame φ S fuel₂)
      Within ε := by
  have h1 := ucTypedPushGame_indistinguishableWithin_ucGame π A fuel₁ hsuff₁
  have h2 := (ucTypedPushGame_indistinguishableWithin_ucGame φ S fuel₂ hsuff₂).symm
  simpa only [zero_add, add_zero] using (h1.trans hEm).trans h2

/-- Concrete black-box dummy-to-general pull-to-push compiler lifting `compSim S_D A` into
`ucTypedPushGame` over arbitrary `{Resource : Type*}` and `Within`, preserving `r : Resource`
dependence in `bZ κ r` and the absorbed concrete error bound. -/
theorem ucTypedPushGame_compSim_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {S_D : UC.Adversary m (UC.RoutedNetQ m In NetQ₁) (UC.RoutedNetR Out NetR₁)
      (UC.RoutedNetQ m In NetQ₂) (UC.RoutedNetR Out NetR₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (ucCompSimBound (qD κ) (qA κ)) ≤ fuel₂ κ test.aux) :
    (∀ κ C, ((UC.compSim S_D A) κ C).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
        (ucTypedPushGame φ (UC.compSim S_D A) fuel₂)
        Within (fun κ r => ε κ (ucAbsorbBound (bZ κ r) (qA κ))) := by
  have hcomp := compSim_indistinguishableWithin hSD hReal A hA
  have hmk {N R : Type} (B : UC.ExecAdversary m In Out N R AdvQ AdvR) {qB : ℕ → ℕ}
      (hB : ∀ κ C, (B κ C).IsBounded (qB κ)) {f : ℕ → List Bool → ℕ}
      (hf : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qB κ) ≤ f κ test.aux) :
      ∀ κ r test, Within κ r test →
        ∃ b t, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
          (∀ q s, ProbOracleComp.IsQueryBounded (((B κ test.corrupted).handle q).run s) t) ∧
          ucPullBridgeFuel b t ≤ f κ test.aux := fun κ r test hw =>
    ⟨bZ κ r, qB κ, (hZ κ r test hw).of_le fun q => by cases q <;> simp,
      fun q s => ((hB κ test.corrupted).2 q s).of_le fun q' => by cases q' <;> simp,
      hf κ r test hw⟩
  exact ⟨hcomp.1, ucTypedPushGame_indistinguishableWithin (hcomp.2.of_within bZ hZ)
    (hmk A hA hfuel₁) (hmk (UC.compSim S_D A) hcomp.1 hfuel₂)⟩

end PullToPushConcrete

/-! ### Fuel-timeout sharpness at `ucPullBridgeFuel bZ 0` and `ucPullBridgeFuel bZ 1` -/

section PullBridgeSharpness

variable {n : ℕ} {In Out NetQ NetR : Type}

/-- The environment that makes the single adversary-port query `q` and then outputs `true`. -/
@[expose] def pushProbeEnv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) :
    UC.Environment n In Out AdvQ AdvR :=
  fun _ _ => (fun _ => true) <$> queryAdv q

/-- The environment that makes `bZ` copies of the adversary-port query `q` and then outputs
`true`. -/
@[expose] def repeatPushProbeEnv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) :
    ℕ → UC.Environment n In Out AdvQ AdvR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => queryAdv q >>= fun _ => repeatPushProbeEnv q k κ z

/-- `repeatPushProbeEnv q bZ` makes at most `bZ` total calls (all external queries). -/
theorem repeatPushProbeEnv_isQueryBounded {AdvQ AdvR : Type} (q : AdvQ) (bZ κ : ℕ)
    (z : List Bool) : OracleComp.IsQueryBounded
      (repeatPushProbeEnv (n := n) (In := In) (Out := Out) (AdvR := AdvR) q bZ κ z) bZ := by
  induction bZ with
  | zero => exact .pure true 0
  | succ _ ih =>
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (Nat.add_comm 1 _).le

section Repeat

variable {AdvQ AdvR : Type} (π : UC.Protocol n In Out NetQ NetR)
  (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n)) (q : AdvQ) (κ : ℕ)
  (z : List Bool) (bZ : ℕ)

private theorem eval_run_repeat_of_round (c : ℕ) (Inv : (A κ C).State → (π κ C).State → Prop)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support, Inv sA sP)
    (hround : let S := ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ
      ∀ (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
        (st : SystemState S) (sA : (A κ C).State),
        ts.output = none → ts.halted = ∅ → ts.token = .node .adv ⟨.advQuery, q⟩ →
        st.node .adv = .idle sA → Inv sA (st.node .proto) →
        ∀ x ∈ (runFrom S c ts st).eval.support, x.1.output = none ∧ x.1.halted = ∅ ∧
          x.2.env = st.env ∧ (∃ r, x.1.token = .env (.deliver ⟨.advReply, r⟩)) ∧
          ∃ sA', x.2.node .adv = .idle sA' ∧ Inv sA' (x.2.node .proto)) :
    (∀ f, f < (c + 1) * bZ + 1 →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, (c + 1) * bZ + 1 ≤ f →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval =
          PMF.pure (some true)) := by
  let S := ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ
  have hloop (done : Bool) (k : ℕ) : ∀ (ts : SchedulerState _ _) (st : SystemState S) d sA,
      ts.output = none → ts.halted = ∅ → ts.token = .env d →
      S.env.handle d st.env = ucEnvAction <$> UC.advance (repeatPushProbeEnv q k κ z) →
      st.node .adv = .idle sA → Inv sA (st.node .proto) →
      (runFrom S ((c + 1) * k + done.toNat) ts st).eval.map (fun x => x.1.output) =
        PMF.pure (if done then some true else none) := by
    induction k with
    | zero =>
      intro ts st d _ ho _ ht hE _ _
      cases done with
      | false => simp [runFrom_zero, ho]
      | true =>
        rw [Nat.mul_zero, Nat.zero_add, Bool.toNat_true, runFrom_succ_env_of_pure S 0 ho ht hE,
          runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | succ k ih =>
      intro ts st d sA ho hh ht hE hA hI
      let e' : S.env.State := some ⟨.inr q, fun _ => repeatPushProbeEnv q k κ z⟩
      rw [show (c + 1) * (k + 1) + done.toNat = (c + ((c + 1) * k + done.toNat)) + 1 by ring,
        runFrom_succ_env_of_pure S _ (out := .emit .advQuery q) (e' := e') ho ht hE, runFrom_add,
        ProbComp.eval_bind, PMF.map_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
      obtain ⟨ho', hh', he', ⟨r, ht'⟩, sA', hA', hI'⟩ :=
        hround (ts.stepEnv S.wiring (.emit .advQuery q)) { st with env := e' } sA
          ho (by simp [hh]) rfl hA hI x hx
      exact ih x.1 x.2 _ sA' ho' hh' ht' ((congrArg _ he').trans rfl) hA' hI'
  have hat (done : Bool) : (run S z ((c + 1) * bZ + done.toNat)).eval =
      PMF.pure (if done then some true else none) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, hsA, sP, hsP, rfl⟩
    exact hloop done bZ (SchedulerState.initial z) _ (.start z) sA rfl rfl rfl rfl rfl
      (hinit sA hsA sP hsP)
  exact ⟨fun f hf => eval_run_eq_pure_none_of_le S z (Nat.le_of_lt_succ hf) (hat false),
    fun f hf => (eval_run_eq_of_none_eq_zero S z (fuel₀ := (c + 1) * bZ + 1)
      (by simp [show (run S z ((c + 1) * bZ + 1)).eval = PMF.pure (some true) from hat true])
      hf).trans (hat true)⟩

/-- **Exact fuel threshold for zero-external-query probes**: when `A` answers `q` in every state
with `0` external queries (possibly drawing private coins), `repeatPushProbeEnv q bZ` times out with
probability `1` below `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` steps and outputs `true` from there on,
for every `π`. -/
theorem eval_run_repeatPushProbeEnv_of_zero_ext
    (hA : ∀ sA, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run sA) 0) :
    (∀ f, f < ucPullBridgeFuel bZ 0 →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval =
          PMF.pure (some true)) := by
  have hf : ucPullBridgeFuel bZ 0 = (1 + 1) * bZ + 1 := by rw [ucPullBridgeFuel, Nat.mul_one]
  rw [hf]
  refine eval_run_repeat_of_round π A C q κ z bZ 1 (fun _ _ => True) (fun _ _ _ _ => trivial)
    fun ts st sA ho hh ht hidle _ x hx => ?_
  let S := ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ
  rw [runFrom_succ_node S 0 ho ht (by simp [hh]), ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hstep {p : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State)} (hp : ProbOracleComp.IsQueryBounded p 0) :
      ∀ y ∈ (ucAdvAction (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (AdvQ := AdvQ) (AdvR := AdvR) <$> UC.advance p).eval.support,
        ∃ r sA', y = (.emit .advReply r, .idle sA') := by
    induction p using OracleComp.induction with
    | pure res => exact fun y hy' => ⟨res.1, res.2, by
        simpa [UC.advance_pure, ucAdvAction, map_pure, ProbComp.eval_pure] using hy'⟩
    | query_bind u _ ihp =>
      refine fun y hy' => match u with
      | .inl _ => by
        rw [UC.advance_sample, map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy'
        obtain ⟨a, _, ha⟩ := hy'
        exact ihp a ((OracleComp.IsCostBounded.liftBind_iff.mp hp).2 a) y ha
      | .inr _ => absurd (OracleComp.IsCostBounded.liftBind_iff.mp hp).1 (by simp)
  obtain ⟨r, sA', rfl⟩ := hstep (hA sA) y (by rwa [hidle] at hy)
  rw [runFrom_zero, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hxy
  subst hxy
  exact ⟨ho, by simp [hh], rfl, ⟨r, rfl⟩, sA', SystemState.updateNode_node_self _ _ _, trivial⟩

/-- **Exact fuel threshold for directly answered probes**: when `A` answers `q` in every state
without a network query, `repeatPushProbeEnv q bZ` times out with probability `1` below
`ucPullBridgeFuel bZ 0 = 2 * bZ + 1` steps and outputs `true` from there on, for every `π`. -/
theorem eval_run_repeatPushProbeEnv_of_reply
    (hA : ∀ sA, ∃ r sA', ((A κ C).handle q).run sA = pure (r, sA')) :
    (∀ f, f < ucPullBridgeFuel bZ 0 →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval =
          PMF.pure (some true)) :=
  eval_run_repeatPushProbeEnv_of_zero_ext π A C q κ z bZ fun sA =>
    let ⟨_, _, hr⟩ := hA sA
    hr ▸ .pure _ 0

/-- **Exact fuel threshold for singly forwarded probes**: when, along an invariant `Inv` of the
adversary and protocol states, `A` answers `q` after exactly one network query, the environment
`repeatPushProbeEnv q bZ` times out with probability `1` below `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`
steps and outputs `true` from there on. -/
theorem eval_run_repeatPushProbeEnv_of_forward (Inv : (A κ C).State → (π κ C).State → Prop)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support, Inv sA sP)
    (hround : ∀ sA sP, Inv sA sP → ∃ rq kA,
      ((A κ C).handle q).run sA = UC.queryNet rq >>= kA ∧
        ∀ y ∈ (Machine.closeProgram
          (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support,
          ∃ r sA', kA y.1 = pure (r, sA') ∧ Inv sA' y.2) :
    (∀ f, f < ucPullBridgeFuel bZ 1 →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f →
        (run (ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ) z f).eval =
          PMF.pure (some true)) := by
  have hf : ucPullBridgeFuel bZ 1 = (3 + 1) * bZ + 1 := by
    rw [ucPullBridgeFuel]
    omega
  rw [hf]
  refine eval_run_repeat_of_round π A C q κ z bZ 3 Inv hinit
    fun ts st sA ho hh ht hidle hI x hx => ?_
  let S := ucTypedPushSystem π A C (repeatPushProbeEnv q bZ) κ
  obtain ⟨rq, kA, h1, h2⟩ := hround sA _ hI
  let ts₁ := ts.stepNode S.wiring .adv (.emit .netQuery rq)
  let s₁ : (S.comp .adv).State := .waiting kA
  let st₁ : SystemState S := st.updateNode .adv s₁
  have hA₁ : (S.comp .adv).handle ⟨.advQuery, q⟩ (st.node .adv) =
      pure (.emit .netQuery rq, s₁) :=
    (congrArg _ hidle).trans (congrArg (fun p => ucAdvAction <$> UC.advance p) h1)
  let p (sP : (S.comp .proto).State) :
      ProbComp (UC.RoutedNetR Out NetR × (S.comp .proto).State) :=
    Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)
  have hP (sP : (S.comp .proto).State) : (S.comp .proto).handle ⟨.netQuery, rq⟩ sP =
      (p sP >>= fun y => pure (.emit .netReply y.1, y.2)) := rfl
  rw [runFrom_succ_node_of_pure S 2 ho ht (by simp [hh]) hA₁,
    runFrom_succ_node S 1 (ts := ts₁) (i := .proto) (input := ⟨.netQuery, rq⟩) ho rfl
      (by simp [ts₁, hh]),
    SystemState.updateNode_node_ne _ (by decide : PushRole.proto ≠ .adv), hP, bind_assoc,
    ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨r, sA', hr, hI'⟩ := h2 y hy
  let ts₂ := ts₁.stepNode S.wiring .proto (.emit .netReply y.1)
  let st₂ : SystemState S := st₁.updateNode .proto y.2
  have hA₂ : (S.comp .adv).handle ⟨.netReply, y.1⟩ (st₂.node .adv) =
      pure (.emit .advReply r, .idle sA') :=
    (congrArg _ ((SystemState.updateNode_node_ne st₁ (by decide) _).trans
      (SystemState.updateNode_node_self _ _ _))).trans
      (congrArg (fun p => ucAdvAction <$> UC.advance p) hr)
  rw [pure_bind, runFrom_succ_node_of_pure S 0 (ts := ts₂) (st := st₂) (i := .adv)
      (input := ⟨.netReply, y.1⟩) ho rfl (by simp [ts₂, ts₁, hh]) hA₂,
    runFrom_zero, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hxy
  subst hxy
  exact ⟨ho, by simp [ts₂, ts₁, hh], rfl, ⟨r, rfl⟩, sA', SystemState.updateNode_node_self _ _ _,
    Eq.mpr (congrArg (Inv sA') ((SystemState.updateNode_node_ne st₂ (by decide) _).trans
      (SystemState.updateNode_node_self st₁ .proto y.2))) hI'⟩

end Repeat

/-- **Exact fuel threshold under the dummy adversary**: for every protocol `π`, corruption set `C`,
and query `q`, `repeatPushProbeEnv q bZ` times out with probability `1` below
`ucPullBridgeFuel bZ 1 = 4 * bZ + 1` steps and outputs `true` from there on. -/
theorem eval_run_repeatPushProbeEnv_dummy (π : UC.Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    (∀ f, f < ucPullBridgeFuel bZ 1 →
        (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C (repeatPushProbeEnv q bZ) κ) z
          f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f →
        (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C (repeatPushProbeEnv q bZ) κ) z
          f).eval = PMF.pure (some true)) :=
  eval_run_repeatPushProbeEnv_of_forward π (UC.dummyAdversary n _ _) C q κ z bZ (fun _ _ => True)
    (fun _ _ _ _ => trivial) fun _ _ _ => ⟨q, fun r => pure (r, ()), rfl,
      fun _ _ => ⟨_, _, rfl, trivial⟩⟩

/-- Against the dummy adversary, `pushProbeEnv q` always times out at `4` scheduler steps, one below
`ucPullBridgeFuel 1 1 = 5`, for every protocol. -/
theorem eval_run_typedPush_pushProbeEnv_four (π : UC.Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C (pushProbeEnv q) κ) z 4).eval =
      PMF.pure none :=
  (eval_run_repeatPushProbeEnv_dummy π C q κ z 1).1 4 (by decide)

/-- Every pull-model execution of `pushProbeEnv q` outputs `true`. -/
theorem eval_exec_pushProbeEnv {AdvQ AdvR : Type} (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n)) (q : AdvQ)
    (κ : ℕ) (z : List Bool) :
    (UC.exec π A C (pushProbeEnv q) κ z).eval = PMF.pure true := by
  rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  rw [pushProbeEnv, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
  exact PMF.map_const _ _

/-- Against the dummy adversary, `pushProbeEnv q` completes with output `true` from `5` scheduler
steps on. -/
theorem eval_run_typedPush_pushProbeEnv_five (π : UC.Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hf : 5 ≤ fuel) :
    (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C (pushProbeEnv q) κ) z fuel).eval =
      PMF.pure (some true) :=
  (eval_run_repeatPushProbeEnv_dummy π C q κ z 1).2 fuel hf

/-- **Asymmetric `pushProbeEnv` threshold against a zero-external-query adversary:** for every
protocol `π`, ideal protocol `φ`, corruption set `C`, query `q`, and adversary `Sim` whose handle
emits `0` external queries in every state at `(κ, C)`, the `Sim` run on `pushProbeEnv q` times out
for every `fuel ≤ 2` and outputs `some true` from `3 = ucPullBridgeFuel 1 0` on, while the
`UC.dummyAdversary` run times out for `fuel ≤ 4` and outputs `some true` from `5` on. Thus for
every `3 ≤ fuel₂`, the advantage is `1` when `fuel₁ ≤ 4` and `0` otherwise; the gap is a scheduler
timeout, not a protocol attack. -/
theorem eval_run_typedPush_pushProbeEnv_zero_ext_threshold {NetQ₂ NetR₂ : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (Sim : UC.ExecAdversary n In Out NetQ₂ NetR₂
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool)
    (hS : ∀ q' s, ProbOracleComp.IsQueryBounded (((Sim κ C).handle q').run s) 0) :
    let real := ucTypedPushSystem π (UC.dummyAdversary n _ _) C (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem φ Sim C (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (exec real z fuel₁).eval (exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  obtain ⟨hlo, hhi⟩ := eval_run_repeatPushProbeEnv_of_zero_ext φ Sim C q κ z 1 (hS q)
  refine ⟨fun f hf => hlo f (by simpa [ucPullBridgeFuel] using Nat.lt_succ_of_le hf),
    fun f hf => hhi f (by simpa [ucPullBridgeFuel] using hf), fun fuel₁ fuel₂ hf₂ => ?_⟩
  have h2 : (run ideal z fuel₂).eval = PMF.pure (some true) :=
    hhi fuel₂ (by simpa [ucPullBridgeFuel] using hf₂)
  rw [← typedPushGame, ← typedPushGame]
  split_ifs with hf₁
  · rw [advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_eq_pure_none_of_le real z hf₁ (eval_run_typedPush_pushProbeEnv_four π C q κ z)) h2]
    simp
  · rw [advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five π C q κ z (fuel := fuel₁) (by omega)) h2]
    simp

/-- **Asymmetric `pushProbeEnv` threshold against a two-external-query adversary:** when `Sim`
answers `q` from every initial `(sA, sP)` by issuing two sequential network queries handled purely
by `φ`, the `Sim` run times out for every `fuel ≤ 6` and outputs `some true` from `7` on, while the
`UC.dummyAdversary` run outputs `some true` from `5` on. The advantage is `0` when both or neither
complete (`5 ≤ fuel₁ ↔ 7 ≤ fuel₂`) and `1` otherwise; this is a scheduler timeout, not an attack. -/
theorem eval_run_typedPush_pushProbeEnv_two_ext_threshold {NetQ₂ NetR₂ : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (Sim : UC.ExecAdversary n In Out NetQ₂ NetR₂
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool)
    (hstep : ∀ sA ∈ (Sim κ C).init.eval.support, ∀ sP ∈ (φ κ C).init.eval.support,
      ∃ (q₁ : UC.RoutedNetQ n In NetQ₂) (r₁ : UC.RoutedNetR Out NetR₂) (sP₁ : (φ κ C).State)
        (q₂ : UC.RoutedNetR Out NetR₂ → UC.RoutedNetQ n In NetQ₂)
        (r₂ : UC.RoutedNetR Out NetR₂) (sP₂ : (φ κ C).State)
        (k : UC.RoutedNetR Out NetR₂ → UC.RoutedNetR Out NetR₂ →
          UC.RoutedNetR Out NetR × (Sim κ C).State),
        ((Sim κ C).handle q).run sA =
          (UC.queryNet q₁ >>= fun a₁ => UC.queryNet (q₂ a₁) >>= fun a₂ => pure (k a₁ a₂)) ∧
        (ucProtoComp φ κ C).handle ⟨.netQuery, q₁⟩ sP = pure (.emit .netReply r₁, sP₁) ∧
        (ucProtoComp φ κ C).handle ⟨.netQuery, q₂ r₁⟩ sP₁ = pure (.emit .netReply r₂, sP₂)) :
    let real := ucTypedPushSystem π (UC.dummyAdversary n _ _) C (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem φ Sim C (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂,
        Game.advantage (exec real z fuel₁).eval (exec ideal z fuel₂).eval =
          if (5 ≤ fuel₁ ↔ 7 ≤ fuel₂) then 0 else 1) := by
  intro real ideal
  have hi (done : Bool) : (run ideal z (done.toNat + 6)).eval =
      PMF.pure (if done then some true else none) := by
    refine eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP hsP => ?_
    obtain ⟨q₁, r₁, sP₁, q₂, r₂, sP₂, k, hA, hp₁, hp₂⟩ := hstep sA hsA sP hsP
    have hadv : (ucAdvComp Sim κ C).handle ⟨.advQuery, q⟩ (.idle sA) =
        pure (.emit .netQuery q₁, .waiting _) :=
      (congrArg (fun p => ucAdvAction <$> UC.advance p) hA).trans rfl
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_env_ucSysState rfl rfl rfl,
      runFrom_adv_ucSysState rfl rfl (hne _) hadv,
      runFrom_proto_ucSysState rfl rfl (hne _) hp₁,
      runFrom_adv_ucSysState rfl rfl (hne _) rfl,
      runFrom_proto_ucSysState rfl rfl (hne _) hp₂,
      runFrom_adv_ucSysState rfl rfl (hne _) rfl]
    cases done with
    | false =>
      rw [Bool.toNat_false, runFrom_zero, map_pure, ProbComp.eval_pure]
      rfl
    | true =>
      rw [Bool.toNat_true, runFrom_env_ucSysState rfl rfl rfl, runFrom_zero, map_pure,
        ProbComp.eval_pure]
      rfl
  have h7 : (run ideal z 7).eval = PMF.pure (some true) := hi true
  have hilo (fuel) (hf : fuel ≤ 6) := eval_run_eq_pure_none_of_le ideal z hf (hi false)
  have hihi (fuel) (hf : 7 ≤ fuel) :=
    (eval_run_eq_of_none_eq_zero ideal z (by simp [h7]) hf).trans h7
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ => ?_⟩
  have hr : (run real z fuel₁).eval = PMF.pure (if 5 ≤ fuel₁ then some true else none) := by
    split_ifs with h1
    · exact eval_run_typedPush_pushProbeEnv_five π C q κ z h1
    · exact eval_run_eq_pure_none_of_le real z (by omega)
        (eval_run_typedPush_pushProbeEnv_four π C q κ z)
  have hi' : (run ideal z fuel₂).eval = PMF.pure (if 7 ≤ fuel₂ then some true else none) := by
    split_ifs with h2
    · exact hihi fuel₂ h2
    · exact hilo fuel₂ (by omega)
  refine (advantage_typedPushGame_of_eval_run_eq_pure hr hi').trans ?_
  by_cases h1 : 5 ≤ fuel₁ <;> by_cases h2 : 7 ≤ fuel₂ <;> simp [h1, h2]

/-- The step budget `ucPullBridgeFuel 1 1 = 5` is sharp for every protocol `π`: against every
pull-model ideal execution, `pushProbeEnv q` has advantage `1` at `4` steps and `0` at `5`. The gap
at `4` steps is caused by the scheduler timeout alone, not by a protocol attack. -/
theorem advantage_ucTypedPushGame_pushProbeEnv {NetQ₂ NetR₂ : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (Sim : UC.ExecAdversary n In Out NetQ₂ NetR₂
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) :
    Game.advantage
        (ucTypedPushGame π (UC.dummyAdversary n _ _) (fun _ _ => 4) ⟨C, pushProbeEnv q, z⟩ κ)
        (ucGame φ Sim ⟨C, pushProbeEnv q, z⟩ κ) = 1 ∧
      Game.advantage
        (ucTypedPushGame π (UC.dummyAdversary n _ _) (fun _ _ => 5) ⟨C, pushProbeEnv q, z⟩ κ)
        (ucGame φ Sim ⟨C, pushProbeEnv q, z⟩ κ) = 0 := by
  simp only [ucTypedPushGame, typedPushGame, exec, ProbComp.eval_map, ucGame,
    eval_exec_pushProbeEnv, eval_run_typedPush_pushProbeEnv_four,
    eval_run_typedPush_pushProbeEnv_five _ _ _ _ _ le_rfl, PMF.pure_map, Option.getD_none,
    Option.getD_some, Game.advantage_self, and_true]
  exact Game.advantage_pure_of_ne (by decide)

/-- One scheduler step below `ucPullBridgeFuel 1 1`, no error `ε < 1` is achievable on any class
admitting `pushProbeEnv q`, for any protocol `π`, ideal protocol `φ`, and simulator `Sim`. -/
theorem not_ucTypedPushGame_indistinguishableWithin_four {NetQ₂ NetR₂ : Type} {Resource : Type*}
    (π : UC.Protocol n In Out NetQ NetR)
    (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (Sim : UC.ExecAdversary n In Out NetQ₂ NetR₂
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    {Within : ℕ → Resource →
      UCTest n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {C : Finset (Fin n)} {q : UC.RoutedNetQ n In NetQ} {z : List Bool}
    (hW : Within κ r ⟨C, pushProbeEnv q, z⟩) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame π (UC.dummyAdversary n _ _) fun _ _ => 4)
        (ucGame φ Sim) Within ε := fun h =>
  (((advantage_ucTypedPushGame_pushProbeEnv π φ Sim C q κ z).1.symm.le.trans
    (h κ r _ hW)).trans_lt hε).false

end PullBridgeSharpness

end Cslib.Crypto.Protocols.UC.TypedPush
