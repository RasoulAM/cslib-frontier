/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.MixedStrategy
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted Payoff Streams and Finite-State Stationary Markov Decision Processes

Shared discounted-reward and finite-state stationary Markov decision process (MDP) infrastructure
used by both reinforcement learning (`ValueIteration`) and repeated-game reputation models
(`CslibFrontier.GameTheory.Reputation.RepeatedPD` and
`CslibFrontier.GameTheory.Reputation.WhitewashingWelfare`).

## Model

A `StationaryMDP S P A` models a decision maker over finite state space `S` and action space `A`
with an i.i.d. observed exogenous/partner type `p : P` drawn each period from the probability
vector `partnerDist : P → ℝ`: at state `s` and observed type `p`, choosing action `a : A` yields
bounded expected stage payoff `stagePayoff s p a` (bounded in absolute value by `payoffBound`) and
transitions to `s' : S` with probability `nextDist s p a s'`. Ordinary finite MDPs without a
partner type are embedded as singleton-partner MDPs `StationaryMDP S Unit A` via
`StationaryMDP.ofOrdinary`.

Both the normalized discounted average payoff `discountedPayoff γ u = (1 - γ) * ∑' t, γ ^ t * u t`
([FriedmanResnickSami2007, §27.2, p. 681]) and the standard unnormalized discounted sum
`discountedSum γ u = ∑' t, γ ^ t * u t` ([MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.3,
p. 382]) are provided, together with their exact scaling bridge for `γ < 1`.

Policies `MDPPolicy S P A` are deterministic and history-dependent (`List (S × P) → S → P → A`),
with `stationaryPolicy` lifting stationary Markov decision rules `S → P → A`.

## Main definitions

* `Cslib.MachineLearning.ReinforcementLearning.discountedSum`, `discountedPayoff`: unnormalized
  and normalized infinite-horizon discounted payoff streams.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP`, `StationaryMDP.ofOrdinary`:
  finite-state stationary MDPs with observed partner types and ordinary singleton-partner MDPs.
* `Cslib.MachineLearning.ReinforcementLearning.MDPPolicy`, `stationaryPolicy`: deterministic
  history-dependent and stationary policies.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.expectedStagePayoff`,
  `StationaryMDP.mdpContPayoff`, `StationaryMDP.unnormalizedContPayoff`: expected stage payoffs
  and normalized / unnormalized discounted continuation payoffs.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.bellmanVal`: normalized one-step
  Bellman value at `(s, p, a)` for continuation vector `V : S → ℝ`.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.IsOptimalPolicy`,
  `StationaryMDP.NoOneShotDevMDP`: subgame-perfect optimality over all deterministic
  history-dependent policies and absence of profitable one-shot deviations.

## Main results

* `Cslib.MachineLearning.ReinforcementLearning.discountedPayoff_const`: a constant stage payoff
  `c` has normalized discounted average payoff `c` ([FriedmanResnickSami2007, Exercise 27.1,
  p. 696]).
* `Cslib.MachineLearning.ReinforcementLearning.discountedSum_cons`, `discountedPayoff_cons`:
  one-step Bellman decompositions of bounded discounted streams.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.mdpContPayoff_bellman`: exact
  one-step Bellman decomposition of `mdpContPayoff` for any deterministic history-dependent policy.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.isOptimalPolicy_iff_noOneShotDev`:
  one-shot deviation principle for finite-state stationary MDPs.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.mdpContPayoff_stationary_eq`,
  `StationaryMDP.isOptimalPolicy_stationary_iff`: uniqueness of stationary Bellman evaluation
  values and the stationary one-shot optimality criterion.

## References

* [E. Friedman, P. Resnick, and R. Sami, *Manipulation-Resistant Reputation
  Systems*][FriedmanResnickSami2007]
* [M. Mohri, A. Rostamizadeh, and A. Talwalkar, *Foundations of Machine
  Learning*][MohriRostamizadehTalwalkar2018]
-/

public section

open Finset Cslib.GameTheory

namespace Cslib.MachineLearning.ReinforcementLearning

/-! ### Discounted payoff streams -/

/-- Unnormalized infinite-horizon discounted sum `∑_{t=0}^∞ γ^t u_t`
[MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.3, p. 382]. -/
noncomputable def discountedSum (γ : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * u t

/-- Normalized discounted average payoff `(1 - γ) * ∑_{t=0}^∞ γ^t u_t`
[FriedmanResnickSami2007, §27.2, p. 681]. -/
noncomputable def discountedPayoff (γ : ℝ) (u : ℕ → ℝ) : ℝ :=
  (1 - γ) * discountedSum γ u

/-- A bounded stream weighted by `γ ^ t` is summable for `0 ≤ γ < 1`. -/
theorem summable_pow_mul_of_bdd {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) : Summable fun t : ℕ => γ ^ t * u t := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left B) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hu t) (pow_nonneg hγ₀ t)

/-- `discountedPayoff` equals `(1 - γ)` times `discountedSum`. -/
theorem discountedPayoff_eq_mul_discountedSum (γ : ℝ) (u : ℕ → ℝ) :
    discountedPayoff γ u = (1 - γ) * discountedSum γ u := by
  rfl

/-- For `γ < 1`, `discountedSum` equals `discountedPayoff` divided by `1 - γ`. -/
theorem discountedSum_eq_discountedPayoff_div {γ : ℝ} (hγ₁ : γ < 1) (u : ℕ → ℝ) :
    discountedSum γ u = discountedPayoff γ u / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [discountedPayoff_eq_mul_discountedSum, mul_div_cancel_left₀ _ hne]

/-- **Exercise 27.1** ([FriedmanResnickSami2007, p. 696]): if the stage payoff is constant `c`,
then the normalized discounted average payoff equals `c`. -/
@[simp]
theorem discountedPayoff_const {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) :
    discountedPayoff γ (fun _ => c) = c := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [discountedPayoff, discountedSum, tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- One-step Bellman decomposition of `discountedSum` on bounded streams. -/
theorem discountedSum_cons {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) :
    discountedSum γ u = u 0 + γ * discountedSum γ (fun t => u (t + 1)) := by
  have hsum := summable_pow_mul_of_bdd hγ₀ hγ₁ hu
  have htail : (fun t : ℕ => γ ^ (t + 1) * u (t + 1)) = fun t => γ * (γ ^ t * u (t + 1)) :=
    funext fun _ => by ring
  rw [discountedSum, hsum.tsum_eq_zero_add, pow_zero, one_mul, htail, tsum_mul_left, discountedSum]

/-- One-step Bellman decomposition of `discountedPayoff` on bounded streams. -/
theorem discountedPayoff_cons {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) :
    discountedPayoff γ u = (1 - γ) * u 0 + γ * discountedPayoff γ (fun t => u (t + 1)) := by
  rw [discountedPayoff_eq_mul_discountedSum, discountedSum_cons hγ₀ hγ₁ hu,
    discountedPayoff_eq_mul_discountedSum]
  ring

/-- Pointwise comparison of bounded streams is preserved by `discountedPayoff`. -/
theorem discountedPayoff_le_of_forall_le {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u v : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (hv : ∀ t, |v t| ≤ B) (huv : ∀ t, u t ≤ v t) :
    discountedPayoff γ u ≤ discountedPayoff γ v :=
  mul_le_mul_of_nonneg_left
    ((summable_pow_mul_of_bdd hγ₀ hγ₁ hu).tsum_le_tsum
      (fun t => mul_le_mul_of_nonneg_left (huv t) (pow_nonneg hγ₀ t))
      (summable_pow_mul_of_bdd hγ₀ hγ₁ hv))
    (by linarith)

/-- A uniform stage-payoff bound `|u t| ≤ B` transfers to `|discountedPayoff γ u| ≤ B`. -/
theorem abs_discountedPayoff_le {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) : |discountedPayoff γ u| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu 0)
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa [discountedPayoff_const hγ₀ hγ₁] using discountedPayoff_le_of_forall_le hγ₀ hγ₁
      (fun _ => by simp [abs_of_nonneg hB]) hu fun t => (abs_le.mp (hu t)).1
  · simpa [discountedPayoff_const hγ₀ hγ₁] using discountedPayoff_le_of_forall_le hγ₀ hγ₁
      hu (fun _ => by simp [abs_of_nonneg hB]) fun t => (abs_le.mp (hu t)).2

/-- The absolute value of an expectation under a probability vector is bounded by any uniform
bound on the summands. -/
theorem abs_sum_mul_le_of_isMixedStrategy {ι : Type*} [Fintype ι] {w f : ι → ℝ} {B : ℝ}
    (hw : IsMixedStrategy w) (hf : ∀ i, |f i| ≤ B) : |∑ i, w i * f i| ≤ B :=
  (abs_sum_le_sum_abs _ _).trans <| by
    simpa only [dotProduct, abs_mul, abs_of_nonneg (hw.nonneg _)] using
      hw.dotProduct_le_of_forall_le hf

/-- If `x ≤ B * γ ^ n` for every `n : ℕ` with `0 ≤ γ < 1`, then `x ≤ 0`. -/
theorem nonpos_of_le_mul_pow {γ B x : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : ∀ n : ℕ, x ≤ B * γ ^ n) : x ≤ 0 :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul B) h

/-! ### Finite-state stationary Markov decision processes -/

/-- Stationary Markov decision process with finite state space `S`, finite observed exogenous /
partner type space `P`, and action space `A`: at state `s : S`, a type `p : P` is drawn i.i.d.
from `partnerDist`, the decision maker chooses action `a : A`, collects bounded expected stage
payoff `stagePayoff s p a`, and transitions to the next state according to `nextDist s p a`. -/
structure StationaryMDP (S P A : Type*) [Fintype S] [Fintype P] where
  /-- Partner-type distribution drawn independently each period. -/
  partnerDist : P → ℝ
  /-- `partnerDist` is a probability vector on `P`. -/
  isMixedStrategy_partnerDist : IsMixedStrategy partnerDist
  /-- Expected stage payoff at state `s`, partner `p`, and action `a`. -/
  stagePayoff : S → P → A → ℝ
  /-- Uniform stage-payoff bound ensuring summability of discounted streams. -/
  payoffBound : ℝ
  /-- Every stage payoff is bounded in absolute value by `payoffBound`. -/
  abs_stagePayoff_le : ∀ s p a, |stagePayoff s p a| ≤ payoffBound
  /-- Next-state transition distribution `nextDist s p a s'`. -/
  nextDist : S → P → A → S → ℝ
  /-- Every transition distribution is a probability vector on `S`. -/
  isMixedStrategy_nextDist : ∀ s p a, IsMixedStrategy (nextDist s p a)

/-- Deterministic history-dependent policy mapping past `(state, partner)` history, current state,
and current observed partner type to an action. -/
abbrev MDPPolicy (S P A : Type*) := List (S × P) → S → P → A

/-- Lift a stationary Markov decision rule `act : S → P → A` to a history-independent policy. -/
@[expose] def stationaryPolicy {S P A : Type*} (act : S → P → A) : MDPPolicy S P A :=
  fun _ s p => act s p

/-- Applying a stationary policy ignores the past history. -/
@[simp, scoped grind =]
theorem stationaryPolicy_apply {S P A : Type*} (act : S → P → A) (h : List (S × P))
    (s : S) (p : P) :
    stationaryPolicy act h s p = act s p :=
  rfl

namespace StationaryMDP

/-- Construct an ordinary (singleton-partner) `StationaryMDP S Unit A` from bounded stage rewards
`reward : S → A → ℝ` and transition distributions `nextDist : S → A → S → ℝ`
([MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.1, p. 380]). -/
@[expose] def ofOrdinary {S A : Type*} [Fintype S]
    (reward : S → A → ℝ) (payoffBound : ℝ)
    (abs_reward_le : ∀ s a, |reward s a| ≤ payoffBound)
    (nextDist : S → A → S → ℝ)
    (isMixedStrategy_nextDist : ∀ s a, IsMixedStrategy (nextDist s a)) :
    StationaryMDP S Unit A where
  partnerDist _ := 1
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩
  stagePayoff s _ a := reward s a
  payoffBound := payoffBound
  abs_stagePayoff_le s _ a := abs_reward_le s a
  nextDist s _ a := nextDist s a
  isMixedStrategy_nextDist s _ a := isMixedStrategy_nextDist s a

/-- Stage payoff projection of `ofOrdinary`. -/
@[simp, scoped grind =]
theorem ofOrdinary_stagePayoff {S A : Type*} [Fintype S]
    (reward : S → A → ℝ) (payoffBound : ℝ)
    (abs_reward_le : ∀ s a, |reward s a| ≤ payoffBound)
    (nextDist : S → A → S → ℝ)
    (isMixedStrategy_nextDist : ∀ s a, IsMixedStrategy (nextDist s a))
    (s : S) (p : Unit) (a : A) :
    (ofOrdinary reward payoffBound abs_reward_le nextDist isMixedStrategy_nextDist).stagePayoff
      s p a = reward s a :=
  rfl

/-- Next-state transition projection of `ofOrdinary`. -/
@[simp, scoped grind =]
theorem ofOrdinary_nextDist {S A : Type*} [Fintype S]
    (reward : S → A → ℝ) (payoffBound : ℝ)
    (abs_reward_le : ∀ s a, |reward s a| ≤ payoffBound)
    (nextDist : S → A → S → ℝ)
    (isMixedStrategy_nextDist : ∀ s a, IsMixedStrategy (nextDist s a))
    (s : S) (p : Unit) (a : A) :
    (ofOrdinary reward payoffBound abs_reward_le nextDist isMixedStrategy_nextDist).nextDist
      s p a = nextDist s a :=
  rfl

/-- Payoff bound projection of `ofOrdinary`. -/
@[simp, scoped grind =]
theorem ofOrdinary_payoffBound {S A : Type*} [Fintype S]
    (reward : S → A → ℝ) (payoffBound : ℝ)
    (abs_reward_le : ∀ s a, |reward s a| ≤ payoffBound)
    (nextDist : S → A → S → ℝ)
    (isMixedStrategy_nextDist : ∀ s a, IsMixedStrategy (nextDist s a)) :
    (ofOrdinary reward payoffBound abs_reward_le nextDist isMixedStrategy_nextDist).payoffBound =
      payoffBound :=
  rfl

/-- Any singleton-partner MDP places probability `1` on the unique partner type `()`. -/
@[simp, scoped grind =]
theorem partnerDist_unit {S A : Type*} [Fintype S] (M : StationaryMDP S Unit A) (p : Unit) :
    M.partnerDist p = 1 := by
  simpa using M.isMixedStrategy_partnerDist.sum_eq_one

variable {S P A : Type*} [Fintype S] [Fintype P] (M : StationaryMDP S P A)

/-- Expected stage payoff `t` rounds after `(h, s)` under policy `π`. -/
@[expose] def expectedStagePayoff (π : MDPPolicy S P A) : ℕ → List (S × P) → S → ℝ
  | 0, h, s => ∑ p : P, M.partnerDist p * M.stagePayoff s p (π h s p)
  | t + 1, h, s =>
    ∑ p : P, M.partnerDist p *
      ∑ s' : S, M.nextDist s p (π h s p) s' * expectedStagePayoff π t (h ++ [(s, p)]) s'

/-- Every expected stage payoff is bounded in absolute value by `M.payoffBound`. -/
theorem abs_expectedStagePayoff_le (π : MDPPolicy S P A) (t : ℕ) (h : List (S × P)) (s : S) :
    |M.expectedStagePayoff π t h s| ≤ M.payoffBound := by
  induction t generalizing h s with
  | zero =>
    exact abs_sum_mul_le_of_isMixedStrategy M.isMixedStrategy_partnerDist fun p =>
      M.abs_stagePayoff_le s p _
  | succ t ih =>
    exact abs_sum_mul_le_of_isMixedStrategy M.isMixedStrategy_partnerDist fun p =>
      abs_sum_mul_le_of_isMixedStrategy (M.isMixedStrategy_nextDist s p _) fun s' => ih _ s'

/-- Normalized discounted expected continuation payoff from history `h` and state `s`. -/
@[expose] noncomputable def mdpContPayoff (γ : ℝ) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) : ℝ :=
  discountedPayoff γ fun t => M.expectedStagePayoff π t h s

/-- Unnormalized discounted expected continuation payoff `∑_{t=0}^∞ γ^t E[r_t]` from history `h`
and state `s` ([MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.3, p. 382]). -/
@[expose] noncomputable def unnormalizedContPayoff (γ : ℝ) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) : ℝ :=
  discountedSum γ fun t => M.expectedStagePayoff π t h s

/-- Normalized continuation payoff equals `(1 - γ)` times unnormalized continuation payoff. -/
theorem mdpContPayoff_eq_mul_unnormalizedContPayoff (γ : ℝ) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ π h s = (1 - γ) * M.unnormalizedContPayoff γ π h s :=
  discountedPayoff_eq_mul_discountedSum γ _

/-- For `γ < 1`, unnormalized continuation payoff equals normalized continuation payoff divided by
`1 - γ`. -/
theorem unnormalizedContPayoff_eq_mdpContPayoff_div {γ : ℝ} (hγ₁ : γ < 1) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    M.unnormalizedContPayoff γ π h s = M.mdpContPayoff γ π h s / (1 - γ) :=
  discountedSum_eq_discountedPayoff_div hγ₁ _

/-- Normalized continuation payoff is uniformly bounded by `M.payoffBound`. -/
theorem abs_mdpContPayoff_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    |M.mdpContPayoff γ π h s| ≤ M.payoffBound :=
  abs_discountedPayoff_le hγ₀ hγ₁ fun t => M.abs_expectedStagePayoff_le π t h s

/-- Normalized one-step Bellman value for taking action `a` at `(s, p)` with continuation values
`V : S → ℝ`. -/
@[expose] def bellmanVal (γ : ℝ) (s : S) (p : P) (a : A) (V : S → ℝ) : ℝ :=
  (1 - γ) * M.stagePayoff s p a + γ * ∑ s' : S, M.nextDist s p a s' * V s'

/-- Difference of two `bellmanVal` evaluations at the same `(s, p, a)` cancels the stage payoff. -/
theorem bellmanVal_sub_same (γ : ℝ) (s : S) (p : P) (a : A) (V W : S → ℝ) :
    M.bellmanVal γ s p a V - M.bellmanVal γ s p a W =
      γ * ∑ s' : S, M.nextDist s p a s' * (V s' - W s') := by
  sum_ring [bellmanVal]

/-- `bellmanVal` is monotone in the continuation value vector `V` for `0 ≤ γ`. -/
theorem bellmanVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (s : S) (p : P) (a : A) {V W : S → ℝ}
    (hVW : ∀ s', V s' ≤ W s') :
    M.bellmanVal γ s p a V ≤ M.bellmanVal γ s p a W := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hγ₀)
  exact sum_le_sum fun s' _ =>
    mul_le_mul_of_nonneg_left (hVW s') ((M.isMixedStrategy_nextDist s p a).nonneg s')

private theorem discountedPayoff_linear_comb {ι : Type*} [Fintype ι] {γ B : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ι → ℝ) (u : ι → ℕ → ℝ) (hu : ∀ i t, |u i t| ≤ B) :
    discountedPayoff γ (fun t => ∑ i : ι, c i * u i t) =
      ∑ i : ι, c i * discountedPayoff γ (u i) := by
  have hsum (i : ι) : Summable fun t : ℕ => c i * (γ ^ t * u i t) :=
    (summable_pow_mul_of_bdd hγ₀ hγ₁ (hu i)).mul_left (c i)
  have hrew : (fun t : ℕ => γ ^ t * ∑ i : ι, c i * u i t) =
      fun t => ∑ i : ι, c i * (γ ^ t * u i t) :=
    funext fun t => by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
  rw [discountedPayoff, discountedSum, hrew, Summable.tsum_finsetSum (fun i _ => hsum i), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left, discountedPayoff, discountedSum]
  ring

/-- Exact one-step Bellman decomposition for `mdpContPayoff`. -/
theorem mdpContPayoff_bellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ π h s =
      ∑ p : P, M.partnerDist p *
        ((1 - γ) * M.stagePayoff s p (π h s p) +
          γ * ∑ s' : S, M.nextDist s p (π h s p) s' *
            M.mdpContPayoff γ π (h ++ [(s, p)]) s') := by
  have hcons := discountedPayoff_cons hγ₀ hγ₁ (fun t => M.abs_expectedStagePayoff_le π t h s)
  have htail :
      discountedPayoff γ (fun t => M.expectedStagePayoff π (t + 1) h s) =
        ∑ p : P, M.partnerDist p *
          ∑ s' : S, M.nextDist s p (π h s p) s' * M.mdpContPayoff γ π (h ++ [(s, p)]) s' := by
    let c : P × S → ℝ := fun ps => M.partnerDist ps.1 * M.nextDist s ps.1 (π h s ps.1) ps.2
    let u : P × S → ℕ → ℝ := fun ps t => M.expectedStagePayoff π t (h ++ [(s, ps.1)]) ps.2
    have hfun : (fun t : ℕ => M.expectedStagePayoff π (t + 1) h s) =
        fun t => ∑ ps : P × S, c ps * u ps t := by
      ext t
      simp only [expectedStagePayoff, Fintype.sum_prod_type, mul_sum, mul_assoc, c, u]
    rw [hfun, discountedPayoff_linear_comb hγ₀ hγ₁ c u
      (fun ps t => M.abs_expectedStagePayoff_le π t (h ++ [(s, ps.1)]) ps.2)]
    simp only [Fintype.sum_prod_type, mdpContPayoff, mul_sum, mul_assoc, c, u]
  change discountedPayoff γ (fun t => M.expectedStagePayoff π t h s) = _
  rw [hcons, htail]
  sum_ring [expectedStagePayoff]

/-- A policy `π` is **optimal (subgame-perfect)** against the stationary environment if no
deterministic history-dependent policy `π'` strictly improves continuation payoff after any finite
history `h` and state `s`. -/
@[expose] def IsOptimalPolicy (γ : ℝ) (π : MDPPolicy S P A) : Prop :=
  ∀ (h : List (S × P)) (s : S) (π' : MDPPolicy S P A),
    M.mdpContPayoff γ π' h s ≤ M.mdpContPayoff γ π h s

/-- Absence of profitable one-shot deviations at every history `h`, state `s`, and
positive-probability partner type `p`. -/
@[expose] def NoOneShotDevMDP (γ : ℝ) (π : MDPPolicy S P A) : Prop :=
  ∀ (h : List (S × P)) (s : S) (p : P) (a : A), 0 < M.partnerDist p →
    (1 - γ) * M.stagePayoff s p a +
        γ * ∑ s' : S, M.nextDist s p a s' * M.mdpContPayoff γ π (h ++ [(s, p)]) s' ≤
      (1 - γ) * M.stagePayoff s p (π h s p) +
        γ * ∑ s' : S, M.nextDist s p (π h s p) s' * M.mdpContPayoff γ π (h ++ [(s, p)]) s'

private theorem expectedStagePayoff_congr_of_gt {π π' : MDPPolicy S P A} {n : ℕ}
    (hgt : ∀ h', n < h'.length → π' h' = π h') :
    ∀ t (h : List (S × P)) (s : S), n < h.length →
      M.expectedStagePayoff π' t h s = M.expectedStagePayoff π t h s
  | 0, h, s, hn => by
    simp only [expectedStagePayoff, hgt h hn]
  | t + 1, h, s, hn => by
    simp only [expectedStagePayoff, hgt h hn]
    refine sum_congr rfl fun p _ => congrArg _ <| sum_congr rfl fun s' _ => congrArg _ ?_
    exact expectedStagePayoff_congr_of_gt hgt t _ s' (by simp [List.length_append]; omega)

private theorem mdpContPayoff_eq_sum_bellmanVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : MDPPolicy S P A) (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ π h s =
      ∑ p : P, M.partnerDist p *
        M.bellmanVal γ s p (π h s p) (M.mdpContPayoff γ π (h ++ [(s, p)])) :=
  M.mdpContPayoff_bellman hγ₀ hγ₁ π h s

private theorem noOneShotDevMDP_of_isOptimalPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : MDPPolicy S P A} (hopt : M.IsOptimalPolicy γ π) : M.NoOneShotDevMDP γ π := by
  classical
  intro h s p a hp
  let π' : MDPPolicy S P A := fun h' s' p' =>
    if h' = h ∧ s' = s ∧ p' = p then a else π h' s' p'
  have hgt (h' : List (S × P)) (hlen : h.length < h'.length) : π' h' = π h' :=
    funext fun _ => funext fun _ => ite_eq_right fun hc => Nat.lt_irrefl _ (hc.1 ▸ hlen)
  have htail (p' : P) :
      M.mdpContPayoff γ π' (h ++ [(s, p')]) = M.mdpContPayoff γ π (h ++ [(s, p')]) :=
    funext fun s' => congrArg (discountedPayoff γ) (funext fun t =>
      expectedStagePayoff_congr_of_gt (M := M) hgt t _ s' (by simp))
  have hsub := sub_nonpos.mpr (hopt h s π')
  rw [M.mdpContPayoff_eq_sum_bellmanVal hγ₀ hγ₁ π' h s,
    M.mdpContPayoff_eq_sum_bellmanVal hγ₀ hγ₁ π h s, ← sum_sub_distrib] at hsub
  simp_rw [← mul_sub] at hsub
  rw [sum_eq_single p
    (fun p' _ hp' => by simp only [π', hp', and_false, ↓reduceIte, htail, sub_self, mul_zero])
    (fun hnot => absurd (mem_univ p) hnot)] at hsub
  simp only [π', true_and, ↓reduceIte, htail] at hsub
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hsub hp)

private theorem isOptimalPolicy_of_noOneShotDevMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : MDPPolicy S P A} (hosd : M.NoOneShotDevMDP γ π) : M.IsOptimalPolicy γ π := by
  intro h s π'
  have hbd (n : ℕ) : ∀ (h' : List (S × P)) (s' : S),
      M.mdpContPayoff γ π' h' s' - M.mdpContPayoff γ π h' s' ≤ (2 * M.payoffBound) * γ ^ n := by
    induction n with
    | zero =>
      intro h' s'
      linarith [(abs_le.mp (M.abs_mdpContPayoff_le hγ₀ hγ₁ π' h' s')).2,
        (abs_le.mp (M.abs_mdpContPayoff_le hγ₀ hγ₁ π h' s')).1, pow_zero γ]
    | succ n ih =>
      intro h' s'
      rw [M.mdpContPayoff_eq_sum_bellmanVal hγ₀ hγ₁ π' h' s',
        M.mdpContPayoff_eq_sum_bellmanVal hγ₀ hγ₁ π h' s', ← sum_sub_distrib, pow_succ']
      simp_rw [← mul_sub]
      refine (sum_le_sum (g := fun p => M.partnerDist p * (γ * (2 * M.payoffBound * γ ^ n)))
        fun p _ => ?_).trans_eq <| by
        rw [← sum_mul, M.isMixedStrategy_partnerDist.sum_eq_one, one_mul]
        ring
      rcases (M.isMixedStrategy_partnerDist.nonneg p).eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
        have hdev : M.bellmanVal γ s' p (π' h' s' p) (M.mdpContPayoff γ π (h' ++ [(s', p)])) ≤
            M.bellmanVal γ s' p (π h' s' p) (M.mdpContPayoff γ π (h' ++ [(s', p)])) :=
          hosd h' s' p (π' h' s' p) hp_pos
        have hcont : ∑ t : S, M.nextDist s' p (π' h' s' p) t *
              (M.mdpContPayoff γ π' (h' ++ [(s', p)]) t -
                M.mdpContPayoff γ π (h' ++ [(s', p)]) t) ≤ 2 * M.payoffBound * γ ^ n :=
          (M.isMixedStrategy_nextDist s' p _).dotProduct_le_of_forall_le fun t => ih _ t
        have hdiff := M.bellmanVal_sub_same γ s' p (π' h' s' p)
          (M.mdpContPayoff γ π' (h' ++ [(s', p)])) (M.mdpContPayoff γ π (h' ++ [(s', p)]))
        nlinarith
  exact sub_nonpos.mp (nonpos_of_le_mul_pow hγ₀ hγ₁ fun n => hbd n h s)

/-- **One-shot deviation principle** for finite-state stationary MDPs: for `0 ≤ γ < 1`, a policy
`π` is optimal against all deterministic history-dependent policies if and only if no one-shot
deviation is profitable at any positive-probability partner encounter. -/
theorem isOptimalPolicy_iff_noOneShotDev {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : MDPPolicy S P A) :
    M.IsOptimalPolicy γ π ↔ M.NoOneShotDevMDP γ π :=
  ⟨M.noOneShotDevMDP_of_isOptimalPolicy hγ₀ hγ₁, M.isOptimalPolicy_of_noOneShotDevMDP hγ₀ hγ₁⟩

/-- Uniqueness of the stationary Bellman value function: if `V : S → ℝ` satisfies the stationary
Bellman equation for `act`, then `M.mdpContPayoff γ (stationaryPolicy act) h s = V s` for every
history `h` and state `s`. -/
theorem mdpContPayoff_stationary_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {act : S → P → A} {V : S → ℝ}
    (hV : ∀ s : S, V s = ∑ p : P, M.partnerDist p *
      ((1 - γ) * M.stagePayoff s p (act s p) +
        γ * ∑ s' : S, M.nextDist s p (act s p) s' * V s'))
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ (stationaryPolicy act) h s = V s := by
  have : Nonempty S := ⟨s⟩
  let B : ℝ := M.payoffBound + univ.sup' univ_nonempty (fun x : S => |V x|)
  have hbd (n : ℕ) : ∀ (h' : List (S × P)) (s' : S),
      |M.mdpContPayoff γ (stationaryPolicy act) h' s' - V s'| ≤ B * γ ^ n := by
    induction n with
    | zero =>
      intro h' s'
      have h1 := M.abs_mdpContPayoff_le hγ₀ hγ₁ (stationaryPolicy act) h' s'
      have h2 : |V s'| ≤ univ.sup' univ_nonempty (fun x : S => |V x|) :=
        le_sup' (fun x : S => |V x|) (mem_univ s')
      have htri := abs_sub (M.mdpContPayoff γ (stationaryPolicy act) h' s') (V s')
      simp only [pow_zero, mul_one, B]
      linarith
    | succ n ih =>
      intro h' s'
      rw [M.mdpContPayoff_eq_sum_bellmanVal hγ₀ hγ₁ (stationaryPolicy act) h' s', hV s',
        ← sum_sub_distrib, pow_succ']
      simp_rw [stationaryPolicy_apply, ← mul_sub]
      change |∑ p : P, M.partnerDist p *
        (M.bellmanVal γ s' p (act s' p)
          (M.mdpContPayoff γ (stationaryPolicy act) (h' ++ [(s', p)])) -
          M.bellmanVal γ s' p (act s' p) V)| ≤ _
      simp_rw [M.bellmanVal_sub_same]
      refine (abs_sum_mul_le_of_isMixedStrategy (B := γ * (B * γ ^ n))
        M.isMixedStrategy_partnerDist fun p => ?_).trans_eq (by ring)
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left
        (abs_sum_mul_le_of_isMixedStrategy (M.isMixedStrategy_nextDist s' p _) fun t => ih _ t) hγ₀
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_le_mul_pow hγ₀ hγ₁ fun n => hbd n h s))

/-- Stationary one-shot optimality criterion: when `V` is the stationary Bellman value of `act`,
`stationaryPolicy act` is optimal over all deterministic history-dependent policies iff no stage
action `a` improves on `act s p` at any state `s` and positive-probability partner `p`. -/
theorem isOptimalPolicy_stationary_iff
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {act : S → P → A} {V : S → ℝ}
    (hV : ∀ s : S, V s = ∑ p : P, M.partnerDist p *
      ((1 - γ) * M.stagePayoff s p (act s p) +
        γ * ∑ s' : S, M.nextDist s p (act s p) s' * V s')) :
    M.IsOptimalPolicy γ (stationaryPolicy act) ↔
      ∀ (s : S) (p : P) (a : A), 0 < M.partnerDist p →
        (1 - γ) * M.stagePayoff s p a + γ * ∑ s' : S, M.nextDist s p a s' * V s' ≤
          (1 - γ) * M.stagePayoff s p (act s p) +
            γ * ∑ s' : S, M.nextDist s p (act s p) s' * V s' := by
  rw [M.isOptimalPolicy_iff_noOneShotDev hγ₀ hγ₁]
  simp only [NoOneShotDevMDP, stationaryPolicy, M.mdpContPayoff_stationary_eq hγ₀ hγ₁ hV]
  exact ⟨fun h s p a hp => h [] s p a hp, fun h _ s p a hp => h s p a hp⟩

end StationaryMDP

end Cslib.MachineLearning.ReinforcementLearning
