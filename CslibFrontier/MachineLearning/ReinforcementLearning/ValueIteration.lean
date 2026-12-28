/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.ReinforcementLearning.MDP
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Value Iteration and Optimal Stationary Policies for Finite MDPs

Proves Banach fixed-point convergence of value iteration and existence of optimal deterministic
stationary policies for finite-state, finite-action `StationaryMDP`s with discount factor
`0 ≤ γ < 1`, together with the singleton-partner (`P = Unit`) unnormalized specialization matching
Chapter 17 of Mohri, Rostamizadeh, and Talwalkar [MohriRostamizadehTalwalkar2018, pp. 380–388].

## Model and scope

Given `M : StationaryMDP S P A` with finite state space `S`, finite partner-type space `P`, and
finite nonempty action space `A`, the normalized Bellman optimality operator
`StationaryMDP.bellmanOp` takes the action maximum **inside** the partner-type expectation:
`(M.bellmanOp γ V) s = ∑ p, M.partnerDist p * max_{a : A} M.bellmanVal γ s p a V`.
Because `S → ℝ` carries the sup norm (`Pi.seminormedAddCommGroup`) and is complete (`Pi.complete`),
`M.bellmanOp γ` is a `γ`-contraction (`ContractingWith ⟨γ, hγ₀⟩`), yielding a unique fixed point
`M.optimalValue hγ₀ hγ₁` and geometric convergence of iterates from every initial vector `V`.

Selecting a maximizing action `M.optimalAct hγ₀ hγ₁ s p` at `M.optimalValue hγ₀ hγ₁` produces a
deterministic stationary policy achieving `M.optimalValue hγ₀ hγ₁` at every history and state and
satisfying `M.IsOptimalPolicy γ` against all deterministic history-dependent policies
`MDPPolicy S P A`.

For singleton-partner MDPs (`P = Unit`, including `StationaryMDP.ofOrdinary`), dividing by `1 - γ`
conjugates `M.bellmanOp γ` to the standard unnormalized Bellman optimality operator
`M.unnormalizedBellmanOp γ`, recovering Mohri–Rostamizadeh–Talwalkar Theorem 17.11 (value iteration
contraction and geometric convergence) and deterministic-policy counterparts of Theorem 17.6
(policy improvement monotonicity), Theorem 17.7 (Bellman optimality characterization via `V` and
`Q`), Theorem 17.8 (existence of an optimal deterministic stationary policy), Proposition 17.9
(Bellman evaluation equations), and the uniqueness half of Theorem 17.10. Stochastic policies
`S → Δ(A)` are not modeled here.

## Main definitions

* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.evalOp`: normalized Bellman policy
  evaluation operator for a stationary rule `act : S → P → A`.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.bellmanOp`: normalized Bellman
  optimality operator (`max` inside partner expectation).
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.optimalValue`: unique fixed point `V*`
  of `bellmanOp γ`.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.greedyAct`, `optimalAct`: greedy
  action selector at any `V` and optimal stationary rule at `V*`.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.unnormalizedBellmanVal`,
  `unnormalizedBellmanOp`, `unnormalizedOptimalValue`, `unnormalizedPolicyQ`,
  `unnormalizedOptimalQ`: singleton-partner (`P = Unit`) unnormalized Bellman operators, value
  function, and state-action `Q`-functions.

## Main results

* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.contractingWith_evalOp`,
  `StationaryMDP.mdpContPayoff_stationary_eq_evalOp_fixedPoint`,
  `StationaryMDP.mdpContPayoff_stationary_le_of_le_evalOp`: `γ`-contraction of policy evaluation,
  fixed-point characterization of stationary continuation payoffs, and policy improvement
  monotonicity.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.contractingWith_bellmanOp`,
  `StationaryMDP.bellmanOp_optimalValue`, `StationaryMDP.optimalValue_unique`,
  `StationaryMDP.norm_iterate_bellmanOp_sub_optimalValue_le`,
  `StationaryMDP.norm_iterate_bellmanOp_sub_optimalValue_le_apriori`,
  `StationaryMDP.tendsto_iterate_bellmanOp`: `γ`-contraction of the normalized Bellman optimality
  operator and geometric convergence of value iteration.
* `Cslib.MachineLearning.ReinforcementLearning.StationaryMDP.mdpContPayoff_optimalAct`,
  `StationaryMDP.isOptimalPolicy_optimalAct`, `StationaryMDP.mdpContPayoff_le_optimalValue`,
  `StationaryMDP.exists_isOptimalPolicy_stationary`: attainment and optimality of the greedy
  stationary policy against all deterministic history-dependent policies.
* `StationaryMDP.isOptimalPolicy_stationary_iff_bellmanOp`,
  `StationaryMDP.isOptimalPolicy_stationary_iff_eq_optimalValue`: exact Bellman optimality
  characterization (without requiring positive probability on every partner type).
* `StationaryMDP.contractingWith_unnormalizedBellmanOp`,
  `StationaryMDP.norm_iterate_unnormalizedBellmanOp_sub_le`,
  `StationaryMDP.tendsto_iterate_unnormalizedBellmanOp`: unnormalized singleton-partner value
  iteration convergence ([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.11, p. 388]).
* `StationaryMDP.isOptimalPolicy_stationary_iff_unnormalizedBellmanOp`,
  `StationaryMDP.isOptimalPolicy_stationary_iff_unnormalizedPolicyQ`,
  `StationaryMDP.unnormalizedContPayoff_bellman_stationary`,
  `StationaryMDP.unnormalizedContPayoff_stationary_eq`: unnormalized Bellman optimality and
  evaluation characterizations for deterministic policies ([MohriRostamizadehTalwalkar2018,
  Ch. 17, Thm. 17.7, Prop. 17.9, Thm. 17.10, pp. 384–386]).

## References

* [M. Mohri, A. Rostamizadeh, and A. Talwalkar, *Foundations of Machine
  Learning*][MohriRostamizadehTalwalkar2018]
-/

public section

open Finset Cslib.GameTheory

namespace Cslib.MachineLearning.ReinforcementLearning

namespace StationaryMDP

/-! ### Policy evaluation operator and policy improvement -/

section EvalOp

variable {S P A : Type*} [Fintype S] [Fintype P] (M : StationaryMDP S P A)

/-- Normalized Bellman policy evaluation operator for a stationary rule `act : S → P → A`. -/
@[expose] def evalOp (γ : ℝ) (act : S → P → A) (V : S → ℝ) (s : S) : ℝ :=
  ∑ p : P, M.partnerDist p * M.bellmanVal γ s p (act s p) V

private theorem abs_bellmanVal_sub_bellmanVal_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (s : S) (p : P)
    (a : A) (V W : S → ℝ) :
    |M.bellmanVal γ s p a V - M.bellmanVal γ s p a W| ≤ γ * dist V W := by
  rw [M.bellmanVal_sub_same, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  refine abs_sum_mul_le_of_isMixedStrategy (M.isMixedStrategy_nextDist s p a) fun s' => ?_
  simpa only [Real.dist_eq] using dist_le_pi_dist V W s'

/-- `evalOp γ act` is monotone for `0 ≤ γ`. -/
theorem evalOp_monotone {γ : ℝ} (hγ₀ : 0 ≤ γ) (act : S → P → A) : Monotone (M.evalOp γ act) := by
  intro V W hVW s
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (M.bellmanVal_mono hγ₀ s p (act s p) hVW) (M.isMixedStrategy_partnerDist.nonneg p)

/-- For `0 ≤ γ < 1`, `evalOp γ act` is a `γ`-contraction on `S → ℝ` in the sup norm. -/
theorem contractingWith_evalOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (act : S → P → A) :
    ContractingWith (NNReal.mk γ hγ₀) (M.evalOp γ act) := by
  refine ⟨hγ₁, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [NNReal.coe_mk, dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)]
  intro s
  rw [Real.dist_eq, evalOp, evalOp, ← sum_sub_distrib]
  have hrew : (∑ p : P, (M.partnerDist p * M.bellmanVal γ s p (act s p) V -
      M.partnerDist p * M.bellmanVal γ s p (act s p) W)) =
      ∑ p : P, M.partnerDist p * (M.bellmanVal γ s p (act s p) V -
        M.bellmanVal γ s p (act s p) W) :=
    sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  rw [hrew]
  exact abs_sum_mul_le_of_isMixedStrategy M.isMixedStrategy_partnerDist fun p =>
    M.abs_bellmanVal_sub_bellmanVal_le hγ₀ s p (act s p) V W

/-- The continuation payoff of a stationary policy `act` coincides with the unique fixed point of
`M.evalOp γ act`, independently of the past history `h`. -/
theorem mdpContPayoff_stationary_eq_evalOp_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → P → A) (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ (stationaryPolicy act) h s =
      (M.contractingWith_evalOp hγ₀ hγ₁ act).fixedPoint (M.evalOp γ act) s :=
  M.mdpContPayoff_stationary_eq hγ₀ hγ₁
    (fun t => (congrFun (M.contractingWith_evalOp hγ₀ hγ₁ act).fixedPoint_isFixedPt t).symm) h s

/-- Stationary policies have history-independent continuation payoffs for `0 ≤ γ < 1`. -/
theorem mdpContPayoff_stationary_indep_history {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → P → A) (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ (stationaryPolicy act) h s =
      M.mdpContPayoff γ (stationaryPolicy act) [] s := by
  rw [M.mdpContPayoff_stationary_eq_evalOp_fixedPoint hγ₀ hγ₁ act h s,
    M.mdpContPayoff_stationary_eq_evalOp_fixedPoint hγ₀ hγ₁ act [] s]

/-- **Policy improvement monotonicity** ([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.6,
p. 383], deterministic stationary policies): if applying one step of `act'` on top of `act`'s value
function weakly improves every state, then `stationaryPolicy act'` dominates `stationaryPolicy act`
at every history and state. -/
theorem mdpContPayoff_stationary_le_of_le_evalOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {act act' : S → P → A}
    (himp : ∀ s, M.mdpContPayoff γ (stationaryPolicy act) [] s ≤
      M.evalOp γ act' (fun t => M.mdpContPayoff γ (stationaryPolicy act) [] t) s)
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ (stationaryPolicy act) h s ≤
      M.mdpContPayoff γ (stationaryPolicy act') h s := by
  let V : S → ℝ := fun t => M.mdpContPayoff γ (stationaryPolicy act) [] t
  have hiter : ∀ k : ℕ, V ≤ (M.evalOp γ act')^[k] V := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans himp (M.evalOp_monotone hγ₀ act' ih)
  have htend := (tendsto_pi_nhds.mp
    ((M.contractingWith_evalOp hγ₀ hγ₁ act').tendsto_iterate_fixedPoint V)) s
  have hle : V s ≤ (M.contractingWith_evalOp hγ₀ hγ₁ act').fixedPoint (M.evalOp γ act') s :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun k => hiter k s)
  rw [M.mdpContPayoff_stationary_indep_history hγ₀ hγ₁ act h s,
    M.mdpContPayoff_stationary_eq_evalOp_fixedPoint hγ₀ hγ₁ act' h s]
  exact hle

end EvalOp

/-! ### Normalized Bellman optimality operator and value iteration -/

section BellmanOp

variable {S P A : Type*} [Fintype S] [Fintype P] [Fintype A] [Nonempty A]
variable (M : StationaryMDP S P A)

private theorem abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {C : ℝ} (hfg : ∀ a ∈ s, |f a - g a| ≤ C) :
    |s.sup' hs f - s.sup' hs g| ≤ C := by
  have hle (u v : α → ℝ) (huv : ∀ a ∈ s, u a - v a ≤ C) : s.sup' hs u - s.sup' hs v ≤ C :=
    sub_le_iff_le_add'.mpr <| Finset.sup'_le hs _ fun a ha => by
      linarith [huv a ha, Finset.le_sup' v ha]
  exact abs_sub_le_iff.mpr
    ⟨hle f g fun a ha => (abs_sub_le_iff.mp (hfg a ha)).1,
     hle g f fun a ha => (abs_sub_le_iff.mp (hfg a ha)).2⟩

/-- Normalized Bellman optimality operator with action maximization inside the observed partner-type
expectation. -/
@[expose] noncomputable def bellmanOp (γ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  ∑ p : P, M.partnerDist p *
    Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V)

/-- `bellmanOp γ` is monotone in `V` for `0 ≤ γ`. -/
theorem bellmanOp_monotone {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (M.bellmanOp γ) := by
  intro V W hVW s
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (M.isMixedStrategy_partnerDist.nonneg p)
  exact Finset.sup'_le Finset.univ_nonempty _ fun a _ =>
    (M.bellmanVal_mono hγ₀ s p a hVW).trans
      (Finset.le_sup' (f := fun b : A => M.bellmanVal γ s p b W) (mem_univ a))

/-- For `0 ≤ γ < 1`, `bellmanOp γ` is a `γ`-contraction on `S → ℝ` in the sup norm. -/
theorem contractingWith_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (NNReal.mk γ hγ₀) (M.bellmanOp γ) := by
  refine ⟨hγ₁, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [NNReal.coe_mk, dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)]
  intro s
  rw [Real.dist_eq, bellmanOp, bellmanOp, ← sum_sub_distrib]
  have hrew : (∑ p : P,
      (M.partnerDist p *
          Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V) -
        M.partnerDist p *
          Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a W))) =
      ∑ p : P, M.partnerDist p *
        (Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V) -
          Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a W)) :=
    sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  rw [hrew]
  exact abs_sum_mul_le_of_isMixedStrategy M.isMixedStrategy_partnerDist fun p =>
    abs_sup'_sub_sup'_le Finset.univ_nonempty fun a _ =>
      M.abs_bellmanVal_sub_bellmanVal_le hγ₀ s p a V W

/-- Unique fixed point `V*` of `M.bellmanOp γ` for `0 ≤ γ < 1`. -/
noncomputable def optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint (M.bellmanOp γ)

/-- `optimalValue` satisfies the normalized Bellman optimality equation. -/
@[simp, scoped grind =]
theorem bellmanOp_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.bellmanOp γ (M.optimalValue hγ₀ hγ₁) = M.optimalValue hγ₀ hγ₁ :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `M.bellmanOp γ`. -/
theorem optimalValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : S → ℝ}
    (hV : M.bellmanOp γ V = V) :
    V = M.optimalValue hγ₀ hγ₁ :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_unique hV

/-- Geometric convergence of normalized value iteration in the sup norm:
`‖(M.bellmanOp γ)^[k] V - V*‖ ≤ γ ^ k * ‖V - V*‖`. -/
theorem norm_iterate_bellmanOp_sub_optimalValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V : S → ℝ) (k : ℕ) :
    ‖(M.bellmanOp γ)^[k] V - M.optimalValue hγ₀ hγ₁‖ ≤
      γ ^ k * ‖V - M.optimalValue hγ₀ hγ₁‖ := by
  have hfix : (M.bellmanOp γ)^[k] (M.optimalValue hγ₀ hγ₁) = M.optimalValue hγ₀ hγ₁ :=
    (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_isFixedPt.iterate k
  have hlip := ((M.contractingWith_bellmanOp hγ₀ hγ₁).toLipschitzWith.iterate k).dist_le_mul
    V (M.optimalValue hγ₀ hγ₁)
  simpa only [dist_eq_norm, hfix, NNReal.coe_pow, NNReal.coe_mk] using hlip

/-- A priori Banach error bound for normalized value iteration in terms of the first Bellman
residual `‖V - M.bellmanOp γ V‖`. -/
theorem norm_iterate_bellmanOp_sub_optimalValue_le_apriori {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V : S → ℝ) (k : ℕ) :
    ‖(M.bellmanOp γ)^[k] V - M.optimalValue hγ₀ hγ₁‖ ≤
      ‖V - M.bellmanOp γ V‖ * γ ^ k / (1 - γ) := by
  simpa only [dist_eq_norm, optimalValue, NNReal.coe_mk] using
    (M.contractingWith_bellmanOp hγ₀ hγ₁).apriori_dist_iterate_fixedPoint_le V k

/-- Value iteration converges to `M.optimalValue hγ₀ hγ₁` from every initial vector `V`. -/
theorem tendsto_iterate_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V : S → ℝ) :
    Filter.Tendsto (fun k => (M.bellmanOp γ)^[k] V) Filter.atTop
      (nhds (M.optimalValue hγ₀ hγ₁)) :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).tendsto_iterate_fixedPoint V

/-! ### Greedy stationary policy extraction and global optimality -/

/-- Greedy stationary action rule choosing a maximizer of `M.bellmanVal γ s p · V` at each
`(s, p)`. -/
noncomputable def greedyAct (γ : ℝ) (V : S → ℝ) (s : S) (p : P) : A :=
  Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V))

/-- `greedyAct` attains the finite maximum over actions in `bellmanVal`. -/
theorem bellmanVal_greedyAct (γ : ℝ) (V : S → ℝ) (s : S) (p : P) :
    M.bellmanVal γ s p (M.greedyAct γ V s p) V =
      Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V) :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A => M.bellmanVal γ s p a V))).2.symm

/-- Every action has Bellman value at most that of `greedyAct`. -/
theorem bellmanVal_le_greedyAct (γ : ℝ) (V : S → ℝ) (s : S) (p : P) (a : A) :
    M.bellmanVal γ s p a V ≤ M.bellmanVal γ s p (M.greedyAct γ V s p) V := by
  rw [M.bellmanVal_greedyAct]
  exact Finset.le_sup' (f := fun b : A => M.bellmanVal γ s p b V) (mem_univ a)

/-- Evaluating `evalOp` at `greedyAct γ V` equals `bellmanOp γ V`. -/
theorem evalOp_greedyAct (γ : ℝ) (V : S → ℝ) :
    M.evalOp γ (M.greedyAct γ V) V = M.bellmanOp γ V := by
  funext s
  exact sum_congr rfl fun p _ => by rw [M.bellmanVal_greedyAct]

/-- Optimal stationary decision rule extracted greedily from `M.optimalValue hγ₀ hγ₁`. -/
noncomputable def optimalAct {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → P → A :=
  M.greedyAct γ (M.optimalValue hγ₀ hγ₁)

/-- The stationary policy `optimalAct` achieves `optimalValue` at every history and state. -/
@[simp, scoped grind =]
theorem mdpContPayoff_optimalAct {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ (stationaryPolicy (M.optimalAct hγ₀ hγ₁)) h s =
      M.optimalValue hγ₀ hγ₁ s := by
  refine M.mdpContPayoff_stationary_eq hγ₀ hγ₁ (fun t => ?_) h s
  have hfix := congrFun (M.bellmanOp_optimalValue hγ₀ hγ₁) t
  have heval := congrFun (M.evalOp_greedyAct γ (M.optimalValue hγ₀ hγ₁)) t
  exact (heval.trans hfix).symm

/-- `optimalValue` is uniformly bounded by `M.payoffBound`. -/
theorem abs_optimalValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    |M.optimalValue hγ₀ hγ₁ s| ≤ M.payoffBound := by
  rw [← M.mdpContPayoff_optimalAct hγ₀ hγ₁ [] s]
  exact M.abs_mdpContPayoff_le hγ₀ hγ₁ _ [] s

/-- The greedy stationary policy `optimalAct` is optimal against all deterministic
history-dependent policies. -/
theorem isOptimalPolicy_optimalAct {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.IsOptimalPolicy γ (stationaryPolicy (M.optimalAct hγ₀ hγ₁)) := by
  have hV : ∀ s : S, M.optimalValue hγ₀ hγ₁ s =
      M.evalOp γ (M.optimalAct hγ₀ hγ₁) (M.optimalValue hγ₀ hγ₁) s := fun s =>
    ((congrFun (M.evalOp_greedyAct γ (M.optimalValue hγ₀ hγ₁)) s).trans
      (congrFun (M.bellmanOp_optimalValue hγ₀ hγ₁) s)).symm
  exact (M.isOptimalPolicy_stationary_iff hγ₀ hγ₁ hV).mpr fun s p a _ =>
    M.bellmanVal_le_greedyAct γ (M.optimalValue hγ₀ hγ₁) s p a

/-- Every deterministic history-dependent policy earns at most `optimalValue` at every history and
state. -/
theorem mdpContPayoff_le_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : MDPPolicy S P A) (h : List (S × P)) (s : S) :
    M.mdpContPayoff γ π h s ≤ M.optimalValue hγ₀ hγ₁ s := by
  rw [← M.mdpContPayoff_optimalAct hγ₀ hγ₁ h s]
  exact M.isOptimalPolicy_optimalAct hγ₀ hγ₁ h s π

/-- **Existence of an optimal deterministic stationary policy** ([MohriRostamizadehTalwalkar2018,
Ch. 17, Thm. 17.8, p. 385], deterministic-policy scope): every finite-state, finite-action
`StationaryMDP` admits a stationary rule achieving `optimalValue` and dominating every
deterministic history-dependent policy. -/
theorem exists_isOptimalPolicy_stationary {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ act : S → P → A,
      M.IsOptimalPolicy γ (stationaryPolicy act) ∧
      ∀ h s, M.mdpContPayoff γ (stationaryPolicy act) h s = M.optimalValue hγ₀ hγ₁ s :=
  ⟨M.optimalAct hγ₀ hγ₁, M.isOptimalPolicy_optimalAct hγ₀ hγ₁, M.mdpContPayoff_optimalAct hγ₀ hγ₁⟩

/-! ### Bellman optimality characterization -/

/-- **Bellman optimality characterization** ([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.7,
p. 384], deterministic-policy scope with observed partner types): a stationary policy is optimal
over all deterministic history-dependent policies iff its value function is a fixed point of
`M.bellmanOp γ`. Handles zero-probability partner types with no positivity assumption on
`partnerDist`. -/
theorem isOptimalPolicy_stationary_iff_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → P → A) :
    M.IsOptimalPolicy γ (stationaryPolicy act) ↔
      M.bellmanOp γ (fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s) =
        fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s := by
  let V : S → ℝ := fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s
  have hV : ∀ s : S, V s = M.evalOp γ act V s := fun s => by
    have hfix := congrFun (M.contractingWith_evalOp hγ₀ hγ₁ act).fixedPoint_isFixedPt s
    simpa only [V, M.mdpContPayoff_stationary_eq_evalOp_fixedPoint hγ₀ hγ₁ act []] using hfix.symm
  rw [M.isOptimalPolicy_stationary_iff hγ₀ hγ₁ hV]
  constructor
  · intro hopt
    funext s
    change M.bellmanOp γ V s = V s
    rw [hV s]
    refine sum_congr rfl fun p _ => ?_
    rcases (M.isMixedStrategy_partnerDist.nonneg p).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · congr 1
      exact le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun a _ => hopt s p a hp_pos)
        (Finset.le_sup' (f := fun b : A => M.bellmanVal γ s p b V) (mem_univ (act s p)))
  · intro hfix s p a hp
    have hle : ∀ p' ∈ (Finset.univ : Finset P),
        M.partnerDist p' * M.bellmanVal γ s p' (act s p') V ≤
          M.partnerDist p' *
            Finset.univ.sup' Finset.univ_nonempty (fun b : A => M.bellmanVal γ s p' b V) :=
      fun p' _ => mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun b : A => M.bellmanVal γ s p' b V) (mem_univ (act s p')))
        (M.isMixedStrategy_partnerDist.nonneg p')
    have hsum_eq : M.evalOp γ act V s = M.bellmanOp γ V s :=
      (hV s).symm.trans (congrFun hfix s).symm
    have hp_eq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq p (mem_univ p)
    have hsup_eq : M.bellmanVal γ s p (act s p) V =
        Finset.univ.sup' Finset.univ_nonempty (fun b : A => M.bellmanVal γ s p b V) :=
      mul_left_cancel₀ hp.ne' hp_eq
    change M.bellmanVal γ s p a V ≤ M.bellmanVal γ s p (act s p) V
    rw [hsup_eq]
    exact Finset.le_sup' (f := fun b : A => M.bellmanVal γ s p b V) (mem_univ a)

/-- A stationary policy is optimal iff its value function equals `M.optimalValue hγ₀ hγ₁`. -/
theorem isOptimalPolicy_stationary_iff_eq_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → P → A) :
    M.IsOptimalPolicy γ (stationaryPolicy act) ↔
      (fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s) = M.optimalValue hγ₀ hγ₁ := by
  rw [M.isOptimalPolicy_stationary_iff_bellmanOp hγ₀ hγ₁ act]
  exact ⟨M.optimalValue_unique hγ₀ hγ₁, fun h => by rw [h, M.bellmanOp_optimalValue]⟩

end BellmanOp

/-! ### Singleton-partner (`P = Unit`) unnormalized specialization (Mohri Ch. 17) -/

section Unnormalized

variable {S A : Type*} [Fintype S] (M : StationaryMDP S Unit A)

/-- Unnormalized one-step Bellman value `r(s, a) + γ * ∑_{s'} P(s' | s, a) * U(s')` for a
singleton-partner MDP (`P = Unit`). -/
@[expose] def unnormalizedBellmanVal (γ : ℝ) (s : S) (a : A) (U : S → ℝ) : ℝ :=
  M.stagePayoff s () a + γ * ∑ s' : S, M.nextDist s () a s' * U s'

/-- Scaling bridge between `unnormalizedBellmanVal` and `bellmanVal` for `γ < 1`. -/
theorem unnormalizedBellmanVal_div {γ : ℝ} (hγ₁ : γ < 1) (s : S) (a : A) (V : S → ℝ) :
    M.unnormalizedBellmanVal γ s a (fun t => V t / (1 - γ)) =
      M.bellmanVal γ s () a V / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hsum : (∑ s' : S, M.nextDist s () a s' * (V s' / (1 - γ))) =
      (∑ s' : S, M.nextDist s () a s' * V s') / (1 - γ) := by
    rw [eq_div_iff hne, sum_mul]
    exact sum_congr rfl fun s' _ => by rw [mul_assoc, div_mul_cancel₀ _ hne]
  rw [unnormalizedBellmanVal, bellmanVal, hsum, ← mul_div_assoc, add_div,
    mul_div_cancel_left₀ _ hne]

/-- Unnormalized state-action value function `Q_π(s, a)` for a deterministic stationary policy
`act` ([MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.5, p. 383]). -/
@[expose] noncomputable def unnormalizedPolicyQ (γ : ℝ) (act : S → Unit → A) (s : S) (a : A) : ℝ :=
  M.unnormalizedBellmanVal γ s a fun t => M.unnormalizedContPayoff γ (stationaryPolicy act) [] t

/-- **Bellman evaluation equation** ([MohriRostamizadehTalwalkar2018, Ch. 17, Prop. 17.9, p. 385],
deterministic stationary policies): the unnormalized value function of `stationaryPolicy act`
satisfies `U(s) = r(s, act s ()) + γ ∑_{s'} P(s' | s, act s ()) U(s')`. -/
theorem unnormalizedContPayoff_bellman_stationary {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → Unit → A) (h : List (S × Unit)) (s : S) :
    M.unnormalizedContPayoff γ (stationaryPolicy act) h s =
      M.unnormalizedBellmanVal γ s (act s ())
        fun s' => M.unnormalizedContPayoff γ (stationaryPolicy act) [] s' := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁,
    M.mdpContPayoff_bellman hγ₀ hγ₁ (stationaryPolicy act) h s]
  simp only [Fintype.sum_unique, partnerDist_unit, one_mul, stationaryPolicy_apply]
  have htail : (fun s' : S => M.unnormalizedContPayoff γ (stationaryPolicy act) [] s') =
      fun s' => M.mdpContPayoff γ (stationaryPolicy act) (h ++ [(s, ())]) s' / (1 - γ) := by
    funext s'
    rw [M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁,
      M.mdpContPayoff_stationary_indep_history hγ₀ hγ₁ act (h ++ [(s, ())]) s']
  rw [htail, M.unnormalizedBellmanVal_div hγ₁]
  rfl

/-- **Uniqueness of the unnormalized Bellman evaluation equation**
([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.10, p. 386], uniqueness via contraction): any
vector `U : S → ℝ` satisfying the unnormalized Bellman equation for `act` equals the unnormalized
continuation payoff of `stationaryPolicy act`. -/
theorem unnormalizedContPayoff_stationary_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {act : S → Unit → A} {U : S → ℝ}
    (hU : ∀ s : S, U s = M.unnormalizedBellmanVal γ s (act s ()) U)
    (h : List (S × Unit)) (s : S) :
    M.unnormalizedContPayoff γ (stationaryPolicy act) h s = U s := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hV : ∀ t : S, (1 - γ) * U t = ∑ p : Unit, M.partnerDist p *
      ((1 - γ) * M.stagePayoff t p (act t p) +
        γ * ∑ s' : S, M.nextDist t p (act t p) s' * ((1 - γ) * U s')) := by
    intro t
    have hmul := congrArg ((1 - γ) * ·) (hU t)
    simp only [Fintype.sum_unique, partnerDist_unit, one_mul, unnormalizedBellmanVal] at hmul ⊢
    rw [hmul, mul_add]
    congr 1
    rw [mul_left_comm, mul_sum]
    exact congrArg (γ * ·) (sum_congr rfl fun s' _ => by ring)
  rw [M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁,
    M.mdpContPayoff_stationary_eq hγ₀ hγ₁ hV h s, mul_div_cancel_left₀ _ hne]

/-- **Bellman `Q`-function optimality condition** ([MohriRostamizadehTalwalkar2018, Ch. 17,
Thm. 17.7, p. 384], deterministic-policy scope): a stationary policy on a singleton-partner MDP is
optimal over all deterministic history-dependent policies iff its chosen action maximizes
`M.unnormalizedPolicyQ γ act s ·` at every state `s`. -/
theorem isOptimalPolicy_stationary_iff_unnormalizedPolicyQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → Unit → A) :
    M.IsOptimalPolicy γ (stationaryPolicy act) ↔
      ∀ (s : S) (a : A),
        M.unnormalizedPolicyQ γ act s a ≤ M.unnormalizedPolicyQ γ act s (act s ()) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  let V : S → ℝ := fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s
  have hV : ∀ s : S, V s = ∑ p : Unit, M.partnerDist p *
      ((1 - γ) * M.stagePayoff s p (act s p) +
        γ * ∑ s' : S, M.nextDist s p (act s p) s' * V s') := fun s => by
    have hfix := congrFun (M.contractingWith_evalOp hγ₀ hγ₁ act).fixedPoint_isFixedPt s
    simpa only [V, evalOp, bellmanVal,
      M.mdpContPayoff_stationary_eq_evalOp_fixedPoint hγ₀ hγ₁ act []] using hfix.symm
  rw [M.isOptimalPolicy_stationary_iff hγ₀ hγ₁ hV]
  have hQ (s : S) (a : A) :
      M.unnormalizedPolicyQ γ act s a = M.bellmanVal γ s () a V / (1 - γ) := by
    have hfun : (fun t => M.unnormalizedContPayoff γ (stationaryPolicy act) [] t) =
        fun t => V t / (1 - γ) :=
      funext fun t => M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁ _ [] t
    rw [unnormalizedPolicyQ, hfun, M.unnormalizedBellmanVal_div hγ₁]
  simp only [hQ, div_le_div_iff_of_pos_right hpos, bellmanVal]
  exact ⟨fun h s a => h s () a (by simp), fun h s () a _ => h s a⟩

variable [Fintype A] [Nonempty A]

/-- Standard unnormalized Bellman optimality operator
`Φ(U)(s) = max_a (r(s, a) + γ ∑ P(s'|s,a) U(s'))` for a singleton-partner MDP
([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.11, p. 388]). -/
@[expose] noncomputable def unnormalizedBellmanOp (γ : ℝ) (U : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : A => M.unnormalizedBellmanVal γ s a U

/-- Unnormalized optimal value function `V*(s) / (1 - γ)` for a singleton-partner MDP. -/
@[expose] noncomputable def unnormalizedOptimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) : ℝ :=
  M.optimalValue hγ₀ hγ₁ s / (1 - γ)

/-- Unnormalized optimal state-action value function `Q*(s, a)`
([MohriRostamizadehTalwalkar2018, Ch. 17, Def. 17.5, p. 383]). -/
@[expose] noncomputable def unnormalizedOptimalQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) : ℝ :=
  M.unnormalizedBellmanVal γ s a (M.unnormalizedOptimalValue hγ₀ hγ₁)

/-- Scaling conjugacy between `unnormalizedBellmanOp` and `bellmanOp` for `γ < 1`. -/
theorem unnormalizedBellmanOp_div {γ : ℝ} (hγ₁ : γ < 1) (V : S → ℝ) (s : S) :
    M.unnormalizedBellmanOp γ (fun t => V t / (1 - γ)) s = M.bellmanOp γ V s / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmono : Monotone fun x : ℝ => x / (1 - γ) :=
    fun _ _ h => div_le_div_of_nonneg_right h hpos.le
  rw [bellmanOp, Fintype.sum_unique, partnerDist_unit, one_mul,
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x => x / (1 - γ))
      (fun x y => hmono.map_sup x y)]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun a _ =>
    M.unnormalizedBellmanVal_div hγ₁ s a V

/-- Iterated scaling conjugacy between `(unnormalizedBellmanOp γ)^[k]` and `(bellmanOp γ)^[k]`. -/
theorem iterate_unnormalizedBellmanOp_div {γ : ℝ} (hγ₁ : γ < 1) (V : S → ℝ) (k : ℕ) (s : S) :
    (M.unnormalizedBellmanOp γ)^[k] (fun t => V t / (1 - γ)) s =
      (M.bellmanOp γ)^[k] V s / (1 - γ) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (M.unnormalizedBellmanOp γ)^[k] (fun t => V t / (1 - γ)) =
        fun t => (M.bellmanOp γ)^[k] V t / (1 - γ) := funext ih
    rw [hfun, M.unnormalizedBellmanOp_div hγ₁]

/-- **Unnormalized Bellman optimality contraction** ([MohriRostamizadehTalwalkar2018, Ch. 17,
Thm. 17.11, p. 388]): for `0 ≤ γ < 1`, `M.unnormalizedBellmanOp γ` is a `γ`-contraction in the sup
norm on `S → ℝ`. -/
theorem contractingWith_unnormalizedBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (NNReal.mk γ hγ₀) (M.unnormalizedBellmanOp γ) := by
  refine ⟨hγ₁, LipschitzWith.of_dist_le_mul fun U W => ?_⟩
  rw [NNReal.coe_mk, dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)]
  intro s
  rw [Real.dist_eq, unnormalizedBellmanOp, unnormalizedBellmanOp]
  refine abs_sup'_sub_sup'_le Finset.univ_nonempty fun a _ => ?_
  have hsub : M.unnormalizedBellmanVal γ s a U - M.unnormalizedBellmanVal γ s a W =
      γ * ∑ s' : S, M.nextDist s () a s' * (U s' - W s') := by
    simp only [unnormalizedBellmanVal, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  rw [hsub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  refine abs_sum_mul_le_of_isMixedStrategy (M.isMixedStrategy_nextDist s () a) fun s' => ?_
  simpa only [Real.dist_eq] using dist_le_pi_dist U W s'

/-- `unnormalizedOptimalValue` is a fixed point of `unnormalizedBellmanOp γ`. -/
@[simp, scoped grind =]
theorem unnormalizedBellmanOp_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.unnormalizedBellmanOp γ (M.unnormalizedOptimalValue hγ₀ hγ₁) =
      M.unnormalizedOptimalValue hγ₀ hγ₁ := by
  funext s
  have hdiv := M.unnormalizedBellmanOp_div hγ₁ (M.optimalValue hγ₀ hγ₁) s
  rw [M.bellmanOp_optimalValue hγ₀ hγ₁] at hdiv
  exact hdiv

/-- Uniqueness of the fixed point of `unnormalizedBellmanOp γ`. -/
theorem unnormalizedOptimalValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {U : S → ℝ}
    (hU : M.unnormalizedBellmanOp γ U = U) :
    U = M.unnormalizedOptimalValue hγ₀ hγ₁ :=
  (M.contractingWith_unnormalizedBellmanOp hγ₀ hγ₁).fixedPoint_unique' hU
    (M.unnormalizedBellmanOp_optimalValue hγ₀ hγ₁)

/-- **Value Iteration convergence bound** ([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.11,
p. 388]): for `0 ≤ γ < 1` and any initial vector `U : S → ℝ`,
`‖(M.unnormalizedBellmanOp γ)^[k] U - U*‖ ≤ γ ^ k * ‖U - U*‖`. -/
theorem norm_iterate_unnormalizedBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (U : S → ℝ) (k : ℕ) :
    ‖(M.unnormalizedBellmanOp γ)^[k] U - M.unnormalizedOptimalValue hγ₀ hγ₁‖ ≤
      γ ^ k * ‖U - M.unnormalizedOptimalValue hγ₀ hγ₁‖ := by
  have hfix : (M.unnormalizedBellmanOp γ)^[k] (M.unnormalizedOptimalValue hγ₀ hγ₁) =
      M.unnormalizedOptimalValue hγ₀ hγ₁ :=
    Function.IsFixedPt.iterate (M.unnormalizedBellmanOp_optimalValue hγ₀ hγ₁) k
  have hlip := ((M.contractingWith_unnormalizedBellmanOp hγ₀ hγ₁).toLipschitzWith.iterate k)
    |>.dist_le_mul U (M.unnormalizedOptimalValue hγ₀ hγ₁)
  simpa only [dist_eq_norm, hfix, NNReal.coe_pow, NNReal.coe_mk] using hlip

/-- Unnormalized value iteration converges to `M.unnormalizedOptimalValue hγ₀ hγ₁` from every
initial vector `U` ([MohriRostamizadehTalwalkar2018, Ch. 17, Thm. 17.11, p. 388]). -/
theorem tendsto_iterate_unnormalizedBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (U : S → ℝ) :
    Filter.Tendsto (fun k => (M.unnormalizedBellmanOp γ)^[k] U) Filter.atTop
      (nhds (M.unnormalizedOptimalValue hγ₀ hγ₁)) := by
  have hfp : (M.contractingWith_unnormalizedBellmanOp hγ₀ hγ₁).fixedPoint
      (M.unnormalizedBellmanOp γ) = M.unnormalizedOptimalValue hγ₀ hγ₁ :=
    M.unnormalizedOptimalValue_unique hγ₀ hγ₁
      (M.contractingWith_unnormalizedBellmanOp hγ₀ hγ₁).fixedPoint_isFixedPt
  rw [← hfp]
  exact (M.contractingWith_unnormalizedBellmanOp hγ₀ hγ₁).tendsto_iterate_fixedPoint U

/-- The optimal stationary policy `optimalAct` achieves `unnormalizedOptimalValue` at every history
and state. -/
@[simp, scoped grind =]
theorem unnormalizedContPayoff_optimalAct {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : List (S × Unit)) (s : S) :
    M.unnormalizedContPayoff γ (stationaryPolicy (M.optimalAct hγ₀ hγ₁)) h s =
      M.unnormalizedOptimalValue hγ₀ hγ₁ s := by
  rw [M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁, M.mdpContPayoff_optimalAct,
    unnormalizedOptimalValue]

/-- Every deterministic history-dependent policy earns at most `unnormalizedOptimalValue`. -/
theorem unnormalizedContPayoff_le_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : MDPPolicy S Unit A) (h : List (S × Unit)) (s : S) :
    M.unnormalizedContPayoff γ π h s ≤ M.unnormalizedOptimalValue hγ₀ hγ₁ s := by
  rw [M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁, unnormalizedOptimalValue]
  exact div_le_div_of_nonneg_right (M.mdpContPayoff_le_optimalValue hγ₀ hγ₁ π h s)
    (sub_pos.mpr hγ₁).le

/-- The unnormalized optimal value equals the maximum of the optimal `Q`-function over actions. -/
theorem unnormalizedOptimalValue_eq_sup'_unnormalizedOptimalQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) :
    M.unnormalizedOptimalValue hγ₀ hγ₁ s =
      Finset.univ.sup' Finset.univ_nonempty (fun a : A => M.unnormalizedOptimalQ hγ₀ hγ₁ s a) :=
  (congrFun (M.unnormalizedBellmanOp_optimalValue hγ₀ hγ₁) s).symm

/-- **Unnormalized Bellman optimality characterization** ([MohriRostamizadehTalwalkar2018, Ch. 17,
Thm. 17.7, p. 384], deterministic-policy scope): a stationary policy on a singleton-partner MDP is
optimal over all deterministic history-dependent policies iff its unnormalized value function is a
fixed point of `M.unnormalizedBellmanOp γ`. -/
theorem isOptimalPolicy_stationary_iff_unnormalizedBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (act : S → Unit → A) :
    M.IsOptimalPolicy γ (stationaryPolicy act) ↔
      M.unnormalizedBellmanOp γ (fun s => M.unnormalizedContPayoff γ (stationaryPolicy act) [] s) =
        fun s => M.unnormalizedContPayoff γ (stationaryPolicy act) [] s := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hfun : (fun s => M.unnormalizedContPayoff γ (stationaryPolicy act) [] s) =
      fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s / (1 - γ) :=
    funext fun s => M.unnormalizedContPayoff_eq_mdpContPayoff_div hγ₁ _ [] s
  rw [M.isOptimalPolicy_stationary_iff_bellmanOp hγ₀ hγ₁ act, hfun]
  constructor
  · intro hfix
    funext s
    rw [M.unnormalizedBellmanOp_div hγ₁, hfix]
  · intro hfix
    funext s
    have hs := congrFun hfix s
    rw [M.unnormalizedBellmanOp_div hγ₁] at hs
    exact (div_left_inj₀ hne).mp hs

end Unnormalized

end StationaryMDP

/-! ### Checked boundary witnesses -/

/-- Checked witness: on a one-state, one-action ordinary MDP with constant reward `c`, the optimal
normalized value is `c`, the unnormalized optimal value is `c / (1 - γ)`, and value iteration from
`0` satisfies `‖(M.bellmanOp γ)^[k] 0 - V*‖ ≤ γ ^ k * |c|`. -/
private example (c : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k : ℕ) :
    let M : StationaryMDP Unit Unit Unit :=
      StationaryMDP.ofOrdinary (fun _ _ => c) |c| (fun _ _ => le_rfl)
        (fun _ _ _ => 1) (fun _ _ => isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩)
    M.optimalValue hγ₀ hγ₁ () = c ∧
    M.unnormalizedOptimalValue hγ₀ hγ₁ () = c / (1 - γ) ∧
    ‖(M.bellmanOp γ)^[k] 0 - M.optimalValue hγ₀ hγ₁‖ ≤ γ ^ k * |c| := by
  intro M
  have hfix : M.bellmanOp γ (fun _ => c) = fun _ => c := by
    funext ()
    simp only [StationaryMDP.bellmanOp, StationaryMDP.bellmanVal, StationaryMDP.partnerDist_unit,
      one_mul, Finset.univ_unique, Finset.sum_singleton, Finset.sup'_singleton,
      StationaryMDP.ofOrdinary_stagePayoff, StationaryMDP.ofOrdinary_nextDist, M]
    ring
  have hopt : M.optimalValue hγ₀ hγ₁ = fun _ => c := (M.optimalValue_unique hγ₀ hγ₁ hfix).symm
  refine ⟨congrFun hopt (), ?_, ?_⟩
  · simp [StationaryMDP.unnormalizedOptimalValue, hopt]
  · have hnorm : ‖(0 : Unit → ℝ) - M.optimalValue hγ₀ hγ₁‖ ≤ |c| := by
      rw [hopt, zero_sub, norm_neg, pi_norm_le_iff_of_nonneg (abs_nonneg c)]
      intro ()
      exact le_rfl
    exact (M.norm_iterate_bellmanOp_sub_optimalValue_le hγ₀ hγ₁ 0 k).trans
      (mul_le_mul_of_nonneg_left hnorm (pow_nonneg hγ₀ k))

/-- Checked boundary witness at `γ = 0` with an observed fair binary partner: matching the observed
partner earns `1`, so `optimalValue` equals `1` (verifying `max` is inside the partner expectation)
and `optimalAct` achieves `1`, whereas every fixed partner-independent action earns only `1 / 2 < 1`
and fails `IsOptimalPolicy`. -/
private example :
    let M : StationaryMDP Unit Bool Bool :=
      { partnerDist := fun _ => 1 / 2
        isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr
          ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
        stagePayoff := fun _ p a => if a = p then 1 else 0
        payoffBound := 1
        abs_stagePayoff_le := fun _ p a => by split_ifs <;> norm_num
        nextDist := fun _ _ _ _ => 1
        isMixedStrategy_nextDist := fun _ _ _ =>
          isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩ }
    M.optimalValue (γ := 0) le_rfl zero_lt_one () = 1 ∧
    M.mdpContPayoff 0 (stationaryPolicy (M.optimalAct (γ := 0) le_rfl zero_lt_one)) [] () = 1 ∧
    ∀ a₀ : Bool,
      M.mdpContPayoff 0 (fun _ _ _ => a₀) [] () = 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧
      ¬ M.IsOptimalPolicy 0 (fun _ _ _ => a₀) := by
  intro M
  have hfix : M.bellmanOp 0 (fun _ => 1) = fun _ => 1 := by
    funext ()
    have hsup (p : Bool) :
        Finset.univ.sup' Finset.univ_nonempty (fun a : Bool => M.bellmanVal 0 () p a (fun _ => 1)) =
          1 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_) ?_
      · simp only [StationaryMDP.bellmanVal, sub_zero, one_mul, zero_mul, add_zero, M]
        split_ifs <;> norm_num
      · simpa only [StationaryMDP.bellmanVal, sub_zero, one_mul, zero_mul, add_zero, ↓reduceIte, M]
          using Finset.le_sup' (f := fun a : Bool => M.bellmanVal 0 () p a (fun _ => 1))
            (mem_univ p)
    simp only [StationaryMDP.bellmanOp, hsup, mul_one, Fintype.sum_bool, M]
    norm_num
  have hopt : M.optimalValue (γ := 0) le_rfl zero_lt_one = fun _ => 1 :=
    (M.optimalValue_unique (γ := 0) le_rfl zero_lt_one hfix).symm
  have hpayOpt :
      M.mdpContPayoff 0 (stationaryPolicy (M.optimalAct (γ := 0) le_rfl zero_lt_one)) [] () = 1 :=
    by rw [M.mdpContPayoff_optimalAct, hopt]
  refine ⟨congrFun hopt (), hpayOpt, fun a₀ => ?_⟩
  have hconst : M.mdpContPayoff 0 (fun _ _ _ => a₀) [] () = 1 / 2 := by
    change M.mdpContPayoff 0 (stationaryPolicy fun _ _ => a₀) [] () = 1 / 2
    refine M.mdpContPayoff_stationary_eq (γ := 0) le_rfl zero_lt_one (V := fun _ => 1 / 2)
      (fun () => ?_) [] ()
    cases a₀ <;> simp [M]
  refine ⟨hconst, by norm_num, fun hIsOpt => ?_⟩
  have hle := hIsOpt [] () (stationaryPolicy (M.optimalAct (γ := 0) le_rfl zero_lt_one))
  linarith

/-- Checked boundary witness for zero-probability partner types: when `partnerDist false = 0`, a
stationary rule taking a strictly suboptimal action at `p = false` while maximizing at `p = true`
still satisfies both `IsOptimalPolicy` and `bellmanOp γ V = V`. -/
private example {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let M : StationaryMDP Unit Bool Bool :=
      { partnerDist := fun p => if p then 1 else 0
        isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr
          ⟨fun p => by cases p <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
        stagePayoff := fun _ _ a => if a then 1 else 0
        payoffBound := 1
        abs_stagePayoff_le := fun _ _ a => by cases a <;> norm_num
        nextDist := fun _ _ _ _ => 1
        isMixedStrategy_nextDist := fun _ _ _ =>
          isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩ }
    let act : Unit → Bool → Bool := fun _ p => p
    M.stagePayoff () false (act () false) < M.stagePayoff () false true ∧
    M.IsOptimalPolicy γ (stationaryPolicy act) ∧
    M.bellmanOp γ (fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s) =
      fun s => M.mdpContPayoff γ (stationaryPolicy act) [] s := by
  intro M act
  have hV : ∀ s : Unit, (1 : ℝ) = ∑ p : Bool, M.partnerDist p *
      ((1 - γ) * M.stagePayoff s p (act s p) +
        γ * ∑ s' : Unit, M.nextDist s p (act s p) s' * (1 : ℝ)) := by
    intro ()
    simp only [Fintype.sum_bool, Fintype.sum_unique, ↓reduceIte, Bool.false_eq_true,
      zero_mul, one_mul, add_zero, M, act]
    ring
  have hopt : M.IsOptimalPolicy γ (stationaryPolicy act) :=
    (M.isOptimalPolicy_stationary_iff hγ₀ hγ₁ hV).mpr fun () p a hp => by
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, M] at hp
      · cases a <;> simp only [↓reduceIte, Bool.false_eq_true, Fintype.sum_unique, one_mul, M, act]
          <;> linarith
  exact ⟨by norm_num [M, act], hopt,
    (M.isOptimalPolicy_stationary_iff_bellmanOp hγ₀ hγ₁ act).mp hopt⟩

end Cslib.MachineLearning.ReinforcementLearning
