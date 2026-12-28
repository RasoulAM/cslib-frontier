/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.ReinforcementLearning.MDP
import CslibFrontier.MachineLearning.ReinforcementLearning.ValueIteration

/-!
# Collected results: finite-MDP value iteration and Bellman optimality (Mohri et al. Chapter 17)
-/

open Cslib.MachineLearning.ReinforcementLearning in
register_result "finite-mdp-value-iteration-bellman-optimality" where
  title := "Value iteration convergence and optimal stationary policies for finite MDPs"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 17.11 (and Theorems 17.6 to 17.8, Proposition 17.9, and uniqueness in \
        Theorem 17.10 for deterministic policies)",
      locator := "Chapter 17, printed pp. 383-388 (2nd ed. author PDF pp. 400-405)" }
  ]
  theorems := [
    StationaryMDP.contractingWith_bellmanOp,
    StationaryMDP.norm_iterate_bellmanOp_sub_optimalValue_le,
    StationaryMDP.tendsto_iterate_bellmanOp,
    StationaryMDP.mdpContPayoff_optimalAct,
    StationaryMDP.isOptimalPolicy_optimalAct,
    StationaryMDP.exists_isOptimalPolicy_stationary,
    StationaryMDP.isOptimalPolicy_stationary_iff_bellmanOp,
    StationaryMDP.contractingWith_unnormalizedBellmanOp,
    StationaryMDP.norm_iterate_unnormalizedBellmanOp_sub_le,
    StationaryMDP.tendsto_iterate_unnormalizedBellmanOp,
    StationaryMDP.isOptimalPolicy_stationary_iff_unnormalizedBellmanOp,
    StationaryMDP.isOptimalPolicy_stationary_iff_unnormalizedPolicyQ
  ]
  corollaries := [
    StationaryMDP.isOptimalPolicy_iff_noOneShotDev,
    StationaryMDP.mdpContPayoff_stationary_eq,
    StationaryMDP.mdpContPayoff_stationary_le_of_le_evalOp,
    StationaryMDP.unnormalizedContPayoff_bellman_stationary,
    StationaryMDP.unnormalizedContPayoff_stationary_eq
  ]
  review := .recorded
  scope := "Finite state space S, finite observed partner-type space P, finite nonempty action \
    space A, bounded expected stage payoffs, stochastic transition kernel, and discount factor \
    0 <= gamma < 1. Proves sup-norm gamma-contraction of the normalized Bellman optimality \
    operator bellmanOp (with action maximization inside the partner expectation), unique fixed \
    point optimalValue, geometric convergence at rate gamma^k from every initial vector, \
    extraction of an optimal deterministic stationary rule optimalAct dominating all \
    deterministic history-dependent policies MDPPolicy S P A, policy improvement monotonicity, \
    and exact Bellman optimality equivalence (handling zero-probability partner types with no \
    positivity assumption on partnerDist). Specializing to singleton partner type P = Unit and \
    scaling by 1 / (1 - gamma) recovers the unnormalized discounted sum, unnormalized Bellman \
    optimality operator contraction and geometric convergence (Theorem 17.11), and unnormalized \
    V/Q Bellman optimality and evaluation equations. Stochastic policies S -> Delta(A), \
    finite-horizon value functions, and explicit matrix inversion (I - gamma P)^(-1) are not \
    modeled."
