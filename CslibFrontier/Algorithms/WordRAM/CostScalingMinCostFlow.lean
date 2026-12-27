/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Solver
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.MaxFlow

/-!
# Deterministic Integer Cost-Scaling Minimum-Cost Flow on the Word RAM

Formalizes the [GoldbergTarjan1990] deterministic integer cost-scaling algorithm for minimum-cost
integral network flows on the canonical standard-basis word RAM (`Cslib.WordRAM.Basis.standard`,
cf. [CookReckhow1973]), proving an unconditional `O(n³ log(n(C + 1) + 2))` instruction bound
(`Program.ComputesListInTime`), polynomial-time multi-tape Turing-machine computability
(`Turing.MultiTapeTM.ComputableInPolyTime`), and an `O(n³ log(n + 2))` maximum-flow specialization.

## Model and algorithm

* **Exact integer cost scaling:** given a `CostFlowInstance` on `Fin n` with capacities `cap`,
  integer costs `cost` (maximum magnitude `C`), and integer vertex supply balances `balance`, arc
  costs are scaled by `n + 1` (`c̃ u v = (n + 1) * cost u v`) so that `1`-optimality with respect
  to `c̃` eliminates all negative-cost simple residual cycles and implies exact optimality by
  Klein's theorem ([Klein1967]; [Schrijver2003], Section 12.2, Theorem 12.1 and Corollary 12.1a).
* **Antiparallel arcs and self-loops:** matching `Cslib.Algorithms.Lean.MaxFlow.CostNetwork` and
  `ResArc`, antiparallel arcs `(u, v)` and `(v, u)` may carry independent costs and self-loops
  `(v, v)` are supported directly; each vertex scans `2 * n` residual arc slots (`0 .. n - 1`
  forward, `n .. 2 * n - 1` backward).
* **Relabel-to-front `refine(ε)` phase:** saturates all negative-reduced-cost residual arcs to form
  a `0`-optimal pseudoflow, then discharges active vertices (`excess u > 0`) along admissible arcs
  (`-ε ≤ c̃_π < 0`) and relabels `π u ↦ π u - ε` with move-to-front updates on a topological order
  of the admissible DAG (adapting the push-relabel framework of [GoldbergTarjan1988]). Path
  telescoping against the previous `(2ε)`-optimal flow yields the sharp bound of at most
  `3 * (n - 1)` relabels per vertex per phase (`relabel_count_le_three_mul_n`), at most
  `3 * n * (n - 1)` relabels and `3 * n ^ 3` nonsaturating pushes per phase.
* **Geometric-series word bound:** summing potential drops over halving power-of-two scales yields
  `|π v| ≤ 12 * n * (n + 1) * C` and `|c̃_π a| ≤ (24 * n + 1) * (n + 1) * C`. Every address,
  flow, excess, scaled potential, and `Signed.add`/`subtract` two-bit headroom fits below
  `CostFlowInstance.wordBound`.
* **Strongly polynomial arc fixing:** proves exact price-fixing above `(n - 1) * ε` (with a sharp
  `n`-cycle equality boundary witness), the full two-parameter `n * (ε + ε')` persistence theorem
  under `2 ≤ |V| ∨ 0 < ε'` (MIT/LCS/TM-333 Section 4.2, Theorem 4.2), and cross-phase persistence
  at `≥ 2 * n * ε` (Corollary 4.3; [Tardos1985]; [GoldbergTarjan1990]).
* **Phase-I feasibility and max-flow specialization:** Phase I uses the same integer cost-scaling
  engine on an `(n + 1)`-vertex unit-cost auxiliary circulation network (`C = 1`) to find a
  feasible initial flow or certify infeasibility in `O(n³ log(n + 2))` instructions. Specializing
  to an `s`–`t` network via a unit-cost return path through an auxiliary vertex yields exact
  maximum flow in `O(n³ log(n + 2))` instructions.

## Main definitions

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance`,
  `CostFlowInstance.toCostNetwork`, `CostFlowInstance.encode`, `CostFlowInstance.wordBound`,
  `encCostFlowInstance`: problem instances and encodings (`Optimality`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.scaledNetwork`, `reducedCost`, `resReducedCost`,
  `IsEpsOptimal`, `PriceFixed`: scaled costs, `ε`-optimality, and arc fixing (`Optimality`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Pseudoflow`, `Pseudoflow.IsAdmissible`,
  `AdmissibleOrdered`, `RefineState`, `refinePhase`, `costScale`, `CostFlowInstance.solve`,
  `CostFlowInstance.answerWords`: pure executable Goldberg–Tarjan integer cost-scaling algorithm
  (`Optimality`, `Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program`, `mcfTime`: standard-basis Word-RAM
  implementation and instruction budget (`Optimality`, `Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.ofMaxFlowInstance`: max-flow reduction
  (`MaxFlow`).

## Main results

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.isMinCost_of_scaled_one_optimal`,
  `exists_compSlackness_of_scaled_one_optimal`: exact optimality and complementary slackness at
  `ε = 1` via Klein's negative-cycle criterion (`Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.priceFixed_of_abs_reducedCost_gt`,
  `epsOptimal_agree_of_abs_reducedCost_ge_add`, `epsOptimal_agree_of_abs_reducedCost_ge`,
  `sharpCycle_boundary_witness`: exact strongly polynomial arc-fixing theorems and sharp `n`-cycle
  boundary witness (`Optimality`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.relabel_count_le_three_mul_n`,
  `refinePhase_spec`, `costScale_spec`, `CostFlowInstance.solve_eq_none_iff`,
  `CostFlowInstance.solve_some_isMinCost`: per-phase and whole-algorithm correctness, relabeling,
  push, and geometric-series potential bounds (`Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program_spec`,
  `computesListInTime_costScalingMinCostFlow`, `not_readsWidth_program`, `isRandFree_program`:
  deterministic width-independent `O(n³ log(n(C + 1) + 2))` Word-RAM certificate (`Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.turingComputableInPolyTime_costScaling`:
  unconditional multi-tape Turing-machine polynomial-time transfer (`Solver`).
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.maxFlow_of_costScaling`:
  exact `O(n³ log(n + 2))` deterministic Word-RAM maximum-flow specialization (`MaxFlow`).

## Implementation notes

This file is an umbrella re-export module organizing the development into three public submodules:
* `Optimality`: problem instances, encodings, `ε`-optimality, arc fixing, the sharp `(n - 1)ε`
  directed-cycle witness, and pseudoflow data structures.
* `Solver`: `ε = 1` optimality via Klein's theorem, executable `refinePhase`, `costScale`,
  two-phase `CostFlowInstance.solve`, compiled standard-basis Word-RAM `program`, instruction-count
  certificate, and Turing-machine transfer (backed by private `Internal/` modules).
* `MaxFlow`: `O(n³ log(n + 2))` maximum-flow specialization.

## References

* [M. Klein, *A Primal Method for Minimal Cost Flows with Applications to the Assignment and
  Transportation Problems*][Klein1967]
* [A. V. Goldberg and R. E. Tarjan,
  *A New Approach to the Maximum-Flow Problem*][GoldbergTarjan1988]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [É. Tardos,
  *A Strongly Polynomial Minimum Cost Circulation Algorithm*][Tardos1985]
* [A. V. Goldberg and R. E. Tarjan,
  *Finding Minimum-Cost Circulations by Successive Approximation*][GoldbergTarjan1990]
-/
