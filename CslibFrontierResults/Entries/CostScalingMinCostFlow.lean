/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow

/-!
# Collected results: Cost-scaling minimum-cost flow and arc-fixing on WordRAM
-/

register_result "goldberg-tarjan-cost-scaling-min-cost-flow" where
  title := "Cost-scaling minimum-cost flow via ε-optimality on WordRAM and polynomial-time TM"
  topic := "combinatorial optimization"
  sources := [
    { paper := GoldbergTarjan1990,
      theorem := "Section 2.2 Theorems 2.1–2.3, Section 4.1 Theorem 4.1, Section 5 Theorem 5.4 \
        and Lemmas 5.8–5.9, and Section 6.2 Theorem 6.5 (weakly polynomial O(n³ log(nC)) \
        first-active/wave specialization)",
      locator := "MIT/LCS/TM-333 (July 1987, SHA-256 2430f200), §2.2 pp. 7–8 (PDF pp. 9–10), \
        §4.1 pp. 13–14 (PDF pp. 15–16), §5 pp. 21–23 (PDF pp. 23–25), and §6.2 pp. 27–28 \
        (PDF pp. 29–30)" },
    { paper := Schrijver2003,
      theorem := "Theorem 12.1 and Corollary 12.1a",
      locator := "Part I PDF A1.PDF (SHA-256 83a025cc), Chapter 12, Section 12.2, \
        pp. 178–179 (display (12.7))" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.isMinCost_of_scaled_one_optimal,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.exists_compSlackness_of_scaled_one_optimal,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.relabel_count_le_three_mul_n,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.refinePhase_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.costScale_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance.solve_eq_none_iff,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance.solve_some_isMinCost,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.computesListInTime_costScalingMinCostFlow
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.turingComputableInPolyTime_costScaling,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.maxFlow_of_costScaling
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (0 human reviews) on 2026-12-11 at \
    654940697d against open-access GoldbergTarjan1990 technical report MIT/LCS/TM-333 \
    (https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-333.pdf, July 1987, 55 pp., \
    SHA-256 2430f200: §2.2 Thms. 2.1–2.3 pp. 7–8, §4.1 Thm. 4.1 pp. 13–14, §5 Thm. 5.4 & \
    Lems. 5.8–5.9 pp. 21–23, §6.2 Thm. 6.5 & first-active variant pp. 27–28) and hosted \
    Schrijver2003 Part I PDF A1.PDF (SHA-256 83a025cc, Ch. 12 §12.2 Thm. 12.1 & Cor. 12.1a \
    pp. 178–179, display (12.7)). Opened CostFlowInstance, scaledNetwork, reducedCost, \
    IsEpsOptimal, refinePhase, costScale, mcfTime, all 9 primary theorems, and both corollaries, \
    plus concrete feasible/infeasible/max-flow witnesses in \
    CslibFrontierTests/Algorithms/WordRAM/CostScalingMinCostFlow.lean. Published journal \
    pagination (Math. Oper. Res. 15(3):430–466, 1990) is paywalled and was not inspected \
    separately."
  scope := "Deterministic, width-independent WordRAM (Program .standard 38, \
    not_readsWidth_program, isRandFree_program) solving arbitrary CostFlowInstance inputs \
    (arbitrary n : ℕ including n = 0, nonnegative capacities, signed integer costs and balances, \
    antiparallel arcs and self-loops admitted) via the weakly polynomial Goldberg–Tarjan \
    successive cost-scaling framework (MIT/LCS/TM-333 §4.1 Theorem 4.1 and §6.2 Theorem 6.5 \
    first-active/wave variant) down to ε = 1 on (n + 1)-scaled integer costs, discharging active \
    vertices by admissible pushes and ε-step relabels (using opposite potential sign π = -p with \
    reducedCost = cost + π u - π v on nonnegative directed CostNetwork V ℤ flows rather than \
    antisymmetric circulations), and certifying exact optimality via Schrijver Theorem 12.1 and \
    Corollary 12.1a. Runs in mcfTime n C = 50000 * (n + 1) ^ 3 * \
    (Nat.log 2 ((n + 1) * (C + 1) + 2) + 1) + 50000 * (n + 1) ^ 3 instructions \
    (O(n^3 log(n(C + 1) + 2)) under a dense n × n matrix layout) at every fitting word width \
    Fits w inst.wordBound, lifting to Turing.MultiTapeTM.ComputableInPolyTime on \
    encCostFlowInstance and reducing integral Network (Fin n) max-flow via \
    maxFlow_of_costScaling. Deliberately scoped to the weakly polynomial O(n^3 log(nC)) \
    first-active algorithm; separate extensions in MIT/LCS/TM-333 (the §4.2 Theorem 4.5 strongly \
    polynomial O(m log n)-phase outer loop using §3.2 Karp minimum-mean-cycle tightening, §7 \
    dynamic-tree O(n m log(n^2/m) log(nC)) speedup, and §8 blocking-flow/parallel variants) are \
    outside this entry."

register_result "tardos-goldberg-tarjan-arc-fixing" where
  title := "Reduced-cost arc-fixing criterion and sharp (n - 1)ε boundary for ε-optimal flows"
  topic := "combinatorial optimization"
  sources := [
    { paper := GoldbergTarjan1990,
      theorem := "Section 4.2 Theorem 4.2 (n(ε + ε') arc-fixing for ε > 0, ε' ≥ 0, with the \
        ε' = 0 case sharpened to > (n - 1)ε for |V| ≥ 2, generalizing Tardos 1985) and \
        Corollary 4.3 (2nε arc-fixing)",
      locator := "MIT/LCS/TM-333 (July 1987, SHA-256 2430f200), §4.2 printed p. 16 (PDF p. 18)" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.priceFixed_of_abs_reducedCost_gt,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.epsOptimal_agree_of_abs_reducedCost_ge_add,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.epsOptimal_agree_of_abs_reducedCost_ge,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.sharpCycle_boundary_witness
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (0 human reviews) on 2026-12-11 at \
    654940697d against open-access GoldbergTarjan1990 technical report MIT/LCS/TM-333 \
    (https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-333.pdf, July 1987, 55 pp., \
    SHA-256 2430f200: §4.2 Theorem 4.2 and Corollary 4.3, printed p. 16 / PDF p. 18, which \
    explicitly credits Tardos [50] for the ε' = 0 lemma). Opened PriceFixed, IsEpsOptimal, \
    reducedCost, sharpCycleNetwork, priceFixed_of_abs_reducedCost_gt, \
    epsOptimal_agree_of_abs_reducedCost_ge, and sharpCycle_boundary_witness. Delta non-author \
    agent source check (0 human reviews) on 2026-12-27 at 77074bb028 by chris-ai1-rev-23432 \
    re-fetched MIT-LCS-TM-333.pdf \
    (SHA-256 2430f2004473efbebf0f5dc8e284fb7559ff05b8e1b2c54b25cc73cb440cda4d) and verified \
    epsOptimal_agree_of_abs_reducedCost_ge_add (Theorem 4.2 with the |V| = 1, ε' = 0 self-loop \
    guard) and singletonSelfLoop_not_priceFixed in \
    CslibFrontierTests/Algorithms/WordRAM/CostScalingMinCostFlow.lean. Paywalled \
    historical original Tardos1985 (Combinatorica 5(3):247–255, 1985) and published \
    GoldbergTarjan1990 journal pagination (Math. Oper. Res. 15(3):430–466, 1990) were not \
    inspected directly; Tardos1985 moved out of sources into scope as historical credit."
  scope := "Pure combinatorial optimality theory on arbitrary finite CostNetwork V ℤ networks \
    (with reducedCost M π u v = M.cost u v + π u - π v, admitting antiparallel arcs and \
    self-loops). Proves full two-parameter MIT/LCS/TM-333 §4.2 Theorem 4.2: for 0 < ε, 0 ≤ ε', \
    and 2 ≤ |V| ∨ 0 < ε', any arc with |c_π(u, v)| ≥ n * (ε + ε') agrees across every \
    ε'-optimal flow (epsOptimal_agree_of_abs_reducedCost_ge_add; the side condition excludes \
    the degenerate |V| = 1, ε' = 0 negative self-loop counterexample where n * (ε + ε') = ε), \
    derives single-scale Corollary 4.3 at |c_π(u, v)| ≥ 2 * n * ε for all ε' ≤ ε \
    (epsOptimal_agree_of_abs_reducedCost_ge), proves the sharpened ε' = 0 criterion \
    |c_π(u, v)| > (n - 1) * ε (for 2 ≤ |V|, 0 ≤ ε) fixing (u, v) to 0 or cap(u, v) in every \
    minimum-cost flow (priceFixed_of_abs_reducedCost_gt), and constructs a library-original \
    directed n-cycle witness for every n ≥ 2 and ε > 0 showing that |c_π| = (n - 1) * ε fails \
    to fix the arc (sharpCycle_boundary_witness). Historical credit: Tardos1985 (paywalled, not \
    inspected directly; credited by MIT/LCS/TM-333 §4.2 p. 16 for the ε' = 0 arc-fixing lemma). \
    Deliberately scoped to the pure combinatorial arc-fixing criteria; the separate strongly \
    polynomial outer elimination loop (MIT/LCS/TM-333 §4.2 Lemma 4.4 and Theorem 4.5, and \
    Tardos1985's strongly polynomial circulation algorithm) is outside this entry."
