/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow`

Exercises `CostFlowInstance.solve_eq_none_iff`, `CostFlowInstance.solve_some_isMinCost`,
`program_spec`, `maxFlow_of_costScaling`, `priceFixed_of_abs_reducedCost_gt`, and
`epsOptimal_agree_of_abs_reducedCost_ge_add` on concrete feasible, infeasible (both local degree
and Phase-I cut infeasibility), negative-cost cycle / antiparallel / self-loop, degenerate
(`n = 0`, `n = 1`, `C = 0`, `s = t`), and arc-fixing boundary instances.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM

/-- Three-vertex feasible instance: supply `3` at `0`, demand `-3` at `2`, cheap 2-hop path
`0 → 1 → 2` (cap `2`, cost `2 + 3 = 5`) and direct arc `0 → 2` (cap `3`, cost `10`). -/
abbrev feasibleInst : CostFlowInstance where
  n := 3
  cap u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 2
    else if u.val = 0 ∧ v.val = 2 then 3
    else 0
  cost u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 3
    else if u.val = 0 ∧ v.val = 2 then 10
    else 0
  balance v := if v.val = 0 then 3 else if v.val = 2 then -3 else 0

/-- Two-vertex infeasible instance: supply `3` at `0`, demand `-3` at `1`, capacity `1`. -/
abbrev infeasibleInst : CostFlowInstance where
  n := 2
  cap u v := if u.val = 0 ∧ v.val = 1 then 1 else 0
  cost _ _ := 1
  balance v := if v.val = 0 then 3 else -3

/-- Three-vertex max-flow instance: `0 → 1` (cap `2`), `1 → 2` (cap `3`), `0 → 2` (cap `1`). -/
abbrev maxFlowInst : Network (Fin 3) where
  s := 0
  t := 2
  cap u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 3
    else if u.val = 0 ∧ v.val = 2 then 1
    else 0

theorem feasibleInst_solve_and_wordRAM :
    (∃ res, feasibleInst.solve = some res ∧
      ∃ f : feasibleInst.toCostNetwork.Flow, f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost = 20) ∧
    (∃ steps ≤ mcfTime 3 feasibleInst.maxAbsCost,
      ExecutesList 24 program (.init feasibleInst.encode) feasibleInst.answerWords steps) := by
  let f₀ : feasibleInst.toCostNetwork.Flow :=
    { toFun := fun u v =>
        if u.val = 0 ∧ v.val = 1 then 2
        else if u.val = 1 ∧ v.val = 2 then 2
        else if u.val = 0 ∧ v.val = 2 then 1
        else 0
      le_cap := by decide
      balance_eq := by decide }
  have hcost₀ : f₀.totalCost = 20 := by decide
  have hne : feasibleInst.solve ≠ none :=
    mt (CostFlowInstance.solve_eq_none_iff _).mp (not_not.mpr ⟨f₀⟩)
  cases hsol : feasibleInst.solve with
  | none => exact absurd hsol hne
  | some res =>
    obtain ⟨f, hfeq, hfmin, _, _⟩ := CostFlowInstance.solve_some_isMinCost hsol
    have hle : f.totalCost ≤ 20 := hcost₀ ▸ hfmin f₀
    have hge : 20 ≤ f.totalCost := by
      have hb0 := f.balance_eq 0
      have hb1 := f.balance_eq 1
      have hc01 : f.toFun 0 1 ≤ 2 := f.le_cap 0 1
      have hc10 : f.toFun 1 0 ≤ 0 := f.le_cap 1 0
      have hc20 : f.toFun 2 0 ≤ 0 := f.le_cap 2 0
      have hc21 : f.toFun 2 1 ≤ 0 := f.le_cap 2 1
      have htot : f.totalCost =
          (f.toFun 0 1 : ℤ) * 2 + (f.toFun 1 2 : ℤ) * 3 + (f.toFun 0 2 : ℤ) * 10 := by
        simp [Cslib.Algorithms.Lean.MaxFlow.CostNetwork.Flow.totalCost,
          CostFlowInstance.toCostNetwork, Fin.sum_univ_three]
        ring
      have h0 : ((f.toFun 0 0 : ℤ) + f.toFun 0 1 + f.toFun 0 2) -
          ((f.toFun 0 0 : ℤ) + f.toFun 1 0 + f.toFun 2 0) = 3 := by
        simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_three] using hb0
      have h1 : ((f.toFun 1 0 : ℤ) + f.toFun 1 1 + f.toFun 1 2) -
          ((f.toFun 0 1 : ℤ) + f.toFun 1 1 + f.toFun 2 1) = 0 := by
        simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_three] using hb1
      omega
    have hw : Fits 24 feasibleInst.wordBound := by decide
    have hin : InputFits 24 feasibleInst.encode := by decide
    exact ⟨⟨res, rfl, f, hfeq, hfmin, by omega⟩, program_spec feasibleInst hw hin⟩

theorem infeasibleInst_solve_none :
    infeasibleInst.solve = none ∧ infeasibleInst.answerWords = [] := by
  have hnone : infeasibleInst.solve = none := by
    rw [CostFlowInstance.solve_eq_none_iff]
    rintro ⟨f⟩
    have hb : ((f.toFun 0 0 : ℤ) + f.toFun 0 1) - ((f.toFun 0 0 : ℤ) + f.toFun 1 0) = 3 := by
      simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_two] using f.balance_eq 0
    have hc1 : f.toFun 0 1 ≤ 1 := f.le_cap 0 1
    omega
  exact ⟨hnone, by simp [CostFlowInstance.answerWords, hnone]⟩

theorem maxFlowInst_wordRAM :
    (∃ steps ≤ mcfTime 4 1,
      ExecutesList 24 program (.init (ofMaxFlowInstance maxFlowInst).encode)
        (ofMaxFlowInstance maxFlowInst).answerWords steps) ∧
    (∃ res, (ofMaxFlowInstance maxFlowInst).solve = some res ∧
      ∃ f : maxFlowInst.Flow,
        (∀ u v : Fin 3,
          f u v = res.fst ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
            ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) ∧
        f.IsMaxFlow ∧ f.value = 3) := by
  have hw : Fits 24 (ofMaxFlowInstance maxFlowInst).wordBound := by decide
  obtain ⟨hex, res, hsol, f, hfeq, hmax⟩ := maxFlow_of_costScaling maxFlowInst hw
  let f₀ : maxFlowInst.Flow :=
    { toFun := fun u v =>
        if u.val = 0 ∧ v.val = 1 then 2
        else if u.val = 1 ∧ v.val = 2 then 2
        else if u.val = 0 ∧ v.val = 2 then 1
        else 0
      le_cap := by decide
      conserve := by decide }
  have hge : 3 ≤ f.value := by
    have hv₀ : f₀.value = 3 := by decide
    exact hv₀ ▸ hmax f₀
  have hle : f.value ≤ 3 := by
    have hc1 : f.toFun 0 1 ≤ 2 := f.le_cap 0 1
    have hc2 : f.toFun 0 2 ≤ 1 := f.le_cap 0 2
    have hval : f.value = ((f.toFun 0 0 : ℤ) + f.toFun 0 1 + f.toFun 0 2) -
        ((f.toFun 0 0 : ℤ) + f.toFun 1 0 + f.toFun 2 0) := by
      simp [Network.Flow.value, Network.Flow.netOut, Fin.sum_univ_three]
    omega
  exact ⟨hex, res, hsol, f, hfeq, hmax, by omega⟩

private theorem solve_witness_minCost (inst : CostFlowInstance)
    (f₀ : inst.toCostNetwork.Flow) :
    ∃ res, inst.solve = some res ∧
      ∃ f : inst.toCostNetwork.Flow,
        f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost ≤ f₀.totalCost := by
  have hne : inst.solve ≠ none :=
    mt (CostFlowInstance.solve_eq_none_iff _).mp (not_not.mpr ⟨f₀⟩)
  cases hsol : inst.solve with
  | none => exact absurd hsol hne
  | some res =>
    obtain ⟨f, hfeq, hfmin, _, _⟩ := CostFlowInstance.solve_some_isMinCost hsol
    exact ⟨res, rfl, f, hfeq, hfmin, hfmin f₀⟩

private theorem infeasibleInst_balanceCheck : Internal.balanceCheck infeasibleInst = false := by
  decide

theorem infeasibleInst_wordRAM :
    ∃ steps ≤ mcfTime 2 infeasibleInst.maxAbsCost,
      ExecutesList 24 program (.init infeasibleInst.encode) [] steps := by
  have hw : Fits 24 infeasibleInst.wordBound := by decide
  have hin : InputFits 24 infeasibleInst.encode := by decide
  simpa only [infeasibleInst_solve_none.2] using program_spec infeasibleInst hw hin

/-- Four-vertex cut-infeasible instance (`0 → 1 → 2 → 3` with capacities `2, 1, 2`, zero costs,
and balances `2, 0, 0, -2`): passes the local degree pre-check `balanceCheck`, yet the cut
`{0, 1} | {2, 3}` has capacity `1 < 2`, forcing Phase I to detect infeasibility. -/
abbrev cutInfeasibleInst : CostFlowInstance where
  n := 4
  cap u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 2 then 1
    else if u.val = 2 ∧ v.val = 3 then 2
    else 0
  cost _ _ := 0
  balance v := if v.val = 0 then 2 else if v.val = 3 then -2 else 0

private theorem cutInfeasibleInst_balanceCheck :
    Internal.balanceCheck cutInfeasibleInst = true := by
  decide

theorem cutInfeasibleInst_solve_and_wordRAM :
    (∑ v : Fin 4, cutInfeasibleInst.balance v) = 0 ∧
    (∀ v : Fin 4,
      (0 ≤ cutInfeasibleInst.balance v →
        cutInfeasibleInst.balance v ≤ ∑ w : Fin 4, (cutInfeasibleInst.cap v w : ℤ)) ∧
      (cutInfeasibleInst.balance v < 0 →
        -cutInfeasibleInst.balance v ≤ ∑ u : Fin 4, (cutInfeasibleInst.cap u v : ℤ))) ∧
    cutInfeasibleInst.maxAbsCost = 0 ∧
    cutInfeasibleInst.solve = none ∧
    cutInfeasibleInst.answerWords = [] ∧
    (∃ steps ≤ mcfTime 4 0,
      ExecutesList 24 program (.init cutInfeasibleInst.encode) [] steps) := by
  have hbalSum : (∑ v : Fin 4, cutInfeasibleInst.balance v) = 0 := by decide
  have hloc : ∀ v : Fin 4,
      (0 ≤ cutInfeasibleInst.balance v →
        cutInfeasibleInst.balance v ≤ ∑ w : Fin 4, (cutInfeasibleInst.cap v w : ℤ)) ∧
      (cutInfeasibleInst.balance v < 0 →
        -cutInfeasibleInst.balance v ≤ ∑ u : Fin 4, (cutInfeasibleInst.cap u v : ℤ)) := by
    decide
  have hmax : cutInfeasibleInst.maxAbsCost = 0 := by decide
  have hnone : cutInfeasibleInst.solve = none := by
    rw [CostFlowInstance.solve_eq_none_iff]
    rintro ⟨f⟩
    have hb0 : ((f.toFun 0 0 : ℤ) + f.toFun 0 1 + f.toFun 0 2 + f.toFun 0 3) -
        ((f.toFun 0 0 : ℤ) + f.toFun 1 0 + f.toFun 2 0 + f.toFun 3 0) = 2 := by
      simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_four] using f.balance_eq 0
    have hb1 : ((f.toFun 1 0 : ℤ) + f.toFun 1 1 + f.toFun 1 2 + f.toFun 1 3) -
        ((f.toFun 0 1 : ℤ) + f.toFun 1 1 + f.toFun 2 1 + f.toFun 3 1) = 0 := by
      simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_four] using f.balance_eq 1
    have hc02 : f.toFun 0 2 ≤ 0 := f.le_cap 0 2
    have hc03 : f.toFun 0 3 ≤ 0 := f.le_cap 0 3
    have hc12 : f.toFun 1 2 ≤ 1 := f.le_cap 1 2
    have hc13 : f.toFun 1 3 ≤ 0 := f.le_cap 1 3
    omega
  have hans : cutInfeasibleInst.answerWords = [] := by
    simp [CostFlowInstance.answerWords, hnone]
  have hw : Fits 24 cutInfeasibleInst.wordBound := by decide
  have hin : InputFits 24 cutInfeasibleInst.encode := by decide
  have hex := program_spec cutInfeasibleInst hw hin
  rw [hmax, hans] at hex
  exact ⟨hbalSum, hloc, hmax, hnone, hans, hex⟩

/-- Two-vertex circulation instance with antiparallel arcs of distinct signed costs
(`0 → 1` cap `2`, cost `-3`; `1 → 0` cap `2`, cost `1`, forming a negative 2-cycle of cost `-2`)
plus a negative self-loop (`0 → 0` cap `1`, cost `-4`); optimal cost is `-8`. -/
abbrev negCycleAntiparallelInst : CostFlowInstance where
  n := 2
  cap u v :=
    if u.val = 0 ∧ v.val = 0 then 1
    else if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 1 ∧ v.val = 0 then 2
    else 0
  cost u v :=
    if u.val = 0 ∧ v.val = 0 then -4
    else if u.val = 0 ∧ v.val = 1 then -3
    else if u.val = 1 ∧ v.val = 0 then 1
    else 0
  balance _ := 0

theorem negCycleAntiparallelInst_solve_and_wordRAM :
    (∃ res, negCycleAntiparallelInst.solve = some res ∧
      ∃ f : negCycleAntiparallelInst.toCostNetwork.Flow,
        f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost = -8) ∧
    (∃ steps ≤ mcfTime 2 4,
      ExecutesList 24 program (.init negCycleAntiparallelInst.encode)
        negCycleAntiparallelInst.answerWords steps) := by
  let f₀ : negCycleAntiparallelInst.toCostNetwork.Flow :=
    { toFun := fun u v =>
        if u.val = 0 ∧ v.val = 0 then 1
        else if u.val = 0 ∧ v.val = 1 then 2
        else if u.val = 1 ∧ v.val = 0 then 2
        else 0
      le_cap := by decide
      balance_eq := by decide }
  have hcost₀ : f₀.totalCost = -8 := by decide
  obtain ⟨res, hsol, f, hfeq, hfmin, hle⟩ := solve_witness_minCost negCycleAntiparallelInst f₀
  have hge : -8 ≤ f.totalCost := by
    have htot : f.totalCost =
        (f.toFun 0 0 : ℤ) * (-4) + (f.toFun 0 1 : ℤ) * (-3) + (f.toFun 1 0 : ℤ) * 1 := by
      simp [CostNetwork.Flow.totalCost, CostFlowInstance.toCostNetwork, Fin.sum_univ_two]
    have hb0 : ((f.toFun 0 0 : ℤ) + f.toFun 0 1) - ((f.toFun 0 0 : ℤ) + f.toFun 1 0) = 0 := by
      simpa [CostFlowInstance.toCostNetwork, Fin.sum_univ_two] using f.balance_eq 0
    have hc00 : f.toFun 0 0 ≤ 1 := f.le_cap 0 0
    have hc01 : f.toFun 0 1 ≤ 2 := f.le_cap 0 1
    omega
  have hmax : negCycleAntiparallelInst.maxAbsCost = 4 := by decide
  have hw : Fits 24 negCycleAntiparallelInst.wordBound := by decide
  have hin : InputFits 24 negCycleAntiparallelInst.encode := by decide
  exact ⟨⟨res, hsol, f, hfeq, hfmin, by omega⟩, hmax ▸ program_spec negCycleAntiparallelInst hw hin⟩

/-- One-vertex network with a single negative self-loop (`cap = 1`, `cost = -1`, `balance = 0`). -/
abbrev singletonSelfLoopNet : CostNetwork (Fin 1) ℤ where
  cap _ _ := 1
  cost _ _ := -1
  balance _ := 0

/-- Boundary counterexample witnessing that `2 ≤ Fintype.card V` is necessary in
`priceFixed_of_abs_reducedCost_gt` and `2 ≤ Fintype.card V ∨ 0 < ε'` is necessary in
`epsOptimal_agree_of_abs_reducedCost_ge_add` at `|V| = 1`, `ε = 1`, `ε' = 0`: the zero flow is
`1`-optimal at `π = 0` with `|c_π(0, 0)| = 1 > (1 - 1) * 1` and `1 ≥ 1 * (1 + 0)`, yet the unit
self-loop flow is `0`-optimal and uniquely minimum-cost. -/
theorem singletonSelfLoop_not_priceFixed :
    ∃ (f₀ f₁ : singletonSelfLoopNet.Flow),
      IsEpsOptimal singletonSelfLoopNet f₀ (fun _ => 0) 1 ∧
      IsEpsOptimal singletonSelfLoopNet f₁ (fun _ => 0) 0 ∧
      ((Fintype.card (Fin 1) - 1 : ℕ) : ℤ) * 1 <
        |reducedCost singletonSelfLoopNet (fun _ => 0) 0 0| ∧
      (Fintype.card (Fin 1) : ℤ) * (1 + 0) ≤
        |reducedCost singletonSelfLoopNet (fun _ => 0) 0 0| ∧
      f₁.IsMinCost ∧ f₁ 0 0 ≠ f₀ 0 0 ∧ ¬ PriceFixed singletonSelfLoopNet f₀ 0 0 := by
  let f₀ : singletonSelfLoopNet.Flow := CostNetwork.Flow.zero singletonSelfLoopNet fun _ => rfl
  let f₁ : singletonSelfLoopNet.Flow := ⟨fun _ _ => 1, fun _ _ => le_rfl, by decide⟩
  have hf₀_opt : IsEpsOptimal singletonSelfLoopNet f₀ (fun _ => 0) 1 := by
    rintro ⟨u, v, b⟩ ha
    cases b
    · exact absurd ha (Nat.not_lt_zero _)
    · simp [reducedCost]
  have hf₁_opt : IsEpsOptimal singletonSelfLoopNet f₁ (fun _ => 0) 0 := by
    rintro ⟨u, v, b⟩ ha
    cases b
    · simp [reducedCost]
    · simp [CostNetwork.Flow.resCap, f₁] at ha
  have hf₁_min : f₁.IsMinCost := by
    intro g
    have hle : g.toFun 0 0 ≤ 1 := g.le_cap 0 0
    simp only [CostNetwork.Flow.totalCost, Fin.sum_univ_one, singletonSelfLoopNet, f₁, nsmul_eq_mul]
    omega
  have hrc : |reducedCost singletonSelfLoopNet (fun _ => 0) 0 0| = 1 := by decide
  have hne : f₁ 0 0 ≠ f₀ 0 0 := Nat.one_ne_zero
  exact ⟨f₀, f₁, hf₀_opt, hf₁_opt, by simp [hrc], by simp [hrc], hf₁_min, hne,
    fun hfix => hne (hfix f₁ hf₁_min)⟩

/-- Two-vertex circulation network exercising two-parameter Theorem 4.2
(`epsOptimal_agree_of_abs_reducedCost_ge_add`) outside Corollary 4.3 (`2nε`, `ε' ≤ ε`): at
`π = 0`, `|c_π(0, 1)| = 24` satisfies `2 * (10 + 2) ≤ 24 < 40` and `2 * (1 + 5) ≤ 24` with
`ε' = 5 > 1 = ε`. -/
abbrev twoVertexArcNet : CostNetwork (Fin 2) ℤ where
  cap u v := if u ≠ v then 1 else 0
  cost u v := if u.val = 0 ∧ v.val = 1 then 24 else 0
  balance _ := 0

theorem twoVertex_thm42_beyond_cor43 (g : twoVertexArcNet.Flow) (π' : Fin 2 → ℤ) :
    (IsEpsOptimal twoVertexArcNet g π' 2 → g 0 1 = 0) ∧
    (IsEpsOptimal twoVertexArcNet g π' 5 → g 0 1 = 0) := by
  let f₀ : twoVertexArcNet.Flow := CostNetwork.Flow.zero twoVertexArcNet fun _ => rfl
  have hf₀_opt : ∀ ε : ℤ, 0 ≤ ε → IsEpsOptimal twoVertexArcNet f₀ (fun _ => 0) ε := by
    intro ε hε a ha
    rcases a with ⟨u, v, b⟩
    cases b
    · exact absurd ha (Nat.not_lt_zero _)
    · simp only [resReducedCost_fwd, reducedCost, twoVertexArcNet, add_zero, sub_zero]
      split_ifs <;> omega
  have hrc : |reducedCost twoVertexArcNet (fun _ => 0) 0 1| = 24 := by decide
  refine ⟨fun hg2 => ?_, fun hg5 => ?_⟩
  · exact epsOptimal_agree_of_abs_reducedCost_ge_add (ε := 10) (ε' := 2) (by decide) (by decide)
      (Or.inl (by decide)) (hf₀_opt 10 (by decide)) hg2 (by simp [hrc])
  · exact epsOptimal_agree_of_abs_reducedCost_ge_add (ε := 1) (ε' := 5) (by decide) (by decide)
      (Or.inl (by decide)) (hf₀_opt 1 (by decide)) hg5 (by simp [hrc])

/-- Empty (`n = 0`) degenerate instance. -/
abbrev emptyInst : CostFlowInstance where
  n := 0
  cap u _ := Fin.elim0 u
  cost u _ := Fin.elim0 u
  balance u := Fin.elim0 u

theorem emptyInst_wordRAM :
    emptyInst.answerWords = [1] ∧
    (∃ steps ≤ mcfTime 0 0, ExecutesList 16 program (.init emptyInst.encode) [1] steps) := by
  let f₀ : emptyInst.toCostNetwork.Flow :=
    ⟨fun u _ => Fin.elim0 u, fun u _ => Fin.elim0 u, fun u => Fin.elim0 u⟩
  obtain ⟨res, hsol, _⟩ := solve_witness_minCost emptyInst f₀
  have hans : emptyInst.answerWords = [1] := by
    simp [CostFlowInstance.answerWords, hsol]
  have hmax : emptyInst.maxAbsCost = 0 := by decide
  have hw : Fits 16 emptyInst.wordBound := by decide
  have hin : InputFits 16 emptyInst.encode := by decide
  exact ⟨hans, hmax ▸ hans ▸ program_spec emptyInst hw hin⟩

/-- One-vertex negative self-loop instance exercising `n = 1` in `solve` and `program_spec`. -/
abbrev singletonNegSelfLoopInst : CostFlowInstance where
  n := 1
  cap _ _ := 1
  cost _ _ := -1
  balance _ := 0

theorem singletonNegSelfLoopInst_solve_and_wordRAM :
    (∃ res, singletonNegSelfLoopInst.solve = some res ∧
      ∃ f : singletonNegSelfLoopInst.toCostNetwork.Flow,
        f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost = -1) ∧
    (∃ steps ≤ mcfTime 1 1,
      ExecutesList 16 program (.init singletonNegSelfLoopInst.encode)
        singletonNegSelfLoopInst.answerWords steps) := by
  let f₀ : singletonNegSelfLoopInst.toCostNetwork.Flow :=
    ⟨fun _ _ => 1, fun _ _ => le_rfl, by decide⟩
  have hcost₀ : f₀.totalCost = -1 := by decide
  obtain ⟨res, hsol, f, hfeq, hfmin, hle⟩ := solve_witness_minCost singletonNegSelfLoopInst f₀
  have hge : -1 ≤ f.totalCost := by
    have hc : f.toFun 0 0 ≤ 1 := f.le_cap 0 0
    simp only [CostNetwork.Flow.totalCost, CostFlowInstance.toCostNetwork,
      singletonNegSelfLoopInst, Fin.sum_univ_one, nsmul_eq_mul]
    omega
  have hmax : singletonNegSelfLoopInst.maxAbsCost = 1 := by decide
  have hw : Fits 16 singletonNegSelfLoopInst.wordBound := by decide
  have hin : InputFits 16 singletonNegSelfLoopInst.encode := by decide
  exact ⟨⟨res, hsol, f, hfeq, hfmin, by omega⟩, hmax ▸ program_spec singletonNegSelfLoopInst hw hin⟩

/-- Two-vertex feasible zero-cost (`C = 0`) instance exercising `maxAbsCost = 0` in `solve` and
`program_spec`. -/
abbrev zeroCostFeasibleInst : CostFlowInstance where
  n := 2
  cap u v := if u.val = 0 ∧ v.val = 1 then 1 else 0
  cost _ _ := 0
  balance v := if v.val = 0 then 1 else -1

theorem zeroCostFeasibleInst_solve_and_wordRAM :
    zeroCostFeasibleInst.maxAbsCost = 0 ∧
    (∃ res, zeroCostFeasibleInst.solve = some res ∧
      ∃ f : zeroCostFeasibleInst.toCostNetwork.Flow,
        f.toFun = res.fst ∧ f.IsMinCost ∧ f.totalCost = 0) ∧
    (∃ steps ≤ mcfTime 2 0,
      ExecutesList 16 program (.init zeroCostFeasibleInst.encode)
        zeroCostFeasibleInst.answerWords steps) := by
  have hmax : zeroCostFeasibleInst.maxAbsCost = 0 := by decide
  let f₀ : zeroCostFeasibleInst.toCostNetwork.Flow :=
    ⟨fun u v => if u.val = 0 ∧ v.val = 1 then 1 else 0, by decide, by decide⟩
  obtain ⟨res, hsol, f, hfeq, hfmin, _⟩ := solve_witness_minCost zeroCostFeasibleInst f₀
  have htot : f.totalCost = 0 := by
    simp [CostNetwork.Flow.totalCost, CostFlowInstance.toCostNetwork, zeroCostFeasibleInst]
  have hw : Fits 16 zeroCostFeasibleInst.wordBound := by decide
  have hin : InputFits 16 zeroCostFeasibleInst.encode := by decide
  exact ⟨hmax, ⟨res, hsol, f, hfeq, hfmin, htot⟩, hmax ▸ program_spec zeroCostFeasibleInst hw hin⟩

/-- Degenerate `s = t` max-flow network (`n = 2`, `s = t = 0`). -/
abbrev sEqTMaxFlowInst : Network (Fin 2) where
  s := 0
  t := 0
  cap u v := if u.val = 0 ∧ v.val = 1 then 3 else if u.val = 1 ∧ v.val = 0 then 2 else 0

theorem sEqTMaxFlowInst_wordRAM :
    (∃ steps ≤ mcfTime 3 1,
      ExecutesList 24 program (.init (ofMaxFlowInstance sEqTMaxFlowInst).encode)
        (ofMaxFlowInstance sEqTMaxFlowInst).answerWords steps) ∧
    (∃ res, (ofMaxFlowInstance sEqTMaxFlowInst).solve = some res ∧
      ∃ f : sEqTMaxFlowInst.Flow,
        (∀ u v : Fin 2,
          f u v = res.fst ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
            ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) ∧
        f.IsMaxFlow ∧ f.value = 0) := by
  have hw : Fits 24 (ofMaxFlowInstance sEqTMaxFlowInst).wordBound := by decide
  obtain ⟨hex, res, hsol, f, hfeq, hmax⟩ := maxFlow_of_costScaling sEqTMaxFlowInst hw
  exact ⟨hex, res, hsol, f, hfeq, hmax, f.value_eq_zero_of_s_eq_t rfl⟩

theorem optimality_simp_api_smoke (f : singletonSelfLoopNet.Flow) (a : ResArc (Fin 1)) :
    (scaledNetwork singletonSelfLoopNet).cap = singletonSelfLoopNet.cap ∧
    (scaledNetwork singletonSelfLoopNet).balance = singletonSelfLoopNet.balance ∧
    (scaledNetwork singletonSelfLoopNet).cost 0 0 = -2 ∧
    flipArc (flipArc a) = a ∧
    (ofFlow f).resCap a = f.resCap a ∧
    (ofFlow f).excess 0 = 0 := by
  simp [scaledNetwork_cost, singletonSelfLoopNet]

end CslibFrontierTests.Algorithms.WordRAM.CostScalingMinCostFlow
