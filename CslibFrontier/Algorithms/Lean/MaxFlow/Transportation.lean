/-
Copyright (c) 2026 Edward Lockhart, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fintype.Fin
import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.MarginalSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int -- shake: keep (ordered additive group for examples)
import Mathlib.Data.Matrix.Block

/-!
# Integral transportation duality

For finite supplier and receiver types and natural margins, equal total supply and demand give an
integral transport plan. For linearly ordered additive group costs, a minimum-cost plan has supplier
and receiver prices that certify its cost. This is an independent formulation of transportation
duality via minimum-cost flow.

## Main definitions

* `IsIntegralTransportPlan`: a natural matrix with prescribed row and column sums.
* `minCostTransport`: computes a plan and prices for identical natural margins and integer costs.

## Main results

* `exists_integralTransportPlan`: feasibility from equal total margins.
* `IsIntegralTransportPlan.dualValue_le_cost`: weak duality for any plan and feasible prices.
* `exists_minCost_integralTransportPlan`: a minimizing plan and prices attaining its cost.
* `minCostTransport_correct`: the computed plan is feasible and optimal, with tight feasible prices.

## References

* [A. Schrijver, *Combinatorial Optimization*][Schrijver2003] (transportation and
  minimum-cost flow).
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset
open Cslib.ForMathlib.Matrix (sum_smul_add_of_row_col_sums)

variable {A B W : Type*} [Fintype A] [Fintype B]

/-- An integral transport plan from suppliers `A` to receivers `B` is a natural matrix `M`
with row sums `p` and column sums `q`. -/
structure IsIntegralTransportPlan (p : A → ℕ) (q : B → ℕ) (M : A → B → ℕ) : Prop where
  /-- Row-sum marginal constraint `∑ j, M i j = p i`. -/
  row_sum : ∀ i, ∑ j, M i j = p i
  /-- Column-sum marginal constraint `∑ i, M i j = q j`. -/
  col_sum : ∀ j, ∑ i, M i j = q j

/-- Two integral marginals of equal total mass have an integral coupling. -/
theorem exists_integralTransportPlan {A B : Type*} [Fintype A] [Fintype B]
    {r : A → ℕ} {c : B → ℕ} (h : ∑ a, r a = ∑ b, c b) :
    ∃ K, IsIntegralTransportPlan r c K := by
  classical
  let e : (Σ a, Fin (r a)) ≃ Σ b, Fin (c b) := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨fun a b => (univ.filter fun x : Fin (r a) => (e ⟨a, x⟩).1 = b).card,
    ⟨fun a => ?_, fun b => ?_⟩⟩
  · simpa using (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (r a))))
      (t := (univ : Finset B)) (f := fun x => (e ⟨a, x⟩).1) (fun _ _ => by simp)).symm
  · simp only [Finset.card_filter]
    rw [← Fintype.sum_sigma' (f := fun a (x : Fin (r a)) => if (e ⟨a, x⟩).1 = b then 1 else 0),
      e.sum_comp (fun y => if y.1 = b then 1 else 0), Fintype.sum_sigma]
    rw [sum_eq_single b]
    · simp
    · intro x _ hx
      simp [hx]
    · simp

variable {p : A → ℕ} {q : B → ℕ}

/-- Any prices whose sum is bounded by each arc cost give a lower bound on every plan's cost. -/
theorem IsIntegralTransportPlan.dualValue_le_cost [AddCommMonoid W] [Preorder W] [AddLeftMono W]
    {M : A → B → ℕ} (hM : IsIntegralTransportPlan p q M) {c : A → B → W}
    {y : A → W} {z : B → W} (hprice : ∀ i j, y i + z j ≤ c i j) :
    (∑ i, p i • y i) + (∑ j, q j • z j) ≤ ∑ i, ∑ j, M i j • c i j := by
  rw [← sum_smul_add_of_row_col_sums hM.row_sum hM.col_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => nsmul_le_nsmul_right (hprice i j) _

/-- Each entry of an integral transport plan is at most the supply of its row. -/
theorem IsIntegralTransportPlan.entry_le_supply {M : A → B → ℕ}
    (hM : IsIntegralTransportPlan p q M) (i : A) (j : B) : M i j ≤ p i :=
  (single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (hM.row_sum i)

/-- Every forward arc has one more unit of capacity than its supplier's total supply. -/
private def transportationNetwork [Zero W] (p : A → ℕ) (q : B → ℕ) (c : A → B → W) :
    CostNetwork (A ⊕ B) W where
  cap := Matrix.fromBlocks 0 (Matrix.of fun i _ => p i + 1) 0 0
  cost := Matrix.fromBlocks 0 (Matrix.of c) 0 0
  balance := Sum.elim (fun i => p i) fun j => -(q j : ℤ)

private def transportationFlow [Zero W] (c : A → B → W) {M : A → B → ℕ}
    (hM : IsIntegralTransportPlan p q M) : (transportationNetwork p q c).Flow where
  toFun := Matrix.fromBlocks 0 (Matrix.of M) 0 0
  le_cap u v := by
    cases u with
    | inl i =>
      cases v with
      | inl => exact Nat.le_refl _
      | inr j => exact (hM.entry_le_supply i j).step
    | inr j => cases v <;> exact Nat.le_refl _
  balance_eq v := by
    cases v <;>
      simp [Fintype.sum_sum_type, transportationNetwork, ← Nat.cast_sum,
        hM.row_sum, hM.col_sum]

private theorem integralTransportPlan_of_flow [Zero W] {c : A → B → W}
    (f : (transportationNetwork p q c).Flow) :
    IsIntegralTransportPlan p q (fun i j => f (.inl i) (.inr j)) := by
  have hin (i : A) (v : A ⊕ B) : f v (.inl i) = 0 := by
    cases v <;> exact Nat.eq_zero_of_le_zero (f.le_cap _ _)
  have hout (j : B) (v : A ⊕ B) : f (.inr j) v = 0 := by
    cases v <;> exact Nat.eq_zero_of_le_zero (f.le_cap _ _)
  constructor
  · intro i
    have h := f.balance_eq (.inl i)
    simp only [Fintype.sum_sum_type, hin, Nat.cast_zero, sum_const_zero, zero_add,
      sub_zero, transportationNetwork, Sum.elim_inl, ← Nat.cast_sum, Nat.cast_inj] at h
    exact h
  · intro j
    have h := f.balance_eq (.inr j)
    simp only [Fintype.sum_sum_type, hout, Nat.cast_zero, sum_const_zero, add_zero,
      zero_sub, transportationNetwork, Sum.elim_inr, ← Nat.cast_sum, neg_inj, Nat.cast_inj] at h
    exact h

private theorem transportCertificate_of_compSlackness
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    {c : A → B → W} {f : (transportationNetwork p q c).Flow} {π : A ⊕ B → W}
    (hslack : (transportationNetwork p q c).CompSlackness f π) :
    let M := fun i j => f (.inl i) (.inr j)
    let y := fun i => -π (.inl i)
    let z := fun j => π (.inr j)
    IsIntegralTransportPlan p q M ∧
      (∀ N : A → B → ℕ, IsIntegralTransportPlan p q N →
        (∑ i, ∑ j, M i j • c i j) ≤ ∑ i, ∑ j, N i j • c i j) ∧
      (∀ i j, y i + z j ≤ c i j) ∧
      (∑ i, ∑ j, M i j • c i j) = (∑ i, p i • y i) + ∑ j, q j • z j := by
  have hM := integralTransportPlan_of_flow f
  have hprice i j : -π (.inl i) + π (.inr j) ≤ c i j := by
    have hlt : f (.inl i) (.inr j) < (transportationNetwork p q c).cap (.inl i) (.inr j) :=
      Nat.lt_succ_of_le (hM.entry_le_supply i j)
    have hf : 0 ≤ c i j + π (.inl i) - π (.inr j) := hslack.1 _ _ hlt
    rw [sub_nonneg] at hf
    rw [neg_add_eq_sub]
    exact sub_le_iff_le_add.mpr hf
  have hcost : (∑ i, ∑ j, f (.inl i) (.inr j) • c i j) =
      (∑ i, p i • -π (.inl i)) + ∑ j, q j • π (.inr j) := by
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      (sum_smul_add_of_row_col_sums hM.row_sum hM.col_sum _ _)
    rcases Nat.eq_zero_or_pos (f (.inl i) (.inr j)) with hzero | hpos
    · simp [hzero]
    have hb : c i j + π (.inl i) - π (.inr j) ≤ 0 := hslack.2 _ _ hpos
    rw [sub_nonpos] at hb
    have heq := le_antisymm (le_sub_iff_add_le.mpr hb) (by simpa [neg_add_eq_sub] using hprice i j)
    rw [heq, neg_add_eq_sub]
  refine ⟨hM, ?_, hprice, hcost⟩
  intro N hN
  exact hcost.le.trans (hN.dualValue_le_cost hprice)

/-- With equal total supply and demand, there is an integral plan minimizing cost among all
integral plans with those margins. Feasible prices attain the minimum as their margin-weighted
value. -/
theorem exists_minCost_integralTransportPlan [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (c : A → B → W) (h : ∑ i, p i = ∑ j, q j) :
    ∃ (M : A → B → ℕ) (y : A → W) (z : B → W),
      IsIntegralTransportPlan p q M ∧
      (∀ N : A → B → ℕ, IsIntegralTransportPlan p q N →
        (∑ i, ∑ j, M i j • c i j) ≤ ∑ i, ∑ j, N i j • c i j) ∧
      (∀ i j, y i + z j ≤ c i j) ∧
      (∑ i, ∑ j, M i j • c i j) = (∑ i, p i • y i) + ∑ j, q j • z j := by
  obtain ⟨M₀, hM₀⟩ := exists_integralTransportPlan h
  obtain ⟨f, π, -, hslack⟩ := CostNetwork.exists_isMinCost_of_feasible
    ⟨transportationFlow c hM₀⟩
  exact ⟨_, _, _, transportCertificate_of_compSlackness hslack⟩

/-- A transport plan and its two families of dual prices. -/
structure MinCostTransportOutput (n : ℕ) where
  /-- Number of units shipped from each supplier to each receiver. -/
  plan : Fin n → Fin n → ℕ
  /-- Price at each supplier. -/
  supplyPrice : Fin n → ℤ
  /-- Price at each receiver. -/
  demandPrice : Fin n → ℤ

private def diagonalTransportationFlow {n : ℕ} (w : Fin n → ℕ) (c : Fin n → Fin n → ℤ) :
    (transportationNetwork w w c).Flow :=
  transportationFlow c (M := fun i j => if i = j then w i else 0) {
    row_sum i := by simp
    col_sum j := by simp
  }

private def transportationVertices (n : ℕ) : List (Fin n ⊕ Fin n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

/-- Compute a minimum-cost integral transport plan with `w` as both margins and integer arc
costs `c`. Start from the diagonal plan and cancel negative residual cycles. -/
def minCostTransport {n : ℕ} (w : Fin n → ℕ) (c : Fin n → Fin n → ℤ) :
    MinCostTransportOutput n :=
  let out := CostNetwork.cycleCancelInt (transportationNetwork w w c)
    (transportationVertices n) (diagonalTransportationFlow w c)
  { plan := fun i j => out.flow (.inl i) (.inr j)
    supplyPrice := fun i => -out.potential (.inl i)
    demandPrice := fun j => out.potential (.inr j) }

/-- The computed plan meets both margins and minimizes cost. The computed supplier and receiver
prices are feasible and their margin-weighted sum equals the cost of the plan. -/
theorem minCostTransport_correct {n : ℕ} (w : Fin n → ℕ) (c : Fin n → Fin n → ℤ) :
    let out := minCostTransport w c
    IsIntegralTransportPlan w w out.plan ∧
      (∀ N : Fin n → Fin n → ℕ, IsIntegralTransportPlan w w N →
        (∑ i, ∑ j, out.plan i j • c i j) ≤ ∑ i, ∑ j, N i j • c i j) ∧
      (∀ i j, out.supplyPrice i + out.demandPrice j ≤ c i j) ∧
      (∑ i, ∑ j, out.plan i j • c i j) =
        (∑ i, w i • out.supplyPrice i) + ∑ j, w j • out.demandPrice j := by
  have hvs : ∀ v, v ∈ transportationVertices n := by
    intro v
    cases v <;> simp [transportationVertices]
  obtain ⟨_, hslack, _, _⟩ := CostNetwork.cycleCancelInt_correct hvs
    (diagonalTransportationFlow w c)
  exact transportCertificate_of_compSlackness hslack

-- Repeated margins of two and a signed cross cost make the diagonal plan strictly suboptimal.
private example :
    let out := minCostTransport (fun _ : Fin 2 => 2) (fun i j => if i = j then 3 else -1)
    out.plan 0 0 = 0 ∧ out.plan 0 1 = 2 ∧ out.plan 1 0 = 2 ∧ out.plan 1 1 = 0 := by
  decide

-- One supplier ships one unit to each receiver, with a rebate on the first shipment.
private example :
    ∃ M : Fin 1 → Fin 2 → ℕ, IsIntegralTransportPlan (fun _ => 2) (fun _ => 1) M ∧
      (∑ i, ∑ j, M i j • (if j = 0 then -3 else 2 : ℤ)) = -1 := by
  obtain ⟨M, -, -, hM, -, -, -⟩ :=
    exists_minCost_integralTransportPlan (p := fun _ : Fin 1 => 2) (q := fun _ : Fin 2 => 1)
      (fun _ j => if j = 0 then (-3 : ℤ) else 2) (by decide)
  have hcol j : M 0 j = 1 := by simpa using hM.col_sum j
  exact ⟨M, hM, by simp [Fin.sum_univ_two, hcol]⟩

-- With no suppliers, the zero-demand instance has an empty plan of cost zero.
private example (c : Fin 0 → Fin 2 → ℤ) :
    ∃ M : Fin 0 → Fin 2 → ℕ, IsIntegralTransportPlan (fun _ => 0) (fun _ => 0) M ∧
      (∑ i, ∑ j, M i j • c i j) = 0 := by
  obtain ⟨M, -, -, hM, -, -, -⟩ :=
    exists_minCost_integralTransportPlan (p := fun _ => 0) (q := fun _ => 0) c (by decide)
  exact ⟨M, hM, by simp⟩

-- With both sides present, zero margins give cost zero for arbitrary arc costs.
private example (c : Fin 1 → Fin 2 → ℤ) :
    ∃ M : Fin 1 → Fin 2 → ℕ, IsIntegralTransportPlan (fun _ => 0) (fun _ => 0) M ∧
      (∑ i, ∑ j, M i j • c i j) = 0 := by
  obtain ⟨M, y, z, hM, -, -, heq⟩ :=
    exists_minCost_integralTransportPlan (p := fun _ => 0) (q := fun _ => 0) c (by decide)
  exact ⟨M, hM, by simpa using heq⟩

end Cslib.Algorithms.Lean.MaxFlow
