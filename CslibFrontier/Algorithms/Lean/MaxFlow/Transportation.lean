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
# Integral transportation duality and exchange

For finite supplier and receiver types and natural margins, equal total supply and demand give an
integral transport plan. For linearly ordered additive group costs, a minimum-cost plan has supplier
and receiver prices that certify its cost. This is an independent formulation of transportation
duality via minimum-cost flow. A simple alternating path in the difference of two plans with
common supply gives a unit exchange preserving their combined cost. Minimizing for the shifted
demands gives the fixed-supply linear-cost exchange consequence of [Murota2003], Theorem 9.26(1)
and (9.84), for integer costs. The Lean theorem extends the cost codomain to linearly ordered
additive commutative groups. Its scope excludes arbitrary convex arc costs, general network
induction, conjugacy, and efficiency bounds.

## Main definitions

* `IsIntegralTransportPlan`: a natural matrix with prescribed row and column sums.
* `minCostTransport`: computes a plan and prices for identical natural margins and integer costs.

## Main results

* `exists_integralTransportPlan`: feasibility from equal total margins.
* `IsIntegralTransportPlan.dualValue_le_cost`: weak duality for any plan and feasible prices.
* `exists_minCost_integralTransportPlan`: a minimizing plan and prices attaining its cost.
* `IsIntegralTransportPlan.exists_minCost_exchange`: symmetric unit exchange of demands.
* `minCostTransport_correct`: the computed plan is feasible and optimal, with tight feasible prices.

## References

* [A. Schrijver, *Combinatorial Optimization*][Schrijver2003] (transportation and
  minimum-cost flow).
* [K. Murota, *Discrete Convex Analysis*][Murota2003], §9.6.1, Theorem 9.26(1), p. 270
  (PDF p. 288), with (9.81), p. 269 (PDF p. 287), and §9.6.2, (9.84), p. 273 (PDF p. 291).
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

/-- Edges of the signed difference, oriented from a demand surplus of `Y` toward one of `X`. -/
private def transportExchangeStep (X Y : A → B → ℕ) : A ⊕ B → A ⊕ B → Prop
  | .inr j, .inl i => X i j < Y i j
  | .inl i, .inr j => Y i j < X i j
  | _, _ => False

private theorem exists_transportExchangeReachable {r : B → ℕ} {X Y : A → B → ℕ}
    (hX : IsIntegralTransportPlan p q X) (hY : IsIntegralTransportPlan p r Y)
    {j : B} (hj : q j < r j) :
    ∃ k, r k < q k ∧
      Relation.ReflTransGen (transportExchangeStep X Y) (Sum.inr j) (Sum.inr k) := by
  classical
  let zeroCost : A → B → ℤ := fun _ _ => 0
  let f := transportationFlow zeroCost hX
  let g := transportationFlow zeroCost hY
  let S : Finset (A ⊕ B) :=
    univ.filter (Relation.ReflTransGen (transportExchangeStep X Y) (Sum.inr j))
  have hmem (u : A ⊕ B) :
      u ∈ S ↔ Relation.ReflTransGen (transportExchangeStep X Y) (Sum.inr j) u :=
    Finset.mem_filter_univ _
  by_contra! hnone
  have hclosed {u v : A ⊕ B} (hu : u ∈ S) (hv : v ∈ Sᶜ) :
      ¬ transportExchangeStep X Y u v :=
    fun huv => (mem_compl.mp hv) ((hmem v).2 ((hmem u).1 hu |>.tail huv))
  have hcut : (∑ u ∈ S, ∑ v ∈ Sᶜ, ((f u v : ℤ) - g u v - ((f v u : ℤ) - g v u))) ≤ 0 := by
    refine sum_nonpos fun u hu => sum_nonpos fun v hv => ?_
    have huv := hclosed hu hv
    cases u <;> cases v <;>
      simp [transportExchangeStep, f, g, transportationFlow] at huv ⊢ <;> omega
  have hbalance : (∑ u ∈ S, ((transportationNetwork p q zeroCost).balance u -
      (transportationNetwork p r zeroCost).balance u)) ≤ 0 := by
    have hf := f.sum_cut_sub_sum_cut S
    have hg := g.sum_cut_sub_sum_cut S
    simp only [sum_sub_distrib] at hcut ⊢
    omega
  have hnonneg (u : A ⊕ B) (hu : u ∈ S) :
      0 ≤ (transportationNetwork p q zeroCost).balance u -
        (transportationNetwork p r zeroCost).balance u := by
    cases u with
    | inl i => simp [transportationNetwork]
    | inr k =>
      have hk : q k ≤ r k := le_of_not_gt fun h => hnone k h ((hmem _).1 hu)
      change 0 ≤ -(q k : ℤ) - -(r k : ℤ)
      omega
  have hjmem : Sum.inr j ∈ S := (hmem _).2 .refl
  have hle := single_le_sum (f := fun u => (transportationNetwork p q zeroCost).balance u -
    (transportationNetwork p r zeroCost).balance u) (fun u hu => hnonneg u hu) hjmem
  change -(q j : ℤ) - -(r j : ℤ) ≤ _ at hle
  omega

/-- A simple alternating path exchanges one unit at each endpoint. Each affected cell changes
in opposite directions in the two plans, so its combined shipment is conserved. -/
private theorem transportExchangeAlong [DecidableEq B] {r : B → ℕ} {X Y : A → B → ℕ}
    (hX : IsIntegralTransportPlan p q X) (hY : IsIntegralTransportPlan p r Y)
    {j k : B} {path : List (A ⊕ B)}
    (hs : path.head? = some (Sum.inr j)) (ht : path.getLast? = some (Sum.inr k))
    (hpath : path.Nodup) (hstep : ∀ e ∈ path.consecutivePairs, transportExchangeStep X Y e.1 e.2) :
    ∃ X' Y',
      IsIntegralTransportPlan p (fun b => q b + (if b = j then 1 else 0) -
        (if b = k then 1 else 0)) X' ∧
      IsIntegralTransportPlan p (fun b => r b + (if b = k then 1 else 0) -
        (if b = j then 1 else 0)) Y' ∧
      (∀ i b, X' i b + Y' i b = X i b + Y i b) := by
  let : DecidableEq A := Classical.decEq _
  let arc (u v : A ⊕ B) : ℤ := if (u, v) ∈ path.consecutivePairs then 1 else 0
  let δ (i : A) (b : B) := arc (.inr b) (.inl i) - arc (.inl i) (.inr b)
  have hleft (i i' : A) : arc (.inl i) (.inl i') = 0 := by
    have hnot (h : (Sum.inl i, Sum.inl i') ∈ path.consecutivePairs) : False := hstep _ h
    exact ite_eq_right hnot
  have hright (b b' : B) : arc (.inr b) (.inr b') = 0 := by
    have hnot (h : (Sum.inr b, Sum.inr b') ∈ path.consecutivePairs) : False := hstep _ h
    exact ite_eq_right hnot
  have hsign (u : A ⊕ B) :
      (∑ v, (arc u v - arc v u)) =
        (if Sum.inr j = u then 1 else 0) - (if Sum.inr k = u then 1 else 0) := by
    dsimp only [arc]
    convert sum_pathArcs_sign hpath hs ht u using 2
    split_ifs <;> rfl
  have hrow (i : A) : ∑ b, δ i b = 0 := by
    have h := hsign (.inl i)
    simp only [Fintype.sum_sum_type, hleft, sub_self, sum_const_zero, zero_add,
      Sum.inr_ne_inl, ↓reduceIte] at h
    calc
      (∑ b, δ i b) = -(∑ b, (arc (.inl i) (.inr b) - arc (.inr b) (.inl i))) := by
        simp only [← sum_neg_distrib, neg_sub, δ]
      _ = 0 := by rw [h, neg_zero]
  have hcol (b : B) : ∑ i, δ i b = (if b = j then 1 else 0) - (if b = k then 1 else 0) := by
    have h := hsign (.inr b)
    simpa only [δ, Fintype.sum_sum_type, hright, sub_self, sum_const_zero, add_zero,
      Sum.inr.injEq, eq_comm (a := b)] using h
  have harc_nonneg (u v : A ⊕ B) : 0 ≤ arc u v := by
    unfold arc
    split <;> omega
  let X' (i : A) (b : B) := ((X i b : ℤ) + δ i b).toNat
  let Y' (i : A) (b : B) := ((Y i b : ℤ) - δ i b).toNat
  have hcast (i : A) (b : B) :
      (X' i b : ℤ) = X i b + δ i b ∧ (Y' i b : ℤ) = Y i b - δ i b := by
    change (↑((X i b : ℤ) + δ i b).toNat : ℤ) = _ ∧
      (↑((Y i b : ℤ) - δ i b).toNat : ℤ) = _
    refine ⟨Int.toNat_of_nonneg ?_, Int.toNat_of_nonneg ?_⟩
    · have hle : arc (.inl i) (.inr b) ≤ X i b := by
        unfold arc
        split
        · rename_i h
          have : Y i b < X i b := hstep _ h
          omega
        · omega
      have hnonneg := harc_nonneg (.inr b) (.inl i)
      dsimp only [δ]
      omega
    · have hle : arc (.inr b) (.inl i) ≤ Y i b := by
        unfold arc
        split
        · rename_i h
          have : X i b < Y i b := hstep _ h
          omega
        · omega
      have hnonneg := harc_nonneg (.inl i) (.inr b)
      dsimp only [δ]
      omega
  have hXcast i b := (hcast i b).1
  have hYcast i b := (hcast i b).2
  refine ⟨X', Y', ⟨fun i => ?_, fun b => ?_⟩, ⟨fun i => ?_, fun b => ?_⟩, fun i b => ?_⟩
  · exact Int.ofNat_inj.mp (by
      simp only [Nat.cast_sum, hXcast, sum_add_distrib, hrow, add_zero]
      rw [← Nat.cast_sum, hX.row_sum])
  · have h' : ((∑ i, X' i b : ℕ) : ℤ) =
        (q b : ℤ) + ((if b = j then 1 else 0) - (if b = k then 1 else 0)) := by
      simp only [Nat.cast_sum, hXcast, sum_add_distrib, hcol]
      rw [← Nat.cast_sum, hX.col_sum]
    split_ifs at h' ⊢ <;> omega
  · exact Int.ofNat_inj.mp (by
      simp only [Nat.cast_sum, hYcast, sum_sub_distrib, hrow, sub_zero]
      rw [← Nat.cast_sum, hY.row_sum])
  · have h' : ((∑ i, Y' i b : ℕ) : ℤ) =
        (r b : ℤ) - ((if b = j then 1 else 0) - (if b = k then 1 else 0)) := by
      simp only [Nat.cast_sum, hYcast, sum_sub_distrib, hcol]
      rw [← Nat.cast_sum, hY.col_sum]
    split_ifs at h' ⊢ <;> omega
  · have hx := hXcast i b
    have hy := hYcast i b
    omega

open Classical in
/-- For common supply and a column `j` where the second demand exceeds the first, there is a
column `k` with the reverse inequality. Transferring one unit from `k` to `j` in the first demand
and from `j` to `k` in the second admits minimizing integral plans whose combined cost is at most
that of the original plans.

For integer costs this is the fixed-supply linear-cost consequence of the flow-induction
part of [Murota2003], Theorem 9.26(1). In (9.81), use disjoint suppliers and receivers with
one directed arc per pair, the indicator of the singleton supply `p`, and linear arc costs
on nonnegative integer flows, with cost `+∞` elsewhere. Each cell is bounded by its row
supply, so feasible demands have attained finite values. In (9.84) take the first source
demand to be `r` and the second `q`. The strict comparisons at `j` and `k` determine the
exchange signs and give positive `r j` and `q k` before the decrements. The inequality
between minima implies the feasible-plan bound since each original minimum is at most the
cost of its input plan. The Lean theorem allows linearly ordered additive commutative group
costs. Its scope is linear costs on this bipartite network, with no general convex arc-cost,
network-induction, conjugacy, or efficiency claim. -/
theorem IsIntegralTransportPlan.exists_minCost_exchange
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    {r : B → ℕ} {X Y : A → B → ℕ}
    (hX : IsIntegralTransportPlan p q X) (hY : IsIntegralTransportPlan p r Y)
    (c : A → B → W) {j : B} (hj : q j < r j) :
    ∃ k, r k < q k ∧ 0 < q k ∧ 0 < r j ∧
      let q' b := q b + (if b = j then 1 else 0) - (if b = k then 1 else 0)
      let r' b := r b + (if b = k then 1 else 0) - (if b = j then 1 else 0)
      ∃ (U V : A → B → ℕ),
        IsIntegralTransportPlan p q' U ∧ IsIntegralTransportPlan p r' V ∧
        (∀ N, IsIntegralTransportPlan p q' N →
          (∑ i, ∑ b, U i b • c i b) ≤ ∑ i, ∑ b, N i b • c i b) ∧
        (∀ N, IsIntegralTransportPlan p r' N →
          (∑ i, ∑ b, V i b • c i b) ≤ ∑ i, ∑ b, N i b • c i b) ∧
        (∑ i, ∑ b, U i b • c i b) + (∑ i, ∑ b, V i b • c i b) ≤
          (∑ i, ∑ b, X i b • c i b) + (∑ i, ∑ b, Y i b • c i b) := by
  classical
  obtain ⟨k, hk, hreach⟩ := exists_transportExchangeReachable hX hY hj
  obtain ⟨path, hpath, hs, ht, hstep⟩ := exists_nodup_list_of_reflTransGen hreach
  let : DecidableEq B := Classical.decEq _
  obtain ⟨X', Y', hX', hY', hsum⟩ := transportExchangeAlong hX hY hs ht hpath hstep
  have htotal {s : B → ℕ} {M : A → B → ℕ} (hM : IsIntegralTransportPlan p s M) :
      ∑ i, p i = ∑ b, s b := by
    simp only [← hM.row_sum, ← hM.col_sum]
    exact sum_comm
  obtain ⟨U, -, -, hU, hminU, -, -⟩ := exists_minCost_integralTransportPlan c (htotal hX')
  obtain ⟨V, -, -, hV, hminV, -, -⟩ := exists_minCost_integralTransportPlan c (htotal hY')
  have hcost : (∑ i, ∑ b, X' i b • c i b) + (∑ i, ∑ b, Y' i b • c i b) =
      (∑ i, ∑ b, X i b • c i b) + (∑ i, ∑ b, Y i b • c i b) := by
    simp only [← sum_add_distrib, ← add_nsmul, hsum]
  exact ⟨k, hk, Nat.zero_lt_of_lt hk, Nat.zero_lt_of_lt hj, U, V, hU, hV, hminU, hminV,
    (add_le_add (hminU X' hX') (hminV Y' hY')).trans_eq hcost⟩

-- The surplus at column 0 reaches the deficit at column 2 through column 1 and both rows.
private example :
    let p : Fin 2 → ℕ := fun _ => 1
    let q : Fin 3 → ℕ := fun b => if b = 0 then 0 else 1
    let r : Fin 3 → ℕ := fun b => if b = 2 then 0 else 1
    let X : Fin 2 → Fin 3 → ℕ := fun i b =>
      if (i = 0 ∧ b = 2) ∨ (i = 1 ∧ b = 1) then 1 else 0
    let Y : Fin 2 → Fin 3 → ℕ := fun i b =>
      if (i = 0 ∧ b = 1) ∨ (i = 1 ∧ b = 0) then 1 else 0
    (¬ ∃ i, 0 < X i 2 ∧ 0 < Y i 0) ∧
      (0 < X 0 2 ∧ 0 < X 1 1 ∧ 0 < Y 0 1 ∧ 0 < Y 1 0) ∧
      (∃ U V, IsIntegralTransportPlan p r U ∧ IsIntegralTransportPlan p q V ∧
        ∀ i b, U i b + V i b = X i b + Y i b) ∧
      (∃ k, r k < q k ∧ 0 < q k ∧ 0 < r 0 ∧
        let unit (b t : Fin 3) := @ite ℕ (b = t) (Classical.propDecidable _) 1 0
        let q' b := q b + unit b 0 - unit b k
        let r' b := r b + unit b k - unit b 0
        let c : Fin 2 → Fin 3 → ℤ := fun _ b => if b = 0 then -3 else 2
        ∃ U V, IsIntegralTransportPlan p q' U ∧ IsIntegralTransportPlan p r' V ∧
          (∀ N, IsIntegralTransportPlan p q' N →
            (∑ i, ∑ b, U i b • c i b) ≤ ∑ i, ∑ b, N i b • c i b) ∧
          (∀ N, IsIntegralTransportPlan p r' N →
            (∑ i, ∑ b, V i b • c i b) ≤ ∑ i, ∑ b, N i b • c i b) ∧
          (∑ i, ∑ b, U i b • c i b) + (∑ i, ∑ b, V i b • c i b) ≤ 3) := by
  intro p q r X Y
  have hX : IsIntegralTransportPlan p q X := ⟨by decide, by decide⟩
  have hY : IsIntegralTransportPlan p r Y := ⟨by decide, by decide⟩
  refine ⟨by decide, by decide, ?_, ?_⟩
  · let path : List (Fin 2 ⊕ Fin 3) := [.inr 0, .inl 1, .inr 1, .inl 0, .inr 2]
    have hstep : ∀ e ∈ path.consecutivePairs, transportExchangeStep X Y e.1 e.2 := by
      intro e he
      change e ∈ [(.inr 0, .inl 1), (.inl 1, .inr 1), (.inr 1, .inl 0), (.inl 0, .inr 2)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> unfold transportExchangeStep <;> decide
    obtain ⟨U, V, hU, hV, hsum⟩ := transportExchangeAlong hX hY (path := path)
      (j := 0) (k := 2) rfl rfl (by decide) hstep
    have hq : (fun b => q b + (if b = 0 then 1 else 0) - (if b = 2 then 1 else 0)) = r :=
      funext (by decide)
    have hr : (fun b => r b + (if b = 2 then 1 else 0) - (if b = 0 then 1 else 0)) = q :=
      funext (by decide)
    rw [hq] at hU
    rw [hr] at hV
    exact ⟨U, V, hU, hV, hsum⟩
  · let c : Fin 2 → Fin 3 → ℤ := fun _ b => if b = 0 then -3 else 2
    have hcost : (∑ i, ∑ b, X i b • c i b) + (∑ i, ∑ b, Y i b • c i b) = 3 := by
      decide
    simpa only [hcost] using hX.exists_minCost_exchange hY c (j := 0) (by decide)

-- An empty receiver type cannot supply the strict demand comparison.
private example (q r : Fin 0 → ℕ) : ¬ ∃ j, q j < r j := by
  rintro ⟨j, _⟩
  exact j.elim0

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
