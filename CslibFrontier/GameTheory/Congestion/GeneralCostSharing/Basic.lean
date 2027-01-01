/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Potential
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General network cost-sharing games, priority shares, and weighted proportional shares

Core definitions and foundational properties for general network cost-sharing schemes
([TardosWexler2007], Section 19.3.5, pp. 500-502 [definitions on p. 501], and Exercise 19.10,
p. 514):

1. **General network cost-sharing games (`NetworkCostSharingGame`)**: resource sets
   `resources : ∀ i, S i → Finset E`, fixed edge costs `edgeCost : E → ℝ`, and per-edge shares
   `share e i U`, with nonnegativity (`IsNonneg`), fairness (`IsFair`), budget-balance
   (`IsBudgetBalanced`), and the budget-balanced social-cost identity
   (`socialCost_eq_sum_formedEdges`).
2. **Ordered-priority cost-sharing (`priorityShare`)**: nonnegative, fair, budget-balanced, and
   always admitting a pure Nash equilibrium (`exists_isPureNash_priority`).
3. **Weighted proportional cost-sharing (`weightedProportionalShare`)**: nonnegative, fair, and
   budget-balanced for positive weights, yet lacking an exact potential function in general
   (`not_exists_isExactPotential_weightedProportional`, Exercise 19.10).

## Main definitions

* `Cslib.GameTheory.NetworkCostSharingGame`: general network cost-sharing game with edge costs and
  shares.
* `NetworkCostSharingGame.IsNonneg`, `NetworkCostSharingGame.IsFair`,
  `NetworkCostSharingGame.IsBudgetBalanced`: Section 19.3.5 axioms.
* `Cslib.GameTheory.priorityShare`: ordered-priority cost-sharing rule charging the full edge cost
  to its minimum-index user.
* `Cslib.GameTheory.weightedProportionalShare`: weighted proportional cost-sharing rule
  `c_e w_i / ∑_{j ∈ S_e} w_j`.

## Main results

* `NetworkCostSharingGame.socialCost_eq_sum_formedEdges`: budget-balance makes social cost equal
  the sum of used edge costs.
* `Cslib.GameTheory.exists_isPureNash_priority`: every finite nonempty priority cost-sharing game
  admits a pure Nash equilibrium.
* `Cslib.GameTheory.not_exists_isExactPotential_weightedProportional` ([TardosWexler2007],
  Exercise 19.10, p. 514): weighted proportional cost sharing does not in general admit an exact
  potential function.

## References

* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory

open Finset

/-! ### Section 19.3.5: General cost-sharing games -/

/-- A **general network cost-sharing game** ([TardosWexler2007], Section 19.3.5, pp. 500-502;
definitions on p. 501): each player `i : ι` selects a strategy `a : S i` using resource set
`resources i a : Finset E`, each edge `e : E` has fixed cost `edgeCost e`, and `share e i U`
(`ξ_e(i, U)`) specifies player `i`'s cost share for edge `e` when the set of users of `e` is
`U : Finset ι`. -/
structure NetworkCostSharingGame (ι : Type*) (S : ι → Type*) (E : Type*) where
  /-- Resources (edges) used by player `i` under strategy `a`. -/
  resources : ∀ i, S i → Finset E
  /-- Fixed construction cost `c_e` of edge `e`. -/
  edgeCost : E → ℝ
  /-- Cost-sharing method `ξ_e(i, S_e)` assigning player `i`'s share on edge `e`. -/
  share : E → ι → Finset ι → ℝ

namespace NetworkCostSharingGame

section Basic

variable {ι : Type*} {S : ι → Type*} {E : Type*} (G : NetworkCostSharingGame ι S E)

/-- Nonnegativity of cost shares (`ξ_e(i, S_e) ≥ 0`). -/
@[expose] def IsNonneg : Prop :=
  ∀ e i U, 0 ≤ G.share e i U

/-- **Fairness** ([TardosWexler2007], Section 19.3.5, pp. 500-502; p. 501): players not using edge
`e` pay `0`. -/
@[expose] def IsFair : Prop :=
  ∀ e i U, i ∉ U → G.share e i U = 0

/-- **Budget-balance** ([TardosWexler2007], Section 19.3.5, pp. 500-502; p. 501): the shares on
every used edge sum to the edge cost `c_e`. -/
@[expose] def IsBudgetBalanced : Prop :=
  ∀ e (U : Finset ι), U.Nonempty → ∑ i ∈ U, G.share e i U = G.edgeCost e

/-- Set `S_e` of players whose chosen strategies contain resource `e` at profile `s`. -/
@[expose] def users [Fintype ι] [DecidableEq E] (s : ∀ i, S i) (e : E) : Finset ι :=
  Finset.univ.filter fun j => e ∈ G.resources j (s j)

/-- Union of resources used by at least one player at profile `s`. -/
@[expose] def formedEdges [Fintype ι] [DecidableEq E] (s : ∀ i, S i) : Finset E :=
  Finset.univ.biUnion fun i => G.resources i (s i)

/-- Strategic cost-minimization game induced by `G`: player `i` pays the sum of its edge shares. -/
def toCostGame [Fintype ι] [DecidableEq E] : CostGame ι S where
  cost i s := ∑ e ∈ G.resources i (s i), G.share e i (G.users s e)

@[simp]
theorem toCostGame_cost [Fintype ι] [DecidableEq E] (i : ι) (s : ∀ j, S j) :
    G.toCostGame.cost i s = ∑ e ∈ G.resources i (s i), G.share e i (G.users s e) := by
  unfold toCostGame
  rfl

/-- Under budget-balance, the social cost of a profile `s` equals the total cost of the formed
subnetwork `∑ e ∈ formedEdges s, edgeCost e`. -/
theorem socialCost_eq_sum_formedEdges [Fintype ι] [DecidableEq E]
    (hbb : G.IsBudgetBalanced) (s : ∀ i, S i) :
    G.toCostGame.socialCost s = ∑ e ∈ G.formedEdges s, G.edgeCost e := by
  classical
  set U := G.formedEdges s
  have hpad : ∀ i ∈ (Finset.univ : Finset ι),
      G.toCostGame.cost i s =
        ∑ e ∈ U, if e ∈ G.resources i (s i) then G.share e i (G.users s e) else 0 := fun i _ => by
    rw [toCostGame_cost, Finset.sum_ite_mem]
    have hsub : G.resources i (s i) ⊆ U :=
      Finset.subset_biUnion_of_mem (fun j => G.resources j (s j)) (Finset.mem_univ i)
    rw [Finset.inter_eq_right.mpr hsub]
  rw [CostGame.socialCost, Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.mp he
  have hne : (G.users s e).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [← Finset.sum_filter]
  exact hbb e (G.users s e) hne

end Basic

end NetworkCostSharingGame

/-! ### Priority cost-sharing scheme -/

section PriorityScheme

/-- **Ordered-priority cost-sharing method** ([TardosWexler2007], Section 19.3.5, pp. 500-502;
proof of Theorem 19.15, p. 501): given a linear ordering `order : Fin (Fintype.card ι) ≃ ι` of
players, the player in `U` with minimum index `order.symm i` pays the full edge cost `edgeCost e`,
while all other players pay `0`. -/
noncomputable def priorityShare {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (i : ι) (U : Finset ι) : ℝ :=
  if i ∈ U ∧ ∀ j ∈ U, order.symm i ≤ order.symm j then edgeCost e else 0

theorem priorityShare_nonneg {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) {edgeCost : E → ℝ} (hc : ∀ e, 0 ≤ edgeCost e)
    (e : E) (i : ι) (U : Finset ι) :
    0 ≤ priorityShare order edgeCost e i U := by
  unfold priorityShare
  split_ifs
  · exact hc e
  · exact le_rfl

theorem priorityShare_fair {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (i : ι) (U : Finset ι)
    (hi : i ∉ U) :
    priorityShare order edgeCost e i U = 0 := by
  unfold priorityShare
  simp only [hi, false_and, ↓reduceIte]

theorem priorityShare_budgetBalanced {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (U : Finset ι)
    (hU : U.Nonempty) :
    ∑ i ∈ U, priorityShare order edgeCost e i U = edgeCost e := by
  obtain ⟨i₀, hi₀U, hi₀min⟩ := U.exists_min_image order.symm hU
  rw [Finset.sum_eq_single_of_mem i₀ hi₀U]
  · unfold priorityShare
    split_ifs with h
    · rfl
    · exact absurd ⟨hi₀U, hi₀min⟩ h
  · intro i hiU hne
    have hnot : ¬ ∀ j ∈ U, order.symm i ≤ order.symm j := fun hall =>
      hne (order.symm.injective (le_antisymm (hall i₀ hi₀U) (hi₀min i hiU)))
    simp only [priorityShare, hiU, true_and, hnot, ↓reduceIte]

/-- Player `order j`'s cost under `priorityShare` depends only on the strategies of earlier players
`{order r | r < j}`. -/
theorem priorityShare_eq_ite_earlier {ι : Type*} {S : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (resources : ∀ i, S i → Finset E) (edgeCost : E → ℝ)
    (order : Fin (Fintype.card ι) ≃ ι) (s : ∀ i, S i) (j : Fin (Fintype.card ι)) (e : E)
    (he : e ∈ resources (order j) (s (order j))) :
    priorityShare order edgeCost e (order j)
      ((NetworkCostSharingGame.mk resources edgeCost (priorityShare order edgeCost)).users s e) =
      if ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ resources (order r) (s (order r))
      then 0 else edgeCost e := by
  unfold priorityShare NetworkCostSharingGame.users
  have hmem : order j ∈ Finset.univ.filter fun i => e ∈ resources i (s i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  by_cases hex : ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ resources (order r) (s (order r))
  · have ⟨r, hrlt, hre⟩ := hex
    have hnot : ¬ ∀ i ∈ Finset.univ.filter (fun i => e ∈ resources i (s i)),
        order.symm (order j) ≤ order.symm i := fun hall => by
      have hle := hall (order r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩)
      simp only [Equiv.symm_apply_apply] at hle
      exact not_le_of_gt hrlt hle
    split_ifs with h1
    · exact absurd h1.2 hnot
    · rfl
  · have hall : ∀ i ∈ Finset.univ.filter (fun i => e ∈ resources i (s i)),
        order.symm (order j) ≤ order.symm i := by
      intro i hi
      have hie : e ∈ resources i (s i) := (Finset.mem_filter.mp hi).2
      simp only [Equiv.symm_apply_apply]
      by_contra hgt
      push Not at hgt
      have hmem_r : e ∈ resources (order (order.symm i)) (s (order (order.symm i))) := by
        have htrans : ∀ k, order (order.symm i) = k → e ∈ resources k (s k) →
            e ∈ resources (order (order.symm i)) (s (order (order.symm i))) := by
          rintro _ rfl h
          exact h
        exact htrans i (order.apply_symm_apply i) hie
      exact hex ⟨order.symm i, hgt, hmem_r⟩
    split_ifs with h1
    · rfl
    · exact absurd ⟨hmem, hall⟩ h1

/-- Every finite nonempty priority cost-sharing game admits a pure Nash equilibrium, constructed
sequentially in priority order `0, 1, ..., k - 1`. -/
theorem exists_isPureNash_priority {ι : Type*} {S : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (resources : ∀ i, S i → Finset E) (edgeCost : E → ℝ)
    (order : Fin (Fintype.card ι) ≃ ι) :
    ∃ s : ∀ i, S i,
      (NetworkCostSharingGame.mk resources edgeCost
        (priorityShare order edgeCost)).toCostGame.IsPureNash s := by
  let CG : NetworkCostSharingGame ι S E := ⟨resources, edgeCost, priorityShare order edgeCost⟩
  -- Build a profile sequentially so players `order r` (`r < m`) play best responses to earlier
  -- players.
  have hbuild : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ s : ∀ i, S i, ∀ (j : Fin (Fintype.card ι)), j.val < m →
        ∀ a : S (order j),
          CG.toCostGame.cost (order j) s ≤
            CG.toCostGame.cost (order j) (Function.update s (order j) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i => Classical.arbitrary (S i), fun _ hj => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hs⟩ := ih (by omega)
      let jm : Fin (Fintype.card ι) := ⟨m, hm⟩
      obtain ⟨a_best, ha_best⟩ :=
        Finite.exists_min fun a : S (order jm) =>
          CG.toCostGame.cost (order jm) (Function.update s (order jm) a)
      let s' := Function.update s (order jm) a_best
      have hcost_early : ∀ (j : Fin (Fintype.card ι)), j.val < m →
          ∀ (a : S (order j)),
            CG.toCostGame.cost (order j) (Function.update s' (order j) a) =
              CG.toCostGame.cost (order j) (Function.update s (order j) a) := by
        intro j hj a
        simp only [CG, NetworkCostSharingGame.toCostGame_cost, Function.update_self]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := priorityShare_eq_ite_earlier resources edgeCost order
          (Function.update s' (order j) a) j e (by simpa only [Function.update_self] using he)
        have h2 := priorityShare_eq_ite_earlier resources edgeCost order
          (Function.update s (order j) a) j e (by simpa only [Function.update_self] using he)
        rw [h1, h2]
        have heq_ex :
            (∃ r, r < j ∧ e ∈ resources (order r) (Function.update s' (order j) a (order r))) ↔
            (∃ r, r < j ∧ e ∈ resources (order r) (Function.update s (order j) a (order r))) := by
          refine exists_congr fun r => and_congr_right fun hrj => ?_
          have hne_j : order r ≠ order j := fun h => (ne_of_lt hrj) (order.injective h)
          have hne_m : order r ≠ order jm := fun h => by
            have := congrArg Fin.val (order.injective h)
            dsimp only [jm] at this
            omega
          simp only [s', Function.update_of_ne hne_j, Function.update_of_ne hne_m]
        simp only [heq_ex]
      refine ⟨s', fun j hj a => ?_⟩
      by_cases hjm : j.val < m
      · have hs'j : s' (order j) = s (order j) := by
          have hne : order j ≠ order jm := fun h => by
            have := congrArg Fin.val (order.injective h)
            dsimp only [jm] at this
            omega
          simp only [s', Function.update_of_ne hne]
        calc CG.toCostGame.cost (order j) s'
            = CG.toCostGame.cost (order j) (Function.update s' (order j) (s' (order j))) := by
              rw [Function.update_eq_self]
          _ = CG.toCostGame.cost (order j) (Function.update s (order j) (s (order j))) := by
              rw [hs'j, hcost_early j hjm]
          _ = CG.toCostGame.cost (order j) s := by rw [Function.update_eq_self]
          _ ≤ CG.toCostGame.cost (order j) (Function.update s (order j) a) := hs j hjm a
          _ = CG.toCostGame.cost (order j) (Function.update s' (order j) a) :=
              (hcost_early j hjm a).symm
      · have hjeq : j = jm := Fin.ext (by
          dsimp only [jm]
          omega)
        subst hjeq
        have hupd : Function.update s' (order jm) a = Function.update s (order jm) a :=
          Function.update_idem a_best a s
        rw [hupd]
        exact ha_best a
  obtain ⟨s, hs⟩ := hbuild (Fintype.card ι) le_rfl
  refine ⟨s, fun i a => ?_⟩
  have hgoal : ∀ (j : Fin (Fintype.card ι)) (k : ι), order j = k → ∀ b : S k,
      CG.toCostGame.cost k s ≤ CG.toCostGame.cost k (Function.update s k b) := by
    rintro j _ rfl b
    exact hs j j.isLt b
  exact hgoal (order.symm i) i (order.apply_symm_apply i) a

end PriorityScheme

/-! ### Exercise 19.10: Weighted proportional cost sharing lacks an exact potential -/

section WeightedProportional

/-- **Weighted proportional cost-sharing method** ([TardosWexler2007], Exercise 19.10, p. 514):
each player `i ∈ U` pays `edgeCost e * weight i / ∑ j ∈ U, weight j`, and non-users pay `0`. -/
noncomputable def weightedProportionalShare {ι E : Type*} (weight : ι → ℝ) (edgeCost : E → ℝ)
    (e : E) (i : ι) (U : Finset ι) : ℝ :=
  open scoped Classical in
  if i ∈ U then edgeCost e * weight i / ∑ j ∈ U, weight j else 0

theorem weightedProportionalShare_nonneg {ι E : Type*} {weight : ι → ℝ} {edgeCost : E → ℝ}
    (hw : ∀ i, 0 ≤ weight i) (hc : ∀ e, 0 ≤ edgeCost e) (e : E) (i : ι) (U : Finset ι) :
    0 ≤ weightedProportionalShare weight edgeCost e i U := by
  unfold weightedProportionalShare
  split_ifs
  · exact div_nonneg (mul_nonneg (hc e) (hw i)) (Finset.sum_nonneg fun j _ => hw j)
  · exact le_rfl

theorem weightedProportionalShare_fair {ι E : Type*} (weight : ι → ℝ) (edgeCost : E → ℝ)
    (e : E) (i : ι) (U : Finset ι) (hi : i ∉ U) :
    weightedProportionalShare weight edgeCost e i U = 0 := by
  unfold weightedProportionalShare
  simp only [hi, ↓reduceIte]

theorem weightedProportionalShare_budgetBalanced {ι E : Type*} {weight : ι → ℝ}
    (hw : ∀ i, 0 < weight i) (edgeCost : E → ℝ) (e : E) (U : Finset ι) (hU : U.Nonempty) :
    ∑ i ∈ U, weightedProportionalShare weight edgeCost e i U = edgeCost e := by
  have hsum_pos : 0 < ∑ j ∈ U, weight j := Finset.sum_pos (fun j _ => hw j) hU
  have hcongr : ∑ i ∈ U, weightedProportionalShare weight edgeCost e i U =
      ∑ i ∈ U, edgeCost e * weight i / ∑ j ∈ U, weight j :=
    Finset.sum_congr rfl fun i hi => by simp only [weightedProportionalShare, hi, ↓reduceIte]
  rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- Two-player (`w = (1, 2)`), two-parallel-unit-edge weighted proportional cost-sharing game
witnessing Exercise 19.10. -/
@[expose] noncomputable def weightedProportionalCounterexample :
    NetworkCostSharingGame (Fin 2) (fun _ => Bool) Bool where
  resources _ b := {b}
  edgeCost _ := 1
  share := weightedProportionalShare (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2) (fun _ => 1)

private theorem weightedProportionalCounterexample_cost (b₀ b₁ : Bool) :
    weightedProportionalCounterexample.toCostGame.cost 0 ![b₀, b₁] =
      (if b₀ = b₁ then (1 / 3 : ℝ) else 1) ∧
    weightedProportionalCounterexample.toCostGame.cost 1 ![b₀, b₁] =
      (if b₀ = b₁ then (2 / 3 : ℝ) else 1) := by
  have hu : ∀ b : Bool,
      weightedProportionalCounterexample.users ![b₀, b₁] b =
        Finset.univ.filter fun j : Fin 2 => b = ![b₀, b₁] j := fun b => by
    ext j
    simp [NetworkCostSharingGame.users, weightedProportionalCounterexample]
  have h00 : Finset.univ.filter (fun j : Fin 2 => false = ![false, false] j) = {0, 1} := by decide
  have h11 : Finset.univ.filter (fun j : Fin 2 => true = ![true, true] j) = {0, 1} := by decide
  have h01f : Finset.univ.filter (fun j : Fin 2 => false = ![false, true] j) = {0} := by decide
  have h01t : Finset.univ.filter (fun j : Fin 2 => true = ![false, true] j) = {1} := by decide
  have h10t : Finset.univ.filter (fun j : Fin 2 => true = ![true, false] j) = {0} := by decide
  have h10f : Finset.univ.filter (fun j : Fin 2 => false = ![true, false] j) = {1} := by decide
  have hpair : (0 : Fin 2) ≠ 1 := by decide
  rw [NetworkCostSharingGame.toCostGame_cost, NetworkCostSharingGame.toCostGame_cost]
  simp only [hu]
  cases b₀ <;> cases b₁
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h00, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_pair hpair]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h01f, h01t, Finset.mem_singleton]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h10t, h10f, Finset.mem_singleton]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h11, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_pair hpair]
    norm_num

/-- **Exercise 19.10** ([TardosWexler2007], p. 514): weighted proportional cost sharing does not
in general admit an exact potential function (the four-cycle unilateral cost sum on
`weightedProportionalCounterexample` equals `2 / 3 ≠ 0`). -/
theorem not_exists_isExactPotential_weightedProportional :
    ¬ ∃ Φ, weightedProportionalCounterexample.toCostGame.IsExactPotential Φ := by
  rintro ⟨Φ, hΦ⟩
  have h1 := hΦ ![false, false] 0 true
  have h2 := hΦ ![true, false] 1 true
  have h3 := hΦ ![true, true] 0 false
  have h4 := hΦ ![false, true] 1 false
  have hu1 : Function.update ![false, false] (0 : Fin 2) true = ![true, false] := by
    ext i
    fin_cases i <;> rfl
  have hu2 : Function.update ![true, false] (1 : Fin 2) true = ![true, true] := by
    ext i
    fin_cases i <;> rfl
  have hu3 : Function.update ![true, true] (0 : Fin 2) false = ![false, true] := by
    ext i
    fin_cases i <;> rfl
  have hu4 : Function.update ![false, true] (1 : Fin 2) false = ![false, false] := by
    ext i
    fin_cases i <;> rfl
  rw [hu1] at h1
  rw [hu2] at h2
  rw [hu3] at h3
  rw [hu4] at h4
  have c00 := weightedProportionalCounterexample_cost false false
  have c10 := weightedProportionalCounterexample_cost true false
  have c11 := weightedProportionalCounterexample_cost true true
  have c01 := weightedProportionalCounterexample_cost false true
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at c00 c10 c11 c01
  linarith [c00.1, c00.2, c10.1, c10.2, c11.1, c11.2, c01.1, c01.2]

end WeightedProportional

end Cslib.GameTheory
