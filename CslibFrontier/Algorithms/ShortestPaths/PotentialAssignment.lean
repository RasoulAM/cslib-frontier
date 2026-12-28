/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation
public import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Algorithms.Lean.Assignment.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Algorithms.ShortestPaths.DistanceBaseChange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Assignment costs and feasible potentials

Given two indexed families of vertices, use the shortest distances from the first to the second as
assignment costs. Every permutation with finite matched distances gives an upper bound on the
total potential difference. For integer weights, if such a permutation exists, a single integer
potential attains the minimum assignment cost.
Mapping the weights by a monotone additive homomorphism sends this potential to an optimizer
even among all potentials valued in the target preordered group.
When all cross distances are finite, natural multiplicities on the pairs give an attained
weighted objective whose value is certified by an integral transport plan.

For example, on a graph of lower and upper time endpoints, the sum is total window width.
An integer optimizer remains optimal for real schedules. To certify an upper bound, one
walk from each lower endpoint to its assigned upper endpoint suffices.

For each vertex, take the least distance from a source minus that source's assignment price.
Where these values are finite, the triangle inequality gives a partial potential. It extends
to the whole graph, even when no source reaches some vertices.

## Main results

* `IsRealizedByWalks.sum_sub_le_sum_perm` bounds the total potential difference by
  the cost of a permutation.
* `IsShortestDistanceMatrix.exists_perm_isGreatest_sum_sub` gives a minimum-cost permutation
  and identifies its cost as the greatest total difference of a feasible potential.
* `IsShortestDistanceMatrix.exists_transport_isGreatest_sum_nsmul_sub` gives a minimum-cost
  integral transport plan and identifies its cost as the greatest weighted difference.
* `IsShortestDistanceMatrix.exists_isGreatest_sum_sub_map` gives an integer potential that
  maximizes the total difference both before and after mapping the graph weights.

## References

This is an independent formulation using the local Hungarian theorem
`Cslib.Algorithms.Lean.MaxFlow.exists_perm_assignment` and the distance-potential extension
theorem `IsDistanceMatrix.exists_isFeasiblePotential_eqOn`. The weighted result uses
`Cslib.Algorithms.Lean.MaxFlow.exists_minCost_integralTransportPlan`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

open scoped BigOperators

private theorem potential_price_le_of_walk_bound
    {V G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    {D d : V → V → WithTop G} (hd : IsRealizedByWalks D d)
    {h : V → G} (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h)
    {u v : V} {b : G} (hb : d u v ≤ ↑b) : -h u + h v ≤ b := by
  have hfin : d u v ≠ ⊤ := fun he => WithTop.not_top_le_coe _ (he ▸ hb)
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨p, hp, hweight⟩ := hd _ _ _ hw.symm
  have hle : w ≤ b := WithTop.coe_le_coe.mp (hw.le.trans hb)
  rw [add_comm, ← sub_eq_add_neg, sub_le_iff_le_add, add_comm b]
  exact (hh.le_add_walkWeight hp).trans (add_le_add_right (hweight.le.trans hle) _)

/-- Bounds on walk weights along a permutation bound the total potential difference.
Unmatched pairs may be unreachable. -/
theorem IsRealizedByWalks.sum_sub_le_sum_perm
    {V ι G : Type*} [Fintype ι] [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    {D d : V → V → WithTop G} (hd : IsRealizedByWalks D d)
    (s t : ι → V) (σ : Equiv.Perm ι) (b : ι → G) (hb : ∀ i, d (s i) (t (σ i)) ≤ ↑(b i))
    {h : V → G} (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h) :
    (∑ i, (h (t i) - h (s i))) ≤ ∑ i, b i := by
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  exact Lean.Assignment.sum_add_sum_le_sum_perm σ
    (fun i => potential_price_le_of_walk_bound hd hh (hb i))

/-- A feasible assignment dual gives upper bounds at the sources and lower bounds at the targets
that a single graph potential can meet. -/
private theorem exists_potential_of_assignment_dual
    {V ι : Type*} [Finite V] [Finite ι] {d : V → V → WithTop ℤ}
    (hd : IsDistanceMatrix d) (s t : ι → V)
    (hfin : ∀ j, ∃ i, d (s i) (t j) ≠ ⊤) {y z : ι → ℤ}
    (hyz : ∀ i j, (↑(y i + z j) : WithTop ℤ) ≤ d (s i) (t j)) :
    ∃ h : V → ℤ, (distanceGraph d).IsFeasiblePotential (fun _ => True) h ∧
      (∀ i, h (s i) ≤ -y i) ∧ ∀ j, z j ≤ h (t j) := by
  let _ := Fintype.ofFinite ι
  let p (v : V) : WithTop ℤ := Finset.univ.inf fun i => ↑(-y i) + d (s i) v
  have hle (i : ι) (v : V) : p v ≤ ↑(-y i) + d (s i) v :=
    Finset.inf_le (Finset.mem_univ i)
  have hs (i : ι) : p (s i) ≤ ↑(-y i) := by
    simpa only [hd.self, add_zero] using hle i (s i)
  have ht (j : ι) : p (t j) ≠ ⊤ := by
    obtain ⟨i, hj⟩ := hfin j
    exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hj⟩)
      (hle i (t j))
  let S : Set V := {v | p v ≠ ⊤}
  have hcoe {v : V} (hv : v ∈ S) : (↑((p v).untopD 0) : WithTop ℤ) = p v := by
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hv
    simp [← hw]
  obtain ⟨h, hh, he⟩ := hd.exists_isFeasiblePotential_eqOn (S := S)
    (t := fun v => (p v).untopD 0) (by
      intro u hu v hv
      rw [hcoe hu, hcoe hv]
      have hne : (Finset.univ : Finset ι).Nonempty := by
        by_contra! hn
        exact hu (by simp only [p, hn, Finset.inf_empty])
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf _ hne (fun i => ↑(-y i) + d (s i) u)
      change p u = _ at hi
      rw [hi, add_assoc]
      exact (hle i v).trans (add_le_add_right (hd.tri (s i) v u) _))
  refine ⟨h, hh, fun i => ?_, fun j => ?_⟩
  · have hi : s i ∈ S := ne_top_of_le_ne_top WithTop.coe_ne_top (hs i)
    rw [he hi]
    exact WithTop.coe_le_coe.mp ((hcoe hi).trans_le (hs i))
  · have hj : t j ∈ S := ht j
    rw [he hj]
    apply WithTop.coe_le_coe.mp
    rw [hcoe hj]
    refine Finset.le_inf fun i _ => ?_
    simpa only [← WithTop.coe_add, neg_add_cancel_left] using add_le_add_right (hyz i j) ↑(-y i)

/-- An assignment with a tight dual realizes the greatest total potential difference if
its prices bound the distances from below and agree with them on the matched pairs. -/
private theorem isGreatest_sum_sub_of_assignment_dual
    {V : Type*} [Finite V] {n : ℕ} {D d : V → V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d) (s t : Fin n → V) (c : Fin n × Fin n → ℤ)
    (hle : ∀ i j, (↑(c (i, j)) : WithTop ℤ) ≤ d (s i) (t j))
    (σ : Equiv.Perm (Fin n)) (hc : ∀ i, d (s i) (t (σ i)) = ↑(c (i, σ i)))
    {y z : Fin n → ℤ} (hyz : ∀ i j, y i + z j ≤ c (i, j))
    (hcost : (∑ i, c (i, σ i)) = (∑ i, y i) + ∑ j, z j) :
    IsGreatest ((fun h : V → ℤ => ∑ i, (h (t i) - h (s i))) ''
      {h | (distanceGraph D).IsFeasiblePotential (fun _ => True) h})
      (∑ i, c (i, σ i)) := by
  obtain ⟨h, hh, hs, ht⟩ := exists_potential_of_assignment_dual hd.toIsDistanceMatrix s t
    (fun j => ⟨σ.symm j, by simpa only [Equiv.apply_symm_apply] using
      (hc (σ.symm j)).trans_ne WithTop.coe_ne_top⟩)
    (fun i j => (WithTop.coe_le_coe.mpr (hyz i j)).trans (hle i j))
  have hhD := hd.isFeasiblePotential_iff.mpr hh
  have hlo : (∑ i, c (i, σ i)) ≤ ∑ i, (h (t i) - h (s i)) := by
    rw [hcost, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      have hsi := hs i
      have hti := ht i
      omega
  have hub {p : V → ℤ} (hp : (distanceGraph D).IsFeasiblePotential (fun _ => True) p) :=
    hd.walk.sum_sub_le_sum_perm s t σ (fun i => c (i, σ i)) (fun i => (hc i).le) hp
  refine ⟨⟨h, hhD, le_antisymm (hub hhD) hlo⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hub hf

/-- The minimum assignment cost between two indexed families of vertices is the greatest total
potential difference. The families may be empty or contain repeated vertices. -/
theorem IsShortestDistanceMatrix.exists_perm_isGreatest_sum_sub
    {V : Type*} [Finite V] {n : ℕ} {D d : V → V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d) (s t : Fin n → V) (c : Fin n × Fin n → ℤ)
    (hc : ∀ i j, d (s i) (t j) = ↑(c (i, j))) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ τ : Equiv.Perm (Fin n), (∑ i, c (i, σ i)) ≤ ∑ i, c (i, τ i)) ∧
      IsGreatest ((fun h : V → ℤ => ∑ i, (h (t i) - h (s i))) ''
        {h | (distanceGraph D).IsFeasiblePotential (fun _ => True) h})
        (∑ i, c (i, σ i)) := by
  obtain ⟨σ, y, z, hmin, hyz, hcost⟩ := Lean.MaxFlow.exists_perm_assignment c
  exact ⟨σ, hmin, isGreatest_sum_sub_of_assignment_dual hd s t c (fun i j => (hc i j).ge)
    σ (fun i => hc i (σ i)) hyz hcost⟩

/-- For finite cross distances, the minimum integral transport cost with margins `w` on
both families equals the greatest weighted difference of an integer feasible potential.
The families may be empty or contain repeated vertices, and weights may vanish. -/
theorem IsShortestDistanceMatrix.exists_transport_isGreatest_sum_nsmul_sub
    {V ι : Type*} [Finite V] [Fintype ι] {D d : V → V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d) (s t : ι → V) (w : ι → ℕ) (c : ι → ι → ℤ)
    (hc : ∀ i j, d (s i) (t j) = ↑(c i j)) :
    ∃ X : ι → ι → ℕ, Lean.MaxFlow.IsIntegralTransportPlan w w X ∧
      (∀ Y : ι → ι → ℕ, Lean.MaxFlow.IsIntegralTransportPlan w w Y →
        (∑ i, ∑ j, X i j • c i j) ≤ ∑ i, ∑ j, Y i j • c i j) ∧
      IsGreatest ((fun h : V → ℤ => ∑ i, w i • (h (t i) - h (s i))) ''
        {h | (distanceGraph D).IsFeasiblePotential (fun _ => True) h})
        (∑ i, ∑ j, X i j • c i j) := by
  obtain ⟨X, y, z, hX, hmin, hyz, hcost⟩ :=
    Lean.MaxFlow.exists_minCost_integralTransportPlan (p := w) (q := w) c rfl
  obtain ⟨h, hh, hs, ht⟩ := exists_potential_of_assignment_dual hd.toIsDistanceMatrix s t
    (fun i => ⟨i, (hc i i).trans_ne WithTop.coe_ne_top⟩)
    (fun i j => (WithTop.coe_le_coe.mpr (hyz i j)).trans_eq (hc i j).symm)
  have hlo : (∑ i, ∑ j, X i j • c i j) ≤ ∑ i, w i • (h (t i) - h (s i)) := by
    rw [hcost, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← nsmul_add]
      exact nsmul_le_nsmul_right (show y i + z i ≤ h (t i) - h (s i) by
        have := hs i
        have := ht i
        omega) _
  have hub {p : V → ℤ} (hp : (distanceGraph D).IsFeasiblePotential (fun _ => True) p) :
      (∑ i, w i • (p (t i) - p (s i))) ≤ ∑ i, ∑ j, X i j • c i j := by
    simp only [sub_eq_add_neg, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    exact hX.dualValue_le_cost (y := fun i => -p (s i)) (z := fun j => p (t j))
      (fun i j => potential_price_le_of_walk_bound hd.walk hp (hc i j).le)
  have hhD := hd.isFeasiblePotential_iff.mpr hh
  refine ⟨X, hX, hmin, ⟨h, hhD, le_antisymm (hub hhD) hlo⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hub hp

/-- If some permutation has finite matched distances, a single integer potential attains the
greatest total difference in the original graph and, after mapping its values, in the graph
whose finite weights are mapped by `f`. -/
theorem IsShortestDistanceMatrix.exists_isGreatest_sum_sub_map
    {V G : Type*} [Finite V] [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    {n : ℕ} {D d : V → V → WithTop ℤ} (hd : IsShortestDistanceMatrix D d)
    (s t : Fin n → V) (hfin : ∃ τ : Equiv.Perm (Fin n), ∀ i, d (s i) (t (τ i)) ≠ ⊤)
    (f : ℤ →+ G) (hf : Monotone f) :
    ∃ h : V → ℤ, (distanceGraph D).IsFeasiblePotential (fun _ => True) h ∧
      IsGreatest ((fun p : V → G => ∑ i, (p (t i) - p (s i))) ''
        {p | (distanceGraph (fun i j => (D i j).map f)).IsFeasiblePotential (fun _ => True) p})
        (∑ i, (f (h (t i)) - f (h (s i)))) ∧
      IsGreatest ((fun p : V → ℤ => ∑ i, (p (t i) - p (s i))) ''
        {p | (distanceGraph D).IsFeasiblePotential (fun _ => True) p})
        (∑ i, (h (t i) - h (s i))) := by
  obtain ⟨τ, hτ⟩ := hfin
  let c₀ : Fin n × Fin n → ℤ := fun (i, j) => (d (s i) (t j)).untopD 0
  obtain ⟨ρ, _, _, hmin₀, _, _⟩ := Lean.MaxFlow.exists_perm_assignment c₀
  -- One penalty exceeds the gap between the unpenalized minimum and the finite witness.
  let P := (∑ i, c₀ (i, τ i)) - (∑ i, c₀ (i, ρ i)) + 1
  have hP : 0 ≤ P := by
    dsimp [P]
    have := hmin₀ τ
    omega
  let penalty (i j : Fin n) : ℤ := if d (s i) (t j) = ⊤ then P else 0
  let c : Fin n × Fin n → ℤ := fun (i, j) => c₀ (i, j) + penalty i j
  have hc (i j : Fin n) (hij : d (s i) (t j) ≠ ⊤) : d (s i) (t j) = ↑(c (i, j)) := by
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hij
    change d (s i) (t j) = ↑(c₀ (i, j) + penalty i j)
    rw [show penalty i j = 0 from ite_eq_right hij, add_zero]
    simp only [c₀, ← hw, WithTop.untopD_coe]
  have hle (i j : Fin n) : (↑(c (i, j)) : WithTop ℤ) ≤ d (s i) (t j) := by
    by_cases hij : d (s i) (t j) = ⊤
    · rw [hij]
      exact le_top
    · exact (hc i j hij).ge
  obtain ⟨σ, y, z, hmin, hyz, heq⟩ := Lean.MaxFlow.exists_perm_assignment c
  have hσ (i : Fin n) : d (s i) (t (σ i)) ≠ ⊤ := by
    intro hi
    have hpen : P ≤ ∑ j, penalty j (σ j) := by
      calc
        P = penalty i (σ i) := (ite_eq_left hi).symm
        _ ≤ ∑ j, penalty j (σ j) :=
          Finset.single_le_sum (f := fun j => penalty j (σ j)) (fun j _ => by
            dsimp [penalty]
            split <;> omega) (Finset.mem_univ i)
    have hτpen (j : Fin n) : penalty j (τ j) = 0 := ite_eq_right (hτ j)
    have hbest : (∑ j, c₀ (j, σ j)) + (∑ j, penalty j (σ j)) ≤ ∑ j, c₀ (j, τ j) := by
      simpa only [c, Finset.sum_add_distrib, hτpen, Finset.sum_const_zero, add_zero] using hmin τ
    dsimp [P] at hpen
    have := hmin₀ σ
    omega
  have hcσ (i : Fin n) := hc i (σ i) (hσ i)
  obtain ⟨⟨h, hh, hcost⟩, hmax⟩ :=
    isGreatest_sum_sub_of_assignment_dual hd s t c hle σ hcσ hyz heq
  change (∑ i, (h (t i) - h (s i))) = _ at hcost
  have hcost' : (∑ i, (f (h (t i)) - f (h (s i)))) = ∑ i, f (c (i, σ i)) := by
    simpa only [map_sum, map_sub] using congrArg f hcost
  refine ⟨h, hh, ⟨⟨fun v => f (h v), isFeasiblePotential_distanceGraph_map hh f hf, rfl⟩, ?_⟩,
    ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hcost']
    exact (hd.walk.map f).sum_sub_le_sum_perm s t σ (fun i => f (c (i, σ i)))
      (fun i => by rw [hcσ, WithTop.map_coe]) hp
  · rw [hcost]
    exact ⟨⟨h, hh, hcost⟩, hmax⟩

/-- The source 0 cannot reach 2, but both constrain the target 1. -/
private def oneWay (i j : Fin 3) : WithTop ℤ :=
  if i = j then 0 else if j = 1 then ↑(if i = 0 then (-1 : ℤ) else -3) else ⊤

private theorem oneWay_shortest : IsShortestDistanceMatrix oneWay (zeroDiag oneWay) :=
  isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [0, 1, 2]) (by decide)
    (close_eq_inr_self (by decide) _)

-- The two copies of 0 → 1 attain a total of -2. The potential must also
-- satisfy the incoming edge of weight -3 from the unreachable vertex 2.
private example : IsGreatest ((fun h : Fin 3 → ℤ => h 1 - h 0 + (h 1 - h 0)) ''
    {h | (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h}) (-2) := by
  obtain ⟨_, _, h⟩ := oneWay_shortest.exists_perm_isGreatest_sum_sub (n := 2)
    (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ _ => rfl)
  have hcost : (-1 : ℤ) + -1 = -2 := by decide
  simpa only [Fin.sum_univ_two, hcost] using h

-- Both indices use the same endpoints, and the source cannot reach vertex 2.
private example : zeroDiag oneWay 0 2 = ⊤ ∧
    IsGreatest ((fun h : Fin 3 → ℤ => (2 : ℕ) • (h 1 - h 0) + (h 1 - h 0)) ''
      {h | (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h}) (-3) := by
  let w (i : Fin 2) : ℕ := if i = 0 then 2 else 1
  have hw₀ : w 0 = 2 := rfl
  have hw₁ : w 1 = 1 := rfl
  obtain ⟨X, hX, _, hbest⟩ := oneWay_shortest.exists_transport_isGreatest_sum_nsmul_sub
    (fun _ : Fin 2 => 0) (fun _ => 1) w (fun _ _ => -1) (fun _ _ => rfl)
  have hrow (i : Fin 2) : (∑ j, X i j • (-1 : ℤ)) = w i • (-1 : ℤ) := by
    rw [Fin.sum_univ_two, ← add_nsmul, ← Fin.sum_univ_two (f := X i), hX.row_sum]
  have hcost : (∑ i, ∑ j, X i j • (-1 : ℤ)) = -3 := by
    simp only [hrow]
    decide
  rw [hcost] at hbest
  exact ⟨rfl, by simpa only [Fin.sum_univ_two, hw₀, hw₁, one_nsmul] using hbest⟩

-- Vertex 2 cannot reach 0. The swapped pairs 0 → 0 and 2 → 1 still bound the sum,
-- even with the loose bound -2 on the second walk of weight -3.
private example (h : Fin 3 → ℤ)
    (hh : (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h) :
    h 1 - h 0 + (h 0 - h 2) ≤ -2 := by
  have hub := oneWay_shortest.walk.sum_sub_le_sum_perm
    (fun i : Fin 2 => if i = 0 then 0 else 2) (fun i => if i = 0 then 1 else 0)
    (Equiv.swap 0 1) (fun i => if i = 0 then 0 else -2) (by decide) hh
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hub
  exact hub

-- The swapped pairs attain -3 even though the pair 2 → 0 is unreachable.
private example : zeroDiag oneWay 2 0 = ⊤ ∧
    IsGreatest ((fun h : Fin 3 → ℤ => h 1 - h 0 + (h 0 - h 2)) ''
      {h | (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h}) (-3) := by
  let s (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2
  let t (i : Fin 2) : Fin 3 := if i = 0 then 1 else 0
  have hfin : ∃ σ : Equiv.Perm (Fin 2), ∀ i, zeroDiag oneWay (s i) (t (σ i)) ≠ ⊤ :=
    ⟨Equiv.swap 0 1, by decide⟩
  obtain ⟨h, hh, _, hmax⟩ := oneWay_shortest.exists_isGreatest_sum_sub_map s t hfin
    (AddMonoidHom.id ℤ) monotone_id
  let p (v : Fin 3) : ℤ := if v = 0 then 0 else if v = 1 then -1 else 2
  have hp : (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) p :=
    isFeasiblePotential_distanceGraph_iff.mpr (by decide)
  have hlo : (∑ i, (p (t i) - p (s i))) ≤ ∑ i, (h (t i) - h (s i)) :=
    hmax.2 ⟨p, hp, rfl⟩
  have hval : (∑ i, (p (t i) - p (s i))) = -3 := by decide
  rw [hval] at hlo
  let b (i : Fin 2) : ℤ := if i = 0 then 0 else -3
  have hub := oneWay_shortest.walk.sum_sub_le_sum_perm s t (Equiv.swap 0 1) b (by decide) hh
  have hbound : (∑ i, b i) = -3 := by decide
  rw [hbound] at hub
  rw [le_antisymm hub hlo] at hmax
  refine ⟨rfl, ?_⟩
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [Fin.sum_univ_two, s, t, ite_eq_left rfl, ite_true, ite_eq_right hne] using hmax

-- The zero homomorphism ties the negative weights with zero while preserving the missing arc.
private example :
    (oneWay 0 2).map (0 : ℤ →+ ℤ) = ⊤ ∧
    IsGreatest ((fun h : Fin 3 → ℤ => h 1 - h 0 + (h 1 - h 0)) ''
      {h | (distanceGraph (fun i j => (oneWay i j).map (0 : ℤ →+ ℤ))).IsFeasiblePotential
        (fun _ => True) h}) 0 := by
  obtain ⟨_, _, hmax, _⟩ := oneWay_shortest.exists_isGreatest_sum_sub_map (n := 2)
    (fun _ => 0) (fun _ => 1) ⟨Equiv.refl _, fun _ => WithTop.coe_ne_top⟩
    (0 : ℤ →+ ℤ) (fun _ _ _ => le_rfl)
  refine ⟨rfl, ?_⟩
  simpa only [Fin.sum_univ_two, zero_apply, sub_self, add_zero] using hmax

end Cslib.Algorithms.ShortestPaths
