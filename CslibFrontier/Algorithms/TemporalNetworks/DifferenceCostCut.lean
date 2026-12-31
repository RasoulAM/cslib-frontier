/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.Indexed
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cut encoding for signed subset moves on integer schedules

This independent formulation of a fixed-sign subset step uses the integer objective and
distance-graph constraints of `DifferenceCostDescent`. The cut source is an extra vertex.
The sink represents the fixed origin, and the free events on the source side are moved.

For a penalty at duration `z`, let `a = ψ (z + q) - ψ z` and `b = ψ (z - q) - ψ z`.
With membership indicators `x`, the penalty change is the sum of the two unary terms
`a * x_dst - a * x_src` and a capacity `a + b` on the tail-only crossing. A negative
unary coefficient contributes a constant offset through its source terminal arc. The
adjacent second difference at `z` makes `a + b` nonnegative for either unit sign.

The STN specialization fixes the origin at the sink and encodes saturated bounds
with hard arcs of capacity one greater than all ordinary capacities combined.
For a unit move from a feasible schedule, this threshold detects exactly the moves
that violate a bound.

## Main definitions

* `differenceCostCutNetwork` constructs the indexed integral network.
* `differenceCostMoveOfCut` reads its source-side free events.

## Main results

* `differenceCostCut_encoding` characterizes feasibility by the capacity threshold and
  gives the exact capacity of each feasible move, including the common offset.
* `differenceCostCut_decode_minimum` turns a minimum cut into a feasible move of least
  integer cost for the prescribed sign.
* `differenceCostCut_exists_optimal_move` obtains a minimum cut from the indexed
  max-flow/min-cut theorem and certifies its decoded move.

## References

[Murota, *Discrete Convex Analysis*][Murota2003], §10.3.1, pp. 305–307, gives background
on signed subset steps. [Kolmogorov and Zabih (2004)][KolmogorovZabih2004], §4.1 and
Table 2, p. 151, describe the classical binary pairwise cut construction used for
the ordinary arcs. With label 0 on the source side, their crossing coefficient
`B + C - A - D` is `a + b`. Their unary terminal arcs represent the unary terms
up to a constant.

The delta here equals the full integer cost difference, which
is also the quantity computed by the private `crossingScore` in `DifferenceCostDescent`.
The solver interface certifies the choice of a single step. Executable integration
would require connecting a cut solver to a descent routine and proving termination.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.ShortestPaths
open scoped BigOperators

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
variable (D : Option V → Option V → WithTop ℤ)
variable (src dst : ι → Option V) (penalty : ι → ℤ → ℤ) (s : Option V → ℤ) (q : ℤ)

/-- Arc identifiers of the move network. The first summand indexes the penalty crossing and
its two unary arcs separately for each penalty. The second indexes the ordered hard bounds. -/
abbrev DifferenceCostCutArc (V ι : Type*) := (ι ⊕ (ι ⊕ ι)) ⊕ (Option V × Option V)

private def slope (i : ι) : ℤ :=
  let z := s (dst i) - s (src i)
  penalty i (z + q) - penalty i z

private def unaryTail (w : ℤ) (v : Option V) : Option (Option V) :=
  if w < 0 then none else some v

private def unaryHead (w : ℤ) (v : Option V) : Option (Option V) :=
  if w < 0 then some v else some none

private def ordinary (src dst : ι → Option V) (penalty : ι → ℤ → ℤ) (s : Option V → ℤ)
    (q : ℤ) : IndexedNetwork (Option (Option V)) (ι ⊕ (ι ⊕ ι)) where
  s := none
  t := some none
  tail
    | .inl i => some (src i)
    | .inr (.inl i) => unaryTail (slope src dst penalty s q i) (dst i)
    | .inr (.inr i) => unaryTail (-slope src dst penalty s q i) (src i)
  head
    | .inl i => some (dst i)
    | .inr (.inl i) => unaryHead (slope src dst penalty s q i) (dst i)
    | .inr (.inr i) => unaryHead (-slope src dst penalty s q i) (src i)
  cap
    | .inl i => (slope src dst penalty s q i + slope src dst penalty s (-q) i).toNat
    | .inr (.inl i) => (slope src dst penalty s q i).natAbs
    | .inr (.inr i) => (-slope src dst penalty s q i).natAbs

/-- The common offset added to the integer move delta. Each penalty contributes the sum
of the magnitudes of its negative unary coefficients. -/
def differenceCostCutOffset : ℤ :=
  ∑ i, ((slope src dst penalty s q i).natAbs : ℤ)

/-- One more than the sum of all ordinary arc capacities. If a cut encodes a unit move from a
feasible schedule and that move violates a bound, the cut has at least this capacity. -/
def differenceCostCutThreshold : ℕ :=
  (∑ e, (ordinary src dst penalty s q).cap e) + 1

private def hardTail (q : ℤ) (p : Option V × Option V) : Option (Option V) :=
  some (if q = 1 then p.2 else p.1)

private def hardHead (q : ℤ) (p : Option V × Option V) : Option (Option V) :=
  some (if q = 1 then p.1 else p.2)

/-- The network for a unit move of sign `q`. The source is `none`, the sink (the
schedule origin) is `some none`, and each free event `v` is represented by `some (some v)`. -/
def differenceCostCutNetwork : IndexedNetwork (Option (Option V)) (DifferenceCostCutArc V ι) where
  s := none
  t := some none
  tail := Sum.elim (ordinary src dst penalty s q).tail (hardTail q)
  head := Sum.elim (ordinary src dst penalty s q).head (hardHead q)
  cap := Sum.elim (ordinary src dst penalty s q).cap fun p =>
    if D p.1 p.2 = ↑(s p.2 - s p.1) then differenceCostCutThreshold src dst penalty s q else 0

omit [Fintype V] [DecidableEq V] in
/-- Each penalty contributes the magnitude of its signed first difference to the offset. -/
theorem differenceCostCutOffset_eq :
    differenceCostCutOffset src dst penalty s q =
      ∑ i, let z := s (dst i) - s (src i)
           ((penalty i (z + q) - penalty i z).natAbs : ℤ) := by
  unfold differenceCostCutOffset slope
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The threshold exceeds the sum of the penalty crossing and unary capacities by one. -/
theorem differenceCostCutThreshold_eq :
    differenceCostCutThreshold src dst penalty s q =
      (∑ e : ι ⊕ (ι ⊕ ι), (differenceCostCutNetwork D src dst penalty s q).cap (.inl e)) + 1 := by
  unfold differenceCostCutThreshold differenceCostCutNetwork
  rfl

omit [Fintype V] [DecidableEq V] in
/-- A penalty's crossing arc follows its endpoints. Its capacity is the sum of the two signed
penalty increments, clipped at zero. For a unit sign this sum is the adjacent second difference
at the incumbent duration. -/
theorem differenceCostCutNetwork_crossing (i : ι) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let e : DifferenceCostCutArc V ι := .inl (.inl i)
    let z := s (dst i) - s (src i)
    N.tail e = some (src i) ∧ N.head e = some (dst i) ∧
      N.cap e = ((penalty i (z + q) - penalty i z) + (penalty i (z - q) - penalty i z)).toNat := by
  unfold differenceCostCutNetwork ordinary slope
  exact ⟨rfl, rfl, by simp only [sub_eq_add_neg, Sum.elim_inl]⟩

omit [Fintype V] [DecidableEq V] in
/-- The destination unary arc sends a negative coefficient from the source terminal and a
nonnegative coefficient to the sink terminal. Its capacity is the coefficient's magnitude. -/
theorem differenceCostCutNetwork_destinationUnary (i : ι) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let e : DifferenceCostCutArc V ι := .inl (.inr (.inl i))
    let z := s (dst i) - s (src i)
    let w := penalty i (z + q) - penalty i z
    N.tail e = (if w < 0 then N.s else some (dst i)) ∧
      N.head e = (if w < 0 then some (dst i) else N.t) ∧ N.cap e = w.natAbs := by
  unfold differenceCostCutNetwork ordinary slope unaryTail unaryHead
  exact ⟨rfl, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- The source unary arc uses the opposite coefficient at the penalty's source event. -/
theorem differenceCostCutNetwork_sourceUnary (i : ι) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let e : DifferenceCostCutArc V ι := .inl (.inr (.inr i))
    let z := s (dst i) - s (src i)
    let w := -(penalty i (z + q) - penalty i z)
    N.tail e = (if w < 0 then N.s else some (src i)) ∧
      N.head e = (if w < 0 then some (src i) else N.t) ∧ N.cap e = w.natAbs := by
  unfold differenceCostCutNetwork ordinary slope unaryTail unaryHead
  exact ⟨rfl, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- A hard arc reverses the bound orientation exactly when `q = 1`. It has threshold capacity
exactly when the bound is tight and has zero capacity otherwise. -/
theorem differenceCostCutNetwork_hard (u v : Option V) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let e : DifferenceCostCutArc V ι := .inr (u, v)
    N.tail e = some (if q = 1 then v else u) ∧
      N.head e = some (if q = 1 then u else v) ∧
      N.cap e = (if D u v = ↑(s v - s u) then differenceCostCutThreshold src dst penalty s q
                  else 0) := by
  unfold differenceCostCutNetwork hardTail hardHead
  exact ⟨rfl, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- The source terminal is the extra vertex, distinct from all schedule vertices. -/
@[simp] theorem differenceCostCutNetwork_source :
    (differenceCostCutNetwork D src dst penalty s q).s = none := by
  unfold differenceCostCutNetwork
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The sink terminal represents the fixed schedule origin. -/
@[simp] theorem differenceCostCutNetwork_sink :
    (differenceCostCutNetwork D src dst penalty s q).t = some none := by
  unfold differenceCostCutNetwork
  rfl

/-- Decode the free events on the source side of a cut. -/
def differenceCostMoveOfCut (C : Finset (Option (Option V))) : Finset V :=
  Finset.univ.filter fun v => some (some v) ∈ C

/-- A free event is decoded exactly when its vertex lies on the source side. -/
@[simp] theorem mem_differenceCostMoveOfCut {C : Finset (Option (Option V))} {v : V} :
    v ∈ differenceCostMoveOfCut C ↔ some (some v) ∈ C := by
  simp only [differenceCostMoveOfCut, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Integer cost of the moved schedule minus integer cost of the original schedule,
before testing the hard bounds. -/
def differenceCostMoveDelta (S : Finset V) : ℤ :=
  integerDifferenceCost src dst penalty (anchoredScheduleMove (fun v => decide (v ∈ S)) q s) -
    integerDifferenceCost src dst penalty s

omit [Fintype V] in
/-- The move delta is the difference of the integer costs after and before the anchored move. -/
theorem differenceCostMoveDelta_eq (S : Finset V) :
    differenceCostMoveDelta src dst penalty s q S =
      integerDifferenceCost src dst penalty (anchoredScheduleMove (fun v => decide (v ∈ S)) q s) -
        integerDifferenceCost src dst penalty s := by
  unfold differenceCostMoveDelta
  rfl

private theorem move_of_cut (C : Finset (Option (Option V))) (ht : some none ∉ C) (v : Option V) :
    anchoredScheduleMove (fun u => decide (u ∈ differenceCostMoveOfCut C)) q s v =
      s v + (if some v ∈ C then q else 0) := by
  cases v <;> simp [anchoredScheduleMove, ht]

private def cutTerm {E : Type*} (N : IndexedNetwork (Option (Option V)) E)
    (C : Finset (Option (Option V))) (e : E) : ℕ :=
  if N.tail e ∈ C ∧ N.head e ∉ C then N.cap e else 0

private theorem capacity_split (C : Finset (Option (Option V))) :
    let N := differenceCostCutNetwork D src dst penalty s q
    N.cutCapacity C = (ordinary src dst penalty s q).cutCapacity C + ∑ p, cutTerm N C (.inr p) := by
  dsimp only
  simp only [IndexedNetwork.cutCapacity_eq_sum, Fintype.sum_sum_type]
  rfl

private theorem bound_iff (C : Finset (Option (Option V))) (ht : some none ∉ C)
    {q : ℤ} (hq : q = 1 ∨ q = -1) (u v : Option V)
    (hs : (s v : WithTop ℤ) ≤ s u + D u v) :
    let t := anchoredScheduleMove (fun a => decide (a ∈ differenceCostMoveOfCut C)) q s
    (t v : WithTop ℤ) ≤ t u + D u v ↔
      ¬ ((hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C) ∧ D u v = ↑(s v - s u)) := by
  dsimp only
  rw [move_of_cut s q C ht, move_of_cut s q C ht]
  cases hD : D u v with
  | top =>
    simp only [WithTop.add_top, le_top, WithTop.top_ne_coe, and_false, not_false_eq_true]
  | coe w =>
    rw [hD, ← WithTop.coe_add, WithTop.coe_le_coe] at hs
    simp only [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_inj]
    rcases hq with rfl | rfl <;>
      by_cases hu : some u ∈ C <;> by_cases hv : some v ∈ C <;>
      simp [hardTail, hardHead, hu, hv] <;> omega

omit [Fintype V] in
private theorem hard_cutTerm (C : Finset (Option (Option V))) (u v : Option V) :
    cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr (u, v)) =
      if (hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C) ∧ D u v = ↑(s v - s u) then
        differenceCostCutThreshold src dst penalty s q else 0 := by
  change (if hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C then
    (if D u v = ↑(s v - s u) then differenceCostCutThreshold src dst penalty s q else 0)
    else 0) = _
  simp only [ite_and]

private theorem hard_zero_iff (C : Finset (Option (Option V))) (ht : some none ∉ C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (p : Option V × Option V) :
    cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 ↔
      let t := anchoredScheduleMove (fun a => decide (a ∈ differenceCostMoveOfCut C)) q s
      (t p.2 : WithTop ℤ) ≤ t p.1 + D p.1 p.2 := by
  have hb := (isFeasiblePotential_distanceGraph_iff.mp hs) p.1 p.2
  obtain ⟨u, v⟩ := p
  have hbound := bound_iff D s C ht hq u v hb
  dsimp only at hbound ⊢
  rw [hbound, hard_cutTerm]
  split <;> simp_all [differenceCostCutThreshold]

private theorem below_threshold (C : Finset (Option (Option V))) (ht : some none ∉ C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    let N := differenceCostCutNetwork D src dst penalty s q
    N.cutCapacity C < differenceCostCutThreshold src dst penalty s q ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True)
        (anchoredScheduleMove (fun a => decide (a ∈ differenceCostMoveOfCut C)) q s) := by
  dsimp only
  rw [capacity_split D src dst penalty s q C, isFeasiblePotential_distanceGraph_iff]
  constructor
  · intro h u v
    apply (hard_zero_iff D src dst penalty s q C ht hq hs (u, v)).mp
    by_contra hn
    let N := differenceCostCutNetwork D src dst penalty s q
    have hterm : cutTerm N C (.inr (u, v)) = differenceCostCutThreshold src dst penalty s q := by
      dsimp only [N] at hn ⊢
      rw [hard_cutTerm] at hn ⊢
      split <;> simp_all
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun p => cutTerm N C (.inr p)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u, v))
    rw [hterm] at hle
    change _ + (∑ p, cutTerm N C (.inr p)) < _ at h
    omega
  · intro h
    have hz : ∀ p, cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 :=
      fun p => (hard_zero_iff D src dst penalty s q C ht hq hs p).mpr (h p.1 p.2)
    simp only [hz, Finset.sum_const_zero, add_zero, differenceCostCutThreshold]
    apply Nat.lt_succ_of_le
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem slope_add_nonneg (hq : q = 1 ∨ q = -1)
    (i : ι)
    (hcurvature : let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    0 ≤ slope src dst penalty s q i + slope src dst penalty s (-q) i := by
  dsimp only at hcurvature
  rcases hq with rfl | rfl <;>
    simp only [slope, neg_neg, ← sub_eq_add_neg] <;> omega

omit [Fintype V] in
private theorem unary_value (C : Finset (Option (Option V))) (hs : none ∈ C)
    (ht : some none ∉ C) (v : Option V) (w : ℤ) :
    ((if unaryTail w v ∈ C ∧ unaryHead w v ∉ C then w.natAbs else 0 : ℕ) : ℤ) =
      (if some v ∈ C then w else 0) + ((-w).toNat : ℤ) := by
  by_cases hw : w < 0
  · have hw' : 0 ≤ -w := by omega
    by_cases hv : some v ∈ C <;>
      simp [unaryTail, unaryHead, hw, hs, hv, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hw),
        Int.toNat_of_nonneg hw']
  · have hw' : 0 ≤ w := by omega
    have hz : (-w).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    by_cases hv : some v ∈ C <;>
      simp [unaryTail, unaryHead, hw, ht, hv, hz, Int.natAbs_of_nonneg hw']

private theorem ordinary_value (C : Finset (Option (Option V))) (hs : none ∈ C)
    (ht : some none ∉ C) (hq : q = 1 ∨ q = -1)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    ((ordinary src dst penalty s q).cutCapacity C : ℤ) =
      differenceCostMoveDelta src dst penalty s q (differenceCostMoveOfCut C) +
        differenceCostCutOffset src dst penalty s q := by
  rw [IndexedNetwork.cutCapacity_eq_sum]
  change ((∑ e, cutTerm (ordinary src dst penalty s q) C e : ℕ) : ℤ) = _
  simp only [Fintype.sum_sum_type, Nat.cast_add, Nat.cast_sum,
    differenceCostMoveDelta_eq, integerDifferenceCost,
    differenceCostCutOffset, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [cutTerm, ordinary]
  rw [unary_value C hs ht, unary_value C hs ht, move_of_cut s q C ht, move_of_cut s q C ht]
  have hnonneg := Int.toNat_of_nonneg (slope_add_nonneg src dst penalty s q hq i (hcurvature i))
  let a := slope src dst penalty s q i
  have hoff : ((-a).toNat : ℤ) + (a.toNat : ℤ) = a.natAbs := by omega
  by_cases hu : some (src i) ∈ C <;> by_cases hv : some (dst i) ∈ C
  all_goals
    simp only [hu, hv, not_true_eq_false, not_false_eq_true, and_true, and_false,
      ite_true, ite_false, Nat.cast_zero, Int.neg_neg, hnonneg]
    have hdiff (x y : ℤ) : s (dst i) + x - (s (src i) + y) =
        s (dst i) - s (src i) + (x - y) := by omega
    rw [hdiff]
    simp only [sub_self, add_zero, sub_zero, zero_sub]
    simp only [slope, a] at hoff ⊢
    omega

/-- A cut encodes a feasible move exactly when its capacity is below the hard-arc
threshold. For a feasible move, capacity is the integer cost delta plus the common offset.
Only the adjacent second difference at each incumbent penalty duration is required to be
nonnegative. -/
theorem differenceCostCut_encoding {C : Finset (Option (Option V))}
    (hC : (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let S := differenceCostMoveOfCut C
    let t := anchoredScheduleMove (fun v => decide (v ∈ S)) q s
    let feasible := (distanceGraph D).IsFeasiblePotential (fun _ => True) t
    (N.cutCapacity C < differenceCostCutThreshold src dst penalty s q ↔ feasible) ∧
    (feasible → (N.cutCapacity C : ℤ) =
      differenceCostMoveDelta src dst penalty s q S +
        differenceCostCutOffset src dst penalty s q) := by
  have hlt := below_threshold D src dst penalty s q C hC.2 hq hs
  refine ⟨hlt, fun hf => ?_⟩
  have hz p : cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 :=
    (hard_zero_iff D src dst penalty s q C hC.2 hq hs p).mpr
      (isFeasiblePotential_distanceGraph_iff.mp hf p.1 p.2)
  simp only [capacity_split D src dst penalty s q C, hz, Finset.sum_const_zero, add_zero]
  exact ordinary_value src dst penalty s q C hC.1 hC.2 hq hcurvature

private theorem exists_cut_decodes (S : Finset V) :
    ∃ C, (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut C ∧
      differenceCostMoveOfCut C = S := by
  let event : V ↪ Option (Option V) :=
    ⟨fun v => some (some v), fun _ _ h => Option.some.inj (Option.some.inj h)⟩
  let C := insert none (S.map event)
  refine ⟨C, ?_, ?_⟩
  · change none ∈ C ∧ some none ∉ C
    have hne (v : V) : event v ≠ some none := by
      change some (some v) ≠ some none
      simp
    simp [C, Finset.mem_map, hne]
  · ext v
    rw [mem_differenceCostMoveOfCut]
    change some (some v) ∈ insert none (S.map event) ↔ v ∈ S
    rw [Finset.mem_insert, or_iff_right (by simp)]
    exact Finset.mem_map' event

/-- A minimum cut decodes to a feasible anchored move of least integer cost among the
feasible anchored moves of the prescribed unit sign. Curvature is required only at each
incumbent penalty duration. -/
theorem differenceCostCut_decode_minimum {C : Finset (Option (Option V))}
    (hC : (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut C)
    (hmin : ∀ T, (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut T →
      (differenceCostCutNetwork D src dst penalty s q).cutCapacity C ≤
        (differenceCostCutNetwork D src dst penalty s q).cutCapacity T)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    let t := anchoredScheduleMove (fun v => decide (v ∈ differenceCostMoveOfCut C)) q s
    (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      ∀ T : Finset V, let u := anchoredScheduleMove (fun v => decide (v ∈ T)) q s
        (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
          integerDifferenceCost src dst penalty t ≤ integerDifferenceCost src dst penalty u := by
  let N := differenceCostCutNetwork D src dst penalty s q
  have hsource : N.aggregate.IsCut {none} := by
    change none ∈ ({none} : Finset (Option (Option V))) ∧
      some none ∉ ({none} : Finset (Option (Option V)))
    simp
  have hempty :
      anchoredScheduleMove (fun v => decide (v ∈ differenceCostMoveOfCut {none})) q s = s := by
    funext v
    rw [move_of_cut s q {none} hsource.2]
    simp
  have hsource_lt := (below_threshold D src dst penalty s q {none} hsource.2 hq hs).2
    (hempty.symm ▸ hs)
  have hencoding := differenceCostCut_encoding D src dst penalty s q hC hq hs hcurvature
  have hf := hencoding.1.mp (lt_of_le_of_lt (hmin {none} hsource) hsource_lt)
  refine ⟨hf, fun T hT => ?_⟩
  obtain ⟨CT, hCT, hdecode⟩ := exists_cut_decodes D src dst penalty s q T
  have hcost := (differenceCostCut_encoding D src dst penalty s q hCT hq hs hcurvature).2
  rw [hdecode] at hcost
  have hle := Int.ofNat_le.mpr (hmin CT hCT)
  rw [hencoding.2 hf, hcost hT, differenceCostMoveDelta_eq, differenceCostMoveDelta_eq] at hle
  omega

omit [Fintype V] in
/-- The indexed max-flow/min-cut theorem yields a minimum cut whose decoded anchored move
is feasible and attains the least integer cost for the prescribed unit sign, under the
incumbent curvature condition. -/
theorem differenceCostCut_exists_optimal_move [Finite V]
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    let := Fintype.ofFinite V
    let N := differenceCostCutNetwork D src dst penalty s q
    ∃ C : Finset (Option (Option V)),
      N.aggregate.IsCut C ∧
        (∀ T, N.aggregate.IsCut T → N.cutCapacity C ≤ N.cutCapacity T) ∧
        let t := anchoredScheduleMove (fun v => decide (v ∈ differenceCostMoveOfCut C)) q s
        (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
          ∀ T : Finset V, let u := anchoredScheduleMove (fun v => decide (v ∈ T)) q s
            (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
              integerDifferenceCost src dst penalty t ≤
                integerDifferenceCost src dst penalty u := by
  let := Fintype.ofFinite V
  let N := differenceCostCutNetwork D src dst penalty s q
  obtain ⟨_, C, hC, _, hmin, _⟩ := N.exists_maxFlow_eq_minCut (by simp [N])
  exact ⟨C, hC, hmin,
    differenceCostCut_decode_minimum D src dst penalty s q hC hmin hq hs hcurvature⟩

-- Two parallel penalties give distinct negative coefficients at the free event.
private example :
    let D : Option Unit → Option Unit → WithTop ℤ := fun _ _ => ⊤
    let src : Bool → Option Unit := fun _ => none
    let dst : Bool → Option Unit := fun _ => some ()
    let penalty : Bool → ℤ → ℤ := fun i z => if i then -2 * z else -z
    let s : Option Unit → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    differenceCostCutOffset src dst penalty s 1 = 3 ∧
      N.cutCapacity {none} = 3 ∧ N.cutCapacity {none, some (some ())} = 0 ∧
      differenceCostMoveDelta src dst penalty s 1 {()} = -3 := by decide

-- At duration zero the concave quadratic has negative adjacent second difference.
private example :
    let D : Option Unit → Option Unit → WithTop ℤ := fun _ _ => ⊤
    let src : Unit → Option Unit := fun _ => none
    let dst : Unit → Option Unit := fun _ => some ()
    let penalty : Unit → ℤ → ℤ := fun _ z => -(z * z)
    let s : Option Unit → ℤ := fun _ => 0
    (differenceCostCutNetwork D src dst penalty s 1).cap (.inl (.inl ())) = 0 := by decide

-- At the tight false-to-true bound, the forbidden singleton switches with the sign.
private example :
    let D : Option Bool → Option Bool → WithTop ℤ := fun u v =>
      if u = some false ∧ v = some true then 0 else ⊤
    let endpoint : Fin 0 → Option Bool := fun _ => none
    let penalty : Fin 0 → ℤ → ℤ := fun _ _ => 0
    let s : Option Bool → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D endpoint endpoint penalty s
    (N 1).cutCapacity {none, some (some true)} = 1 ∧
      (N 1).cutCapacity {none, some (some false)} = 0 ∧
      (N (-1)).cutCapacity {none, some (some false)} = 1 ∧
      (N (-1)).cutCapacity {none, some (some true)} = 0 ∧
      ∀ q, q = 1 ∨ q = -1 →
        let C : Finset (Option (Option Bool)) := {none, some (some (q == 1))}
        (N q).aggregate.IsCut C ∧
          (N q).cutCapacity C = differenceCostCutThreshold endpoint endpoint penalty s q ∧
          ¬ (∀ T, (N q).aggregate.IsCut T → (N q).cutCapacity C ≤ (N q).cutCapacity T) := by
  intro D endpoint penalty s N
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro q hq C
  have hC : (N q).aggregate.IsCut C := by
    change none ∈ C ∧ some none ∉ C
    simp [C]
  have hcap : (N q).cutCapacity C = differenceCostCutThreshold endpoint endpoint penalty s q := by
    rcases hq with rfl | rfl <;> decide
  refine ⟨hC, hcap, fun hmin => ?_⟩
  have hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
    rw [isFeasiblePotential_distanceGraph_iff]
    intro u v
    simp only [D, s, WithTop.coe_zero, zero_add]
    split <;> simp
  have hcurvature i : let z := s (endpoint i) - s (endpoint i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1) := i.elim0
  have hf :=
    (differenceCostCut_decode_minimum D endpoint endpoint penalty s q hC hmin hq hs hcurvature).1
  have hlt :=
    (differenceCostCut_encoding D endpoint endpoint penalty s q hC hq hs hcurvature).1.mpr hf
  exact (lt_irrefl _) (hcap ▸ hlt)

-- With no free events or penalties the source-only cut decodes to the empty move.
private example :
    let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => ⊤
    let src : Fin 0 → Option (Fin 0) := fun _ => none
    let dst : Fin 0 → Option (Fin 0) := fun _ => none
    let penalty : Fin 0 → ℤ → ℤ := fun _ _ => 0
    let s : Option (Fin 0) → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    N.cutCapacity {none} = 0 ∧ differenceCostCutThreshold src dst penalty s 1 = 1 ∧
      differenceCostMoveOfCut ({none} : Finset (Option (Option (Fin 0)))) = ∅ ∧
      ∃ S : Finset (Fin 0), S = ∅ ∧
        (distanceGraph D).IsFeasiblePotential (fun _ => True)
          (anchoredScheduleMove (fun v => decide (v ∈ S)) 1 s) := by
  intro D src dst penalty s N
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
    rw [isFeasiblePotential_distanceGraph_iff]
    simp [D]
  obtain ⟨C, _, _, hf, _⟩ :=
    differenceCostCut_exists_optimal_move D src dst penalty s 1 (Or.inl rfl) hs
      (fun i => i.elim0)
  let S := @differenceCostMoveOfCut _ (Fintype.ofFinite (Fin 0)) _ C
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => i.elim0)
  exact ⟨S, hS, hf⟩

-- Curvature at the incumbent suffices even when a later second difference is negative.
private example :
    let D : Option Unit → Option Unit → WithTop ℤ := fun _ _ => ⊤
    let src : Unit → Option Unit := fun _ => none
    let dst : Unit → Option Unit := fun _ => some ()
    let penalty : Unit → ℤ → ℤ := fun _ z => if z = 2 then -4 else -z
    let s : Option Unit → ℤ := fun _ => 0
    penalty () 0 + penalty () 2 < 2 * penalty () 1 ∧
      ∃ S : Finset Unit,
        let t := anchoredScheduleMove (fun v => decide (v ∈ S)) 1 s
        (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
          integerDifferenceCost src dst penalty t < integerDifferenceCost src dst penalty s := by
  intro D src dst penalty s
  refine ⟨by decide, ?_⟩
  have feasible (t : Option Unit → ℤ) :
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t := by
    rw [isFeasiblePotential_distanceGraph_iff]
    simp [D]
  obtain ⟨C, _, _, hf, hbest⟩ :=
    differenceCostCut_exists_optimal_move D src dst penalty s 1 (Or.inl rfl) (feasible s)
      (fun i => by cases i; decide)
  let S := @differenceCostMoveOfCut _ (Fintype.ofFinite Unit) _ C
  let T : Finset Unit := {()}
  let u := anchoredScheduleMove (fun v => decide (v ∈ T)) 1 s
  have hbetter : integerDifferenceCost src dst penalty u <
      integerDifferenceCost src dst penalty s := by decide
  exact ⟨S, hf, lt_of_le_of_lt (hbest T (feasible u)) hbetter⟩

-- A quadratic penalty creates positive crossing capacity on the soft loop, and the
-- tight hard loop has positive capacity as well. Neither loop crosses any cut.
private example :
    let D : Option Bool → Option Bool → WithTop ℤ := fun u v =>
      if u = some true ∧ v = some true then 0 else ⊤
    let src : Bool → Option Bool := some
    let dst : Bool → Option Bool := fun _ => some true
    let penalty : Bool → ℤ → ℤ := fun _ z => z * z
    let s : Option Bool → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    N.cap (.inl (.inl true)) = 2 ∧ N.cap (.inr (some true, some true)) = 9 ∧
      N.cutCapacity {none} = 2 ∧
      N.cutCapacity {none, some (some false)} = 3 ∧
      N.cutCapacity {none, some (some true)} = 3 ∧
      N.cutCapacity {none, some (some false), some (some true)} = 2 := by decide

end Cslib.Algorithms.TemporalNetworks
