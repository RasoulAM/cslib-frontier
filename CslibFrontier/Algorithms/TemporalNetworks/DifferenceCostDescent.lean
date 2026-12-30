/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostOptimality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Bounded integer difference-cost descent

`minimizeDifferenceCost` searches both signs of every free-event subset for a feasible
strict improvement, using integer arithmetic. Its correctness theorem
`minimizeDifferenceCost_spec` gives global optimality on the anchored slice when the supplied
coordinate intervals cover all feasible anchored schedules. The intervals give a finite bound on
the number of steps. Each candidate is tested against the original hard bounds.

[Murota, *Discrete Convex Analysis*][Murota2003], §10.3.1, pp. 305–307, provides the
background for subset unit moves and the local stopping criterion. This bounded integer STN
specialization uses exhaustive subset enumeration with first improvement. Murota's algorithm
chooses a steepest move by minimizing a pair of submodular set functions.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V ι : Type*} [DecidableEq V] [Fintype ι]
variable (events : List V) (D : Option V → Option V → WithTop ℤ)
variable (src dst : ι → Option V) (penalty : ι → ℤ → ℤ)

private def hardBounds (s : Option V → ℤ) : Bool :=
  let vertices := none :: events.map some
  vertices.all fun i => vertices.all fun j => decide ((s j : WithTop ℤ) ≤ s i + D i j)

omit [DecidableEq V] in
private theorem hardBounds_iff (henum : ∀ v, v ∈ events) {s : Option V → ℤ} :
    hardBounds events D s = true ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  have hall (v : Option V) : v ∈ none :: events.map some := by
    cases v <;> simp [henum]
  rw [isFeasiblePotential_distanceGraph_iff]
  simp only [hardBounds, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i j => h i (hall i) j (hall j), fun h i _ j _ => h i j⟩

private def integerCost (s : Option V → ℤ) : ℤ :=
  ∑ i, penalty i (s (dst i) - s (src i))

private def unitMove (s : Option V → ℤ) (subset : List V) (sign : ℤ) (v : Option V) : ℤ :=
  s v + v.elim 0 (fun a => if a ∈ subset then sign else 0)

private def candidates (s : Option V → ℤ) : List (Option V → ℤ) :=
  events.sublists.flatMap fun subset => [unitMove s subset 1, unitMove s subset (-1)]

private theorem candidate_anchor {s t : Option V → ℤ} (ht : t ∈ candidates events s) :
    t none = s none := by
  simp only [candidates, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at ht
  obtain ⟨subset, _, rfl | rfl⟩ := ht <;> simp [unitMove]

private def improves (s t : Option V → ℤ) : Bool :=
  hardBounds events D t && decide (integerCost src dst penalty t < integerCost src dst penalty s)

private def descend : ℕ → (Option V → ℤ) → (Option V → ℤ)
  | 0, s => s
  | n + 1, s =>
    match (candidates events s).find? (improves events D src dst penalty s) with
    | none => s
    | some t => descend n t

private def intervals (lo hi : V → ℤ) : Option V → Finset ℤ :=
  Option.elim' {0} fun v => Finset.Icc (lo v) (hi v)

/-- Starting at `s`, take the first feasible strictly improving subset unit move in the
enumeration induced by `events`, until no such move exists or the interval-based fuel runs out.
See `minimizeDifferenceCost_spec` for the conditions ensuring an optimal result before
exhaustion. -/
def minimizeDifferenceCost (lo hi : V → ℤ) (s : Option V → ℤ) : Option V → ℤ :=
  descend events D src dst penalty ((∏ v ∈ events.toFinset, (hi v + 1 - lo v).toNat) + 1) s

-- An improving step removes its destination from the set of cheaper feasible schedules.
open Classical in
private theorem descend_stops (henum : ∀ v, v ∈ events)
    (box : Finset (Option V → ℤ))
    (hbox : ∀ t, t none = 0 →
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t → t ∈ box)
    (n : ℕ) (s : Option V → ℤ) (ha : s none = 0)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hn : (box.filter (fun t => hardBounds events D t = true ∧
      integerCost src dst penalty t < integerCost src dst penalty s)).card < n) :
    let t := descend events D src dst penalty n s
    t none = 0 ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      (candidates events t).find? (improves events D src dst penalty t) = none := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [descend]
    split
    next h => exact ⟨ha, hs, h⟩
    next t h =>
      have hi := List.find?_some h
      simp only [improves, Bool.and_eq_true, decide_eq_true_eq] at hi
      have ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t :=
        (hardBounds_iff events D henum).mp hi.1
      have hat : t none = 0 := (candidate_anchor events (List.mem_of_find?_eq_some h)).trans ha
      apply ih t hat ht
      have hr := Finset.card_lt_card (s := box.filter (fun u => hardBounds events D u = true ∧
          integerCost src dst penalty u < integerCost src dst penalty t))
        (t := box.filter (fun u => hardBounds events D u = true ∧
          integerCost src dst penalty u < integerCost src dst penalty s))
        ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
      · omega
      · simp only [Finset.subset_iff, Finset.mem_filter]
        exact fun u ⟨hu, hf, hc⟩ => ⟨hu, hf, hc.trans hi.2⟩
      · exact ⟨t, Finset.mem_filter.mpr ⟨hbox t hat ht, hi⟩,
          fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2.2⟩

open Classical in
private theorem unitMove_mem (henum : ∀ v, v ∈ events) (s : Option V → ℤ)
    (S : Set (Option V)) (hS : none ∉ S) (sign : ℤ) (hSign : sign = 1 ∨ sign = -1) :
    (fun v => s v + if v ∈ S then sign else 0) ∈ candidates events s := by
  let subset := events.filter fun v => decide (some v ∈ S)
  have hmove : (fun v => s v + if v ∈ S then sign else 0) = unitMove s subset sign := by
    funext v
    cases v <;> simp [unitMove, subset, hS, henum]
  rw [hmove]
  apply List.mem_flatMap.mpr
  refine ⟨subset, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  rcases hSign with rfl | rfl <;> simp

open Classical in
private theorem cost_le_of_no_improvement (henum : ∀ v, v ∈ events)
    {s t : Option V → ℤ} (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hstop : (candidates events s).find? (improves events D src dst penalty s) = none)
    (ht : t ∈ candidates events s) :
    differenceCost D src dst (fun i z => (penalty i z : ℝ)) s ≤
      differenceCost D src dst (fun i z => (penalty i z : ℝ)) t := by
  by_cases hf : (distanceGraph D).IsFeasiblePotential (fun _ => True) t
  · have hc := List.find?_eq_none.mp hstop t ht
    simp only [improves, Bool.and_eq_true, (hardBounds_iff events D henum).mpr hf, true_and,
      decide_eq_true_eq, not_lt] at hc
    rw [differenceCost_of_feasible _ _ _ hs, differenceCost_of_feasible _ _ _ hf,
      WithTop.coe_le_coe]
    rwa [← Int.cast_sum, ← Int.cast_sum, Int.cast_le]
  · rw [differenceCost_of_not_feasible _ _ _ hf]
    exact le_top

/-- From a feasible anchored schedule, descent returns a feasible anchored global minimizer of
`differenceCost` with the penalties cast to reals. The intervals need only cover the feasible
anchored schedules, and the integer penalties must have nondecreasing first differences. -/
theorem minimizeDifferenceCost_spec (lo hi : V → ℤ) (henum : ∀ v, v ∈ events)
    {s : Option V → ℤ} (ha : s none = 0)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcover : ∀ t, t none = 0 →
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t →
      ∀ v, lo v ≤ t (some v) ∧ t (some v) ≤ hi v)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    let result := minimizeDifferenceCost events D src dst penalty lo hi s
    result none = 0 ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) result ∧
      ∀ t, t none = 0 →
        differenceCost D src dst (fun i z => (penalty i z : ℝ)) result ≤
          differenceCost D src dst (fun i z => (penalty i z : ℝ)) t := by
  let : Fintype V := ⟨events.toFinset, fun v => List.mem_toFinset.mpr (henum v)⟩
  let box := Fintype.piFinset (intervals lo hi)
  classical
  have hbox t ha' hf : t ∈ box := Fintype.mem_piFinset.mpr fun v => by
    cases v with
    | none => simpa [intervals] using ha'
    | some v => exact Finset.mem_Icc.mpr (hcover t ha' hf v)
  have hcard : box.card = ∏ v ∈ events.toFinset, (hi v + 1 - lo v).toNat := by
    rw [Fintype.card_piFinset, Fintype.prod_option]
    simp only [intervals, Option.elim'_none, Finset.card_singleton, one_mul, Option.elim'_some,
      Int.card_Icc]
    rfl
  have hn := Finset.card_filter_le (s := box) (p := fun t => hardBounds events D t = true ∧
    integerCost src dst penalty t < integerCost src dst penalty s)
  rw [hcard] at hn
  obtain ⟨ha', hf, hstop⟩ :=
    descend_stops events D src dst penalty henum box hbox _ s ha hs (Nat.lt_succ_of_le hn)
  refine ⟨ha', hf, (differenceCost_le_on_anchor_iff_unit_moves D src dst
    (fun i z => (penalty i z : ℝ)) ha' hf (fun i a b hab => ?_)).2 ?_⟩
  · simpa only [← Int.cast_sub, Int.cast_le] using hpenalty i hab
  · intro S hS
    refine ⟨cost_le_of_no_improvement events D src dst penalty henum hf hstop ?_,
      cost_le_of_no_improvement events D src dst penalty henum hf hstop ?_⟩
    · exact unitMove_mem events henum _ S hS 1 (Or.inl rfl)
    · convert unitMove_mem events henum _ S hS (-1) (Or.inr rfl) using 2
      rename_i v
      by_cases hv : v ∈ S <;> simp [hv, sub_eq_add_neg]

section TiedEvents

private def tiedBounds : Option Bool → Option Bool → WithTop ℤ
  | none, some _ => (2 : ℤ)
  | some _, none | some _, some _ => (0 : ℤ)
  | none, none => ⊤

private def pairSchedule (x y : ℤ) : Option Bool → ℤ
  | none => 0
  | some false => x
  | some true => y

private def preferred (target : ℤ) (_ : Unit) (z : ℤ) : ℤ := (z - target)^2

private def solveTied (target start : ℤ) : Option Bool → ℤ :=
  minimizeDifferenceCost [false, true] tiedBounds (fun _ => none) (fun _ => some false)
    (preferred target) (fun _ => 0) (fun _ => 2) (pairSchedule start start)

-- Scan all nine schedules in the box, including the pairs ruled out by equality.
private example : ∀ start : Fin 3,
    let result := solveTied 1 start.val
    hardBounds [false, true] tiedBounds result = true ∧
    ∀ x y : Fin 3, hardBounds [false, true] tiedBounds (pairSchedule x.val y.val) = true →
      integerCost (fun _ => none) (fun _ => some false) (preferred 1) result ≤
        integerCost (fun _ => none) (fun _ => some false) (preferred 1)
          (pairSchedule x.val y.val) := by
  decide

-- From either endpoint, a joint move improves and every signed singleton violates a tie.
private example :
    improves [false, true] tiedBounds (fun _ => none) (fun _ => some false) (preferred 1)
      (pairSchedule 0 0) (unitMove (pairSchedule 0 0) [false, true] 1) = true ∧
    improves [false, true] tiedBounds (fun _ => none) (fun _ => some false) (preferred 1)
      (pairSchedule 2 2) (unitMove (pairSchedule 2 2) [false, true] (-1)) = true ∧
    (∀ b : Bool, ∀ sign : Bool, ∀ upper : Bool,
      let s := pairSchedule (if upper then 2 else 0) (if upper then 2 else 0)
      hardBounds [false, true] tiedBounds (unitMove s [b] (if sign then 1 else -1)) = false) ∧
    (∀ b : Bool, solveTied 1 0 (some b) = 1 ∧ solveTied 1 2 (some b) = 1) := by
  decide

end TiedEvents

section BoundaryFiltering

-- Both outward joint moves are cheaper. Only the reference bounds reject them.
private example :
    integerCost (fun _ => none) (fun _ => some false) (preferred (-1)) (pairSchedule (-1) (-1)) <
      integerCost (fun _ => none) (fun _ => some false) (preferred (-1)) (pairSchedule 0 0) ∧
    integerCost (fun _ => none) (fun _ => some false) (preferred 3) (pairSchedule 3 3) <
      integerCost (fun _ => none) (fun _ => some false) (preferred 3) (pairSchedule 2 2) ∧
    hardBounds [false, true] tiedBounds (pairSchedule (-1) (-1)) = false ∧
    hardBounds [false, true] tiedBounds (pairSchedule 3 3) = false ∧
    (∀ b : Bool, solveTied (-1) 0 (some b) = 0 ∧ solveTied 3 2 (some b) = 2) := by
  decide

end BoundaryFiltering

section EmptyFreeEvents

-- The reference is the only event and there are no penalties.
private example :
    minimizeDifferenceCost ([] : List Empty) (fun _ _ => ⊤)
      (fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun v => v.elim) (fun v => v.elim) (fun _ => 0) none = 0 := by
  decide

end EmptyFreeEvents

end Cslib.Algorithms.TemporalNetworks
