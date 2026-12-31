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
the number of steps. Each candidate is tested against the original hard bounds. Its cost change
is computed from the penalty deltas on arcs with exactly one moved endpoint.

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

/-- A common signed displacement of a list of free events. -/
private structure SignedMove (V : Type*) where
  /-- The events to move, with membership ignoring multiplicity. -/
  subset : List V
  /-- The displacement, either `1` or `-1` for enumerated moves. -/
  sign : ℤ

private def SignedMove.moves (move : SignedMove V) (v : Option V) : Bool :=
  v.elim false (fun a => decide (a ∈ move.subset))

private def SignedMove.apply (move : SignedMove V) (s : Option V → ℤ) (v : Option V) : ℤ :=
  anchoredScheduleMove (fun a => decide (a ∈ move.subset)) move.sign s v

private theorem SignedMove.apply_eq (move : SignedMove V) (s : Option V → ℤ) (v : Option V) :
    move.apply s v = s v + if move.moves v then move.sign else 0 := by
  cases v <;> simp [SignedMove.apply, SignedMove.moves, anchoredScheduleMove]

private def candidates : List (SignedMove V) :=
  events.sublists.flatMap fun subset => [⟨subset, 1⟩, ⟨subset, -1⟩]

private def crossingScore (s : Option V → ℤ) (move : SignedMove V) : ℤ :=
  ∑ i,
    let movesDst := move.moves (dst i)
    if move.moves (src i) = movesDst then 0 else
      let z := s (dst i) - s (src i)
      let shift := if movesDst then move.sign else -move.sign
      penalty i (z + shift) - penalty i z

private theorem crossingScore_eq_sub (s : Option V → ℤ) (move : SignedMove V) :
    crossingScore src dst penalty s move =
      integerDifferenceCost src dst penalty (move.apply s) -
        integerDifferenceCost src dst penalty s := by
  rw [crossingScore, integerDifferenceCost, integerDifferenceCost, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [SignedMove.apply_eq, add_sub_add_comm]
  cases hs : move.moves (src i) <;> cases hd : move.moves (dst i) <;> simp [*]

private def improves (s : Option V → ℤ) (move : SignedMove V) : Bool :=
  hardBounds events D (move.apply s) && decide (crossingScore src dst penalty s move < 0)

private theorem improves_eq_fullCost (s : Option V → ℤ) (move : SignedMove V) :
    improves events D src dst penalty s move =
      (hardBounds events D (move.apply s) &&
        decide (integerDifferenceCost src dst penalty (move.apply s) <
          integerDifferenceCost src dst penalty s)) := by
  simp [improves, crossingScore_eq_sub, sub_neg]

private def descend : ℕ → (Option V → ℤ) → (Option V → ℤ)
  | 0, s => s
  | n + 1, s =>
    match (candidates events).find? (improves events D src dst penalty s) with
    | none => s
    | some move => descend n (move.apply s)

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
      integerDifferenceCost src dst penalty t <
        integerDifferenceCost src dst penalty s)).card < n) :
    let t := descend events D src dst penalty n s
    t none = 0 ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      (candidates events).find? (improves events D src dst penalty t) = none := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [descend]
    split
    next h => exact ⟨ha, hs, h⟩
    next move h =>
      let t := move.apply s
      have hi := List.find?_some h
      simp only [improves_eq_fullCost, Bool.and_eq_true, decide_eq_true_eq] at hi
      have ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t :=
        (hardBounds_iff events D henum).mp hi.1
      have hat : t none = 0 := by simpa [t, SignedMove.apply_eq, SignedMove.moves] using ha
      apply ih t hat ht
      have hr := Finset.card_lt_card (s := box.filter (fun u => hardBounds events D u = true ∧
          integerDifferenceCost src dst penalty u < integerDifferenceCost src dst penalty t))
        (t := box.filter (fun u => hardBounds events D u = true ∧
          integerDifferenceCost src dst penalty u < integerDifferenceCost src dst penalty s))
        ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
      · omega
      · simp only [Finset.subset_iff, Finset.mem_filter]
        exact fun u ⟨hu, hf, hc⟩ => ⟨hu, hf, hc.trans hi.2⟩
      · exact ⟨t, Finset.mem_filter.mpr ⟨hbox t hat ht, hi⟩,
          fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2.2⟩

open Classical in
private theorem exists_candidate_unitMove (henum : ∀ v, v ∈ events) (s : Option V → ℤ)
    (S : Set (Option V)) (hS : none ∉ S) (sign : ℤ) (hSign : sign = 1 ∨ sign = -1) :
    ∃ move ∈ candidates events, (fun v => s v + if v ∈ S then sign else 0) = move.apply s := by
  let subset := events.filter fun v => decide (some v ∈ S)
  refine ⟨⟨subset, sign⟩, List.mem_flatMap.mpr ⟨subset, List.mem_sublists.mpr List.filter_sublist,
    ?_⟩, ?_⟩
  · rcases hSign with rfl | rfl <;> simp
  · funext v
    cases v <;> simp [SignedMove.apply_eq, SignedMove.moves, subset, hS, henum]

open Classical in
private theorem cost_le_of_no_improvement (henum : ∀ v, v ∈ events)
    {s t : Option V → ℤ} (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hstop : (candidates events).find? (improves events D src dst penalty s) = none)
    (ht : ∃ move ∈ candidates events, t = move.apply s) :
    differenceCost D src dst (fun i z => (penalty i z : ℝ)) s ≤
      differenceCost D src dst (fun i z => (penalty i z : ℝ)) t := by
  obtain ⟨move, hm, rfl⟩ := ht
  by_cases hf : (distanceGraph D).IsFeasiblePotential (fun _ => True) (move.apply s)
  · have hc := List.find?_eq_none.mp hstop move hm
    simp only [improves_eq_fullCost, Bool.and_eq_true, (hardBounds_iff events D henum).mpr hf,
      true_and, decide_eq_true_eq, not_lt] at hc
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
    integerDifferenceCost src dst penalty t < integerDifferenceCost src dst penalty s)
  rw [hcard] at hn
  obtain ⟨ha', hf, hstop⟩ :=
    descend_stops events D src dst penalty henum box hbox _ s ha hs (Nat.lt_succ_of_le hn)
  refine ⟨ha', hf, (differenceCost_le_on_anchor_iff_unit_moves D src dst
    (fun i z => (penalty i z : ℝ)) ha' hf (fun i a b hab => ?_)).2 ?_⟩
  · simpa only [← Int.cast_sub, Int.cast_le] using hpenalty i hab
  · intro S hS
    refine ⟨cost_le_of_no_improvement events D src dst penalty henum hf hstop ?_,
      cost_le_of_no_improvement events D src dst penalty henum hf hstop ?_⟩
    · exact exists_candidate_unitMove events henum _ S hS 1 (Or.inl rfl)
    · have hminus (t : Option V → ℤ) :
          (fun v => t v - if v ∈ S then 1 else 0) =
            (fun v => t v + if v ∈ S then -1 else 0) := by
        funext v
        by_cases hv : v ∈ S <;> simp [hv, sub_eq_add_neg]
      rw [hminus]
      exact exists_candidate_unitMove events henum _ S hS (-1) (Or.inr rfl)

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
      integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred 1) result ≤
        integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred 1)
          (pairSchedule x.val y.val) := by
  decide

-- From either endpoint, a joint move improves and every signed singleton violates a tie.
private example :
    improves [false, true] tiedBounds (fun _ => none) (fun _ => some false) (preferred 1)
      (pairSchedule 0 0) ⟨[false, true], 1⟩ = true ∧
    improves [false, true] tiedBounds (fun _ => none) (fun _ => some false) (preferred 1)
      (pairSchedule 2 2) ⟨[false, true], -1⟩ = true ∧
    (∀ b : Bool, ∀ sign : Bool, ∀ upper : Bool,
      let s := pairSchedule (if upper then 2 else 0) (if upper then 2 else 0)
      let move : SignedMove Bool := ⟨[b], if sign then 1 else -1⟩
      hardBounds [false, true] tiedBounds (move.apply s) = false) ∧
    (∀ b : Bool, solveTied 1 0 (some b) = 1 ∧ solveTied 1 2 (some b) = 1) := by
  decide

end TiedEvents

section BoundaryFiltering

-- Both outward joint moves are cheaper. Only the reference bounds reject them.
private example :
    integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred (-1))
      (pairSchedule (-1) (-1)) <
      integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred (-1))
        (pairSchedule 0 0) ∧
    integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred 3) (pairSchedule 3 3) <
      integerDifferenceCost (fun _ => none) (fun _ => some false) (preferred 3) (pairSchedule 2 2) ∧
    hardBounds [false, true] tiedBounds (pairSchedule (-1) (-1)) = false ∧
    hardBounds [false, true] tiedBounds (pairSchedule 3 3) = false ∧
    crossingScore (fun _ => none) (fun _ => some false) (preferred (-1))
      (pairSchedule 0 0) ⟨[false, true], -1⟩ = -1 ∧
    crossingScore (fun _ => none) (fun _ => some false) (preferred 3)
      (pairSchedule 2 2) ⟨[false, true], 1⟩ = -1 ∧
    (∀ b : Bool, solveTied (-1) 0 (some b) = 0 ∧ solveTied 3 2 (some b) = 2) := by
  decide

end BoundaryFiltering

section CrossingScores

-- Two parallel incoming arcs (0, 1), an outgoing arc to the anchor (2), a self-loop (3),
-- and an arc between free events (4). Distinct weights expose omissions and sign errors.
private def crossingSrc (i : Fin 5) : Option Bool :=
  if i.val < 2 then none else some false

private def crossingDst (i : Fin 5) : Option Bool :=
  match i.val with
  | 2 => none
  | 4 => some true
  | _ => some false

private def crossingPenalty (i : Fin 5) (z : ℤ) : ℤ := 2 ^ i.val * z

private example :
    let score := crossingScore crossingSrc crossingDst crossingPenalty (pairSchedule 0 0)
    [score ⟨[], 1⟩, score ⟨[], -1⟩, score ⟨[false], 1⟩, score ⟨[false], -1⟩,
      score ⟨[false, true], 1⟩, score ⟨[false, true], -1⟩, score ⟨[false, false], 1⟩] =
      [0, 0, -17, 17, -1, 1, -17] ∧
    let events := [false, false, true]
    let s := pairSchedule 0 0
    let better := improves events (fun _ _ => ⊤) crossingSrc crossingDst crossingPenalty s
    (candidates events).length = 16 ∧ better ⟨[true], -1⟩ = true ∧
    ((candidates events).find? better).map (fun move => (move.subset, move.sign)) =
      some ([false], 1) ∧
    (∀ v : Option Bool,
      descend events (fun _ _ => ⊤) crossingSrc crossingDst crossingPenalty 1 s v =
        pairSchedule 1 0 v) := by
  decide

-- A feasible move on a nonconstant penalty's plateau is rejected at equal cost.
private example :
    let penalty : Unit → ℤ → ℤ := fun _ z => z * (z - 1)
    let s := pairSchedule 0 0
    let move : SignedMove Bool := ⟨[false, true], 1⟩
    hardBounds [false, true] tiedBounds (move.apply s) = true ∧
    crossingScore (fun _ => none) (fun _ => some false) penalty s move = 0 ∧
    crossingScore (fun _ => none) (fun _ => some false) penalty s ⟨[true], 1⟩ = 0 ∧
    improves [false, true] tiedBounds (fun _ => none) (fun _ => some false) penalty s move =
      false := by
  decide

end CrossingScores

section EmptyFreeEvents

-- The reference is the only event and there are no penalties.
private example :
    minimizeDifferenceCost ([] : List Empty) (fun _ _ => ⊤)
      (fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun v => v.elim) (fun v => v.elim) (fun _ => 0) none = 0 := by
  decide

end EmptyFreeEvents

end Cslib.Algorithms.TemporalNetworks
