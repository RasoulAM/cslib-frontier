/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.EvenOdd
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Hardness
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Enum

/-!
# Conditional temporal networks with a reaction time, as a decision problem

Given a conditional temporal network with integer bounds and a positive integer `e`, is there a
strategy that meets all constraints and that needs the time `e` to react to an observation? This
module shows that the question is `PSPACE`-complete, also if `e` is always `1`.

## Proof

`CSTN.delay` replaces every observation by one that comes exactly `e` later, and these can be used
at once. The reduction writes this network down. The given time-points get even numbers and the new
observations odd ones. So the problem is in `PSPACE`, since
`ConditionalNetwork.dynamicallyConsistent` is.

Hardness is in `ConditionalTemporalNetwork.Hardness`, with the reduction for the problems without a
reaction time. The strategy there has natural numbers as times and only uses an observation later,
so at least `1` later.

## Relation to the source

[HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon] has the conversion (Definition 7) and
notes that it takes linearly many operations. It does not say what the complexity of the problem is.
Here the conversion is in polynomial time on Turing machines. The reaction time and the bounds are
integers, and times lie in any linearly ordered commutative ring.

## Main results

* `Cslib.Complexity.DelayedNetwork.dynamicallyConsistent_reducible`: later observations can
  replace a reaction time in polynomial time.
* `Cslib.Complexity.DelayedNetwork.dynamicallyConsistent_mem_PSPACE`,
  `Cslib.Complexity.DelayedNetwork.dynamicallyConsistent_pspaceComplete`: the problem is in
  `PSPACE`, and it is `PSPACE`-complete.

## References

* [Hunsberger and Posenato, *Reducing ε-DC Checking for Conditional Simple Temporal Networks to DC
  Checking*][HunsbergerPosenato2018Epsilon], Definition 7
-/

namespace Cslib.Complexity.DelayedNetwork

open Turing.MultiTapeTM Algorithms.TemporalNetworks

/-! ### The conversion -/

/-- The new observation `2 * k + 1` comes `e` after the time-point `o`. -/
private def delayConstraints (e : ℤ) (o k : ℕ) : List ConditionalConstraint :=
  [⟨2 * o, 2 * k + 1, e, []⟩, ⟨2 * k + 1, 2 * o, -e, []⟩]

/-- The network with later observations. The given time-points get even numbers. -/
private def compile (N : DelayedNetwork) : ConditionalNetwork where
  zero := 2 * N.network.zero
  observations := (List.range N.network.observations.length).map (2 * · + 1)
  others := (N.network.observations ++ N.network.others).map (2 * ·)
  constraints := N.network.constraints.map
      (fun c => ⟨2 * c.source, 2 * c.target, c.bound, c.label⟩) ++
    N.network.observations.zipIdx.flatMap fun q => delayConstraints N.reactionTime q.1 q.2

/-- The proposition `0` is observed at `1`, and with the reaction time `3` at `2 * 0 + 1`. -/
private example : compile ⟨⟨0, [1], [], [⟨0, 1, 5, [(0, true)]⟩]⟩, 3⟩ =
    ⟨0, [1], [2], [⟨0, 2, 5, [(0, true)]⟩, ⟨2, 1, 3, []⟩, ⟨1, 2, -3, []⟩]⟩ := by
  simp [compile, delayConstraints]

variable {N : DelayedNetwork}

/-- The time-points of the new network. -/
private noncomputable def points (N : DelayedNetwork) :
    N.network.Point ⊕ Fin N.network.observations.length ≃ N.compile.Point :=
  ConditionalNetwork.evenOdd N.network.zero [] (N.network.observations ++ N.network.others) _

private theorem points_inl (x : N.network.Point) : (N.points (.inl x)).val = 2 * x.val :=
  ConditionalNetwork.evenOdd_inl (A := []) x

private theorem points_inr (k : Fin N.network.observations.length) :
    (N.points (.inr k)).val = 2 * k.val + 1 := ConditionalNetwork.evenOdd_inr (A := []) k

/-- The propositions of the new network. -/
private def props (N : DelayedNetwork) :
    Fin N.network.observations.length ≃ Fin N.compile.observations.length :=
  finCongr (by simp [compile])

private theorem obs_props (p : Fin N.network.observations.length) :
    N.compile.obs (N.props p) = N.points (.inr p) := by
  refine Subtype.ext (.trans ?_ (points_inr p).symm)
  change N.compile.observations[p.val]'_ = 2 * p.val + 1
  simp [compile]

section Correct
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem delayConstraints_iff {t : N.compile.Point → K}
    {s : Fin N.compile.observations.length → Bool} (k : Fin N.network.observations.length) :
    (∀ c ∈ delayConstraints N.reactionTime N.network.observations[k] k, ∀ x y : N.compile.Point,
      x.val = c.source → y.val = c.target → (∀ p b, (p.val, b) ∈ c.label → s p = b) →
        t y ≤ t x + c.bound) ↔
    t (N.points (.inr k)) = t (N.points (.inl (N.network.obs k))) + N.reactionTime := by
  have ho : ∀ x : N.compile.Point, x.val = 2 * N.network.observations[k] ↔
      x = N.points (.inl (N.network.obs k)) := fun x => by
    rw [Subtype.ext_iff, points_inl]; rfl
  have hk : ∀ x : N.compile.Point, x.val = 2 * k.val + 1 ↔ x = N.points (.inr k) :=
    fun x => by rw [Subtype.ext_iff, points_inr]
  simp only [delayConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ho, hk, false_imp_iff, implies_true, true_imp_iff]
  push_cast
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ⟨fun _ _ => h.le, fun _ _ => by linarith⟩⟩
  linarith [h₁ rfl rfl, h₂ rfl rfl]

private theorem compile_meets_iff (s : Fin N.compile.observations.length → Bool)
    (t : N.compile.Point → K) :
    (∀ x y l, CSTN.Sat (s ∘ N.props) l → (t (N.points y) : WithTop K) ≤
      t (N.points x) + ((N.network.toCSTN K).delay (N.reactionTime : K)).con x y l) ↔
    ∀ x y l, CSTN.Sat s l → (t y : WithTop K) ≤ t x + (N.compile.toCSTN K).con x y l := by
  refine (CSTN.delay_meets_iff (t := t ∘ N.points)).trans ?_
  refine .trans ?_ ConditionalNetwork.meets_iff.symm
  simp only [compile, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
  refine and_congr ?_ ?_
  · refine (ConditionalNetwork.meets_iff (t := t ∘ N.points ∘ .inl)).trans
      (forall₂_congr fun c hc => ?_)
    refine .trans ?_ (ConditionalNetwork.forall_even_iff (A := [])).symm
    exact forall₂_congr fun x y => forall₂_congr fun _ _ =>
      imp_congr (N.props.forall_congr_left.trans (by rfl)) Iff.rfl
  · refine .trans ?_ List.forall_mem_zipIdx'.symm
    exact (forall_congr' fun k => (delayConstraints_iff (s := s) (t := t) k).symm).trans
      Fin.forall_iff

private theorem compile_mem_iff (he : 0 < N.reactionTime) :
    N.compile ∈ ConditionalNetwork.dynamicallyConsistent K ↔
      ∃ h, (N.network.toCSTN K).IsDelayedConsistent (N.reactionTime : K) h := by
  have hn : N.compile.observations.Nodup :=
    List.nodup_range.map fun a b h => by simpa using h
  refine (and_iff_right hn).trans ?_
  rw [← CSTN.delay_iff (Int.cast_pos.mpr he)]
  exact exists_congr fun h => (CSTN.isDynamicallyConsistent_congr N.points N.props
    (Subtype.ext (points_inl (N.network.toCSTN K).zero).symm) obs_props compile_meets_iff).symm

end Correct

/-- The reduction. -/
private def reduce (N : DelayedNetwork) : ConditionalNetwork :=
  if decide (0 < N.reactionTime) && decide N.network.observations.Nodup then N.compile
  else .sameObservation

private theorem reduce_mem_iff (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N : DelayedNetwork) :
    N ∈ dynamicallyConsistent K ↔ reduce N ∈ ConditionalNetwork.dynamicallyConsistent K := by
  unfold reduce
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (and_iff_right h.1).trans ((and_iff_right h.2).trans (compile_mem_iff h.1).symm)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact iff_of_false (fun hN => h ⟨hN.1, hN.2.1⟩) (ConditionalNetwork.sameObservation_notMem K)

/-! ### Polynomial time -/

open scoped ConditionalNetwork

private theorem poly_compile : ComputableInPolyTime compile enc ConditionalNetwork.enc := by
  have h1 : ComputableInPolyTime (fun N : DelayedNetwork =>
      List.range N.network.observations.length) enc (encList encNat) :=
    .range_binary' (by polytime)
  have h2 : ComputableInPolyTime
      (fun q : DelayedNetwork × (ℕ × ℕ) => delayConstraints q.1.reactionTime q.2.1 q.2.2)
      (encProd enc (encProd encNat encUnary)) (encList encConditionalConstraint) := by
    have hk : ComputableInPolyTime (fun q : DelayedNetwork × (ℕ × ℕ) => q.2.2)
        (encProd enc (encProd encNat encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    unfold delayConstraints
    polytime
  have h3 : ComputableInPolyTime (fun N : DelayedNetwork =>
      N.network.observations.zipIdx.flatMap fun r => delayConstraints N.reactionTime r.1 r.2)
      enc (encList encConditionalConstraint) :=
    .flatMapWithInput ((ComputableInPolyTime.zipIdx _).comp (by polytime)) h2
  unfold compile
  polytime

private theorem poly_reduce : ComputableInPolyTime reduce enc ConditionalNetwork.enc := by
  have h1 : ComputableInPolyTime (fun N : DelayedNetwork =>
      decide N.network.observations.Nodup) enc encBool := .decide_nodup (by polytime)
  have h2 := poly_compile
  unfold reduce
  polytime

/-! ### The results -/

section Results
variable (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Later observations can replace a reaction time in polynomial time.** -/
public theorem dynamicallyConsistent_reducible : PolyTimeReducible enc ConditionalNetwork.enc
    (dynamicallyConsistent K) (ConditionalNetwork.dynamicallyConsistent K) :=
  ⟨reduce, poly_reduce, reduce_mem_iff K⟩

/-- **To decide whether there is a strategy with a given reaction time is in `PSPACE`.** -/
public theorem dynamicallyConsistent_mem_PSPACE : dynamicallyConsistent K ∈ PSPACE enc :=
  (dynamicallyConsistent_reducible K).mem_PSPACE
    (ConditionalNetwork.dynamicallyConsistent_mem_PSPACE K)

/-- **To decide whether there is a strategy with a given reaction time is `PSPACE`-complete.** -/
public theorem dynamicallyConsistent_pspaceComplete :
    PSPACEComplete enc (dynamicallyConsistent K) :=
  ⟨dynamicallyConsistent_mem_PSPACE K, (ConditionalNetwork.delayed_one_pspaceHard K).trans
    ⟨fun N => ⟨N, 1⟩, by polytime, fun _ => Iff.rfl⟩⟩

end Results

end Cslib.Complexity.DelayedNetwork
