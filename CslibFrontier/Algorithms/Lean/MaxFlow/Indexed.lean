/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
import CslibFrontier.Foundations.Combinatorics.UniformCapacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral flows with indexed arcs

Parallel arcs have independent capacities and flow amounts. Summing over each ordered endpoint
fiber gives an endpoint-indexed network. Conversely, any feasible aggregate flow lifts by choosing
the prescribed number of capacity units in each fiber.

## Main definitions

* `IndexedNetwork` assigns endpoints and capacities to arc identifiers.
* `IndexedNetwork.Flow` is a feasible integral assignment to the identifiers.
* `IndexedNetwork.aggregate` sums the capacities of parallel arcs.

## Main results

* `IndexedNetwork.Flow.project_value` preserves signed source value under projection.
* `IndexedNetwork.exists_project_eq` lifts any feasible aggregate flow exactly.
* `IndexedNetwork.exists_maxFlow_eq_minCut` gives an optimal indexed flow and cut of equal value
  for finitely many arcs on an arbitrary vertex type with distinct terminals.

## References

This is an independent indexed-arc formulation of the classical max-flow/min-cut result of
[FordFulkerson1956], Theorem 1, pp. 400–402, and [FordFulkerson1962], Chapter I, Sections 4–8.
The proof uses the endpoint-indexed theorem in `MaxFlow.Basic` on the finite set of endpoints
and terminals.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Algorithms.Lean.MaxFlow

/-- An integral network with vertex type `V` and arc identifier type `E`. -/
structure IndexedNetwork (V E : Type*) where
  /-- Tail of each arc. -/
  tail : E → V
  /-- Head of each arc. -/
  head : E → V
  /-- Capacity of each arc. -/
  cap : E → ℕ
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V

namespace IndexedNetwork

variable {V E : Type*} (N : IndexedNetwork V E)

open Multidigraph (arcsBetween sum_arcsBetween_in sum_arcsBetween_out)

variable [Fintype E] [DecidableEq V]

/-- The endpoint-indexed network obtained by summing each fiber's capacities. -/
@[expose] def aggregate : Network V where
  cap u v := ∑ e ∈ arcsBetween N.tail N.head u v, N.cap e
  s := N.s
  t := N.t

/-- The total capacity of arcs leaving the vertex set `S`. -/
@[expose] def cutCapacity (S : Finset V) : ℕ :=
  ∑ e ∈ Multidigraph.outArcs N.tail N.head S, N.cap e

/-- Equivalently, sum over all arcs with zero contribution from arcs that do not leave `S`. -/
theorem cutCapacity_eq_sum (S : Finset V) :
    N.cutCapacity S = ∑ e, if N.tail e ∈ S ∧ N.head e ∉ S then N.cap e else 0 := by
  rw [cutCapacity, Multidigraph.outArcs, Finset.sum_filter]

/-- A capacity-bounded integral flow conserved at every intermediate vertex. -/
structure Flow where
  /-- Flow amount on each indexed arc. -/
  toFun : E → ℕ
  /-- Capacity bound on each arc. -/
  le_cap : ∀ e, toFun e ≤ N.cap e
  /-- Incoming and outgoing indexed sums agree away from the terminals. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t →
    (∑ e ∈ univ with N.head e = v, toFun e) = ∑ e ∈ univ with N.tail e = v, toFun e

variable {N}

/-- Signed net flow out of the source. -/
@[expose] def Flow.value (f : N.Flow) : ℤ :=
  (∑ e ∈ univ with N.tail e = N.s, (f.toFun e : ℤ)) -
    ∑ e ∈ univ with N.head e = N.s, (f.toFun e : ℤ)

variable [Fintype V]

/-- Project a feasible indexed flow by summing its amounts over each ordered endpoint pair. -/
def Flow.project (f : N.Flow) : N.aggregate.Flow where
  toFun u v := ∑ e ∈ arcsBetween N.tail N.head u v, f.toFun e
  le_cap u v := sum_le_sum fun e _ => f.le_cap e
  conserve v hs ht := by
    rw [sum_arcsBetween_in, sum_arcsBetween_out]
    exact f.conserve v hs ht

/-- The amount on an aggregate arc is the sum of the original amounts in its fiber. -/
theorem Flow.project_apply (f : N.Flow) (u v : V) :
    f.project u v = ∑ e ∈ arcsBetween N.tail N.head u v, f.toFun e := by
  unfold Flow.project
  rfl

/-- Projection preserves signed source value. -/
theorem Flow.project_value (f : N.Flow) : f.project.value = f.value := by
  simp only [Network.Flow.value, Network.Flow.netOut, Flow.value, aggregate, project_apply,
    ← Nat.cast_sum, sum_arcsBetween_in, sum_arcsBetween_out]

/-- Aggregating parallel arcs preserves the total forward capacity of every vertex set. -/
theorem aggregate_cutCapacity (S : Finset V) :
    N.aggregate.cutCapacity S = N.cutCapacity S := by
  simpa only [Network.cutCapacity, aggregate, cutCapacity, Multidigraph.outArcs,
    mem_sdiff, mem_univ, true_and]
    using Multidigraph.sum_arcsBetween N.tail N.head N.cap S (univ \ S)

/-- Every feasible aggregate flow lifts to a feasible indexed flow with the same amount on
each ordered endpoint pair after projection. -/
theorem exists_project_eq (g : N.aggregate.Flow) : ∃ f : N.Flow, f.project = g := by
  classical
  have hsplit (u v : V) :=
    Cslib.ForMathlib.Finset.exists_bounded_amounts
      (arcsBetween N.tail N.head u v) N.cap (g.le_cap u v)
  choose a hcap hsum using hsplit
  let f (e : E) := a (N.tail e) (N.head e) e
  have hf (u v : V) : (∑ e ∈ arcsBetween N.tail N.head u v, f e) = g u v := by
    rw [← hsum u v]
    apply sum_congr rfl
    intro e he
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    simp only [f, hu, hv]
  refine ⟨⟨f, fun e => hcap _ _ e, ?_⟩, ?_⟩
  · intro v hs ht
    rw [← sum_arcsBetween_in N.tail N.head f v, ← sum_arcsBetween_out N.tail N.head f v]
    simpa only [hf] using g.conserve v hs ht
  · ext u v
    exact hf u v

section FiniteSupport

omit [Fintype V]
/-- For distinct terminals, an integral indexed flow and a cut attain the same value.
The flow is maximal among all feasible indexed flows and the cut has minimum forward capacity
among all cuts. -/
private theorem exists_maxFlow_eq_minCut_of_finite [Finite V] (hst : N.s ≠ N.t) :
    ∃ (f : N.Flow) (S : Finset V), N.aggregate.IsCut S ∧
      (∀ g : N.Flow, g.value ≤ f.value) ∧
      (∀ T, N.aggregate.IsCut T → N.cutCapacity S ≤ N.cutCapacity T) ∧
      f.value = (N.cutCapacity S : ℤ) := by
  let := Fintype.ofFinite V
  obtain ⟨g, S, hg, hS, hval⟩ := N.aggregate.exists_maxFlow_eq_minCut hst
  obtain ⟨f, hf⟩ := exists_project_eq g
  refine ⟨f, S, hS.1, fun k => ?_, fun T hT => ?_, ?_⟩
  · rw [← k.project_value, ← f.project_value, hf]
    exact hg k.project
  · rw [← aggregate_cutCapacity, ← aggregate_cutCapacity]
    exact hS.2 T hT
  · rwa [← f.project_value, hf, ← aggregate_cutCapacity]

private def support : Finset V :=
  insert N.s (insert N.t (univ.image N.tail ∪ univ.image N.head))

private def onSupport : IndexedNetwork {v // v ∈ N.support} E where
  tail e := ⟨N.tail e, mem_insert_of_mem (mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))⟩
  head e := ⟨N.head e, mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))⟩
  cap := N.cap
  s := ⟨N.s, mem_insert_self _ _⟩
  t := ⟨N.t, mem_insert_of_mem (mem_insert_self _ _)⟩

private def Flow.restrict (f : N.Flow) : N.onSupport.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  conserve v hs ht := by
    simpa only [onSupport, Subtype.ext_iff] using
      f.conserve v (fun h => hs (Subtype.ext h)) (fun h => ht (Subtype.ext h))

private def Flow.extend (f : N.onSupport.Flow) : N.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  conserve v hs ht := by
    by_cases hv : v ∈ N.support
    · simpa only [onSupport, Subtype.ext_iff] using
        f.conserve ⟨v, hv⟩ (fun h => hs (congrArg Subtype.val h))
          (fun h => ht (congrArg Subtype.val h))
    · have htail (e : E) : N.tail e ≠ v := fun h => hv (h ▸ (N.onSupport.tail e).property)
      have hhead (e : E) : N.head e ≠ v := fun h => hv (h ▸ (N.onSupport.head e).property)
      simp only [htail, hhead, filter_false, sum_empty]

private theorem Flow.extend_value (f : N.onSupport.Flow) : f.extend.value = f.value := by
  simp only [Flow.value, Flow.extend, onSupport, Subtype.ext_iff]

private theorem cutCapacity_onSupport (S : Finset {v // v ∈ N.support}) (T : Finset V)
    (h : ∀ v : {v // v ∈ N.support}, v ∈ S ↔ v.val ∈ T) :
    N.onSupport.cutCapacity S = N.cutCapacity T := by
  have harcs : Multidigraph.outArcs N.onSupport.tail N.onSupport.head S =
      Multidigraph.outArcs N.tail N.head T := by
    ext e
    rw [Multidigraph.mem_outArcs, Multidigraph.mem_outArcs]
    exact and_congr (h (N.onSupport.tail e)) (not_congr (h (N.onSupport.head e)))
  rw [cutCapacity, cutCapacity, harcs]
  rfl

/-- With finitely many indexed arcs and distinct terminals, a feasible integral flow of
maximum signed source value and a finite separating vertex set of minimum forward capacity
attain the same value. The vertex type can be infinite. -/
theorem exists_maxFlow_eq_minCut (hst : N.s ≠ N.t) :
    ∃ (f : N.Flow) (S : Finset V), N.aggregate.IsCut S ∧
      (∀ g : N.Flow, g.value ≤ f.value) ∧
      (∀ T, N.aggregate.IsCut T → N.cutCapacity S ≤ N.cutCapacity T) ∧
      f.value = (N.cutCapacity S : ℤ) := by
  obtain ⟨f, S, hS, hmax, hmin, hval⟩ :=
    exists_maxFlow_eq_minCut_of_finite (N := N.onSupport) (fun h => hst (congrArg Subtype.val h))
  let embedding : {v // v ∈ N.support} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmem (v : {v // v ∈ N.support}) : v ∈ S ↔ v.val ∈ S.map embedding :=
    Finset.mem_map' (f := embedding).symm
  have hcut := cutCapacity_onSupport S (S.map embedding) hmem
  refine ⟨f.extend, S.map embedding, ⟨(hmem _).mp hS.1, fun ht => hS.2 ((hmem _).mpr ht)⟩,
    fun g => ?_, fun T hT => ?_, ?_⟩
  · rw [f.extend_value]
    have hg := hmax g.restrict
    rwa [← (g.restrict).extend_value] at hg
  · let U := T.preimage embedding embedding.injective.injOn
    have hU (v : {v // v ∈ N.support}) : v ∈ U ↔ v.val ∈ T := Finset.mem_preimage
    rw [← hcut, ← cutCapacity_onSupport U T hU]
    exact hmin U ⟨(hU _).mpr hT.1, fun ht => hT.2 ((hU _).mp ht)⟩
  · rwa [f.extend_value, ← hcut]

end FiniteSupport

-- Arcs 0 and 1 are parallel, arc 2 points back, and arc 3 is a source loop.
private def parallelNetwork : IndexedNetwork Bool (Fin 4) where
  tail e := e == 2
  head e := e < 2
  cap e := e.val + 1
  s := false
  t := true

private example :
    ∃ f : parallelNetwork.Flow, f.value = 3 ∧ ∀ g : parallelNetwork.Flow, g.value ≤ f.value := by
  obtain ⟨f, S, hS, hmax, _, hval⟩ := parallelNetwork.exists_maxFlow_eq_minCut (by decide)
  have hcut : S = {false} := by
    ext v
    cases v
    · exact iff_of_true hS.1 (mem_singleton_self _)
    · exact iff_of_false hS.2 (by decide)
  refine ⟨f, ?_, hmax⟩
  rw [hval, hcut]
  decide

-- Sending three units backwards and four around the loop has signed value -3.
private example : ∃ f : parallelNetwork.Flow, f.value = -3 := by
  let f : parallelNetwork.Flow :=
    { toFun := fun e => if 2 ≤ e then parallelNetwork.cap e else 0
      le_cap := fun e => by split <;> omega
      conserve := by
        intro v hs ht
        cases v
        · exact (hs rfl).elim
        · exact (ht rfl).elim }
  exact ⟨f, by decide⟩

-- The path 0 → 1 → 2 saturates the first arc, with all other natural numbers isolated.
private def natPathNetwork : IndexedNetwork ℕ (Fin 2) where
  tail e := e.val
  head e := e.val + 1
  cap e := e.val + 2
  s := 0
  t := 2

private example :
    ∃ (f : natPathNetwork.Flow) (S : Finset ℕ),
      natPathNetwork.aggregate.IsCut S ∧ f.value = 2 ∧ natPathNetwork.cutCapacity S = 2 := by
  let pathFlow : natPathNetwork.Flow :=
    { toFun := fun _ => 2
      le_cap := fun e => Nat.le_add_left 2 e.val
      conserve := by
        intro v hs ht
        change v ≠ 0 at hs
        change v ≠ 2 at ht
        change (∑ e : Fin 2 with e.val + 1 = v, (2 : ℕ)) = ∑ e : Fin 2 with e.val = v, 2
        simp only [Finset.sum_filter, Fin.sum_univ_two]
        change (if 1 = v then 2 else 0) + (if 2 = v then 2 else 0) =
          (if 0 = v then 2 else 0) + (if 1 = v then 2 else 0)
        simp only [Ne.symm hs, Ne.symm ht, ite_false, Nat.add_zero, Nat.zero_add] }
  obtain ⟨f, S, hS, hmax, hmin, hval⟩ := natPathNetwork.exists_maxFlow_eq_minCut (by decide)
  have hlo : (2 : ℤ) ≤ f.value := hmax pathFlow
  have hhi : natPathNetwork.cutCapacity S ≤ 2 := calc
    _ ≤ natPathNetwork.cutCapacity {0, 100} := hmin {0, 100} (by decide)
    _ = 2 := by decide
  exact ⟨f, S, hS, by omega, by omega⟩

private def zeroNetwork (E : Type*) : IndexedNetwork Bool E where
  tail _ := false
  head _ := true
  cap _ := 0
  s := false
  t := true

private example :
    (∃ f : (zeroNetwork PEmpty.{1}).Flow, f.value = 0) ∧
      (∃ f : (zeroNetwork Unit).Flow, f.value = 0) := by
  have hzero (A : Type) [Fintype A] : ∃ f : (zeroNetwork A).Flow, f.value = 0 := by
    have hst : (zeroNetwork A).s ≠ (zeroNetwork A).t := by
      change false ≠ true
      decide
    obtain ⟨f, S, _, _, _, hval⟩ := (zeroNetwork A).exists_maxFlow_eq_minCut hst
    refine ⟨f, ?_⟩
    rw [hval, cutCapacity]
    simp [zeroNetwork]
  exact ⟨hzero PEmpty, hzero Unit⟩

private example (S : Finset Bool) :
    ¬ ({ zeroNetwork Unit with t := false }).aggregate.IsCut S :=
  fun h => h.2 h.1

end IndexedNetwork
end Cslib.Algorithms.Lean.MaxFlow
