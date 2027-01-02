/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Indexed
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence

/-!
# The integral bounded-circulation cut criterion

For finite vertices and indexed arcs, suppose the signed integer bounds satisfy
`lower e ≤ upper e` on every arc. An integral circulation between these bounds exists exactly
when every vertex subset has entering lower sum at most leaving upper sum.
A single loop with lower bound 1 and upper bound 0 has zero sums on both sides of every cut,
but no integer value satisfies both bounds.

Subtracting the lower bounds gives nonnegative capacities. Two fresh terminals supply and absorb
the resulting vertex imbalances. The cut inequalities force a maximum flow to saturate these
terminal arcs. Original arc IDs retain parallel arcs and loops.

## Main definitions

* `IndexedNetwork.IsCirculation` requires equal incoming and outgoing sums at every vertex.

## Main results

* `IndexedNetwork.exists_bounded_circulation_iff` characterizes feasibility for compatible signed
  integer bounds by the cut inequalities.
* `IndexedNetwork.exists_circulation_floor_ceil` rounds a real circulation to an integral
  circulation between the floor and ceiling on each arc.

## References

* [A. Schrijver, *Combinatorial Optimization*][Schrijver2003], Vol. A, Theorem 11.2,
  condition (11.4), printed p. 171 (integral specialization), and Corollary 11.2a,
  printed pp. 171–172 (rounding).
-/

public section

open Finset
open scoped BigOperators Matrix

namespace Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork

open Cslib.ForMathlib.Matrix (signedIncidence signedIncidence_mulVec sum_signedIncidence_mulVec)

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- An assignment is conserved when its incoming and outgoing sums agree at every vertex. -/
abbrev IsCirculation {R : Type*} [AddCommMonoid R] (tail head : E → V) (f : E → R) : Prop :=
  ∀ v, (∑ e ∈ univ with head e = v, f e) = ∑ e ∈ univ with tail e = v, f e

private theorem netOut_apply {R : Type*} [Ring R] (tail head : E → V) (f : E → R) (v : V) :
    (signedIncidence R tail head *ᵥ f) v =
      (∑ e ∈ univ with tail e = v, f e) - ∑ e ∈ univ with head e = v, f e := by
  simp only [signedIncidence_mulVec, sum_filter, eq_comm]

private theorem sum_netOut {R : Type*} [Ring R] (tail head : E → V) (f : E → R) (S : Finset V) :
    ∑ v ∈ S, (signedIncidence R tail head *ᵥ f) v =
      (∑ e ∈ Multidigraph.outArcs tail head S, f e) -
        ∑ e ∈ Multidigraph.outArcs head tail S, f e := by
  simp only [sum_signedIncidence_mulVec, Multidigraph.outArcs, sum_filter]

private theorem cut_balance {R : Type*} [Ring R] {tail head : E → V} {f : E → R}
    (hf : IsCirculation tail head f) (S : Finset V) :
    (∑ e ∈ Multidigraph.outArcs head tail S, f e) =
      ∑ e ∈ Multidigraph.outArcs tail head S, f e := by
  have hzero (v : V) : (signedIncidence R tail head *ᵥ f) v = 0 := by
    rw [netOut_apply, hf v, sub_self]
  have h := sum_netOut tail head f S
  simp only [hzero, sum_const_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The original arcs, followed by one arc from the source and one to the sink per vertex. -/
private def shiftedNetwork (tail head : E → V) (lower upper : E → ℤ) (d : V → ℤ) :
    IndexedNetwork (V ⊕ Bool) (E ⊕ (V ⊕ V)) where
  tail := Sum.elim (Sum.inl ∘ tail) (Sum.elim (fun _ => Sum.inr false) Sum.inl)
  head := Sum.elim (Sum.inl ∘ head) (Sum.elim Sum.inl (fun _ => Sum.inr true))
  cap := Sum.elim (fun e => (upper e - lower e).toNat)
    (Sum.elim (fun v => (d v).toNat) (fun v => (-d v).toNat))
  s := Sum.inr false
  t := Sum.inr true

section

variable [Fintype V]

private theorem shifted_cut (tail head : E → V) (lower upper : E → ℤ) (d : V → ℤ)
    (hlu : ∀ e, lower e ≤ upper e) (C : Finset (V ⊕ Bool)) (S : Finset V)
    (hS : ∀ v, Sum.inl v ∈ C ↔ v ∈ S) (hs : Sum.inr false ∈ C) (ht : Sum.inr true ∉ C) :
    ((shiftedNetwork tail head lower upper d).cutCapacity C : ℤ) =
      (∑ e ∈ Multidigraph.outArcs tail head S, (upper e - lower e)) +
        (∑ v ∈ univ with v ∉ S, ((d v).toNat : ℤ)) +
        ∑ v ∈ S, ((-d v).toNat : ℤ) := by
  rw [cutCapacity_eq_sum, Nat.cast_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [shiftedNetwork, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hS, hs, ht,
    true_and, and_true, not_false_eq_true, Nat.cast_ite, Nat.cast_zero,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hlu _)), Multidigraph.outArcs, ← sum_filter,
    filter_mem_eq_inter, univ_inter, add_assoc]

private theorem shifted_value {tail head : E → V} {lower upper : E → ℤ} {d : V → ℤ}
    (f : (shiftedNetwork tail head lower upper d).Flow) :
    f.value = ∑ v, (f.toFun (Sum.inr (Sum.inl v)) : ℤ) := by
  rw [Flow.value, sum_filter, sum_filter]
  simp only [Fintype.sum_sum_type, shiftedNetwork, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inr.injEq, Bool.true_eq_false, ite_false,
    ite_true, sum_const_zero, zero_add,
    add_zero, sub_zero]

private theorem shifted_conserve {tail head : E → V} {lower upper : E → ℤ} {d : V → ℤ}
    (f : (shiftedNetwork tail head lower upper d).Flow) (v : V) :
    (signedIncidence ℤ tail head *ᵥ fun e => (f.toFun (Sum.inl e) : ℤ)) v =
      (f.toFun (Sum.inr (Sum.inl v)) : ℤ) - f.toFun (Sum.inr (Sum.inr v)) := by
  have h := f.conserve (Sum.inl v) (by intro h; cases h) (by intro h; cases h)
  rw [sum_filter, sum_filter] at h
  simp only [Fintype.sum_sum_type, shiftedNetwork, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr, reduceCtorEq, Sum.inl.injEq, ite_false, sum_const_zero, add_zero, zero_add,
    sum_ite_eq',
    mem_univ, ite_true] at h
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at hz
  rw [netOut_apply, sum_filter, sum_filter]
  omega

private theorem shifted_saturate {tail head : E → V} {lower upper : E → ℤ}
    (hlu : ∀ e, lower e ≤ upper e)
    (hcut : ∀ S, (∑ e ∈ Multidigraph.outArcs head tail S, lower e) ≤
      ∑ e ∈ Multidigraph.outArcs tail head S, upper e) :
    ∃ f : (shiftedNetwork tail head lower upper (signedIncidence ℤ head tail *ᵥ lower)).Flow,
      ∀ v, f.toFun (.inr (.inl v)) = ((signedIncidence ℤ head tail *ᵥ lower) v).toNat ∧
        f.toFun (.inr (.inr v)) = (-(signedIncidence ℤ head tail *ᵥ lower) v).toNat := by
  let d := signedIncidence ℤ head tail *ᵥ lower
  let N := shiftedNetwork tail head lower upper d
  obtain ⟨f, C, hC, _, _, hval⟩ :=
    N.exists_maxFlow_eq_minCut (by intro h; cases h)
  let S := univ.filter fun v => Sum.inl v ∈ C
  have hS (v : V) : Sum.inl v ∈ C ↔ v ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
  have hpart := sum_filter_add_sum_filter_not univ (· ∈ S) (fun v => ((d v).toNat : ℤ))
  simp only [filter_mem_eq_inter, univ_inter] at hpart
  have hvalue := shifted_cut tail head lower upper d hlu C S hS hC.1 hC.2
  change f.value = ((shiftedNetwork tail head lower upper d).cutCapacity C : ℤ) at hval
  rw [shifted_value, hvalue, sum_sub_distrib] at hval
  have hdiff (T : Finset V) :
      (∑ v ∈ T, ((d v).toNat : ℤ)) - (∑ v ∈ T, ((-d v).toNat : ℤ)) =
        (∑ e ∈ Multidigraph.outArcs head tail T, lower e) -
        ∑ e ∈ Multidigraph.outArcs tail head T, lower e := by
    rw [← sum_sub_distrib]
    simp only [Int.toNat_sub_toNat_neg]
    exact sum_netOut head tail lower T
  have hin (v : V) : (f.toFun (.inr (.inl v)) : ℤ) ≤ (d v).toNat := by
    exact_mod_cast f.le_cap (.inr (.inl v))
  have hout (v : V) : (f.toFun (.inr (.inr v)) : ℤ) ≤ (-d v).toNat := by
    exact_mod_cast f.le_cap (.inr (.inr v))
  -- The minimum cut has capacity at least the total source capacity.
  have hsource : (∑ v, (f.toFun (.inr (.inl v)) : ℤ)) = ∑ v, ((d v).toNat : ℤ) := by
    have hle := sum_le_sum (s := (univ : Finset V)) fun v _ => hin v
    have hbounds := hcut S
    have himbalance := hdiff S
    omega
  -- Summed conservation matches the flow totals at the terminals. Their capacities match too.
  have hsink : (∑ v, (f.toFun (.inr (.inr v)) : ℤ)) = ∑ v, ((-d v).toNat : ℤ) := by
    have hflows := sum_netOut tail head (fun e => (f.toFun (.inl e) : ℤ)) univ
    simp only [shifted_conserve, sum_sub_distrib, Multidigraph.outArcs, mem_univ, not_true_eq_false,
      and_false, filter_false, sum_empty, sub_self] at hflows
    have hcaps := hdiff univ
    simp only [Multidigraph.outArcs, mem_univ, not_true_eq_false, and_false, filter_false,
      sum_empty, sub_self] at hcaps
    omega
  have hin_eq := (sum_eq_sum_iff_of_le fun v _ => hin v).mp hsource
  have hout_eq := (sum_eq_sum_iff_of_le fun v _ => hout v).mp hsink
  refine ⟨f, fun v => ⟨?_, ?_⟩⟩
  · exact_mod_cast hin_eq v (mem_univ v)
  · exact_mod_cast hout_eq v (mem_univ v)

end

variable [Finite V]

/-- Integral specialization of Schrijver, Vol. A, Theorem 11.2 (11.4), printed p. 171.
A signed integral circulation between compatible bounds exists exactly when the entering lower
sum is at most the leaving upper sum on every vertex subset. -/
theorem exists_bounded_circulation_iff (tail head : E → V) (lower upper : E → ℤ)
    (hlu : ∀ e, lower e ≤ upper e) :
    (∃ f : E → ℤ, IsCirculation tail head f ∧
      ∀ e, lower e ≤ f e ∧ f e ≤ upper e) ↔
      ∀ S : Finset V, (∑ e ∈ Multidigraph.outArcs head tail S, lower e) ≤
        ∑ e ∈ Multidigraph.outArcs tail head S, upper e := by
  refine ⟨?_, fun hcut => ?_⟩
  · rintro ⟨f, hf, hb⟩ S
    calc
      _ ≤ ∑ e ∈ Multidigraph.outArcs head tail S, f e := sum_le_sum fun e _ => (hb e).1
      _ = ∑ e ∈ Multidigraph.outArcs tail head S, f e := cut_balance hf S
      _ ≤ _ := sum_le_sum fun e _ => (hb e).2
  let _ := Fintype.ofFinite V
  obtain ⟨f, hsat⟩ := shifted_saturate hlu hcut
  let x (e : E) : ℤ := f.toFun (.inl e)
  refine ⟨fun e => lower e + x e, fun v => ?_, fun e => ?_⟩
  · have h := shifted_conserve f v
    change (signedIncidence ℤ tail head *ᵥ x) v = _ at h
    rw [(hsat v).1, (hsat v).2, Int.toNat_sub_toNat_neg, netOut_apply, netOut_apply] at h
    simp only [sum_add_distrib]
    omega
  · change lower e ≤ lower e + x e ∧ lower e + x e ≤ upper e
    have hcap : x e ≤ ((upper e - lower e).toNat : ℤ) :=
      Int.ofNat_le.mpr (f.le_cap (.inl e))
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hlu e))] at hcap
    have hnonneg : 0 ≤ x e := Int.natCast_nonneg _
    omega

/-- Floor/ceiling rounding of a real circulation to an integral circulation, as in Schrijver,
Vol. A, Corollary 11.2a, printed pp. 171–172. -/
theorem exists_circulation_floor_ceil (tail head : E → V) (x : E → ℝ)
    (hx : IsCirculation tail head x) :
    ∃ f : E → ℤ, IsCirculation tail head f ∧
      ∀ e, ⌊x e⌋ ≤ f e ∧ f e ≤ ⌈x e⌉ := by
  apply (exists_bounded_circulation_iff tail head _ _ (fun e => Int.floor_le_ceil (x e))).mpr
  intro S
  have h : (∑ e ∈ Multidigraph.outArcs head tail S, (⌊x e⌋ : ℝ)) ≤
      ∑ e ∈ Multidigraph.outArcs tail head S, (⌈x e⌉ : ℝ) := calc
    _ ≤ ∑ e ∈ Multidigraph.outArcs head tail S, x e :=
      sum_le_sum fun e _ => Int.floor_le (x e)
    _ = ∑ e ∈ Multidigraph.outArcs tail head S, x e := cut_balance hx S
    _ ≤ _ := sum_le_sum fun e _ => Int.le_ceil (x e)
  exact_mod_cast h

private def parallelTail (_ : Fin 3) : Bool := false
private def parallelHead (e : Fin 3) : Bool := e ≠ 2
private def parallelLower (e : Fin 3) : ℤ := if e = 0 then -2 else if e = 1 then 1 else -4
private def parallelUpper (e : Fin 3) : ℤ := if e = 1 then 2 else parallelLower e

-- The parallel IDs carry -2 and 2, while the fixed negative loop contributes zero to every cut.
-- The second parallel arc must use its entire residual capacity.
private example :
    ∃ f : Fin 3 → ℤ, IsCirculation parallelTail parallelHead f ∧
      ∀ e, parallelLower e ≤ f e ∧ f e ≤ parallelUpper e := by
  apply (exists_bounded_circulation_iff parallelTail parallelHead parallelLower parallelUpper
    (by decide)).mpr
  intro S
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have h : S = {false, true} := by
      ext b
      cases b <;> simp [hf, ht]
    rw [h]
    decide
  · have h : S = {false} := by
      ext b
      cases b <;> simp [hf, ht]
    rw [h]
    decide
  · have h : S = {true} := by
      ext b
      cases b <;> simp [hf, ht]
    rw [h]
    decide
  · have h : S = ∅ := by
      ext b
      cases b <;> simp [hf, ht]
    rw [h]
    decide

-- At {true}, one unit is forced to enter, with no leaving arc.
private example :
    ¬ ∃ f : Unit → ℤ, IsCirculation (fun _ => false) (fun _ => true) f ∧
      ∀ e, 1 ≤ f e ∧ f e ≤ 1 := by
  intro h
  have hcut := (exists_bounded_circulation_iff (V := Bool) (E := Unit)
    (fun _ => false) (fun _ => true) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)).mp h
    {true}
  revert hcut
  decide

-- A negative fractional circulation on the two opposite arcs can be rounded arcwise.
private example :
    ∃ f : Bool → ℤ, IsCirculation id (! ·) f ∧ ∀ e, -1 ≤ f e ∧ f e ≤ 0 := by
  have hx : IsCirculation (V := Bool) id (! ·) (fun _ => (-1 / 2 : ℝ)) := by
    intro v
    rw [sum_filter, sum_filter, Fintype.sum_bool, Fintype.sum_bool]
    cases v <;> simp only [id_eq, Bool.not_false, Bool.not_true, Bool.true_eq_false,
      Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero]
  obtain ⟨f, hf, hb⟩ := exists_circulation_floor_ceil id (! ·) _ hx
  have hlo : ⌊(-1 / 2 : ℝ)⌋ = -1 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hhi : ⌈(-1 / 2 : ℝ)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    norm_num
  exact ⟨f, hf, fun e => by simpa only [hlo, hhi] using hb e⟩

end Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork
