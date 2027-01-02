/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul

/-!
# Signed incidence of indexed arcs

Each column has a positive contribution at the tail and a negative one at the head.
A loop cancels, and parallel arcs retain distinct column indices. Pairing a column with
vertex labels gives their difference. Multiplying by arc values gives net outflow,
so summing rows over a set of vertices measures the net flow leaving that set.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {V E : Type*} [DecidableEq V]

/-- The vertex-arc matrix with the net outflow sign convention. -/
@[expose] def signedIncidence (R : Type*) [Zero R] [One R] [Sub R] (tail head : E → V) :
    Matrix V E R :=
  Matrix.of fun x e => (if x = tail e then 1 else 0) - (if x = head e then 1 else 0)

variable {R : Type*} [Ring R] (tail head : E → V)

/-- A column pairs with vertex labels by taking the tail value minus the head value. -/
theorem sum_mul_signedIncidence [Fintype V] (s : V → R) (e : E) :
    ∑ x, s x * signedIncidence R tail head x e = s (tail e) - s (head e) := by
  simp [signedIncidence, mul_sub, sum_sub_distrib]

variable [Fintype E]

/-- Summing rows cancels all internal arcs, leaving outgoing minus incoming flow. -/
theorem sum_signedIncidence_mulVec (f : E → R) (X : Finset V) :
    ∑ x ∈ X, (signedIncidence R tail head *ᵥ f) x =
      ∑ e, (if tail e ∈ X ∧ head e ∉ X then f e else 0) -
      ∑ e, (if head e ∈ X ∧ tail e ∉ X then f e else 0) := by
  simp only [mulVec, dotProduct, signedIncidence, of_apply, sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  split_ifs <;> simp_all

/-- Each row computes the net outflow at its vertex. -/
theorem signedIncidence_mulVec (f : E → R) (x : V) :
    (signedIncidence R tail head *ᵥ f) x =
      ∑ e, (if x = tail e then f e else 0) - ∑ e, (if x = head e then f e else 0) := by
  simp [mulVec, dotProduct, signedIncidence, sub_mul, sum_sub_distrib]

/-- The row product at a vertex with no incident arcs is zero. -/
theorem signedIncidence_mulVec_eq_zero_of_ne (f : E → R) (x : V)
    (htail : ∀ e, x ≠ tail e) (hhead : ∀ e, x ≠ head e) :
    (signedIncidence R tail head *ᵥ f) x = 0 := by
  simp only [signedIncidence_mulVec, htail, hhead, ite_false, sum_const_zero, sub_zero]

variable {tail head} in
/-- With zero net outflow at each vertex, the sum of arc values times
head-minus-tail label differences vanishes. Only the arc index type needs to be finite. -/
theorem sum_mul_sub_eq_zero_of_signedIncidence_mulVec_eq_zero
    {f : E → R} (hbalance : signedIncidence R tail head *ᵥ f = 0) (q : V → R) :
    ∑ i, f i * (q (head i) - q (tail i)) = 0 := by
  let vertices := Finset.univ.image tail ∪ Finset.univ.image head
  have endpointSum (endpoint : E → V) (hmem : ∀ i, endpoint i ∈ vertices) :
      (∑ v ∈ vertices, (∑ i, if v = endpoint i then f i else 0) * q v) =
        ∑ i, f i * q (endpoint i) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_ite_eq', hmem i, ite_true]
  have htail (i : E) : tail i ∈ vertices :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hhead (i : E) : head i ∈ vertices :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [← endpointSum head hhead, ← endpointSum tail htail]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv := congrFun hbalance v
  rw [signedIncidence_mulVec, Pi.zero_apply, sub_eq_zero] at hv
  rw [hv]

end Cslib.ForMathlib.Matrix
