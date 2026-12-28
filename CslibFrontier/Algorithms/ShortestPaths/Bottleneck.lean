/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The bottleneck semiring

For a linear order `α` with a least and a greatest element, `Bottleneck α` is `α` with addition
`min`, multiplication `max`, zero `⊤` and one `⊥` ([GondranMinoux2008], Chapter 4, §6.14, there
on `ℝ₊`). It is a commutative semiring with idempotent addition; a matrix product in it is the
min-max product `(A B) i j = min_k max (A i k) (B k j)`, whose entries along matrix powers are
bottleneck (minimax) path values. Mathlib's `Tropical` is the analogous synonym for `(min, +)`.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.Bottleneck`: the semiring `(α, min, max, ⊤, ⊥)`, with the
  identity maps `Bottleneck.of` and `Bottleneck.down`.

## Main results

* `Cslib.Algorithms.ShortestPaths.Bottleneck.down_sum`: a finite sum is the infimum of the values.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset

namespace Cslib.Algorithms.ShortestPaths

/-- The bottleneck semiring on `α`: addition `min`, multiplication `max`, zero `⊤`, one `⊥`
([GondranMinoux2008], Chapter 4, §6.14, there on `ℝ₊`). -/
@[expose] def Bottleneck (α : Type*) : Type _ := α

namespace Bottleneck

variable {α : Type*}

/-- The identity map from `α` to `Bottleneck α`. -/
@[expose] def of : α ≃ Bottleneck α := Equiv.refl _

/-- The identity map from `Bottleneck α` to `α`. -/
@[expose] def down : Bottleneck α ≃ α := Equiv.refl _

@[simp] theorem down_of (a : α) : down (of a) = a := rfl

@[simp] theorem of_down (a : Bottleneck α) : of (down a) = a := rfl

@[ext] theorem ext {a b : Bottleneck α} (h : down a = down b) : a = b := h

variable [LinearOrder α] [BoundedOrder α]

instance : Add (Bottleneck α) := ⟨fun a b => of (min (down a) (down b))⟩
instance : Mul (Bottleneck α) := ⟨fun a b => of (max (down a) (down b))⟩
instance : Zero (Bottleneck α) := ⟨of ⊤⟩
instance : One (Bottleneck α) := ⟨of ⊥⟩

omit [BoundedOrder α] in
@[simp] theorem down_add (a b : Bottleneck α) : down (a + b) = min (down a) (down b) := rfl
omit [BoundedOrder α] in
@[simp] theorem down_mul (a b : Bottleneck α) : down (a * b) = max (down a) (down b) := rfl
@[simp] theorem down_zero : down (0 : Bottleneck α) = ⊤ := rfl
@[simp] theorem down_one : down (1 : Bottleneck α) = ⊥ := rfl

instance : CommSemiring (Bottleneck α) where
  add_assoc _ _ _ := ext (by simp [min_assoc])
  zero_add _ := ext (by simp)
  add_zero _ := ext (by simp)
  add_comm _ _ := ext (by simp [min_comm])
  mul_assoc _ _ _ := ext (by simp [max_assoc])
  one_mul _ := ext (by simp)
  mul_one _ := ext (by simp)
  zero_mul _ := ext (by simp)
  mul_zero _ := ext (by simp)
  left_distrib _ _ _ := ext (by simp [max_min_distrib_left])
  right_distrib _ _ _ := ext (by simp [max_min_distrib_right])
  mul_comm _ _ := ext (by simp [max_comm])
  nsmul := nsmulRec
  natCast n := if n = 0 then 0 else 1
  natCast_zero := rfl
  natCast_succ n := ext (by cases n <;> simp)

instance : IsAddIdempotent (Bottleneck α) := ⟨fun _ => ext (by simp)⟩

/-- A finite sum in the bottleneck semiring is the infimum of the values. -/
theorem down_sum {ι : Type*} (s : Finset ι) (f : ι → Bottleneck α) :
    down (∑ i ∈ s, f i) = s.inf fun i => down (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, inf_insert, down_add, ih]

end Bottleneck

end Cslib.Algorithms.ShortestPaths
