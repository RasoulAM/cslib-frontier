/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Ring.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase

/-!
# Arithmetic and width bounds for layout words

A register of a fixed program may contain a native expression, or it may carry a
polynomial bound relative to the input size. Both classes of functions are closed
under addition and multiplication. Membership of a dimension and its power of two
is tracked separately because exponentiation need not preserve polynomial growth.

The planned butterfly construction uses `fits_of_polynomial_le` for
`ButterflyRoot.generatedBound_fits` in `NativeButterflyGeneratedBounds` and
`StageReplay.wordSize_le` in `NativeCheckedStageWidth`.

## Main definitions

* `scalars` collects the functions represented by expressions in a fixed environment.
* `polynomial` collects the functions with a `PolyBounded` estimate at a given scale.
* `Dimension` records an index width and its span, each in a given class of words.

## Main results

* `Dimension.add` combines two lane dimensions and their spans.
* `fits_of_polynomial_le` turns a power bound into an affine word width.
* `exists_bank_width` gives one word width for every register of a fixed finite bank.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

open Turing.MultiTapeTM (PolyBounded)

variable {α : Type*}

/-- The natural-valued functions of the input represented by native expressions. -/
@[expose] def scalars {n : ℕ} (env : α → Fin n → ℕ) : Subsemiring (α → ℕ) where
  carrier := {f | Scalar env f}
  zero_mem' := Scalar.literal 0
  one_mem' := Scalar.literal 1
  add_mem' := Scalar.add
  mul_mem' := Scalar.mul

/-- A dimension is available together with the number of lanes it indexes: the number of bits
belongs to `V` and the number of lanes to `W`. The two classes differ when lane counts may be
large but index widths stay small; within one subsemiring `S` they are `Dimension S S`. -/
structure Dimension {σ τ : Type*} [SetLike σ (α → ℕ)] [SetLike τ (α → ℕ)] (V : σ) (W : τ)
    (f : α → ℕ) : Prop where
  /-- The number of bits in a lane index. -/
  value : f ∈ V
  /-- The number of lanes addressed by that many bits. -/
  span : (fun x => 2 ^ f x) ∈ W

/-- Concatenating two lane indices multiplies their spans. -/
theorem Dimension.add {S : Subsemiring (α → ℕ)} {f g : α → ℕ}
    (hf : Dimension S S f) (hg : Dimension S S g) : Dimension S S (f + g) := by
  refine ⟨S.add_mem hf.value hg.value, ?_⟩
  simp only [Pi.add_apply, pow_add]
  exact S.mul_mem hf.span hg.span

/-- Native expressions can form the span by shifting one. -/
theorem Scalar.dimension {n : ℕ} {env : α → Fin n → ℕ} {f : α → ℕ}
    (hf : Scalar env f) : Dimension (scalars env) (scalars env) f :=
  ⟨hf, hf.pow2⟩

/-- The subsemiring of functions bounded by a polynomial in the input scale.
Inputs of the same scale may carry different data. -/
@[expose] def polynomial (scale : α → ℕ) : Subsemiring (α → ℕ) where
  carrier := {f | PolyBounded scale f}
  zero_mem' := PolyBounded.const 0
  one_mem' := PolyBounded.const 1
  add_mem' := PolyBounded.add
  mul_mem' := PolyBounded.mul

/-- A fixed power of `s + 2` fits in an affine function of the input width `w`.
The bound still gives `k + 1` bits at width zero. -/
theorem fits_of_polynomial_le {m s k w : ℕ} (h : m ≤ (s + 2) ^ k) (small : Fits w s) :
    Fits (k * (w + 1) + 1) m := by
  have room : s + 2 ≤ 2 ^ (w + 1) := by
    have hs : s + 1 ≤ 2 ^ w := small
    rw [pow_succ]
    omega
  have bound := h.trans (Nat.pow_le_pow_left room k)
  rw [← pow_mul, Nat.mul_comm] at bound
  exact bound.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))

/-- All words in a fixed finite bank fit at a common width depending only on the input
width. The bank may be empty. -/
theorem exists_bank_width {ι : Type*} [Finite ι] {s : α → ℕ} {f : α → ι → ℕ}
    (h : ∀ i, (fun x => f x i) ∈ polynomial s) :
    ∃ k : ℕ, ∀ x w, Fits w (s x) → ∀ i, Fits (k * (w + 1) + 1) (f x i) := by
  let := Fintype.ofFinite ι
  have total : PolyBounded s (fun x => ∑ i, f x i) :=
    PolyBounded.sum Finset.univ (u := fun i x => f x i) fun i _ => h i
  have shifted : PolyBounded (fun x => s x + 2) (fun x => ∑ i, f x i) :=
    total.grow fun x => Nat.le_add_right _ _
  obtain ⟨k, bound⟩ := shifted.exists_le_pow fun _ => Nat.le_add_left _ _
  refine ⟨k, fun x w hw i => fits_of_polynomial_le ?_ hw⟩
  exact (Finset.single_le_sum (f := f x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (bound x)

end Cslib.WordRAM.LayoutExpression
