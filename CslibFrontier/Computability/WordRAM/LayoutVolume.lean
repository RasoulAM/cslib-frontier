/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutColumns
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Layout words linear in a volume

Some layouts place tables whose total size, the volume, is large, while their shapes depend
only on a small scale. Every word of such a layout, a count or an address, is then at most the
volume times a polynomial in the small scale. `linear volume scale` collects the functions `f`
with `f x ≤ (volume x + 1) * p x` for a word `p` polynomial in the scale.

These words are closed under addition and under products with words polynomial in the scale,
but not under products with each other, so they do not form a subsemiring like `polynomial`:
they form a module over it. A lane index width is polynomial in the scale while the number of
lanes it addresses is linear in the volume: such a width is a
`Dimension (polynomial scale) (linear volume scale)`.

## Main definitions

* `linear`: the words at most linear in a volume, as a module over the words polynomial in the
  scale.

## Main results

* `mem_linear`: a word is linear exactly when `f x ≤ C * (volume x + 1) * (scale x + 1) ^ e`
  for constants `C` and `e`.
* `linear.of_polynomial`, `linear.of_le_volume` and `linear.of_le`: words polynomial in the scale,
  words below the volume and words below a linear word are linear.
* `linear.mul_left`, `linear.mul_right`, `linear.max` and `linear.sup`: products with polynomial
  words, maxima and the largest register of a bank stay linear.
* `Dimension.const_add`: a fixed number of extra index bits keeps a dimension.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

open Turing.MultiTapeTM (PolyBounded)

variable {α : Type*}

/-- The words at most linear in `volume`: `f x ≤ (volume x + 1) * p x` for a word `p` polynomial
in the scale. They form a module over the words `polynomial scale`, which multiply them
pointwise. -/
@[expose] def linear (volume scale : α → ℕ) : Submodule (polynomial scale) (α → ℕ) where
  carrier := {f | ∃ p ∈ polynomial scale, ∀ x, f x ≤ (volume x + 1) * p x}
  zero_mem' := ⟨0, zero_mem _, fun _ => Nat.zero_le _⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    exact ⟨p + q, add_mem hp hq, fun x => (Nat.add_le_add (hf x) (hg x)).trans_eq
      (Nat.mul_add ..).symm⟩
  smul_mem' := by
    rintro ⟨r, hr⟩ f ⟨p, hp, hf⟩
    exact ⟨r * p, mul_mem hr hp, fun x => (Nat.mul_le_mul_left (r x) (hf x)).trans_eq
      (Nat.mul_left_comm ..)⟩

variable {volume scale f g : α → ℕ}

/-- A word is linear exactly when it has an explicit bound
`C * (volume x + 1) * (scale x + 1) ^ e`. -/
theorem mem_linear :
    f ∈ linear volume scale ↔ ∃ C e : ℕ, ∀ x, f x ≤ C * (volume x + 1) * (scale x + 1) ^ e := by
  constructor
  · rintro ⟨p, hp, hf⟩
    obtain ⟨C, e, hp⟩ := PolyBounded.exists_le hp
    exact ⟨C, e, fun x => (hf x).trans <| (Nat.mul_le_mul_left _ (hp x)).trans_eq (by ring)⟩
  · rintro ⟨C, e, hf⟩
    exact ⟨_, PolyBounded.of_forall_le C e fun _ => le_rfl, fun x => (hf x).trans_eq (by ring)⟩

/-- The square of the volume is not linear: the words do not form a subsemiring. -/
private example : (fun x : ℕ => x * x) ∉ linear (fun x => x) (fun _ => 0) := by
  rintro ⟨p, hp, h⟩
  obtain ⟨C, e, hp⟩ := PolyBounded.exists_le hp
  have := (h (2 * C + 1)).trans (Nat.mul_le_mul_left _ (hp (2 * C + 1)))
  simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at this
  nlinarith

namespace linear

/-- A word below a linear word is linear. -/
theorem of_le (hg : Word (linear volume scale) g) (h : ∀ x, f x ≤ g x) :
    Word (linear volume scale) f :=
  let ⟨p, hp, hg⟩ := hg
  ⟨p, hp, fun x => (h x).trans (hg x)⟩

/-- A word polynomial in the scale is linear in any volume. -/
theorem of_polynomial (hf : PolyBounded scale f) : Word (linear volume scale) f :=
  ⟨f, hf, fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

/-- A word below the volume is linear. -/
theorem of_le_volume (h : ∀ x, f x ≤ volume x) : Word (linear volume scale) f :=
  ⟨1, one_mem _, fun x => by simpa using (h x).trans (Nat.le_succ _)⟩

/-- The product of a polynomial word with a linear word is linear. -/
theorem mul_left (hf : PolyBounded scale f) (hg : Word (linear volume scale) g) :
    Word (linear volume scale) (fun x => f x * g x) :=
  (linear volume scale).smul_mem (⟨f, hf⟩ : polynomial scale) hg

/-- The product of a linear word with a polynomial word is linear. -/
theorem mul_right (hf : Word (linear volume scale) f) (hg : PolyBounded scale g) :
    Word (linear volume scale) (fun x => f x * g x) := by
  simpa only [Nat.mul_comm] using mul_left hg hf

/-- The larger of two linear words is linear. -/
theorem max (hf : Word (linear volume scale) f) (hg : Word (linear volume scale) g) :
    Word (linear volume scale) (fun x => max (f x) (g x)) :=
  of_le (Word.add hf hg) fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

/-- The largest register of a fixed finite bank of linear words is linear. -/
theorem sup {ι : Type*} [Fintype ι] {f : α → ι → ℕ} (h : Columns (linear volume scale) f) :
    Word (linear volume scale) (fun x => Finset.univ.sup (f x)) := by
  refine of_le ((linear volume scale).sum_mem (t := Finset.univ) fun i _ => h i) fun x => ?_
  rw [Finset.sum_apply]
  exact Finset.sup_le fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

end linear

/-- Adding a fixed number `v` of index bits keeps a dimension whose width is polynomial and
whose span is linear (the span grows by the factor `2 ^ v`). -/
theorem Dimension.const_add (v : ℕ)
    (hf : Dimension (polynomial scale) (linear volume scale) f) :
    Dimension (polynomial scale) (linear volume scale) (fun x => v + f x) := by
  have value : PolyBounded scale f := hf.value
  refine ⟨(by growth_poly : PolyBounded scale fun x => v + f x), ?_⟩
  simpa only [pow_add] using linear.mul_left (f := fun _ => 2 ^ v) (by growth_poly) hf.span

end Cslib.WordRAM.LayoutExpression
