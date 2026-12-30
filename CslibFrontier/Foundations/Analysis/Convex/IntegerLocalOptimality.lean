/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Order.Lattice
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Fintype.Order

/-!
# Local optimality for shift-invariant submodular integer costs

## Main results

* `le_cost_on_anchor_iff_unit_moves` tests optimality of a submodular, shift-invariant cost
  on a slice with one coordinate held fixed. The test uses comparable points at
  coordinatewise distance at most one.

## References

[Murota, *Discrete Convex Analysis*][Murota2003], §7.1, equation (7.2), and §7.5,
Theorem 7.14(2). The fixed coordinate is the extra coordinate of the lift in (7.2).
-/

public section

namespace Cslib.ForMathlib

variable {V R : Type*} [AddCommSemigroup R] [Preorder R] [AddLeftMono R] [AddLeftReflectLE R]

private theorem le_cost_of_le_of_unit_up
    {f : (V → ℤ) → WithTop R} {a : V} {x : V → ℤ}
    (hsub : ∀ u v, f (u ⊓ v) + f (u ⊔ v) ≤ f u + f v)
    (hshift : ∀ (u : V → ℤ) (c : ℤ), f (fun i => u i + c) = f u)
    (hx : f x ≠ ⊤)
    (hup : ∀ y : V → ℤ, y a = x a → x ≤ y → (∀ i, y i ≤ x i + 1) → f x ≤ f y)
    (k : ℕ) (y : V → ℤ) (ha : y a = x a) (hxy : x ≤ y)
    (hgap : ∀ i, y i ≤ x i + k) : f x ≤ f y := by
  induction k generalizing y with
  | zero =>
    have h : y = x := funext fun i => le_antisymm (by simpa using hgap i) (hxy i)
    rw [h]
  | succ k ih =>
    -- Clip at height `k`; the translated surplus stays within a unit of `x`.
    let shifted : V → ℤ := fun i => x i + k
    let clipped := y ⊓ shifted
    let step : V → ℤ := fun i => (y ⊔ shifted) i + -(k : ℤ)
    have hclip : f x ≤ f clipped := by
      apply ih clipped
      · change min (y a) (x a + k) = x a
        rw [ha, min_eq_left (by omega)]
      · exact le_inf hxy (fun i => by dsimp [shifted]; omega)
      · exact fun i => inf_le_right (a := y i)
    have hstep : f x ≤ f step := by
      apply hup step
      · change max (y a) (x a + k) + -(k : ℤ) = x a
        rw [ha, max_eq_right (by omega)]
        omega
      · intro i
        change x i ≤ max (y i) (x i + k) + -(k : ℤ)
        have := le_max_right (y i) (x i + k)
        omega
      · intro i
        change max (y i) (x i + k) + -(k : ℤ) ≤ x i + 1
        have := hgap i
        omega
    have h := hsub y shifted
    rw [hshift x (k : ℤ), ← hshift (y ⊔ shifted) (-(k : ℤ))] at h
    have hsum : f x + f x ≤ f y + f x := (add_le_add hclip hstep).trans h
    exact WithTop.le_of_add_le_add_right hx hsum

/-- A finite-valued point minimizes a submodular, shift-invariant integer cost on its
anchored slice exactly when it minimizes among upward and downward unit moves in that slice.
A unit move may change any subset of coordinates by the same sign. -/
theorem le_cost_on_anchor_iff_unit_moves [Finite V]
    {f : (V → ℤ) → WithTop R} {a : V} {x : V → ℤ}
    (hsub : ∀ u v, f (u ⊓ v) + f (u ⊔ v) ≤ f u + f v)
    (hshift : ∀ (u : V → ℤ) (c : ℤ), f (fun i => u i + c) = f u)
    (hx : f x ≠ ⊤) :
    (∀ y : V → ℤ, y a = x a → f x ≤ f y) ↔
      ∀ y : V → ℤ, y a = x a →
        ((x ≤ y ∧ ∀ i, y i ≤ x i + 1) ∨ (y ≤ x ∧ ∀ i, x i ≤ y i + 1)) → f x ≤ f y := by
  refine ⟨fun h y ha _ => h y ha, fun h y ha => ?_⟩
  have upward {g : (V → ℤ) → WithTop R} {p q : V → ℤ}
      (hs : ∀ u v, g (u ⊓ v) + g (u ⊔ v) ≤ g u + g v)
      (ht : ∀ (u : V → ℤ) (c : ℤ), g (fun i => u i + c) = g u)
      (hp : g p ≠ ⊤)
      (hl : ∀ t : V → ℤ, t a = p a → p ≤ t → (∀ i, t i ≤ p i + 1) → g p ≤ g t)
      (hq : q a = p a) (hpq : p ≤ q) : g p ≤ g q := by
    obtain ⟨k, hk⟩ := Finite.bddAbove_range fun i => (q i - p i).toNat
    refine le_cost_of_le_of_unit_up hs ht hp hl k q hq hpq fun i => ?_
    have := hk (Set.mem_range_self i)
    omega
  have hsup : f x ≤ f (x ⊔ y) :=
    upward hsub hshift hx (fun t ht hxt hgap => h t ht (.inl ⟨hxt, hgap⟩))
      (by simp [ha]) le_sup_left
  -- Reflect the integer coordinates to reuse the upward argument below `x`.
  have hinf : f x ≤ f (x ⊓ y) := by
    let g : (V → ℤ) → WithTop R := fun t => f (-t)
    have hgsub (u v : V → ℤ) : g (u ⊓ v) + g (u ⊔ v) ≤ g u + g v := by
      have hmin : -(u ⊓ v) = -u ⊔ -v := funext fun i => (max_neg_neg (u i) (v i)).symm
      have hmax : -(u ⊔ v) = -u ⊓ -v := funext fun i => (min_neg_neg (u i) (v i)).symm
      simpa only [g, hmin, hmax, add_comm] using hsub (-u) (-v)
    have hgshift (u : V → ℤ) (c : ℤ) : g (fun i => u i + c) = g u := by
      change f (fun i => -(u i + c)) = f (-u)
      simpa only [Pi.neg_apply, neg_add] using hshift (-u) (-c)
    have hgx : g (-x) ≠ ⊤ := by simpa only [g, neg_neg] using hx
    have hgl (t : V → ℤ) (ht : t a = (-x) a) (hxt : -x ≤ t)
        (hgap : ∀ i, t i ≤ (-x) i + 1) : g (-x) ≤ g t := by
      simpa only [g, neg_neg] using h (-t) (by simp [ht]) (.inr
        ⟨fun i => neg_le.mp (hxt i), fun i => by
          have := hgap i
          simp only [Pi.neg_apply] at this ⊢
          omega⟩)
    have hcomp : -x ≤ -(x ⊓ y) := fun i => neg_le_neg (inf_le_left (a := x i) (b := y i))
    simpa only [g, neg_neg] using
      upward hgsub hgshift hgx hgl (by simp [ha]) hcomp
  exact WithTop.le_of_add_le_add_left hx <|
    (add_le_add hinf hsup).trans (hsub x y)

end Cslib.ForMathlib
