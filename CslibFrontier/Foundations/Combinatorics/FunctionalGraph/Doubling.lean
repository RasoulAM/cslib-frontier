/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pointer doubling

Pointer doubling combines, in `r` rounds, the values at the `2 ^ r` points
`x, g x, g (g x), …` of a self-map `g`: round `r + 1` combines the result at `x` with the
result at `g^[2 ^ r] x`. `Cslib.FunctionalGraph.Doubling.window` is this recurrence. With `min` it
computes the least value of the window.

## Main definitions

* `Cslib.FunctionalGraph.Doubling.window`: the doubling recurrence.
* `Cslib.FunctionalGraph.Doubling.rowMin`: the least value on the numbers below `N`, by
  doubling.

## Main results

* `Cslib.FunctionalGraph.Doubling.isLeast_window_min`: doubling with `min` computes the
  least value of the window.
* `Cslib.FunctionalGraph.Doubling.window_map`: doubling commutes with a change of
  representation.
* `Cslib.FunctionalGraph.Doubling.window_add`: doubling with `+` sums the window.
* `Cslib.FunctionalGraph.Doubling.isLeast_rowMin`: the least value on the numbers below `N`.
-/

public section

namespace Cslib.FunctionalGraph.Doubling

variable {α β : Type*}

/-- `window op g v r x` combines by `op` the values of `v` at the `2 ^ r` points
`x, g x, g (g x), …`, the way pointer doubling does. -/
@[expose] def window (op : β → β → β) (g : α → α) (v : α → β) : ℕ → α → β
  | 0 => v
  | r + 1 => fun x => op (window op g v r x) (window op g v r (g^[2 ^ r] x))

/-- Doubling commutes with a change of representation. -/
theorem window_map {α' β' : Type*} {φ : α → α'} {ψ : β → β'} {op : β → β → β}
    {op' : β' → β' → β'} {g : α → α} {g' : α' → α'} {v : α → β} {v' : α' → β'}
    (hg : Function.Semiconj φ g g') (hv : ∀ x, ψ (v x) = v' (φ x))
    (hop : ∀ a b, ψ (op a b) = op' (ψ a) (ψ b)) (r : ℕ) (x : α) :
    ψ (window op g v r x) = window op' g' v' r (φ x) := by
  induction r generalizing x with
  | zero => exact hv x
  | succ r ih =>
    change ψ (op (window op g v r x) (window op g v r (g^[2 ^ r] x))) =
      op' (window op' g' v' r (φ x)) (window op' g' v' r (g'^[2 ^ r] (φ x)))
    rw [hop, ih, ih, (hg.iterate_right _).eq]

/-- Doubling with `+` sums the window. -/
theorem window_add [AddCommMonoid β] (g : α → α) (v : α → β) (r : ℕ) (x : α) :
    window (· + ·) g v r x = ∑ k ∈ Finset.range (2 ^ r), v (g^[k] x) := by
  induction r generalizing x with
  | zero => simp [window]
  | succ r ih =>
    change window (· + ·) g v r x + window (· + ·) g v r (g^[2 ^ r] x) = _
    rw [ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by
      rw [Nat.add_comm, Function.iterate_add_apply])

/-- Doubling with `min` gives the least value of the window. -/
theorem isLeast_window_min [LinearOrder β] (g : α → α) (v : α → β) (r : ℕ) (x : α) :
    IsLeast ((fun k => v (g^[k] x)) '' Set.Iio (2 ^ r)) (window min g v r x) := by
  induction r generalizing x with
  | zero =>
    refine ⟨⟨0, by simp, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (by simpa using hk)
    exact le_rfl
  | succ r ih =>
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
    have : (fun k => v (g^[k] x)) '' Set.Iio (2 ^ (r + 1)) =
        (fun k => v (g^[k] x)) '' Set.Iio (2 ^ r) ∪
          (fun k => v (g^[k] (g^[2 ^ r] x))) '' Set.Iio (2 ^ r) := by
      ext b
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, h2]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k (2 ^ r) with h | h
        · exact .inl ⟨k, h, rfl⟩
        · exact .inr ⟨k - 2 ^ r, by omega, by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨k + 2 ^ r, by omega, by rw [Function.iterate_add_apply]⟩
    rw [this]
    exact (ih x).union (ih _)

/-- The least of `v` on the first `2 ^ r` numbers below `N`, by doubling along the
successor that stops at `N - 1`. -/
@[expose] def rowMin [LinearOrder β] (N : ℕ) (v : ℕ → β) (r : ℕ) : β :=
  window min (fun x => min (x + 1) (N - 1)) v r 0

/-- `rowMin` is the least value below `N` once `N ≤ 2 ^ r`. -/
theorem isLeast_rowMin [LinearOrder β] {N r : ℕ} (v : ℕ → β) (hN : 0 < N) (hr : N ≤ 2 ^ r) :
    IsLeast (v '' Set.Iio N) (rowMin N v r) := by
  have hit (k : ℕ) : (fun x => min (x + 1) (N - 1))^[k] 0 = min k (N - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      omega
  have h := isLeast_window_min (fun x => min (x + 1) (N - 1)) v r 0
  have hset : (fun k => v ((fun x => min (x + 1) (N - 1))^[k] 0)) '' Set.Iio (2 ^ r) =
      v '' Set.Iio N := by
    ext b
    simp only [Set.mem_image, Set.mem_Iio, hit]
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨min k (N - 1), by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by omega, by rw [show min k (N - 1) = k by omega]⟩
  rwa [hset] at h

end Cslib.FunctionalGraph.Doubling
