/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import CslibFrontier.Foundations.GroupTheory.Perm.CyclePeriod

/-!
# Pointer doubling along the cycles of a permutation

Read a permutation `f` as a family of circular lists: the list of a periodic point `x` is
its cycle, and the length of the list is the period of `x`. A window of pointer doubling
(`Cslib.FunctionalGraph.Doubling.window`) that is at least as long as the period covers the
whole cycle. So the least of the next `2 ^ r` successors of `x`, `ahead f r x`, is the least
point of the cycle of `x` whenever the period is at most `2 ^ r`.

## Main definitions

* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ahead`: the least of the next `2 ^ r` successors.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.isLeast_ahead`:
  `ahead` is the least point of a cycle with period at most `2 ^ r`.
* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ahead_eq_of_sameCycle`: on such a cycle, `ahead`
  is the same for all points.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm.CycleWindow

open Function Cslib.FunctionalGraph.Doubling _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [LinearOrder α] (f : Perm α)

/-- The least of the next `2 ^ r` successors of `x`, as pointer doubling with `min`
computes it. -/
@[expose] def ahead (r : ℕ) (x : α) : α :=
  window min f f r x

private theorem isLeast_ahead_image (r : ℕ) (x : α) :
    IsLeast ((fun k => f^[k + 1] x) '' Set.Iio (2 ^ r)) (ahead f r x) := by
  have himg : (fun k => f^[k + 1] x) '' Set.Iio (2 ^ r) =
      (fun k => f (f^[k] x)) '' Set.Iio (2 ^ r) :=
    Set.image_congr fun k _ => iterate_succ_apply' f k x
  rw [himg]
  exact isLeast_window_min f f r x

/-- `ahead f r x` is in the cycle of `x`. -/
theorem sameCycle_ahead (r : ℕ) (x : α) : f.SameCycle x (ahead f r x) := by
  obtain ⟨k, -, hk⟩ := (isLeast_ahead_image f r x).1
  change f^[k + 1] x = ahead f r x at hk
  rw [← hk, iterate_eq_pow]
  exact sameCycle_pow_right.2 .rfl

variable {f}

/-- On a cycle with period at most `2 ^ r`, `ahead` is the least point. -/
theorem isLeast_ahead {r : ℕ} {x : α} (hx : x ∈ periodicPts f)
    (h : minimalPeriod f x ≤ 2 ^ r) : IsLeast {y | f.SameCycle x y} (ahead f r x) := by
  have hfx : f x ∈ periodicPts f := hx.imp fun _ hn => ⟨hn.1, hn.2.apply⟩
  have himg : (fun k => f^[k + 1] x) '' Set.Iio (2 ^ r) = {y | f.SameCycle x y} := by
    have := image_iterate_Iio hfx (N := 2 ^ r) (by rwa [minimalPeriod_apply hx])
    simp only [← iterate_succ_apply, sameCycle_apply_left] at this
    exact this
  exact himg ▸ isLeast_ahead_image f r x

/-- On a cycle with period at most `2 ^ r`, `ahead` is the same for all points. -/
theorem ahead_eq_of_sameCycle {r : ℕ} {x y : α} (hx : x ∈ periodicPts f)
    (h : minimalPeriod f x ≤ 2 ^ r) (hxy : f.SameCycle x y) : ahead f r y = ahead f r x := by
  have hy : y ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1
    (SameCycle.minimalPeriod_eq hxy ▸ minimalPeriod_pos_of_mem_periodicPts hx)
  refine (isLeast_ahead hy (by rwa [← SameCycle.minimalPeriod_eq hxy])).unique ?_
  have hset : {z | f.SameCycle y z} = {z | f.SameCycle x z} :=
    Set.ext fun z => ⟨hxy.trans, hxy.symm.trans⟩
  exact hset ▸ isLeast_ahead hx h

/-- On `Fin N`, `ahead` is doubling on the table of the permutation. -/
theorem val_ahead {N : ℕ} (f : Perm (Fin N)) {g : ℕ → ℕ} (hg : ∀ x, (f x).val = g x) (r : ℕ)
    (x : Fin N) : (ahead f r x).val = window min g g r x :=
  window_map (φ := Fin.val) (ψ := Fin.val) (g := f) (v := f) hg hg Fin.val_min r x

end Cslib.ForMathlib.Equiv.Perm.CycleWindow
