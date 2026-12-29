/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The period of a point and its cycle

The period of a point `x` under a permutation `f` (`Function.minimalPeriod f x`) is the
number of points of the cycle of `x`, and `0` when the cycle is infinite. The points of a
cycle have the same period, and each is reached from `x` in fewer steps than the period
when `x` is periodic.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.SameCycle.minimalPeriod_eq`: the points of a cycle have one
  period.
* `Cslib.ForMathlib.Equiv.Perm.SameCycle.exists_iterate_lt_minimalPeriod`: a point of the
  cycle of a periodic point `x` is reached in fewer steps than the period of `x`.
* `Cslib.ForMathlib.Equiv.Perm.image_iterate_Iio`: the cycle of a periodic point is the
  set of its first iterates.
* `Cslib.ForMathlib.Equiv.Perm.ncard_sameCycle`: a cycle has as many points as its period.
* `Cslib.ForMathlib.Equiv.Perm.ncard_sameCycle_and`: the points of a cycle with a property,
  counted along the cycle.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm

open Function _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} {f : Perm α} {x y : α}

/-- The points of one cycle have the same period. -/
theorem SameCycle.minimalPeriod_eq (h : f.SameCycle x y) :
    minimalPeriod f x = minimalPeriod f y := by
  refine apply_eq_of_sameCycle (f := minimalPeriod f) (fun a => ?_) h
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨fun hn => ?_, IsPeriodicPt.apply⟩
  exact f.injective ((iterate_succ_apply' f n a).symm.trans ((iterate_succ_apply f n a).trans hn))

/-- A point of the cycle of a periodic point `x` is reached from `x` in fewer steps than
the period of `x`. -/
theorem SameCycle.exists_iterate_lt_minimalPeriod (h : f.SameCycle x y)
    (hx : x ∈ periodicPts f) : ∃ k < minimalPeriod f x, f^[k] x = y := by
  obtain ⟨i, rfl⟩ := h
  have hpos : (0 : ℤ) < minimalPeriod f x :=
    Int.natCast_pos.2 (minimalPeriod_pos_of_mem_periodicPts hx)
  have hnn := Int.emod_nonneg i hpos.ne'
  refine ⟨(i % (minimalPeriod f x : ℤ)).toNat, (Int.toNat_lt hnn).2 (Int.emod_lt_of_pos i hpos),
    ?_⟩
  rw [iterate_eq_pow, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  exact MulAction.zpow_smul_mod_minimalPeriod f x i

/-- The first `N` iterates of a periodic point are its cycle when `N` is at least its
period. -/
theorem image_iterate_Iio (hx : x ∈ periodicPts f) {N : ℕ} (h : minimalPeriod f x ≤ N) :
    (fun k => f^[k] x) '' Set.Iio N = {y | f.SameCycle x y} := by
  ext y
  constructor
  · rintro ⟨k, -, rfl⟩
    change f.SameCycle x (f^[k] x)
    rw [iterate_eq_pow]
    exact sameCycle_pow_right.2 .rfl
  · intro hy
    obtain ⟨k, hk, rfl⟩ := SameCycle.exists_iterate_lt_minimalPeriod hy hx
    exact ⟨k, hk.trans_le h, rfl⟩

variable (f x) in
/-- A cycle has as many points as its period. Both are `0` when the cycle is infinite. -/
theorem ncard_sameCycle : {y | f.SameCycle x y}.ncard = minimalPeriod f x := by
  have h : {y | f.SameCycle x y} = MulAction.orbit (Subgroup.zpowers f) x := by
    ext y
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨f ^ i, i, rfl⟩, hi⟩, by rintro ⟨⟨_, i, rfl⟩, hi⟩; exact ⟨i, hi⟩⟩
  rw [h, ← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitZPowersEquiv f x), Nat.card_zmod]
  rfl

/-- The number of points with a property in the cycle of a periodic point, as a sum along
the cycle. -/
theorem ncard_sameCycle_and (hx : x ∈ periodicPts f) (p : α → Prop) [DecidablePred p] :
    {y | f.SameCycle x y ∧ p y}.ncard =
      ∑ k ∈ Finset.range (minimalPeriod f x), if p (f^[k] x) then 1 else 0 := by
  have himg : {y | f.SameCycle x y ∧ p y} =
      (fun k => f^[k] x) '' ((Finset.range (minimalPeriod f x)).filter fun k => p (f^[k] x)) := by
    ext y
    constructor
    · rintro ⟨hc, hp⟩
      obtain ⟨k, hk, rfl⟩ := (image_iterate_Iio hx le_rfl).ge hc
      exact ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hp⟩), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hk, hp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      exact ⟨(image_iterate_Iio hx le_rfl).le ⟨k, Finset.mem_range.1 hk, rfl⟩, hp⟩
  have hinj : Set.InjOn (fun k => f^[k] x)
      ((Finset.range (minimalPeriod f x)).filter fun k => p (f^[k] x)) :=
    iterate_injOn_Iio_minimalPeriod.mono fun k hk =>
      Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).1
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_filter]

end Cslib.ForMathlib.Equiv.Perm
