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
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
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
* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ahead_ahead_eq_iff`: the test for such a cycle.
* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.isLeast_window_cycle`: a window at least as long
  as the period gives the least value on the cycle.
* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ncard_sameCycle_and_eq_window`: the number of
  points of a cycle with a property, by doubling along the successor that stops at one of
  its points.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm.CycleWindow

open Function Cslib.FunctionalGraph Cslib.FunctionalGraph.Doubling _root_.Equiv _root_.Equiv.Perm

section Cycle

variable {α : Type*} (f : Perm α)

/-- A window at least as long as the period of `x` gives the least value on the cycle of
`x`. -/
theorem isLeast_window_cycle {β : Type*} [LinearOrder β] (v : α → β) {r : ℕ} {x : α}
    (hx : x ∈ periodicPts f) (h : minimalPeriod f x ≤ 2 ^ r) :
    IsLeast (v '' {y | f.SameCycle x y}) (window min f v r x) := by
  rw [← image_iterate_Iio hx h, Set.image_image]
  exact isLeast_window_min f v r x

section Count

variable [DecidableEq α]

-- Following the successor that stops at `m` (`Cslib.FunctionalGraph.absorb`) from the
-- successor of `m`, for at least as many steps as the cycle of `m` has other points, visits
-- each of them once and then stays at `m`.
private theorem sum_absorb {m : α} (hm : m ∈ periodicPts f) (u : α → ℕ) {N : ℕ}
    (h : minimalPeriod f m ≤ N + 1) :
    u m + ∑ k ∈ Finset.range N,
        (fun y => if y = m then 0 else u y) ((absorb f (· = m))^[k] (f m)) =
      ∑ k ∈ Finset.range (minimalPeriod f m), u (f^[k] m) := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts hm
  have hne (k : ℕ) (hk : k + 1 < minimalPeriod f m) : f^[k + 1] m ≠ m := fun hm =>
    absurd (IsPeriodicPt.minimalPeriod_le k.succ_pos hm) (by omega)
  have hfirst (k : ℕ) (hk : k < minimalPeriod f m) : ∀ j < k, ¬f^[j] (f m) = m :=
    fun j hj hm => hne j (by omega) ((iterate_succ_apply f j m).trans hm)
  have hbefore (k : ℕ) (hk : k < minimalPeriod f m) :
      (absorb f (· = m))^[k] (f m) = f^[k + 1] m :=
    (absorb_iterate_of_forall_not f _ (f m) k (hfirst k hk)).trans
      (iterate_succ_apply f k m).symm
  have hafter (k : ℕ) (hk : minimalPeriod f m - 1 ≤ k) : (absorb f (· = m))^[k] (f m) = m := by
    have hlast : f^[minimalPeriod f m - 1] (f m) = m := by
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
        iterate_minimalPeriod]
    exact (absorb_iterate_of_first_visit f (· = m) (f m) hlast
      (hfirst _ (Nat.sub_lt hpos Nat.one_pos)) hk).trans hlast
  rw [← Finset.sum_range_add_sum_Ico _ (show minimalPeriod f m - 1 ≤ N by omega),
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk => by
      rw [hafter k (Finset.mem_Ico.1 hk).1]
      simp,
    add_zero]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hn, Nat.succ_sub_one, Finset.sum_range_succ', add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) rfl
  have hk' : k + 1 < minimalPeriod f m := by
    rw [hn]
    exact Nat.succ_lt_succ (Finset.mem_range.1 hk)
  rw [hbefore k (by omega)]
  simp only [hne k hk', ↓reduceIte]

/-- **Counting along a cycle by doubling.** The number of points of the cycle of `m` with
a property is found by `r` rounds of doubling with `+` along the successor that stops at
`m`, started at the successor of `m`, when the cycle has at most `2 ^ r` points other than
`m`. -/
theorem ncard_sameCycle_and_eq_window {m : α} (hm : m ∈ periodicPts f) (p : α → Prop)
    [DecidablePred p] {r : ℕ} (h : minimalPeriod f m ≤ 2 ^ r + 1) :
    {y | f.SameCycle m y ∧ p y}.ncard =
      (if p m then 1 else 0) + window (· + ·) (absorb f (· = m))
        (fun y => if y = m then 0 else if p y then 1 else 0) r (f m) := by
  rw [window_add, ncard_sameCycle_and hm]
  exact (sum_absorb f hm (fun y => if p y then 1 else 0) h).symm

end Count

end Cycle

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
  simpa only [ahead, f.image_eq_preimage_symm, Set.preimage_ofPred_eq, sameCycle_symm_apply_right]
    using isLeast_window_cycle f f hx h

/-- On a cycle with period at most `2 ^ r`, `ahead` is the same for all points. -/
theorem ahead_eq_of_sameCycle {r : ℕ} {x y : α} (hx : x ∈ periodicPts f)
    (h : minimalPeriod f x ≤ 2 ^ r) (hxy : f.SameCycle x y) : ahead f r y = ahead f r x := by
  have hy : y ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1
    (SameCycle.minimalPeriod_eq hxy ▸ minimalPeriod_pos_of_mem_periodicPts hx)
  refine (isLeast_ahead hy (by rwa [← SameCycle.minimalPeriod_eq hxy])).unique ?_
  have hset : {z | f.SameCycle y z} = {z | f.SameCycle x z} :=
    Set.ext fun z => ⟨hxy.trans, hxy.symm.trans⟩
  exact hset ▸ isLeast_ahead hx h

/-- **The test for a short cycle.** The period of a periodic point `x` is at most `2 ^ r`
exactly when `ahead f r x` is its own `ahead`. -/
theorem ahead_ahead_eq_iff {r : ℕ} {x : α} (hx : x ∈ periodicPts f) :
    ahead f r (ahead f r x) = ahead f r x ↔ minimalPeriod f x ≤ 2 ^ r := by
  refine ⟨fun h => ?_, fun h => ahead_eq_of_sameCycle hx h (sameCycle_ahead f r x)⟩
  obtain ⟨k, hk, hk'⟩ := (isLeast_ahead_image f r (ahead f r x)).1
  rw [SameCycle.minimalPeriod_eq (sameCycle_ahead f r x)]
  exact (IsPeriodicPt.minimalPeriod_le k.succ_pos (hk'.trans h)).trans hk

/-- On `Fin N`, `ahead` is doubling on the table of the permutation. -/
theorem val_ahead {N : ℕ} (f : Perm (Fin N)) {g : ℕ → ℕ} (hg : ∀ x, (f x).val = g x) (r : ℕ)
    (x : Fin N) : (ahead f r x).val = window min g g r x :=
  window_map (φ := Fin.val) (ψ := Fin.val) (g := f) (v := f) hg hg Fin.val_min r x

end Cslib.ForMathlib.Equiv.Perm.CycleWindow
