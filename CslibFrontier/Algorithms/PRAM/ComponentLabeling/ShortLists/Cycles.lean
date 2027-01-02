/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Positions
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.PhaseTables
import CslibFrontier.Foundations.GroupTheory.Perm.CycleWindow
import CslibFrontier.Foundations.GroupTheory.Perm.CyclePeriod
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-!
# Short cycles as sort segments

Use the leader of each short merged list as a segment name. Every slot of
a long list is treated as a singleton, since the phase will discard it.
Thus even the discarded lists meet the height bound used by the sorter.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Equiv Equiv.Perm Function Algorithms.Cole.Segmented
open Cslib.ForMathlib.Equiv.Perm
open FunctionalGraph.Doubling

variable {m i j : ℕ} {a : Input} {P : Perm (Fin (2 * m))}

/-- Slots in increasing order of edge weight. -/
structure Ordered (a : Input) (P : Perm (Fin (2 * m))) : Prop where
  /-- Each edge in the array has its zero-based rank as weight. -/
  weights : ∀ e < m, a.wt e = e
  /-- Sentinel just beyond the edge ranks. -/
  top : a.top = m
  /-- The permutation obtained by exchanging the two pointers of each full edge. -/
  ptr : ∀ d, (P d).val = a.ptr d
  /-- Storage is constant on a cycle. -/
  stored : ∀ d, a.pres (P d) ≠ 0 ↔ a.pres d ≠ 0

/-- A common name on a short list, and singleton names on longer lists. -/
@[expose] def Input.group (a : Input) (i : ℕ) : ℕ :=
  if a.short i ≠ 0 then a.lead i else i

namespace Ordered

variable (H : Ordered a P)
include H

theorem ptr_lt (hi : i < 2 * m) : a.ptr i < 2 * m :=
  (H.ptr ⟨i, hi⟩).symm.trans_lt (Fin.isLt _)

private theorem ptr_inj : Set.InjOn a.ptr (Set.Iio (2 * m)) := by
  intro i hi j hj e
  have eq : P ⟨i, hi⟩ = P ⟨j, hj⟩ := Fin.ext (by rw [H.ptr, H.ptr]; exact e)
  exact congrArg Fin.val (P.injective eq)

theorem lead_lt (hi : i < 2 * m) : a.lead i < 2 * m :=
  (CycleWindow.val_ahead P H.ptr a.R ⟨i, hi⟩).symm.trans_lt (Fin.isLt _)

private theorem group_cycle (d : Fin (2 * m)) :
    ∃ e : Fin (2 * m), P.SameCycle d e ∧ e.val = a.group d := by
  rw [Input.group]
  split
  · exact ⟨_, CycleWindow.sameCycle_ahead P a.R d, CycleWindow.val_ahead P H.ptr a.R d⟩
  · exact ⟨d, SameCycle.refl .., rfl⟩

private theorem cycle_of_group {x y : Fin (2 * m)} (eq : a.group y = a.group x) :
    P.SameCycle x y := by
  obtain ⟨u, hu, eu⟩ := H.group_cycle x
  obtain ⟨v, hv, ev⟩ := H.group_cycle y
  obtain rfl : u = v := Fin.ext (eu.trans (eq.symm.trans ev.symm))
  exact hu.trans hv.symm

theorem group_iff {x y : Fin (2 * m)} (short : a.short x ≠ 0) :
    a.group y = a.group x ↔ P.SameCycle x y := by
  refine ⟨H.cycle_of_group, fun hc => ?_⟩
  have le := (Input.short_iff H.ptr x).1 short
  have hy := (Input.short_iff H.ptr y).2 ((SameCycle.minimalPeriod_eq hc).ge.trans le)
  rw [Input.group, Input.group, ite_eq_left hy, ite_eq_left short,
    Input.lead_eq_of_sameCycle H.ptr le hc]

theorem segments : Segments (2 * m) a.R a.ptr a.group := by
  refine ⟨fun _ => H.ptr_lt, H.ptr_inj, ?_, ?_⟩
  · intro i hi ne
    have short : a.short i ≠ 0 := fun hz => ne (by simp [Input.group, hz])
    let x : Fin (2 * m) := ⟨i, hi⟩
    have hc : P.SameCycle x (P x) := sameCycle_apply_right.2 (SameCycle.refl ..)
    have eq := (H.group_iff (x := x) short).2 hc
    rw [H.ptr] at eq
    exact eq
  · intro i hi
    let x : Fin (2 * m) := ⟨i, hi⟩
    by_cases short : a.short i ≠ 0
    · obtain ⟨k, hk, hit⟩ := SameCycle.exists_iterate_lt_minimalPeriod
        (CycleWindow.sameCycle_ahead P a.R x) (P.injective.mem_periodicPts x)
      have he : Function.Semiconj Fin.val P a.ptr := H.ptr
      refine ⟨k, hk.trans_le ((Input.short_iff H.ptr x).1 short), ?_⟩
      rw [Input.group, ite_eq_left short]
      exact ((he.iterate_right k).eq x).symm.trans
        ((congrArg Fin.val hit).trans (CycleWindow.val_ahead P H.ptr a.R x))
    · exact ⟨0, Nat.two_pow_pos _, (ite_eq_right short).symm⟩

theorem pres_of_group (hi : i < 2 * m) (hj : j < 2 * m) (eq : a.group j = a.group i) :
    a.pres i ≠ 0 ↔ a.pres j ≠ 0 :=
  SameCycle.iff_of_forall_apply_iff (p := fun d : Fin (2 * m) => a.pres d ≠ 0) H.stored
    (H.cycle_of_group (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) eq)

theorem short_of_group (hi : i < 2 * m) (hj : j < 2 * m) (eq : a.group j = a.group i)
    (short : a.short i ≠ 0) : a.short j ≠ 0 := by
  have hc := H.cycle_of_group (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) eq
  exact (Input.short_iff H.ptr ⟨j, hj⟩).2
    ((SameCycle.minimalPeriod_eq hc).ge.trans ((Input.short_iff H.ptr ⟨i, hi⟩).1 short))

/-- Minimum doubling on a short list takes the minimum over its sort segment. -/
theorem least (hi : i < 2 * m) (short : a.short i ≠ 0) (v : ℕ → ℕ) :
    IsLeast (v '' {j | j < 2 * m ∧ a.group j = a.group i}) (window min a.ptr v a.R i) := by
  let x : Fin (2 * m) := ⟨i, hi⟩
  have hmin := Input.isLeast_fold H.ptr v ((Input.short_iff H.ptr x).1 short)
  obtain ⟨⟨y, hy, e⟩, lb⟩ := hmin
  refine ⟨⟨y, ⟨y.isLt, (H.group_iff (x := x) short).2 hy⟩, e⟩, ?_⟩
  rintro _ ⟨j, ⟨hj, hg⟩, rfl⟩
  exact lb ⟨⟨j, hj⟩, (H.group_iff (x := x) short).1 hg, rfl⟩

theorem window_eq (hi : i < 2 * m) (hj : j < 2 * m)
    (eq : a.group j = a.group i) (v : ℕ → ℕ) :
    window min a.ptr v a.R j = window min a.ptr v a.R i := by
  by_cases short : a.short i ≠ 0
  · have hj' := H.least hj (H.short_of_group hi hj eq short) v
    rw [eq] at hj'
    exact hj'.unique (H.least hi short v)
  have long := mt (H.short_of_group hj hi eq.symm) short
  rw [Input.group, Input.group, ite_eq_right long, ite_eq_right short] at eq
  rw [eq]

theorem kept_of_group (hi : i < 2 * m) (hj : j < 2 * m)
    (eq : a.group j = a.group i) (kept : a.kept i ≠ 0) : a.kept j ≠ 0 := by
  obtain ⟨short, hw⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 kept
  have he : a.whole j = a.whole i := H.window_eq hi hj eq _
  exact Nat.one_ne_zero.ite_ne_right_iff.2 ⟨H.short_of_group hi hj eq short, he ▸ hw⟩

end Ordered

end Cslib.PRAM.ComponentLabeling.ListPhase
