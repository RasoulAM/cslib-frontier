/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Cleaning

/-!
# The retained prefix of a cleaned list

Fold the old thresholds and the weights cut off by the cap together. An
entry below this minimum which passes the other local tests already
witnesses that the list survives. The phase thus needs no separate pass
computing the minimum weight of a cleaned list.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Equiv Algorithms.Cole.Segmented FunctionalGraph.Doubling
open Cslib.ForMathlib.Equiv.Perm.CycleOrder (succOfMinima)

variable {m i j : ℕ} {a : Input} {P : Perm (Fin (2 * m))}

namespace Input

/-- Only cleaned slots at or beyond the cap contribute a new threshold. -/
@[expose] def rejected (a : Input) (m i : ℕ) : ℕ :=
  if a.drop m i = 0 ∧ a.cap ≤ a.index m i then i / 2 else m

/-- Combine the old and new threshold computations in one minimum fold. -/
@[expose] def boundary (a : Input) (m : ℕ) : ℕ → ℕ :=
  window min a.ptr (fun i => min (a.thr i) (a.rejected m i)) a.R

/-- Local acceptance after the only two sorts. -/
@[expose] def keep (a : Input) (m i : ℕ) : ℕ :=
  if a.pres i ≠ 0 ∧ a.kept i ≠ 0 ∧ a.drop m i = 0 ∧ a.index m i < a.cap ∧
    i / 2 < a.boundary m i then 1 else 0

/-- First slot in this sorted list. -/
@[expose] def first (a : Input) (m i : ℕ) : ℕ :=
  Segments.head (2 * m) a.R a.group (a.drop m) i % (2 * m)

/-- Cyclic successor read from the second sort. -/
@[expose] def successor (a : Input) (m : ℕ) : ℕ → ℕ :=
  succOfMinima (2 * m) (fun i => a.keep m i ≠ 0)
    (Segments.higher (2 * m) a.R a.group (a.drop m) (fun j => a.keep m j ≠ 0)) (a.first m)

/-- Unstored slots need no threshold. -/
@[expose] def limit (a : Input) (m i : ℕ) : ℕ :=
  if a.keep m i ≠ 0 then a.boundary m i else 0

end Input

private theorem window_min (f v u : ℕ → ℕ) (k i : ℕ) :
    window min f (fun j => min (v j) (u j)) k i =
      min (window min f v k i) (window min f u k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [window, ih]
    ac_rfl

namespace Ordered

variable (H : Ordered a P)
include H

private theorem rejected_eq (hi : i < 2 * m) (hp : a.pres i ≠ 0) (hk : a.kept i ≠ 0) :
    a.rejected m i =
      if a.red i = 0 ∧ a.trunc i = 0 then a.wt (i / 2) else a.top := by
  rw [Input.rejected, H.weights _ (Nat.div_lt_of_lt_mul hi), H.top]
  apply if_congr _ rfl rfl
  have eq := H.drop_eq hi (Input.short_of_kept hk)
  rw [← eq]
  refine and_congr_right ?_
  intro hd
  rw [H.index_eq hi hp hk hd, Input.trunc, ← eq, hd]
  simp

private theorem boundary_eq (hi : i < 2 * m) (hp : a.pres i ≠ 0) (hk : a.kept i ≠ 0) :
    a.boundary m i = a.nthr i := by
  rw [Input.boundary, window_min, Input.nthr]
  refine congrArg (min (a.mthr i)) ?_
  have hs := Input.short_of_kept hk
  have hc : a.cut i = window min a.ptr
      (fun j => if a.red j = 0 ∧ a.trunc j = 0 then a.wt (j / 2) else a.top) a.R i := rfl
  rw [hc]
  apply (H.least hi hs (a.rejected m)).unique
  have e := Set.image_congr (s := {j | j < 2 * m ∧ a.group j = a.group i})
    (f := a.rejected m)
    (g := fun j => if a.red j = 0 ∧ a.trunc j = 0 then a.wt (j / 2) else a.top)
    (fun j hj => H.rejected_eq hj.1 ((H.pres_of_group hi hj.1 hj.2).1 hp)
      (H.kept_of_group hi hj.1 hj.2 hk))
  rw [e]
  exact H.least hi hs _

private theorem survives (hi : i < 2 * m) (hk : a.kept i ≠ 0)
    (hd : a.drop m i = 0) (lt : i / 2 < a.nthr i) : a.surv i ≠ 0 := by
  have hs := Input.short_of_kept hk
  have hr := (H.drop_eq hi hs).symm.trans hd
  have lb : a.least i ≤ (if a.red i = 0 then a.wt (i / 2) else a.top) :=
    (H.least hi hs (fun j => if a.red j = 0 then a.wt (j / 2) else a.top)).2
      ⟨i, ⟨hi, rfl⟩, rfl⟩
  rw [ite_eq_left hr, H.weights _ (Nat.div_lt_of_lt_mul hi)] at lb
  exact Nat.one_ne_zero.ite_ne_right_iff.2 ⟨hk, by rw [H.top]; omega,
    (lb.trans_lt lt).trans_le (min_le_left ..)⟩

/-- Exact membership, including discarded cycles. -/
theorem keep_eq (hi : i < 2 * m) : a.keep m i = a.pres' i := by
  rw [Input.keep, Input.pres']
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨hp, hk, hd, hr, lt⟩
    rw [H.boundary_eq hi hp hk] at lt
    have trunc : a.trunc i ≠ 0 := Nat.one_ne_zero.ite_ne_right_iff.2
      ⟨(H.drop_eq hi (Input.short_of_kept hk)).symm.trans hd,
        (H.index_eq hi hp hk hd).symm.trans_lt hr⟩
    exact ⟨hp, H.survives hi hk hd lt, trunc, by rwa [H.weights _ (Nat.div_lt_of_lt_mul hi)]⟩
  · rintro ⟨hp, hs, ht, lt⟩
    have hk := (Nat.one_ne_zero.ite_ne_right_iff.1 hs).1
    obtain ⟨hd, hr⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 ht
    have he := (H.drop_eq hi (Input.short_of_kept hk)).trans hd
    rw [H.weights _ (Nat.div_lt_of_lt_mul hi)] at lt
    rw [H.boundary_eq hi hp hk, H.index_eq hi hp hk he]
    exact ⟨hp, hk, he, hr, lt⟩

theorem limit_eq (hi : i < 2 * m) :
    a.limit m i = if a.pres' i ≠ 0 then a.nthr i else 0 := by
  rw [Input.limit, ← H.keep_eq hi]
  split
  · rename_i h
    obtain ⟨hp, hk, _⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 h
    exact H.boundary_eq hi hp hk
  · rfl

/-- Every surviving list is a prefix of the zero class in the second sort. -/
private theorem retained :
    Segments.Prefix (2 * m) a.group (a.drop m) (fun i => a.keep m i ≠ 0) := by
  intro i hi h
  obtain ⟨hp, hk, hd, hr, lt⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 h
  refine ⟨hd, fun j hj hg hdj hji => ?_⟩
  have le : a.index m j ≤ a.index m i :=
    Segments.ordinal_mono hg (hdj.trans hd.symm) hji.le
  have he : a.boundary m j = a.boundary m i :=
    H.window_eq hi hj hg _
  exact Nat.one_ne_zero.ite_ne_right_iff.2
    ⟨(H.pres_of_group hi hj hg).1 hp, H.kept_of_group hi hj hg hk, hdj,
      le.trans_lt hr, by rw [he]; omega⟩

private theorem first_eq (hi : i < 2 * m) (hp : a.keep m i ≠ 0) :
    a.first m i = a.wrap m i := by
  have hk := (Nat.one_ne_zero.ite_ne_right_iff.1 hp).2.1
  apply (H.retained.head_least (R := a.R) hi hp).unique
  have eq := Set.image_congr (s := {j | j < 2 * m ∧ a.group j = a.group i})
    (f := fun j => if a.keep m j ≠ 0 then j else 2 * m)
    (g := fun j => if a.pres' j ≠ 0 then j else 2 * m)
    (fun j hj => by rw [H.keep_eq hj.1])
  rw [eq]
  exact H.least hi (Input.short_of_kept hk) _

private theorem higher_eq (hi : i < 2 * m) (hp : a.keep m i ≠ 0) :
    Segments.higher (2 * m) a.R a.group (a.drop m) (fun j => a.keep m j ≠ 0) i = a.up m i := by
  have hk := (Nat.one_ne_zero.ite_ne_right_iff.1 hp).2.1
  apply (H.retained.higher_least (R := a.R) hi hp).unique
  have eq := Set.image_congr (s := {j | j < 2 * m ∧ a.group j = a.group i})
    (f := fun j => if i < j ∧ a.keep m j ≠ 0 then j else 2 * m)
    (g := fun j => if i < j ∧ a.pres' j ≠ 0 then j else 2 * m)
    (fun j hj => by rw [H.keep_eq hj.1])
  rw [eq]
  exact H.least hi (Input.short_of_kept hk) _

/-- The next link or the sorted head gives the exact cyclic successor,
including the identity on unstored slots. -/
theorem successor_eq (hi : i < 2 * m) : a.successor m i = a.succ' m i := by
  simp only [Input.successor, Input.succ', succOfMinima, ← H.keep_eq hi]
  split
  · rename_i hp
    rw [H.higher_eq hi hp, H.first_eq hi hp]
  · rfl

/-- A retained entry belongs to a short stored list. Every threshold used
by that list's minimum comes from the same stored segment. -/
theorem outputs_of_thresholds {f : ℕ → ℕ}
    (thr : ∀ i < 2 * m, a.pres i ≠ 0 → f i = a.thr i) (hi : i < 2 * m) :
    let b := {a with thr := f}
    b.keep m i = a.pres' i ∧ b.successor m i = a.succ' m i ∧
      b.limit m i = if a.pres' i ≠ 0 then a.nthr i else 0 := by
  intro b
  have bound {j : ℕ} (hj : j < 2 * m) (hp : a.pres j ≠ 0) (hk : a.kept j ≠ 0) :
      b.boundary m j = a.boundary m j := by
    have hs := Input.short_of_kept hk
    refine (H.least hj hs (fun t => min (f t) (a.rejected m t))).unique ?_
    rw [Set.image_congr (g := fun t => min (a.thr t) (a.rejected m t)) ?_]
    · exact H.least hj hs _
    · intro t ht
      rw [thr t ht.1 ((H.pres_of_group hj ht.1 ht.2).mp hp)]
  have same {j : ℕ} (hj : j < 2 * m) : b.keep m j = a.keep m j := by
    rw [Input.keep, Input.keep]
    refine if_congr (and_congr_right fun hp => and_congr_right fun hk => ?_) rfl rfl
    rw [bound hj hp hk]
    rfl
  rw [← H.limit_eq hi, ← H.keep_eq hi, ← H.successor_eq hi]
  refine ⟨same hi, ?_, ?_⟩
  · simp only [Input.successor, succOfMinima, Segments.higher, same hi,
      same (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))]
    rfl
  · simp only [Input.limit, same hi]
    split
    · rename_i he
      obtain ⟨hp, hk, _⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 he
      exact bound hi hp hk
    · rfl

end Ordered

end Cslib.PRAM.ComponentLabeling.ListPhase
