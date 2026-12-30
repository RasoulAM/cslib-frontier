/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.KeyOrder
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Cycles

/-!
# Cleaning lists with two stable sorts

Slots are in edge weight order. The first sort groups equal opposite leaders,
so a predecessor comparison detects redundant entries. The second sort moves
removed entries to the end. Slot order within its initial class is weight order
because both entries of an internal edge are redundant on a kept list.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Equiv Function Algorithms.Cole.Segmented
open Cslib.ForMathlib.Equiv.Perm
open Cslib.ForMathlib.Nat (pairSwap lt_iff_div_two_lt_div_two_of_ne_pairSwap)

variable {m i j : ℕ} {a : Input} {P : Perm (Fin (2 * m))}

namespace Input

/-- Nonzero classes identify the opposite leader of a stored mate. -/
@[expose] def bucket (a : Input) (i : ℕ) : ℕ :=
  if a.pres (pairSwap i) ≠ 0 then a.lead (pairSwap i) + 1 else 0

/-- An earlier slot with the same bucket. All missing mates use bucket zero. -/
@[expose] def repeated (a : Input) (m i : ℕ) : Prop :=
  let p := Segments.before (2 * m) a.R a.group a.bucket i
  p ≠ 0 ∧ a.bucket (p % (2 * m)) = a.bucket i

instance (a : Input) (m i : ℕ) : Decidable (a.repeated m i) := by
  unfold repeated
  infer_instance

/-- The payload for the second sort. Only zero entries can survive. -/
@[expose] def drop (a : Input) (m i : ℕ) : ℕ :=
  if a.pres (pairSwap i) ≠ 0 ∧ a.kept (pairSwap i) ≠ 0 ∧
    (a.lead i = a.lead (pairSwap i) ∨ a.repeated m i) then 1 else 0

/-- Rank read from the second sort. -/
@[expose] def index (a : Input) (m i : ℕ) : ℕ :=
  Segments.ordinal (2 * m) a.R a.group (a.drop m) i

theorem short_of_kept (hk : a.kept i ≠ 0) : a.short i ≠ 0 :=
  (Nat.one_ne_zero.ite_ne_right_iff.1 hk).1

end Input

namespace Ordered

variable (H : Ordered a P)
include H

private theorem light_iff (hi : i < 2 * m) (hs : a.short i ≠ 0) :
    a.light i < a.wt (i / 2) ↔ ∃ j < 2 * m, a.group j = a.group i ∧
      (a.pres (pairSwap j) ≠ 0 ∧ a.lead (pairSwap j) = a.lead (pairSwap i)) ∧ j / 2 < i / 2 := by
  have h := H.least hi hs (a.lightV i)
  rw [H.weights _ (Nat.div_lt_of_lt_mul hi)]
  constructor
  · intro lt
    obtain ⟨j, ⟨hj, hg⟩, he⟩ := h.1
    have hl : a.lightV i j < i / 2 := he.trans_lt lt
    rw [Input.lightV, H.weights _ (Nat.div_lt_of_lt_mul hj), H.top] at hl
    split at hl
    · rename_i good
      exact ⟨j, hj, hg, good, hl⟩
    · omega
  · rintro ⟨j, hj, hg, good, lt⟩
    have lb : a.light i ≤ a.lightV i j := h.2 ⟨j, ⟨hj, hg⟩, rfl⟩
    rw [Input.lightV, ite_eq_left good, H.weights _ (Nat.div_lt_of_lt_mul hj)] at lb
    exact lb.trans_lt lt

private theorem repeated_iff (hi : i < 2 * m) (hs : a.short i ≠ 0)
    (hp : a.pres (pairSwap i) ≠ 0) (different : a.lead i ≠ a.lead (pairSwap i)) :
    a.repeated m i ↔ a.light i < a.wt (i / 2) := by
  rw [Input.repeated, H.light_iff hi hs]
  refine (Segments.duplicate hi).trans ?_
  refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun hg => ?_
  have ne : j ≠ pairSwap i := fun eq =>
    different ((H.window_eq hi hj hg a.ptr).symm.trans (congrArg a.lead eq))
  rw [lt_iff_div_two_lt_div_two_of_ne_pairSwap ne]
  have hb : a.bucket j = a.bucket i ↔
      a.pres (pairSwap j) ≠ 0 ∧ a.lead (pairSwap j) = a.lead (pairSwap i) := by
    by_cases hjp : a.pres (pairSwap j) ≠ 0 <;> simp [Input.bucket, hjp, hp]
  rw [hb]

/-- On short lists the predecessor test gives exactly the old window test. -/
theorem drop_eq (hi : i < 2 * m) (hs : a.short i ≠ 0) : a.drop m i = a.red i := by
  rw [Input.drop, Input.red]
  apply if_congr _ rfl rfl
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  by_cases eq : a.lead i = a.lead (pairSwap i)
  · simp [eq]
  exact or_congr_right (H.repeated_iff hi hs hp eq)

/-- A retained entry cannot have its mate in the same stored, kept cycle. -/
theorem no_mate (hi : i < 2 * m) (hp : a.pres i ≠ 0) (hk : a.kept i ≠ 0)
    (hd : a.drop m i = 0) : a.group (pairSwap i) ≠ a.group i := by
  intro hg
  have hj := Cslib.ForMathlib.Nat.pairSwap_lt_two_mul hi
  have hm := (H.pres_of_group hi hj hg).1 hp
  have hn := H.kept_of_group hi hj hg hk
  have eq : a.lead (pairSwap i) = a.lead i := H.window_eq hi hj hg a.ptr
  exact (Nat.one_ne_zero.ite_ne_right_iff.2 ⟨hm, hn, Or.inl eq.symm⟩ : a.drop m i ≠ 0) hd

/-- The second sort gives the rank among all cleaned entries. -/
theorem index_eq (hi : i < 2 * m) (hp : a.pres i ≠ 0) (hk : a.kept i ≠ 0)
    (hd : a.drop m i = 0) : a.index m i = a.rank i := by
  have hs := Input.short_of_kept hk
  let d : Fin (2 * m) := ⟨i, hi⟩
  have per := (Input.short_iff H.ptr d).1 hs
  have count := Input.rank_eq_ncard H.ptr (per.trans (Nat.le_succ _))
  rw [Input.index, Segments.ordinal_zero hi hd, count]
  refine congrArg Set.ncard (Set.ext fun j => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← H.group_iff hs]
  refine and_congr_right fun hg => ?_
  have ne : j.val ≠ pairSwap i := fun e => H.no_mate hi hp hk hd (e ▸ hg)
  rw [H.drop_eq j.isLt (H.short_of_group hi j.isLt hg hs),
    lt_iff_div_two_lt_div_two_of_ne_pairSwap ne,
    H.weights _ (Nat.div_lt_of_lt_mul j.isLt), H.weights _ (Nat.div_lt_of_lt_mul hi)]

end Ordered

end Cslib.PRAM.ComponentLabeling.ListPhase
