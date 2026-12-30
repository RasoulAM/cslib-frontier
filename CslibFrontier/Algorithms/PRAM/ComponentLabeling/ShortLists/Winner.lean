/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Retention

/-!
# Selecting a single list entry

At capacity one the only observation of a list is its winning slot, if any.
An internal edge cannot win. Of the remaining slots, the first cannot be
a duplicate. Interleave slot numbers and old thresholds so a single minimum
also handles the strict cutoff. This avoids both sorts at reporting leaves.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Equiv Algorithms.Cole.Segmented FunctionalGraph.Doubling
open Cslib.ForMathlib.Nat (pairSwap pairSwap_pairSwap lt_iff_div_two_lt_div_two_of_ne_pairSwap)

variable {m i j : ℕ} {a : Input} {P : Perm (Fin (2 * m))}

namespace Input

/-- A slot whose stored mate belongs to the same kept list. -/
@[expose] def internal (a : Input) (i : ℕ) : Prop :=
  a.pres (pairSwap i) ≠ 0 ∧ a.kept (pairSwap i) ≠ 0 ∧ a.lead i = a.lead (pairSwap i)

instance (a : Input) (i : ℕ) : Decidable (a.internal i) := by
  unfold internal
  infer_instance

/-- Threshold `t` precedes both slots of rank `t`. The sentinel dominates every slot. -/
@[expose] def payload (a : Input) (m i : ℕ) : ℕ :=
  min (if a.internal i then 4 * m else 2 * i + 1) (min (a.thr i) m * 4)

/-- Least available slot or threshold in the window. -/
@[expose] def score (a : Input) (m : ℕ) : ℕ → ℕ :=
  window min a.ptr (a.payload m) a.R

/-- Only the slot attaining an odd minimum can be retained. -/
@[expose] def winner (a : Input) (m i : ℕ) : ℕ :=
  if a.pres i ≠ 0 ∧ a.kept i ≠ 0 ∧ a.score m i = 2 * i + 1 then 1 else 0

private theorem external_of_drop (hd : a.drop m i = 0) : ¬a.internal i :=
  fun ⟨hp, hk, he⟩ => (Nat.one_ne_zero.ite_ne_right_iff.2
    ⟨hp, hk, Or.inl he⟩ : a.drop m i ≠ 0) hd

private theorem first_iff (hi : i < 2 * m) (hd : a.drop m i = 0) :
    a.index m i < 1 ↔ ∀ j < 2 * m, a.group j = a.group i → a.drop m j = 0 → i ≤ j := by
  rw [index, Segments.ordinal_zero hi hd, Nat.lt_one_iff, Set.ncard_eq_zero,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h j hj hg hdj => le_of_not_gt fun lt => h ⟨j, hj⟩ ⟨hg, hdj, lt⟩,
    fun h j ⟨hg, hdj, lt⟩ => lt.not_ge (h j j.isLt hg hdj)⟩

end Input

namespace Ordered

variable (H : Ordered a P)
include H

private theorem clean_min (hi : i < 2 * m) (he : ¬a.internal i)
    (lb : ∀ j < 2 * m, a.group j = a.group i → 2 * i + 1 ≤ a.payload m j) :
    a.drop m i = 0 := by
  by_contra hd
  obtain ⟨hp, hk, h⟩ := Nat.one_ne_zero.ite_ne_right_iff.1 hd
  have ne : a.lead i ≠ a.lead (pairSwap i) := fun eq => he ⟨hp, hk, eq⟩
  obtain ⟨j, hj, hg, hb, lt⟩ := (Segments.duplicate hi).1 (h.resolve_left ne)
  have ext : ¬a.internal j := by
    rintro ⟨hpj, _, eq⟩
    simp only [Input.bucket, ite_eq_left hp, ite_eq_left hpj, Nat.add_right_cancel_iff] at hb
    exact ne ((H.window_eq hi hj hg a.ptr).symm.trans (eq.trans hb))
  have le := (lb j hj hg).trans (min_le_left ..)
  rw [ite_eq_right ext] at le
  omega

private theorem keep_of_score (hi : i < 2 * m) (hp : a.pres i ≠ 0) (hk : a.kept i ≠ 0)
    (hc : a.cap = 1) (he : a.score m i = 2 * i + 1) :
    a.drop m i = 0 ∧ a.index m i < 1 ∧ i / 2 < a.boundary m i := by
  have hs := Input.short_of_kept hk
  have hl := H.least hi hs (a.payload m)
  rw [← Input.score, he] at hl
  obtain ⟨k, ⟨_, _⟩, eq⟩ := hl.1
  have ext : ¬a.internal i := by
    rw [Input.payload] at eq
    split at eq
    · omega
    · rename_i hn
      rwa [show i = k by omega]
  have lb := fun j hj hg => hl.2 ⟨j, ⟨hj, hg⟩, rfl⟩
  have hd := H.clean_min hi ext lb
  have first : ∀ j < 2 * m, a.group j = a.group i → a.drop m j = 0 → i ≤ j := by
    intro j hj hg hdj
    have le := (lb j hj hg).trans (min_le_left ..)
    rw [ite_eq_right (Input.external_of_drop hdj)] at le
    omega
  have hr := (Input.first_iff hi hd).2 first
  refine ⟨hd, hr, ?_⟩
  obtain ⟨j, ⟨hj, hg⟩, eq⟩ := (H.least hi hs (fun j => min (a.thr j) (a.rejected m j))).1
  rw [Input.boundary, ← eq]
  dsimp only [Input.rejected]
  have le := (lb j hj hg).trans (min_le_right ..)
  split
  · rename_i h
    have ne : i ≠ pairSwap j := fun e =>
      H.no_mate hi hp hk hd (by rwa [show pairSwap i = j by rw [e, pairSwap_pairSwap]])
    have lt := (lt_iff_div_two_lt_div_two_of_ne_pairSwap ne).mp
      (lt_of_le_of_ne (first j hj hg h.1) (fun e => by subst j; omega))
    omega
  · omega

private theorem score_of_keep (hi : i < 2 * m) (hk : a.kept i ≠ 0)
    (hd : a.drop m i = 0) (hr : a.index m i < 1) (ht : i / 2 < a.boundary m i) :
    a.score m i = 2 * i + 1 := by
  have hs := Input.short_of_kept hk
  have hl := H.least hi hs (a.payload m)
  apply le_antisymm
  · have le := (hl.2 ⟨i, ⟨hi, rfl⟩, rfl⟩).trans (min_le_left ..)
    rwa [ite_eq_right (Input.external_of_drop hd)] at le
  obtain ⟨j, ⟨hj, hg⟩, eq⟩ := hl.1
  have le : a.boundary m i ≤ min (a.thr j) (a.rejected m j) :=
    (H.least hi hs (fun k => min (a.thr k) (a.rejected m k))).2 ⟨j, ⟨hj, hg⟩, rfl⟩
  rw [Input.score, ← eq, Input.payload]
  split
  · omega
  · rename_i ext
    by_cases lt : j < i
    · have hdj := H.clean_min hj ext (fun k h k' => by
        have l := hl.2 ⟨k, ⟨h, k'.trans hg⟩, rfl⟩
        rw [← eq, Input.payload, ite_eq_right ext] at l
        omega)
      exact (lt.not_ge ((Input.first_iff hi hd).1 hr j hj hg hdj)).elim
    · omega

/-- At capacity one the minimum test computes the full phase's presence column. -/
theorem winner_eq (hi : i < 2 * m) (hc : a.cap = 1) : a.winner m i = a.pres' i := by
  rw [← H.keep_eq hi, Input.keep, Input.winner, hc]
  apply if_congr _ rfl rfl
  refine and_congr_right fun hp => and_congr_right fun hk => ?_
  exact ⟨H.keep_of_score hi hp hk hc, fun ⟨hd, hr, ht⟩ => H.score_of_keep hi hk hd hr ht⟩

end Ordered

-- Slots 0 and 2 form a full two-entry list. The cap keeps only slot 0.
-- At slot 1 the old threshold ties its only edge, so that entry loses.
example :
    let P := Equiv.swap (0 : Fin 4) 2
    let a : Input := ⟨1, 1, 2, (· % 2), fun _ => 1,
      fun i => if h : i < 4 then P ⟨i, h⟩ else 0,
      fun i => if i = 1 then 0 else 2, fun _ => 0⟩
    Ordered (m := 2) a P ∧ a.winner 2 0 = 1 ∧ a.winner 2 2 = 0 ∧ a.winner 2 1 = 0 := by
  refine ⟨⟨fun _ he => Nat.mod_eq_of_lt he, rfl, ?_, fun _ => Iff.rfl⟩, ?_⟩
  · intro d
    simp [Input.ptr, Input.full, d.isLt]
  · exact ⟨rfl, rfl, rfl⟩

end Cslib.PRAM.ComponentLabeling.ListPhase
