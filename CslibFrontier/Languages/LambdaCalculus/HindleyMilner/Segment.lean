/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LiveIndex

/-!
# Local ranks from one scan of the solver vertices

Vertices of a consecutive run of input rows occupy two intervals. The
two typing ports are in the first interval and the helpers in the second.
A single global prefix sum suffices to recover the number of retained
vertices, and the local rank of every retained vertex, for each such run.

## Main results

* `Segment.count_eq` extracts the local count before any position.
* `Segment.rank_eq` recovers the address of an original vertex in a
  compact signature whose reachable vertices lie in this segment.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.StableIndex

/-- Two ordered, disjoint intervals of a common table. Endpoints are exclusive. -/
structure Segment (n : ℕ) where
  /-- Beginning of the first interval. -/
  lo : ℕ
  /-- End of the first interval. -/
  mid : ℕ
  /-- Beginning of the second interval. -/
  aux : ℕ
  /-- End of the second interval. -/
  hi : ℕ
  /-- The first length is nonnegative. -/
  first : lo ≤ mid
  /-- The intervals do not overlap. -/
  apart : mid ≤ aux
  /-- The second length is nonnegative. -/
  second : aux ≤ hi
  /-- Both intervals lie in the scanned table. -/
  fits : hi ≤ n

namespace Segment

variable {n : ℕ} (q : Segment n)

/-- Membership in one of the two intervals. -/
@[expose] def Contains (i : Fin n) : Prop :=
  (q.lo ≤ i.val ∧ i.val < q.mid) ∨ (q.aux ≤ i.val ∧ i.val < q.hi)

/-- Prefix count within the segment. Combine the contributions of the two
intervals by differencing the global counts, with truncated subtraction. -/
@[expose] def withinCount (c : ℕ → ℕ) (k : ℕ) :=
  (c (min k q.mid) - c q.lo) + (c (min k q.hi) - c q.aux)

variable {global localMask : Fin n → Bool}

/-- The same mask within the two intervals and zero everywhere else. -/
@[expose] def Restricts (global localMask : Fin n → Bool) :=
  ∀ i, localMask i = true ↔ global i = true ∧ q.Contains i

private theorem change (mask : Fin n → Bool) (i : Fin n) {l h : ℕ} :
    count mask (min (i.val + 1) h) - count mask l =
      (count mask (min i.val h) - count mask l) +
        if l ≤ i.val ∧ i.val < h then (mask i).toNat else 0 := by
  by_cases before : i.val < l
  · have a := count_mono mask (show min (i.val + 1) h ≤ l by omega)
    have b := count_mono mask (show min i.val h ≤ l by omega)
    split <;> omega
  by_cases after : h ≤ i.val
  · rw [min_eq_right (by omega), min_eq_right after, ite_eq_right (by omega), Nat.add_zero]
  rw [min_eq_left (by omega), min_eq_left (by omega), count_next, ite_eq_left (by omega)]
  have := count_mono mask (show l ≤ i.val by omega)
  omega

theorem count_eq (h : q.Restricts global localMask) (k : ℕ) :
    q.withinCount (count global) k = count localMask k := by
  induction k with
  | zero => simp [withinCount, count]
  | succ k ih =>
    have sep := q.apart
    by_cases lt : k < n
    case neg =>
      have hi := q.fits.trans (Nat.le_of_not_gt lt)
      have mid := sep.trans (q.second.trans hi)
      rw [← (count_eq_iff localMask (Nat.le_succ k)).mpr (by intros; omega), ← ih]
      simp only [withinCount, min_eq_right mid, min_eq_right hi,
        min_eq_right (mid.trans (Nat.le_succ k)), min_eq_right (hi.trans (Nat.le_succ k))]
    let i : Fin n := ⟨k, lt⟩
    unfold withinCount at ih ⊢
    rw [change global i (l := q.lo), change global i (l := q.aux),
      count_next localMask i, ← ih]
    have truth := h i
    rw [Contains] at truth
    cases a : global i <;> cases b : localMask i <;>
      simp only [a, b, show i.val = k from rfl, Bool.toNat_true, Bool.toNat_false,
        Bool.false_eq_true, true_and, false_and, false_iff, true_iff] at truth ⊢ <;>
      split_ifs <;> omega

variable {s : Signature} (seg : Segment s.size) {mask : Fin s.size → Bool}

theorem rank_eq (ok : seg.Restricts mask s.mask.get) (i : Fin s.trim.size) :
    seg.withinCount (count mask) ((s.origin i).val + 1) = i.val + 1 := by
  rw [seg.count_eq ok _, count_next, s.count_origin,
    (s.mask_iff _).mpr ((s.reachable_iff _).mpr ⟨i, rfl⟩), Bool.toNat_true]

theorem size_eq (ok : seg.Restricts mask s.mask.get) :
    seg.withinCount (count mask) s.size = s.trim.size := by
  rw [seg.count_eq ok _, s.count_size]

/-- Global position of a local entry. Skip the gap between the two intervals. -/
@[expose] def position (c : ℕ → ℕ) (j : ℕ) :=
  let firstSize := c q.mid - c q.lo
  if j < firstSize then c q.lo + j else c q.aux + (j - firstSize)

/-- Inclusive global rank to local zero-based address, for selected entries. -/
@[expose] def redirect (c : ℕ → ℕ) (rank : ℕ) :=
  (if rank ≤ c q.mid then rank - c q.lo
   else (c q.mid - c q.lo) + (rank - c q.aux)) - 1

private theorem formulas (i : Fin n) (inside : q.Contains i) (live : global i) :
    let c := count global
    let j := q.withinCount c (i.val + 1) - 1
    q.position c j = c i.val ∧ q.redirect c (c (i.val + 1)) = j := by
  have sep := q.apart
  have both := q.second
  have start := q.first
  have before := count_mono global sep
  have lo := count_mono global start
  have grew := count_next global i
  rw [live, Bool.toNat_true] at grew
  dsimp only [withinCount, position, redirect]
  rcases inside with ⟨a, b⟩ | ⟨a, b⟩
  · have left := count_mono global a
    have mid := count_mono global (show i.val + 1 ≤ q.mid from b)
    rw [min_eq_left b, min_eq_left (by omega)]
    split_ifs <;> omega
  · have right := count_mono global a
    rw [min_eq_right (by omega), min_eq_left b]
    split_ifs <;> omega

theorem contains_origin (ok : seg.Restricts mask s.mask.get) (i : Fin s.trim.size) :
    mask (s.origin i) = true ∧ seg.Contains (s.origin i) :=
  (ok _).mp ((s.mask_iff _).mpr ((s.reachable_iff _).mpr ⟨i, rfl⟩))

theorem position_eq (ok : seg.Restricts mask s.mask.get) (i : Fin s.trim.size) :
    seg.position (count mask) i.val = count mask (s.origin i).val := by
  obtain ⟨keep, inside⟩ := seg.contains_origin ok i
  have eq := (seg.formulas _ inside keep).1
  rwa [seg.rank_eq ok, Nat.add_sub_cancel] at eq

theorem redirect_eq (ok : seg.Restricts mask s.mask.get) (i : Fin s.trim.size) :
    seg.redirect (count mask) (count mask ((s.origin i).val + 1)) = i.val := by
  obtain ⟨keep, inside⟩ := seg.contains_origin ok i
  have eq := (seg.formulas _ inside keep).2
  rwa [seg.rank_eq ok, Nat.add_sub_cancel] at eq

end Segment

end Cslib.LambdaCalculus.HindleyMilner
