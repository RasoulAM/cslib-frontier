/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Links

/-!
# Sampling a linked sorted set

Cole's samples take every `d`-th key counting from the right. The remaining count at a
key determines both membership in the sample and the remaining count there. We compute
the next sample key by following at most `d` successor links. Looking back from a cut
takes at most `d - 1` predecessor links. Removing a prefix of padding keys preserves
both the samples of real keys and the density bound.
-/

public section

namespace Cslib.Algorithms.Cole.Links

open Finset

variable {A B : Finset ℕ} {p x y k d : ℕ}

/-- Counting from the right makes the sample count a quotient with no offset. -/
theorem remaining_sample (A : Finset ℕ) (hd : 0 < d) (x : ℕ) :
    remaining (sample A d hd) x = remaining A x / d := by
  rw [remaining, sample_card, rank_sample, remaining]
  exact Nat.sub_sub_self (Nat.div_le_div_right (Nat.sub_le _ _))

private theorem remaining_succ (A : Finset ℕ) (x : ℕ) :
    remaining A x = remaining A (x + 1) + if x ∈ A then 1 else 0 := by
  have h := orderedRank_le_card A (x + 1)
  simp only [remaining, rank_succ] at h ⊢
  omega

/-- Membership in a sample is tested with the remainder of a key's position. -/
theorem mem_sample_iff (hx : x ∈ A) (hd : 0 < d) :
    x ∈ sample A d hd ↔ remaining A x % d = 0 := by
  have eq := remaining_succ (sample A d hd) x
  have ha := remaining_succ A x
  rw [ite_eq_left hx] at ha
  rw [remaining_sample, remaining_sample, ha, Nat.succ_div] at eq
  rw [ha, ← Nat.dvd_iff_mod_eq_zero]
  split_ifs at eq <;> simp_all only [iff_self] <;> omega

/-- Follow links to the first chosen key, examining at most `k` candidates. A zero
argument terminates the search, so an empty sample and a missing link are safe. -/
@[expose] def find (link count : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, y =>
    if y = 0 then 0 else if count y % d = 0 then y else find link count d k (link y)

private theorem gap_empty_sample (hd : 0 < d)
    (empty : cut (sample A d hd) x ≤ p) : gap A p x < d := by
  rcases le_total x p with le | le
  · rwa [gap_zero.2 ((cut_le A x).trans le)]
  have h := (intervalCount_sample A d hd (Nat.add_le_add_right le 1)).2
  have eq := gap_zero.2 empty
  unfold gap at *
  rw [eq, Nat.mul_zero] at h
  omega

private theorem find_next (hd : 0 < d)
    (h : next (sample A d hd) p ≠ 0 → gap A p (next (sample A d hd) p) ≤ k) :
    find (next A) (remaining A) d k (next A p) = next (sample A d hd) p := by
  let B := sample A d hd
  have sub : B ⊆ A := sample_subset A d hd
  induction k generalizing p with
  | zero =>
    rw [find]
    symm
    by_contra hn
    obtain ⟨hm, lt⟩ := next_mem hn
    have le := gap_zero.1 (Nat.eq_zero_of_le_zero (h hn))
    rw [cut_self (sub hm)] at le
    exact lt.not_ge le
  | succ k ih =>
    rw [find]
    by_cases hn : next A p = 0
    · rw [ite_eq_left hn]
      exact (next_eq_zero_iff.2 fun x hx => next_eq_zero_iff.1 hn x (sub hx)).symm
    rw [ite_eq_right hn]
    have member := mem_sample_iff (next_mem hn).1 hd
    by_cases hm : next A p ∈ B
    · rw [ite_eq_left (member.1 hm)]
      have hu := next_bound hm (next_mem hn).2
      have he := Nat.ne_of_gt (Nat.zero_lt_of_lt hu.1)
      exact le_antisymm (next_bound (sub (next_mem he).1) hu.1).2 hu.2
    rw [ite_eq_right (mt member.2 hm)]
    have eq : next B (next A p) = next B p := by
      have c : cut B (next A p) = cut B p := by
        refine le_antisymm ?_ (cut_mono _ (next_mem hn).2.le)
        by_cases hz : cut B (next A p) = 0
        · simp [hz]
        have mem := cut_mem hz
        refine le_cut mem (le_of_not_gt fun lt => ?_)
        exact hm ((le_antisymm (cut_le B _) (next_bound (sub mem) lt).2) ▸ mem)
      rw [← next_cut B (next A p), c, next_cut]
    refine (ih ?_).trans eq
    change next B (next A p) ≠ 0 → gap A (next A p) (next B (next A p)) ≤ k
    rw [eq]
    intro ne
    have bound := h ne
    have hu := (next_bound (sub (next_mem ne).1) (next_mem ne).2).2
    rw [gap_next hn hu] at bound
    exact Nat.le_of_succ_le_succ bound

/-- The first sampled successor takes at most `d` links, including the initial one
from the cursor in the unsampled list. -/
theorem next_sample (A : Finset ℕ) (p : ℕ) (hd : 0 < d) (hk : d ≤ k) :
    next (sample A d hd) p = find (next A) (remaining A) d k (next A p) := by
  symm
  refine find_next hd fun hn => ?_
  let B := sample A d hd
  obtain ⟨hm, lt⟩ := next_mem hn
  have hlt : p < next B p := lt
  have no : cut B (next B p - 1) ≤ p := by
    by_contra h
    have gt := lt_of_not_ge h
    have mem := cut_mem (Nat.ne_of_gt (Nat.zero_lt_of_lt gt))
    have le := (next_bound mem gt).2
    have := cut_le B (next B p - 1)
    omega
  have h := gap_empty_sample hd no
  rw [gap, intervalCount, Nat.sub_add_cancel (Nat.zero_lt_of_lt hlt)] at h
  change gap A p (next B p) ≤ k
  rw [gap, intervalCount, rank_succ, ite_eq_left (sample_subset A d hd hm)]
  omega

private theorem find_cut (hd : 0 < d)
    (h : gap A (cut (sample A d hd) x) x < k) :
    find (prev A) (remaining A) d k (cut A x) = cut (sample A d hd) x := by
  let B := sample A d hd
  have sub : B ⊆ A := sample_subset A d hd
  induction k generalizing x with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    rw [find]
    by_cases hz : cut A x = 0
    · rw [ite_eq_left hz]
      by_contra hn
      have mem := cut_mem (Ne.symm hn)
      exact hn (Nat.eq_zero_of_le_zero ((le_cut (sub mem) (cut_le B x)).trans_eq hz)).symm
    rw [ite_eq_right hz]
    have member := mem_sample_iff (cut_mem hz) hd
    by_cases hm : cut A x ∈ B
    · rw [ite_eq_left (member.1 hm)]
      refine (le_cut hm (cut_le _ _)).antisymm ?_
      by_cases he : cut B x = 0
      · simp [he]
      exact le_cut (sub (cut_mem he)) (cut_le B x)
    rw [ite_eq_right (mt member.2 hm), prev]
    have lt : cut B x < cut A x := by
      by_cases he : cut B x = 0
      · simpa only [he] using Nat.pos_of_ne_zero hz
      have mem := cut_mem he
      exact (le_cut (sub mem) (cut_le B x)).lt_of_ne (ne_of_mem_of_not_mem mem hm)
    have eq : cut B (cut A x - 1) = cut B x := by
      refine (cut_mono _ ((Nat.sub_le _ _).trans (cut_le A x))).antisymm ?_
      by_cases he : cut B x = 0
      · simp [he]
      exact le_cut (cut_mem he) (by omega)
    refine (ih ?_).trans eq
    change gap A (cut B _) _ < k
    rw [eq, gap, intervalCount, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
    change gap A (cut B x) x < k + 1 at h
    have hl := A.orderedRank_mono (show cut B x + 1 ≤ cut A x from lt)
    rw [gap, intervalCount, ← rank_cut A x, rank_succ A (cut A x),
      ite_eq_left (cut_mem hz)] at h
    omega

/-- Recover a cut in a sample by walking back from the cut in the full run. This
includes the case where the query precedes the first sampled key. -/
theorem cut_sample (A : Finset ℕ) (x : ℕ) (hd : 0 < d) (hk : d ≤ k) :
    cut (sample A d hd) x = find (prev A) (remaining A) d k (cut A x) :=
  (find_cut hd ((gap_empty_sample hd le_rfl).trans_le hk)).symm

/-- Recover a sampled predecessor at a key of the full run. -/
theorem prev_sample (A : Finset ℕ) (x : ℕ) (hd : 0 < d) (hk : d ≤ k) :
    prev (sample A d hd) x = find (prev A) (remaining A) d k (prev A x) :=
  cut_sample A (x - 1) hd hk

private theorem remaining_eq (A : Finset ℕ) (x : ℕ) :
    remaining A x = #(A.filter (x ≤ ·)) := by
  have h := card_filter_add_card_filter_not (s := A) (p := (· < x))
  rw [remaining, orderedRank, ← h]
  simp

private theorem remaining_filter (A : Finset ℕ) (b x : ℕ) :
    remaining (A.filter (b ≤ ·)) x = remaining A (max b x) := by
  simp only [remaining_eq, filter_filter, max_le_iff]

/-- Every stride selects exactly the same real entries with or without the padding. -/
theorem sample_filter (A : Finset ℕ) (b : ℕ) (hd : 0 < d) :
    sample (A.filter (b ≤ ·)) d hd = (sample A d hd).filter (b ≤ ·) := by
  ext x
  constructor
  · intro hx
    have ha := sample_subset _ _ _ hx
    obtain ⟨hm, hi⟩ := mem_filter.1 ha
    refine mem_filter.2 ⟨(mem_sample_iff hm hd).2 ?_, hi⟩
    simpa only [remaining_filter, max_eq_right hi] using (mem_sample_iff ha hd).1 hx
  · intro hx
    obtain ⟨hm, hi⟩ := mem_filter.1 hx
    have ha := sample_subset _ _ _ hm
    rw [mem_sample_iff (mem_filter.2 ⟨ha, hi⟩) hd, remaining_filter, max_eq_right hi]
    exact (mem_sample_iff ha hd).1 hm

private theorem interval_remaining (A : Finset ℕ) (x y : ℕ) :
    intervalCount A x y = remaining A x - remaining A y := by
  have := orderedRank_le_card A x
  have := orderedRank_le_card A y
  unfold intervalCount remaining
  omega

/-- Clipping both ends of the interval at the threshold preserves the density bound. -/
theorem density_filter (h : HasDensity A B) (b : ℕ) :
    HasDensity (A.filter (b ≤ ·)) (B.filter (b ≤ ·)) := by
  intro x y le
  simpa only [interval_remaining, remaining_filter] using
    h (max_le_max le_rfl le : max b x ≤ max b y)

end Cslib.Algorithms.Cole.Links
