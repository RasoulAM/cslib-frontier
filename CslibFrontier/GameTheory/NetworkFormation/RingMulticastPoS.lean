/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.NetworkFormation.RingMulticast
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The myopic sequential price of stability on rings is `4 / 3`

In the multicast game on a ring (`Cslib.GameTheory.RingMulticast.game`) the players arrive one by
one and choose a cheapest path on arrival. This file proves that every ring with nonnegative edge
costs has an order of arrival whose every outcome costs at most `4 / 3` of every network. Together
with `Cslib.GameTheory.RingMulticast.exists_forall_isMyopicOutcome_mul_lt` this gives the exact
value `4 / 3`, which was conjectured as Conjecture 6.5 in [MamageishviliMihalakMontemezzani2018]
for the normalized ring with one player at each node other than the target. Theorem 6.4 there gives
the upper bound `26 / 19`.

## Outline of the proof

Let `o` be an edge of maximum cost. Leaving out `o` gives a cheapest network. After reading the ring
in the other direction if necessary, the edges after `o` cost at most as much as the edges before
`o`. One of the following two orders always works.

* Order `A`: the players `n - 1, …, o`, then `0, …, o - 1`.
* Order `B`: the players `n - 1, …, 0`.

If `0 < c o`, every outcome of these orders has a threshold `p ≤ o`: the players below `p` go
clockwise and the others go counterclockwise. Edge `p` is then unused, so the network costs at most
the total cost minus the cost of `p`. Let `p` and `q` be the thresholds in the orders `A` and `B`.
The choices of a few players next to the thresholds give linear inequalities between the edge
costs, and these imply that `p` or `q` costs at least the cost of `o` minus a third of the
optimum.

## Main results

* `Cslib.GameTheory.RingMulticast.exists_forall_isMyopicOutcome_socialCost_le`: **the myopic
  sequential price of stability on rings is at most `4 / 3`**.
* `Cslib.GameTheory.RingMulticast.isLeast_four_thirds`: `4 / 3` is the exact value.

## References

* [MamageishviliMihalakMontemezzani2018]
-/

public section

namespace Cslib.GameTheory.RingMulticast

open Finset

variable {n : ℕ} {c : Fin (n + 1) → ℝ} {π : Equiv.Perm (Fin n)} {s : Fin n → Direction}

/-! ### Costs on arrival -/

private theorem arrivalCost_eq (i : Fin n) (d : Direction) :
    arrivalCost c π s i d = ∑ e ∈ path i d, c e / ((arrivalLoad π s i e : ℝ) + 1) := by
  simp [arrivalCost, game]

private theorem share_le (hc : ∀ e, 0 ≤ c e) (e : Fin (n + 1)) {k l : ℕ} (h : k ≤ l) :
    c e / ((l : ℝ) + 1) ≤ c e / ((k : ℝ) + 1) := by
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  exact div_le_div_of_nonneg_left (hc e) (by positivity) (by linarith)

private theorem share_nonneg (hc : ∀ e, 0 ≤ c e) (e : Fin (n + 1)) (k : ℕ) :
    0 ≤ c e / ((k : ℝ) + 1) :=
  div_nonneg (hc e) (by positivity)

private theorem arrivalCost_le_sum (hc : ∀ e, 0 ≤ c e) (i : Fin n) (d : Direction) :
    arrivalCost c π s i d ≤ ∑ e ∈ path i d, c e := by
  rw [arrivalCost_eq]
  refine sum_le_sum fun e _ => ?_
  simpa using share_le hc e (Nat.zero_le (arrivalLoad π s i e))

/-- A longer path with smaller loads costs at least as much. -/
private theorem arrivalCost_le (hc : ∀ e, 0 ≤ c e) {i j : Fin n} {d d' : Direction}
    (h : ∀ e ∈ path i d, e ∈ path j d' ∧ arrivalLoad π s j e ≤ arrivalLoad π s i e) :
    arrivalCost c π s i d ≤ arrivalCost c π s j d' := by
  rw [arrivalCost_eq, arrivalCost_eq]
  exact (sum_le_sum fun e he => share_le hc e (h e he).2).trans
    (sum_le_sum_of_subset_of_nonneg (fun e he => (h e he).1) fun e _ _ => share_nonneg hc e _)

private theorem arrivalCost_lt (hc : ∀ e, 0 ≤ c e) {i j : Fin n} {d d' : Direction}
    (h : ∀ e ∈ path i d, e ∈ path j d' ∧ arrivalLoad π s j e ≤ arrivalLoad π s i e)
    {o : Fin (n + 1)} (ho : o ∈ path i d) (hco : 0 < c o)
    (hl : arrivalLoad π s j o < arrivalLoad π s i o) :
    arrivalCost c π s i d < arrivalCost c π s j d' := by
  rw [arrivalCost_eq, arrivalCost_eq]
  have hl' : (arrivalLoad π s j o : ℝ) < arrivalLoad π s i o := by exact_mod_cast hl
  exact (sum_lt_sum (fun e he => share_le hc e (h e he).2)
      ⟨o, ho, div_lt_div_of_pos_left hco (by positivity) (by linarith)⟩).trans_le
    (sum_le_sum_of_subset_of_nonneg (fun e he => (h e he).1) fun e _ _ => share_nonneg hc e _)

private theorem share_le_arrivalCost (hc : ∀ e, 0 ≤ c e) {i : Fin n} {d : Direction}
    {e : Fin (n + 1)} (he : e ∈ path i d) :
    c e / ((arrivalLoad π s i e : ℝ) + 1) ≤ arrivalCost c π s i d := by
  rw [arrivalCost_eq]
  exact single_le_sum (f := fun e => c e / ((arrivalLoad π s i e : ℝ) + 1))
    (fun e _ => share_nonneg hc e _) he

private theorem arrivalLoad_mono {i j : Fin n} {e : Fin (n + 1)}
    (h : ∀ k, π.symm k < π.symm i → e ∈ path k (s k) → π.symm k < π.symm j) :
    arrivalLoad π s i e ≤ arrivalLoad π s j e := by
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨h k hk.1 hk.2, hk.2⟩

/-! ### The order of arrival -/

/-- The order `n - 1, …, o, 0, …, o - 1`. For `o = 0` it is `n - 1, …, 0`. -/
private theorem exists_order {o : ℕ} (ho : o ≤ n) : ∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n,
    π.symm j < π.symm i ↔
      (o ≤ (j : ℕ) ∧ ((i : ℕ) < o ∨ (i : ℕ) < j)) ∨ ((j : ℕ) < i ∧ (i : ℕ) < o) := by
  let f : Fin n → Fin n := fun i =>
    ⟨if o ≤ (i : ℕ) then n - 1 - i else n - o + i, by have := i.isLt; split_ifs <;> omega⟩
  have hf : Function.Injective f := fun i j h => by
    have h' : (if o ≤ (i : ℕ) then n - 1 - i else n - o + i) =
      if o ≤ (j : ℕ) then n - 1 - j else n - o + j := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    ext
    split_ifs at h' <;> omega
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)).symm, fun i j => ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  change (if o ≤ (j : ℕ) then n - 1 - (j : ℕ) else n - o + j) <
    (if o ≤ (i : ℕ) then n - 1 - (i : ℕ) else n - o + i) ↔ _
  split_ifs <;> omega

section Right

/-! ### A player that arrives after exactly the players above it, all counterclockwise -/

variable {i : Fin n} (hb : ∀ j : Fin n, π.symm j < π.symm i ↔ (i : ℕ) < j)
  (hr : ∀ j : Fin n, (i : ℕ) < j → s j = .counterclockwise)

include hb hr

private theorem arrivalLoad_of_right (e : Fin (n + 1)) :
    arrivalLoad π s i e = e - (i + 1) := by
  rw [arrivalLoad, ← Fin.card_filter_val_Ico (Nat.le_of_lt_succ e.isLt)]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, hb, Nat.add_one_le_iff]
  refine and_congr_right fun h => ?_
  rw [hr j h, mem_path_counterclockwise]

private theorem arrivalCost_clockwise_of_right :
    arrivalCost c π s i .clockwise = ∑ e ∈ path i .clockwise, c e := by
  rw [arrivalCost_eq]
  refine sum_congr rfl fun e he => ?_
  have h : (e : ℕ) - (i + 1) = 0 := by
    have := mem_path_clockwise.1 he
    omega
  rw [arrivalLoad_of_right hb hr, h]
  simp

end Right

/-- The players from the most expensive edge on go counterclockwise. -/
private theorem eq_counterclockwise_of_le (hc : ∀ e, 0 ≤ c e) {o : Fin (n + 1)} (hco : 0 < c o)
    (hor : ∑ e ∈ Ioi o, c e ≤ ∑ e ∈ Iio o, c e) (hs : IsMyopicOutcome c π s)
    (hb : ∀ i j : Fin n, (o : ℕ) ≤ i → (π.symm j < π.symm i ↔ (i : ℕ) < j)) (i : Fin n) :
    (o : ℕ) ≤ i → s i = .counterclockwise := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hoi
    have hr (j : Fin n) (h : (i : ℕ) < j) : s j = .counterclockwise := ih j h (by omega)
    cases hi : s i with
    | counterclockwise => rfl
    | clockwise =>
      have h := hs i .counterclockwise
      rw [hi, arrivalCost_clockwise_of_right (hb i · hoi) hr] at h
      have h₁ : ∑ e ∈ path i .counterclockwise, c e ≤ ∑ e ∈ Ioi o, c e :=
        sum_le_sum_of_subset_of_nonneg (fun e he => by
          rw [mem_path_counterclockwise] at he
          rw [mem_Ioi, Fin.lt_def]
          omega) fun e _ _ => hc e
      have h₂ : ∑ e ∈ insert o (Iio o), c e ≤ ∑ e ∈ path i .clockwise, c e :=
        sum_le_sum_of_subset_of_nonneg (fun e he => by
          rw [mem_insert, mem_Iio, Fin.lt_def] at he
          rw [mem_path_clockwise]
          rcases he with rfl | he <;> omega) fun e _ _ => hc e
      rw [sum_insert (by simp)] at h₂
      have h₃ := arrivalCost_le_sum (π := π) (s := s) hc i .counterclockwise
      linarith

/-! ### Outcomes of the two orders have a threshold -/

section Threshold

variable {o : Fin (n + 1)}

/-- Order `A`: a player below `o` that arrives after a counterclockwise player below `o` goes
counterclockwise. -/
private theorem eq_counterclockwise_of_lt (hc : ∀ e, 0 ≤ c e) (hco : 0 < c o)
    (hs : IsMyopicOutcome c π s)
    (hb : ∀ i j : Fin n, π.symm j < π.symm i ↔
      ((o : ℕ) ≤ (j : ℕ) ∧ ((i : ℕ) < o ∨ (i : ℕ) < j)) ∨ ((j : ℕ) < i ∧ (i : ℕ) < o))
    {p j : Fin n} (hpj : (p : ℕ) < j) (hjo : (j : ℕ) < o)
    (hm : ∀ i : Fin n, (p : ℕ) ≤ i → (i : ℕ) < j → s i = .counterclockwise) :
    s j = .counterclockwise := by
  cases hj : s j with
  | counterclockwise => rfl
  | clockwise =>
    have h₁ := hs p .clockwise
    have h₂ := hs j .counterclockwise
    rw [hm p le_rfl hpj] at h₁
    rw [hj] at h₂
    have h₃ : arrivalCost c π s p .clockwise ≤ arrivalCost c π s j .clockwise :=
      arrivalCost_le hc fun e he => by
        rw [mem_path_clockwise] at he ⊢
        refine ⟨by omega, arrivalLoad_mono fun k hk hke => ?_⟩
        rw [hb] at hk ⊢
        by_contra hkp
        rw [hm k (by omega) (by omega), mem_path_counterclockwise] at hke
        omega
    have hload (e : Fin (n + 1)) : arrivalLoad π s p e ≤ arrivalLoad π s j e :=
      arrivalLoad_mono fun k hk _ => by
        rw [hb] at hk ⊢
        omega
    have h₄ : arrivalCost c π s j .counterclockwise < arrivalCost c π s p .counterclockwise := by
      refine arrivalCost_lt hc (fun e he => ?_) (mem_path_counterclockwise.2 hjo) hco ?_
      · rw [mem_path_counterclockwise] at he ⊢
        exact ⟨by omega, hload e⟩
      · refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨p, ?_, ?_⟩)
        · simp only [mem_filter, mem_univ, true_and, hb] at hk ⊢
          exact ⟨by omega, hk.2⟩
        · simp only [mem_filter, mem_univ, true_and, hb, hm p le_rfl hpj,
            mem_path_counterclockwise]
          omega
        · simp
    linarith

/-- Order `B`: a player below a clockwise player goes clockwise. -/
private theorem eq_clockwise_of_lt (hc : ∀ e, 0 ≤ c e) (hco : 0 < c o)
    (hs : IsMyopicOutcome c π s)
    (hb : ∀ i j : Fin n, π.symm j < π.symm i ↔ (i : ℕ) < j) {q j : Fin n}
    (hjq : (j : ℕ) < q) (hqo : (q : ℕ) < o)
    (hr : ∀ i : Fin n, (q : ℕ) < i → s i = .counterclockwise)
    (hm : ∀ i : Fin n, (j : ℕ) < i → (i : ℕ) ≤ q → s i = .clockwise) :
    s j = .clockwise := by
  cases hj : s j with
  | clockwise => rfl
  | counterclockwise =>
    have h₁ := hs q .counterclockwise
    have h₂ := hs j .clockwise
    rw [hm q hjq le_rfl, arrivalCost_clockwise_of_right (hb q) hr] at h₁
    rw [hj] at h₂
    have h₃ : arrivalCost c π s q .counterclockwise ≤ arrivalCost c π s j .counterclockwise :=
      arrivalCost_le hc fun e he => by
        rw [mem_path_counterclockwise] at he ⊢
        refine ⟨by omega, arrivalLoad_mono fun k hk hke => ?_⟩
        rw [hb] at hk ⊢
        by_contra hkq
        rw [hm k hk (by omega), mem_path_clockwise] at hke
        omega
    have h₄ : arrivalCost c π s j .clockwise ≤ (∑ e ∈ path j .clockwise, c e) / 2 := by
      rw [arrivalCost_eq, sum_div]
      refine sum_le_sum fun e he => div_le_div_of_nonneg_left (hc e) two_pos ?_
      have : 1 ≤ arrivalLoad π s j e := card_pos.2 ⟨q, by
        rw [mem_path_clockwise] at he
        simp only [mem_filter, mem_univ, true_and, hb, hm q hjq le_rfl, mem_path_clockwise]
        omega⟩
      have : (1 : ℝ) ≤ arrivalLoad π s j e := by exact_mod_cast this
      linarith
    have h₅ : ∑ e ∈ path j .clockwise, c e ≤ ∑ e ∈ path q .clockwise, c e :=
      sum_le_sum_of_subset_of_nonneg (fun e he => by
        rw [mem_path_clockwise] at he ⊢
        omega) fun e _ _ => hc e
    have h₆ : c o / ((arrivalLoad π s j o : ℝ) + 1) ≤ arrivalCost c π s j .counterclockwise :=
      share_le_arrivalCost hc (mem_path_counterclockwise.2 (by omega))
    have h₇ : 0 < c o / ((arrivalLoad π s j o : ℝ) + 1) := div_pos hco (by positivity)
    linarith

private theorem exists_threshold_A (hc : ∀ e, 0 ≤ c e) (hco : 0 < c o)
    (hs : IsMyopicOutcome c π s)
    (hb : ∀ i j : Fin n, π.symm j < π.symm i ↔
      ((o : ℕ) ≤ (j : ℕ) ∧ ((i : ℕ) < o ∨ (i : ℕ) < j)) ∨ ((j : ℕ) < i ∧ (i : ℕ) < o))
    (hr : ∀ i : Fin n, (o : ℕ) ≤ i → s i = .counterclockwise) :
    ∃ p ≤ (o : ℕ), (∀ i : Fin n, (i : ℕ) < p → s i = .clockwise) ∧
      ∀ i : Fin n, p ≤ i → s i = .counterclockwise := by
  classical
  have hex : ∃ k, k = (o : ℕ) ∨ ∃ h : k < n, s ⟨k, h⟩ = .counterclockwise := ⟨o, .inl rfl⟩
  have hl (i : Fin n) (hi : (i : ℕ) < Nat.find hex) : s i = .clockwise := by
    have h := Nat.find_min hex hi
    cases hd : s i with
    | clockwise => rfl
    | counterclockwise => exact absurd (.inr ⟨i.isLt, hd⟩) h
  refine ⟨Nat.find hex, Nat.find_min' hex (.inl rfl), hl, fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    rcases Nat.lt_or_ge i o with hio | hio
    · obtain h | ⟨hp, hsp⟩ := Nat.find_spec hex
      · omega
      · rcases hi.eq_or_lt with h | h
        · rwa [show i = ⟨Nat.find hex, hp⟩ from Fin.ext h.symm]
        · exact eq_counterclockwise_of_lt (p := ⟨Nat.find hex, hp⟩) hc hco hs hb h hio
            fun k hk hki => ih k hki hk
    · exact hr i hio

private theorem exists_threshold_B (hc : ∀ e, 0 ≤ c e) (hco : 0 < c o)
    (hs : IsMyopicOutcome c π s)
    (hb : ∀ i j : Fin n, π.symm j < π.symm i ↔ (i : ℕ) < j)
    (hr : ∀ i : Fin n, (o : ℕ) ≤ i → s i = .counterclockwise) :
    ∃ q ≤ (o : ℕ), (∀ i : Fin n, (i : ℕ) < q → s i = .clockwise) ∧
      ∀ i : Fin n, q ≤ i → s i = .counterclockwise := by
  classical
  have hex : ∃ k : ℕ, ∀ i : Fin n, k ≤ i → s i = .counterclockwise := ⟨o, hr⟩
  have hqo : Nat.find hex ≤ o := Nat.find_min' hex hr
  have hr' := Nat.find_spec hex
  refine ⟨Nat.find hex, hqo, fun i => ?_, hr'⟩
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hi
    have hon := o.isLt
    let q : Fin n := ⟨Nat.find hex - 1, by omega⟩
    have hrq (k : Fin n) (hk : (q : ℕ) < k) : s k = .counterclockwise :=
      hr' k (by simp only [q] at hk; omega)
    have hsq : s q = .clockwise := by
      cases hd : s q with
      | clockwise => rfl
      | counterclockwise =>
        refine absurd (fun k hk => ?_) (Nat.find_min hex (show Nat.find hex - 1 < _ by omega))
        rcases Nat.eq_or_lt_of_le hk with h | h
        · rwa [show k = q from Fin.ext h.symm]
        · exact hrq k h
    rcases Nat.lt_or_ge i q with h | h
    · refine eq_clockwise_of_lt hc hco hs hb h (by simp only [q]; omega) hrq fun k hk hkq => ?_
      exact ih k hk (by simp only [q] at hkq; omega)
    · rwa [show i = q from Fin.ext (by simp only [q] at h ⊢; omega)]

end Threshold

/-! ### Network costs -/

/-- An outcome with threshold `p` leaves edge `p` unused. -/
private theorem socialCost_le_of_threshold (hc : ∀ e, 0 ≤ c e) (p : Fin (n + 1))
    (hl : ∀ i : Fin n, (i : ℕ) < p → s i = .clockwise)
    (hr : ∀ i : Fin n, (p : ℕ) ≤ i → s i = .counterclockwise) :
    (game c).toCostGame.socialCost s ≤ ∑ e, c e - c p := by
  rw [socialCost_game, ← sum_erase_eq_sub (mem_univ p)]
  refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hc e
  obtain ⟨i, hi⟩ := (mem_filter.1 he).2
  refine mem_erase.2 ⟨?_, mem_univ e⟩
  rintro rfl
  rcases Nat.lt_or_ge i e with h | h
  · rw [hl i h, mem_path_clockwise] at hi
    omega
  · rw [hr i h, mem_path_counterclockwise] at hi
    omega

/-- Every network costs at least the total cost minus the cost of a most expensive edge. -/
private theorem le_socialCost (hc : ∀ e, 0 ≤ c e) {o : Fin (n + 1)} (ho : ∀ e, c e ≤ c o)
    (s : Fin n → Direction) :
    ∑ e, c e - c o ≤ (game c).toCostGame.socialCost s := by
  have hpair {k e : Fin (n + 1)} (h : k < e) : ∃ i, k ∈ path i (s i) ∨ e ∈ path i (s i) := by
    refine ⟨⟨k, by have := e.isLt; rw [Fin.lt_def] at h; omega⟩, ?_⟩
    cases s ⟨k, by have := e.isLt; rw [Fin.lt_def] at h; omega⟩
    · exact .inl (mem_path_clockwise.2 le_rfl)
    · exact .inr (mem_path_counterclockwise.2 h)
  obtain ⟨k, hk⟩ : ∃ k, ∀ e ≠ k, ∃ i, e ∈ path i (s i) := by
    by_cases hall : ∀ e, ∃ i, e ∈ path i (s i)
    · exact ⟨o, fun e _ => hall e⟩
    · obtain ⟨k, hk⟩ := not_forall.1 hall
      refine ⟨k, fun e he => ?_⟩
      rcases lt_or_gt_of_ne he with h | h
      · obtain ⟨i, hi⟩ := hpair h
        exact ⟨i, hi.resolve_right fun h' => hk ⟨i, h'⟩⟩
      · obtain ⟨i, hi⟩ := hpair h
        exact ⟨i, hi.resolve_left fun h' => hk ⟨i, h'⟩⟩
  have h : ∑ e ∈ univ.erase k, c e ≤ (game c).toCostGame.socialCost s := by
    rw [socialCost_game]
    exact sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_filter.2 ⟨mem_univ e, hk e (mem_erase.1 he).1⟩) fun e _ _ => hc e
  rw [sum_erase_eq_sub (mem_univ k)] at h
  linarith [ho k]

/-! ### The linear inequalities

Here the edge costs are a sequence `a : ℕ → ℝ`. -/

section Inequalities

variable {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)

include ha

/-- The clockwise cost of player `m + t` in order `A`, with the edges below `m` taken together. -/
private theorem sum_share_le (m t : ℕ) :
    ∑ k ∈ range (m + t + 1), a k / (((m + t - k : ℕ) : ℝ) + 1) ≤
      (∑ k ∈ range m, a k) / (t + 2) +
        ∑ i ∈ range (t + 1), a (m + i) / (((t - i : ℕ) : ℝ) + 1) := by
  rw [show m + t + 1 = m + (t + 1) from rfl, sum_range_add, sum_div]
  refine add_le_add (sum_le_sum fun k hk => ?_) (sum_congr rfl fun i _ => ?_).le
  · have h : t + 1 ≤ m + t - k := by
      have := mem_range.1 hk
      omega
    have h' : (t : ℝ) + 1 ≤ ((m + t - k : ℕ) : ℝ) := by exact_mod_cast h
    exact div_le_div_of_nonneg_left (ha k) (by positivity) (by linarith)
  · rw [Nat.add_sub_add_left]

private theorem le_sum_share (m t : ℕ) :
    ∑ i ∈ range (t + 1), a (m + i) / (((t - i : ℕ) : ℝ) + 1) ≤
      ∑ k ∈ range (m + t + 1), a k / (((m + t - k : ℕ) : ℝ) + 1) := by
  rw [show m + t + 1 = m + (t + 1) from rfl, sum_range_add _ m (t + 1)]
  have h : 0 ≤ ∑ k ∈ range m, a k / (((m + t - k : ℕ) : ℝ) + 1) :=
    sum_nonneg fun k _ => div_nonneg (ha k) (by positivity)
  simp only [Nat.add_sub_add_left]
  linarith

/-- The first `t` terms of the counterclockwise cost of player `j` in order `B`. -/
private theorem sum_range_le_sum_Ico {n j t : ℕ} (h : j + t ≤ n) :
    ∑ i ∈ range t, a (j + 1 + i) / ((i : ℝ) + 1) ≤
      ∑ k ∈ Ico (j + 1) (n + 1), a k / (((k - (j + 1) : ℕ) : ℝ) + 1) := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun i _ _ => div_nonneg (ha _) (by positivity)

/-- The counterclockwise cost of player `q - 1` in order `B`, with the edges above `q` taken
together. -/
private theorem sum_Ico_share_le {n q : ℕ} (h : q ≤ n) :
    ∑ k ∈ Ico q (n + 1), a k / (((k - q : ℕ) : ℝ) + 1) ≤
      a q + (∑ k ∈ Ico q (n + 1), a k - a q) / 2 := by
  rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h), sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h),
    add_sub_cancel_left, sum_div]
  refine add_le_add (by simp) (sum_le_sum fun k hk => ?_)
  have h₁ : 1 ≤ k - q := by
    have := (mem_Ico.1 hk).1
    omega
  have h₂ : (1 : ℝ) ≤ ((k - q : ℕ) : ℝ) := by exact_mod_cast h₁
  exact div_le_div_of_nonneg_left (ha k) two_pos (by linarith)

private theorem sum_range_mono {k l : ℕ} (h : k ≤ l) : ∑ i ∈ range k, a i ≤ ∑ i ∈ range l, a i :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun i _ _ => ha i

variable {n o p q : ℕ} (hon : o ≤ n) (hpo : p < o)
  (hopt : ∑ k ∈ range o, a k ≤ ∑ k ∈ range (n + 1), a k - a o)
  (hA : a o ≤ ∑ k ∈ range (p + 1), a k / (((p - k : ℕ) : ℝ) + 1))

include hon hpo hopt hA

/-- The case `p ≤ q`. -/
private theorem third_of_le (hqo : q ≤ o) (hpq : p ≤ q)
    (hBL : ∀ r, r + 1 = q → ∑ k ∈ range (r + 1), a k ≤
      ∑ k ∈ Ico (r + 1) (n + 1), a k / (((k - (r + 1) : ℕ) : ℝ) + 1)) :
    3 * (a o - a p) ≤ ∑ k ∈ range (n + 1), a k - a o ∨
      3 * (a o - a q) ≤ ∑ k ∈ range (n + 1), a k - a o := by
  have h₁ := hA.trans (sum_share_le ha p 0)
  have h₂ := sum_range_mono ha (show p + 1 ≤ o by omega)
  have h₃ : 0 ≤ ∑ k ∈ range p, a k := sum_nonneg fun k _ => ha k
  norm_num at h₁
  rw [sum_range_succ] at h₂
  rcases q with _ | r
  · obtain rfl : p = 0 := by omega
    left
    norm_num at h₁ h₂
    linarith [ha 0]
  · have h₄ := (hBL r rfl).trans (sum_Ico_share_le ha (show r + 1 ≤ n by omega))
    have h₅ := sum_range_add_sum_Ico a (show r + 1 ≤ n + 1 by omega)
    rw [or_iff_not_imp_left, not_le]
    intro h
    rcases hpq.eq_or_lt with rfl | hlt
    · linarith
    · have h₆ := sum_range_mono ha (show p + 1 ≤ r + 1 by omega)
      rw [sum_range_succ] at h₆
      linarith [ha o]

/-- The case `q < p`. -/
private theorem third_of_lt (hqp : q < p)
    (hAL : ∀ r, r + 1 = p → ∑ k ∈ range (r + 1), a k / (((r - k : ℕ) : ℝ) + 1) ≤
      ∑ k ∈ range (n + 1), a k - ∑ k ∈ range (r + 1), a k)
    (hBR : ∀ j, q ≤ j → j < o →
      ∑ k ∈ Ico (j + 1) (n + 1), a k / (((k - (j + 1) : ℕ) : ℝ) + 1) ≤ ∑ k ∈ range (j + 1), a k) :
    3 * (a o - a p) ≤ ∑ k ∈ range (n + 1), a k - a o ∨
      3 * (a o - a q) ≤ ∑ k ∈ range (n + 1), a k - a o := by
  generalize ∑ k ∈ range (n + 1), a k = T at hopt hAL ⊢
  have hmass := (sum_range_mono ha (show p + 1 ≤ o by omega)).trans hopt
  rw [or_iff_not_imp_right, not_le]
  intro h
  obtain rfl | hp : p = q + 1 ∨ q + 2 ≤ p := by omega
  · have h₁ := hA.trans (sum_share_le ha q 1)
    have h₂ : 0 ≤ ∑ k ∈ range q, a k := sum_nonneg fun k _ => ha k
    norm_num [sum_range_succ] at h₁ hmass
    linarith [ha q, ha (q + 1)]
  obtain rfl | ⟨m, rfl⟩ : p = 2 ∨ ∃ m, p = m + 3 := by
    rcases Nat.lt_or_ge p 3 with h' | h'
    · exact .inl (by omega)
    · exact .inr ⟨p - 3, by omega⟩
  · obtain rfl : q = 0 := by omega
    have h₁ := hA.trans (sum_share_le ha 0 2)
    have h₂ := (sum_range_le_sum_Ico ha (show 0 + 2 ≤ n by omega)).trans (hBR 0 le_rfl (by omega))
    norm_num [sum_range_succ] at h₁ h₂ hmass
    linarith [ha 0, ha 1, ha 2]
  have h₁ := hA.trans (sum_share_le ha m 3)
  have h₂ := (le_sum_share ha m 2).trans (hAL (m + 2) rfl)
  have h₃ := (sum_range_le_sum_Ico ha (show m + 1 + 2 ≤ n by omega)).trans
    (hBR (m + 1) (by omega) (by omega))
  have h₄ : 0 ≤ ∑ k ∈ range m, a k := sum_nonneg fun k _ => ha k
  norm_num [sum_range_succ, add_assoc] at h₁ h₂ h₃ hmass
  obtain rfl | hq : q = m + 1 ∨ q ≤ m := by omega
  · linarith [ha m, ha (m + 1), ha (m + 2), ha (m + 3)]
  · have h₅ := (sum_range_le_sum_Ico ha (show m + 3 ≤ n by omega)).trans (hBR m hq (by omega))
    norm_num [sum_range_succ, add_assoc] at h₅
    linarith [ha m, ha (m + 1), ha (m + 2), ha (m + 3)]

end Inequalities

/-! ### The conditions of the players next to the thresholds -/

private theorem sum_path_clockwise (f : ℕ → ℝ) (i : Fin n) :
    ∑ e ∈ path i .clockwise, f e = ∑ k ∈ range (i + 1), f k := by
  have h : (path i .clockwise).map Fin.valEmbedding = range (i + 1) := by
    rw [path, Fin.map_valEmbedding_Iic]
    ext k
    simp
  rw [← h, sum_map]
  rfl

private theorem sum_path_counterclockwise (f : ℕ → ℝ) (i : Fin n) :
    ∑ e ∈ path i .counterclockwise, f e = ∑ k ∈ Ico ((i : ℕ) + 1) (n + 1), f k := by
  have h : (path i .counterclockwise).map Fin.valEmbedding = Ico ((i : ℕ) + 1) (n + 1) := by
    rw [path, Fin.map_valEmbedding_Ioi]
    ext k
    simp
  rw [← h, sum_map]
  rfl

section Conditions

variable {a : ℕ → ℝ} {o : Fin (n + 1)} {i : Fin n}

/-- Order `A`: the clockwise cost of a player below `o` when all earlier players below `o` go
clockwise. -/
private theorem arrivalCost_clockwise_A (hac : ∀ e : Fin (n + 1), c e = a e)
    (hb : ∀ j : Fin n, π.symm j < π.symm i ↔
      ((o : ℕ) ≤ (j : ℕ) ∧ ((i : ℕ) < o ∨ (i : ℕ) < j)) ∨ ((j : ℕ) < i ∧ (i : ℕ) < o))
    (hr : ∀ j : Fin n, (o : ℕ) ≤ j → s j = .counterclockwise) (hio : (i : ℕ) < o)
    (hl : ∀ j : Fin n, (j : ℕ) < i → s j = .clockwise) :
    arrivalCost c π s i .clockwise = ∑ k ∈ range (i + 1), a k / (((i - k : ℕ) : ℝ) + 1) := by
  rw [arrivalCost_eq, ← sum_path_clockwise fun k => a k / (((i - k : ℕ) : ℝ) + 1)]
  refine sum_congr rfl fun e he => ?_
  have hload : arrivalLoad π s i e = i - e := by
    rw [mem_path_clockwise] at he
    rw [arrivalLoad, ← Fin.card_filter_val_Ico i.isLt.le]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, hb]
    constructor
    · rintro ⟨⟨ho, -⟩ | ⟨hj, -⟩, hm⟩
      · rw [hr j ho, mem_path_counterclockwise] at hm
        omega
      · rw [hl j hj, mem_path_clockwise] at hm
        exact ⟨hm, hj⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨.inr ⟨h₂, hio⟩, by rwa [hl j h₂, mem_path_clockwise]⟩
  rw [hload, hac]

/-- Order `A`: nobody uses `o` before a player below `o` arrives, if all earlier players below `o`
go clockwise. -/
private theorem le_arrivalCost_counterclockwise_A (hc : ∀ e, 0 ≤ c e)
    (hb : ∀ j : Fin n, π.symm j < π.symm i ↔
      ((o : ℕ) ≤ (j : ℕ) ∧ ((i : ℕ) < o ∨ (i : ℕ) < j)) ∨ ((j : ℕ) < i ∧ (i : ℕ) < o))
    (hr : ∀ j : Fin n, (o : ℕ) ≤ j → s j = .counterclockwise) (hio : (i : ℕ) < o)
    (hl : ∀ j : Fin n, (j : ℕ) < i → s j = .clockwise) :
    c o ≤ arrivalCost c π s i .counterclockwise := by
  have h : arrivalLoad π s i o = 0 := by
    rw [arrivalLoad, card_eq_zero, filter_eq_empty_iff]
    rintro j - ⟨hj, hm⟩
    rw [hb] at hj
    rcases hj with ⟨ho, -⟩ | ⟨hj, -⟩
    · rw [hr j ho, mem_path_counterclockwise] at hm
      omega
    · rw [hl j hj, mem_path_clockwise] at hm
      omega
  simpa [h] using
    share_le_arrivalCost (π := π) (s := s) hc (mem_path_counterclockwise.2 hio)

private theorem arrivalCost_B (hac : ∀ e : Fin (n + 1), c e = a e)
    (hb : ∀ j : Fin n, π.symm j < π.symm i ↔ (i : ℕ) < j)
    (hr : ∀ j : Fin n, (i : ℕ) < j → s j = .counterclockwise) :
    arrivalCost c π s i .clockwise = ∑ k ∈ range (i + 1), a k ∧
      arrivalCost c π s i .counterclockwise =
        ∑ k ∈ Ico ((i : ℕ) + 1) (n + 1), a k / (((k - (i + 1) : ℕ) : ℝ) + 1) := by
  constructor
  · rw [arrivalCost_clockwise_of_right hb hr, ← sum_path_clockwise]
    exact sum_congr rfl fun e _ => hac e
  · rw [arrivalCost_eq,
      ← sum_path_counterclockwise fun k => a k / (((k - (i + 1) : ℕ) : ℝ) + 1)]
    exact sum_congr rfl fun e _ => by rw [arrivalLoad_of_right hb hr, hac]

end Conditions

/-! ### The upper bound -/

/-- If the edges after `o` cost at most as much as the edges before `o`, one of the two orders
ends within `4 / 3` of the network without `o`. -/
private theorem exists_order_of_oriented (hc : ∀ e, 0 ≤ c e) {o : Fin (n + 1)} (hco : 0 < c o)
    (hor : ∑ e ∈ Ioi o, c e ≤ ∑ e ∈ Iio o, c e) :
    ∃ π : Equiv.Perm (Fin n), ∀ s, IsMyopicOutcome c π s →
      3 * (game c).toCostGame.socialCost s ≤ 4 * (∑ e, c e - c o) := by
  have hon : (o : ℕ) ≤ n := Nat.le_of_lt_succ o.isLt
  obtain ⟨πA, hA⟩ := exists_order hon
  obtain ⟨πB, hB⟩ := exists_order (Nat.zero_le n)
  have hB' (i j : Fin n) : πB.symm j < πB.symm i ↔ (i : ℕ) < j := by
    rw [hB]
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨sA, hsA, hbadA⟩ := hcon πA
  obtain ⟨sB, hsB, hbadB⟩ := hcon πB
  have hrA := eq_counterclockwise_of_le hc hco hor hsA fun i j hi => by
    rw [hA]
    omega
  have hrB := eq_counterclockwise_of_le hc hco hor hsB fun i j _ => hB' i j
  obtain ⟨p, hpo, hpl, hpr⟩ := exists_threshold_A hc hco hsA hA hrA
  obtain ⟨q, hqo, hql, hqr⟩ := exists_threshold_B hc hco hsB hB' hrB
  have hcA := socialCost_le_of_threshold hc ⟨p, by omega⟩ hpl hpr
  have hcB := socialCost_le_of_threshold hc ⟨q, by omega⟩ hql hqr
  obtain ⟨a, ha, hac⟩ : ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ ∀ e : Fin (n + 1), c e = a e :=
    ⟨fun k => c (Fin.ofNat (n + 1) k), fun k => hc _, fun e => by simp⟩
  have hT : ∑ e, c e = ∑ k ∈ range (n + 1), a k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun e _ => hac e
  have hopt : ∑ k ∈ range (o : ℕ), a k ≤ ∑ k ∈ range (n + 1), a k - a o := by
    have := sum_range_mono ha (show (o : ℕ) + 1 ≤ n + 1 by omega)
    rw [sum_range_succ] at this
    linarith
  have hopt₀ : 0 ≤ ∑ k ∈ range (o : ℕ), a k := sum_nonneg fun k _ => ha k
  rw [hac ⟨p, _⟩, hT] at hcA
  rw [hac ⟨q, _⟩, hT] at hcB
  rw [hac o, hT] at hbadA hbadB
  rcases hpo.eq_or_lt with rfl | hpo
  · linarith
  have hAp : a o ≤ ∑ k ∈ range (p + 1), a k / (((p - k : ℕ) : ℝ) + 1) := by
    have h := hsA ⟨p, by omega⟩ .clockwise
    rw [hpr _ le_rfl, arrivalCost_clockwise_A hac (hA _) hrA hpo hpl] at h
    rw [← hac o]
    exact (le_arrivalCost_counterclockwise_A hc (hA _) hrA hpo hpl).trans h
  suffices h : 3 * (a o - a p) ≤ ∑ k ∈ range (n + 1), a k - a o ∨
      3 * (a o - a q) ≤ ∑ k ∈ range (n + 1), a k - a o by
    rcases h with h | h <;> linarith
  rcases Nat.lt_or_ge q p with hqp | hpq
  · refine third_of_lt ha hon hpo hopt hAp hqp (fun r hr => ?_) fun j hqj hjo => ?_
    · have h := hsA ⟨r, by omega⟩ .counterclockwise
      rw [hpl _ (by simp only; omega), arrivalCost_clockwise_A hac (hA _) hrA (by simp only; omega)
        fun j hj => hpl j (by simp only at hj; omega)] at h
      have h' := h.trans (arrivalCost_le_sum hc _ _)
      rw [sum_congr rfl fun e _ => hac e, sum_path_counterclockwise] at h'
      have := sum_range_add_sum_Ico a (show r + 1 ≤ n + 1 by omega)
      simp only at h'
      linarith
    · have h := hsB ⟨j, by omega⟩ .clockwise
      have hj := arrivalCost_B (i := ⟨j, by omega⟩) hac (hB' _)
        fun k hk => hqr k (by simp only at hk; omega)
      rwa [hqr _ hqj, hj.1, hj.2] at h
  · refine third_of_le ha hon hpo hopt hAp hqo hpq fun r hr => ?_
    have h := hsB ⟨r, by omega⟩ .counterclockwise
    have hj := arrivalCost_B (i := ⟨r, by omega⟩) hac (hB' _)
      fun k hk => hqr k (by simp only at hk; omega)
    rwa [hql _ (by simp only; omega), hj.1, hj.2] at h

/-! ### Reading the ring in the other direction -/

/-- The other direction. -/
private def swap : Direction → Direction
  | .clockwise => .counterclockwise
  | .counterclockwise => .clockwise

private theorem swap_swap (d : Direction) : swap (swap d) = d := by
  cases d <;> rfl

private theorem mem_path_swap {i : Fin n} {d : Direction} {e : Fin (n + 1)} :
    e ∈ path i (swap d) ↔ e.rev ∈ path i.rev d := by
  have hi := i.isLt
  have he := e.isLt
  cases d
  · rw [swap, mem_path_counterclockwise, mem_path_clockwise, Fin.val_rev, Fin.val_rev]
    omega
  · rw [swap, mem_path_counterclockwise, mem_path_clockwise, Fin.val_rev, Fin.val_rev]
    omega

private theorem arrivalCost_swap (i : Fin n) (d : Direction) :
    arrivalCost (fun e => c e.rev) (π.trans Fin.revPerm) (fun j => swap (s j.rev)) i (swap d) =
      arrivalCost c π s i.rev d := by
  rw [arrivalCost_eq, arrivalCost_eq]
  refine sum_equiv Fin.revPerm (fun e => mem_path_swap) fun e _ => ?_
  have h : arrivalLoad (π.trans Fin.revPerm) (fun j => swap (s j.rev)) i e =
      arrivalLoad π s i.rev e.rev := by
    refine card_equiv Fin.revPerm fun j => ?_
    simp only [mem_filter, mem_univ, true_and, mem_path_swap]
    rfl
  rw [h]
  rfl

private theorem IsMyopicOutcome.swap (hs : IsMyopicOutcome c π s) :
    IsMyopicOutcome (fun e => c e.rev) (π.trans Fin.revPerm)
      (fun j => RingMulticast.swap (s j.rev)) := by
  intro i d
  rw [← swap_swap d, arrivalCost_swap, arrivalCost_swap]
  exact hs i.rev _

private theorem socialCost_swap (c : Fin (n + 1) → ℝ) (s : Fin n → Direction) :
    (game fun e => c e.rev).toCostGame.socialCost (fun j => swap (s j.rev)) =
      (game c).toCostGame.socialCost s := by
  rw [socialCost_game, socialCost_game]
  refine sum_equiv Fin.revPerm (fun e => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_path_swap, Fin.revPerm_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by rwa [Fin.rev_rev]⟩⟩

/-- **The myopic sequential price of stability of the multicast game on rings is at most `4 / 3`**:
for all nonnegative edge costs there is an order of arrival such that every outcome of myopic
sequential play costs at most `4 / 3` of every network, however ties are broken. The ring has one
common target and one player at each other node. This proves Conjecture 6.5 of
[MamageishviliMihalakMontemezzani2018] for this normalized game. The reduction from rings with
several or no players at a node is not formalized. -/
theorem exists_forall_isMyopicOutcome_socialCost_le (hc : ∀ e, 0 ≤ c e) :
    ∃ π : Equiv.Perm (Fin n), ∀ s, IsMyopicOutcome c π s → ∀ s',
      (game c).toCostGame.socialCost s ≤ 4 / 3 * (game c).toCostGame.socialCost s' := by
  obtain ⟨o, ho⟩ := Finite.exists_max c
  suffices h : ∃ π : Equiv.Perm (Fin n), ∀ s, IsMyopicOutcome c π s →
      3 * (game c).toCostGame.socialCost s ≤ 4 * (∑ e, c e - c o) by
    obtain ⟨π, hπ⟩ := h
    refine ⟨π, fun s hs s' => ?_⟩
    linarith [hπ s hs, le_socialCost hc ho s']
  rcases (hc o).eq_or_lt with hco | hco
  · have h₀ (e : Fin (n + 1)) : c e = 0 := le_antisymm (hco ▸ ho e) (hc e)
    exact ⟨1, fun s _ => by simp [socialCost_game, h₀]⟩
  rcases le_total (∑ e ∈ Ioi o, c e) (∑ e ∈ Iio o, c e) with hor | hor
  · exact exists_order_of_oriented hc hco hor
  have hor' : ∑ e ∈ Ioi o.rev, c e.rev ≤ ∑ e ∈ Iio o.rev, c e.rev := by
    have h₁ : ∑ e ∈ Ioi o.rev, c e.rev = ∑ e ∈ Iio o, c e :=
      sum_equiv Fin.revPerm (fun e => by simp [Fin.rev_lt_iff]) fun _ _ => rfl
    have h₂ : ∑ e ∈ Iio o.rev, c e.rev = ∑ e ∈ Ioi o, c e :=
      sum_equiv Fin.revPerm (fun e => by simp [Fin.lt_rev_iff]) fun _ _ => rfl
    rwa [h₁, h₂]
  obtain ⟨π, hπ⟩ := exists_order_of_oriented (c := fun e => c e.rev) (fun e => hc _)
    (by simpa using hco) hor'
  refine ⟨π.trans Fin.revPerm, fun s hs => ?_⟩
  have hπ' : (π.trans Fin.revPerm).trans Fin.revPerm = π := by
    ext i
    simp
  have h := hπ _ (hπ' ▸ hs.swap)
  have hT : ∑ e : Fin (n + 1), c e.rev = ∑ e, c e := Equiv.sum_comp Fin.revPerm c
  rwa [socialCost_swap, hT, Fin.rev_rev] at h

/-- **The myopic sequential price of stability of the multicast game on rings is `4 / 3`**: this is
the least factor `r` such that every ring with nonnegative edge costs has an order of arrival whose
every outcome costs at most `r` times as much as every network. -/
theorem isLeast_four_thirds :
    IsLeast {r : ℝ | ∀ (n : ℕ) (c : Fin (n + 1) → ℝ), (∀ e, 0 ≤ c e) →
      ∃ π : Equiv.Perm (Fin n), ∀ s, IsMyopicOutcome c π s → ∀ s',
        (game c).toCostGame.socialCost s ≤ r * (game c).toCostGame.socialCost s'} (4 / 3) := by
  refine ⟨fun n c hc => exists_forall_isMyopicOutcome_socialCost_le hc, fun r hr => ?_⟩
  by_contra! hlt
  obtain ⟨c, hc, s', h⟩ := exists_forall_isMyopicOutcome_mul_lt hlt
  obtain ⟨π, hπ⟩ := hr 2 c fun e => (hc e).le
  obtain ⟨s, hs⟩ := exists_isMyopicOutcome c π
  exact (h π s hs).not_ge (hπ s hs s')

end Cslib.GameTheory.RingMulticast
