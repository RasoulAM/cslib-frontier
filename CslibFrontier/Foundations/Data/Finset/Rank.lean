/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine, Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Predecessor-count rank and ordered chunks on finite linearly ordered sets

This module extracts `Finset.orderedRank s x`, the number of elements in `s : Finset α` strictly
preceding `x`, together with strict monotonicity on `s`, the image identity
`s.image (orderedRank s) = Finset.range s.card` from `CslibFrontier.Foundations.Data.Finset.Lowest`,
and contiguous `k`-element chunking (`Finset.orderedChunkIndex`, `Finset.orderedChunk`).

## Main definitions

* `Finset.orderedRank`: number of elements in `s` strictly less than `x`.
* `Finset.orderedChunkIndex`, `Finset.orderedChunk`: contiguous `k`-element chunks indexed by
  `Finset.orderedRank W x / k`.

## Main results

* `Finset.orderedRank_mono`, `Finset.orderedRank_le_card`: monotonicity and cardinality bound for
  `orderedRank`.
* `Finset.orderedRank_strictMonoOn`: `orderedRank s` is strictly monotone on `s`.
* `Finset.orderedRank_eq_iff_disjoint_Ico`: equality of `orderedRank` values characterizes
  disjointness from `Set.Ico x y`.
* `Finset.image_orderedRank`: the image of `s` under `orderedRank s` is `Finset.range s.card`.
* `Cslib.ForMathlib.Finset.orderedRank_lt_card`: every member `x ∈ s` has
  `Finset.orderedRank s x < s.card`.
* `Cslib.ForMathlib.Finset.exists_orderedRank_eq`: every rank `r < s.card` is attained by
  `Finset.orderedRank s` on some `x ∈ s`.
* `Cslib.ForMathlib.Finset.card_filter_orderedRank`: filtering `s` by a decidable predicate on
  `Finset.orderedRank s` has the same cardinality as filtering `Finset.range s.card`.
* `Cslib.ForMathlib.Finset.sum_rank_le_sum_range_of_antitoneOn`: an antitone function of descending
  rank sums to at most its sum over all positions, even with ties.
* `Finset.mem_orderedChunk`, `Finset.mem_orderedChunk_self`,
  `Finset.mem_orderedChunk_of_between`, `Finset.orderedChunk_lt_of_index_lt`,
  `Finset.card_orderedChunk_le`: contiguous ordered-chunk properties and size bound.
* `Finset.sum_card_image_orderedChunkIndex_le`: virtual-row chunk count bound across pieces.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Number of elements in `s` strictly preceding `x`. -/
@[expose] def orderedRank (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card

/-- `orderedRank s` is monotone. -/
theorem orderedRank_mono (s : Finset α) : Monotone (orderedRank s) := fun _ _ hxy =>
  card_le_card fun _ hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩

/-- `orderedRank s x` is at most the cardinality of `s`. -/
theorem orderedRank_le_card (s : Finset α) (x : α) : orderedRank s x ≤ s.card :=
  card_filter_le _ _

/-- `orderedRank s` is strictly monotone on `s`. -/
theorem orderedRank_strictMonoOn (s : Finset α) : StrictMonoOn (orderedRank s) s := by
  intro x hx y _ hxy
  exact card_lt_card
    ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans hxy⟩,
     fun hsub => lt_irrefl x (mem_filter.1 (hsub (mem_filter.2 ⟨hx, hxy⟩))).2⟩

end Finset

namespace Cslib.ForMathlib.Finset

/-- Every element of `s` has `Finset.orderedRank` strictly below `s.card`. -/
theorem orderedRank_lt_card {α : Type*} [LinearOrder α] {s : Finset α} {x : α} (hx : x ∈ s) :
    s.orderedRank x < s.card :=
  _root_.Finset.card_lt_card ⟨_root_.Finset.filter_subset _ _,
    fun hsub => lt_irrefl x (_root_.Finset.mem_filter.mp (hsub hx)).2⟩

open _root_.Finset in
/-- Give each element the last zero-based position of its tie in descending order of `f`.
The sum of any antitone function of these ranks is at most its sum over all positions.
In a two-element set with equal scores, both ranks are `1`, so the comparison is
`g 1 + g 1 ≤ g 0 + g 1`. -/
theorem sum_rank_le_sum_range_of_antitoneOn {ι α β : Type*} [LinearOrder α] [AddCommMonoid β]
    [Preorder β] [AddLeftMono β] (s : Finset ι) (f : ι → α) {g : ℕ → β}
    (hg : AntitoneOn g (Set.Iio #s)) :
    ∑ i ∈ s, g (#{j ∈ s | f i ≤ f j} - 1) ≤ ∑ k ∈ range #s, g k := by
  classical
  induction s using _root_.Finset.induction_on_min_value f with
  | empty => simp
  | insert i s hi hmin ih =>
    have h : ∀ j ∈ insert i s, f i ≤ f j := by simpa using hmin
    rw [sum_insert hi, filter_true_of_mem h, card_insert_of_notMem hi, Nat.add_sub_cancel,
      sum_range_succ, add_comm]
    rw [card_insert_of_notMem hi] at hg
    refine add_le_add_left ((sum_le_sum fun j _ => ?_).trans
      (ih fun _ hk _ hl => hg (Nat.lt_succ_of_lt hk) (Nat.lt_succ_of_lt hl))) _
    -- Inserting a minimum can increase the ranks of elements tied with it.
    have hsub := Nat.sub_le_sub_right
      (card_le_card (filter_subset_filter (fun k => f j ≤ f k) (subset_insert i s))) 1
    have hb := Nat.sub_le_sub_right (card_filter_le (insert i s) (fun k => f j ≤ f k)) 1
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel] at hb
    exact hg (Nat.lt_succ_of_le (hsub.trans hb)) (Nat.lt_succ_of_le hb) hsub

end Cslib.ForMathlib.Finset

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Two elements have the same `orderedRank` in `s` iff `s` has no elements in `[x, y)`. -/
theorem orderedRank_eq_iff_disjoint_Ico {s : Finset α} {x y : α} (hxy : x ≤ y) :
    orderedRank s x = orderedRank s y ↔ Disjoint (s : Set α) (Set.Ico x y) := by
  have hsub : s.filter (· < x) ⊆ s.filter (· < y) := fun z hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩
  rw [Set.disjoint_left]
  constructor
  · intro hcard z hzs hzx
    have heq : s.filter (· < x) = s.filter (· < y) := eq_of_subset_of_card_le hsub hcard.ge
    have hzleft : z ∈ s.filter (· < x) := heq ▸ mem_filter.2 ⟨hzs, hzx.2⟩
    exact (not_lt_of_ge hzx.1) (mem_filter.1 hzleft).2
  · intro hdisj
    apply congrArg Finset.card
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hzs, hzx⟩ => ⟨hzs, lt_of_lt_of_le hzx hxy⟩, fun ⟨hzs, hzy⟩ =>
      ⟨hzs, by_contra fun hnot => hdisj hzs ⟨le_of_not_gt hnot, hzy⟩⟩⟩

/-- The image of `s` under `orderedRank s` equals `Finset.range s.card`. -/
theorem image_orderedRank (s : Finset α) : s.image (orderedRank s) = range s.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (Cslib.ForMathlib.Finset.orderedRank_lt_card hx)
  · rw [card_image_of_injOn (orderedRank_strictMonoOn s).injOn, card_range]

/-! ### Contiguous ordered chunks -/

/-- Chunk index `Finset.orderedRank W x / k` for chunk size `k`. When `k = 0`, every element
receives chunk index `0` because `· / 0 = 0` in `ℕ`. -/
@[expose] def orderedChunkIndex (W : Finset α) (k : ℕ) (x : α) : ℕ :=
  W.orderedRank x / k

/-- Contiguous `i`-th chunk of `W`, of size at most `k` when `0 < k`. At `k = 0`,
`orderedChunk W 0 0 = W` (even when `W` is nonempty) and `orderedChunk W 0 (i + 1) = ∅`. -/
@[expose] def orderedChunk (W : Finset α) (k i : ℕ) : Finset α :=
  W.filter fun x => orderedChunkIndex W k x = i

@[simp] theorem mem_orderedChunk {W : Finset α} {k i : ℕ} {x : α} :
    x ∈ orderedChunk W k i ↔ x ∈ W ∧ orderedChunkIndex W k x = i := by
  simp [orderedChunk]

private theorem orderedChunkIndex_mono (W : Finset α) (k : ℕ) :
    Monotone (orderedChunkIndex W k) :=
  fun _ _ hxy => Nat.div_le_div_right (orderedRank_mono W hxy)

theorem mem_orderedChunk_self {W : Finset α} (k : ℕ) {x : α} (hx : x ∈ W) :
    x ∈ orderedChunk W k (orderedChunkIndex W k x) :=
  mem_orderedChunk.mpr ⟨hx, rfl⟩

/-- Chunks are contiguous in the original order. -/
theorem mem_orderedChunk_of_between {W : Finset α} {k i : ℕ} {x y z : α}
    (hx : x ∈ orderedChunk W k i) (hz : z ∈ orderedChunk W k i) (hyW : y ∈ W)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ orderedChunk W k i := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hzid⟩ := mem_orderedChunk.mp hz
  have hlow := orderedChunkIndex_mono W k hxy
  have hhigh := orderedChunkIndex_mono W k hyz
  exact mem_orderedChunk.mpr ⟨hyW, by omega⟩

/-- Different chunks have ordered disjoint spans. -/
theorem orderedChunk_lt_of_index_lt {W : Finset α} {k i j : ℕ} {x y : α}
    (hx : x ∈ orderedChunk W k i) (hy : y ∈ orderedChunk W k j) (hij : i < j) : x < y := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hyid⟩ := mem_orderedChunk.mp hy
  by_contra hnot
  have := orderedChunkIndex_mono W k (le_of_not_gt hnot)
  omega

/-- Every chunk of positive chunk size `k` has cardinality at most `k`. -/
theorem card_orderedChunk_le (W : Finset α) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (orderedChunk W k i).card ≤ k := by
  classical
  have hsub :
      (orderedChunk W k i).image (orderedRank W) ⊆ Ico (i * k) ((i + 1) * k) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    have hid : orderedRank W x / k = i := (mem_orderedChunk.mp hx).2
    have hlo := Nat.div_mul_le_self (orderedRank W x) k
    have hhi := Nat.lt_mul_div_succ (orderedRank W x) hk
    rw [hid] at hlo hhi
    exact mem_Ico.mpr ⟨hlo, by simpa only [Nat.mul_comm] using hhi⟩
  have hinj : Set.InjOn (orderedRank W) (orderedChunk W k i) := fun x hx y hy hxy =>
    (orderedRank_strictMonoOn W).injOn (mem_orderedChunk.mp hx).1 (mem_orderedChunk.mp hy).1 hxy
  calc
    (orderedChunk W k i).card = ((orderedChunk W k i).image (orderedRank W)).card :=
      (card_image_of_injOn hinj).symm
    _ ≤ (Ico (i * k) ((i + 1) * k)).card := card_le_card hsub
    _ = k := by simp only [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private theorem card_image_orderedChunkIndex_le (W : Finset α) (k : ℕ) (M : Finset α) :
    (M.image (orderedChunkIndex W k)).card ≤ 1 + W.card / k := by
  classical
  have hsub : M.image (orderedChunkIndex W k) ⊆ range (W.card / k + 1) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    have hle : orderedRank W x / k ≤ W.card / k := Nat.div_le_div_right (orderedRank_le_card W x)
    change orderedRank W x / k < W.card / k + 1
    omega
  simpa only [card_range, Nat.add_comm] using card_le_card hsub

/-- Across a finite collection of pieces, chunk indices cost at most one per piece plus total
reference set sizes divided by the chunk size. -/
theorem sum_card_image_orderedChunkIndex_le {ι : Type*}
    (V : Finset ι) (W M : ι → Finset α) (k : ℕ) :
    (∑ v ∈ V, ((M v).image (orderedChunkIndex (W v) k)).card) ≤
      V.card + (∑ v ∈ V, (W v).card) / k := by
  calc
    _ ≤ ∑ v ∈ V, (1 + (W v).card / k) :=
      sum_le_sum fun v _ => card_image_orderedChunkIndex_le (W v) k (M v)
    _ = V.card + ∑ v ∈ V, (W v).card / k := by
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left (Nat.sum_div_le_sum_div V (fun v => (W v).card) k) _

end Finset

namespace Cslib.ForMathlib.Finset

/-- Every rank `r < s.card` is attained by `Finset.orderedRank s` on some `x ∈ s`. -/
theorem exists_orderedRank_eq {α : Type*} [LinearOrder α] {s : Finset α} {r : ℕ}
    (hr : r < s.card) :
    ∃ x ∈ s, s.orderedRank x = r := by
  have hm : r ∈ _root_.Finset.range s.card := _root_.Finset.mem_range.mpr hr
  rwa [← _root_.Finset.image_orderedRank s, _root_.Finset.mem_image] at hm

/-- Filtering `s` by a decidable predicate on `Finset.orderedRank s` has the same cardinality as
filtering `Finset.range s.card` by that predicate. -/
theorem card_filter_orderedRank {α : Type*} [LinearOrder α] (s : Finset α)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter fun x => p (s.orderedRank x)).card =
      ((_root_.Finset.range s.card).filter p).card := by
  have himg : (s.filter fun x => p (s.orderedRank x)).image s.orderedRank =
      (_root_.Finset.range s.card).filter p := by
    ext r
    rw [_root_.Finset.mem_image, _root_.Finset.mem_filter,
      ← _root_.Finset.image_orderedRank s, _root_.Finset.mem_image]
    refine ⟨fun ⟨x, hxf, hr⟩ => ?_, fun ⟨⟨x, hx, hr⟩, hp⟩ => ?_⟩
    · obtain ⟨hx, hp⟩ := _root_.Finset.mem_filter.mp hxf
      exact ⟨⟨x, hx, hr⟩, by rwa [← hr]⟩
    · exact ⟨x, _root_.Finset.mem_filter.mpr ⟨hx, by rwa [hr]⟩, hr⟩
  rw [← himg, _root_.Finset.card_image_of_injOn]
  exact fun x hx y hy hxy => (_root_.Finset.orderedRank_strictMonoOn s).injOn
    (_root_.Finset.mem_filter.mp hx).1 (_root_.Finset.mem_filter.mp hy).1 hxy

end Cslib.ForMathlib.Finset
