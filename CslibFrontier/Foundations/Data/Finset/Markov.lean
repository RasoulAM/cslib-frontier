/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov's inequality for finite sums

If a nonnegative function `f` on a finite set `s` is at least `m` on `{x ∈ s | p x}`, then `m`
times the cardinality of that subset is at most `∑ x ∈ s, f x`
(`Finset.mul_card_filter_le_sum`, `Finset.card_filter_mul_le_sum`).

## Main results

* `Finset.mul_card_filter_le_sum`: `m * #{x ∈ s | p x} ≤ ∑ x ∈ s, f x` for `f : α → ℕ`.
* `Finset.card_filter_mul_le_sum`: `(#{x ∈ s | p x} : R) * m ≤ ∑ x ∈ s, f x` for `0 ≤ f x`.
* `Finset.card_filter_le_card_filter_mul_le`: few draws retain many members of a sparse set.
* `Cslib.ForMathlib.Finset.card_filter_le_ge_half_of_expect_le`: Markov's half-set lemma for
  `Finset.expect`.
-/

public section

open scoped BigOperators

namespace Finset

variable {α : Type*}

/-- **Markov's inequality** for a nonnegative `Finset` sum: if `0 ≤ f x` on `s` and `m ≤ f x`
whenever `x ∈ s` satisfies `p x`, then `#{x ∈ s | p x} * m ≤ ∑ x ∈ s, f x`. -/
theorem card_filter_mul_le_sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → R) {m : R}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hm : ∀ x ∈ s, p x → m ≤ f x) :
    (#{x ∈ s | p x} : R) * m ≤ ∑ x ∈ s, f x := by
  rw [← nsmul_eq_mul]
  exact ((s.filter p).card_nsmul_le_sum f m fun x hx =>
    hm x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset p s) fun x hx _ => hf x hx)

/-- **Markov's inequality** for a `Finset` sum: if `m ≤ f x` whenever `x ∈ s` satisfies `p x`,
then `m * #{x ∈ s | p x} ≤ ∑ x ∈ s, f x`. -/
theorem mul_card_filter_le_sum (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℕ)
    {m : ℕ} (hm : ∀ x ∈ s, p x → m ≤ f x) :
    m * #{x ∈ s | p x} ≤ ∑ x ∈ s, f x :=
  Nat.mul_comm _ _ ▸ s.card_filter_mul_le_sum p f (fun _ _ => Nat.zero_le _) hm

/-- **Few draws retain many members of a sparse set** (Markov's inequality). Let every member
`w ≠ x` of `D` be retained on at most a `p` fraction of the draws in `S`. Then at most a
`(1 + p #D) / K` fraction of the draws retain `K > 0` members of `D`. The vertex `x` itself
contributes at most one per draw. -/
theorem card_filter_le_card_filter_mul_le {V ι R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (X : ι → V → Prop) [∀ s v, Decidable (X s v)]
    (S : Finset ι) (D : Finset V) (x : V) {p : R} (hp : 0 ≤ p)
    (hpair : ∀ w ∈ D, w ≠ x → (#{s ∈ S | X s w} : R) ≤ p * #S) (K : ℕ) :
    (#{s ∈ S | K ≤ #{w ∈ D | X s w}} : R) * K ≤ #S * (1 + p * #D) := by
  classical
  have hMarkov : (#{s ∈ S | K ≤ #{w ∈ D | X s w}} : R) * K ≤ ∑ s ∈ S, (#{w ∈ D | X s w} : R) :=
    card_filter_mul_le_sum S _ _ (fun _ _ => Nat.cast_nonneg _) fun s _ hs => Nat.mono_cast hs
  have hswap : ∑ s ∈ S, (#{w ∈ D | X s w} : R) = ∑ w ∈ D, (#{s ∈ S | X s w} : R) := by
    simp only [natCast_card_filter]
    exact sum_comm
  have hterm : ∀ w ∈ D, (#{s ∈ S | X s w} : R) ≤ (if x = w then (#S : R) else 0) + p * #S := by
    intro w hw
    split_ifs with hxw
    · exact (Nat.mono_cast (card_filter_le _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hp (Nat.cast_nonneg _)))
    · simpa only [zero_add] using hpair w hw (Ne.symm hxw)
  have hle : (if x ∈ D then (#S : R) else 0) ≤ #S := by
    split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
  calc (#{s ∈ S | K ≤ #{w ∈ D | X s w}} : R) * K
      ≤ ∑ w ∈ D, ((if x = w then (#S : R) else 0) + p * #S) :=
        hMarkov.trans (hswap ▸ sum_le_sum hterm)
    _ = (if x ∈ D then (#S : R) else 0) + #D * (p * #S) := by
        rw [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
    _ ≤ #S + #D * (p * #S) := add_le_add hle le_rfl
    _ = #S * (1 + p * #D) := by
        rw [mul_add, mul_one, mul_left_comm (#D : R), mul_comm (#D : R), mul_left_comm]

end Finset

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Markov's half-set lemma for `Finset.expect`: if `0 ≤ f` on `s` and
`𝔼 i ∈ s, f i ≤ (1 / 2) * c`, then at least half of `s` satisfies `f i ≤ c`. -/
theorem card_filter_le_ge_half_of_expect_le {ι R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, 0 ≤ f i) {c : R} (havg : 𝔼 i ∈ s, f i ≤ (1 / 2 : R) * c)
    [DecidablePred fun i => f i ≤ c] :
    (1 / 2 : R) * (s.card : R) ≤ ((s.filter fun i => f i ≤ c).card : R) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hnn : 0 ≤ 𝔼 i ∈ s, f i := expect_nonneg hf
  have hc : 0 ≤ c := by linarith
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hsum0 : ∑ i ∈ s, f i = 0 := by
      rw [Finset.expect_eq_sum_div_card, mul_zero,
        div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), zero_mul] at havg
      exact le_antisymm havg (sum_nonneg hf)
    have hfilt : s.filter (fun i => f i ≤ 0) = s :=
      filter_true_of_mem fun i hi => ((sum_eq_zero_iff_of_nonneg hf).mp hsum0 i hi).le
    rw [hfilt]
    linarith [Nat.cast_nonneg (α := R) s.card]
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)] at havg
  have hmark := Finset.card_filter_mul_le_sum s (fun i => ¬f i ≤ c) f hf
    (fun _ _ h => (lt_of_not_ge h).le)
  have hbad : ((s.filter fun i => ¬f i ≤ c).card : R) ≤ (1 / 2 : R) * (s.card : R) :=
    le_of_mul_le_mul_right ((hmark.trans havg).trans_eq (by ring)) hc_pos
  have hsplit : ((s.filter fun i => f i ≤ c).card : R) +
      ((s.filter fun i => ¬f i ≤ c).card : R) = (s.card : R) := by
    exact_mod_cast s.card_filter_add_card_filter_not (fun i => f i ≤ c)
  linarith only [hbad, hsplit]

end Cslib.ForMathlib.Finset
