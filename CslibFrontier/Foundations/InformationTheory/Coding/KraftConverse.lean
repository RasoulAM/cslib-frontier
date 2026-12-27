/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kraft's converse for infinite codes

Kraft's inequality (Mathlib's `InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`)
says that the word lengths of a prefix code over an alphabet with `r` letters satisfy
`∑ r^(-ℓ) ≤ 1`. This module proves the converse for an infinite sequence of lengths `ℓ`: if
every partial sum of `r^(-ℓ m)` is at most `1`, then there is an injective sequence `κ` of words
with `|κ n| = ℓ n` whose image is a prefix code
(`Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq`).

The construction is the canonical one. Order the indices by length, then by index; under the
Kraft condition only finitely many indices precede a given one. Then `κ n` is the base-`r`
representation, with `ℓ n` digits, of `a n = ∑ r^(ℓ n - ℓ m)` over the indices `m` preceding `n`.
The bound `a n < r^(ℓ n)` is the Kraft condition, and if `m` precedes `n`, the first `ℓ m` digits
of `κ n` represent a number of at least `a m + 1`.

## Main results

* `Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq`: Kraft's converse
  for infinite codes.

## References

* [L. G. Kraft, *A device for quantizing, grouping, and coding amplitude-modulated
  pulses*][Kraft1949]
-/

public section

namespace Cslib.ForMathlib.InformationTheory

open _root_.InformationTheory

variable {α : Type*}

/-- The value of a word read as a base-`r` numeral, most significant digit first, with digit
values given by `e`. -/
private def numeral (r : ℕ) (e : α → ℕ) (w : List α) : ℕ :=
  w.foldl (fun c x => c * r + e x) 0

private theorem foldl_numeral (r : ℕ) (e : α → ℕ) (c : ℕ) (t : List α) :
    t.foldl (fun c x => c * r + e x) c = c * r ^ t.length + numeral r e t := by
  induction t generalizing c with
  | nil => simp [numeral]
  | cons x t ih =>
    simp only [List.foldl_cons, numeral, List.length_cons] at ih ⊢
    rw [ih, ih (0 * r + e x)]
    ring

private theorem numeral_append (r : ℕ) (e : α → ℕ) (u t : List α) :
    numeral r e (u ++ t) = numeral r e u * r ^ t.length + numeral r e t := by
  rw [numeral, List.foldl_append, foldl_numeral]
  rfl

private theorem numeral_lt (r : ℕ) (e : α → ℕ) (he : ∀ x, e x < r) (t : List α) :
    numeral r e t < r ^ t.length := by
  induction t using List.reverseRecOn with
  | nil => simp [numeral]
  | append_singleton t x ih =>
    have hx : numeral r e [x] = e x := by simp [numeral]
    rw [numeral_append, hx, List.length_append, List.length_singleton, pow_one, pow_succ]
    have := he x
    nlinarith

/-- Every number below `r ^ L` is the numeral of a word of length `L`. -/
private theorem exists_numeral_eq [Fintype α] (e : α ≃ Fin (Fintype.card α)) :
    ∀ L a, a < Fintype.card α ^ L →
      ∃ w : List α, w.length = L ∧ numeral (Fintype.card α) (fun x => e x) w = a
  | 0, a, ha => ⟨[], rfl, by simp_all [numeral]⟩
  | L + 1, a, ha => by
    have hr : 0 < Fintype.card α := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
      · simp [h] at ha
      · exact h
    obtain ⟨w, hw, hwa⟩ := exists_numeral_eq e L (a / Fintype.card α)
      (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at ha))
    refine ⟨w ++ [e.symm ⟨a % Fintype.card α, Nat.mod_lt _ hr⟩], by simp [hw], ?_⟩
    rw [numeral_append, hwa]
    simp [numeral, Nat.div_add_mod']

variable [Fintype α] {ℓ : ℕ → ℕ}

/-- Under the Kraft condition every finite set of indices has Kraft sum at most `1`. -/
private theorem sum_le_one_of_kraft
    (hK : ∀ n, ∑ m ∈ Finset.range n, (1 / (Fintype.card α : ℝ)) ^ ℓ m ≤ 1) (S : Finset ℕ) :
    ∑ m ∈ S, (1 / (Fintype.card α : ℝ)) ^ ℓ m ≤ 1 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))) fun _ _ _ => by positivity) (hK _)

/-- Under the Kraft condition only finitely many indices have length at most `L`. -/
private theorem finite_setOf_le_of_kraft [Nonempty α]
    (hK : ∀ n, ∑ m ∈ Finset.range n, (1 / (Fintype.card α : ℝ)) ^ ℓ m ≤ 1) (L : ℕ) :
    {m | ℓ m ≤ L}.Finite := by
  by_contra h
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq h (Fintype.card α ^ L + 1)
  have hr : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hx : 1 / (Fintype.card α : ℝ) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hr
  have hle : ∑ _m ∈ S, (1 / (Fintype.card α : ℝ)) ^ L ≤ 1 :=
    le_trans (Finset.sum_le_sum fun m hm => pow_le_pow_of_le_one (by positivity) hx (hS hm))
      (sum_le_one_of_kraft hK S)
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
  have : (Fintype.card α : ℝ) ^ L * (1 / (Fintype.card α : ℝ)) ^ L = 1 := by
    rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  push_cast at hle
  nlinarith [pow_pos (show (0 : ℝ) < 1 / Fintype.card α by positivity) L]

/-- The canonical code: if the indices are totally ordered by `before`, compatibly with the
lengths, and the numbers `a n < r ^ ℓ n` leave room for the earlier indices, then the `ℓ n`-digit
numerals of `a n` form an injective sequence whose image is a prefix code. -/
private theorem exists_code_of_gap (before : ℕ → ℕ → Prop)
    (htri : ∀ m n, m ≠ n → before m n ∨ before n m) (hle : ∀ m n, before m n → ℓ m ≤ ℓ n)
    (a : ℕ → ℕ) (ha : ∀ n, a n < Fintype.card α ^ ℓ n)
    (hgap : ∀ m n, before m n → Fintype.card α ^ (ℓ n - ℓ m) * (a m + 1) ≤ a n) :
    ∃ κ : ℕ → List α, Function.Injective κ ∧ IsPrefixFree (Set.range κ) ∧
      ∀ n, (κ n).length = ℓ n := by
  set r := Fintype.card α
  let e := Fintype.equivFin α
  choose κ hκl hκa using fun n => exists_numeral_eq e (ℓ n) (a n) (ha n)
  have key : ∀ m n, before m n → ¬ κ m <+: κ n := by
    rintro m n hmn ⟨t, ht⟩
    have hlen : t.length = ℓ n - ℓ m := by
      have := congrArg List.length ht
      rw [List.length_append, hκl, hκl] at this
      omega
    have hval := congrArg (numeral r fun x => (e x : ℕ)) ht
    rw [numeral_append, hκa, hκa, hlen] at hval
    have hlt := numeral_lt r (fun x => (e x : ℕ)) (fun x => (e x).isLt) t
    rw [hlen] at hlt
    have := hgap m n hmn
    nlinarith
  refine ⟨κ, fun m n h => ?_, ?_, hκl⟩
  · by_contra hne
    rcases htri m n hne with hmn | hnm
    · exact key m n hmn (h ▸ List.prefix_refl _)
    · exact key n m hnm (h ▸ List.prefix_refl _)
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hp
    by_cases hmn : m = n
    · rw [hmn]
    rcases htri m n hmn with h | h
    · exact absurd hp (key m n h)
    · refine hp.eq_of_length (le_antisymm hp.length_le ?_)
      rw [hκl, hκl]
      exact hle n m h


/-- **Kraft's converse for infinite codes.** If every partial sum of `r^(-ℓ m)` is at most `1`,
where `r = |α|`, then there is an injective sequence `κ` of words over `α` with `|κ n| = ℓ n`
whose image is a prefix code. -/
theorem exists_injective_isPrefixFree_length_eq [Nonempty α]
    (hK : ∀ n, ∑ m ∈ Finset.range n, (1 / (Fintype.card α : ℝ)) ^ ℓ m ≤ 1) :
    ∃ κ : ℕ → List α, Function.Injective κ ∧ IsPrefixFree (Set.range κ) ∧
      ∀ n, (κ n).length = ℓ n := by
  set r := Fintype.card α with hr_def
  have hr : 0 < r := Fintype.card_pos
  -- the indices are ordered by length, then by index
  let before : ℕ → ℕ → Prop := fun m n => ℓ m < ℓ n ∨ (ℓ m = ℓ n ∧ m < n)
  have hfin : ∀ n, {m | before m n}.Finite := fun n =>
    (finite_setOf_le_of_kraft hK (ℓ n)).subset fun m (hm : before m n) =>
      show ℓ m ≤ ℓ n by rcases hm with h | h <;> omega
  let B : ℕ → Finset ℕ := fun n => (hfin n).toFinset
  have hB : ∀ {m n}, m ∈ B n ↔ before m n := Set.Finite.mem_toFinset _
  let a : ℕ → ℕ := fun n => ∑ m ∈ B n, r ^ (ℓ n - ℓ m)
  have hins : ∀ m n, ℓ m ≤ ℓ n →
      ∑ k ∈ insert m (B m), r ^ (ℓ n - ℓ k) = r ^ (ℓ n - ℓ m) * (a m + 1) := by
    intro m n hmn
    rw [Finset.sum_insert (fun h => by have := hB.1 h; omega), mul_add, mul_one, add_comm,
      Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
    have := hB.1 hk
    rw [← pow_add]
    congr 1
    omega
  -- the Kraft condition, scaled by `r ^ ℓ n`
  have ha : ∀ n, a n < r ^ ℓ n := by
    intro n
    have hsc : ((a n + 1 : ℕ) : ℝ) = (r : ℝ) ^ ℓ n *
        ∑ k ∈ insert n (B n), (1 / (r : ℝ)) ^ ℓ k := by
      have h := hins n n le_rfl
      rw [Nat.sub_self, pow_zero, one_mul] at h
      rw [← h, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk : ℓ k ≤ ℓ n := by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact le_rfl
        · have := hB.1 hk; omega
      rw [pow_sub₀ _ (by positivity) hk, one_div, inv_pow]
    have : ((a n + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ ℓ n := by
      rw [hsc]
      exact mul_le_of_le_one_right (by positivity) (sum_le_one_of_kraft hK _)
    exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast this)
  -- the numbers `a n` leave room for all words of the earlier indices
  have hgap : ∀ m n, before m n → r ^ (ℓ n - ℓ m) * (a m + 1) ≤ a n := by
    intro m n hmn
    rw [← hins m n (by rcases hmn with h | h <;> omega)]
    refine Finset.sum_le_sum_of_subset fun k hk => hB.2 ?_
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hmn
    · have := hB.1 hk
      rcases hmn with h | h <;> rcases this with h' | h' <;> omega
  have htri : ∀ m n, m ≠ n → before m n ∨ before n m := fun m n h => by
    simp only [before]
    omega
  exact exists_code_of_gap before htri (fun m n h => by rcases h with h | h <;> omega) a ha hgap

end Cslib.ForMathlib.InformationTheory
