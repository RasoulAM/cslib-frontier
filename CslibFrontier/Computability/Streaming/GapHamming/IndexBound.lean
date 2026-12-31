/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary one-way `INDEX` compression lower bound

This module proves the general-error one-way communication lower bound for `INDEX_ℓ`
(`Cslib.Streaming.oneWay_index_lower_bound_exp`), decoupled from `Streaming.*`: for any
`0 ≤ η ≤ 1 / 2`, any deterministic encoder/decoder pair `(enc : BitString ℓ → BitString b,
dec : BitString b → BitString ℓ)` whose average coordinate Hamming mismatch over
`(x, i) ∈ {0, 1}^ℓ × Fin ℓ` is at most `1 / 2 - 2 * η` satisfies
`2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.

The decoder gives a family of at most `2 ^ b` predictions. Markov averaging gives a lower
bound on the number of strings with decoding mismatch at most `(1 / 2 - η) * ℓ`. The covering
bound `Cslib.BitString.card_le_of_agreement_cover` gives the matching upper estimate.
This directly supports constant error `δ = 1 / 3` without repetition amplification.

## Main results

* `Cslib.Streaming.oneWay_index_lower_bound_exp`: deterministic one-way `INDEX_ℓ` with average
  error at most `1 / 2 - 2 * η` satisfies `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.
-/

public section

namespace Cslib.Streaming

open Finset
open scoped BigOperators

private theorem card_good_ge_of_avg_hamming_le {ℓ b : ℕ} {η : ℝ} (hℓ : 0 < ℓ) (hη0 : 0 ≤ η)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * 2 ^ ℓ ≤
      (#(univ.filter fun x : BitString ℓ =>
        (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ) : ℝ) := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  let B : Finset (BitString ℓ) :=
    univ.filter fun x => (1 / 2 - η) * ℓ < (hammingDist x (dec (enc x)) : ℝ)
  have hGB : (#G : ℝ) + (#B : ℝ) = 2 ^ ℓ := by
    have hdisj : Disjoint G B := disjoint_filter.2 fun _ _ h1 h2 => by linarith
    have hunion : G ∪ B = univ := by
      ext x
      simp only [G, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hnat : #G + #B = 2 ^ ℓ := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    exact_mod_cast hnat
  have hB_le : (1 / 2 - η) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * 2 ^ ℓ := by
    have hsum : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤
        ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) := by
      calc ((1 / 2 - η) * ℓ) * (#B : ℝ)
          = ∑ _x ∈ B, (1 / 2 - η) * ℓ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) :=
          sum_le_sum fun x hx => le_of_lt (mem_filter.1 hx).2
    have hsum2 : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ :=
      hsum.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans herr)
    nlinarith
  have h1 : (1 / 2 - η) * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) + (1 / 2 - 2 * η) * 2 ^ ℓ := by
    nlinarith [hGB, hB_le]
  have h2 : η * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) := by linarith
  have h3 : (1 / 2 - η) * (#G : ℝ) ≤ (1 / 2) * (#G : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) #G]
  linarith

/-- **General-error one-way `INDEX` lower bound**: for any `0 ≤ η ≤ 1 / 2`, if a deterministic
encoder/decoder pair `(enc : BitString ℓ → BitString b, dec : BitString b → BitString ℓ)` has
average coordinate mismatch at most `1 / 2 - 2 * η`, then
`2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`. -/
theorem oneWay_index_lower_bound_exp {ℓ b : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero, mul_one]
    cast_linarith [Nat.one_le_two_pow (n := b)]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  have hG_lo : 2 * η * 2 ^ ℓ ≤ (#G : ℝ) := card_good_ge_of_avg_hamming_le hℓ hη0 enc dec herr
  have hG_hi : (#G : ℝ) ≤ 2 ^ b * (2 ^ ℓ * Real.exp (-(2 * η ^ 2 * ℓ))) := by
    let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    have hexp_eq : 2 * (η * ℓ) ^ 2 / (ℓ : ℝ) = 2 * η ^ 2 * ℓ := by field_simp
    have h := BitString.card_le_of_agreement_cover univ dec (t := η * ℓ)
      (by positivity) (A := G)
    simp only [card_univ, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, hexp_eq] at h
    apply h
    intro x hx
    refine ⟨enc x, mem_univ _, ?_⟩
    have hx' := (mem_filter.mp hx).2
    have ha := card_filter_eq_add_hammingDist (dec (enc x)) x
    rw [hammingDist_comm, Fintype.card_fin] at ha
    cast_linarith [ha]
  rcases hη0.eq_or_lt with rfl | hηpos
  · simp only [mul_zero, zero_mul]
    positivity
  · have hG := hG_lo.trans hG_hi
    real_log [hG]

end Cslib.Streaming
