/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicDefiningSet
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Algebra.DFT
import CslibFrontier.Foundations.Data.Code.CoveringRadiusBounds
import CslibFrontier.Foundations.Data.Code.Linear
import Mathlib.Algebra.CharP.CharAndCard

/-!
# The Golay codes as cyclic codes

The BCH bound gives 5 and 4 for the minimum distances of the cyclic Golay codes of lengths 23 and
11. The true values are 7 and 5. For each nonzero `s`, one of `α ^ s` and `α ^ (-s)` is a root of
the code. So a codeword has the same correlation with each of its cyclic shifts, and this restricts
its weight modulo 4 or 3. That excludes the weights 5 and 6, and the weight 4.

## Main results

* `Cslib.Code.finrank_and_minDist_binaryGolay_cyclic`: the binary code has parameters `[23, 12, 7]`
  and is perfect.
* `Cslib.Code.finrank_and_minDist_ternaryGolay_cyclic`: the ternary code has parameters `[11, 6, 5]`
  and is perfect.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Examples 8.12 and 8.13, pp. 255–256.
-/

public section

namespace Cslib.Code

open BerlekampMasseyBCHForney Finset Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} {α : E}

/-- **Correlation of a word with its shifts.** If for each nonzero exponent `s` the word vanishes at
`α ^ s` or at `α ^ (-s)`, then its correlation with each of its cyclic shifts is the same: `n` times
it is the square of the sum of the entries. -/
private theorem natCast_mul_sum_mul_shift [NeZero n] (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) (d : Fin n) :
    (n : F) * ∑ i, c i * c (i + d) = (∑ i, c i) ^ 2 := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  let a : Fin n → E := fun i => algebraMap F E (c i)
  have he (j : Fin n) : dft α a j = ∑ i, algebraMap F E (c i) * (α ^ j.val) ^ i.val := by
    simp only [dft, a, ← pow_mul, mul_comm]
  -- The transform of the correlation vanishes except at zero.
  have hz (j : Fin n) : dft α (cyclicConv a fun i => a (-i)) j =
      if j = 0 then (∑ i, a i) ^ 2 else 0 := by
    rw [dft_cyclicConv hp.pow_eq_one, dft_comp_neg hp.pow_eq_one]
    split_ifs with h
    · subst h
      simp [dft, sq]
    · have hj : 0 < j.val := Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
      have hv : (-j : Fin n).val = n - j.val := by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
      rw [he, he, hv]
      rcases hc j.val hj j.isLt with h | h <;> simp [h]
  have h := dft_dft_neg hp.isPrincipalRoot (cyclicConv a fun i => a (-i)) (-d)
  apply (algebraMap F E).injective
  simp only [map_mul, map_natCast, map_sum, map_pow]
  rw [dft] at h
  simp only [hz, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
  simpa [cyclicConv, a] using h.symm

/-- Summed over all shifts `d`, the number of `i` with `p i` and `p (i + d)` is the square of the
number of `i` with `p i`. -/
private theorem sum_card_filter_add [NeZero n] (p : Fin n → Prop) [DecidablePred p] :
    ∑ d, #{i | p i ∧ p (i + d)} = #{i | p i} ^ 2 := by
  simp only [card_filter]
  rw [sum_comm, sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i) fun j => (if p i then 1 else 0) * if p j then 1 else 0]
  refine sum_congr rfl fun d _ => ?_
  by_cases hi : p i
  · simp only [hi, true_and, ite_true, one_mul]
    rfl
  · simp [hi]

/-- Let `f` be an even function on the residues modulo an odd number. If all values have the parity
of `f 0`, then the sum is `n * f 0` modulo 4. -/
private theorem sum_modEq_four [NeZero n] (hn : Odd n) {f : Fin n → ℕ} (hneg : ∀ d, f (-d) = f d)
    (hf : ∀ d, f d ≡ f 0 [MOD 2]) : ∑ d, f d ≡ n * f 0 [MOD 4] := by
  have h0 : ∑ d, ((f d : ZMod 4) - f 0) = 0 := by
    refine sum_involution (fun d _ => -d) (fun d _ => ?_) (fun d _ h hd => h ?_)
      (fun d _ => mem_univ _) fun d _ => neg_neg d
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp (hf d).symm)
      have h := congrArg (Int.cast : ℤ → ZMod 4) hk
      push_cast at h
      rw [hneg, h, ← two_mul, ← mul_assoc, show (2 * 2 : ZMod 4) = 0 from by decide, zero_mul]
    · have h2 := congrArg Fin.val hd
      have := d.isLt
      rw [Fin.val_neg'] at h2
      obtain ⟨k, hk⟩ := hn
      have : d = 0 := by
        rcases Nat.eq_zero_or_pos d.val with h3 | h3
        · exact Fin.ext (by simpa using h3)
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          omega
      rw [this, sub_self]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simpa [sub_eq_zero] using h0

/-- For a binary word of odd length `n` that vanishes at `α ^ s` or at `α ^ (-s)` for each nonzero
exponent `s`, the weight `w` satisfies `w ^ 2 ≡ n * w` modulo 4. The number of pairs of ones at
distance `d` has the parity of `w`, and the distances `d` and `-d` have the same number. -/
private theorem hammingNorm_sq_modEq [Fintype F] [DecidableEq F] (hF : Fintype.card F = 2)
    (hn : Odd n) (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) :
    hammingNorm c ^ 2 ≡ n * hammingNorm c [MOD 4] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : CharP F 2 := charP_of_card_eq_prime hF
  have h1 (x : F) : x = if x ≠ 0 then 1 else 0 := by
    split_ifs with h
    · simpa [hF] using FiniteField.pow_card_sub_one_eq_one x h
    · exact not_not.mp h
  have hcorr (d : Fin n) : ((#{i | c i ≠ 0 ∧ c (i + d) ≠ 0} : ℕ) : F) = (∑ i, c i) ^ 2 := by
    rw [← natCast_mul_sum_mul_shift hα c hc d, (CharP.cast_eq_iff_mod_eq F 2 (b := 1)).mpr
      (Nat.odd_iff.mp hn), Nat.cast_one, one_mul, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [h1 (c i), h1 (c (i + d))]
    by_cases hi : c i = 0 <;> by_cases hj : c (i + d) = 0 <;> simp [hi, hj]
  have h := sum_modEq_four hn (f := fun d => #{i | c i ≠ 0 ∧ c (i + d) ≠ 0}) (fun d => ?_)
    fun d => (CharP.cast_eq_iff_mod_eq F 2).mp ((hcorr d).trans (hcorr 0).symm)
  · rw [sum_card_filter_add fun i => c i ≠ 0] at h
    simpa [hammingNorm] using h
  · refine card_bij (fun i _ => i + -d) (fun i hi => ?_) (fun i _ j _ h => add_right_cancel h)
      fun i hi => ⟨i + d, ?_, by simp⟩
    · simpa [and_comm] using hi
    · simpa [and_comm] using hi

/-- For a ternary word of length `n` that vanishes at `α ^ s` or at `α ^ (-s)` for each nonzero
exponent `s`, the product of `n` and the weight is a square modulo 3. -/
private theorem hammingNorm_modEq_three [Fintype F] [DecidableEq F] (hF : Fintype.card F = 3)
    [NeZero n] (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) :
    n * hammingNorm c ≡ 0 [MOD 3] ∨ n * hammingNorm c ≡ 1 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP F 3 := charP_of_card_eq_prime hF
  have h1 (x : F) (h : x ≠ 0) : x ^ 2 = 1 := by
    simpa [hF] using FiniteField.pow_card_sub_one_eq_one x h
  have h := natCast_mul_sum_mul_shift hα c hc 0
  have e : ∑ i, c i * c (i + 0) = ((hammingNorm c : ℕ) : F) := by
    rw [hammingNorm, card_filter]; push_cast
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    · simp [hi, ← sq, h1 _ hi]
  rw [e, ← Nat.cast_mul] at h
  by_cases h0 : ∑ i, c i = 0
  · left
    rw [h0, zero_pow two_ne_zero] at h
    exact (CharP.cast_eq_iff_mod_eq F 3).mp (by simpa using h)
  · right
    rw [h1 _ h0] at h
    exact (CharP.cast_eq_iff_mod_eq F 3).mp (by simpa using h)

section Golay
variable [Fintype F] [DecidableEq F] [DecidableEq E]

omit [DecidableEq F] in
/-- If the closure of `{1}` contains `s` or `-s` for each nonzero exponent `s`, then the words of
the code satisfy the assumption on the roots in `natCast_mul_sum_mul_shift`. -/
private theorem vanish_or_vanish (hα : orderOf α = n)
    (hcl : ∀ s < n, 0 < s →
      s ∈ cosetClosure (Fintype.card F) n {1} ∨ n - s ∈ cosetClosure (Fintype.card F) n {1})
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n (rootGenerator F (({1} : Finset ℕ).image (α ^ ·))))
    (s : ℕ) (h0 : 0 < s) (hs : s < n) : ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0 :=
  have h1 : α ^ n = 1 := hα ▸ pow_orderOf_eq_one α
  (hcl s hs h0).imp (sum_mul_pow_eq_zero_of_mem_cosetClosure h1 hc)
    (sum_mul_pow_eq_zero_of_mem_cosetClosure h1 hc)

private theorem seven_le_hammingNorm (hF : Fintype.card F = 2) (hα : orderOf α = 23)
    {c : Fin 23 → F}
    (hc : c ∈ cyclicCodeOfGen 23 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))) (h0 : c ≠ 0) :
    7 ≤ hammingNorm c := by
  have h5 : 5 ≤ hammingNorm c := by
    exact_mod_cast (le_minDist_iff_hammingNorm _).mp
      (le_minDist_cyclicCodeOfGen_rootGenerator F hα {1} 1 (a := 1) (δ := 5) (by decide)
        (by rw [hF]; decide +kernel)) c hc h0
  have hm := hammingNorm_sq_modEq hF (by decide) hα c
    (vanish_or_vanish hα (by rw [hF]; decide +kernel) hc)
  by_contra h
  have : hammingNorm c = 5 ∨ hammingNorm c = 6 := by omega
  rcases this with h | h <;> rw [h] at hm <;> exact absurd hm (by decide)

private theorem five_le_hammingNorm (hF : Fintype.card F = 3) (hα : orderOf α = 11)
    {c : Fin 11 → F}
    (hc : c ∈ cyclicCodeOfGen 11 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))) (h0 : c ≠ 0) :
    5 ≤ hammingNorm c := by
  have h4 : 4 ≤ hammingNorm c := by
    exact_mod_cast (le_minDist_iff_hammingNorm _).mp
      (le_minDist_cyclicCodeOfGen_rootGenerator F hα {1} 3 (a := 1) (δ := 4) (by decide)
        (by rw [hF]; decide +kernel)) c hc h0
  have hm := hammingNorm_modEq_three hF hα c
    (vanish_or_vanish hα (by rw [hF]; decide +kernel) hc)
  by_contra h
  have : hammingNorm c = 4 := by omega
  rw [this] at hm
  exact absurd hm (by decide)

/-- A linear code whose nonzero words have weight at least `2 * t + 1`, and whose size attains the
Hamming bound, is perfect with minimum distance `2 * t + 1`. -/
private theorem minDist_eq_and_isPerfectCode {k t : ℕ} (C : Submodule F (Fin n → F))
    (hk : finrank F C = k) (hk0 : 0 < k) (hw : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c)
    (hv : Fintype.card F ^ k *
      ∑ j ∈ range (t + 1), n.choose j * (Fintype.card F - 1) ^ j = Fintype.card F ^ n) :
    minDist (C : Set (Fin n → F)) = (2 * t + 1 : ℕ) ∧
      ∀ D : Finset (Fin n → F), (∀ x, x ∈ D ↔ x ∈ C) → TietavainenGolay.IsPerfectCode t D := by
  classical
  have hp (D : Finset (Fin n → F)) (hD : ∀ x, x ∈ D ↔ x ∈ C) :
      minDist (D : Set (Fin n → F)) = (2 * t + 1 : ℕ) ∧ TietavainenGolay.IsPerfectCode t D := by
    have hDC : (D : Set (Fin n → F)) = C := Set.ext hD
    have hc : D.card = Fintype.card F ^ k := by
      rw [← hk, ← TietavainenGolay.card_finset_of_submodule]
      exact congrArg card (by ext; simp [hD])
    refine minDist_eq_and_isPerfectCode_of_le_card_mul ?_ ?_ (by rw [hc, hv])
    · rw [hc]
      exact Nat.one_lt_pow hk0.ne' Fintype.one_lt_card
    · rw [hDC]
      exact (le_minDist_iff_hammingNorm C).mpr fun c hc h0 => Nat.cast_le.mpr (hw c hc h0)
  exact ⟨by simpa using (hp {x | x ∈ C} (by simp)).1, fun D hD => (hp D hD).2⟩

/-- **The cyclic binary Golay code** ([Roth2006], Example 8.12, pp. 255–256): for `α` of order
23, the binary cyclic code of length 23 with the root `α` has dimension 12 and minimum distance 7,
and it is perfect. -/
theorem finrank_and_minDist_binaryGolay_cyclic (hF : Fintype.card F = 2) (hα : orderOf α = 23) :
    let C := cyclicCodeOfGen 23 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))
    finrank F C = 12 ∧ minDist (C : Set (Fin 23 → F)) = 7 ∧
      ∀ D : Finset (Fin 23 → F), (∀ x, x ∈ D ↔ x ∈ C) → TietavainenGolay.IsPerfectCode 3 D := by
  intro C
  have hk : finrank F C = 12 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  exact ⟨hk, minDist_eq_and_isPerfectCode (t := 3) C hk (by decide)
    (fun _ => seven_le_hammingNorm hF hα) (by rw [hF]; decide +kernel)⟩

/-- **The cyclic ternary Golay code** ([Roth2006], Example 8.13, p. 256): for `α` of order 11,
the ternary cyclic code of length 11 with the root `α` has dimension 6 and minimum distance 5, and
it is perfect. -/
theorem finrank_and_minDist_ternaryGolay_cyclic (hF : Fintype.card F = 3) (hα : orderOf α = 11) :
    let C := cyclicCodeOfGen 11 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))
    finrank F C = 6 ∧ minDist (C : Set (Fin 11 → F)) = 5 ∧
      ∀ D : Finset (Fin 11 → F), (∀ x, x ∈ D ↔ x ∈ C) → TietavainenGolay.IsPerfectCode 2 D := by
  intro C
  have hk : finrank F C = 6 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  exact ⟨hk, minDist_eq_and_isPerfectCode (t := 2) C hk (by decide)
    (fun _ => five_le_hammingNorm hF hα) (by rw [hF]; decide +kernel)⟩

end Golay

end Cslib.Code
