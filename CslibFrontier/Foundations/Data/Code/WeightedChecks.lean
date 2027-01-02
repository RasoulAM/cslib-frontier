/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual

/-!
# Mixed decoding of generalized Reed–Solomon codes

Multiplying each received symbol by its parity-check weight turns the matrix syndrome
into consecutive power checks starting at exponent zero. Over a field, nonzero weights preserve
the locations of errors. After decoding, divide out the weights to recover the full word.

## Main results

* `syndrome_grsParityCheck` identifies the matrix syndrome with polynomial coefficients.
* `exists_grs_syndrome_ne_zero` and `exists_support_grs_syndrome_eq_zero`: a nonzero word of weight
  `t` has no `t` consecutive zero syndrome entries, and every support of size `t` carries a word
  with `t - 1` of them.
* `grs_syndrome_of_single` gives the syndrome of a word of weight one.
* `bchSyndromePrefix_eq_zero_iff` detects up to `r` errors with `r` consecutive checks.
* `grs_erasureBMDecode_eq` recovers the word within the mixed correction radius.
* `reedSolomon_erasureBMDecode_eq` uses the Lagrange weights at arbitrary distinct
  nonzero evaluation points.

## References

* [Roth2006], §§6.1–6.2, pp. 183–185, for the definitions of the check matrix,
  syndrome entries and syndrome polynomial, and Problem 6.1, p. 204, for runs of zeros.
  Here the identification of the library's matrix and polynomial APIs and the mixed decoding
  consequences of `erasureBMDecode_eq` are original derivations.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r b : ℕ} {loc v c e : Fin n → F}

/-- The library's matrix syndrome agrees with the coefficients returned by
`bchSyndromePrefix` on the weighted word. -/
theorem syndrome_grsParityCheck (loc v w : Fin n → F) (j : Fin r) :
    syndrome (grsParityCheck loc v r) w j =
      (bchSyndromePrefix loc 0 r (w * v)).coeff j.val := by
  rw [syndrome_eq, bchSyndromePrefix_coeff _ _ _ _ j.isLt, zero_add]
  simp only [Matrix.mulVec, dotProduct, grsParityCheck, Matrix.of_apply, Pi.mul_apply]
  exact sum_congr rfl fun i _ => by rw [mul_comm _ (w i), mul_assoc]

/-- Diagonal scaling of the word eliminates arbitrary column multipliers. -/
theorem mem_parityCheckCode_grsParityCheck {ι R : Type*} [Fintype ι] [CommRing R]
    {loc v c : ι → R} :
    c ∈ parityCheckCode (grsParityCheck loc v r) ↔
      ∀ j < r, ∑ i, (c * v) i * loc i ^ j = 0 := by
  rw [mem_parityCheckCode_iff_forall_dotProduct, Fin.forall_iff]
  simp [grsParityCheck, dotProduct, mul_comm, mul_left_comm, mul_assoc]

/-- [Roth2006], Problem 6.1(2), p. 204. Every set `J` of positions is the support of a word whose
syndrome vanishes on a window of length `J.card - 1` starting at any `i`. A window that starts at
zero allows a zero locator. -/
theorem exists_support_grs_syndrome_eq_zero {J : Finset (Fin n)} {i : ℕ}
    (hn : ∀ l ∈ J, loc l ≠ 0 ∨ i = 0) (hi : Set.InjOn loc J) (hv : ∀ l ∈ J, v l ≠ 0) :
    ∃ e : Fin n → F, (∀ l, e l ≠ 0 ↔ l ∈ J) ∧
      ∀ j, i ≤ j → j + 1 < i + J.card → ∑ l, (e * v) l * loc l ^ j = 0 := by
  classical
  have hp (l : Fin n) (hl : l ∈ J) : loc l ^ i ≠ 0 := fun h0 => by
    have := pow_eq_zero_iff'.mp h0
    have := hn l hl
    tauto
  refine ⟨fun l => if l ∈ J then Lagrange.nodalWeight J loc l / (v l * loc l ^ i) else 0,
    fun l => ?_, fun j hij hj => ?_⟩
  · by_cases hl : l ∈ J
    · simp only [hl, iff_true]
      exact div_ne_zero (Lagrange.nodalWeight_ne_zero hi hl) (mul_ne_zero (hv l hl) (hp l hl))
    · simp [hl]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h := Lagrange.coeff_eq_sum (s := J) (v := loc) (P := X ^ m) hi
      (by rw [degree_X_pow]; exact_mod_cast (by omega : m < J.card))
    rw [coeff_X_pow, ite_eq_right (by omega)] at h
    rw [← sum_subset (subset_univ J) fun l _ hl => by
      simp only [Pi.mul_apply, ite_eq_right hl, zero_mul], h]
    refine sum_congr rfl fun l hl => ?_
    simp only [Pi.mul_apply, ite_eq_left hl, Lagrange.nodalWeight, eval_pow, eval_X,
      prod_inv_distrib]
    rw [pow_add]
    field_simp [hv l hl, hp l hl]

/-- [Roth2006], Problem 6.1(3), p. 204. The first two syndrome entries of a word with at most one
nonzero symbol determine all others. -/
theorem grs_syndrome_of_single (i : Fin n)
    (he : ∀ l, l ≠ i → e l = 0) (j : ℕ) :
    let S := fun j => ∑ l, (e * v) l * loc l ^ j
    S j = S 0 * (S 1 / S 0) ^ j := by
  intro S
  have h (j : ℕ) : S j = e i * v i * loc i ^ j :=
    sum_eq_single i (fun l _ hl => by rw [Pi.mul_apply, he l hl, zero_mul, zero_mul]) (by simp)
  rw [h, h 0, h 1, pow_zero, mul_one, pow_one]
  by_cases h0 : e i * v i = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [mul_div_cancel_left₀ _ h0]

variable [DecidableEq F]

/-- [Roth2006], Problem 6.1(1), p. 204. Any window as long as the weight of a nonzero word
contains a nonzero syndrome entry. Here `w` is the word already scaled by the column multipliers,
which has the same support when they are nonzero. One nonzero locator at a nonzero symbol is enough,
and a window that starts at zero needs none. -/
theorem exists_grs_syndrome_ne_zero {w : Fin n → F} {i : ℕ}
    (hn : ∃ l, w l ≠ 0 ∧ (loc l ≠ 0 ∨ i = 0)) (hi : Set.InjOn loc {l | w l ≠ 0}) :
    ∃ j ∈ Finset.Ico i (i + hammingNorm w), ∑ l, w l * loc l ^ j ≠ 0 := by
  by_contra! h
  obtain ⟨k, hk, hk0⟩ := hn
  let J := univ.filter fun l => w l ≠ 0
  have hJ : Set.InjOn loc J := by simpa [J] using hi
  have hkJ : k ∈ J := mem_filter.mpr ⟨mem_univ k, hk⟩
  let P := Lagrange.basis J loc k
  have hP : P.natDegree < J.card := by
    rw [Lagrange.natDegree_basis hJ hkJ]
    exact Nat.sub_lt (card_pos.mpr ⟨k, hkJ⟩) one_pos
  have hz : ∑ l, w l * loc l ^ i * P.eval (loc l) = 0 := by
    simp only [eval_eq_sum_range' hP, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun m hm => ?_
    have hw := h (i + m) (Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_range.mp hm) i⟩)
    rw [← mul_zero (P.coeff m), ← hw, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_eq_single k (fun l _ hl => ?_) (by simp), Lagrange.eval_basis_self hJ hkJ, mul_one] at hz
  · have hki : loc k ^ i ≠ 0 := fun h0 => by
      have := pow_eq_zero_iff'.mp h0
      tauto
    exact mul_ne_zero hk hki hz
  · by_cases hlJ : l ∈ J
    · rw [Lagrange.eval_basis_of_ne hl.symm hlJ, mul_zero]
    · have : w l = 0 := by simpa [J] using hlJ
      simp [this]

/-- With `r` consecutive checks the syndrome detects up to `r` errors. A window that starts at zero
allows a zero locator. -/
theorem bchSyndromePrefix_eq_zero_iff {w c : Fin n → F} (hne : ∀ i, w i ≠ c i → loc i ≠ 0 ∨ b = 0)
    (hinj : Set.InjOn loc {i | w i ≠ c i})
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0) (hd : hammingDist w c ≤ r) :
    bchSyndromePrefix loc b r w = 0 ↔ w = c := by
  constructor
  · intro hz
    by_contra h
    have hs (i : Fin n) : (w - c) i ≠ 0 ↔ w i ≠ c i := by simp [sub_eq_zero]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    obtain ⟨j, hj, hjn⟩ := exists_grs_syndrome_ne_zero (w := w - c) (i := b)
      ⟨k, (hs k).mpr hk, hne k hk⟩ (by simpa only [hs] using hinj)
    have hw : hammingNorm (w - c) = hammingDist w c := by simp only [hammingNorm, hs, hammingDist]
    obtain ⟨hbj, hjr⟩ := Finset.mem_Ico.mp (hw ▸ hj)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hbj
    have hm : m < r := by omega
    have := congrArg (fun p => p.coeff m) hz
    simp only [bchSyndromePrefix_coeff _ _ _ _ hm, coeff_zero] at this
    apply hjn
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, this, hc m hm, sub_zero]
  · rintro rfl
    unfold bchSyndromePrefix
    exact sum_eq_zero fun i hi => by rw [hc i (mem_range.mp hi), map_zero]

/-- Scaling preserves disagreements on unerased coordinates. The mixed decoder
recovers the entire word, including erased symbols. -/
theorem grs_erasureBMDecode_eq (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    erasureBMDecode loc 0 r E (w * v) / v = c := by
  have checks : ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
    simpa only [zero_add] using mem_parityCheckCode_grsParityCheck.mp hc
  have h : disagreementsOutside E (w * v) (c * v) = disagreementsOutside E w c := by
    ext i
    simp [disagreementsOutside, hv i]
  rw [← h] at budget
  rw [erasureBMDecode_eq hn hi checks budget]
  exact funext fun i => mul_div_cancel_right₀ _ (hv i)

/-- Mixed decoding of the evaluation code on arbitrary distinct nonzero points.
The inverse Lagrange denominators supply the parity-check weights. -/
theorem reedSolomon_erasureBMDecode_eq {k : ℕ}
    (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc) (hc : c ∈ reedSolomon loc k)
    {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ n - k) :
    let v := Lagrange.nodalWeight univ loc
    erasureBMDecode loc 0 (n - k) E (w * v) / v = c := by
  intro v
  have hv (i) : v i ≠ 0 := Lagrange.nodalWeight_ne_zero hi.injOn (mem_univ i)
  have h : c ∈ parityCheckCode (grsParityCheck loc v (n - k)) := by
    apply mem_parityCheckCode_grsParityCheck.mpr
    intro j hj
    simpa only [v, Pi.mul_apply, Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
      Lagrange.eval_nodal] using
      (LinearCodeIOPP.mem_reedSolomon_iff_orthog (by omega : k ≤ n) hi c).mp hc ⟨j, hj⟩
  exact grs_erasureBMDecode_eq hn hi hv h budget

end Cslib.Code
