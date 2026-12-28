/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.AEP
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.PMF.Event

/-!
# Data compression from the asymptotic equipartition property

Words of `n` independent letters can be described in about `n H` bits on average
([CoverThomas2006], §3.2). Give each word of the typical set `A_δ^(n)` an index of
`⌈log₂ |A_δ^(n)|⌉ ≤ n (H + δ) + 1` bits, give every other word an index of
`⌈log₂ |𝒳|ⁿ⌉ ≤ n log₂ |𝒳| + 1` bits, and prefix a flag bit saying which. The code is one-to-one,
and prefix-free because the flag bit fixes the length of what follows (the book notes that the
flag bit gives the length); since the typical set carries almost all the probability, its
expected length is at most `n (H + δ) + δ n log₂ |𝒳| + 2`. Applied to the block law, whose
entropy is `n H`,
`Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree` ([CoverThomas2006],
Theorem 5.3.1) would show that no prefix-free code does better on average; that combination is not
stated here.

## Main results

* `PMF.exists_injective_iid_expected_length_le`: the typical-set code, one-to-one and prefix-free
  with expected length at most `n (H + ε) + 2 + ε n log₂ |𝒳|` once the typical set has
  probability at least `1 - ε`.
* `PMF.eventually_exists_injective_iid_expected_length_le`: [CoverThomas2006], Theorem 3.2.1, for
  every `ε > 0` and large `n` there is a one-to-one, prefix-free binary code for words of `n`
  independent letters with expected length per letter at most `H(p) + ε`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], §3.2,
  pp. 60–62, Theorem 3.2.1 and (3.17)–(3.23).
-/

public section

namespace Cslib.Probability.PMF

open Filter Cslib.BitString InformationTheory

variable {α : Type*}

/-- **The typical-set code** ([CoverThomas2006], §3.2, (3.17)–(3.21)): if the typical set
`A_ε^(n)` of independent letters has probability at least `1 - ε`, the code that writes a flag bit
and then a fixed-width index into `A_ε^(n)` or into all words is one-to-one and prefix-free, with
expected length at most `n (H + ε) + 2 + n log₂ |𝒳| ε`. -/
theorem exists_injective_iid_expected_length_le [Fintype α] (p : PMF α) (n : ℕ) {ε : ℝ}
    (hA : 1 - ε ≤ ((iid p n).toOuterMeasure ((StationarySource.iid p).typicalSet n ε)).toReal) :
    ∃ enc : (Fin n → α) → List Bool, Function.Injective enc ∧ IsPrefixFree (Set.range enc) ∧
      ∑ x, (iid p n x).toReal * (enc x).length ≤
        (n * (entropy p + ε) + 2) + n * Real.logb 2 (Fintype.card α) * ε := by
  classical
  have : Nonempty α := p.support_nonempty.to_subtype.map Subtype.val
  set L := Real.logb 2 (Fintype.card α)
  set A := (StationarySource.iid p).typicalSet n ε
  set H := entropy p
  let enc : (Fin n → α) → List Bool := fun x =>
    if x ∈ A then false :: encodeMemFinset A A.card x else true :: encodeFintype x
  refine ⟨enc, fun x y hxy => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [enc, hx, hy, ↓reduceIte, List.cons.injEq, Bool.false_eq_true,
        Bool.true_eq_false, false_and, true_and] at hxy
    · exact encodeMemFinset_inj hx hy le_rfl hxy
    · exact encodeFintype_injective hxy
  · -- the flag bit picks the branch, and each branch has a fixed length
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [enc, hx, hy, ↓reduceIte, List.cons_prefix_cons, List.cons.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at hxy ⊢
    · exact hxy.eq_of_length (by simp only [length_encodeMemFinset])
    · exact hxy.eq_of_length (by simp only [length_encodeFintype])
  -- the typical set misses probability at most `ε`, so `0 ≤ ε`
  have hPA : ((iid p n).toOuterMeasure (A : Set (Fin n → α))ᶜ).toReal ≤ ε := by
    have h1 := toOuterMeasure_toReal_add_compl (iid p n) (A : Set (Fin n → α))
    linarith
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans hPA
  -- each codeword is at most `n (H + ε) + 2` bits, plus `n L` off the typical set
  have hn : (0 : ℝ) ≤ n * (H + ε) := mul_nonneg n.cast_nonneg (add_nonneg (entropy_nonneg p) hε)
  have htyp : (Nat.clog 2 A.card : ℝ) ≤ n * (H + ε) + 1 := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0, Nat.clog_zero_right, Nat.cast_zero]
      linarith
    · have hcardA : (A.card : ℝ) ≤ (2 : ℝ) ^ (n * (H + ε)) := by
        simpa only [A, H, StationarySource.entropyRate_iid] using
          (StationarySource.iid p).card_typicalSet_le n ε
      have hc := clog_two_lt_logb_add_one_of_le h0 hcardA
      rw [Real.logb_rpow two_pos (by norm_num)] at hc
      exact hc.le
  have hlen (x : Fin n → α) : ((enc x).length : ℝ) ≤
      (n * (H + ε) + 2) + (if x ∈ A then 0 else n * L) := by
    by_cases hx : x ∈ A
    · simp only [enc, hx, ↓reduceIte, List.length_cons, length_encodeMemFinset, Nat.cast_add,
        Nat.cast_one, add_zero]
      linarith
    · simp only [enc, hx, ↓reduceIte, List.length_cons, length_encodeFintype, Nat.cast_add,
        Nat.cast_one]
      have hc := clog_two_lt_logb_add_one (K := Fintype.card (Fin n → α))
        (by exact_mod_cast Fintype.card_pos)
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hc
      rw [Fintype.card_fun, Fintype.card_fin]
      linarith
  -- the expected length
  have hcompl : ∑ x, (iid p n x).toReal * (if x ∈ A then (0 : ℝ) else n * L) =
      n * L * ((iid p n).toOuterMeasure (A : Set (Fin n → α))ᶜ).toReal := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ↓reduceIte, Set.mem_compl_iff, Finset.mem_coe, not_false_eq_true]
      ring
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  calc ∑ x, (iid p n x).toReal * (enc x).length
      ≤ ∑ x, (iid p n x).toReal * ((n * (H + ε) + 2) + (if x ∈ A then 0 else n * L)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlen x) ENNReal.toReal_nonneg
    _ = (n * (H + ε) + 2) +
          n * L * ((iid p n).toOuterMeasure (A : Set (Fin n → α))ᶜ).toReal := by
        rw [Finset.sum_congr rfl fun x _ => mul_add _ _ _, Finset.sum_add_distrib,
          ← Finset.sum_mul, sum_toReal, one_mul, hcompl]
    _ ≤ _ := by gcongr

/-- **Compression by the typical set** ([CoverThomas2006], Theorem 3.2.1, (3.23)): for independent
letters with law `p` on a finite alphabet and every `ε > 0`, for large `n` there is a one-to-one
map from words of `n` letters to binary strings whose expected length per letter is at most
`H(p) + ε`; its codewords are also prefix-free (beyond the book's Theorem 3.2.1). As in the book,
the code is a flag bit followed by a fixed-width index into the typical set `A_δ^(n)` or into all
words, so its expected length is at most `n (H + δ) + δ n log₂ |𝒳| + 2` ((3.17)–(3.21)), and `δ`
and `n` are then chosen to make this at most `n (H + ε)` ((3.22); the book's `ε` is `δ` here and
its `ε'` is `ε`). -/
theorem eventually_exists_injective_iid_expected_length_le [Fintype α] (p : PMF α) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ enc : (Fin n → α) → List Bool, Function.Injective enc ∧
      IsPrefixFree (Set.range enc) ∧
      (n : ℝ)⁻¹ * ∑ x, (iid p n x).toReal * (enc x).length ≤ entropy p + ε := by
  have : Nonempty α := p.support_nonempty.to_subtype.map Subtype.val
  set L := Real.logb 2 (Fintype.card α)
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  set ε₀ := ε / (2 * (1 + L))
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀L : ε₀ + ε₀ * L = ε / 2 := by
    simp only [ε₀]
    field_simp
  filter_upwards [StationarySource.eventually_lt_iid_typicalSet p hε₀,
    eventually_ge_atTop ⌈4 / ε⌉₊, eventually_gt_atTop 0] with n hA hn4 hn
  obtain ⟨enc, henc, hpf, hsum⟩ := exists_injective_iid_expected_length_le p n hA.le
  refine ⟨enc, henc, hpf, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 4 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn4)
  have h2n : 2 / (n : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hn']
    rw [div_le_iff₀ hε] at h4
    linarith
  calc (n : ℝ)⁻¹ * ∑ x, (iid p n x).toReal * (enc x).length
      ≤ (n : ℝ)⁻¹ * ((n * (entropy p + ε₀) + 2) + n * L * ε₀) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = entropy p + (ε₀ + ε₀ * L) + 2 / n := by field_simp; ring
    _ ≤ entropy p + ε := by rw [hε₀L]; linarith

end Cslib.Probability.PMF
