/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
public import CslibFrontier.Foundations.Data.Code.KoetterVardyRadius
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/-!
# The Koetter–Vardy list decoder with a fixed list size

The decoder interpolates with multiplicity `r` at each received symbol and `s < r` at every other
symbol of the alphabet, and bounds the `Y`-degree of the interpolant by the list size `l`. The
codewords may be restricted to a subfield `F` of the field `E` of the evaluation points, so the
results cover alternant codes as well as generalized Reed–Solomon codes.

## Main definitions

* `Cslib.Code.GuruswamiSudan.hardMult`: the multiplicities of the decoder.

## Main results

* `Cslib.Code.GuruswamiSudan.exists_isWeightedInterpolant_hardMult`: the interpolant exists.
* `Cslib.Code.GuruswamiSudan.X_sub_C_dvd_of_hardMult`: every nearby codeword gives a factor of it.
* `Cslib.Code.GuruswamiSudan.exists_hardMult_interpolant_forall_mem_roots`: the decoder is correct
  up to the radius `kvRadius`.

## References

* [Roth2006], §§9.4–9.6.
-/

public section

open Polynomial Finset Cslib.Code
open scoped Polynomial.Bivariate

namespace Cslib.Code.GuruswamiSudan

open Polynomial.Bivariate

/-- The exponents `(a, b)` with `b ≤ l` and `a + d * b < W`. -/
private def boundedMonomials (d W l : ℕ) : Finset (ℕ × ℕ) :=
  {m ∈ range W ×ˢ range (l + 1) | m.1 + d * m.2 < W}

/-- `(a, b)` lies in `boundedMonomials d W l` exactly when `b ≤ l` and `a + d * b < W`. -/
private theorem mem_boundedMonomials {d W l : ℕ} {m : ℕ × ℕ} :
    m ∈ boundedMonomials d W l ↔ m.2 ≤ l ∧ m.1 + d * m.2 < W := by
  simp only [boundedMonomials, mem_filter, mem_product, mem_range]; omega

/-- There are at least `(l + 1) * W - (l + 1).choose 2 * d` such exponents. -/
private theorem mul_le_card_boundedMonomials_add (d W l : ℕ) :
    (l + 1) * W ≤ #(boundedMonomials d W l) + (l + 1).choose 2 * d := by
  have h : #(boundedMonomials d W l) = ∑ b ∈ range (l + 1), (W - d * b) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range (l + 1))
      (fun m hm => by have := (mem_boundedMonomials.mp hm).1; simp; omega)]
    refine sum_congr rfl fun b hb => ?_
    rw [← card_range (W - d * b)]
    refine (card_bij (fun a _ => (a, b)) ?_ ?_ ?_).symm
    · intro a ha
      exact mem_filter.mpr ⟨mem_boundedMonomials.mpr
        ⟨Nat.lt_succ_iff.mp (mem_range.mp hb), Nat.add_lt_of_lt_sub (mem_range.mp ha)⟩, rfl⟩
    · intro a _ c _ h; exact (Prod.mk.inj h).1
    · rintro ⟨a, c⟩ hm
      obtain ⟨h1, rfl⟩ := mem_filter.mp hm
      exact ⟨a, mem_range.mpr (Nat.lt_sub_of_add_lt (mem_boundedMonomials.mp h1).2), rfl⟩
  have hc : (l + 1).choose 2 = ∑ b ∈ range (l + 1), b := by
    rw [Nat.choose_two_right, sum_range_id]
  rw [h, hc, sum_mul, ← sum_add_distrib]
  calc (l + 1) * W = ∑ b ∈ range (l + 1), W := by simp
    _ ≤ _ := sum_le_sum fun b _ => by rw [mul_comm b d]; omega

variable {F E ι : Type*} [Field E] [Fintype ι]

/-- **Interpolation with bounded `Y`-degree** [Roth2006], Lemmas 9.2 and 9.5, pp. 272 and 277, with
a multiplicity for each point. When the multiplicity conditions are fewer than the coefficients,
some interpolant has `Y`-degree at most `l`. -/
theorem exists_isWeightedInterpolant_natDegree_le (α w : ι → E) (mult : ι → ℕ) {d W l : ℕ}
    (h : ∑ i, (mult i + 1).choose 2 + (l + 1).choose 2 * d < (l + 1) * W) :
    ∃ Q, IsWeightedInterpolant α w mult d (W - 1) Q ∧ Q.natDegree ≤ l := by
  have hn : ∑ i, mult i * (mult i + 1) / 2 < #(boundedMonomials d W l) := by
    have := mul_le_card_boundedMonomials_add d W l
    have he : ∑ i, (mult i + 1).choose 2 = ∑ i, mult i * (mult i + 1) / 2 := by
      simp [Nat.choose_two_right, mul_comm]
    omega
  obtain ⟨c, h0, hc⟩ := exists_bivariateOf_vanishesToOrder α w mult _ hn
  refine ⟨_, ⟨h0, fun a b hab => ?_, hc⟩, ?_⟩
  · rw [Sudan.coeff_coeff_bivariateOf] at hab
    have := (mem_boundedMonomials.mp (by by_contra hm; exact hab (ite_eq_right hm))).2
    dsimp only at this; omega
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    ext a
    rw [Sudan.coeff_coeff_bivariateOf, ite_eq_right fun hm => ?_, coeff_zero]
    exact absurd (mem_boundedMonomials.mp hm).1 (not_le.mpr hb)

variable [Field F] [Fintype F] [DecidableEq F] [Algebra F E]

/-- Koetter–Vardy multiplicities: `r` at the received symbol, `s` at the others. -/
@[expose] def hardMult (r s : ℕ) (y : ι → F) (p : ι × F) : ℕ := if p.2 = y p.1 then r else s

/-- **Koetter–Vardy interpolation** [Roth2006], Lemma 9.7, p. 282. -/
theorem exists_isWeightedInterpolant_hardMult (α : ι → E) (y : ι → F) {r s d W l : ℕ}
    (h : Fintype.card ι * ((r + 1).choose 2 + (Fintype.card F - 1) * (s + 1).choose 2) +
      (l + 1).choose 2 * d < (l + 1) * W) :
    ∃ Q, IsWeightedInterpolant (fun p : ι × F => α p.1) (fun p => algebraMap F E p.2)
      (hardMult r s y) d (W - 1) Q ∧ Q.natDegree ≤ l := by
  refine exists_isWeightedInterpolant_natDegree_le _ _ _ ?_
  convert h using 2
  rw [Fintype.sum_prod_type]
  have (i : ι) : ∑ a : F, (hardMult r s y (i, a) + 1).choose 2 =
      (r + 1).choose 2 + (Fintype.card F - 1) * (s + 1).choose 2 := by
    rw [← add_sum_erase _ _ (mem_univ (y i))]
    congr 1
    · simp [hardMult]
    · rw [sum_congr rfl fun a ha => by rw [hardMult, ite_eq_right (ne_of_mem_erase ha)]]
      simp [card_erase_of_mem]
  simp [this]

omit [Fintype F] in
/-- **Koetter–Vardy factorization** [Roth2006], Lemma 9.8, p. 282: an interpolant of weighted
degree less than `r * n - (r - s) * t` is divisible by `Y - P` for every `P` whose codeword is
within `t` of the received word. By `hW`, the bound `W - 1` in `hQ` means less than `W`. -/
theorem X_sub_C_dvd_of_hardMult {α : ι → E} (hα : Function.Injective α) {y c : ι → F}
    {r s d t : ℕ} (hs : s ≤ r) {Q : E[X][Y]}
    (hW : 0 < r * Fintype.card ι - (r - s) * t)
    (hQ : IsWeightedInterpolant (fun p : ι × F => α p.1) (fun p => algebraMap F E p.2)
      (hardMult r s y) d (r * Fintype.card ι - (r - s) * t - 1) Q)
    {P : E[X]} (hP : P.natDegree ≤ d) (hc : ∀ i, P.eval (α i) = algebraMap F E (c i))
    (hd : hammingDist y c ≤ t) : Y - C P ∣ Q := by
  classical
  refine IsWeightedInterpolant.X_sub_C_dvd (w := fun i => algebraMap F E (c i))
    (mult := fun i => hardMult r s y (i, c i)) hα
    ⟨hQ.ne_zero, hQ.weightedDegree_le, fun i => hQ.vanishes (i, c i)⟩ hP ?_
  have hsum : ∑ i, hardMult r s y (i, c i) =
      r * (Fintype.card ι - hammingDist y c) + s * hammingDist y c := by
    have h := card_filter_eq_add_hammingDist c y
    simp only [hardMult, sum_ite, sum_const, smul_eq_mul]
    rw [← h, hammingDist_comm y c, Nat.add_sub_cancel]
    simp only [hammingDist, ne_eq]
    ring
  rw [filter_true_of_mem fun i _ => hc i, hsum]
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (hammingDist_le_card_fintype (x := y) (y := c))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h1 := Nat.mul_le_mul_left m hd
  have h2 : (s + m) * (hammingDist y c + v) =
      (s + m) * v + s * hammingDist y c + m * hammingDist y c := by ring
  rw [hv, h2, Nat.add_sub_cancel_left] at hW ⊢
  rw [Nat.add_sub_cancel_left]
  omega

/-- Below the decoding radius there are more coefficients than interpolation conditions. -/
private theorem kv_count {n l r s D t q : ℕ} (hq : 1 ≤ q) (hsr : s < r) (hr : r ≤ l) (hD : D ≤ n)
    (h : (t : ℝ) < n * kvRadius l r s q (1 - D / n)) :
    n * ((r + 1).choose 2 + (q - 1) * (s + 1).choose 2) + (l + 1).choose 2 * (n - D) <
      (l + 1) * (r * n - (r - s) * t) := by
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [Nat.cast_zero, zero_mul] at h; exact absurd h (Nat.cast_nonneg t).not_gt
    · exact_mod_cast h0
  have hrs : (0 : ℝ) < r - s := sub_pos.mpr (by exact_mod_cast hsr)
  rw [kvRadius, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at h
  have e : (n : ℝ) * ((l + 1).choose 2 * (1 - (1 - D / n)) - (l + 1 - r).choose 2 -
      (s + 1).choose 2 * (q - 1)) =
      (l + 1).choose 2 * D - n * (l + 1 - r).choose 2 - n * ((s + 1).choose 2 * (q - 1)) := by
    field_simp; ring
  rw [e] at h
  have h2 : ((l + 1 - r).choose 2 : ℝ) = (l + 1).choose 2 - r * (l + 1) + (r + 1).choose 2 := by
    simp only [Nat.cast_choose_two]
    push_cast [Nat.cast_sub (by omega : r ≤ l + 1)]
    ring
  rw [h2] at h
  have key : (n : ℝ) * ((r + 1).choose 2 + (q - 1) * (s + 1).choose 2) +
      (l + 1).choose 2 * (n - D) < (l + 1) * (r * n - (r - s) * t) := by linarith
  have hq' : (0 : ℝ) ≤ q - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  have hD' : (0 : ℝ) ≤ n - D := sub_nonneg.mpr (by exact_mod_cast hD)
  have hpos := pos_of_mul_pos_right ((by positivity : (0 : ℝ) ≤ _).trans_lt key)
    (by positivity : (0 : ℝ) ≤ l + 1)
  have hle : (r - s) * t ≤ r * n := by rify [hsr.le]; linarith
  rify [hq, hD, hle, hsr.le]
  exact key

/-- **The Koetter–Vardy list decoder** [Roth2006], Figure 9.4, p. 283. Below the decoding radius
some nonzero interpolant `Q` has `Y`-degree at most `l`, and its roots include every polynomial
whose codeword has its symbols in `F` and is within `t` of the received word. Sudan's decoder
(Figure 9.1) is the case `r = 1`, `s = 0`, and the Guruswami–Sudan decoder (Figure 9.2) the case
`s = 0`. The degree bound is the one in (9.17) for the integer `t`, where the figure prints
`r * n - (r - s) * n * Θ`. -/
theorem exists_hardMult_interpolant_forall_mem_roots {α : ι → E} (hα : Function.Injective α)
    (y : ι → F) {l r s D t : ℕ} (hsr : s < r) (hr : r ≤ l) (hD : D ≤ Fintype.card ι)
    (ht : (t : ℝ) < Fintype.card ι * kvRadius l r s (Fintype.card F) (1 - D / Fintype.card ι)) :
    ∃ Q, IsWeightedInterpolant (fun p : ι × F => α p.1) (fun p => algebraMap F E p.2)
        (hardMult r s y) (Fintype.card ι - D) (r * Fintype.card ι - (r - s) * t - 1) Q ∧
      Q.natDegree ≤ l ∧
      ∀ (c : ι → F) (P : E[X]), P.natDegree ≤ Fintype.card ι - D →
        (∀ i, P.eval (α i) = algebraMap F E (c i)) → hammingDist y c ≤ t → P ∈ Q.roots := by
  have h := kv_count Fintype.card_pos hsr hr hD ht
  obtain ⟨Q, hQ, h1⟩ := exists_isWeightedInterpolant_hardMult α y h
  refine ⟨Q, hQ, h1, fun c P hP hc hd => ?_⟩
  rw [mem_roots hQ.ne_zero, ← dvd_iff_isRoot]
  exact X_sub_C_dvd_of_hardMult hα hsr.le
    (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)) hQ hP hc hd

end Cslib.Code.GuruswamiSudan
