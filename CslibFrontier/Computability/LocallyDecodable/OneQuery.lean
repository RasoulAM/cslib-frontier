/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Smoothing
import CslibFrontier.Computability.LocallyDecodable.AdaptiveRelaxed.QueryTree
import CslibFrontier.Foundations.BooleanAnalysis.FiberWeight
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# One-query locally decodable codes are short

A decoder making a single query learns one symbol of the received word. Katz and Trevisan
[KatzTrevisan2000] proved that one-query locally decodable codes have bounded message length: for
`q = 1` they do not exist once the message is longer than a constant depending on `δ` and `ε`
(as summarized in [Kerenidis and de Wolf, Section 1][KerenidisDeWolf2004]). This file proves a
different, explicit inequality for one-query decoders by a degree-one Fourier argument.

**Original result.** An explicit one-query bound, proved by a degree-one Fourier argument. A
`(1, c, ε)` smooth decoder with `0 ≤ ε` for a code `C : (ι → Bool) → P → Γ` satisfies
`4 |ι| ε² ≤ c² (|Γ| - 1)` (`Code.IsSmoothDecoder.four_mul_card_mul_sq_le`). So a `(1, δ, ε)`
locally decodable code, which is `(1, 1 / δ, ε)` smooth (`Code.IsLocalDecoder.isSmoothCode_of_one`),
satisfies `4 δ² |ι| ε² ≤ |Γ| - 1` (`Code.IsLocalDecoder.four_mul_sq_mul_card_mul_sq_le`), whatever
the length of the code. The bound is polynomial in `|Γ| - 1` and in `δ²`, and the repetition code
of a single bit, read at a uniform position, attains equality with `|ι| = 1`, `c = 1`, `ε = 1 / 2`
and `|Γ| = 2`. This is not the inequality of Katz and Trevisan, and we did not find this form in
the literature we searched (Katz–Trevisan, Kerenidis–de Wolf, Yekhanin's survey, and a web
search).

The proof correlates the decoder's output with the sign of the bit `i` over a uniform message.
A decoder making one query decides from one symbol, so the correlation is at most the expected
reads weighted by the imbalance of the bit `i` on each fiber of each position
(`Code.two_mul_abs_sum_mul_decodeLaw_le`). Those imbalances are degree-one Fourier coefficients of
the fiber indicators, whose total is at most `√(|ι| (|Γ| - 1))` at each position
(`BitString.sq_sum_sum_abs_fourierCoeff_fiber_le`), and smoothness spreads the reads over the
positions.

## Main results

* `Cslib.Code.two_mul_abs_sum_mul_decodeLaw_le`: a one-query decoder's correlation with a balanced
  weight on received words is bounded by its expected reads.
* `Cslib.Code.IsSmoothDecoder.four_mul_card_mul_sq_le`: the bound `4 |ι| ε² ≤ c² (|Γ| - 1)` for
  one-query smooth decoders.
* `Cslib.Code.IsLocalDecoder.four_mul_sq_mul_card_mul_sq_le`: the bound `4 δ² |ι| ε² ≤ |Γ| - 1` for
  one-query local decoders.

## References

* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004], numbering of arXiv:quant-ph/0208062v2
-/

public section

open Finset
open scoped ENNReal BigOperators

namespace Cslib.Code

open OracleComp ProbOracleComp BitString

variable {P Γ α M : Type} [Fintype P] [Fintype Γ] [Fintype M]

section Correlation

variable [DecidableEq P] [DecidableEq Γ]

open Probability

-- After fixing the coins, the centered output indicator is a sign on each fiber.
private theorem two_mul_abs_sum_mul_eval_le [DecidableEq α] (t : QueryTree P Γ α 1)
    (Y : M → P → Γ) (φ : M → ℝ) (hφ : ∑ m, φ m = 0) (z : P → Γ) (a : α) :
    2 * |∑ m, (if a = t.eval (Y m) then (1 : ℝ) else 0) * φ m| ≤
      ∑ j, ((t.queryList z).count j : ℝ) * ∑ σ, |∑ m, if Y m j = σ then φ m else 0| := by
  cases t with
  | ret b => by_cases h : a = b <;> simp [h, hφ]
  | query j next =>
    have heval (σ : Γ) (x : P → Γ) : (next σ).eval x = (next σ).eval z := by
      cases next σ; rfl
    have htrace : (next (z j)).queryList z = [] := by cases next (z j); rfl
    let p : Γ → ℝ := fun σ => if a = (next σ).eval z then 1 else 0
    have hsign (σ : Γ) : |2 * p σ - 1| = 1 := by unfold p; split <;> norm_num
    have hcenter : 2 * (∑ m, p (Y m j) * φ m) =
        ∑ σ, (2 * p σ - 1) * ∑ m, if Y m j = σ then φ m else 0 := by
      conv_rhs =>
        simp only [mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        simp only [Fintype.sum_ite_eq, sub_mul, one_mul, sum_sub_distrib, hφ, sub_zero,
          mul_assoc, ← mul_sum]
    conv_rhs =>
      simp only [QueryTree.queryList_query, htrace, List.count_singleton, beq_iff_eq,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    simp only [QueryTree.eval_query, heval]
    rw [← abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), ← abs_mul, hcenter]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun σ _ => by
      rw [abs_mul, hsign, one_mul])

/-- **A one-query decoder sees one symbol**: for a weight `φ` on received words `Y m` with total
zero, twice the correlation of `φ` with the probability that a decoder making at most one query
outputs `a` is at most the sum, over the positions `j`, of the expected reads of `j` against any
fixed word `z` times the total imbalance `∑ σ, |∑_{Y m j = σ} φ m|` of `φ` on the fibers of `j`.
-/
theorem two_mul_abs_sum_mul_decodeLaw_le {program : ProbOracleComp (fun _ : P => Γ) α}
    (hq : program.IsQueryBounded 1) (Y : M → P → Γ) (φ : M → ℝ) (hφ : ∑ m, φ m = 0)
    (z : P → Γ) (a : α) :
    2 * |∑ m, φ m * (decodeLaw program (Y m) a).toReal| ≤
      ∑ j, (expectedReads program z j).toReal * ∑ σ, |∑ m, if Y m j = σ then φ m else 0| := by
  classical
  obtain ⟨Ω, _, μ, tree, htree⟩ := exists_finite_map_toQueryTreePMF 1 program hq
  have hlaw (m : M) : (decodeLaw program (Y m) a).toReal =
      PMF.expect μ (fun ω => if a = (tree ω).eval (Y m) then 1 else 0) := by
    rw [← map_eval_toQueryTreePMF 1 program hq, htree, PMF.map_comp,
      PMF.map_apply_toReal, PMF.expect_ite_const, mul_one]
    rfl
  have hreads (j : P) : (expectedReads program z j).toReal =
      PMF.expect μ (fun ω => ((tree ω).queryList z).count j) := by
    rw [expectedReads_eq_tsum_toQueryTreePMF 1 program hq, htree, PMF.tsum_map_mul,
      tsum_fintype, ENNReal.toReal_sum fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)]
    simp only [PMF.expect, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [hlaw, hreads, mul_comm (φ _), ← PMF.expect_mul_const, ← PMF.expect_sum]
  rw [PMF.expect, PMF.expect]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (two_mul_abs_sum_mul_eval_le (tree ω) Y φ hφ z a)
    ENNReal.toReal_nonneg

end Correlation

variable {ι : Type} [Fintype ι]

/-- **One-query smooth codes are short.** Original result: an explicit one-query bound proved by a
degree-one Fourier argument. A `(1, c, ε)` smooth decoder with `0 ≤ ε` for a code from `ι`-bit
messages to words over `Γ` satisfies `4 |ι| ε² ≤ c² (|Γ| - 1)`. Katz and Trevisan
[KatzTrevisan2000] proved that one-query locally decodable codes have bounded message length;
this is a different inequality, polynomial in `|Γ| - 1`, and we did not find this form in the
literature. -/
theorem IsSmoothDecoder.four_mul_card_mul_sq_le [DecidableEq P] [Nonempty Γ]
    {C : (ι → Bool) → P → Γ} {c ε : ℝ} {A : LocalDecoder ι P Γ} (hA : IsSmoothDecoder C 1 c ε A)
    (hε : 0 ≤ ε) : 4 * Fintype.card ι * ε ^ 2 ≤ c ^ 2 * (Fintype.card Γ - 1) := by
  classical
  set K : ℝ := (Fintype.card ι : ℝ)
  set n : ℝ := (Fintype.card P : ℝ)
  set F : P → Γ → ι → ℝ := fun j σ i => |fourierCoeff (fun x => if C x j = σ then 1 else 0) {i}|
  have hF (j : P) (σ : Γ) (i : ι) : 0 ≤ F j σ i := abs_nonneg _
  have hcard : ((Fintype.card (ι → Bool) : ℕ) : ℝ) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := pow_pos two_pos _
  -- The bound at each message index.
  have hindex (i : ι) : 2 * ε ≤ c / n * ∑ j, ∑ σ, F j σ i := by
    set φ : (ι → Bool) → ℝ := fun x => -signVal (x i)
    have hφ : ∑ x, φ x = 0 := by
      have h := sum_chi (ι := ι) {i}
      simp only [chi_singleton, (singleton_nonempty _).ne_empty, ite_false] at h
      simp only [φ, sum_neg_distrib, h, neg_zero]
    have hcorr (x : ι → Bool) :
        ε + φ x / 2 ≤ φ x * (decodeLaw (A i) (C x) true).toReal := by
      have hc := hA.correct x i
      have hsum := toReal_decodeLaw_add_not (C x) (A i) true
      simp only [Bool.not_true] at hsum
      cases hx : x i <;> simp only [φ, hx, signVal_false, signVal_true] at hc ⊢ <;> linarith
    have hlow : 2 ^ Fintype.card ι * ε ≤ ∑ x, φ x * (decodeLaw (A i) (C x) true).toReal :=
      (by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, ← sum_div, hφ, zero_div,
        add_zero] : 2 ^ Fintype.card ι * ε = ∑ x, (ε + φ x / 2)).trans_le
        (sum_le_sum fun x _ => hcorr x)
    have hkey := two_mul_abs_sum_mul_decodeLaw_le (hA.isQueryBounded i) C φ hφ
      (C fun _ => false) true
    have himb (j : P) (σ : Γ) :
        |∑ x, if C x j = σ then φ x else 0| = 2 ^ Fintype.card ι * F j σ i := by
      have h' : ∑ x, (if C x j = σ then φ x else 0) =
          -(fourierCoeff (fun x => if C x j = σ then 1 else 0) {i} * 2 ^ Fintype.card ι) := by
        rw [(eq_div_iff hpos.ne').mp
          (fourierCoeff_eq_sum (fun x => if C x j = σ then (1 : ℝ) else 0) {i}),
          ← sum_neg_distrib]
        exact sum_congr rfl fun x _ => by split_ifs <;> simp [φ, chi_singleton]
      rw [h', abs_neg, abs_mul, abs_of_pos hpos, mul_comm]
    have h2 : 2 * (2 ^ Fintype.card ι * ε) ≤
        2 ^ Fintype.card ι * (c / n * ∑ j, ∑ σ, F j σ i) := by
      calc 2 * (2 ^ Fintype.card ι * ε)
          ≤ 2 * |∑ x, φ x * (decodeLaw (A i) (C x) true).toReal| :=
            mul_le_mul_of_nonneg_left (hlow.trans (le_abs_self _)) zero_le_two
        _ ≤ _ := hkey
        _ ≤ ∑ j, c / n * (2 ^ Fintype.card ι * ∑ σ, F j σ i) := sum_le_sum fun j _ => by
            simp only [himb, ← mul_sum]
            exact mul_le_mul_of_nonneg_right (hA.smooth _ i j)
              (mul_nonneg hpos.le (sum_nonneg fun σ _ => hF j σ i))
        _ = 2 ^ Fintype.card ι * (c / n * ∑ j, ∑ σ, F j σ i) := by
            rw [← mul_sum, ← mul_sum, mul_left_comm]
    rw [mul_left_comm] at h2
    exact le_of_mul_le_mul_left h2 hpos
  -- Sum over the message indices.
  set X : ℝ := ∑ j, ∑ σ, ∑ i, F j σ i
  have hsum : 2 * K * ε ≤ c / n * X := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => hindex i
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      show ∑ i, ∑ j, ∑ σ, F j σ i = X from
        sum_comm.trans (sum_congr rfl fun j _ => sum_comm)] at h
    linarith
  -- Each position carries little degree-one weight.
  set B : ℝ := K * (Fintype.card Γ - 1)
  have hΓ1 : (0 : ℝ) ≤ Fintype.card Γ - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (Fintype.card_pos (α := Γ)))
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hΓ1
  have hXsq : X ^ 2 ≤ n ^ 2 * B := by
    calc X ^ 2 ≤ n * ∑ j, (∑ σ, ∑ i, F j σ i) ^ 2 := by
          simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ)
            (f := fun j => ∑ σ, ∑ i, F j σ i)
      _ ≤ n * ∑ _j : P, B := mul_le_mul_of_nonneg_left
          (sum_le_sum fun j _ => sq_sum_sum_abs_fourierCoeff_fiber_le fun x => C x j)
          (Nat.cast_nonneg _)
      _ = n ^ 2 * B := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, sq]
  -- Square the bound, using `0 ≤ 2 K ε ≤ c / n * X` and `(X / n) ^ 2 ≤ B`, and divide by `K`.
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hsq : (2 * K * ε) ^ 2 ≤ c ^ 2 * B := by
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hXn : (X / n) ^ 2 ≤ B := by
      rcases hn0.eq_or_lt with hn | hn
      · rw [← hn, div_zero, sq, zero_mul]; exact hB
      · rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn)]; linarith
    calc (2 * K * ε) ^ 2 ≤ (c / n * X) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hK) hε) hsum 2
      _ = c ^ 2 * (X / n) ^ 2 := by rw [div_mul_eq_mul_div, mul_div_assoc, mul_pow]
      _ ≤ c ^ 2 * B := by gcongr
  rcases hK.eq_or_lt with hK0 | hKpos
  · rw [← hK0, mul_zero, zero_mul]
    exact mul_nonneg (sq_nonneg c) hΓ1
  · refine le_of_mul_le_mul_left ?_ hKpos
    calc K * (4 * K * ε ^ 2) = (2 * K * ε) ^ 2 := by
          rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_assoc K, mul_left_comm K,
            ← sq]
      _ ≤ c ^ 2 * B := hsq
      _ = K * (c ^ 2 * (Fintype.card Γ - 1)) := by dsimp only [B]; rw [mul_left_comm]

/-- **One-query locally decodable codes are short.** Original result: an explicit one-query bound
proved by a degree-one Fourier argument. A `(1, δ, ε)` locally decodable code with `0 < δ` and
`0 ≤ ε` from `ι`-bit messages to words over `Γ` satisfies `4 δ² |ι| ε² ≤ |Γ| - 1`, whatever its
length. Katz and Trevisan [KatzTrevisan2000] proved that one-query locally decodable codes have
bounded message length; this is a different inequality, polynomial in `|Γ| - 1` and in `δ²`, and
we did not find this form in the literature. -/
theorem IsLocalDecoder.four_mul_sq_mul_card_mul_sq_le [DecidableEq Γ] [Nonempty Γ]
    {C : (ι → Bool) → P → Γ} {δ ε : ℝ} {A : LocalDecoder ι P Γ} (hA : IsLocalDecoder C 1 δ ε A)
    (hδ : 0 < δ) (hε : 0 ≤ ε) : 4 * δ ^ 2 * Fintype.card ι * ε ^ 2 ≤ Fintype.card Γ - 1 := by
  classical
  obtain ⟨A', hA'⟩ := isSmoothCode_iff.mp (hA.isSmoothCode_of_one hδ)
  have h := hA'.four_mul_card_mul_sq_le hε
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hδ)] at h
  linarith

end Cslib.Code
