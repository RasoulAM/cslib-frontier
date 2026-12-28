/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square-root averaging and scaling lemmas

Cauchy–Schwarz bounds the mean square root by the square root of an upper bound on the mean
(`Finset.sum_sqrt_le_card_mul_sqrt`), `Cslib.ForMathlib.Finset.sum_range_sqrt_le` bounds
`∑ j ∈ range q, √j ≤ 2 / 3 * q * √q`, `Finset.sum_range_one_div_sqrt_succ_le`,
`Finset.sum_div_sqrt_cumsum_le`, and `Finset.fixed_step_sq_sum_le` give telescoping
inverse-square-root and fixed-step square-sum regret bounds, `Real.sqrt_div_mul_add_div_sqrt_div`
balances `√(a / b) * b + a / √(a / b) = 2 √(b * a)`, and
`Real.sqrt_mul_div_self` rescales square-root regret bounds to time averages. `Real.natCeil_sqrt_eq`
writes `⌈√m⌉₊` with the integer square root, the ceiling counterpart of Mathlib's
`Real.nat_floor_real_sqrt_eq_nat_sqrt`. `Real.sqrt_mul_le_add_div_two` is the two-term AM–GM
inequality `√(u v) ≤ (u + v) / 2` for nonnegative reals, and
`Cslib.ForMathlib.Real.one_div_den_le_sqrt_rat` bounds `1 / q.den ≤ √q` for every positive
rational `q`.

`Real.log_add_one_le_sqrt` is the bound `log (x + 1) ≤ √x` for `x ≥ 0`, which turns a product of
`deg v + 1` choices into a sum of square roots of degrees. [KhannaPuttermanSong2026] uses it in
the count of successful admissibility tests in batch processing (§3.2, p. 16) and in the proof of
Lemma 3.10 (§3.4, p. 20); the paper's `log` is the natural logarithm (§2, p. 11). Mathlib's
Cauchy–Schwarz inequality `Real.sum_sqrt_mul_sqrt_le` with one factor constant then gives
`∑ v ∈ s, √(d v) ≤ √#s * √(∑ v ∈ s, d v)`.

## References

* [S. Khanna, A. Putterman, J. Song, *A Deterministic Linear Time Algorithm for Minimum Spanning
  Tree*][KhannaPuttermanSong2026]
-/

public section

namespace Finset

/-- Cauchy–Schwarz averaging: if `∑ i ∈ s, F i ≤ #s * B`, then `∑ i ∈ s, √(F i) ≤ #s * √B`. -/
theorem sum_sqrt_le_card_mul_sqrt {ι : Type*} (s : Finset ι) {F : ι → ℝ}
    (hF : ∀ i ∈ s, 0 ≤ F i) {B : ℝ} (hB : 0 ≤ B) (hsum : ∑ i ∈ s, F i ≤ #s * B) :
    ∑ i ∈ s, Real.sqrt (F i) ≤ #s * Real.sqrt B := by
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (F i))
  have hsq : ∑ i ∈ s, Real.sqrt (F i) ^ 2 = ∑ i ∈ s, F i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hF i hi)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsq] at hcs
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => Real.sqrt_nonneg _) (by positivity)
    two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt hB]
  nlinarith [(by positivity : (0 : ℝ) ≤ #s)]

/-- Telescoping inverse-square-root bound `∑ t < T + 1, 1 / √(t + 1) ≤ 2 √(T + 1) - 1`. -/
theorem sum_range_one_div_sqrt_succ_le (T : ℕ) :
    ∑ t ∈ range (T + 1), 1 / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt ((T : ℝ) + 1) - 1 := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [sum_range_succ, Nat.cast_add_one]
    set r := Real.sqrt ((T : ℝ) + 1)
    set s := Real.sqrt ((T : ℝ) + 1 + 1)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hid : s ^ 2 - r ^ 2 + (s - r) ^ 2 = 2 * (s - r) * s := by ring
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_add_one_pos T).le] at hid
    have hstep : 1 / s ≤ 2 * (s - r) := (div_le_iff₀ hs).mpr (by linarith [sq_nonneg (s - r)])
    linarith

/-- Telescoping square-root bound for cumulative sums: for any nonnegative sequence `a : ℕ → ℝ`
and `ε ≥ 0`,
`∑ t ∈ range T, a t / √(ε + ∑ s ∈ range (t + 1), a s) ≤ 2 * (√(ε + ∑ t ∈ range T, a t) - √ε)`.
Works even at `ε = 0` when an initial prefix of `a` vanishes (using `0 / 0 = 0`). -/
theorem sum_div_sqrt_cumsum_le {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) {ε : ℝ} (hε : 0 ≤ ε)
    (T : ℕ) :
    ∑ t ∈ range T, a t / Real.sqrt (ε + ∑ s ∈ range (t + 1), a s) ≤
      2 * (Real.sqrt (ε + ∑ t ∈ range T, a t) - Real.sqrt ε) := by
  let S (t : ℕ) := ε + ∑ s ∈ range t, a s
  calc
    _ ≤ ∑ t ∈ range T, 2 * (Real.sqrt (S (t + 1)) - Real.sqrt (S t)) := by
      refine sum_le_sum fun t _ => ?_
      have hS₀ : 0 ≤ S t := add_nonneg hε (sum_nonneg fun s _ => ha s)
      have hS₁ : S (t + 1) = S t + a t := by simp only [S, sum_range_succ, add_assoc]
      have hSn : 0 ≤ S (t + 1) := hS₁.symm ▸ add_nonneg hS₀ (ha t)
      change a t / Real.sqrt (S (t + 1)) ≤ _
      rcases hSn.eq_or_lt with h0 | hpos
      · obtain ⟨ha0, hS0⟩ : a t = 0 ∧ S t = 0 := ⟨by linarith [ha t], by linarith [ha t]⟩
        simp [ha0, hS0, ← h0]
      · rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
        nlinarith [Real.sq_sqrt hpos.le, Real.sq_sqrt hS₀,
          sq_nonneg (Real.sqrt (S (t + 1)) - Real.sqrt (S t))]
    _ = _ := by
      rw [← mul_sum, sum_range_sub (fun t => Real.sqrt (S t)) T]
      simp [S]

/-- Fixed-step `O(G * B * √T)` balance for a finite sum of squares: with `c = B / (G * √T)`,
`|d| ≤ B`, and `|g t| ≤ G` for `t < T` (`T > 0`),
`d ^ 2 / (2 * c) + c / 2 * ∑ t < T, (g t) ^ 2 ≤ G * B * √T`. -/
theorem fixed_step_sq_sum_le {B G d : ℝ} {g : ℕ → ℝ} {T : ℕ}
    (hB : 0 < B) (hG : 0 < G) (hT : 0 < T) (hd : |d| ≤ B) (hg : ∀ t < T, |g t| ≤ G) :
    let c := B / (G * Real.sqrt (T : ℝ))
    d ^ 2 / (2 * c) + c / 2 * ∑ t ∈ range T, (g t) ^ 2 ≤ G * B * Real.sqrt (T : ℝ) := by
  intro c
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTr
  have hGs : 0 < G * Real.sqrt (T : ℝ) := mul_pos hG hsT
  have hc : 0 < c := div_pos hB hGs
  have hc_mul : c * (G * Real.sqrt (T : ℝ)) = B := div_mul_cancel₀ B hGs.ne'
  have h1 : d ^ 2 / (2 * c) ≤ G * B * Real.sqrt (T : ℝ) / 2 := by
    calc d ^ 2 / (2 * c) ≤ B ^ 2 / (2 * c) :=
          div_le_div_of_nonneg_right (sq_abs d ▸ pow_le_pow_left₀ (abs_nonneg d) hd 2)
            (by positivity)
      _ = G * B * Real.sqrt (T : ℝ) / 2 := by
          rw [div_eq_iff (by positivity)]
          linear_combination B * hc_mul.symm
  have hsum : ∑ t ∈ range T, (g t) ^ 2 ≤ (T : ℝ) * G ^ 2 :=
    (sum_le_sum fun t ht =>
      sq_abs (g t) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg t (mem_range.mp ht)) 2).trans_eq (by simp)
  have h2 : c / 2 * ((T : ℝ) * G ^ 2) = G * B * Real.sqrt (T : ℝ) / 2 := by
    have hTsq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) := (Real.mul_self_sqrt hTr.le).symm
    linear_combination (G * Real.sqrt (T : ℝ) / 2) * hc_mul + (c / 2 * G ^ 2) * hTsq
  linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg hc.le zero_le_two)]

end Finset

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- The sum of square roots `∑ j ∈ range q, √j` is bounded above by `(2 / 3) * q * √q`. -/
theorem sum_range_sqrt_le (q : ℕ) :
    ∑ j ∈ range q, Real.sqrt j ≤ 2 / 3 * q * Real.sqrt q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    apply (add_le_add_left ih _).trans
    have hs := Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have ht := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q + 1)
    rw [← sub_nonneg]
    have e : 2 / 3 * ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) -
        (2 / 3 * q * Real.sqrt q + Real.sqrt q) =
        (Real.sqrt ((q : ℝ) + 1) - Real.sqrt q) ^ 2 *
          (2 * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) / 3 := by
      linear_combination (-(2 / 3) * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) * ht +
        (-(Real.sqrt q / 3)) * hs
    rw [e]
    positivity

end Cslib.ForMathlib.Finset

/-- Balanced AM–GM tuning identity: for `a > 0` and `b > 0`, choosing `η = √(a / b)` balances
`η * b + a / η = 2 * √(b * a)`. -/
theorem Real.sqrt_div_mul_add_div_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a / b) * b + a / √(a / b) = 2 * √(b * a) := by
  rw [Real.sqrt_div ha.le, Real.sqrt_mul hb.le]
  have hsa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have h1 : √a / √b * b = √b * √a := by
    rw [div_mul_eq_mul_div, div_eq_iff hsb]
    linear_combination √a * (Real.mul_self_sqrt hb.le).symm
  have h2 : a / (√a / √b) = √b * √a := by
    rw [div_div_eq_mul_div, div_eq_iff hsa]
    linear_combination √b * (Real.mul_self_sqrt ha.le).symm
  linarith

/-- Two-term AM–GM inequality: `√(u v) ≤ (u + v) / 2` for nonnegative reals `u, v`. -/
theorem Real.sqrt_mul_le_add_div_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √(u * v) ≤ (u + v) / 2 := by
  rw [Real.sqrt_mul hu]
  nlinarith [sq_nonneg (√u - √v), Real.mul_self_sqrt hu, Real.mul_self_sqrt hv]

/-- Dividing the square root of `T * L` by `T > 0` yields `√(L / T)`. -/
theorem Real.sqrt_mul_div_self {T L : ℝ} (hT : 0 < T) : √(T * L) / T = √(L / T) := by
  have hs : √T * √T = T := Real.mul_self_sqrt hT.le
  have hs0 : 0 < √T := Real.sqrt_pos.mpr hT
  rw [Real.sqrt_mul hT.le, Real.sqrt_div' L hT.le, div_eq_div_iff hT.ne' hs0.ne']
  linear_combination √L * hs

/-- `log (x + 1) ≤ √x` for `x ≥ 0`, the bound used in [KhannaPuttermanSong2026] for the count of
successful admissibility tests in batch processing (§3.2, p. 16) and in the proof of Lemma 3.10
(§3.4, p. 20). With `s = √x`, the cubic Taylor polynomial
`1 + s + s² / 2 + s³ / 6 ≤ exp s` already dominates `1 + s²`. -/
theorem Real.log_add_one_le_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (x + 1) ≤ √x := by
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  have hxs : x = √x ^ 2 := (Real.sq_sqrt hx).symm
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.sum_le_exp_of_nonneg hs 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith [mul_nonneg hs (sq_nonneg (√x - 3 / 2))]

/-- The ceiling of `√m` as an integer square root: `⌈√m⌉₊ = Nat.sqrt (m - 1) + 1` for `m ≠ 0`. -/
theorem Real.natCeil_sqrt_eq (m : ℕ) :
    ⌈Real.sqrt (m : ℝ)⌉₊ = if m = 0 then 0 else Nat.sqrt (m - 1) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  simp only [hm.ne', ↓reduceIte]
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one,
    Real.lt_sqrt (Nat.cast_nonneg _), Real.sqrt_le_iff]
  have hlt : m - 1 < ((m - 1).sqrt + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (m - 1)
    rwa [← sq] at h
  exact ⟨by exact_mod_cast (Nat.sqrt_le' (m - 1)).trans_lt (Nat.sub_lt hm one_pos),
    ⟨by positivity, by exact_mod_cast (by omega : m ≤ ((m - 1).sqrt + 1) ^ 2)⟩⟩

namespace Cslib.ForMathlib.Real

/-- Every positive rational `q` satisfies `1 / q.den ≤ √q`. -/
theorem one_div_den_le_sqrt_rat {q : ℚ} (hq : 0 < q) :
    1 / (q.den : ℝ) ≤ Real.sqrt (q : ℝ) := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hnum_ge : (1 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast Rat.num_pos.mpr hq
  refine (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  rw [Rat.cast_def, div_pow, one_pow, sq, ← div_div]
  exact (div_le_self (by positivity) (by exact_mod_cast q.pos)).trans
    (div_le_div_of_nonneg_right hnum_ge hden_pos.le)

end Cslib.ForMathlib.Real
