/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxMarginCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Linear phase of a rational transfer function, over a box of parameters

A filter has linear phase on a band if it delays all frequencies of the band by the same time `τ`:
the phase of `H (i ω)` is `-ω τ`, up to an error `δ`. `IsLinearPhase h S τ δ` states this relative
to the value at DC, so a gain and a polarity do not matter.

## The certificate

Let `H = N / D`, with polynomials in `s` and in parameters. `exp (i ω τ)` is replaced by a
polynomial `E` with nearly the same phase. The modulus of `E` does not matter, so its degree can be
lower than that of a Taylor polynomial with the same error in the phase. That error is bounded by
the odd part of `E (s) T (-s)`, for a Taylor polynomial `T` of `exp (τ s)` (`advanceParts`).

The phase of `w = N (i ω) E (i ω) conj (D (i ω))` is then bounded on consecutive steps of the band
(`PhaseStep`), by inequalities `γ |Y|² < |X|²` between polynomials that `BoxGain.partCheck` decides:

* `PhaseShape.disc ε`: `|N E - D| < ε |D|` puts `N E / D` in the disc of radius `ε` around `1`.
  This serves the low frequencies, where `ω = 0` is a point of the band.
* `PhaseShape.sector a b`: for `K (s) = a ± s - b s²` the two inequalities `Re (K (i ω) w) > 0`,
  written as `|D - K N E|² < |D + K N E|²`, say that `ω |Im w| < (a + b ω²) Re w`. The tangent
  `a / ω + b ω` of the allowed angle is least at `ω = √(a / b)` and flat there, so one step covers a
  wide band.

Angles are compared with tangents by `x ≤ tan x`, which costs a relative error of about `δ² / 3`.

The delay follows the parameters `p`: it is `τ + Δ`, with `Δ = ∑ⱼ cⱼ (pⱼ - mⱼ)` for the middle `mⱼ`
of each range (`shiftPoly`). The factor `exp (i ω Δ)` is replaced by `1 + i ω Δ`, whose phase is off
by at most `|ω Δ|³` (`abs_arg_mul_exp_le`). Without this, one delay would have to serve the whole
box.

## Refutation

The delay is not known when a claim is refuted. `IsLinearPhase.re_pos_and_im_sq_le` is free of it:
at two frequencies `p η` and `q η` of the band, `H (i p η)^q conj (H (i q η))^p` (relative to DC)
has a phase of at most `(p + q) δ`.

## Main results

* `Cslib.LinearAlgebra.LinearPhaseCert.isLinearPhase_of_check`.
* `Cslib.LinearAlgebra.IsLinearPhase.re_pos_and_im_sq_le`.
-/

public section

open Polynomial Complex Set
open scoped ComplexConjugate

namespace Cslib.LinearAlgebra

/-- **Linear phase**: over the angular frequencies `S`, the response `h (i ω)` relative to its
value at DC is within the angle `δ` of the pure delay `exp (-i ω τ)`. The values are not `0`,
where a phase would mean nothing. -/
@[expose] def IsLinearPhase (h : ℂ → ℂ) (S : Set ℝ) (τ δ : ℝ) : Prop :=
  h 0 ≠ 0 ∧ ∀ ω ∈ S, h ((ω : ℂ) * I) ≠ 0 ∧
    |arg (h ((ω : ℂ) * I) / h 0 * exp (((ω * τ : ℝ) : ℂ) * I))| ≤ δ

/-! ### Refutation -/

/-- A number in polar form, by its phase after a rotation. -/
private theorem eq_norm_mul_exp (a : ℂ) (x : ℝ) :
    a = ‖a‖ * exp (((arg (a * exp ((x : ℂ) * I)) - x : ℝ) : ℂ) * I) := by
  have h := norm_mul_exp_arg_mul_I (a * exp ((x : ℂ) * I))
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one] at h
  push_cast
  rw [sub_mul, exp_sub, ← mul_div_assoc, h, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- **A bound on the phase that is free of the delay.** For a response with linear phase and
frequencies `p η` and `q η` of the band, the number `(h (i p η) / h 0)^q conj (h (i q η) / h 0)^p`
has a phase of at most `(p + q) δ`. -/
theorem IsLinearPhase.re_pos_and_im_sq_le {h : ℂ → ℂ} {S : Set ℝ} {τ δ : ℝ}
    (H : IsLinearPhase h S τ δ) {η : ℝ} {p q : ℕ} (hp : p * η ∈ S) (hq : q * η ∈ S)
    (hδ : (p + q) * δ < Real.pi / 2) {z : ℂ}
    (hz : z = (h (((p * η : ℝ) : ℂ) * I) / h 0) ^ q *
      conj (h (((q * η : ℝ) : ℂ) * I) / h 0) ^ p) :
    0 < z.re ∧ z.im ^ 2 ≤ ((p + q) * δ) ^ 2 * normSq z := by
  obtain ⟨h0, H⟩ := H
  obtain ⟨ha0, hα⟩ := H _ hp
  obtain ⟨hb0, hβ⟩ := H _ hq
  set a := h (((p * η : ℝ) : ℂ) * I) / h 0
  set b := h (((q * η : ℝ) : ℂ) * I) / h 0
  have ea := eq_norm_mul_exp a (p * η * τ)
  have eb := eq_norm_mul_exp b (q * η * τ)
  set α := arg (a * exp (((p * η * τ : ℝ) : ℂ) * I))
  set β := arg (b * exp (((q * η * τ : ℝ) : ℂ) * I))
  set R := ‖a‖ ^ q * ‖b‖ ^ p
  have hR : 0 < R := by
    have := norm_pos_iff.2 (div_ne_zero ha0 h0)
    have := norm_pos_iff.2 (div_ne_zero hb0 h0)
    positivity
  have hθ : |q * α - p * β| ≤ (p + q) * δ := by
    calc |q * α - p * β| ≤ |q * α| + |p * β| := abs_sub _ _
      _ = q * |α| + p * |β| := by rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ q * δ + p * δ := by gcongr
      _ = (p + q) * δ := by ring
  have hz' : z = (R : ℂ) * exp (((q * α - p * β : ℝ) : ℂ) * I) := by
    rw [hz, ea, eb, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_pow,
      mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, mul_mul_mul_comm,
      ← Complex.exp_add]
    simp only [R]
    push_cast
    congr 2
    ring
  have hre : z.re = R * Real.cos (q * α - p * β) := by
    rw [hz', re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : z.im = R * Real.sin (q * α - p * β) := by
    rw [hz', im_ofReal_mul, exp_ofReal_mul_I_im]
  have hn : normSq z = R ^ 2 := by
    rw [normSq_eq_norm_sq, hz', norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg hR.le, mul_one]
  constructor
  · rw [hre]
    exact mul_pos hR (Real.cos_pos_of_mem_Ioo (abs_lt.1 (hθ.trans_lt hδ)))
  · rw [him, hn, mul_pow, mul_comm]
    have h1 := abs_le.1 (Real.abs_sin_le_abs.trans hθ)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' h1.1 h1.2) (sq_nonneg R)

/-! ### Angles -/

private theorem abs_arg_le_of_abs_im_le {z : ℂ} {T : ℝ} (hre : 0 < z.re)
    (him : |z.im| ≤ T * z.re) : |arg z| ≤ T := by
  have harg : |arg z| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (.inl hre)
  have htan : Real.tan |arg z| = |z.im| / z.re := by
    rcases abs_cases (arg z) with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h, tan_arg, abs_of_nonneg (arg_nonneg_iff.1 h0)]
    · rw [h, Real.tan_neg, tan_arg, abs_of_neg (arg_neg_iff.1 h0), neg_div]
  calc |arg z| ≤ Real.tan |arg z| := Real.le_tan (abs_nonneg _) harg
    _ = |z.im| / z.re := htan
    _ ≤ T := (div_le_iff₀ hre).2 him

private theorem abs_arg_mul_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |arg x| + |arg y| < Real.pi) : |arg (x * y)| ≤ |arg x| + |arg y| := by
  have h1 := abs_lt.1 ((abs_add_le _ _).trans_lt h)
  rw [(arg_mul_eq_add_arg_iff hx hy).2 ⟨h1.1, h1.2.le⟩]
  exact abs_add_le _ _

/-- The phase of `w e` from that of `w E`, and from `e conj E`, which has a real part of at least
`l` and an imaginary part of at most `r`. -/
private theorem abs_arg_le_of_near {w e E : ℂ} {T l r δ : ℝ} (hl : 0 < l)
    (h₁ : l ≤ (e * conj E).re) (h₂ : |(e * conj E).im| ≤ r) (hre : 0 < (w * E).re)
    (him : |(w * E).im| ≤ T * (w * E).re) (hT : T + r / l ≤ δ) (hδ : δ ≤ 3) :
    |arg (w * e)| ≤ δ := by
  have hne : w * E ≠ 0 := fun h => by simp [h] at hre
  have hE0 : 0 < normSq E := normSq_pos.2 (right_ne_zero_of_mul hne)
  have hpos : 0 < (e * conj E).re := hl.trans_le h₁
  have hy : |arg (e * conj E)| ≤ r / l := by
    refine abs_arg_le_of_abs_im_le hpos ?_
    calc |(e * conj E).im| ≤ r := h₂
      _ = r / l * l := (div_mul_cancel₀ _ hl.ne').symm
      _ ≤ r / l * (e * conj E).re :=
          mul_le_mul_of_nonneg_left h₁ (div_nonneg ((abs_nonneg _).trans h₂) hl.le)
  have key : ((normSq E : ℝ) : ℂ) * (w * e) = w * E * (e * conj E) := by
    rw [normSq_eq_conj_mul_self]
    ring
  rw [← arg_ofReal_mul hE0, key]
  have hsum := (add_le_add (abs_arg_le_of_abs_im_le hre him) hy).trans hT
  exact (abs_arg_mul_le hne (fun h => by simp [h] at hpos)
    (hsum.trans_lt (hδ.trans_lt Real.pi_gt_three))).trans hsum

/-- A value in the disc of radius `ε` around `1`, up to the factor `|d|²`. -/
private theorem im_le_of_disc {d m : ℂ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h : 1 / ε ^ 2 * normSq (d - m) < normSq d) :
    0 < (m * conj d).re ∧ |(m * conj d).im| ≤ ε / (1 - ε) * (m * conj d).re := by
  have hd : 0 < ‖d‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, map_zero] at h
    exact absurd h (not_lt.2 (by have := normSq_nonneg (0 - m); positivity))
  have h1 : ‖d - m‖ ≤ ε * ‖d‖ := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, one_div, inv_mul_lt_iff₀ (by positivity),
      ← mul_pow] at h
    exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) h).le
  have h2 : ‖(d - m) * conj d‖ ≤ ε * ‖d‖ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, sq, ← mul_assoc]
    gcongr
  have hm : m * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) - (d - m) * conj d := by
    rw [sub_mul, mul_conj, normSq_eq_norm_sq]
    ring
  have h3 := abs_le.1 ((abs_re_le_norm _).trans h2)
  have hre : (1 - ε) * ‖d‖ ^ 2 ≤ (m * conj d).re := by
    rw [hm, sub_re, ofReal_re]
    linarith [h3.2]
  refine ⟨lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hre, ?_⟩
  calc |(m * conj d).im| = |((d - m) * conj d).im| := by
        rw [hm, sub_im, ofReal_im, zero_sub, abs_neg]
    _ ≤ ε * ‖d‖ ^ 2 := (abs_im_le_norm _).trans h2
    _ = ε / (1 - ε) * ((1 - ε) * ‖d‖ ^ 2) := by
        have : 1 - ε ≠ 0 := by linarith
        field_simp
    _ ≤ ε / (1 - ε) * (m * conj d).re :=
        mul_le_mul_of_nonneg_left hre (div_nonneg hε.le (by linarith))

/-- `|d - m|² < |d + m|²` is `0 < Re (m conj d)`. -/
private theorem re_mul_conj_pos {d m : ℂ} (h : normSq (d + -1 * m) < normSq (d + m)) :
    0 < (m * conj d).re := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, one_re, one_im, conj_re,
    conj_im] at h ⊢
  linarith

/-- The two half planes of a sector. -/
private theorem im_le_of_sector {w : ℂ} {a b ω T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hω : 0 < ω)
    (hT : a + b * ω ^ 2 ≤ T * ω) (h₁ : 0 < (((a + b * ω ^ 2 : ℝ) + (ω : ℂ) * I) * w).re)
    (h₂ : 0 < (((a + b * ω ^ 2 : ℝ) - (ω : ℂ) * I) * w).re) :
    0 < w.re ∧ |w.im| ≤ T * w.re := by
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re,
    I_im] at h₁ h₂
  have hq : 0 ≤ a + b * ω ^ 2 := by positivity
  have hw : 0 < w.re := by
    by_contra hw
    have := mul_nonpos_of_nonneg_of_nonpos hq (not_lt.1 hw)
    linarith
  refine ⟨hw, ?_⟩
  have h3 : ω * |w.im| ≤ (a + b * ω ^ 2) * w.re := by
    rcases abs_cases w.im with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  refine le_of_mul_le_mul_left (h3.trans ?_) hω
  calc (a + b * ω ^ 2) * w.re ≤ T * ω * w.re := by gcongr
    _ = ω * (T * w.re) := by ring

/-- The tangent `a / ω + b ω` is convex in `ω`. -/
private theorem tangent_le {a b lo hi ω T : ℝ} (hb : 0 ≤ b) (hlo : 0 < lo) (hω : ω ∈ Icc lo hi)
    (h₁ : a / lo + b * lo ≤ T) (h₂ : a / hi + b * hi ≤ T) : a + b * ω ^ 2 ≤ T * ω := by
  have hhi : 0 < hi := hlo.trans_le (hω.1.trans hω.2)
  have h1 : a + b * lo ^ 2 ≤ T * lo := by
    have := mul_le_mul_of_nonneg_right h₁ hlo.le
    rw [add_mul, div_mul_cancel₀ _ hlo.ne'] at this
    linarith
  have h2 : a + b * hi ^ 2 ≤ T * hi := by
    have := mul_le_mul_of_nonneg_right h₂ hhi.le
    rw [add_mul, div_mul_cancel₀ _ hhi.ne'] at this
    linarith
  rcases (hω.1.trans hω.2).eq_or_lt with h | h
  · rw [← h] at hω
    rw [le_antisymm hω.2 hω.1]
    exact h1
  · have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hω.2)
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hω.1)
    have h5 := mul_nonneg hb (mul_nonneg (mul_nonneg (sub_nonneg.2 hω.1) (sub_nonneg.2 hω.2))
      (sub_nonneg.2 h.le))
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
    linarith

/-- For a small angle `x`, the factor `1 + i x` in place of `exp (i x)` changes the phase by at most
`|x|³`. -/
private theorem abs_arg_mul_exp_le {z : ℂ} {x X T : ℝ} (hz : z ≠ 0) (hx : |x| ≤ X) (hX : X ≤ 1)
    (h : |arg (z * (1 + x * I))| ≤ T) (hT : T + X ^ 3 ≤ 3) :
    |arg (z * exp ((x : ℂ) * I))| ≤ T + X ^ 3 := by
  have hF : (1 : ℂ) + x * I ≠ 0 := fun h0 => by simpa using congrArg re h0
  set y := |x|
  have hy : 0 ≤ y := abs_nonneg x
  have h1 := hx.trans hX
  have hc := Real.one_sub_sq_div_two_le_cos (x := y)
  have hc0 : 0 < Real.cos y := by nlinarith
  have hs0 : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_gt_three])
  have hs : y * Real.cos y ≤ Real.sin y := by
    have := Real.le_tan hy (by linarith [Real.pi_gt_three])
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc0] at this
  have hre : (exp ((x : ℂ) * I) * conj (1 + x * I)).re = Real.cos y + y * Real.sin y := by
    simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, conj_re, conj_im, add_re, add_im,
      mul_im, one_re, one_im, ofReal_re, ofReal_im, I_re, I_im]
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;>
      simp only [y, h, Real.cos_neg, Real.sin_neg] <;>
      ring
  have him : |(exp ((x : ℂ) * I) * conj (1 + x * I)).im| = Real.sin y - y * Real.cos y := by
    rw [← abs_of_nonneg (sub_nonneg.2 hs)]
    simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, conj_re, conj_im, add_re, add_im,
      mul_re, one_re, one_im, ofReal_re, ofReal_im, I_re, I_im]
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [y, h, Real.cos_neg, Real.sin_neg]
    · congr 1
      ring
    · rw [← abs_neg]
      congr 1
      ring
  have hy2 : 1 / 2 ≤ Real.cos y + y * Real.sin y := by nlinarith [mul_nonneg hy hs0]
  have hbound : |arg (exp ((x : ℂ) * I) * conj (1 + x * I))| ≤ X ^ 3 := by
    refine (abs_arg_le_of_abs_im_le (T := y ^ 3) (by rw [hre]; linarith) ?_).trans (by gcongr)
    rw [hre, him]
    have h2 := mul_le_mul_of_nonneg_left hc hy
    have h3 := mul_le_mul_of_nonneg_left hy2 (pow_nonneg hy 3)
    linarith [Real.sin_le hy]
  have key : ((normSq (1 + x * I) : ℝ) : ℂ) * (z * exp ((x : ℂ) * I)) =
      z * (1 + x * I) * (exp ((x : ℂ) * I) * conj (1 + x * I)) := by
    rw [normSq_eq_conj_mul_self]
    ring
  have hsum := add_le_add h hbound
  rw [← arg_ofReal_mul (normSq_pos.2 hF), key]
  exact (abs_arg_mul_le (mul_ne_zero hz hF)
    (mul_ne_zero (exp_ne_zero _) ((_root_.map_ne_zero _).2 hF))
    ((hsum.trans hT).trans_lt Real.pi_gt_three)).trans hsum

/-! ### Polynomials with the phase of a delay -/

/-- The coefficients of the Taylor polynomial of `exp (τ s)` with `n` terms. -/
@[expose] def expCoeffs (τ : ℚ) (n : ℕ) : List ℚ :=
  (List.range n).map fun k => τ ^ k / k.factorial

private theorem aeval_expCoeffs (τ : ℚ) (n : ℕ) (z : ℂ) :
    aeval z (ofCoeffList (expCoeffs τ n)) = ∑ k ∈ Finset.range n, (z * τ) ^ k / k.factorial := by
  have hd (k : ℕ) : (ofCoeffList (expCoeffs τ n)).coeff k =
      if k < n then τ ^ k / k.factorial else 0 := by
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, expCoeffs, List.getElem?_map]
    split_ifs with hk <;> simp [hk]
  have hdeg : (ofCoeffList (expCoeffs τ n)).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    rw [hd, ite_eq_right (by omega)]
  rw [aeval_eq_sum_range' hdeg, Finset.sum_range_succ, hd, ite_eq_right (lt_irrefl n), zero_smul,
    add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hd, ite_eq_left (Finset.mem_range.1 hk), Algebra.smul_def, eq_ratCast]
  push_cast
  ring

/-- `∑ₖ |cₖ| hiᵏ`, a bound of the polynomial for `|s| ≤ hi`. -/
@[expose] def absEval (hi : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => |c| + hi * absEval hi cs

/-- `c₀ - ∑ₖ |cₖ| hiᵏ` over `k ≥ 1`, a lower bound of the polynomial on `[0, hi]`. -/
@[expose] def lowEval (hi : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c - hi * absEval hi cs

private theorem norm_aeval_le_absEval {hi : ℚ} {z : ℂ} (hz : ‖z‖ ≤ hi) :
    ∀ cs : List ℚ, ‖aeval z (ofCoeffList cs)‖ ≤ absEval hi cs
  | [] => by simp [absEval]
  | c :: cs => by
    rw [ofCoeffList_cons, map_add, aeval_C, map_mul, aeval_X, absEval]
    push_cast
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_mul]
    exact mul_le_mul hz (norm_aeval_le_absEval hz cs) (norm_nonneg _) ((norm_nonneg _).trans hz)

private theorem abs_aeval_le_absEval {hi : ℚ} {x : ℝ} (hx : |x| ≤ hi) (cs : List ℚ) :
    |aeval x (ofCoeffList cs)| ≤ absEval hi cs := by
  have := norm_aeval_le_absEval (z := (x : ℂ)) (by rwa [norm_real]) cs
  rwa [← coe_algebraMap, aeval_algebraMap_apply, coe_algebraMap, norm_real] at this

private theorem lowEval_le_aeval {hi : ℚ} {x : ℝ} (hx : |x| ≤ hi) :
    ∀ cs : List ℚ, (lowEval hi cs : ℝ) ≤ aeval x (ofCoeffList cs)
  | [] => by simp [lowEval]
  | c :: cs => by
    have h : |x * aeval x (ofCoeffList cs)| ≤ hi * absEval hi cs := by
      rw [abs_mul]
      exact mul_le_mul hx (abs_aeval_le_absEval hx cs) (abs_nonneg _) ((abs_nonneg _).trans hx)
    rw [ofCoeffList_cons, map_add, aeval_C, map_mul, aeval_X, lowEval, eq_ratCast]
    push_cast
    linarith [(abs_le.1 h).1]

private theorem norm_exp_sub_expCoeffs_le {τ hi : ℚ} {n : ℕ} (hn : 2 * (|τ| * hi) ≤ n + 1)
    {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ hi) :
    ‖exp (((ω * τ : ℝ) : ℂ) * I) - aeval ((ω : ℂ) * I) (ofCoeffList (expCoeffs τ n))‖ ≤
      ((2 * (|τ| * hi) ^ n / n.factorial : ℚ) : ℝ) := by
  have hx : ‖((ω * τ : ℝ) : ℂ) * I‖ = |(τ : ℝ)| * ω := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm]
  have hle : |(τ : ℝ)| * ω ≤ |(τ : ℝ)| * hi := by gcongr
  have hn' : 2 * (|(τ : ℝ)| * hi) ≤ n + 1 := by exact_mod_cast hn
  have h1 := exp_bound' (x := ((ω * τ : ℝ) : ℂ) * I) (n := n) (by
    rw [hx, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [hx] at h1
  rw [aeval_expCoeffs, show ∑ k ∈ Finset.range n, ((ω : ℂ) * I * τ) ^ k / k.factorial =
    ∑ k ∈ Finset.range n, (((ω * τ : ℝ) : ℂ) * I) ^ k / k.factorial from
      Finset.sum_congr rfl fun k _ => by push_cast; ring]
  refine h1.trans ?_
  push_cast
  rw [mul_div_assoc, mul_comm]
  gcongr

/-- The even and odd part, on the imaginary axis, of `E (s) T (-s)` for the Taylor polynomial `T` of
`exp (τ s)` with `n` terms. If `E (i ω)` has the phase `ω τ`, the odd part is nearly zero. -/
@[expose] def advanceParts (τ : ℚ) (es : List ℚ) (n : ℕ) : List ℚ × List ℚ :=
  evenOdd (CoeffList.mul es (expCoeffs (-τ) n))

/-- The error of the Taylor polynomial, times a bound of `E`. -/
@[expose] def advanceTail (τ hi : ℚ) (es : List ℚ) (n : ℕ) : ℚ :=
  absEval hi es * (2 * (|τ| * hi) ^ n / n.factorial)

/-- A lower bound of the real part of `E (i ω) exp (-i ω τ)` for `ω ≤ hi`. -/
@[expose] def advanceRe (τ hi : ℚ) (es : List ℚ) (n : ℕ) : ℚ :=
  lowEval (hi ^ 2) (advanceParts τ es n).1 - advanceTail τ hi es n

/-- A bound of its imaginary part. -/
@[expose] def advanceIm (τ hi : ℚ) (es : List ℚ) (n : ℕ) : ℚ :=
  hi * absEval (hi ^ 2) (advanceParts τ es n).2 + advanceTail τ hi es n

/-- `E (i ω) exp (-i ω τ)` in even and odd part, up to the error of the Taylor polynomial. -/
private theorem exists_advance_eq {τ hi : ℚ} {es : List ℚ} {n : ℕ}
    (hn : 2 * (|τ| * hi) ≤ n + 1) {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ hi) :
    ∃ t : ℂ, ‖t‖ ≤ advanceTail τ hi es n ∧
      conj (exp (((ω * τ : ℝ) : ℂ) * I) * conj (aeval ((ω : ℂ) * I) (ofCoeffList es))) =
        ((aeval (ω ^ 2) (ofCoeffList (advanceParts τ es n).1) : ℝ) : ℂ) +
          (ω : ℂ) * I * ((aeval (ω ^ 2) (ofCoeffList (advanceParts τ es n).2) : ℝ) : ℂ) + t := by
  set E := aeval ((ω : ℂ) * I) (ofCoeffList es)
  set T := aeval ((ω : ℂ) * I) (ofCoeffList (expCoeffs (-τ) n))
  set e := exp (((ω * (-τ : ℚ) : ℝ) : ℂ) * I)
  have hz : ‖(ω : ℂ) * I‖ ≤ hi := by
    rwa [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0]
  refine ⟨E * (e - T), ?_, ?_⟩
  · rw [norm_mul, advanceTail, Rat.cast_mul]
    have h1 := norm_exp_sub_expCoeffs_le (τ := -τ) (n := n) (by rwa [abs_neg]) h0 hω
    rw [abs_neg] at h1
    exact mul_le_mul (norm_aeval_le_absEval hz es) h1 (norm_nonneg _)
      ((norm_nonneg _).trans (norm_aeval_le_absEval hz es))
  · have h1 : E * T = aeval ((ω : ℂ) * I) (ofCoeffList (CoeffList.mul es (expCoeffs (-τ) n))) := by
      rw [CoeffList.ofCoeffList_mul, map_mul]
    have he : conj (exp (((ω * τ : ℝ) : ℂ) * I)) = e := by
      rw [← exp_conj, map_mul, conj_ofReal, conj_I]
      simp only [e]
      push_cast
      ring_nf
    rw [advanceParts, ← aeval_evenOdd, ← h1, map_mul, conj_conj, he]
    ring

private theorem advance_spec {τ hi : ℚ} {es : List ℚ} {n : ℕ} (hn : 2 * (|τ| * hi) ≤ n + 1)
    {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ hi) :
    let y := exp (((ω * τ : ℝ) : ℂ) * I) * conj (aeval ((ω : ℂ) * I) (ofCoeffList es))
    advanceRe τ hi es n ≤ y.re ∧ |y.im| ≤ advanceIm τ hi es n := by
  intro y
  obtain ⟨t, ht, hy⟩ := exists_advance_eq (es := es) hn h0 hω
  set P := advanceParts τ es n
  have hu : |ω ^ 2| ≤ ((hi ^ 2 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (sq_nonneg ω)]
    push_cast
    gcongr
  have h1 := lowEval_le_aeval hu P.1
  have h2 := abs_aeval_le_absEval hu P.2
  constructor
  · have hre : y.re = aeval (ω ^ 2) (ofCoeffList P.1) + t.re := by
      rw [← conj_re, hy]
      simp
    rw [hre, advanceRe, Rat.cast_sub]
    linarith [(abs_le.1 ((abs_re_le_norm _).trans ht)).1]
  · have him : -y.im = ω * aeval (ω ^ 2) (ofCoeffList P.2) + t.im := by
      rw [← conj_im, hy]
      simp
    rw [← abs_neg, him, advanceIm, Rat.cast_add, Rat.cast_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_im_le_norm _).trans ht))
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hω h2 (abs_nonneg _) (h0.trans hω)

/-! ### The check -/

open BoxGain

/-- The data of one inequality `γ |Y (i ω)|² < |X (i ω)|²` over a box and a band. -/
structure DominanceCert where
  /-- The Cauchy–Schwarz weights. -/
  weights : List Weights
  /-- The cells and their pieces of the band, in `ω²`; every tag is `0`. -/
  tree : BoxTree (List TaggedPiece)

/-- `γ |Y|² < |X|²` for `ω ∈ [lo, hi]`. -/
@[expose] def DominanceCert.check (c : DominanceCert) (B : BoxSpec) (X Y : ParPoly)
    (γ lo hi : ℚ) : Bool :=
  partCheck B [⟨X, Y, γ, c.weights⟩] (lo ^ 2) (hi ^ 2) c.tree

/-- `Re (P conj D) > 0` for `ω ∈ [lo, hi]`, as `|D - P|² < |D + P|²`. -/
@[expose] def DominanceCert.checkRe (c : DominanceCert) (B : BoxSpec) (D P : ParPoly)
    (lo hi : ℚ) : Bool :=
  c.check B (D ++ P) (D ++ (ParPoly.const (-1)).mul P) 1 lo hi

/-- How a step bounds the phase. -/
inductive PhaseShape where
  /-- The response, scaled and advanced by the delay, is within `ε` of `1`. -/
  | disc (ε : ℚ) (cert : DominanceCert)
  /-- The phase has a tangent of at most `a / ω + b ω`, from both sides. -/
  | sector (a b : ℚ) (above below : DominanceCert)

/-- **A step of the band**, up to the angular frequency `hi`: a polynomial with the phase of
`exp (τ s)`, a scale that brings the response near `1`, and the shape. -/
structure PhaseStep where
  /-- The upper end. -/
  hi : ℚ
  /-- The coefficients of a polynomial whose phase at `i ω` is close to `ω τ`. -/
  advance : List ℚ
  /-- The number of Taylor terms that show this. -/
  terms : ℕ
  /-- The scale. -/
  scale : ℚ
  /-- The bound. -/
  shape : PhaseShape

/-- `N (s) E (s) scale κ (s)`, with the polynomial `E` of the step. -/
@[expose] def PhaseStep.poly (s : PhaseStep) (N : ParPoly) (κ : List ℚ) : ParPoly :=
  N.mul [⟨[], CoeffList.mul κ (CoeffList.smul s.scale s.advance)⟩]

/-- The check of a step that begins at `lo`, for the phase error `δ`. -/
@[expose] def PhaseStep.check (s : PhaseStep) (B : BoxSpec) (N D : ParPoly) (τ sign δ lo : ℚ) :
    Bool :=
  let l := advanceRe τ s.hi s.advance s.terms
  let r := advanceIm τ s.hi s.advance s.terms / l
  decide (lo ≤ s.hi) && decide (2 * (|τ| * s.hi) ≤ s.terms + 1) && decide (0 < l) &&
    decide (0 < sign * s.scale) &&
    match s.shape with
    | .disc ε c => decide (0 < ε) && decide (ε < 1) && decide (ε / (1 - ε) + r ≤ δ) &&
        c.check B D (D ++ s.poly N [-1]) (1 / ε ^ 2) lo s.hi
    | .sector a b c₁ c₂ => decide (0 < lo) && decide (0 ≤ a) && decide (0 ≤ b) &&
        decide (max (a / lo + b * lo) (a / s.hi + b * s.hi) + r ≤ δ) &&
        c₁.checkRe B D (s.poly N [a, 1, -b]) lo s.hi &&
        c₂.checkRe B D (s.poly N [a, -1, -b]) lo s.hi

/-- The steps cover `[lo, hi]` and pass, with room for a change of the delay by at most `ρ`. -/
@[expose] def checkSteps (B : BoxSpec) (N D : ParPoly) (τ ρ sign δ hi : ℚ) :
    ℚ → List PhaseStep → Bool
  | _, [] => false
  | lo, s :: ss => decide (ρ * s.hi ≤ 1) && s.check B N D τ sign (δ - (ρ * s.hi) ^ 3) lo &&
      (decide (hi ≤ s.hi) || checkSteps B N D τ ρ sign δ hi s.hi ss)

/-- `∑ⱼ cⱼ f j` for the slopes `cⱼ`, counted from `j`. -/
@[expose] def slopeSum (f : ℕ → ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | j, c :: cs => c * f j + slopeSum f (j + 1) cs

/-- The middle of the range of variable `j`. -/
@[expose] def varMid (B : BoxSpec) (j : ℕ) : ℚ :=
  let v := B.vars.getD j ⟨0, 0⟩
  (B.at0.getD v.coord 0 + B.at1.getD v.coord 0) / 2 - v.shift

/-- Half the width of the range of variable `j`. -/
@[expose] def varHalf (B : BoxSpec) (j : ℕ) : ℚ :=
  let v := B.vars.getD j ⟨0, 0⟩
  |B.at1.getD v.coord 0 - B.at0.getD v.coord 0| / 2

/-- The terms `cⱼ pⱼ s`. -/
@[expose] def shiftTerms : ℕ → List ℚ → ParPoly
  | _, [] => []
  | j, c :: cs => ⟨[j], [0, c]⟩ :: shiftTerms (j + 1) cs

/-- `1 + s ∑ⱼ cⱼ (pⱼ - mⱼ)`. -/
@[expose] def shiftPoly (B : BoxSpec) (cs : List ℚ) : ParPoly :=
  ⟨[], [1, -slopeSum (varMid B) 0 cs]⟩ :: shiftTerms 0 cs

/-- **A certificate of linear phase** for `N / D` over a box. -/
structure LinearPhaseCert where
  /-- The delay in the middle of the box. -/
  delay : ℚ
  /-- How the delay follows each variable; `[]` if it does not. -/
  slopes : List ℚ
  /-- A number with the sign of `N / D` at DC. -/
  sign : ℚ
  /-- That sign, checked at `ω = 0`. -/
  dc : DominanceCert
  /-- The steps, in the order of frequency. -/
  steps : List PhaseStep

/-- The largest change of the delay over the box. -/
@[expose] def LinearPhaseCert.spread (c : LinearPhaseCert) (B : BoxSpec) : ℚ :=
  slopeSum (varHalf B) 0 (c.slopes.map fun x => |x|)

/-- **The check of linear phase** on the angular frequencies `[lo, hi]`, with the error `δ`. An
empty band is rejected. -/
@[expose] def LinearPhaseCert.check (c : LinearPhaseCert) (B : BoxSpec) (N D : ParPoly)
    (δ lo hi : ℚ) : Bool :=
  decide (0 ≤ lo) && decide (lo ≤ hi) && decide (δ ≤ 3) &&
    (List.range c.slopes.length).all (fun j => decide ((B.vars.getD j ⟨0, 0⟩).coord < B.m)) &&
    c.dc.checkRe B D ((ParPoly.const c.sign).mul N) 0 0 &&
    checkSteps B (N.mul (shiftPoly B c.slopes)) D c.delay (c.spread B) c.sign δ hi lo c.steps

/-! ### Soundness -/

section Soundness

variable {B : BoxSpec} {N D : ParPoly} {t : ℕ → ℝ} (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ}

include ht in
private theorem DominanceCert.lt_of_check {c : DominanceCert} {X Y : ParPoly} {γ lo hi : ℚ}
    (h : c.check B X Y γ lo hi = true) (hlo : 0 ≤ lo) (hω : ω ∈ Icc (lo : ℝ) hi) :
    γ * normSq (Y.eval (B.val t) ((ω : ℂ) * I)) < normSq (X.eval (B.val t) ((ω : ℂ) * I)) := by
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  obtain ⟨K, hK, hk⟩ := partCheck_sound h ht (ω := ω)
    (by push_cast; exact pow_le_pow_left₀ hlo' hω.1 2)
    (by push_cast; exact pow_le_pow_left₀ (hlo'.trans hω.1) hω.2 2)
  obtain rfl := List.mem_singleton.1 hK
  exact hk

include ht in
private theorem DominanceCert.re_pos_of_checkRe {c : DominanceCert} {P : ParPoly} {lo hi : ℚ}
    (h : c.checkRe B D P lo hi = true) (hlo : 0 ≤ lo) (hω : ω ∈ Icc (lo : ℝ) hi) :
    0 < (P.eval (B.val t) ((ω : ℂ) * I) * conj (D.eval (B.val t) ((ω : ℂ) * I))).re := by
  have := c.lt_of_check ht h hlo hω
  rw [ParPoly.eval_append, ParPoly.eval_append, ParPoly.eval_const_mul, Rat.cast_one,
    one_mul] at this
  push_cast at this
  exact re_mul_conj_pos this

private theorem PhaseStep.eval_poly (s : PhaseStep) (κ : List ℚ) (p : ℕ → ℝ) (z : ℂ) :
    (s.poly N κ).eval p z = aeval z (ofCoeffList κ) *
      (s.scale * N.eval p z * aeval z (ofCoeffList s.advance)) := by
  rw [PhaseStep.poly, ParPoly.eval_mul]
  simp only [ParPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil,
    CoeffList.ofCoeffList_mul, CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast]
  push_cast
  ring

include ht in
/-- An accepted step bounds the phase of `N conj D exp (i ω τ)`. -/
private theorem PhaseStep.abs_arg_le {s : PhaseStep} {τ sign δ lo : ℚ}
    (h : s.check B N D τ sign δ lo = true) (hδ : δ ≤ 3) (hlo : 0 ≤ lo)
    (hω : ω ∈ Icc (lo : ℝ) s.hi) :
    let w := s.scale * N.eval (B.val t) ((ω : ℂ) * I) * conj (D.eval (B.val t) ((ω : ℂ) * I))
    0 < sign * s.scale ∧ w ≠ 0 ∧ |arg (w * exp (((ω * τ : ℝ) : ℂ) * I))| ≤ δ := by
  intro w
  simp only [PhaseStep.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hn⟩, hr⟩, hsign⟩, h⟩ := h
  have h0 : 0 ≤ ω := (by exact_mod_cast hlo : (0 : ℝ) ≤ lo).trans hω.1
  have hE := advance_spec (es := s.advance) hn h0 hω.2
  set E := aeval ((ω : ℂ) * I) (ofCoeffList s.advance)
  set d := D.eval (B.val t) ((ω : ℂ) * I)
  suffices H : ∃ T : ℝ,
      T + advanceIm τ s.hi s.advance s.terms / advanceRe τ s.hi s.advance s.terms ≤ δ ∧
        0 < (w * E).re ∧ |(w * E).im| ≤ T * (w * E).re by
    obtain ⟨T, hT, hre, him⟩ := H
    exact ⟨hsign, fun h => by simp [h] at hre, abs_arg_le_of_near (by exact_mod_cast hr) hE.1 hE.2
      hre him hT (by exact_mod_cast hδ)⟩
  split at h
  · rename_i ε c _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hε, hε1⟩, hT⟩, hc⟩ := h
    have hc := c.lt_of_check ht hc hlo hω
    rw [ParPoly.eval_append, s.eval_poly] at hc
    refine ⟨((ε / (1 - ε) : ℚ) : ℝ), by exact_mod_cast hT, ?_⟩
    have := im_le_of_disc (d := d) (m := s.scale * N.eval (B.val t) ((ω : ℂ) * I) * E)
      (ε := ε) (by exact_mod_cast hε) (by exact_mod_cast hε1) (by
        convert hc using 2
        · push_cast
          rfl
        · rw [ofCoeffList_singleton, aeval_C, eq_ratCast]
          push_cast
          congr 1
          ring)
    rw [show w * E = s.scale * N.eval (B.val t) ((ω : ℂ) * I) * E * conj d by ring]
    push_cast
    exact this
  · rename_i a b c₁ c₂ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hlo0, ha⟩, hb⟩, hT⟩, hc₁⟩, hc₂⟩ := h
    have hc₁ := c₁.re_pos_of_checkRe ht hc₁ hlo hω
    have hc₂ := c₂.re_pos_of_checkRe ht hc₂ hlo hω
    rw [s.eval_poly] at hc₁ hc₂
    have hκ (σ : ℚ) : aeval ((ω : ℂ) * I) (ofCoeffList [a, σ, -b]) =
        ((a + b * ω ^ 2 : ℝ) : ℂ) + σ * ((ω : ℂ) * I) := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, map_zero, aeval_C, aeval_X,
        eq_ratCast]
      push_cast
      linear_combination -(b : ℂ) * ω ^ 2 * I_sq
    rw [hκ] at hc₁ hc₂
    have hlo0' : (0 : ℝ) < lo := by exact_mod_cast hlo0
    refine ⟨((max (a / lo + b * lo) (a / s.hi + b * s.hi) : ℚ) : ℝ), by exact_mod_cast hT, ?_⟩
    refine im_le_of_sector (a := a) (b := b) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (hlo0'.trans_le hω.1) (tangent_le (by exact_mod_cast hb) hlo0' hω
        (by exact_mod_cast le_max_left _ _) (by exact_mod_cast le_max_right _ _)) ?_ ?_
    · convert hc₁ using 2
      push_cast
      ring
    · convert hc₂ using 2
      push_cast
      ring

private theorem ParPoly.exists_eval_zero (P : ParPoly) (p : ℕ → ℝ) :
    ∃ x : ℝ, P.eval p 0 = x :=
  ⟨(P.constTerms.map fun t => (t.2 : ℝ) * (t.1.map p).prod).sum, by
    rw [ParPoly.eval_zero', ← ofRealHom_eq_coe, map_list_sum, List.map_map]
    rfl⟩

private theorem exists_step {τ ρ sign δ hi : ℚ} : ∀ {ss : List PhaseStep} {lo : ℚ},
    checkSteps B N D τ ρ sign δ hi lo ss = true → 0 ≤ lo → ω ∈ Icc (lo : ℝ) hi →
      ∃ (s : PhaseStep) (l : ℚ), ρ * s.hi ≤ 1 ∧ s.check B N D τ sign (δ - (ρ * s.hi) ^ 3) l = true ∧
        0 ≤ l ∧ ω ∈ Icc (l : ℝ) s.hi
  | [], _, h, _, _ => by simp [checkSteps] at h
  | s :: ss, lo, h, hlo, hω => by
    simp only [checkSteps, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hs : ω ≤ s.hi
    · exact ⟨s, lo, h.1.1, h.1.2, hlo, hω.1, hs⟩
    · have hs := (not_le.1 hs).le
      rcases h.2 with h2 | h2
      · exact ⟨s, lo, h.1.1, h.1.2, hlo, hω.1, hω.2.trans (by exact_mod_cast h2)⟩
      · have hle : lo ≤ s.hi := by
          simp only [PhaseStep.check, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1.2.1.1.1.1
        exact exists_step h2 (hlo.trans hle) ⟨hs, hω.2⟩

include ht in
private theorem abs_val_sub_varMid_le {j : ℕ} (hj : (B.vars.getD j ⟨0, 0⟩).coord < B.m) :
    |B.val t j - varMid B j| ≤ varHalf B j := by
  obtain ⟨h0, h1⟩ := ht _ hj
  set v := B.vars.getD j ⟨0, 0⟩
  have e : B.val t j - varMid B j =
      ((B.at1.getD v.coord 0 - B.at0.getD v.coord 0 : ℚ) : ℝ) * (t v.coord - 1 / 2) := by
    simp only [BoxSpec.val, varMid, v]
    push_cast
    ring
  have h : |t v.coord - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |B.val t j - varMid B j|
      ≤ |((B.at1.getD v.coord 0 - B.at0.getD v.coord 0 : ℚ) : ℝ)| * (1 / 2) := by
        rw [e, abs_mul]
        gcongr
    _ = varHalf B j := by
        simp only [varHalf, v]
        push_cast
        ring

include ht in
/-- The value of `shiftTerms`, and the size of the change of the delay. -/
private theorem exists_eval_shiftTerms : ∀ (cs : List ℚ) (j : ℕ),
    (∀ i < cs.length, (B.vars.getD (j + i) ⟨0, 0⟩).coord < B.m) →
      ∃ Δ : ℝ, |Δ| ≤ slopeSum (varHalf B) j (cs.map fun x => |x|) ∧ ∀ z : ℂ,
        (shiftTerms j cs).eval (B.val t) z = z * ((Δ + slopeSum (varMid B) j cs : ℝ) : ℂ)
  | [], _, _ => ⟨0, by simp [slopeSum], fun z => by simp [shiftTerms, ParPoly.eval, slopeSum]⟩
  | c :: cs, j, h => by
    obtain ⟨Δ, hΔ, he⟩ := exists_eval_shiftTerms cs (j + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by ring] at this
    refine ⟨c * (B.val t j - varMid B j) + Δ, ?_, fun z => ?_⟩
    · rw [List.map_cons, slopeSum]
      push_cast
      refine (abs_add_le _ _).trans (add_le_add ?_ hΔ)
      rw [abs_mul]
      gcongr
      exact abs_val_sub_varMid_le ht (h 0 (by simp))
    · have := he z
      simp only [ParPoly.eval] at this
      simp only [shiftTerms, ParPoly.eval, List.map_cons, List.sum_cons, this, slopeSum,
        ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, map_zero, aeval_C, aeval_X, eq_ratCast,
        List.map_nil, List.prod_cons, List.prod_nil]
      push_cast
      ring

private theorem eval_shiftPoly {Δ : ℝ} {cs : List ℚ}
    (h : ∀ z : ℂ, (shiftTerms 0 cs).eval (B.val t) z =
      z * ((Δ + slopeSum (varMid B) 0 cs : ℝ) : ℂ)) (z : ℂ) :
    (shiftPoly B cs).eval (B.val t) z = 1 + z * Δ := by
  have := h z
  simp only [ParPoly.eval] at this
  simp only [shiftPoly, ParPoly.eval, List.map_cons, List.sum_cons, this, ofCoeffList_cons,
    ofCoeffList_nil, map_add, map_mul, map_zero, aeval_C, aeval_X, eq_ratCast, List.map_nil,
    List.prod_nil]
  push_cast
  ring

/-- The response relative to DC has the phase of `scale · n · conj d`. -/
private theorem arg_relative {n d e : ℂ} {n₀ d₀ sign scale : ℝ} (hd : d ≠ 0)
    (hs : 0 < sign * scale) (h₀ : 0 < sign * n₀ * d₀) :
    arg (n / d / (n₀ / d₀) * e) = arg (scale * n * conj d * e) := by
  have hd0 : d₀ ≠ 0 := right_ne_zero_of_mul h₀.ne'
  have hn0 : n₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h₀.ne')
  have hs0 : scale ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hg0 : sign ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hN := normSq_pos.2 hd
  have hpos : 0 < d₀ / n₀ / (scale * normSq d) := by
    have h1 : d₀ / n₀ / (scale * normSq d) =
        sign * n₀ * d₀ * (sign * scale) / ((sign * scale * n₀) ^ 2 * normSq d) := by
      have := hN.ne'
      field_simp
    rw [h1]
    positivity
  rw [← arg_ofReal_mul hpos (scale * n * conj d * e)]
  congr 1
  push_cast
  rw [← mul_conj]
  have h1 : (scale : ℂ) ≠ 0 := by exact_mod_cast hs0
  have h2 : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hn0
  have h3 : (d₀ : ℂ) ≠ 0 := by exact_mod_cast hd0
  have h4 : conj d ≠ 0 := (_root_.map_ne_zero _).2 hd
  field_simp

include ht in
/-- At one frequency, an accepted step bounds the phase of the response with the changed delay. -/
private theorem PhaseStep.abs_arg_shift_le {s : PhaseStep} {F : ParPoly} {τ ρ sign δ lo : ℚ} {Δ : ℝ}
    (hF : F.eval (B.val t) ((ω : ℂ) * I) = 1 + (ω : ℂ) * I * Δ) (hΔ : |Δ| ≤ ρ)
    (hρ : ρ * s.hi ≤ 1) (h : s.check B (N.mul F) D τ sign (δ - (ρ * s.hi) ^ 3) lo = true)
    (hδ : δ ≤ 3) (hlo : 0 ≤ lo) (hω : ω ∈ Icc (lo : ℝ) s.hi) :
    let n := N.eval (B.val t) ((ω : ℂ) * I)
    let d := D.eval (B.val t) ((ω : ℂ) * I)
    0 < sign * s.scale ∧ n ≠ 0 ∧ d ≠ 0 ∧
      |arg (s.scale * n * conj d * exp (((ω * (τ + Δ) : ℝ) : ℂ) * I))| ≤ δ := by
  intro n d
  have hω0 : 0 ≤ ω := (by exact_mod_cast hlo : (0 : ℝ) ≤ lo).trans hω.1
  have hx : |ω * Δ| ≤ ((ρ * s.hi : ℚ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hω0, mul_comm]
    push_cast
    exact mul_le_mul hΔ hω.2 hω0 ((abs_nonneg _).trans hΔ)
  have hX : 0 ≤ (ρ * s.hi) ^ 3 := pow_nonneg (by exact_mod_cast (abs_nonneg _).trans hx) 3
  obtain ⟨hsc, hw, harg⟩ := s.abs_arg_le ht h (by linarith) hlo hω
  rw [ParPoly.eval_mul, hF] at hw harg
  have hd : d ≠ 0 := fun h => hw (by simp [d, h])
  have hn : n ≠ 0 := fun h => hw (by simp [n, h])
  refine ⟨hsc, hn, hd, ?_⟩
  have h1 : (s.scale : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hsc.ne'
  have h2 := abs_arg_mul_exp_le (x := ω * Δ) (X := ((ρ * s.hi : ℚ) : ℝ))
    (T := ((δ - (ρ * s.hi) ^ 3 : ℚ) : ℝ))
    (z := s.scale * n * conj d * exp (((ω * τ : ℝ) : ℂ) * I))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hn) ((_root_.map_ne_zero _).2 hd)) (exp_ne_zero _))
    hx (by exact_mod_cast hρ) (by
      convert harg using 3
      push_cast
      ring) (by
      push_cast
      have : (δ : ℝ) ≤ 3 := by exact_mod_cast hδ
      linarith)
  rw [mul_assoc, ← Complex.exp_add] at h2
  convert h2 using 1
  · congr 4
    push_cast
    ring
  · push_cast
    ring

include ht in
/-- **Soundness of the check of linear phase.** At every point of the box, `N / D` has no pole at DC
or on the band, and has linear phase there, with a delay that differs from the one in the middle of
the box by at most `spread`. -/
theorem LinearPhaseCert.isLinearPhase_of_check {c : LinearPhaseCert} {δ lo hi : ℚ}
    (h : c.check B N D δ lo hi = true) :
    (D.eval (B.val t) 0 ≠ 0 ∧ ∀ ω ∈ Icc (lo : ℝ) hi, D.eval (B.val t) ((ω : ℂ) * I) ≠ 0) ∧
      ∃ τ : ℝ, |τ - c.delay| ≤ c.spread B ∧
        IsLinearPhase (fun s => N.eval (B.val t) s / D.eval (B.val t) s) (Icc lo hi) τ δ := by
  simp only [LinearPhaseCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hlo, -⟩, hδ⟩, hcoord⟩, hdc⟩, hs⟩ := h
  have hdc := c.dc.re_pos_of_checkRe ht hdc le_rfl (ω := 0) (by simp)
  obtain ⟨n₀, hn₀⟩ := ParPoly.exists_eval_zero N (B.val t)
  obtain ⟨d₀, hd₀⟩ := ParPoly.exists_eval_zero D (B.val t)
  rw [ofReal_zero, zero_mul, ParPoly.eval_const_mul, hn₀, hd₀, conj_ofReal] at hdc
  have hsgn : 0 < (c.sign : ℝ) * n₀ * d₀ := by exact_mod_cast hdc
  have hd0 : d₀ ≠ 0 := right_ne_zero_of_mul hsgn.ne'
  have hn0 : n₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hsgn.ne')
  obtain ⟨Δ, hΔ, hshift⟩ := exists_eval_shiftTerms ht c.slopes 0 (by simpa using hcoord)
  change |Δ| ≤ c.spread B at hΔ
  have key : ∀ ω ∈ Icc (lo : ℝ) hi, D.eval (B.val t) ((ω : ℂ) * I) ≠ 0 ∧
      N.eval (B.val t) ((ω : ℂ) * I) / D.eval (B.val t) ((ω : ℂ) * I) ≠ 0 ∧
      |arg (N.eval (B.val t) ((ω : ℂ) * I) / D.eval (B.val t) ((ω : ℂ) * I) /
        (N.eval (B.val t) 0 / D.eval (B.val t) 0) *
          exp (((ω * (c.delay + Δ) : ℝ) : ℂ) * I))| ≤ δ := by
    intro ω hω
    obtain ⟨s, l, hρ, hs, hl, hωs⟩ := exists_step hs hlo hω
    obtain ⟨hsc, hn, hd, harg⟩ := s.abs_arg_shift_le ht (eval_shiftPoly hshift _) hΔ hρ hs hδ hl hωs
    refine ⟨hd, div_ne_zero hn hd, ?_⟩
    rw [hn₀, hd₀, arg_relative (scale := s.scale) hd (by exact_mod_cast hsc) hsgn]
    exact_mod_cast harg
  refine ⟨⟨by rw [hd₀]; exact_mod_cast hd0, fun ω hω => (key ω hω).1⟩, c.delay + Δ,
    by simpa using hΔ, ?_, fun ω hω => (key ω hω).2⟩
  simp only [hn₀, hd₀]
  exact div_ne_zero (by exact_mod_cast hn0) (by exact_mod_cast hd0)

end Soundness

end Cslib.LinearAlgebra
