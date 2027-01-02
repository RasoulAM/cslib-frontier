/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Init

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composite Inverse-Sine CKKS `EvalMod` and Bootstrapping

Composes `ckksEvalMod` with the low-degree Taylor polynomials of `arcsin` (`arcsinPoly3` of degree
`3` and `arcsinPoly5` of degree `5`) to lift the analytic modular-reduction accuracy of CKKS
bootstrapping from cubic `|θ| ^ 3` remainder to quintic `|θ| ^ 5` and septic `|θ| ^ 7` remainders
globally on `ℝ` (background: [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[LeeLeeLeeKimNo2021]):

1. **Global analytic `arcsin ∘ sin` bounds:** proves
   `|arcsinPoly3 (Real.sin θ) - θ| ≤ (3 / 40) * |θ| ^ 5` and
   `|arcsinPoly5 (Real.sin θ) - θ| ≤ (5 / 112) * |θ| ^ 7` for all `θ : ℝ` via exact factored
   derivatives and monotonicity on `[0, ∞)`, periodic modular-reduction corollaries
   `scaledArcsinSin3_mod_approx_le` and `scaledArcsinSin5_mod_approx_le`, strict comparisons against
   `CKKS.scaledSin`'s cubic bound on `0 < B_v` and `2 * π * B_v ≤ q₀`, and Lipschitz bounds.
2. **Depth-`2` and depth-`3` homomorphic evaluators:** defines `ckksArcsinPoly3` (depth `2`,
   computing `u + ((1 / 6) * u) * u ^ 2`) and `ckksArcsinPoly5` (depth `3`, computing
   `u + u ^ 2 * ((1 / 6) * u + ((3 / 40) * u) * u ^ 2)`) reusing `ckksLinCombRescale` and
   `ckksDropLevel` from `CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`, with phase
   and canonical-embedding error bounds `ckksArcsinPoly3Err` and `ckksArcsinPoly5Err`.
3. **Composite-`EvalMod` bootstrapping:** defines `ckksArcsinBootstrap3` (levels
   `ℓ_out + 2 + r + b + s + 1 → ℓ_out`) and `ckksArcsinBootstrap5` (levels
   `ℓ_out + 3 + r + b + s + 1 → ℓ_out`) by inserting `ckksArcsinPoly3` / `ckksArcsinPoly5` between
   `ckksEvalMod` and `slotToCoeff` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean`
   and `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`, replacing the cubic `B_v ^ 3 /
   q₀ ^ 2` modular-reduction error term with quintic `B_v ^ 5 / q₀ ^ 4` and septic `B_v ^ 7 /
   q₀ ^ 6` terms while folding `q₀ / (2 * π)` into `SlotToCoeff`'s diagonal scale.

## Scope

All results are deterministic worst-case analytic and canonical-embedding / decryption error bounds
for Taylor-based `arcsinPoly3` and `arcsinPoly5` post-composition with `ckksEvalMod`. Optimal
minimax polynomial synthesis, arbitrary-degree `arcsin` series, sparse-secret bootstrapping beyond
`ModRaise`'s `ℓ_∞` bound, RNS execution, computational security, and call-by-value runtime
operation counts are out of scope. This module builds directly on
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.arcsinPoly3`, `Cslib.Crypto.RLWE.CKKS.arcsinPoly5`: degree-`3` and
  degree-`5` Maclaurin polynomials of `arcsin`.
* `Cslib.Crypto.RLWE.CKKS.scaledArcsinSin3`, `Cslib.Crypto.RLWE.CKKS.scaledArcsinSin5`:
  `(q₀ / (2 * π))`-scaled compositions of `arcsinPoly3` / `arcsinPoly5` with `Real.sin (2 * π * x /
  q₀)`.
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly3`, `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly5`: depth-`2`
  and depth-`3` leveled homomorphic CKKS evaluators for `arcsinPoly3` and `arcsinPoly5` (with
  interface unfolding identities `ckksArcsinPoly3_def` and `ckksArcsinPoly5_def`).
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly3Err`, `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly5Err`:
  exposed worst-case canonical-embedding error bounds for `ckksArcsinPoly3` and `ckksArcsinPoly5`.
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap3`, `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap5`:
  composite-`EvalMod` CKKS bootstrapping pipelines inserting `ckksArcsinPoly3` / `ckksArcsinPoly5`
  before `SlotToCoeff` (with interface unfolding identities `ckksArcsinBootstrap3_def` and
  `ckksArcsinBootstrap5_def`).
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap3Err`,
  `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap5Err`: exposed end-to-end canonical-embedding error
  bounds for `ckksArcsinBootstrap3` and `ckksArcsinBootstrap5`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_arcsinPoly3_sin_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_arcsinPoly5_sin_sub_le`: global quintic `(3 / 40) * |θ| ^ 5` and
  septic `(5 / 112) * |θ| ^ 7` remainder bounds for all `θ : ℝ`.
* `Cslib.Crypto.RLWE.CKKS.scaledArcsinSin3_mod_approx_le`,
  `Cslib.Crypto.RLWE.CKKS.scaledArcsinSin5_mod_approx_le`: periodic modular-reduction remainders for
  arbitrary integer wraps `k : ℤ`.
* `Cslib.Crypto.RLWE.CKKS.scaledArcsin3_bound_lt_sin_bound`,
  `Cslib.Crypto.RLWE.CKKS.scaledArcsin5_bound_lt_arcsin3_bound`: strict improvements over the cubic
  `scaledSin` remainder bound on `0 < B_v` and `2 * π * B_v ≤ q₀`.
* `Cslib.Crypto.RLWE.CKKS.abs_arcsinPoly3_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_arcsinPoly5_sub_le`: Lipschitz error-propagation bounds on `[-M, M]`.
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly3_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksArcsinPoly5_phase_and_error_le`: exact integer phase and slotwise
  error bounds for `ckksArcsinPoly3` and `ckksArcsinPoly5`.
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap3_congr_rlk`,
  `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap5_congr_rlk`: key-locality lemmas showing
  `ckksArcsinBootstrap3` and `ckksArcsinBootstrap5` depend on `rlk` only at active levels
  `ℓ_out + 1 ≤ k ≤ L_top` excluding the BSGS gap `ℓ_out + 2 + r + s + 1` (resp.
  `ℓ_out + 3 + r + s + 1`).
* `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap3_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksArcsinBootstrap5_phase_and_error_le`: end-to-end phase and
  canonical-embedding error bounds replacing the cubic term with quintic and septic remainders.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksArcsinBootstrap3_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksArcsinBootstrap5_error_le`: end-to-end decryption error
  bounds under the no-wrap guard at level `ℓ_out`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev

/-! ### Global Analytic `arcsin ∘ sin` Bounds -/

/-- Degree-`3` Maclaurin polynomial `u + u ^ 3 / 6` of `arcsin`. -/
@[expose] noncomputable def arcsinPoly3 (u : ℝ) : ℝ := u + u ^ 3 / 6

/-- Degree-`5` Maclaurin polynomial `u + u ^ 3 / 6 + 3 * u ^ 5 / 40` of `arcsin`. -/
@[expose] noncomputable def arcsinPoly5 (u : ℝ) : ℝ := u + u ^ 3 / 6 + 3 * u ^ 5 / 40

/-- Scaled `arcsinPoly3 ∘ sin` modular-reduction approximation on period `q₀`. -/
@[expose] noncomputable def scaledArcsinSin3 (q₀ x : ℝ) : ℝ :=
  (q₀ / (2 * Real.pi)) * arcsinPoly3 (Real.sin (2 * Real.pi * x / q₀))

/-- Scaled `arcsinPoly5 ∘ sin` modular-reduction approximation on period `q₀`. -/
@[expose] noncomputable def scaledArcsinSin5 (q₀ x : ℝ) : ℝ :=
  (q₀ / (2 * Real.pi)) * arcsinPoly5 (Real.sin (2 * Real.pi * x / q₀))

private theorem abs_le_of_odd_deriv_bounds {f f' g g' : ℝ → ℝ}
    (hodd : ∀ t, f (-t) = -f t) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hbd : ∀ t, 0 ≤ t → -g' t ≤ f' t ∧ f' t ≤ 0) (θ : ℝ) :
    |f θ| ≤ g |θ| := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : |f t| ≤ g t := by
    have hanti : MonotoneOn (fun x => -f x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf x).neg.continuousAt.continuousWithinAt)
        (fun x _ => (hf x).neg.differentiableAt.differentiableWithinAt)
        (fun x hx => (by linarith [(hbd x (le_of_lt (by simpa [interior_Ici] using hx))).2] :
            0 ≤ -f' x).trans_eq ((hf x).neg.deriv.symm))
    have hlo : MonotoneOn (fun x => g x + f x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => ((hg x).add (hf x)).continuousAt.continuousWithinAt)
        (fun x _ => ((hg x).add (hf x)).differentiableAt.differentiableWithinAt)
        (fun x hx => (by linarith [(hbd x (le_of_lt (by simpa [interior_Ici] using hx))).1] :
            0 ≤ g' x + f' x).trans_eq (((hg x).add (hf x)).deriv.symm))
    have h1 : f t ≤ 0 := by
      have := hanti (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [hf0, neg_zero] at this
      linarith
    have h2 : -g t ≤ f t := by
      have := hlo (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [hg0, hf0, add_zero] at this
      linarith
    exact abs_le.mpr ⟨h2, by linarith [h1, h2]⟩
  rcases le_total 0 θ with hθ | hθ
  · simpa only [abs_of_nonneg hθ] using hpos θ hθ
  · have := hpos (-θ) (neg_nonneg.mpr hθ)
    simpa only [hodd, abs_neg, abs_of_nonpos hθ] using this

/-- Global sharp quintic remainder bound for `arcsinPoly3 ∘ sin`: holds for all `θ : ℝ` with the
exact leading Taylor constant `3 / 40`. -/
theorem abs_arcsinPoly3_sin_sub_le (θ : ℝ) :
    |arcsinPoly3 (Real.sin θ) - θ| ≤ (3 / 40 : ℝ) * |θ| ^ 5 := by
  let f (t : ℝ) := arcsinPoly3 (Real.sin t) - t
  let f' (t : ℝ) := -(1 - Real.cos t) ^ 2 * (2 + Real.cos t) / 2
  let g (t : ℝ) := (3 / 40 : ℝ) * t ^ 5
  let g' (t : ℝ) := (3 / 8 : ℝ) * t ^ 4
  refine abs_le_of_odd_deriv_bounds (f := f) (f' := f') (g := g) (g' := g')
    (fun t => by
      simp only [f, arcsinPoly3, Real.sin_neg]
      ring)
    (by simp [f, arcsinPoly3]) (by simp [g]) ?_ ?_ ?_ θ
  · intro t
    have h1 := ((Real.hasDerivAt_sin t).add (((Real.hasDerivAt_sin t).pow 3).div_const 6)).sub
      (hasDerivAt_id t)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)).congr_deriv ?_
    dsimp only [f']
    have hsq : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    norm_num
    rw [hsq]
    ring
  · intro t
    convert (hasDerivAt_pow 5 t).const_mul (3 / 40 : ℝ) using 1
    dsimp only [g']
    ring
  · intro t _
    have hc1 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    have hc2 : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have hc3 : 0 ≤ 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
    have hc4 : 2 + Real.cos t ≤ 3 := by linarith [Real.cos_le_one t]
    have hsq : (1 - Real.cos t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hc1 hc2 2
    dsimp only [f', g']
    constructor <;> nlinarith [sq_nonneg (1 - Real.cos t)]

/-- Global sharp septic remainder bound for `arcsinPoly5 ∘ sin`: holds for all `θ : ℝ` with the
exact leading Taylor constant `5 / 112`. -/
theorem abs_arcsinPoly5_sin_sub_le (θ : ℝ) :
    |arcsinPoly5 (Real.sin θ) - θ| ≤ (5 / 112 : ℝ) * |θ| ^ 7 := by
  let f (t : ℝ) := arcsinPoly5 (Real.sin t) - t
  let f' (t : ℝ) := -(1 - Real.cos t) ^ 3 * (8 + 9 * Real.cos t + 3 * Real.cos t ^ 2) / 8
  let g (t : ℝ) := (5 / 112 : ℝ) * t ^ 7
  let g' (t : ℝ) := (5 / 16 : ℝ) * t ^ 6
  refine abs_le_of_odd_deriv_bounds (f := f) (f' := f') (g := g) (g' := g')
    (fun t => by
      simp only [f, arcsinPoly5, Real.sin_neg]
      ring)
    (by simp [f, arcsinPoly5]) (by simp [g]) ?_ ?_ ?_ θ
  · intro t
    have hs := Real.hasDerivAt_sin t
    have hd := ((hs.add ((hs.pow 3).div_const 6)).add (((hs.pow 5).const_mul 3).div_const 40)).sub
      (hasDerivAt_id t)
    refine hd.congr_deriv ?_
    have h2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    have h4 : Real.sin t ^ 4 = (1 - Real.cos t ^ 2) ^ 2 := by
      rw [show Real.sin t ^ 4 = (Real.sin t ^ 2) ^ 2 by ring, h2]
    dsimp only [f']
    push_cast
    rw [h4, h2]
    ring
  · intro t
    exact ((hasDerivAt_pow 7 t).const_mul (5 / 112 : ℝ)).congr_deriv
      (by
        dsimp only [g']
        ring)
  · intro t _
    have hlo : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
    have hhi : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have hq_nn : 0 ≤ 8 + 9 * Real.cos t + 3 * Real.cos t ^ 2 := by
      nlinarith [sq_nonneg (Real.cos t + 3 / 2)]
    have hq_le : 8 + 9 * Real.cos t + 3 * Real.cos t ^ 2 ≤ 20 := by
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    have hcub := pow_le_pow_left₀ hlo hhi 3
    have hcn := pow_nonneg hlo 3
    dsimp only [f', g']
    constructor <;> nlinarith

private theorem scaled_mod_approx_le_of_bound (p : ℝ → ℝ) (k : ℕ) {C q₀ : ℝ} (hq₀ : q₀ ≠ 0)
    (hp : ∀ u : ℝ, |p (Real.sin u) - u| ≤ C * |u| ^ (k + 1)) (x : ℝ) (w : ℤ) :
    |(q₀ / (2 * Real.pi)) * p (Real.sin (2 * Real.pi * x / q₀)) - (x - (w : ℝ) * q₀)| ≤
      C * (2 * Real.pi) ^ k * |x - (w : ℝ) * q₀| ^ (k + 1) / |q₀| ^ k := by
  let u : ℝ := 2 * Real.pi * (x - (w : ℝ) * q₀) / q₀
  have hang : 2 * Real.pi * x / q₀ = u + (w : ℤ) * (2 * Real.pi) := by
    dsimp only [u]
    field_simp [hq₀]
    ring
  have hfac : (q₀ / (2 * Real.pi)) * p (Real.sin (2 * Real.pi * x / q₀)) - (x - (w : ℝ) * q₀) =
      (q₀ / (2 * Real.pi)) * (p (Real.sin u) - u) := by
    rw [hang, Real.sin_add_int_mul_two_pi]
    dsimp only [u]
    field_simp [hq₀, Real.pi_ne_zero]
  rw [hfac, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hp u) (abs_nonneg _)).trans_eq ?_
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have habs_q : |q₀| ≠ 0 := abs_ne_zero.mpr hq₀
  simp only [u, abs_div, abs_mul, abs_of_pos hpi, div_pow, mul_pow, pow_succ]
  field_simp [hpi.ne', habs_q]

/-- Periodic quintic modular-reduction bound for `scaledArcsinSin3` on any integer wrap `k : ℤ`. -/
theorem scaledArcsinSin3_mod_approx_le {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (x : ℝ) (k : ℤ) :
    |scaledArcsinSin3 q₀ x - (x - (k : ℝ) * q₀)| ≤
      (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * |x - (k : ℝ) * q₀| ^ 5 / q₀ ^ 4 := by
  rw [← (by decide : Even 4).pow_abs q₀]
  exact scaled_mod_approx_le_of_bound arcsinPoly3 4 hq₀ abs_arcsinPoly3_sin_sub_le x k

/-- Periodic septic modular-reduction bound for `scaledArcsinSin5` on any integer wrap `k : ℤ`. -/
theorem scaledArcsinSin5_mod_approx_le {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (x : ℝ) (k : ℤ) :
    |scaledArcsinSin5 q₀ x - (x - (k : ℝ) * q₀)| ≤
      (5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * |x - (k : ℝ) * q₀| ^ 7 / q₀ ^ 6 := by
  rw [← (by decide : Even 6).pow_abs q₀]
  exact scaled_mod_approx_le_of_bound arcsinPoly5 6 hq₀ abs_arcsinPoly5_sin_sub_le x k

private theorem arcsin3_bound_lt_sin_bound {θ : ℝ} (h0 : 0 < |θ|) (h1 : |θ| ≤ 1) :
    (3 / 40 : ℝ) * |θ| ^ 5 < (1 / 6 : ℝ) * |θ| ^ 3 := by
  have hsq : |θ| ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < |θ| ^ 3 := pow_pos h0 3
  nlinarith [show |θ| ^ 5 = |θ| ^ 2 * |θ| ^ 3 by ring]

private theorem arcsin5_bound_lt_arcsin3_bound {θ : ℝ} (h0 : 0 < |θ|) (h1 : |θ| ≤ 1) :
    (5 / 112 : ℝ) * |θ| ^ 7 < (3 / 40 : ℝ) * |θ| ^ 5 := by
  have hsq : |θ| ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < |θ| ^ 5 := pow_pos h0 5
  nlinarith [show |θ| ^ 7 = |θ| ^ 2 * |θ| ^ 5 by ring]

private theorem scaled_bound_lt_of_unit {q₀ B_v C₁ C₂ : ℝ} {k₁ k₂ : ℕ}
    (hBv : 0 < B_v) (hθ : 2 * Real.pi * B_v ≤ q₀)
    (hcmp : ∀ {θ : ℝ}, 0 < |θ| → |θ| ≤ 1 → C₁ * |θ| ^ (k₁ + 1) < C₂ * |θ| ^ (k₂ + 1)) :
    C₁ * (2 * Real.pi) ^ k₁ * B_v ^ (k₁ + 1) / q₀ ^ k₁ <
      C₂ * (2 * Real.pi) ^ k₂ * B_v ^ (k₂ + 1) / q₀ ^ k₂ := by
  have hq₀ : 0 < q₀ := (mul_pos Real.two_pi_pos hBv).trans_le hθ
  have hpos : 0 < 2 * Real.pi * B_v / q₀ := by positivity
  have hmul := mul_lt_mul_of_pos_left
    (hcmp (by rwa [abs_of_pos hpos]) (by rwa [abs_of_pos hpos, div_le_one hq₀]))
    (show 0 < q₀ / (2 * Real.pi) by positivity)
  have hrew (C : ℝ) (k : ℕ) : C * (2 * Real.pi) ^ k * B_v ^ (k + 1) / q₀ ^ k =
      q₀ / (2 * Real.pi) * (C * (2 * Real.pi * B_v / q₀) ^ (k + 1)) := by
    rw [div_pow, mul_pow, pow_succ, pow_succ]
    field_simp [hq₀.ne', Real.pi_ne_zero]
    ring
  rw [abs_of_pos hpos] at hmul
  rwa [hrew C₁ k₁, hrew C₂ k₂]

/-- Strict improvement of `scaledArcsinSin3`'s quintic modular-reduction bound over `scaledSin`'s
cubic bound when `0 < B_v` and `2 * π * B_v ≤ q₀`. -/
theorem scaledArcsin3_bound_lt_sin_bound {q₀ B_v : ℝ} (hBv : 0 < B_v)
    (hθ : 2 * Real.pi * B_v ≤ q₀) :
    (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * B_v ^ 5 / q₀ ^ 4 <
      (2 * Real.pi ^ 2 / (3 * q₀ ^ 2)) * B_v ^ 3 := by
  rw [show (2 * Real.pi ^ 2 / (3 * q₀ ^ 2)) * B_v ^ 3 =
    (1 / 6 : ℝ) * (2 * Real.pi) ^ 2 * B_v ^ 3 / q₀ ^ 2 by ring]
  exact scaled_bound_lt_of_unit hBv hθ arcsin3_bound_lt_sin_bound

/-- Strict improvement of `scaledArcsinSin5`'s septic modular-reduction bound over
`scaledArcsinSin3`'s quintic bound when `0 < B_v` and `2 * π * B_v ≤ q₀`. -/
theorem scaledArcsin5_bound_lt_arcsin3_bound {q₀ B_v : ℝ} (hBv : 0 < B_v)
    (hθ : 2 * Real.pi * B_v ≤ q₀) :
    (5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * B_v ^ 7 / q₀ ^ 6 <
      (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * B_v ^ 5 / q₀ ^ 4 :=
  scaled_bound_lt_of_unit hBv hθ arcsin5_bound_lt_arcsin3_bound

/-- Lipschitz error-propagation bound for `arcsinPoly3` on `[-M, M]`. -/
theorem abs_arcsinPoly3_sub_le {u u' M : ℝ} (hu : |u| ≤ M) (hu' : |u'| ≤ M) :
    |arcsinPoly3 u' - arcsinPoly3 u| ≤ (1 + M ^ 2 / 2) * |u' - u| := by
  have hfac : arcsinPoly3 u' - arcsinPoly3 u =
      (u' - u) * (1 + (u' ^ 2 + u' * u + u ^ 2) / 6) := by
    simp only [arcsinPoly3]
    ring
  rw [hfac, abs_mul, mul_comm]
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have h1 : |u' ^ 2| ≤ M ^ 2 := by
    simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg u') hu' 2
  have h2 : |u ^ 2| ≤ M ^ 2 := by
    simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h3 : |u' * u| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hu' hu (abs_nonneg u) hM
  have hsum : |u' ^ 2 + u' * u + u ^ 2| ≤ 3 * M ^ 2 := by
    linarith [abs_add_le (u' ^ 2 + u' * u) (u ^ 2), abs_add_le (u' ^ 2) (u' * u)]
  have hcoeff : |1 + (u' ^ 2 + u' * u + u ^ 2) / 6| ≤ 1 + M ^ 2 / 2 := by
    have htri := abs_add_le (1 : ℝ) ((u' ^ 2 + u' * u + u ^ 2) / 6)
    rw [abs_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

/-- Lipschitz error-propagation bound for `arcsinPoly5` on `[-M, M]`. -/
theorem abs_arcsinPoly5_sub_le {u u' M : ℝ} (hu : |u| ≤ M) (hu' : |u'| ≤ M) :
    |arcsinPoly5 u' - arcsinPoly5 u| ≤ (1 + M ^ 2 / 2 + 3 * M ^ 4 / 8) * |u' - u| := by
  have hfac : arcsinPoly5 u' - arcsinPoly5 u =
      (arcsinPoly3 u' - arcsinPoly3 u) +
        (3 / 40 : ℝ) * (u' - u) * (u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2 + u' * u ^ 3 + u ^ 4) := by
    simp only [arcsinPoly5, arcsinPoly3]
    ring
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hpow (a b : ℕ) (hab : a + b = 4) : |u' ^ a * u ^ b| ≤ M ^ 4 := by
    rw [abs_mul, abs_pow, abs_pow, ← hab, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u') hu' a)
      (pow_le_pow_left₀ (abs_nonneg u) hu b) (pow_nonneg (abs_nonneg u) b) (pow_nonneg hM a)
  have h40 := hpow 4 0 rfl
  have h31 := hpow 3 1 rfl
  have h22 := hpow 2 2 rfl
  have h13 := hpow 1 3 rfl
  have h04 := hpow 0 4 rfl
  simp only [pow_zero, pow_one, mul_one, one_mul] at h40 h31 h13 h04
  have hpoly : |u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2 + u' * u ^ 3 + u ^ 4| ≤ 5 * M ^ 4 := by
    linarith [abs_add_le (u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2 + u' * u ^ 3) (u ^ 4),
      abs_add_le (u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2) (u' * u ^ 3),
      abs_add_le (u' ^ 4 + u' ^ 3 * u) (u' ^ 2 * u ^ 2),
      abs_add_le (u' ^ 4) (u' ^ 3 * u)]
  have h5 : |(3 / 40 : ℝ) * (u' - u) *
      (u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2 + u' * u ^ 3 + u ^ 4)| ≤
      (3 * M ^ 4 / 8) * |u' - u| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_nonneg (u' - u)]
  rw [hfac]
  linarith [abs_add_le (arcsinPoly3 u' - arcsinPoly3 u)
    ((3 / 40 : ℝ) * (u' - u) * (u' ^ 4 + u' ^ 3 * u + u' ^ 2 * u ^ 2 + u' * u ^ 3 + u ^ 4)),
    abs_arcsinPoly3_sub_le hu hu']

/-! ### Leveled Homomorphic `arcsinPoly3` and `arcsinPoly5` -/

/-- Depth-`2` homomorphic evaluation of `arcsinPoly3 u = u + ((1 / 6) * u) * u ^ 2`, consuming `2`
levels from `ℓ + 2` down to `ℓ`. -/
noncomputable def ckksArcsinPoly3 {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 2))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct2 := mulRescale P rlk (ℓ + 1) ct ct
  let ctu6 := ckksLinCombRescale P (ℓ + 1) ![1 / 6] ![ct]
  let ct3 := mulRescale P rlk ℓ ctu6 ct2
  let ctu := ckksDropLevel P ℓ (ckksDropLevel P (ℓ + 1) ct)
  ctu + ct3

/-- Unfolding identity for `ckksArcsinPoly3`. -/
theorem ckksArcsinPoly3_def {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 2))) :
    ckksArcsinPoly3 P rlk ℓ ct =
      let ct2 := mulRescale P rlk (ℓ + 1) ct ct
      let ctu6 := ckksLinCombRescale P (ℓ + 1) ![1 / 6] ![ct]
      let ct3 := mulRescale P rlk ℓ ctu6 ct2
      let ctu := ckksDropLevel P ℓ (ckksDropLevel P (ℓ + 1) ct)
      ctu + ct3 := by rw [ckksArcsinPoly3]

/-- Worst-case canonical-embedding error bound for `ckksArcsinPoly3` on `[-1, 1]`-bounded real
slots from level `ℓ + 2` down to `ℓ`. -/
@[expose] noncomputable def ckksArcsinPoly3Err {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (E : ℝ) : ℝ :=
  let E2 := mulRescaleErr P (ℓ + 1) 1 1 E E
  let Eu6 := linCombErr P (ℓ + 1) ![1 / 6] 1 E
  let E3 := mulRescaleErr P ℓ (1 / 6) 1 Eu6 E2
  let Eu := dropErr P ℓ 1 (dropErr P (ℓ + 1) 1 E)
  Eu + E3

/-- Depth-`3` homomorphic evaluation of
`arcsinPoly5 u = u + u ^ 2 * ((1 / 6) * u + ((3 / 40) * u) * u ^ 2)`, consuming `3` levels from
`ℓ + 3` down to `ℓ`. -/
noncomputable def ckksArcsinPoly5 {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct2 := mulRescale P rlk (ℓ + 2) ct ct
  let ctu1 := ckksDropLevel P (ℓ + 2) ct
  let ctu340 := ckksLinCombRescale P (ℓ + 2) ![3 / 40] ![ct]
  let ct3_340 := mulRescale P rlk (ℓ + 1) ctu340 ct2
  let ctu6 := ckksLinCombRescale P (ℓ + 1) ![1 / 6] ![ctu1]
  let ct2_1 := ckksDropLevel P (ℓ + 1) ct2
  let ctu2 := ckksDropLevel P (ℓ + 1) ctu1
  let ctRest := mulRescale P rlk ℓ ct2_1 (ctu6 + ct3_340)
  ckksDropLevel P ℓ ctu2 + ctRest

/-- Unfolding identity for `ckksArcsinPoly5`. -/
theorem ckksArcsinPoly5_def {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3))) :
    ckksArcsinPoly5 P rlk ℓ ct =
      let ct2 := mulRescale P rlk (ℓ + 2) ct ct
      let ctu1 := ckksDropLevel P (ℓ + 2) ct
      let ctu340 := ckksLinCombRescale P (ℓ + 2) ![3 / 40] ![ct]
      let ct3_340 := mulRescale P rlk (ℓ + 1) ctu340 ct2
      let ctu6 := ckksLinCombRescale P (ℓ + 1) ![1 / 6] ![ctu1]
      let ct2_1 := ckksDropLevel P (ℓ + 1) ct2
      let ctu2 := ckksDropLevel P (ℓ + 1) ctu1
      let ctRest := mulRescale P rlk ℓ ct2_1 (ctu6 + ct3_340)
      ckksDropLevel P ℓ ctu2 + ctRest := by rw [ckksArcsinPoly5]

/-- Worst-case canonical-embedding error bound for `ckksArcsinPoly5` on `[-1, 1]`-bounded real
slots from level `ℓ + 3` down to `ℓ`. -/
@[expose] noncomputable def ckksArcsinPoly5Err {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (E : ℝ) : ℝ :=
  let E2 := mulRescaleErr P (ℓ + 2) 1 1 E E
  let Eu1 := dropErr P (ℓ + 2) 1 E
  let Eu340 := linCombErr P (ℓ + 2) ![3 / 40] 1 E
  let E3_340 := mulRescaleErr P (ℓ + 1) (3 / 40) 1 Eu340 E2
  let Eu6 := linCombErr P (ℓ + 1) ![1 / 6] 1 Eu1
  let E2_1 := dropErr P (ℓ + 1) 1 E2
  let Eu2 := dropErr P (ℓ + 1) 1 Eu1
  let Erest := mulRescaleErr P ℓ 1 (29 / 120) E2_1 (Eu6 + E3_340)
  dropErr P ℓ 1 Eu2 + Erest

/-- Exact integer phase and slotwise error bound for `ckksArcsinPoly3` on `[-1, 1]`-bounded real
slots (`1 ≤ m →` guards all active hypotheses; at `m = 0`, `Fin (2 ^ 0 / 2)` is empty). -/
theorem ckksArcsinPoly3_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 1 ≤ m → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 2))) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℝ) {E : ℝ} (hu : ∀ j, |u j| ≤ 1)
    (hph : 1 ≤ m → ct.phase (castPoly (q := P.q (ℓ + 2)) s_key) = castPoly (q := P.q (ℓ + 2)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 2) : ℂ) * (u j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksArcsinPoly3 P rlk ℓ ct).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (arcsinPoly3 (u j) : ℂ)‖ ≤ ckksArcsinPoly3Err P ℓ E := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨centerLiftPoly _, (castPoly_centerLiftPoly _).symm,
      fun j => absurd (one_le_of_fin_half j) (by omega)⟩
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hrlk' := hrlk hm1
  have hph' := hph hm1
  have huC (j : Fin (2 ^ m / 2)) : ‖(u j : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hu j
  have hu2C (j : Fin (2 ^ m / 2)) : ‖((u j * u j : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [hu j, abs_nonneg (u j)]
  have hu6C (j : Fin (2 ^ m / 2)) : ‖(((1 / 6 : ℝ) * u j : ℝ) : ℂ)‖ ≤ 1 / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith [hu j]
  obtain ⟨v2, hph2, hE2⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ + 1) P hrlk'
    ct ct v v (fun j => (u j : ℂ)) (fun j => (u j : ℂ)) huC huC hph' hph' hE hE
  obtain ⟨vu6, hphu6, hEu6⟩ := ckksLinCombRescale_singleton_phase_and_error_le (ℓ := ℓ + 1) P
    hrlk'.secret_le (1 / 6) ct v u hu hph' hE
  obtain ⟨v3, hph3, hE3⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ) P hrlk'
    _ _ vu6 v2 (fun j => (((1 / 6 : ℝ) * u j : ℝ) : ℂ)) (fun j => ((u j * u j : ℝ) : ℂ))
    hu6C hu2C hphu6 hph2 hEu6 (fun j => by simpa only [← Complex.ofReal_mul] using hE2 j)
  obtain ⟨vu1, hphu1, hEu1⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ + 1) P hrlk'.secret_le
    ct v u hu hph' hE
  obtain ⟨vu, hphu, hEu⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ) P hrlk'.secret_le
    _ vu1 u hu hphu1 hEu1
  obtain ⟨hph_out, hE_out⟩ := add_real_approx_phase_and_error_le P hphu hph3 hEu
    (fun j => by simpa only [← Complex.ofReal_mul] using hE3 j)
  refine ⟨vu + v3, hph_out, fun j => ?_⟩
  simpa only [ckksArcsinPoly3Err, show arcsinPoly3 (u j) = u j + (1 / 6 * u j) * (u j * u j) by
    simp only [arcsinPoly3]
    ring] using hE_out j

/-- Exact integer phase and slotwise error bound for `ckksArcsinPoly5` on `[-1, 1]`-bounded real
slots (`1 ≤ m →` guards all active hypotheses; at `m = 0`, `Fin (2 ^ 0 / 2)` is empty). -/
theorem ckksArcsinPoly5_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : 1 ≤ m → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3))) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℝ) {E : ℝ} (hu : ∀ j, |u j| ≤ 1)
    (hph : 1 ≤ m → ct.phase (castPoly (q := P.q (ℓ + 3)) s_key) = castPoly (q := P.q (ℓ + 3)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 3) : ℂ) * (u j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksArcsinPoly5 P rlk ℓ ct).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (arcsinPoly5 (u j) : ℂ)‖ ≤ ckksArcsinPoly5Err P ℓ E := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨centerLiftPoly _, (castPoly_centerLiftPoly _).symm,
      fun j => absurd (one_le_of_fin_half j) (by omega)⟩
  have hrlk' := hrlk (Nat.one_le_iff_ne_zero.mpr hm)
  have hph' := hph (Nat.one_le_iff_ne_zero.mpr hm)
  have huC (j) : ‖(u j : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu j
  have hu2 (j) : |u j * u j| ≤ 1 := by
    rw [abs_mul]
    nlinarith [hu j, abs_nonneg (u j)]
  have hu2C (j) : ‖((u j * u j : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hu2 j
  have hu340C (j) : ‖(((3 / 40 : ℝ) * u j : ℝ) : ℂ)‖ ≤ 3 / 40 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    linarith [hu j]
  obtain ⟨v2, hph2, hE2⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ + 2) P hrlk'
    ct ct v v (fun j => (u j : ℂ)) (fun j => (u j : ℂ)) huC huC hph' hph' hE hE
  have hE2' (j) : ‖embedInt (pow_ne_zero m two_ne_zero) v2 j -
      (P.Δ (ℓ + 2) : ℂ) * ((u j * u j : ℝ) : ℂ)‖ ≤ mulRescaleErr P (ℓ + 2) 1 1 E E := by
    simpa only [← Complex.ofReal_mul] using hE2 j
  obtain ⟨vu1, hphu1, hEu1⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ + 2) P hrlk'.secret_le
    ct v u hu hph' hE
  obtain ⟨vu340, hphu340, hEu340⟩ := ckksLinCombRescale_singleton_phase_and_error_le (ℓ := ℓ + 2) P
    hrlk'.secret_le (3 / 40) ct v u hu hph' hE
  obtain ⟨v3, hph3, hE3⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ + 1) P hrlk'
    _ _ vu340 v2 (fun j => (((3 / 40 : ℝ) * u j : ℝ) : ℂ)) (fun j => ((u j * u j : ℝ) : ℂ))
    hu340C hu2C hphu340 hph2 hEu340 hE2'
  obtain ⟨vu6, hphu6, hEu6⟩ := ckksLinCombRescale_singleton_phase_and_error_le (ℓ := ℓ + 1) P
    hrlk'.secret_le (1 / 6) _ vu1 u hu hphu1 hEu1
  obtain ⟨v2_1, hph2_1, hE2_1⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ + 1) P hrlk'.secret_le
    _ v2 (fun j => u j * u j) hu2 hph2 hE2'
  obtain ⟨vu2, hphu2, hEu2⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ + 1) P hrlk'.secret_le
    _ vu1 u hu hphu1 hEu1
  obtain ⟨hph_tail, hE_tail⟩ := add_real_approx_phase_and_error_le P hphu6 hph3 hEu6
    (fun j => by simpa only [← Complex.ofReal_mul] using hE3 j)
  have htailC (j) :
      ‖(((1 / 6 : ℝ) * u j + ((3 / 40 : ℝ) * u j) * (u j * u j) : ℝ) : ℂ)‖ ≤ 29 / 120 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hu j) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hu j) (by norm_num : (0 : ℝ) ≤ 3 / 40))
      (hu2 j) (abs_nonneg _) (by norm_num)
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), ← abs_mul] at h1
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40), ← abs_mul, ← abs_mul] at h2
    linarith [abs_add_le ((1 / 6 : ℝ) * u j) (((3 / 40 : ℝ) * u j) * (u j * u j))]
  obtain ⟨vrest, hph_rest, hE_rest⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ) P
    hrlk' _ _ v2_1 (vu6 + v3) (fun j => ((u j * u j : ℝ) : ℂ))
    (fun j => (((1 / 6 : ℝ) * u j + ((3 / 40 : ℝ) * u j) * (u j * u j) : ℝ) : ℂ))
    hu2C htailC hph2_1 hph_tail hE2_1 hE_tail
  obtain ⟨vu3, hphu3, hEu3⟩ := ckksDropLevel_phase_and_error_le (ℓ := ℓ) P hrlk'.secret_le
    _ vu2 u hu hphu2 hEu2
  obtain ⟨hph_out, hE_out⟩ := add_real_approx_phase_and_error_le P hphu3 hph_rest hEu3
    (fun j => by simpa only [← Complex.ofReal_mul] using hE_rest j)
  refine ⟨vu3 + vrest, hph_out, fun j => ?_⟩
  simpa only [ckksArcsinPoly5Err,
    show arcsinPoly5 (u j) = u j + (u j * u j) * ((1 / 6) * u j +
      ((3 / 40) * u j) * (u j * u j)) by
        simp only [arcsinPoly5]
        ring] using hE_out j

/-! ### Composite-`EvalMod` CKKS Bootstrapping -/

/-- Composite-`EvalMod` CKKS bootstrapping with `arcsinPoly3`: executes
`ModRaise → CoeffToSlot → ckksEvalMod → ckksArcsinPoly3 → SlotToCoeff`, consuming `2` additional
multiplicative levels (`L_top = ℓ_out + 2 + r + b + s + 1 → ℓ_out`). -/
noncomputable def ckksArcsinBootstrap3 {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ct_raised := modRaise q₀ (P.q (ℓ_out + 2 + r + b + s + 1)) ct_in
  let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
  let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
  let ctLo_as := ckksArcsinPoly3 P keys.rlk ℓ_out
    (ckksEvalMod P keys.rlk b s r (ℓ_out + 2) c ctLo)
  let ctHi_as := ckksArcsinPoly3 P keys.rlk ℓ_out
    (ckksEvalMod P keys.rlk b s r (ℓ_out + 2) c ctHi)
  slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true) ctLo_as ctHi_as

/-- Unfolding identity for `ckksArcsinBootstrap3`. -/
theorem ckksArcsinBootstrap3_def {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap3 P keys diags c ct_in =
      let ct_raised := modRaise q₀ (P.q (ℓ_out + 2 + r + b + s + 1)) ct_in
      let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
      let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
      let ctLo_as := ckksArcsinPoly3 P keys.rlk ℓ_out
        (ckksEvalMod P keys.rlk b s r (ℓ_out + 2) c ctLo)
      let ctHi_as := ckksArcsinPoly3 P keys.rlk ℓ_out
        (ckksEvalMod P keys.rlk b s r (ℓ_out + 2) c ctHi)
      slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true)
        ctLo_as ctHi_as := by rw [ckksArcsinBootstrap3]

/-- `ckksArcsinBootstrap3` depends on `rlk` only at active levels
`ℓ_out + 1 ≤ k ≤ ℓ_out + 2 + r + b + s + 1` with `k ≠ ℓ_out + 2 + r + s + 1` (and identical
`CoeffToSlot` / `SlotToCoeff` keys). -/
theorem ckksArcsinBootstrap3_congr_rlk {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    {k₁ k₂ : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c}
    (hrlk : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + 2 + r + b + s + 1 → k ≠ ℓ_out + 2 + r + s + 1 →
      k₁.rlk k = k₂.rlk k)
    (hrotC : k₁.rotC2s = k₂.rotC2s) (hckC : k₁.ckC2s = k₂.ckC2s)
    (hrotS : k₁.rotS2c = k₂.rotS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap3 P k₁ diags c ct_in = ckksArcsinBootstrap3 P k₂ diags c ct_in := by
  simp only [ckksArcsinBootstrap3, ckksArcsinPoly3, mulRescale, hrotC, hckC, hrotS,
    ckksEvalMod_congr_rlk P b s r (ℓ_out + 2) (fun k hlo hhi hne => hrlk k (by omega) hhi hne),
    hrlk (ℓ_out + 1) le_rfl (by omega) (by omega),
    hrlk (ℓ_out + 1 + 1) (by omega) (by omega) (by omega)]

/-- Worst-case canonical-embedding error bound for `ckksArcsinBootstrap3`, replacing the cubic
modular-reduction term with the quintic remainder `(3 / 40) * (2 * π) ^ 4 * B_v ^ 5 / q₀ ^ 4`. -/
@[expose] noncomputable def ckksArcsinBootstrap3Err {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v : ℕ) (ksC2s ksS2c : KeySwitchSpec) (c : Fin (2 ^ (b + s)) → ℝ)
    (B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  let L_top := ℓ_out + 2 + r + b + s + 1
  let dR : ℝ := (2 ^ m : ℕ)
  let h : ℝ := (2 ^ m / 2 : ℕ)
  let B_ksC := dR * (ksC2s.ℓ : ℝ) * dR * ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ)
  let B_ksS := dR * (ksS2c.ℓ : ℝ) * dR * ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ)
  let Δ_c2s := P.Δ L_top / (dR * B_range)
  let E_c2s := 2 * (h * ε_c2s * (dR * B_range) + (|Δ_c2s| * h + h * ε_c2s) * B_ksC) + B_ksC
  let E_ev := doubleAngleErr P r (ℓ_out + 2)
    (ckksChebBSGSErr P b s (ℓ_out + 2 + r) E_c2s c + P.Δ (ℓ_out + 2 + r) * ε_approx)
  let E_as := ckksArcsinPoly3Err P ℓ_out E_ev
  let Δ_s2c := Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out
  let B_as := (7 / 6 : ℝ) * P.Δ ℓ_out + E_as
  let E_s2c := h * ε_s2c * (2 * B_as) + (|Δ_s2c| * h + h * ε_s2c) * (2 * B_ksS)
  let E_prop := 2 * h * (Δ_s2c * E_as)
  let E_rem := dR * Δ_out *
    ((3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * (B_v : ℝ) ^ 5 / (q₀ : ℝ) ^ 4)
  E_s2c + E_prop + E_rem

/-- Composite-`EvalMod` CKKS bootstrapping with `arcsinPoly5`: executes
`ModRaise → CoeffToSlot → ckksEvalMod → ckksArcsinPoly5 → SlotToCoeff`, consuming `3` additional
multiplicative levels (`L_top = ℓ_out + 3 + r + b + s + 1 → ℓ_out`). -/
noncomputable def ckksArcsinBootstrap5 {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ct_raised := modRaise q₀ (P.q (ℓ_out + 3 + r + b + s + 1)) ct_in
  let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
  let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
  let ctLo_as := ckksArcsinPoly5 P keys.rlk ℓ_out
    (ckksEvalMod P keys.rlk b s r (ℓ_out + 3) c ctLo)
  let ctHi_as := ckksArcsinPoly5 P keys.rlk ℓ_out
    (ckksEvalMod P keys.rlk b s r (ℓ_out + 3) c ctHi)
  slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true) ctLo_as ctHi_as

/-- Unfolding identity for `ckksArcsinBootstrap5`. -/
theorem ckksArcsinBootstrap5_def {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap5 P keys diags c ct_in =
      let ct_raised := modRaise q₀ (P.q (ℓ_out + 3 + r + b + s + 1)) ct_in
      let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
      let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
      let ctLo_as := ckksArcsinPoly5 P keys.rlk ℓ_out
        (ckksEvalMod P keys.rlk b s r (ℓ_out + 3) c ctLo)
      let ctHi_as := ckksArcsinPoly5 P keys.rlk ℓ_out
        (ckksEvalMod P keys.rlk b s r (ℓ_out + 3) c ctHi)
      slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true)
        ctLo_as ctHi_as := by rw [ckksArcsinBootstrap5]

/-- `ckksArcsinBootstrap5` depends on `rlk` only at active levels
`ℓ_out + 1 ≤ k ≤ ℓ_out + 3 + r + b + s + 1` with `k ≠ ℓ_out + 3 + r + s + 1` (and identical
`CoeffToSlot` / `SlotToCoeff` keys). -/
theorem ckksArcsinBootstrap5_congr_rlk {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    {k₁ k₂ : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c}
    (hrlk : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + 3 + r + b + s + 1 → k ≠ ℓ_out + 3 + r + s + 1 →
      k₁.rlk k = k₂.rlk k)
    (hrotC : k₁.rotC2s = k₂.rotC2s) (hckC : k₁.ckC2s = k₂.ckC2s)
    (hrotS : k₁.rotS2c = k₂.rotS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksArcsinBootstrap5 P k₁ diags c ct_in = ckksArcsinBootstrap5 P k₂ diags c ct_in := by
  simp only [ckksArcsinBootstrap5, ckksArcsinPoly5, mulRescale, hrotC, hckC, hrotS,
    ckksEvalMod_congr_rlk P b s r (ℓ_out + 3) (fun k hlo hhi hne => hrlk k (by omega) hhi hne),
    hrlk (ℓ_out + 1) le_rfl (by omega) (by omega),
    hrlk (ℓ_out + 1 + 1) (by omega) (by omega) (by omega),
    hrlk (ℓ_out + 2 + 1) (by omega) (by omega) (by omega)]

/-- Worst-case canonical-embedding error bound for `ckksArcsinBootstrap5`, replacing the cubic
modular-reduction term with the septic remainder `(5 / 112) * (2 * π) ^ 6 * B_v ^ 7 / q₀ ^ 6`. -/
@[expose] noncomputable def ckksArcsinBootstrap5Err {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v : ℕ) (ksC2s ksS2c : KeySwitchSpec) (c : Fin (2 ^ (b + s)) → ℝ)
    (B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  let L_top := ℓ_out + 3 + r + b + s + 1
  let dR : ℝ := (2 ^ m : ℕ)
  let h : ℝ := (2 ^ m / 2 : ℕ)
  let B_ksC := dR * (ksC2s.ℓ : ℝ) * dR * ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ)
  let B_ksS := dR * (ksS2c.ℓ : ℝ) * dR * ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ)
  let Δ_c2s := P.Δ L_top / (dR * B_range)
  let E_c2s := 2 * (h * ε_c2s * (dR * B_range) + (|Δ_c2s| * h + h * ε_c2s) * B_ksC) + B_ksC
  let E_ev := doubleAngleErr P r (ℓ_out + 3)
    (ckksChebBSGSErr P b s (ℓ_out + 3 + r) E_c2s c + P.Δ (ℓ_out + 3 + r) * ε_approx)
  let E_as := ckksArcsinPoly5Err P ℓ_out E_ev
  let Δ_s2c := Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out
  let B_as := (149 / 120 : ℝ) * P.Δ ℓ_out + E_as
  let E_s2c := h * ε_s2c * (2 * B_as) + (|Δ_s2c| * h + h * ε_s2c) * (2 * B_ksS)
  let E_prop := 2 * h * (Δ_s2c * E_as)
  let E_rem := dR * Δ_out *
    ((5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * (B_v : ℝ) ^ 7 / (q₀ : ℝ) ^ 6)
  E_s2c + E_prop + E_rem

private def slotHalfIdx (m : ℕ) (hi : Bool) (j : Fin (2 ^ m / 2)) : Fin (2 ^ m) :=
  ⟨(if hi then 2 ^ m / 2 else 0) + j.val, by
    have hj := j.isLt
    cases hi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private theorem slotToCoeff_scaledPoly_sub_eq {m q₀ : ℕ} (p : ℝ → ℝ)
    (v_in : Negacyclic ℤ (2 ^ m)) {Δ_out Δ_ℓ : ℝ} (hΔ_ℓ : Δ_ℓ ≠ 0) (j : Fin (2 ^ m / 2)) :
    ((Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / Δ_ℓ : ℝ) : ℂ) *
        ((slotToCoeffMat m false).mulVec (fun k => (Δ_ℓ : ℂ) * (p (Real.sin (2 * Real.pi *
            (v_in.coeffs (slotHalfIdx m false k) : ℝ) / (q₀ : ℝ))) : ℂ)) +
          (slotToCoeffMat m true).mulVec (fun k => (Δ_ℓ : ℂ) * (p (Real.sin (2 * Real.pi *
            (v_in.coeffs (slotHalfIdx m true k) : ℝ) / (q₀ : ℝ))) : ℂ))) j -
      (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j =
      (Δ_out : ℂ) * canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (Negacyclic.ofCoeffs fun i
        => (((q₀ : ℝ) / (2 * Real.pi)) * p (Real.sin (2 * Real.pi * (v_in.coeffs i : ℝ) /
              (q₀ : ℝ))) - (v_in.coeffs i : ℝ) : ℝ)) j := by
  have hreal := congrArg ((Δ_out : ℂ) * ·) (congrFun (canonicalEmbedReal_eq_slotToCoeff
    (Negacyclic.ofCoeffs fun i => ((q₀ : ℝ) / (2 * Real.pi)) *
      p (Real.sin (2 * Real.pi * (v_in.coeffs i : ℝ) / (q₀ : ℝ))))) j)
  have hsc : ((Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / Δ_ℓ : ℝ) : ℂ) * (Δ_ℓ : ℂ) =
      (Δ_out : ℂ) * (((q₀ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hΔ_ℓ, Complex.ofReal_mul]
  simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, canonicalEmbed_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct, coeffs_mapPoly, Complex.ofRealHom_eq_coe, eq_intCast,
    Complex.ofReal_sub, halfCoeffs, mul_add, Finset.mul_sum, sub_mul, mul_sub,
    Finset.sum_sub_distrib] at hreal ⊢
  rw [hreal]
  congr 1
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    simp only [slotHalfIdx, Complex.ofReal_mul, ← mul_assoc,
      mul_left_comm _ (slotToCoeffMat m _ j k), hsc]

private theorem ckksArcsinBootstrap_half_phase_and_error_le
    {m deg b s r ℓ_out q₀ B_v : ℕ} (hi : Bool) (hq₀ : 0 < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + deg + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ) (p : ℝ → ℝ)
    (evalPoly : Ciphertext (2 ^ m) (P.q (ℓ_out + deg)) → Ciphertext (2 ^ m) (P.q ℓ_out))
    (E_poly : ℝ → ℝ)
    (heval : ∀ (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + deg))) (v : Negacyclic ℤ (2 ^ m))
      (u : Fin (2 ^ m / 2) → ℝ) {E : ℝ}, (∀ j, |u j| ≤ 1) →
      ct.phase (castPoly (q := P.q (ℓ_out + deg)) s_key) = castPoly (q := P.q (ℓ_out + deg)) v →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (P.Δ (ℓ_out + deg) : ℂ) * (u j : ℂ)‖ ≤ E) →
      ∃ v', (evalPoly ct).phase (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) v' ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ_out : ℂ) * (p (u j) : ℂ)‖ ≤ E_poly E)
    {B_range ε_c2s ε_approx : ℝ} (hBr : 0 < B_range)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiag : ∀ j k, ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagC2s hi k) j -
      ((P.Δ (ℓ_out + deg + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range) : ℝ) : ℂ) *
        (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_mr : Ciphertext (2 ^ m) (P.q (ℓ_out + deg + r + b + s + 1)))
    (v_in I : Negacyclic ℤ (2 ^ m)) (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hI : ∀ i : Fin (2 ^ m), |I.coeffs i| ≤ ((2 ^ m * P.secretBound + 1) / 2 : ℕ))
    (hph_mr : ct_mr.phase (castPoly (q := P.q (ℓ_out + deg + r + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ_out + deg + r + b + s + 1)) (v_in + (q₀ : ℤ) • I)) :
    let L_top := ℓ_out + deg + r + b + s + 1
    let dR : ℝ := (2 ^ m : ℕ)
    let h : ℝ := (2 ^ m / 2 : ℕ)
    let B_ksC := dR * (ksC2s.ℓ : ℝ) * dR * ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ)
    let Δ_c2s := P.Δ L_top / (dR * B_range)
    let E_c2s := 2 * (h * ε_c2s * (dR * B_range) + (|Δ_c2s| * h + h * ε_c2s) * B_ksC) + B_ksC
    let E_ev := doubleAngleErr P r (ℓ_out + deg)
      (ckksChebBSGSErr P b s (ℓ_out + deg + r) E_c2s c + P.Δ (ℓ_out + deg + r) * ε_approx)
    ∃ v_as : Negacyclic ℤ (2 ^ m),
      (evalPoly (ckksEvalMod P keys.rlk b s r (ℓ_out + deg) c
        (coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s hi) ct_mr))).phase
          (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) v_as ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_as j - (P.Δ ℓ_out : ℂ) *
        (p (Real.sin (2 * Real.pi * (v_in.coeffs (slotHalfIdx m hi j) : ℝ) / (q₀ : ℝ))) : ℂ)‖ ≤
          E_poly E_ev := by
  intro L_top dR h B_ksC Δ_c2s E_c2s E_ev
  let hd := pow_ne_zero m two_ne_zero
  have hqR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have : NeZero (P.q L_top) := ⟨(P.q_pos L_top).ne'⟩
  have hv_mr (i : Fin (2 ^ m)) : |((v_in + (q₀ : ℤ) • I).coeffs i : ℝ)| ≤ B_range := by
    have hvi : |(v_in.coeffs i : ℝ)| ≤ B_v := by
      simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hv_in i)
    have hIi : |(I.coeffs i : ℝ)| ≤ (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hI i)
    have hmul := mul_le_mul_of_nonneg_left hIi hqR.le
    have htri := abs_add_le (v_in.coeffs i : ℝ) ((q₀ : ℝ) * (I.coeffs i : ℝ))
    rw [abs_mul, abs_of_pos hqR] at htri
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linarith
  obtain ⟨v_c, hph_c, hE_c⟩ := coeffToSlot_phase_and_error_le hi ksC2s
    (castPoly (q := P.q L_top) s_key) keys.rotC2s keys.ckC2s hkeys.2.1 hkeys.2.2.1
    (diags.diagC2s hi) _ (B_err := 0) hdiag ct_mr (v_in + (q₀ : ℤ) • I) 0
    (by simpa only [add_zero] using hph_mr) (norm_embedInt_le hd _ hv_mr) (fun _ => by simp)
  have hE' (j : Fin (2 ^ m / 2)) : ‖embedInt hd v_c j - (P.Δ L_top : ℂ) *
      ((((v_in.coeffs (slotHalfIdx m hi j) : ℝ) +
        (q₀ : ℝ) * (I.coeffs (slotHalfIdx m hi j) : ℝ)) / B_range : ℝ) : ℂ)‖ ≤ E_c2s := by
    have heq : (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) *
          halfCoeffs hi (mapPoly (Int.castRingHom ℝ) (v_in + (q₀ : ℤ) • I)) j =
        (P.Δ L_top : ℂ) * ((((v_in.coeffs (slotHalfIdx m hi j) : ℝ) +
          (q₀ : ℝ) * (I.coeffs (slotHalfIdx m hi j) : ℝ)) / B_range : ℝ) : ℂ) := by
      simp only [Δ_c2s, dR, halfCoeffs, slotHalfIdx, coeffs_mapPoly, eq_intCast,
        Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_intCast]
      field_simp [Nat.cast_ne_zero.mpr hd, Complex.ofReal_ne_zero.mpr hBr.ne']
    simpa only [heq, zero_add, dR, h, B_ksC, Δ_c2s, E_c2s, L_top] using hE_c j
  obtain ⟨v_ev, hph_ev, hE_ev⟩ := ckksEvalMod_phase_and_error_le hq₀ P s_key keys.rlk hkeys.1 c
    hBr _ v_c (fun j => v_in.coeffs (slotHalfIdx m hi j))
    (fun j => I.coeffs (slotHalfIdx m hi j)) hph_c
    (fun j => by
      rw [abs_div, abs_of_pos hBr, div_le_one hBr]
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hv_mr (slotHalfIdx m hi j))
    hE' happrox
  exact heval _ v_ev _ (fun j => Real.abs_sin_le_one _) hph_ev hE_ev

private theorem ckksArcsinBootstrap_s2c_phase_and_error_le
    {m deg ℓ_out q₀ B_v : ℕ} (hq₀ : 0 < q₀) (P : LeveledParams m) {ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ m)) (rotS2c : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q ℓ_out)
      ksS2c.ℓ) (hrotS2c : ksS2c.ValidRotKeys (castPoly (q := P.q ℓ_out) s_key) rotS2c)
    (diags : BootstrapDiags m) (p : ℝ → ℝ) (M_p C_rem E_as Δ_out ε_s2c : ℝ)
    (hΔ_out : 0 ≤ Δ_out) (hCp : 0 ≤ C_rem) (hp_bd : ∀ u, |u| ≤ 1 → |p u| ≤ M_p)
    (hp_rem : ∀ u, |p (Real.sin u) - u| ≤ C_rem * |u| ^ (2 * deg + 1))
    (hdiag : ∀ hi j k, ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagS2c hi k) j -
      ((Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out : ℝ) : ℂ) *
        slotToCoeffMat m hi j (j + k)‖ ≤ ε_s2c)
    (v_in : Negacyclic ℤ (2 ^ m)) (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (ctLo ctHi : Ciphertext (2 ^ m) (P.q ℓ_out)) (vLo vHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) vLo)
    (hphHi : ctHi.phase (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) vHi)
    (hELo : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vLo j - (P.Δ ℓ_out : ℂ) *
      (p (Real.sin (2 * Real.pi * (v_in.coeffs (slotHalfIdx m false j) : ℝ) / (q₀ : ℝ))) : ℂ)‖ ≤
        E_as)
    (hEHi : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vHi j - (P.Δ ℓ_out : ℂ) *
      (p (Real.sin (2 * Real.pi * (v_in.coeffs (slotHalfIdx m true j) : ℝ) / (q₀ : ℝ))) : ℂ)‖ ≤
        E_as) :
    let dR : ℝ := (2 ^ m : ℕ)
    let h : ℝ := (2 ^ m / 2 : ℕ)
    let B_ksS := dR * (ksS2c.ℓ : ℝ) * dR * ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ)
    let Δ_s2c := Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out
    let B_as := M_p * P.Δ ℓ_out + E_as
    let E_s2c := h * ε_s2c * (2 * B_as) + (|Δ_s2c| * h + h * ε_s2c) * (2 * B_ksS)
    let E_prop := 2 * h * (Δ_s2c * E_as)
    let E_rem := dR * Δ_out * (C_rem * (2 * Real.pi) ^ (2 * deg) * (B_v : ℝ) ^ (2 * deg + 1) /
      (q₀ : ℝ) ^ (2 * deg))
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (slotToCoeff ksS2c.b rotS2c (diags.diagS2c false) (diags.diagS2c true) ctLo ctHi).phase
        (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
          (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤ E_s2c + E_prop + E_rem := by
  intro dR h B_ksS Δ_s2c B_as E_s2c E_prop E_rem
  let hd := pow_ne_zero m two_ne_zero
  have hqR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
  let tSlot (hi : Bool) (k : Fin (2 ^ m / 2)) : ℂ := (P.Δ ℓ_out : ℂ) *
    (p (Real.sin (2 * Real.pi * (v_in.coeffs (slotHalfIdx m hi k) : ℝ) / (q₀ : ℝ))) : ℂ)
  have hnorm_as (hi : Bool) (v : Negacyclic ℤ (2 ^ m))
      (hv : ∀ j, ‖embedInt hd v j - tSlot hi j‖ ≤ E_as) (j : Fin (2 ^ m / 2)) :
      ‖embedInt hd v j‖ ≤ B_as := by
    have h1 : ‖tSlot hi j‖ ≤ M_p * P.Δ ℓ_out := by
      simp only [tSlot, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.Δ_pos ℓ_out)]
      nlinarith [hp_bd _ (Real.abs_sin_le_one (2 * Real.pi *
        (v_in.coeffs (slotHalfIdx m hi j) : ℝ) / (q₀ : ℝ))), P.Δ_pos ℓ_out]
    linarith [norm_sub_norm_le (embedInt hd v j) (tSlot hi j), hv j]
  obtain ⟨v_out, hph_out, hE_out⟩ := slotToCoeff_phase_and_error_le ksS2c
    (castPoly (q := P.q ℓ_out) s_key) rotS2c hrotS2c (diags.diagS2c false) (diags.diagS2c true)
    Δ_s2c (B_errLo := 0) (B_errHi := 0) (hdiag false) (hdiag true) ctLo ctHi vLo 0 vHi 0
    (by simpa only [add_zero] using hphLo) (by simpa only [add_zero] using hphHi)
    (hnorm_as false vLo hELo) (hnorm_as true vHi hEHi) (fun _ => by simp) (fun _ => by simp)
  refine ⟨v_out, hph_out, fun j => ?_⟩
  have hΔs : 0 ≤ Δ_s2c :=
    div_nonneg (mul_nonneg hΔ_out (div_pos hqR Real.two_pi_pos).le) (P.Δ_pos ℓ_out).le
  have hm_sub (hi : Bool) (v : Negacyclic ℤ (2 ^ m))
      (hv : ∀ k, ‖embedInt hd v k - tSlot hi k‖ ≤ E_as) :
      ‖(slotToCoeffMat m hi).mulVec (embedInt hd v) j -
        (slotToCoeffMat m hi).mulVec (tSlot hi) j‖ ≤ h * E_as := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => E_as) fun k _ => by
      simpa only [norm_mul, slotToCoeffMat, Matrix.of_apply, norm_pow, norm_root, one_pow, one_mul]
        using hv k).trans_eq (by simp [h])
  let rPoly : Negacyclic ℂ (2 ^ m) := Negacyclic.ofCoeffs fun i =>
    (((q₀ : ℝ) / (2 * Real.pi)) * p (Real.sin (2 * Real.pi * (v_in.coeffs i : ℝ) / (q₀ : ℝ))) -
      (v_in.coeffs i : ℝ) : ℝ)
  have hrem_e := norm_canonicalEmbed_le (2 ^ m) hd rPoly (fun i => by
    have h1 := scaled_mod_approx_le_of_bound p (2 * deg) hqR.ne' hp_rem (v_in.coeffs i : ℝ) 0
    have hvi : |(v_in.coeffs i : ℝ)| ≤ B_v := by exact_mod_cast hv_in i
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_of_pos hqR] at h1
    simpa only [rPoly, Negacyclic.coeffs_ofCoeffs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hqR] using h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hvi _) (by positivity)) (by positivity))) j
  rw [show embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd v_in j =
      (embedInt hd v_out j - (Δ_s2c : ℂ) * ((slotToCoeffMat m false).mulVec (embedInt hd vLo) +
        (slotToCoeffMat m true).mulVec (embedInt hd vHi)) j) +
      (Δ_s2c : ℂ) * (((slotToCoeffMat m false).mulVec (embedInt hd vLo) j -
          (slotToCoeffMat m false).mulVec (tSlot false) j) +
        ((slotToCoeffMat m true).mulVec (embedInt hd vHi) j -
          (slotToCoeffMat m true).mulVec (tSlot true) j)) +
      (Δ_out : ℂ) * canonicalEmbed (2 ^ m) hd rPoly j by
    rw [← slotToCoeff_scaledPoly_sub_eq (q₀ := q₀) (Δ_out := Δ_out) p v_in (P.Δ_pos ℓ_out).ne' j]
    simp only [Δ_s2c, tSlot, Pi.add_apply]
    ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (by simpa only [mul_zero, zero_add, ← two_mul, dR, h, B_ksS, B_as, E_s2c] using hE_out j) ?_))
    ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔs]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hm_sub false vLo hELo) (hm_sub true vHi hEHi))) hΔs).trans_eq (by ring)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ_out]
    exact (mul_le_mul_of_nonneg_left hrem_e hΔ_out).trans_eq (by ring)

/-- End-to-end phase and canonical-embedding error bound for `ckksArcsinBootstrap3` (`1 ≤ m →`
guards all active hypotheses; at `m = 0`, `Fin (2 ^ 0 / 2)` is empty). -/
theorem ckksArcsinBootstrap3_phase_and_error_le {m b s r ℓ_out q₀ B_v : ℕ}
    (hBv : 1 ≤ m → 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBr : 1 ≤ m → 0 < B_range)
    (hΔ_out : 1 ≤ m → 0 ≤ Δ_out)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : 1 ≤ m → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksArcsinBootstrap3 P keys diags c ct_in).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤
          ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
            ε_approx := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact ⟨centerLiftPoly _, (castPoly_centerLiftPoly _).symm,
      fun j => absurd (one_le_of_fin_half j) (by omega)⟩
  have hq₀ : 0 < q₀ := by linarith [hBv hm1]
  obtain ⟨I, hph_mr, hI⟩ := modRaise_phase_and_quot_linf_le (Q := P.q (ℓ_out + 2 + r + b + s + 1))
    (hBv hm1) s_key v_in ct_in (hkeys hm1).1.secret_le (hv_in hm1) (hph_in hm1)
  have hhalf (hi : Bool) := ckksArcsinBootstrap_half_phase_and_error_le (deg := 2) hi hq₀ P s_key
    keys (hkeys hm1) diags c arcsinPoly3 (ckksArcsinPoly3 P keys.rlk ℓ_out)
    (ckksArcsinPoly3Err P ℓ_out)
    (fun ct v u _ hu hph hE =>
      ckksArcsinPoly3_phase_and_error_le P (fun _ => (hkeys hm1).1) ct v u hu (fun _ => hph) hE)
    (hBr hm1) (hK hm1) ((hdiags hm1).1 hi) (happrox hm1) _ v_in I (hv_in hm1) hI hph_mr
  obtain ⟨vLo, hphLo, hELo⟩ := hhalf false
  obtain ⟨vHi, hphHi, hEHi⟩ := hhalf true
  exact ckksArcsinBootstrap_s2c_phase_and_error_le (deg := 2) hq₀ P s_key keys.rotS2c
    (hkeys hm1).2.2.2 diags arcsinPoly3 (7 / 6) (3 / 40) _ Δ_out ε_s2c (hΔ_out hm1) (by norm_num)
    (fun u hu => by
      have h3 : |u ^ 3| ≤ 1 := by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 3
      simp only [arcsinPoly3]
      linarith [abs_add_le u (u ^ 3 / 6), abs_div (u ^ 3) 6,
        abs_of_pos (by norm_num : (0 : ℝ) < 6)])
    abs_arcsinPoly3_sin_sub_le (hdiags hm1).2 v_in (hv_in hm1) _ _ vLo vHi hphLo hphHi hELo hEHi

/-- End-to-end phase and canonical-embedding error bound for `ckksArcsinBootstrap5` (`1 ≤ m →`
guards all active hypotheses; at `m = 0`, `Fin (2 ^ 0 / 2)` is empty). -/
theorem ckksArcsinBootstrap5_phase_and_error_le {m b s r ℓ_out q₀ B_v : ℕ}
    (hBv : 1 ≤ m → 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBr : 1 ≤ m → 0 < B_range)
    (hΔ_out : 1 ≤ m → 0 ≤ Δ_out)
    (hK : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : 1 ≤ m → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksArcsinBootstrap5 P keys diags c ct_in).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤
          ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
            ε_approx := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact ⟨centerLiftPoly _, (castPoly_centerLiftPoly _).symm,
      fun j => absurd (one_le_of_fin_half j) (by omega)⟩
  have hq₀ : 0 < q₀ := by linarith [hBv hm1]
  obtain ⟨I, hph_mr, hI⟩ := modRaise_phase_and_quot_linf_le (Q := P.q (ℓ_out + 3 + r + b + s + 1))
    (hBv hm1) s_key v_in ct_in (hkeys hm1).1.secret_le (hv_in hm1) (hph_in hm1)
  have hhalf (hi : Bool) := ckksArcsinBootstrap_half_phase_and_error_le (deg := 3) hi hq₀ P s_key
    keys (hkeys hm1) diags c arcsinPoly5 (ckksArcsinPoly5 P keys.rlk ℓ_out)
    (ckksArcsinPoly5Err P ℓ_out)
    (fun ct v u _ hu hph hE =>
      ckksArcsinPoly5_phase_and_error_le P (fun _ => (hkeys hm1).1) ct v u hu (fun _ => hph) hE)
    (hBr hm1) (hK hm1) ((hdiags hm1).1 hi) (happrox hm1) _ v_in I (hv_in hm1) hI hph_mr
  obtain ⟨vLo, hphLo, hELo⟩ := hhalf false
  obtain ⟨vHi, hphHi, hEHi⟩ := hhalf true
  exact ckksArcsinBootstrap_s2c_phase_and_error_le (deg := 3) hq₀ P s_key keys.rotS2c
    (hkeys hm1).2.2.2 diags arcsinPoly5 (149 / 120) (5 / 112) _ Δ_out ε_s2c (hΔ_out hm1)
    (by norm_num)
    (fun u hu => by
      have hp3 : |u ^ 3| ≤ 1 := by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 3
      have hp5 : |u ^ 5| ≤ 1 := by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 5
      have h3 : |u ^ 3 / 6| ≤ 1 / 6 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith
      have h5 : |3 * u ^ 5 / 40| ≤ 3 / 40 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 40)]
        linarith
      simp only [arcsinPoly5]
      linarith [abs_add_le (u + u ^ 3 / 6) (3 * u ^ 5 / 40), abs_add_le u (u ^ 3 / 6)])
    abs_arcsinPoly5_sin_sub_le (hdiags hm1).2 v_in (hv_in hm1) _ _ vLo vHi hphLo hphHi hELo hEHi

private theorem decrypt_of_bootstrap_err {m ℓ_out B_v : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} {ct_out : Ciphertext (2 ^ m) (P.q ℓ_out)}
    {v_in : Negacyclic ℤ (2 ^ m)} {z : Fin (2 ^ m / 2) → ℂ} {Δ_out Δ_msg E_msg E_boot : ℝ}
    (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hboot : ∃ v_out : Negacyclic ℤ (2 ^ m),
      ct_out.phase (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) v_out ∧
      ∀ k : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out k -
          (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in k‖ ≤ E_boot)
    (hnowrap : Δ_out * (B_v : ℝ) + E_boot < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        ct_out j - z j‖ ≤ E_msg / Δ_msg + E_boot / (Δ_out * Δ_msg) := by
  let hd := pow_ne_zero m two_ne_zero
  obtain ⟨v_out, hph_out, hE_out⟩ := hboot
  let p_diff : Negacyclic ℝ (2 ^ m) :=
    mapPoly (Int.castRingHom ℝ) v_out - Δ_out • mapPoly (Int.castRingHom ℝ) v_in
  have hnw (i : Fin (2 ^ m)) : |(v_out.coeffs i : ℝ)| < (P.q ℓ_out : ℝ) / 2 := by
    have hdiff := abs_coeffs_le_of_canonicalEmbed (one_le_of_fin_half j) p_diff (fun k => by
      have heq : canonicalEmbedReal (2 ^ m) hd p_diff k =
          embedInt hd v_out k - (Δ_out : ℂ) * embedInt hd v_in k := by
        simp only [p_diff, canonicalEmbedReal_apply, embedInt_eq_canonicalEmbedReal, map_sub,
          mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [heq]
      exact hE_out k) i
    simp only [p_diff, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, coeffs_mapPoly, eq_intCast] at hdiff
    have hvi : |(v_in.coeffs i : ℝ)| ≤ B_v := by
      simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hv_in i)
    have htri := abs_sub_abs_le_abs_sub (v_out.coeffs i : ℝ) (Δ_out * (v_in.coeffs i : ℝ))
    rw [abs_mul, abs_of_pos hΔ_out] at htri
    nlinarith [hdiff, hvi, htri, hnowrap]
  have herr_j : ‖embedInt hd v_out j - ((Δ_out * Δ_msg : ℝ) : ℂ) * z j‖ ≤
      Δ_out * E_msg + E_boot := by
    rw [show embedInt hd v_out j - ((Δ_out * Δ_msg : ℝ) : ℂ) * z j =
        (Δ_out : ℂ) * (embedInt hd v_in j - (Δ_msg : ℂ) * z j) +
          (embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd v_in j) by
      rw [Complex.ofReal_mul]
      ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hE_out j))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_out]
    exact mul_le_mul_of_nonneg_left hz hΔ_out.le
  rw [decrypt_apply, hph_out, centerLiftPoly_castPoly_eq_of_real hnw]
  refine (norm_decode_sub_le hd (mul_pos hΔ_out hΔ_msg) v_out z j herr_j).trans_eq ?_
  field_simp [hΔ_out.ne', hΔ_msg.ne']

/-- End-to-end decryption error bound for `ckksArcsinBootstrap3` under the no-wrap guard at level
`ℓ_out` (existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`). -/
theorem decrypt_ckksArcsinBootstrap3_error_le {m b s r ℓ_out q₀ B_v : ℕ} (hBv : 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 2 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 2 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hnowrap : Δ_out * (B_v : ℝ) +
        ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        (ckksArcsinBootstrap3 P keys diags c ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksArcsinBootstrap3Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx / (Δ_out * Δ_msg) :=
  decrypt_of_bootstrap_err P hΔ_out hΔ_msg hv_in
    (ckksArcsinBootstrap3_phase_and_error_le (fun _ => hBv) P s_key keys (fun _ => hkeys) diags c
      (fun _ => hBr) (fun _ => hΔ_out.le) (fun _ => hK) (fun _ => hdiags) (fun _ => happrox) ct_in
      v_in (fun _ => hv_in) (fun _ => hph_in)) hnowrap j hz

/-- End-to-end decryption error bound for `ckksArcsinBootstrap5` under the no-wrap guard at level
`ℓ_out` (existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`). -/
theorem decrypt_ckksArcsinBootstrap5_error_le {m b s r ℓ_out q₀ B_v : ℕ} (hBv : 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + 3 + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + 3 + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hnowrap : Δ_out * (B_v : ℝ) +
        ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    (hz : ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        (ckksArcsinBootstrap5 P keys diags c ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksArcsinBootstrap5Err P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
          ε_approx / (Δ_out * Δ_msg) :=
  decrypt_of_bootstrap_err P hΔ_out hΔ_msg hv_in
    (ckksArcsinBootstrap5_phase_and_error_le (fun _ => hBv) P s_key keys (fun _ => hkeys) diags c
      (fun _ => hBr) (fun _ => hΔ_out.le) (fun _ => hK) (fun _ => hdiags) (fun _ => happrox) ct_in
      v_in (fun _ => hv_in) (fun _ => hph_in)) hnowrap j hz

/-! ### Closed Concrete and Boundary Witnesses -/

private noncomputable def arcsinWitParams : LeveledParams 1 where
  q k := 2 ^ (300 + 240 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 240
  Δ_pos _ := by positivity
  scale_step k := by
    rw [show 300 + 240 * (k + 1) = (300 + 240 * k) + 240 by omega,
      pow_add 2 (300 + 240 * k) 240, Nat.cast_mul, div_mul_eq_div_div, div_self (by positivity),
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  b := 1
  ksLen k := 300 + 240 * k
  q_le_gadget k := by simp
  kskBound := 1
  secretBound := 1
  freshBound := 2

private noncomputable def arcsinChebCoeffs : Fin (2 ^ (2 + 0)) → ℝ :=
  ![1 - 33 * Real.pi ^ 2 / 2 ^ 37, 16 * Real.pi ^ 2 / 2 ^ 37, -32 * Real.pi ^ 2 / 2 ^ 37, 0]

private theorem arcsinCheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum arcsinChebCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 78 * y) / ((2 ^ 77 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 17)| ≤ 1 / (2 : ℝ) ^ 52 := by
  set θ : ℝ := Real.pi * (8 * y - 1) / 2 ^ 18
  rw [show (2 * Real.pi * ((2 : ℝ) ^ 78 * y) / ((2 ^ 77 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 17 = θ by
    norm_num [θ]
    ring,
    show chebSum arcsinChebCoeffs y = 1 - θ ^ 2 / 2 by
      simp [chebSum, Fin.sum_univ_four, arcsinChebCoeffs, Polynomial.Chebyshev.T_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two, θ]
      ring, abs_sub_comm]
  have hθ : |θ| ≤ 1 / (2 : ℝ) ^ 13 := by
    rw [show θ = Real.pi * (8 * y - 1) / 2 ^ 18 from rfl, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
    have hy' : |8 * y - 1| ≤ 9 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
    nlinarith [Real.pi_lt_d2, abs_nonneg (8 * y - 1)]
  exact (Real.cos_bound (hθ.trans (by norm_num))).trans
    (by linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ 4])

private theorem wit_rat (k : ℕ) :
    (arcsinWitParams.q k : ℝ) / (arcsinWitParams.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 240 := by
  have h : (2 : ℝ) ^ 240 = _ * ((2 : ℝ) ^ 240) ^ 2 := arcsinWitParams.scale_step k
  linarith

private theorem wit_mul_le (ℓ : ℕ) (hℓ : ℓ ≤ 24) {M₁ M₂ E₁ E₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (hU₁ : E₁ ≤ (2 : ℝ) ^ 230) :
    0 ≤ mulRescaleErr arcsinWitParams ℓ M₁ M₂ E₁ E₂ ∧
      mulRescaleErr arcsinWitParams ℓ M₁ M₂ E₁ E₂ ≤ (M₁ + 1 / 1024) * E₂ + M₂ * E₁ + 4 := by
  have hℓR : (ℓ : ℝ) ≤ 24 := by exact_mod_cast hℓ
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, wit_rat,
    show ∀ k, arcsinWitParams.Δ k = (2 : ℝ) ^ 240 from fun _ => rfl,
    show ∀ k, arcsinWitParams.ksLen k = 300 + 240 * k from fun _ => rfl,
    show arcsinWitParams.b = 1 from rfl, show arcsinWitParams.kskBound = 1 from rfl,
    show arcsinWitParams.secretBound = 1 from rfl]
  norm_num
  exact ⟨by positivity, by nlinarith [hℓR, mul_le_mul_of_nonneg_right hU₁ h2,
    show (0 : ℝ) < (2 : ℝ) ^ 240 by positivity]⟩

private theorem wit_drop_le (ℓ : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ dropErr arcsinWitParams ℓ 1 E ∧ dropErr arcsinWitParams ℓ 1 E ≤ (1 + 1 / 1024) * E + 4 := by
  simp only [dropErr, rescaleNoise, rescaleNoiseOfBound, wit_rat,
    show ∀ k, arcsinWitParams.Δ k = (2 : ℝ) ^ 240 from fun _ => rfl,
    show arcsinWitParams.secretBound = 1 from rfl]
  norm_num
  exact ⟨by positivity, by linarith⟩

private theorem wit_linComb_le (ℓ : ℕ) {N : ℕ} (hN : N ≤ 4) (c : Fin N → ℝ) {M E : ℝ}
    (hM : ∑ i, |c i| ≤ M) (hE : 0 ≤ E) :
    0 ≤ linCombErr arcsinWitParams ℓ c 1 E ∧
      linCombErr arcsinWitParams ℓ c 1 E ≤ (M + 1 / 1024) * E + 5 := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ 240 := pow_pos (by norm_num) _
  have hrn : 0 ≤ rescaleNoise arcsinWitParams ∧ rescaleNoise arcsinWitParams ≤ 3 := by
    simp [rescaleNoise, rescaleNoiseOfBound, show arcsinWitParams.secretBound = 1 from rfl]
    norm_num
  simp only [linCombErr, wit_rat, show ∀ k, arcsinWitParams.Δ k = (2 : ℝ) ^ 240 from fun _ => rfl]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg (one_div_nonneg.mpr hq.le)
    (by nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (c i)])) hrn.1, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (show ((2 : ℝ) ^ 240 * ∑ i, |c i| + (N : ℝ) * (1 / 2)) * E +
      (N : ℝ) * ((2 : ℝ) ^ 240 * 1 / 2) ≤ (2 : ℝ) ^ 240 * ((M + 1 / 1024) * E + 2) by
    nlinarith [show (N : ℝ) ≤ 4 by exact_mod_cast hN,
      show (2 : ℝ) ≤ (2 : ℝ) ^ 240 / 1024 by norm_num]) (one_div_nonneg.mpr hq.le)
  rw [← mul_assoc, one_div_mul_cancel hq.ne', one_mul] at h1
  linarith [hrn.2]

private theorem wit_ev_le (deg : ℕ) (hdeg : deg = 2 ∨ deg = 3) :
    let L := 1 + deg + 17 + 2 + 0 + 1
    let ks : ℝ := ((2 ^ 1 : ℕ) : ℝ) * (arcsinWitParams.ksLen L : ℝ) * ((2 ^ 1 : ℕ) : ℝ) *
      ((2 ^ 1 - 1 : ℕ) : ℝ) * 1
    let E_c2s := 2 * (((2 ^ 1 / 2 : ℕ) : ℝ) * 2 * (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 78) +
      (|arcsinWitParams.Δ L / (((2 ^ 1 : ℕ) : ℝ) * (2 : ℝ) ^ 78)| * ((2 ^ 1 / 2 : ℕ) : ℝ) +
        ((2 ^ 1 / 2 : ℕ) : ℝ) * 2) * ks) + ks
    let E0 := ckksChebBSGSErr arcsinWitParams 2 0 (1 + deg + 17) E_c2s arcsinChebCoeffs +
      arcsinWitParams.Δ (1 + deg + 17) * (1 / (2 : ℝ) ^ 52)
    0 ≤ doubleAngleErr arcsinWitParams 17 (1 + deg) E0 ∧
      doubleAngleErr arcsinWitParams 17 (1 + deg) E0 ≤ (2 : ℝ) ^ 225 := by
  intro L ks E_c2s E0
  have hΔ : ∀ k, arcsinWitParams.Δ k = (2 : ℝ) ^ 240 := fun _ => rfl
  have hEc : 0 ≤ E_c2s ∧ E_c2s ≤ 2 ^ 178 := by rcases hdeg with rfl | rfl <;>
    simp only [E_c2s, ks, L, hΔ,
      show ∀ k, arcsinWitParams.ksLen k = 300 + 240 * k from fun _ => rfl] <;> norm_num
  have hbt (r ℓ : ℕ) (hℓ : ℓ ≤ 24) {U : ℝ} (h0 : 0 ≤ babyTableErr arcsinWitParams E_c2s r (ℓ + 1))
      (hU : babyTableErr arcsinWitParams E_c2s r (ℓ + 1) ≤ U) (h16 : 16 ≤ U ∧ U ≤ 2 ^ 200) :
      0 ≤ babyTableErr arcsinWitParams E_c2s (r + 1) ℓ ∧
        babyTableErr arcsinWitParams E_c2s (r + 1) ℓ ≤ 8 * U := by
    have hm := wit_mul_le ℓ hℓ zero_le_one zero_le_one h0 h0 (by linarith)
    dsimp only [babyTableErr]
    exact ⟨add_nonneg (le_trans (by norm_num) (le_max_left _ _)) (by linarith [hm.1]), by
      linarith [max_le (by linarith : (1 / 2 : ℝ) ≤ (1 + 1 / 1024) * U + 4)
        ((wit_drop_le ℓ h0).2.trans (by linarith : _ ≤ (1 + 1 / 1024) * U + 4)), hm.2]⟩
  have h1 := hbt 0 (1 + deg + 17 + 0 + 1 + 1) (by omega)
    (le_trans (by norm_num) (le_max_left _ _)) (max_le (by norm_num) hEc.2) (by norm_num)
  have h2 := hbt 1 (1 + deg + 17 + 0 + 1) (by omega) h1.1 h1.2 (by norm_num)
  have hlc := wit_linComb_le (1 + deg + 17) (by omega) arcsinChebCoeffs (M := 2) (by
    rw [show ∑ i, |arcsinChebCoeffs i| = |1 - 33 * Real.pi ^ 2 / 2 ^ 37| +
      |16 * Real.pi ^ 2 / 2 ^ 37| + |-32 * Real.pi ^ 2 / 2 ^ 37| by
        simp [Fin.sum_univ_four, arcsinChebCoeffs],
      abs_of_nonneg (by nlinarith [Real.pi_pos, Real.pi_lt_four]),
      abs_of_nonneg (by positivity), abs_of_nonpos (by nlinarith [sq_nonneg Real.pi])]
    nlinarith [Real.pi_pos, Real.pi_lt_four]) h2.1
  have hE0 : 0 ≤ E0 ∧ E0 ≤ 2 ^ 189 := by
    simp only [E0, ckksChebBSGSErr, bsgsRecErr, Fin.cast_eq_self, Nat.reducePow]
    have ht : arcsinWitParams.Δ (1 + deg + 17) * (1 / (2 : ℝ) ^ 52) = 2 ^ 188 := by
      rw [hΔ, show (240 : ℕ) = 188 + 52 by decide, pow_add]
      field_simp
    exact ⟨add_nonneg hlc.1 (by linarith [ht, show (0 : ℝ) ≤ 2 ^ 188 by norm_num]),
      by linarith [hlc.2, h2.2, ht]⟩
  have hda : ∀ r ≤ 17, ∀ x, 0 ≤ x → (17 / 4 : ℝ) ^ r * (x + 128) ≤ 2 ^ 225 →
      0 ≤ doubleAngleErr arcsinWitParams r (1 + deg) x ∧
        doubleAngleErr arcsinWitParams r (1 + deg) x ≤ (17 / 4 : ℝ) ^ r * (x + 128) :=
    Nat.rec (fun _ x hx _ => ⟨hx, show x ≤ (17 / 4 : ℝ) ^ 0 * (x + 128) from by linarith⟩)
      (fun r ih hr x hx hhi => by
        have hm := wit_mul_le (1 + deg + r) (by omega) zero_le_one zero_le_one hx hx
          (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 17 / 4) (n := r.succ)])
        have hs : (17 / 4 : ℝ) ^ r * (2 * mulRescaleErr arcsinWitParams (1 + deg + r) 1 1 x x +
            1 / 2 + 128) ≤ (17 / 4 : ℝ) ^ (r + 1) * (x + 128) := by
          rw [pow_succ']
          nlinarith [hm.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 4) r]
        exact (ih (by omega) _ (by linarith [hm.1]) (hs.trans hhi)).imp id (·.trans hs))
  have h17 : (17 / 4 : ℝ) ^ 17 * (E0 + 128) ≤ 2 ^ 225 := (mul_le_mul_of_nonneg_left
    (by linarith [hE0.2] : E0 + 128 ≤ 2 ^ 189 + 128)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 4) 17)).trans (by norm_num : _ ≤ (2 : ℝ) ^ 225)
  exact (hda 17 le_rfl E0 hE0.1 h17).imp id (·.trans h17)

private theorem wit_poly_errs_le {E : ℝ} (h0 : 0 ≤ E) (hhi : E ≤ (2 : ℝ) ^ 225) :
    (0 ≤ ckksArcsinPoly3Err arcsinWitParams 1 E ∧
      ckksArcsinPoly3Err arcsinWitParams 1 E ≤ (2 : ℝ) ^ 227) ∧
    (0 ≤ ckksArcsinPoly5Err arcsinWitParams 1 E ∧
      ckksArcsinPoly5Err arcsinWitParams 1 E ≤ (2 : ℝ) ^ 227) := by
  dsimp only [ckksArcsinPoly3Err, ckksArcsinPoly5Err]
  have ⟨hc6, hc40, hc29⟩ : (0 : ℝ) ≤ 1 / 6 ∧ (0 : ℝ) ≤ 3 / 40 ∧ (0 : ℝ) ≤ 29 / 120 := by norm_num
  have a1 := wit_mul_le 2 (by omega) zero_le_one zero_le_one h0 h0 (by linarith)
  have a2 := wit_linComb_le 2 (by omega) ![1 / 6] (M := 1 / 6) (by norm_num) h0
  have a3 := wit_mul_le 1 (by omega) hc6 zero_le_one a2.1 a1.1 (by linarith [a2.2])
  have b1 := wit_mul_le 3 (by omega) zero_le_one zero_le_one h0 h0 (by linarith)
  have b2 := wit_drop_le 3 h0
  have b3 := wit_linComb_le 3 (by omega) ![3 / 40] (M := 3 / 40) (by norm_num) h0
  have b4 := wit_mul_le 2 (by omega) hc40 zero_le_one b3.1 b1.1 (by linarith [b3.2])
  have b5 := wit_linComb_le 2 (by omega) ![1 / 6] (M := 1 / 6) (by norm_num) b2.1
  have b6 := wit_drop_le 2 b1.1
  have b7 := wit_drop_le 2 b2.1
  have b8 := wit_mul_le 1 (by omega) zero_le_one hc29 b6.1 (add_nonneg b5.1 b4.1)
    (by linarith [b1.2, b6.2])
  exact ⟨⟨add_nonneg (wit_drop_le 1 (wit_drop_le 2 h0).1).1 a3.1, by linarith [a1.2, a2.2, a3.2,
      (wit_drop_le 2 h0).2, (wit_drop_le 1 (wit_drop_le 2 h0).1).2]⟩,
    ⟨add_nonneg (wit_drop_le 1 b7.1).1 b8.1, by linarith [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2,
      b7.2, b8.2, (wit_drop_le 1 b7.1).2]⟩⟩

private theorem wit_boot_err_lt :
    ckksArcsinBootstrap3Err arcsinWitParams 2 0 17 1 (2 ^ 77) (2 ^ 67)
        ⟨1, arcsinWitParams.ksLen 23, 1⟩ ⟨1, arcsinWitParams.ksLen 1, 1⟩
        arcsinChebCoeffs ((2 : ℝ) ^ 78) ((2 : ℝ) ^ 180) 2 2 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 245 ∧
      ckksArcsinBootstrap5Err arcsinWitParams 2 0 17 1 (2 ^ 77) (2 ^ 67)
        ⟨1, arcsinWitParams.ksLen 24, 1⟩ ⟨1, arcsinWitParams.ksLen 1, 1⟩
        arcsinChebCoeffs ((2 : ℝ) ^ 78) ((2 : ℝ) ^ 180) 2 2 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 245 := by
  have hsc : (2 : ℝ) ^ 180 * ((2 ^ 77 : ℕ) / (2 * Real.pi)) / 2 ^ 240 ≤ 2 ^ 17 / 6 := by
    have h := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 77) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    norm_num at h ⊢
    linarith
  have hbr (k : ℕ) (c M : ℝ) (hc : 0 ≤ c) (hM : M ≤ 2) {Ea : ℝ} (hEa : 0 ≤ Ea ∧ Ea ≤ 2 ^ 227)
      (hk : c * (63 / 10 : ℝ) ^ (2 * k) < 2 ^ 12 ∧ 67 * (2 * k + 1) ≤ 77 * (2 * k) + 27) :
      4 * (M * 2 ^ 240 + Ea) + (2 ^ 180 * (2 ^ 77 / (2 * Real.pi)) / 2 ^ 240 + 2) * 4320 +
        2 * (2 ^ 180 * (2 ^ 77 / (2 * Real.pi)) / 2 ^ 240 * Ea) + 2 ^ 181 * (c * (2 * Real.pi) ^
          (2 * k) * ((2 ^ 67 : ℝ) ^ (2 * k + 1) / (2 ^ 77 : ℝ) ^ (2 * k))) < 2 ^ 245 := by
    have hp : (2 ^ 67 : ℝ) ^ (2 * k + 1) / (2 ^ 77 : ℝ) ^ (2 * k) ≤ 2 ^ 27 := by
      rw [← pow_mul, ← pow_mul, div_le_iff₀ (by positivity)]
      exact (pow_le_pow_right₀ (by norm_num) hk.2).trans_eq (by rw [pow_add, mul_comm])
    have hrem : c * (2 * Real.pi) ^ (2 * k) * ((2 ^ 67 : ℝ) ^ (2 * k + 1) /
        (2 ^ 77 : ℝ) ^ (2 * k)) < 2 ^ 39 := (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d2] : 2 * Real.pi ≤ 63 / 10)
        (2 * k)) hc) hp (by positivity) (by positivity)).trans_lt
      (by nlinarith [hk.1, show (0 : ℝ) < 2 ^ 27 by positivity])
    have hmul := mul_le_mul hsc hEa.2 hEa.1 (by positivity)
    norm_num at hsc hEa hmul hrem ⊢
    linarith
  have hE3 := wit_ev_le 2 (Or.inl rfl)
  have hE5 := wit_ev_le 3 (Or.inr rfl)
  have hΔ : ∀ k, arcsinWitParams.Δ k = (2 : ℝ) ^ 240 := fun _ => rfl
  have hlen : ∀ k, arcsinWitParams.ksLen k = 300 + 240 * k := fun _ => rfl
  refine ⟨lt_of_eq_of_lt ?_ (hbr 2 (3 / 40) (7 / 6) (by norm_num) (by norm_num)
      (wit_poly_errs_le hE3.1 hE3.2).1 (by norm_num)),
    lt_of_eq_of_lt ?_ (hbr 3 (5 / 112) (149 / 120) (by norm_num) (by norm_num)
      (wit_poly_errs_le hE5.1 hE5.2).2 (by norm_num))⟩
  · simp [ckksArcsinBootstrap3Err, hΔ, hlen, abs_div, abs_mul, abs_pow, abs_of_pos Real.pi_pos]
    ring
  · simp [ckksArcsinBootstrap5Err, hΔ, hlen, abs_div, abs_mul, abs_pow, abs_of_pos Real.pi_pos]
    ring

-- Witness 1: closed non-degenerate instantiation of both `decrypt_ckksArcsinBootstrap3_error_le`
-- and `decrypt_ckksArcsinBootstrap5_error_le` at `m = 1`, `b = 2, s = 0, r = 17, ℓ_out = 1`,
-- `q₀ = 2 ^ 77 < 2 ^ 540 = arcsinWitParams.q 1`, ternary secret `1 - X`, proving `< 1 / 3`
-- decryption error alongside strict analytic gains `septic < quintic < cubic`.
private example :
    let P := arcsinWitParams
    let q₀ : ℕ := 2 ^ 77
    let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let e_err : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 5]
    let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 1)) : KeySwitchKey (2 ^ 1) q ℓ :=
      kskEncrypt 1 (castPoly (q := q) s_key) tgt (fun _ => a q) (fun _ => e_err)
    let mkKeys (L : ℕ) : BootstrapKeys P L 1 ⟨1, P.ksLen L, 1⟩ ⟨1, P.ksLen 1, 1⟩ :=
      ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
       fun k => mkKsk (P.q L) (P.ksLen L)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q L) s_key)),
       mkKsk (P.q L) (P.ksLen L)
        (galoisAutomorph 3 (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero))
          (castPoly (q := P.q L) s_key)),
       fun k => mkKsk (P.q 1) (P.ksLen 1)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 1) s_key))⟩
    let mkDiags (L : ℕ) : BootstrapDiags 1 :=
      ⟨fun hi k => encode (by decide) (P.Δ L / (2 * (2 : ℝ) ^ 78)) fun j =>
        (slotToCoeffMat 1 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) ((2 : ℝ) ^ 180 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1) fun j =>
        slotToCoeffMat 1 hi j (j + k)⟩
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 / 2 : ℂ)
    let ct_in := encrypt (castPoly (q := q₀) s_key) (a q₀)
      (encode (m := 1) (by decide) ((2 : ℝ) ^ 67) z) e_err
    q₀ < P.q 1 ∧
      (5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * ((2 ^ 67 : ℕ) : ℝ) ^ 7 / (q₀ : ℝ) ^ 6 <
        (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * ((2 ^ 67 : ℕ) : ℝ) ^ 5 / (q₀ : ℝ) ^ 4 ∧
      (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * ((2 ^ 67 : ℕ) : ℝ) ^ 5 / (q₀ : ℝ) ^ 4 <
        (2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * ((2 ^ 67 : ℕ) : ℝ) ^ 3 ∧
      (∀ j, ‖decrypt (pow_ne_zero 1 two_ne_zero) ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 67)
        (castPoly (q := P.q 1) s_key) (ckksArcsinBootstrap3 (r := 17) P (mkKeys 23) (mkDiags 23)
          arcsinChebCoeffs ct_in) j - z j‖ < 1 / 3) ∧
      (∀ j, ‖decrypt (pow_ne_zero 1 two_ne_zero) ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 67)
        (castPoly (q := P.q 1) s_key) (ckksArcsinBootstrap5 (r := 17) P (mkKeys 24) (mkDiags 24)
          arcsinChebCoeffs ct_in) j - z j‖ < 1 / 3) := by
  intro P q₀ s_key e_err a mkKsk mkKeys mkDiags z ct_in
  let v_in := encode (m := 1) (by decide) ((2 : ℝ) ^ 67) z + e_err
  have he : ∀ i : Fin (2 ^ 1), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hmk_ex (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 1)) :
      ∃ e, IsKSK 1 (castPoly s_key) tgt (mkKsk q ℓ tgt) e ∧
        ∀ k i, |(e k).coeffs i| ≤ (1 : ℕ) :=
    ⟨fun _ => e_err, isKSK_kskEncrypt 1 (castPoly s_key) tgt (fun _ => a q) (fun _ => e_err),
      fun _ => he⟩
  have hrot_ok (k : ℕ) :
      KeySwitchSpec.ValidRotKeys ⟨1, P.ksLen k, 1⟩ (castPoly (q := P.q k) s_key)
        (fun j => mkKsk (P.q k) (P.ksLen k)
          (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly (q := P.q k) s_key))) :=
    ⟨P.q_le_gadget k, fun _ => hmk_ex (P.q k) (P.ksLen k) _⟩
  have hkeys (L : ℕ) : ValidBootstrapKeys s_key (mkKeys L) :=
    ⟨⟨fun i => by fin_cases i <;> decide, fun k => hmk_ex (P.q k) (P.ksLen k) _⟩,
     hrot_ok L, ⟨P.q_le_gadget L, hmk_ex (P.q L) (P.ksLen L) _⟩, hrot_ok 1⟩
  have hdiags (L : ℕ) : ValidBootstrapDiags (P.Δ L / (2 * (2 : ℝ) ^ 78))
      ((2 : ℝ) ^ 180 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1) 2 2 (mkDiags L) :=
    ⟨fun hi j k => (norm_embedInt_encode_sub_le (by decide) _ _ j).trans (by norm_num),
     fun hi j k => (norm_embedInt_encode_sub_le (by decide) _ _ j).trans (by norm_num)⟩
  have hz (j : Fin (2 ^ 1 / 2)) : ‖embedInt (pow_ne_zero 1 two_ne_zero) v_in j -
      ((2 ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 67) (B := 1) z e_err
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hvin (i : Fin (2 ^ 1)) : |v_in.coeffs i| ≤ (2 ^ 67 : ℕ) := by
    have hv := (abs_coeffs_int_le_of_approx (by decide) (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 67)
      v_in z (M := 1 / 2) (fun _ => by simp [z]) hz i).trans (by norm_num : _ ≤ ((2 ^ 67 : ℕ) : ℝ))
    rw [← Int.cast_abs, ← Int.cast_natCast] at hv
    exact (Int.cast_le (R := ℝ)).mp hv
  obtain ⟨hE3, hE5⟩ := wit_boot_err_lt
  have hθ : 2 * Real.pi * ((2 ^ 67 : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
    simp only [q₀, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [Real.pi_lt_four]
  have hq1 : (2 : ℝ) ^ 249 < (P.q 1 : ℝ) := by
    rw [show P.q 1 = 2 ^ (300 + 240 * 1) from rfl, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have hK : ((2 ^ 67 : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ 1 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 78 := by
    rw [show P.secretBound = 1 from rfl]
    norm_num [q₀]
  have htot : (6 : ℝ) / 2 ^ 67 + (2 : ℝ) ^ 245 / (2 ^ 180 * 2 ^ 67) < 1 / 3 := by norm_num
  have hBv : 2 * 2 ^ 67 < q₀ := by norm_num [q₀]
  refine ⟨Nat.cast_lt.mp ((by norm_num [q₀] : (q₀ : ℝ) < (2 : ℝ) ^ 249).trans hq1),
    scaledArcsin5_bound_lt_arcsin3_bound (by positivity) hθ,
    scaledArcsin3_bound_lt_sin_bound (by positivity) hθ, fun j => ?_, fun j => ?_⟩
  · exact (decrypt_ckksArcsinBootstrap3_error_le (b := 2) (s := 0) (r := 17) (ℓ_out := 1)
      hBv P s_key (mkKeys 23) (hkeys 23) (mkDiags 23) arcsinChebCoeffs
      (by positivity) (by positivity) (by positivity) hK (hdiags 23) arcsinCheb_approx ct_in v_in
      z hvin (phase_encrypt _ _ _ _) (by linarith [hE3, hq1]) j (hz j)).trans_lt
        (by linarith [div_lt_div_of_pos_right hE3 (by positivity : (0 : ℝ) < 2 ^ 180 * 2 ^ 67)])
  · exact (decrypt_ckksArcsinBootstrap5_error_le (b := 2) (s := 0) (r := 17) (ℓ_out := 1)
      hBv P s_key (mkKeys 24) (hkeys 24) (mkDiags 24) arcsinChebCoeffs
      (by positivity) (by positivity) (by positivity) hK (hdiags 24) arcsinCheb_approx ct_in v_in
      z hvin (phase_encrypt _ _ _ _) (by linarith [hE5, hq1]) j (hz j)).trans_lt
        (by linarith [div_lt_div_of_pos_right hE5 (by positivity : (0 : ℝ) < 2 ^ 180 * 2 ^ 67)])

-- Witness 2: exact `θ = 0` / `x = 0` / `B_v = 0` zero-error and `m = 0, q₀ = 0` vacuous-slot
-- boundaries for both `ckksArcsinBootstrap3` and `ckksArcsinBootstrap5`.
private example :
    arcsinPoly3 (Real.sin 0) - 0 = 0 ∧
      arcsinPoly5 (Real.sin 0) - 0 = 0 ∧
      scaledArcsinSin3 1 0 = 0 ∧
      scaledArcsinSin5 1 0 = 0 ∧
      (3 / 40 : ℝ) * (2 * Real.pi) ^ 4 * (0 : ℝ) ^ 5 / (1 : ℝ) ^ 4 = 0 ∧
      (5 / 112 : ℝ) * (2 * Real.pi) ^ 6 * (0 : ℝ) ^ 7 / (1 : ℝ) ^ 6 = 0 ∧
      (∀ (P : LeveledParams 0) (s_key : Negacyclic ℤ (2 ^ 0))
        (keys : BootstrapKeys P 3 0 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) (diags : BootstrapDiags 0)
        (c : Fin (2 ^ (0 + 0)) → ℝ) (ct_in : Ciphertext (2 ^ 0) 0),
        ∃ v_out, (ckksArcsinBootstrap3 (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
          P keys diags c ct_in).phase (castPoly (q := P.q 0) s_key) = castPoly v_out) ∧
      (∀ (P : LeveledParams 0) (s_key : Negacyclic ℤ (2 ^ 0))
        (keys : BootstrapKeys P 4 0 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) (diags : BootstrapDiags 0)
        (c : Fin (2 ^ (0 + 0)) → ℝ) (ct_in : Ciphertext (2 ^ 0) 0),
        ∃ v_out, (ckksArcsinBootstrap5 (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
          P keys diags c ct_in).phase (castPoly (q := P.q 0) s_key) = castPoly v_out) := by
  refine ⟨by simp [arcsinPoly3], by simp [arcsinPoly5], by simp [scaledArcsinSin3, arcsinPoly3],
    by simp [scaledArcsinSin5, arcsinPoly5], by norm_num, by norm_num,
    fun P s_key keys diags c ct_in => ?_, fun P s_key keys diags c ct_in => ?_⟩
  · obtain ⟨v_out, hph, _⟩ := ckksArcsinBootstrap3_phase_and_error_le (B_v := 0) (q₀ := 0)
      (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (B_range := 0) (Δ_out := 0)
      (ε_c2s := 0) (ε_s2c := 0) (ε_approx := 0) (fun h => by omega) P s_key keys
      (fun h => by omega) diags c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      (fun h => by omega) (fun h => by omega) ct_in 0 (fun h => by omega) (fun h => by omega)
    exact ⟨v_out, hph⟩
  · obtain ⟨v_out, hph, _⟩ := ckksArcsinBootstrap5_phase_and_error_le (B_v := 0) (q₀ := 0)
      (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (B_range := 0) (Δ_out := 0)
      (ε_c2s := 0) (ε_s2c := 0) (ε_approx := 0) (fun h => by omega) P s_key keys
      (fun h => by omega) diags c (fun h => by omega) (fun h => by omega) (fun h => by omega)
      (fun h => by omega) (fun h => by omega) ct_in 0 (fun h => by omega) (fun h => by omega)
    exact ⟨v_out, hph⟩

end Cslib.Crypto.RLWE.CKKS
