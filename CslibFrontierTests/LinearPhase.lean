/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.LinearPhaseCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Linear phase: a second-order low-pass

* `isLinearPhase_lowPass`: `3 / ((b s)² + 3 b s + 3)`, for `b = 1` the Bessel filter with a delay of
  `1`, has linear phase up to `1 / 50` rad for `ω ∈ [0, 1]` and every `b ∈ [19/20, 21/20]`. Its
  delay follows `b`: no single delay would do. The certificate came from an untrusted search.
* `not_isLinearPhase_resonant`: no delay fits the resonant `1 / (s² + s / 2 + 1)` within
  `1 / 10` rad, by its values at `ω = 1` and `ω = 1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearPhase

open Complex Polynomial Cslib.LinearAlgebra Cslib.LinearAlgebra.BoxGain

/-- The box: `b ∈ [19/20, 21/20]`. -/
private def box : BoxSpec := ⟨1, [19 / 20], [21 / 20], [⟨0, 0⟩]⟩

/-- The numerator `3`. -/
private def num : ParPoly := [⟨[], [3]⟩]

/-- The denominator `3 + 3 b s + b² s²`. -/
private def den : ParPoly := [⟨[], [3]⟩, ⟨[0], [0, 3]⟩, ⟨[0, 0], [0, 0, 1]⟩]

private def cert : LinearPhaseCert where
  delay := 19761 / 20000
  slopes := [947 / 1000]
  sign := 1
  dc := ⟨[⟨[3, 3 / 1000, 1 / 1000000, 3], [3, 3 / 1000, 1 / 1000000, 3]⟩], .leaf [⟨0, ⟨0,
    some (10001 / 10000000000), 0, [167 / 100000000000], [351 / 100000000], [1], [1], [1], [0],
    [.nonpos]⟩⟩]⟩
  steps := [
    ⟨31 / 100, [1, 247 / 250, 13 / 40], 5, 1, .disc (2 / 107)
      ⟨[⟨[3, 93 / 100, 12 / 125], [3, 93 / 100, 12 / 125, 16 / 5, 89 / 100]⟩], .leaf [⟨0, ⟨0,
        some (9611 / 100000), 0, [79 / 250000], [49 / 500], [1], [1], [1], [0], [.nonpos]⟩⟩]⟩⟩,
    ⟨1, [1, 247 / 250, 523 / 1250, 919 / 10000, 9 / 1000], 9, 19 / 10,
      .sector (1129 / 250000) (1457 / 100000)
      ⟨[⟨[3, 3, 1, 42 / 5, 29 / 5], [3, 3, 1, 42 / 5, 29 / 5]⟩], .split 0 (1 / 2)
        (.leaf [⟨0, ⟨961 / 10000, some (10001 / 10000), 0, [351 / 1000000], [89 / 250000], [1],
          [1], [1], [33 / 100], [.lowerBound]⟩⟩])
        (.leaf [⟨0, ⟨961 / 10000, some (10001 / 10000), 0, [7 / 20000], [177 / 500000], [1], [1],
          [1], [39 / 100], [.lowerBound]⟩⟩])⟩
      ⟨[⟨[3, 21 / 10, 12 / 25, 49 / 10, 27 / 10], [3, 21 / 10, 12 / 25, 49 / 10, 27 / 10]⟩],
        .leaf [⟨0, ⟨961 / 10000, some (10001 / 10000), 0, [57 / 62500], [923 / 1000000], [1], [1],
          [1], [0], [.nonpos]⟩⟩]⟩⟩]

/-- **A low-pass with linear phase**, for every time scale in a range. -/
theorem isLinearPhase_lowPass {b : ℝ} (hb : b ∈ Set.Icc (19 / 20) (21 / 20)) :
    ∃ τ : ℝ, |τ - 19761 / 20000| ≤ 947 / 20000 ∧
      IsLinearPhase (fun s => 3 / ((b * s) ^ 2 + 3 * b * s + 3)) (Set.Icc 0 1) τ (1 / 50) := by
  have h : cert.check box num den (1 / 50) 0 1 = true := by decide +kernel
  have hv : box.val (fun _ => (b - 19 / 20) * 10) 0 = b := by
    simp only [BoxSpec.val, box, List.getD_cons_zero]
    push_cast
    ring
  obtain ⟨τ, hτ, hl⟩ := (LinearPhaseCert.isLinearPhase_of_check
    (t := fun _ => (b - 19 / 20) * 10)
    (fun _ _ => ⟨by linarith [hb.1], by linarith [hb.2]⟩) h).2
  refine ⟨τ, ?_, ?_⟩
  · have hs : cert.spread box = 947 / 20000 := by decide +kernel
    rw [hs] at hτ
    norm_num [cert] at hτ
    exact hτ
  · convert hl using 1
    · funext s
      simp only [ParPoly.eval, num, den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.prod_cons, List.prod_nil, hv, ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul,
        map_zero, aeval_C, aeval_X, eq_ratCast, mul_one, ofReal_one]
      push_cast
      ring_nf
    · push_cast
      rfl
    · push_cast
      rfl

/-- A smaller error, a wider band, an empty band, another delay, one delay for all time scales, and
a certificate without steps are rejected. -/
example : cert.check box num den (1 / 100) 0 1 = false ∧
    cert.check box num den (1 / 50) 0 2 = false ∧ cert.check box num den (1 / 50) 1 0 = false ∧
    { cert with delay := 9 / 10 }.check box num den (1 / 50) 0 1 = false ∧
    { cert with slopes := [] }.check box num den (1 / 50) 0 1 = false ∧
    { cert with steps := [] }.check box num den (1 / 50) 0 1 = false := by decide +kernel

/-- **A resonant low-pass does not have linear phase**, whatever the delay. -/
theorem not_isLinearPhase_resonant (τ : ℝ) :
    ¬ IsLinearPhase (fun s => 1 / (s ^ 2 + s / 2 + 1)) (Set.Icc 0 1) τ (1 / 10) := by
  intro h
  have := (h.re_pos_and_im_sq_le (η := 1 / 2) (p := 2) (q := 1) (z := 48 / 25 - 64 / 25 * I)
    (by norm_num) (by norm_num) (by norm_num; linarith [Real.pi_gt_three]) ?_).2
  · norm_num [normSq_apply] at this
  · apply Complex.ext <;> norm_num [normSq_apply, pow_two, div_re, div_im, Complex.inv_re, inv_im]

end CslibFrontierTests.LinearPhase
