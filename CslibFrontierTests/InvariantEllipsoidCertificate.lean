/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the output bounds for bounded inputs)

import CslibFrontier.Algorithms.LinearAlgebra.InvariantEllipsoidCertificate
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Tests for output bounds of a linear system with several bounded inputs

One state, with a disturbance `d` and an unknown gain `h`:

  `x' = -x + d + h x`,  `|d| ≤ 1`,  `|h| ≤ 1/2`,

so that `|x| ≤ 2` at rest. The certificate, whose ellipsoid is `x² ≤ 5`, proves that the output
`4 - x - d / 2`, on which the disturbance also acts directly, stays positive. The bounds of `d` are
assumed only at the times at which the output is nonnegative.

A second system, `x' = -x + d` with `1 ≤ d ≤ 2`, has a disturbance whose range does not contain
zero, and the output `4 - x`, a function of the state.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InvariantEllipsoidCertificate

open Set Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.LinearAlgebra.SectorLoop

/-- The system. The inputs are `d`, in a sector of the constant `1`, and `h x`, in a sector of
`x`. -/
def loop : SectorLoop 1 2 where
  state := [[-1, 1, 1, 0]]
  signals := [[0, 0, 0, 1], [1, 0, 0, 0]]
  lo := [-1, -1 / 2]
  hi := [1, 1 / 2]
  output := [-1, -1 / 2, 0, 4]

/-- The certificate. -/
def cert : InvariantEllipsoidCert where
  P := [[1 / 5]]
  rate := 1 / 4
  decayMult := [6 / 25, 1 / 5]
  decay := ⟨[[1], [-1, 1], [-1, -5 / 7, 1], [0, 0, 0, 1]], [1 / 5, 7 / 25, 2 / 35, 1 / 50]⟩
  gain := 2 / 5
  outputMult := [1 / 10, 1 / 100]
  output := ⟨[[1], [0, 1], [0, 0, 1], [-80 / 79, -1, 0, 1]], [79 / 200, 1 / 5, 1 / 50, 156 / 395]⟩

theorem cert_check : cert.check loop = true := by decide +kernel

/-- The value of a row of the system. -/
theorem affine_row (a b c e : ℚ) (x d y : ℝ) :
    affine [a, b, c, e] (fun _ : Fin 1 => x) ![d, y] = a * x + b * d + c * y + e := by
  rw [affine, formEval, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [Fin.sum_univ_two, add_assoc]

/-- **The output stays positive**, from every start with `x² ≤ 5`, if it is nonnegative there. -/
example {x d : ℝ → ℝ} {h b : ℝ} (hh : h ∈ Icc (-1 / 2) (1 / 2))
    (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (-x t + d t + h * x t) (Icc 0 b) t)
    (hd : ContinuousOn d (Icc 0 b))
    (hd₁ : ∀ t ∈ Icc 0 b, 0 ≤ 4 - x t - d t / 2 → d t ∈ Icc (-1) 1)
    (h₀ : x 0 ^ 2 ≤ 5) (h₁ : 0 ≤ 4 - x 0 - d 0 / 2) {t : ℝ} (ht : t ∈ Icc 0 b) :
    0 < 4 - x t - d t / 2 := by
  have hout (t : ℝ) : affine loop.output (fun _ : Fin 1 => x t) ![d t, h * x t] =
      4 - x t - d t / 2 := by
    rw [loop, affine_row]
    push_cast
    ring
  have hxc : ContinuousOn x (Icc 0 b) := fun t ht => (hx t ht).continuousWithinAt
  have H := InvariantEllipsoidCert.stays cert_check (x := fun t _ => x t)
    (w := fun t => ![d t, h * x t]) (a := 0) (b := b)
    (fun t ht => hasDerivWithinAt_pi.2 fun i => ?_) ?_ (fun t ht hf => ?_) ?_ ?_ ht
  · exact hout t ▸ H.2
  · refine (hx t ht).congr_deriv ?_
    rw [Fin.eq_zero i]
    refine Eq.trans ?_ (affine_row (-1) 1 1 0 (x t) (d t) (h * x t)).symm
    push_cast
    ring
  · simp only [hout]
    fun_prop
  · have h₂ := hd₁ t ht (hout t ▸ hf)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h₃ := mul_nonneg (sub_nonneg.2 h₂.1) (sub_nonneg.2 h₂.2)
      refine h₃.trans_eq (Eq.trans ?_ (congrArg (fun σ : ℝ => (d t - ((-1 : ℚ) : ℝ) * σ) *
        (((1 : ℚ) : ℝ) * σ - d t)) (affine_row 0 0 0 1 (x t) (d t) (h * x t)).symm))
      push_cast
      ring
    · have h₃ := mul_sub_nonneg_of_gain (w := h * x t) (σ := x t) rfl hh.1 hh.2
      refine h₃.trans_eq (Eq.trans ?_ (congrArg (fun σ : ℝ => (h * x t - ((-1 / 2 : ℚ) : ℝ) * σ) *
        (((1 / 2 : ℚ) : ℝ) * σ - h * x t)) (affine_row 1 0 0 0 (x t) (d t) (h * x t)).symm))
      push_cast
      ring
  · simp [InvariantEllipsoidCert.form, cert, Matrix.mulVec, dotProduct, ofLists_apply,
      ofList_apply]
    linarith
  · exact hout 0 ▸ h₁

/-- A greater disturbance, a greater gain and a smaller limit are rejected. -/
example : cert.check (n := 1) (m := 2) { loop with lo := [-2, -1 / 2], hi := [2, 1 / 2] } = false ∧
    cert.check (n := 1) (m := 2) { loop with lo := [-1, -1], hi := [1, 1] } = false ∧
    cert.check (n := 1) (m := 2) { loop with output := [-1, -1 / 2, 0, 2] } = false := by
  decide +kernel

/-- Altered certificates are rejected: the rate and a multiplier. -/
example : { cert with rate := 0 }.check loop = false ∧
    { cert with decayMult := [-1, 1 / 5] }.check loop = false := by decide +kernel

/-- **For all gains and disturbances in their limits** there is a rest state, it is in the
ellipsoid, and the inputs are a function of the state. -/
example {g : Fin 2 → ℝ} (hg : ∀ k : Fin 2, (loop.lo.getD k 0 : ℚ) ≤ g k ∧
    g k ≤ (loop.hi.getD k 0 : ℚ)) :
    (∃ (x : Fin 1 → ℝ) (w : Fin 2 → ℝ), loop.IsAdmissible x w ∧
      (∀ i : Fin 1, affine (loop.state.getD i []) x w = 0) ∧ cert.form 1 x ≤ 1) ∧
    ∀ x : Fin 1 → ℝ, ∃! w : Fin 2 → ℝ,
      ∀ k : Fin 2, w k = g k * affine (loop.signals.getD k []) x w := by
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨x, w, hw, hx⟩ := InvariantEllipsoidCert.exists_rest cert_check hg 0
    have hadm : loop.IsAdmissible x w := fun k =>
      mul_sub_nonneg_of_gain ((hw k).trans (zero_add _)) (hg k).1 (hg k).2
    exact ⟨x, w, hadm, hx, InvariantEllipsoidCert.le_one_of_rest cert_check hadm hx⟩
  · obtain ⟨w₀, K, hK⟩ := InvariantEllipsoidCert.exists_input cert_check hg
    have h (w : Fin 2 → ℝ) := hK x 0 w
    simp only [Pi.zero_apply, zero_add] at h
    exact ⟨w₀ + K (x, 0), (h _).2 rfl, fun w hw => (h w).1 hw⟩

/-- The system `x' = -x + d` with `1 ≤ d ≤ 2` and the output `4 - x`. -/
def offsetLoop : SectorLoop 1 1 where
  state := [[-1, 1, 0]]
  signals := [[0, 0, 1]]
  lo := [1]
  hi := [2]
  output := [-1, 0, 4]

/-- The certificate of `offsetLoop`, with the ellipsoid `x² ≤ 9`. -/
def offsetCert : InvariantEllipsoidCert where
  P := [[1 / 9]]
  rate := 1 / 2
  decayMult := [1 / 2]
  decay := ⟨[[1], [-1, 1], [0, -27 / 16, 1]], [1 / 9, 8 / 9, 15 / 32]⟩
  gain := 1 / 3
  outputMult := [1 / 10]
  output := ⟨[[1], [0, 1], [-3 / 2, -3 / 2, 1]], [2 / 9, 1 / 5, 7 / 60]⟩

theorem offsetCert_check : offsetCert.check offsetLoop = true := by decide +kernel

/-- **An output of the state alone** needs no assumption at the start, although zero is not in the
range of the disturbance. -/
example {x : ℝ → Fin 1 → ℝ} {w : ℝ → Fin 1 → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x
      (fun i => affine (offsetLoop.state.getD i []) (x t) (w t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, 0 ≤ affine offsetLoop.output (x t) (w t) →
      offsetLoop.IsAdmissible (x t) (w t))
    (h₀ : offsetCert.form 1 (x a) ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < affine offsetLoop.output (x t) (w t) :=
  (InvariantEllipsoidCert.stays_of_isStateOutput offsetCert_check (by decide +kernel) hx hw h₀
    ht).2

end CslibFrontierTests.InvariantEllipsoidCertificate
