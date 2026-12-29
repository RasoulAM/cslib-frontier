/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the certificates of invariant sets)

import CslibFrontier.Algorithms.LinearAlgebra.ClippedFeedbackRegionCertificate
import CslibFrontier.Algorithms.LinearAlgebra.InvariantEllipsoidCertificate
import CslibFrontier.Algorithms.LinearAlgebra.InvariantPolyhedronCertificate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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

/-! ### A polyhedron that a clocked system never leaves

One state and a comparator that subtracts `1` when `x ≥ 0` and adds `1` when `x ≤ 0`:
`x' = x + w - 1` or `x' = x + w + 1`, with `|w| ≤ 3/5`. At `x = 0` both modes are allowed. The
interval `[-8/5, 8/5]` is never left. -/

/-- The system: one mode for each decision of the comparator. -/
def comparator : PiecewiseAffine where
  modes := [⟨[[1]], [[1]], [-1], [⟨[-1], 0⟩]⟩, ⟨[[1]], [[1]], [1], [⟨[1], 0⟩]⟩]
  input := [⟨[1], 3 / 5⟩, ⟨[-1], 3 / 5⟩]

/-- The interval, and why it is never left: for `x ≥ 0`, `x + w - 1 ≤ x` and
`x + w - 1 ≥ w - 1`, and the same for `x ≤ 0`. -/
def interval : InvariantPolyhedronCert where
  region := [⟨[1], 8 / 5⟩, ⟨[-1], 8 / 5⟩]
  start := [0]
  input := [0]
  mult := [[[1, 0, 0, 1], [0, 0, 1, 0, 1]], [[0, 0, 1, 1], [0, 1, 0, 0, 1]]]

theorem interval_check : interval.check comparator 1 1 = true := by decide +kernel

/-- The statement in plain terms. -/
theorem comparator_bounded {x w q : ℕ → ℝ} (hw : ∀ t, |w t| ≤ 3 / 5) (h0 : |x 0| ≤ 8 / 5)
    (hq : ∀ t, q t = 1 ∧ 0 ≤ x t ∨ q t = -1 ∧ x t ≤ 0)
    (hx : ∀ t, x (t + 1) = x t + w t - q t) (t : ℕ) : |x t| ≤ 8 / 5 := by
  have hdot (a : ℚ) (y : ℝ) : realOfList 1 [a] ⬝ᵥ (fun _ => y) = a * y := by
    simp [dotProduct, realOfList, ofList_apply]
  have hmem (y : ℝ) (b : ℚ) :
      (fun _ => y) ∈ polyhedron 1 [⟨[1], b⟩, ⟨[-1], b⟩] ↔ |y| ≤ b := by
    simp [polyhedron, hdot, abs_le, neg_le, and_comm]
  have hnext (m : AffineMode) (hm : m ∈ comparator.modes) (y v : ℝ) :
      m.next 1 1 (fun _ => y) (fun _ => v) = fun _ => y + v + ((m.c.getD 0 0 : ℚ) : ℝ) := by
    simp only [comparator, List.mem_cons, List.not_mem_nil, or_false] at hm
    funext i
    rcases hm with rfl | rfl <;>
      simp [AffineMode.next, Matrix.mulVec, dotProduct, realOfRows, realOfList, ofLists_apply,
        ofList_apply]
  have key := InvariantPolyhedronCert.mem_of_check interval_check (x := fun t _ => x t)
    ((hmem _ _).2 (by simpa using h0)) (fun t => ?_) t
  · simpa using (hmem _ _).1 key
  · have hw' := (hmem (w t) (3 / 5)).2 (by simpa using hw t)
    rcases hq t with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hm : ⟨[[1]], [[1]], [-1], [⟨[-1], 0⟩]⟩ ∈ comparator.modes := List.mem_cons_self ..
      exact ⟨_, hm, by simpa [polyhedron, hdot] using h', _, hw', by
        rw [hnext _ hm]; simp [hx, h, sub_eq_add_neg]⟩
    · have hm : ⟨[[1]], [[1]], [1], [⟨[1], 0⟩]⟩ ∈ comparator.modes :=
        List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact ⟨_, hm, by simpa [polyhedron, hdot] using h', _, hw', by
        rw [hnext _ hm]; simp [hx, h]⟩

/-- The certificate is about something: the region has a point, and there is an input. -/
example : (polyhedron 1 interval.region).Nonempty ∧ (polyhedron 1 comparator.input).Nonempty :=
  ⟨⟨_, InvariantPolyhedronCert.start_mem interval_check⟩,
    ⟨_, InvariantPolyhedronCert.input_mem interval_check⟩⟩

/-- A smaller interval is rejected: from `0` the state can reach `8/5`. -/
example : ({ interval with region := [⟨[1], 3 / 2⟩, ⟨[-1], 3 / 2⟩] } :
    InvariantPolyhedronCert).check comparator 1 1 = false := by decide +kernel

/-- Rejected: a negative multiplier, although the combination is the right inequality with a small
enough bound. -/
example : ({ interval with mult := [[[0, 0, -1, 1], [0, 0, 1, 0, 1]], interval.mult.getD 1 []] } :
    InvariantPolyhedronCert).check comparator 1 1 = false := by decide +kernel

/-- Rejected: a start outside the region, an input that is not allowed, and multipliers for one
mode only. -/
example : ({ interval with start := [2] } : InvariantPolyhedronCert).check comparator 1 1 = false ∧
    ({ interval with input := [1] } : InvariantPolyhedronCert).check comparator 1 1 = false ∧
    ({ interval with mult := interval.mult.take 1 } : InvariantPolyhedronCert).check comparator 1 1
      = false := by
  decide +kernel

/-- Rejected: a start and an input of the wrong length. -/
example : ({ interval with start := [0, 7] } : InvariantPolyhedronCert).check comparator 1 1
      = false ∧
    ({ interval with input := [] } : InvariantPolyhedronCert).check comparator 1 1 = false := by
  decide +kernel

/-- Rejected: a system without modes, and one with a row that is too long in the first matrix. Only
the shape is wrong there: the multipliers fit, because the arithmetic ignores the extra entry. -/
example : ({ interval with mult := [] } : InvariantPolyhedronCert).check ⟨[], comparator.input⟩ 1 1
      = false ∧
    interval.check { comparator with
      modes := ⟨[[1, 0]], [[1]], [-1], [⟨[-1], 0⟩]⟩ :: comparator.modes.drop 1 } 1 1 = false := by
  decide +kernel

end CslibFrontierTests.InvariantEllipsoidCertificate

/-! ### A region from which clamps to rails recover

An unstable quantity `p' = p / 2 + v` is held by an amplifier `v' = -20 p - 10 v` whose output `v`
is clamped to `± 1` behind a resistance. The closed loop is stable, but it does not recover from
every start: with the clamp of `law` it can rest at `v = 10 / 7`. It does recover from `|p| ≤ 2`,
`|v| ≤ 1`, although the clamp acts on the way.
-/

namespace CslibFrontierTests.ClippedFeedbackRegion

open Matrix Set Filter Topology Cslib.ForMathlib Cslib.ForMathlib.ClippedFeedback
open Cslib.LinearAlgebra Mathlib.Tactic.Matrix

/-- The loop, with the clamp current as input and minus the clamp voltage as output. -/
def loop : RatLTI 2 1 1 := ⟨[[1/2, 1], [-20, -10]], [[0], [-1]], [[0, -1]], [[0]]⟩

def cert : ClipRegionCert where
  P := [[109/500, 7/1000], [7/1000, 1/125]]
  H := [[231/500, 251/250]]
  energy := [1/5000]
  sector := [79/5000]
  storage := ⟨[[1], [7/218, 1]], [109/500, 339/43600]⟩
  rails := [⟨[[1], [1288/1139, 1]], [1139/125000, 1229/284750]⟩]
  rate := ⟨[[1], [17/124, 1], [9251/155000, -1974859/44898750, 1]],
    [31/500, 35919/248000, 241264073/1122468750000]⟩

theorem cert_check : cert.check loop [1/100] [1] = true := by decide +kernel

/-- Rails twice as close: the same region reaches too far. -/
example : cert.check loop [1/100] [1/2] = false := by decide +kernel

/-- A stiffer clamp than declared to the certificate. -/
example : cert.check loop [0] [1] = false := by decide +kernel

/-- A missing witness for the rails. -/
example : { cert with rails := [] }.check loop [1/100] [1] = false := by decide +kernel

/-- A negative factor of the energy. -/
example : { cert with energy := [-1/5000] }.check loop [1/100] [1] = false := by decide +kernel

/-- A clamp to `± 1` behind a resistance of `1 / 100`. -/
noncomputable def law (v : ℝ) : ℝ := 100 * (max (v - 1) 0 + min (v + 1) 0)

theorem isRailLaw_law : IsRailLaw (1 / 100) (-1) 1 law where
  continuous := by unfold law; fun_prop
  eq_zero v hv := by simp [law, max_eq_right (sub_nonpos.2 hv.2), min_eq_right (by linarith [hv.1] :
    (0 : ℝ) ≤ v + 1)]
  nonneg v hv := by
    rw [law, max_eq_left (by linarith), min_eq_right (by linarith)]
    linarith
  mul_le v hv := by
    rw [law, max_eq_left (by linarith), min_eq_right (by linarith)]
    linarith
  nonpos v hv := by
    rw [law, max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith
  le_mul v hv := by
    rw [law, max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith

theorem locallyLipschitz_law : LocallyLipschitz law :=
  ((contDiff_const_smul (𝕜 := ℝ) (100 : ℝ)).locallyLipschitz (𝕂 := ℝ)).comp
    ((((contDiff_id.sub contDiff_const).locallyLipschitz (𝕂 := ℝ)).max (.const 0)).add
      (((contDiff_id.add contDiff_const).locallyLipschitz (𝕂 := ℝ)).min (.const 0)))

/-- The field of the loop with the clamp. -/
noncomputable abbrev loopField : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  field loop.toSystem.A loop.toSystem.B loop.toSystem.C (fun _ => law) 0 0

theorem loopField_zero : loopField 0 = 0 := by
  simp [loopField, field, law, funext_iff, mulVec, dotProduct]

/-- **Recovery from a stated range**: from every start with `|p| ≤ 2` and `|v| ≤ 1` there is a
solution, and every solution from there converges to the rest point. -/
theorem recovers {a : Fin 2 → ℝ} (h₀ : |a 0| ≤ 2) (h₁ : |a 1| ≤ 1) :
    (∃ x : ℝ → Fin 2 → ℝ, x 0 = a ∧ ∀ t ≥ 0, HasDerivWithinAt x (loopField (x t)) (Ici 0) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, x 0 = a →
        (∀ t ≥ 0, HasDerivWithinAt x (loopField (x t)) (Ici 0) t) → Tendsto x atTop (𝓝 0) := by
  obtain ⟨δ, h⟩ := ClipRegionCert.exists_isRegionStorage_of_check cert_check
  have hd (k : Fin 1) : (-1 : ℝ) + (([1].getD k 0 : ℚ) : ℝ) ≤
      (0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k ∧
      (0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k + (([1].getD k 0 : ℚ) : ℝ) ≤ 1 := by
    fin_cases k
    simp
  have hg (k : Fin 1) : IsRailLaw (([1/100].getD k 0 : ℚ) : ℝ) (-1) 1 law := by
    fin_cases k
    simpa using isRailLaw_law
  have hstart : regionStorage loop.toSystem.C ((ofLists 2 2 cert.P).map (↑))
      (fun k => ((cert.energy.getD k 0 : ℚ) : ℝ)) (fun _ => law) 0 0 a ≤ 1 := by
    have hz (k : Fin 1) : ∫ σ in (0 : ℝ)..-(loop.toSystem.C *ᵥ (a - 0)) k,
        law ((0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k + σ) = 0 := by
      refine isRailLaw_law.integral_eq_zero (by simp) ?_
      fin_cases k
      simpa [loop, RatLTI.toSystem, mulVec, dotProduct, ofLists_apply, ofList_apply,
        ← abs_le] using h₁
    simp only [regionStorage, hz]
    have := abs_le.1 h₀
    have := abs_le.1 h₁
    simp [cert, mulVec, dotProduct, Fin.sum_univ_two, ofLists_apply, ofList_apply]
    nlinarith [sq_nonneg (a 0 - 2 * a 1), sq_nonneg (a 0 + 2 * a 1)]
  refine ⟨h.exists_solution hg (fun _ => locallyLipschitz_law) hd loopField_zero hstart, ?_⟩
  rintro x rfl hx
  exact h.tendsto hg hd loopField_zero hx hstart

/-- **Not from every start**: the loop can also rest with its output beyond the rail. -/
theorem loopField_stuck : loopField ![-20 / 7, 10 / 7] = 0 := by
  have h : law (10 / 7) = 300 / 7 := by norm_num [law]
  funext i
  fin_cases i <;>
    norm_num [loopField, field, loop, RatLTI.toSystem, mulVec, dotProduct, Fin.sum_univ_two,
      ofLists_apply, ofList_apply, h]

end CslibFrontierTests.ClippedFeedbackRegion
