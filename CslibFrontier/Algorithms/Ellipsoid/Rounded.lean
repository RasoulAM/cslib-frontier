/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order

/-!
# The ellipsoid method with rounding

The central-cut ellipsoid method (`Cslib.Algorithms.Ellipsoid`) computes square roots exactly, and
the sizes of the numbers it produces grow exponentially. To run it on rational inputs one rounds
every new center and shape to a fixed precision, and enlarges each new ellipsoid slightly so that
it still contains the half it should. This module proves that this works, following
[Korte and Vygen][KorteVygen2008], Section 4.4.

In dimension `n ≥ 2`, a step cuts the ellipsoid `E(A, c)` through its center with normal `a ≠ 0`.
It replaces `A` and `c` by any symmetric `B` and any `x` that are entrywise within `δ` of

`A* = (2n² + 3) / (2n²) · (A - 2 / (n + 1) · b bᵀ)` and `x* = c - b / (n + 1)`,

where `b = A a / √(aᵀ A a)` (`IsRoundedCut`). Steps are chained from the ball of radius `R` about
the first center (`IsRoundedRun`). If `δ` is small enough relative to `R`, `n` and the number `N`
of steps, then every shape is positive definite with eigenvalues between `R² / 4ᵏ` and `R² 2ᵏ`,
every new ellipsoid contains the half of the previous one that the cut keeps, and each step
shrinks the volume by at least the factor `exp (-1 / (5n))`. So if a set inside the first ball
contains a ball of radius `r` and no cut separates any of its points, then the method runs for at
most `5 n² ln (R / r)` steps.

## Main definitions

* `Cslib.Algorithms.Ellipsoid.enlargedCutShape`: the shape `A*` before rounding.
* `Cslib.Algorithms.Ellipsoid.IsRoundedCut`, `Cslib.Algorithms.Ellipsoid.IsRoundedRun`: one rounded
  step, and a sequence of them.

## Main results

All for a run of `N` steps in dimension `n ≥ 2` with `108 n³ δ ≤ R² / 4ᴺ`, and `k ≤ N`. The
containment results also need `108 n³ δ ≤ 1`.

* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.posDef`,
  `Cslib.Algorithms.Ellipsoid.IsRoundedRun.le_dotProduct_mulVec`,
  `Cslib.Algorithms.Ellipsoid.IsRoundedRun.dotProduct_mulVec_le`: the `k`-th shape is positive
  definite with eigenvalues between `R² / 4ᵏ` and `R² 2ᵏ` (Lemma 4.13).
* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.abs_shape_le`,
  `Cslib.Algorithms.Ellipsoid.IsRoundedRun.abs_center_sub_le`: the entries of the shapes and
  centers stay bounded (Lemma 4.13). These bound magnitudes only: bounds on bit sizes also need
  the rounding to give short numbers, which `IsRoundedCut` does not require.
* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.inter_halfspace_subset`: each new ellipsoid contains the
  half of the previous one that the cut keeps (Lemma 4.14).
* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.volume_succ_le`: each step shrinks the volume by at least
  the factor `exp (-1 / (5n))` (Lemma 4.15).
* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.subset_ellipsoid`,
  `Cslib.Algorithms.Ellipsoid.IsRoundedRun.volume_le`: by induction, a set inside the first ball
  that no cut separates lies in every ellipsoid, and the `k`-th ellipsoid has at most
  `exp (-k / (5n))` times the volume of the first (as in the proof of Theorem 4.18).
* `Cslib.Algorithms.Ellipsoid.IsRoundedRun.exists_lt_of_ball_subset`: if such a set contains a
  ball of radius `r`, the cuts cannot all keep the whole set for more than `5 n² ln (R / r)` steps
  (the counting step in the proof of Theorem 4.18). There is no test that stops the run.

## Differences from the source

* **Rounding.** The source computes the new center and shape "up to `p` decimal places", and its
  analysis uses an entrywise error of `2⁻ᵖ`. Here they may be anything within `δ` entrywise, with
  the new shape symmetric, so `δ = 2⁻ᵖ` covers the source.
* **Precision.** The source takes `p = ⌈6N + log₂ (9n³)⌉`. The hypothesis here,
  `108 n³ δ ≤ min (R² / 4ᴺ) 1`, holds for `δ = 2⁻ᵖ` whenever `p ≥ 2N + log₂ (108 n³)` and `R ≥ 1`.
  So the source's choice implies it whenever `N ≥ 1` and `R ≥ 1` (the source assumes `R ≥ 2`). Only
  the containment results need the part `108 n³ δ ≤ 1`.
* **Containment.** Lemma 4.14 of the source shows that the new ellipsoid contains the points of the
  half that also lie in the first ellipsoid. Here the new ellipsoid contains the whole half
  (`IsRoundedRun.inter_halfspace_subset`). The
  proof is different: the rounded shape is compared with `A*` through quadratic forms, and the
  rounded center with `x*` by the triangle inequality in the norm of `A*⁻¹`.
* **Lemma 4.13.** The source bounds `‖x_k‖` by `‖x_0‖ + R 2ᵏ`. Here `|x_k i - x_0 i|` is bounded by
  `k (δ + R 2ᵏ)`, which is cruder but still has a logarithm
  polynomial in `k`. The bounds on the shapes are as
  in the source. One estimate in the source's proof, `‖b_k‖ ≤ R 2ᵏ⁻¹`, fails for `k ≤ 1`, since
  only `‖b_k‖ ≤ R 2ᵏᐟ²` follows. The lemma is not affected.
* **Lemma 4.15.** The source quotes `((n - 1) / (n + 1))ⁿ < e⁻²` without proof. It does not follow
  from `1 + x ≤ eˣ` alone, and is proved here from the series of `log ((1 + x) / (1 - x))`. The
  ratio of volumes is bounded by `exp (-1 / (5n))` with `≤` instead of `<`.
* **Volume.** The source compares volumes through `det B ≤ ‖B‖ⁿ`. Here the rounded ellipsoid lies
  in `E((1 + η) A*, x)` for a small `η`, and volumes are compared through that containment.
* **Sign of the cut.** The source keeps the half `aᵀ z ≥ aᵀ c`. Here the kept half is
  `aᵀ z ≤ aᵀ c`, as in `Matrix.ellipsoid_inter_halfspace_subset`.

## References

* [B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2008],
  4th ed., Section 4.4, Lemmas 4.13–4.15, and Section 4.5, proof of Theorem 4.18
* [GrotschelLovaszSchrijver1988], Section 3.2
-/

public section

namespace Cslib.Algorithms.Ellipsoid

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Quadratic forms -/

section Forms

/-- If `t · vᵀ P v ≤ vᵀ Q v` for all `v`, then `wᵀ Q⁻¹ w ≤ t⁻¹ · wᵀ P⁻¹ w` for all `w`: the
antitonicity of the inverse, `Cslib.ForMathlib.Matrix.inv_le_inv_of_le`, for quadratic forms. -/
private lemma inv_quad_le {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ}
    (ht : 0 < t) (h : ∀ v, t * (v ⬝ᵥ (P *ᵥ v)) ≤ v ⬝ᵥ (Q *ᵥ v)) (w : ι → ℝ) :
    w ⬝ᵥ (Q⁻¹ *ᵥ w) ≤ t⁻¹ * (w ⬝ᵥ (P⁻¹ *ᵥ w)) := by
  open scoped MatrixOrder in
  have hle : t • P ≤ Q := by
    refine Matrix.le_iff.2 (PosSemidef.of_dotProduct_mulVec_nonneg
      (hQ.isHermitian.sub (hP.smul ht).isHermitian) fun v => ?_)
    simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul] using h v
  have hinv := (Matrix.le_iff.1 (Cslib.ForMathlib.Matrix.inv_le_inv_of_le (hP.smul ht) hle))
    |>.dotProduct_mulVec_nonneg w
  have hPi : P⁻¹ * P = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det P).mp hP.isUnit)
  rw [inv_eq_left_inv (B := t⁻¹ • P⁻¹)
    (by rw [smul_mul_smul, hPi, inv_mul_cancel₀ ht.ne', one_smul])] at hinv
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul] using hinv

omit [DecidableEq ι] in
/-- The triangle inequality for the norm `√(vᵀ Q v)` of a positive definite `Q`. -/
private lemma sqrt_quad_add_le {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (u d : ι → ℝ) :
    √((u + d) ⬝ᵥ (Q *ᵥ (u + d))) ≤ √(u ⬝ᵥ (Q *ᵥ u)) + √(d ⬝ᵥ (Q *ᵥ d)) := by
  have hu : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg u
  have hd : 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg d
  have hcs := hQ.star_dotProduct_mulVec_mul_le u d
  simp only [star_trivial] at hcs
  have hsym : d ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ d) := hQ.isHermitian.isSymm.dotProduct_mulVec_comm
  have hcross : u ⬝ᵥ (Q *ᵥ d) ≤ √(u ⬝ᵥ (Q *ᵥ u)) * √(d ⬝ᵥ (Q *ᵥ d)) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : (u + d) ⬝ᵥ (Q *ᵥ (u + d)) =
      u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (Q *ᵥ d)) + d ⬝ᵥ (Q *ᵥ d) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]
    ring
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hd]
  linarith

end Forms

/-! ### The enlarged cut -/

omit [DecidableEq ι] in
/-- The shape `A* = (2n² + 3) / (2n²) · (A - 2 / (n + 1) · b bᵀ)` after a central cut of `E(A, c)`
with normal `a`, enlarged so that rounding it keeps the containment [KorteVygen2008, Section 4.4].
Here `n = card ι` and `b = Matrix.centralCutDir A a`. It is `κ` times `Matrix.centralCutShape A a`
with `κ = (2n² + 3)(n² - 1) / (2n⁴) > 1`. -/
@[expose] noncomputable def enlargedCutShape (A : Matrix ι ι ℝ) (a : ι → ℝ) : Matrix ι ι ℝ :=
  ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) / (2 * (Fintype.card ι : ℝ) ^ 2)) •
    (A - (2 / ((Fintype.card ι : ℝ) + 1)) • vecMulVec (centralCutDir A a) (centralCutDir A a))

section Enlarged

variable {A : Matrix ι ι ℝ} {a : ι → ℝ}

omit [DecidableEq ι] in
private lemma enlargedCutShape_eq (hn : 2 ≤ Fintype.card ι) :
    enlargedCutShape A a = ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) * ((Fintype.card ι : ℝ) ^ 2 - 1) /
      (2 * (Fintype.card ι : ℝ) ^ 4)) • centralCutShape A a := by
  have hn1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 hn
  have hnn : (Fintype.card ι : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [centralCutShape_of_two_le_card A a hn, smul_smul, enlargedCutShape]
  congr 1
  field_simp

omit [DecidableEq ι] in
private lemma kappa_pos (hn : 2 ≤ Fintype.card ι) :
    0 < (2 * (Fintype.card ι : ℝ) ^ 2 + 3) * ((Fintype.card ι : ℝ) ^ 2 - 1) /
      (2 * (Fintype.card ι : ℝ) ^ 4) := by
  have hn1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 hn
  have : 0 < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
  positivity

omit [DecidableEq ι] in
private lemma posDef_enlargedCutShape (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (ha : a ≠ 0) :
    (enlargedCutShape A a).PosDef := by
  rw [enlargedCutShape_eq hn]
  exact (hA.centralCutShape ha).smul (kappa_pos hn)

private lemma inv_enlargedCutShape (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (ha : a ≠ 0) :
    (enlargedCutShape A a)⁻¹ = ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) *
      ((Fintype.card ι : ℝ) ^ 2 - 1) / (2 * (Fintype.card ι : ℝ) ^ 4))⁻¹ •
        (centralCutShape A a)⁻¹ := by
  rw [enlargedCutShape_eq hn]
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA.centralCutShape ha).isUnit),
    mul_inv_cancel₀ (kappa_pos hn).ne', one_smul]

omit [DecidableEq ι] in
private lemma quad_enlargedCutShape_le (v : ι → ℝ) :
    v ⬝ᵥ (enlargedCutShape A a *ᵥ v) ≤
      (2 * (Fintype.card ι : ℝ) ^ 2 + 3) / (2 * (Fintype.card ι : ℝ) ^ 2) * (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [enlargedCutShape, smul_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have hsq : 0 ≤ centralCutDir A a ⬝ᵥ v * (v ⬝ᵥ centralCutDir A a) := by
    rw [dotProduct_comm]
    exact mul_self_nonneg _
  have h2 : 0 ≤ 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
  have hc : 0 ≤ (2 * (Fintype.card ι : ℝ) ^ 2 + 3) / (2 * (Fintype.card ι : ℝ) ^ 2) := by
    positivity
  nlinarith [mul_nonneg h2 hsq, mul_nonneg hc (mul_nonneg h2 hsq)]

/-- `(wᵀ a)² ≤ (wᵀ A⁻¹ w)(aᵀ A a)`. -/
private lemma sq_dotProduct_le (hA : A.PosDef) (w : ι → ℝ) :
    (w ⬝ᵥ a) ^ 2 ≤ (w ⬝ᵥ (A⁻¹ *ᵥ w)) * (a ⬝ᵥ (A *ᵥ a)) := by
  have hcs := hA.inv.star_dotProduct_mulVec_mul_le w (A *ᵥ a)
  have hAa : A⁻¹ *ᵥ (A *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  simpa only [star_trivial, hAa, sq, dotProduct_comm (A *ᵥ a) a] using hcs

/-- `A*⁻¹ ≤ 3 A⁻¹` as quadratic forms ((4.3) of [KorteVygen2008]). -/
private lemma quad_inv_enlargedCutShape_le (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (ha : a ≠ 0)
    (w : ι → ℝ) :
    w ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ w) ≤ 3 * (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hq : 0 ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg w
  have hcs := sq_dotProduct_le hA w (a := a)
  have hn1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 hn
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set q := w ⬝ᵥ (A⁻¹ *ᵥ w)
  set s := a ⬝ᵥ (A *ᵥ a)
  have hterm : 2 * (n + 1) / (n ^ 2 * s) * (w ⬝ᵥ a) ^ 2 ≤ 2 * (n + 1) / n ^ 2 * q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 2 * (n + 1) / n ^ 2 * q * (n ^ 2 * s) = 2 * (n + 1) * (q * s) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  rw [inv_enlargedCutShape hn hA ha, inv_centralCutShape hA ha]
  simp only [smul_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
    dotProduct_add, smul_eq_mul, ← hn_def]
  rw [dotProduct_comm a w, ← sq]
  have hk : 0 < ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4))⁻¹ := inv_pos.2 (kappa_pos hn)
  calc ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4))⁻¹ *
        ((n ^ 2 - 1) / n ^ 2 * q + 2 * (n + 1) / (n ^ 2 * s) * (w ⬝ᵥ a) ^ 2)
      ≤ ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4))⁻¹ *
        ((n ^ 2 - 1) / n ^ 2 * q + 2 * (n + 1) / n ^ 2 * q) := by gcongr
    _ = 2 * n ^ 2 * (n + 1) / ((2 * n ^ 2 + 3) * (n - 1)) * q := by
        have : n - 1 ≠ 0 := by linarith
        have : n ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp
        ring
    _ ≤ 3 * q := by
        gcongr
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hn2) (sub_nonneg.2 hn2)]

/-- A point of the kept half lies in `E(A*, x*)` scaled by `κ⁻¹ = 2n⁴ / ((2n² + 3)(n² - 1))`. -/
private lemma quad_inv_enlargedCutShape_le_of_mem (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef)
    (ha : a ≠ 0) {c y : ι → ℝ} (hy : y ∈ ellipsoid A c) (hya : a ⬝ᵥ y ≤ a ⬝ᵥ c) :
    (y - centralCutCenter A c a) ⬝ᵥ
        ((enlargedCutShape A a)⁻¹ *ᵥ (y - centralCutCenter A c a)) ≤
      ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) * ((Fintype.card ι : ℝ) ^ 2 - 1) /
        (2 * (Fintype.card ι : ℝ) ^ 4))⁻¹ := by
  have hmem := ellipsoid_inter_halfspace_subset hA ha c ⟨hy, hya⟩
  rw [mem_ellipsoid] at hmem
  rw [inv_enlargedCutShape hn hA ha, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_of_le_one_right (inv_pos.2 (kappa_pos hn)).le hmem

/-- The coefficient identity behind `det_enlargedCutShape`. -/
private lemma det_coeff {k : ℕ} (hk : 2 ≤ k) :
    ((2 * (k : ℝ) ^ 2 + 3) * ((k : ℝ) ^ 2 - 1) / (2 * (k : ℝ) ^ 4)) ^ k *
        (((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) =
      ((2 * (k : ℝ) ^ 2 + 3) / (2 * (k : ℝ) ^ 2)) ^ k * (((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj1 : (1 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.one_lt_cast.2 hk
  set n : ℝ := ((j + 1 : ℕ) : ℝ) with hn_def
  have hnn : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hn0 : n ≠ 0 := by linarith
  simp only [Nat.add_sub_cancel]
  rw [pow_succ ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) j]
  have hpow : ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) ^ j * (n ^ 2 / (n ^ 2 - 1)) ^ j =
      ((2 * n ^ 2 + 3) / (2 * n ^ 2)) ^ j := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) ^ j *
          ((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) *
        ((n ^ 2 / (n ^ 2 - 1)) ^ j * (n / (n + 1)) ^ 2)
      = (((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) ^ j * (n ^ 2 / (n ^ 2 - 1)) ^ j) *
        (((2 * n ^ 2 + 3) * (n ^ 2 - 1) / (2 * n ^ 4)) * (n / (n + 1)) ^ 2) := by
        ring
    _ = _ := by
        rw [hpow, pow_succ ((2 * n ^ 2 + 3) / (2 * n ^ 2)) j, mul_assoc]
        congr 1
        have : n + 1 ≠ 0 := by linarith
        have : n - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- `det A* = ((2n² + 3) / (2n²))ⁿ · (n - 1) / (n + 1) · det A`. -/
private lemma det_enlargedCutShape (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (ha : a ≠ 0) :
    (enlargedCutShape A a).det = ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) /
      (2 * (Fintype.card ι : ℝ) ^ 2)) ^ Fintype.card ι *
        (((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) + 1)) * A.det := by
  rw [enlargedCutShape_eq hn, det_smul, det_centralCutShape hA ha hn, ← det_coeff hn]
  ring

/-- `x < log ((1 + x) / (1 - x)) / 2` for `0 < x < 1`, from the series of the logarithm. -/
private lemma two_mul_lt_log (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x < Real.log (1 + x) - Real.log (1 - x) := by
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩)
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  nlinarith [pow_pos hx0 3]

/-- The determinant ratio of the enlarged cut: `((2n² + 3) / (2n²))ⁿ (n - 1) / (n + 1) <
exp (-1 / (2n))`. -/
private lemma enlarged_ratio_lt {k : ℕ} (hk : 2 ≤ k) :
    ((2 * (k : ℝ) ^ 2 + 3) / (2 * (k : ℝ) ^ 2)) ^ k * (((k : ℝ) - 1) / ((k : ℝ) + 1)) <
      Real.exp (-1 / (2 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) < k := Nat.one_lt_cast.2 hk
  set n : ℝ := (k : ℝ) with hn_def
  have hn0 : 0 < n := by linarith
  have h1 : ((2 * n ^ 2 + 3) / (2 * n ^ 2)) ^ k ≤ Real.exp (3 / (2 * n)) := by
    have : (2 * n ^ 2 + 3) / (2 * n ^ 2) ≤ Real.exp (3 / (2 * n ^ 2)) := by
      rw [show (2 * n ^ 2 + 3) / (2 * n ^ 2) = 3 / (2 * n ^ 2) + 1 by field_simp; ring]
      exact Real.add_one_le_exp _
    calc ((2 * n ^ 2 + 3) / (2 * n ^ 2)) ^ k ≤ Real.exp (3 / (2 * n ^ 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) this _
      _ = Real.exp (3 / (2 * n)) := by
          rw [← Real.exp_natCast_mul, ← hn_def]
          congr 1
          field_simp
  have h2 : (n - 1) / (n + 1) < Real.exp (-2 / n) := by
    have hl := two_mul_lt_log (1 / n) (by positivity) (by rw [div_lt_one hn0]; exact hk1)
    have hpos : 0 < 1 - 1 / n := by rw [sub_pos, div_lt_one hn0]; exact hk1
    have heq : (n - 1) / (n + 1) = Real.exp (-(Real.log (1 + 1 / n) - Real.log (1 - 1 / n))) := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log (by positivity)]
      field_simp
    rw [heq, Real.exp_lt_exp]
    have : -2 / n = -(2 * (1 / n)) := by ring
    linarith
  calc ((2 * n ^ 2 + 3) / (2 * n ^ 2)) ^ k * ((n - 1) / (n + 1))
      < Real.exp (3 / (2 * n)) * Real.exp (-2 / n) :=
        mul_lt_mul' h1 h2 (div_pos (by linarith) (by linarith)).le (Real.exp_pos _)
    _ = Real.exp (-1 / (2 * n)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

end Enlarged

/-! ### One rounded step -/

omit [DecidableEq ι] in
/-- One step of the rounded central-cut method [KorteVygen2008, Section 4.4]. The new shape `B` and
center `x` are entrywise within `δ` of `enlargedCutShape A a` and `Matrix.centralCutCenter A c a`,
for a central cut of `E(A, c)` with normal `a ≠ 0`, and `B` is symmetric. -/
structure IsRoundedCut (δ : ℝ) (A : Matrix ι ι ℝ) (c a : ι → ℝ) (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    Prop where
  ne_zero : a ≠ 0
  isSymm : B.IsSymm
  abs_shape_sub_le : ∀ i j, |B i j - enlargedCutShape A a i j| ≤ δ
  abs_center_sub_le : ∀ i, |x i - centralCutCenter A c a i| ≤ δ

section Step

variable {δ m M : ℝ} {A B : Matrix ι ι ℝ} {c a x : ι → ℝ}

omit [DecidableEq ι] in
/-- `A* ≥ m / 3` as quadratic forms, if `A ≥ m`. -/
private lemma le_quad_enlargedCutShape (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (ha : a ≠ 0)
    (hm0 : 0 < m) (hm : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (v : ι → ℝ) :
    m / 3 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (enlargedCutShape A a *ᵥ v) := by
  classical
  have hAinv (w : ι → ℝ) : w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ m⁻¹ * (w ⬝ᵥ w) := by
    simpa using inv_quad_le PosDef.one hA hm0 (fun v => by simpa using hm v) w
  have hE := posDef_enlargedCutShape hn hA ha
  have h3 (w : ι → ℝ) : m / 3 * (w ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ w)) ≤
      w ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ w) := by
    rw [one_mulVec]
    calc m / 3 * (w ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ w))
        ≤ m / 3 * (3 * (m⁻¹ * (w ⬝ᵥ w))) := by
          gcongr
          exact (quad_inv_enlargedCutShape_le hn hA ha w).trans (by linarith [hAinv w])
      _ = w ⬝ᵥ w := by field_simp
  have := inv_quad_le hE.inv PosDef.one (by positivity) h3 v
  rw [inv_one, one_mulVec,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hE.isUnit)] at this
  exact (le_inv_mul_iff₀ (by positivity)).mp this

omit [DecidableEq ι] in
/-- The rounded shape is within the factor `1 ± η` of `A*` as quadratic forms, with
`η = 3 n δ / m`. -/
private lemma rounded_quad_bounds (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (hm0 : 0 < m)
    (hm : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (h : IsRoundedCut δ A c a B x) (v : ι → ℝ) :
    |v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (enlargedCutShape A a *ᵥ v)| ≤
      3 * Fintype.card ι * δ / m * (v ⬝ᵥ (enlargedCutShape A a *ᵥ v)) := by
  classical
  have hΔ := abs_quad_le_of_abs_entry (E := B - enlargedCutShape A a)
    (fun i j => by simpa using h.abs_shape_sub_le i j) v
  rw [sub_mulVec, dotProduct_sub] at hΔ
  refine hΔ.trans ?_
  have hlow := le_quad_enlargedCutShape hn hA h.ne_zero hm0 hm v
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [dotProduct]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h.abs_shape_sub_le i₀ i₀)
  calc (Fintype.card ι : ℝ) * δ * (v ⬝ᵥ v) = 3 * Fintype.card ι * δ / m * (m / 3 * (v ⬝ᵥ v)) := by
        field_simp
    _ ≤ _ := by gcongr

omit [DecidableEq ι] in
/-- `η = 3 n δ / m ≤ 1 / (36 n²)`. -/
private lemma eta_le (hm0 : 0 < m) (hδm : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ m)
    (hn : 2 ≤ Fintype.card ι) :
    3 * Fintype.card ι * δ / m ≤ 1 / (36 * (Fintype.card ι : ℝ) ^ 2) := by
  have : (0 : ℝ) < Fintype.card ι := by positivity
  rw [div_le_div_iff₀ hm0 (by positivity)]
  nlinarith

omit [DecidableEq ι] in
/-- `η = 3 n δ / m ≤ 1 / 4`. -/
private lemma eta_le_quarter (hm0 : 0 < m) (hδm : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ m)
    (hn : 2 ≤ Fintype.card ι) : 3 * Fintype.card ι * δ / m ≤ 1 / 4 := by
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  exact (eta_le hm0 hδm hn).trans
    ((div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)).2 (by nlinarith))

omit [DecidableEq ι] in
/-- `0 ≤ η` for a rounded step. -/
private lemma eta_nonneg (hm0 : 0 < m) (hn : 2 ≤ Fintype.card ι) (h : IsRoundedCut δ A c a B x) :
    0 ≤ 3 * Fintype.card ι * δ / m := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact div_nonneg (mul_nonneg (by positivity)
    ((abs_nonneg _).trans (h.abs_shape_sub_le i₀ i₀))) hm0.le

omit [DecidableEq ι] in
/-- `κ⁻¹ ≤ (1 - 1 / (18 n²))²`. -/
private lemma kappa_inv_le (hn : 2 ≤ Fintype.card ι) :
    ((2 * (Fintype.card ι : ℝ) ^ 2 + 3) * ((Fintype.card ι : ℝ) ^ 2 - 1) /
      (2 * (Fintype.card ι : ℝ) ^ 4))⁻¹ ≤ (1 - 1 / (18 * (Fintype.card ι : ℝ) ^ 2)) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn4 : 4 ≤ n ^ 2 := by nlinarith
  rw [inv_div, div_le_iff₀ (by nlinarith)]
  have : (1 - 1 / (18 * n ^ 2)) ^ 2 = 1 - 1 / (9 * n ^ 2) + 1 / (324 * n ^ 4) := by
    field_simp
    ring
  rw [this]
  have h1 : 0 ≤ 1 / (324 * n ^ 4) * ((2 * n ^ 2 + 3) * (n ^ 2 - 1)) := by
    have : 0 ≤ n ^ 2 - 1 := by linarith
    positivity
  have h2 : (1 - 1 / (9 * n ^ 2)) * ((2 * n ^ 2 + 3) * (n ^ 2 - 1)) - 2 * n ^ 4 =
      (7 * n ^ 4 - 28 * n ^ 2 + 3) / (9 * n ^ 2) := by
    field_simp
    ring
  have h3 : 0 ≤ (7 * n ^ 4 - 28 * n ^ 2 + 3) / (9 * n ^ 2) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  nlinarith

variable (hn : 2 ≤ Fintype.card ι) (hA : A.PosDef) (hm0 : 0 < m)
  (hm : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
  (hδm : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ m) (h : IsRoundedCut δ A c a B x)
include hn hA hm0 hm hδm h

omit [DecidableEq ι] in
private lemma IsRoundedCut.le_quad (v : ι → ℝ) : m / 4 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  classical
  have hq := rounded_quad_bounds hn hA hm0 hm h v
  have hlow := le_quad_enlargedCutShape hn hA h.ne_zero hm0 hm v
  have hη4 := eta_le_quarter hm0 hδm hn
  have hvv : 0 ≤ v ⬝ᵥ v := by simpa using PosDef.one.posSemidef.dotProduct_mulVec_nonneg v
  have hE : 0 ≤ v ⬝ᵥ (enlargedCutShape A a *ᵥ v) :=
    (by positivity : 0 ≤ m / 3 * (v ⬝ᵥ v)).trans hlow
  have := (abs_le.1 hq).1
  nlinarith [mul_le_mul_of_nonneg_right hη4 hE]

omit [DecidableEq ι] in
private lemma IsRoundedCut.posDef : B.PosDef := by
  classical
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr h.isSymm, fun v hv => ?_⟩
  have hvv : 0 < v ⬝ᵥ v := by simpa using PosDef.one.dotProduct_mulVec_pos hv
  simpa using (by positivity : 0 < m / 4 * (v ⬝ᵥ v)).trans_le (h.le_quad hn hA hm0 hm hδm v)

omit [DecidableEq ι] in
private lemma IsRoundedCut.quad_le (hM : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v)) (v : ι → ℝ) :
    v ⬝ᵥ (B *ᵥ v) ≤ 2 * M * (v ⬝ᵥ v) := by
  classical
  have hq := rounded_quad_bounds hn hA hm0 hm h v
  have hlow := le_quad_enlargedCutShape hn hA h.ne_zero hm0 hm v
  have hup := quad_enlargedCutShape_le (A := A) (a := a) v
  have hη4 := eta_le_quarter hm0 hδm hn
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hc : (2 * (Fintype.card ι : ℝ) ^ 2 + 3) / (2 * (Fintype.card ι : ℝ) ^ 2) ≤ 11 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hvv : 0 ≤ v ⬝ᵥ v := by simpa using PosDef.one.posSemidef.dotProduct_mulVec_nonneg v
  have hA0 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
  have hE : 0 ≤ v ⬝ᵥ (enlargedCutShape A a *ᵥ v) :=
    (by positivity : 0 ≤ m / 3 * (v ⬝ᵥ v)).trans hlow
  have hMv := hM v
  have h1 := (abs_le.1 hq).2
  have hEM : v ⬝ᵥ (enlargedCutShape A a *ᵥ v) ≤ 11 / 8 * (M * (v ⬝ᵥ v)) :=
    hup.trans (mul_le_mul hc hMv hA0 (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_right hη4 hE]

/-- Rounding keeps the containment: the new ellipsoid contains the kept half of `E(A, c)`
(Lemma 4.14 of [KorteVygen2008], without intersecting with the first ellipsoid). -/
private lemma IsRoundedCut.subset (hδ1 : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ 1) :
    ellipsoid A c ∩ {y | a ⬝ᵥ y ≤ a ⬝ᵥ c} ⊆ ellipsoid B x := by
  rintro y ⟨hy, hya⟩
  have ha := h.ne_zero
  have hE := posDef_enlargedCutShape hn hA ha
  have hB := h.posDef hn hA hm0 hm hδm
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set η := 3 * n * δ / m with hη_def
  have hη := eta_le hm0 hδm hn
  have hη0 : 0 ≤ η := eta_nonneg hm0 hn h
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ 3 * n * δ := (div_nonneg_iff.1 hη0).elim (fun h => h.1) fun h => by linarith [h.2]
    nlinarith
  -- the comparison `B ≥ (1 - η) A*` and its consequence for the inverses
  have hlowB (v : ι → ℝ) : (1 - η) * (v ⬝ᵥ (enlargedCutShape A a *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v) := by
    have := (abs_le.1 (rounded_quad_bounds hn hA hm0 hm h v)).1
    linarith
  have hη1 : η < 1 := hη.trans_lt (by rw [div_lt_one (by positivity)]; nlinarith)
  have hinvB := inv_quad_le hE hB (sub_pos.2 hη1) hlowB (y - x)
  -- the rounded center is close to `x*` in the norm of `A*⁻¹`
  set xs := centralCutCenter A c a
  set d := xs - x
  have hdd : d ⬝ᵥ d ≤ n * δ ^ 2 := by
    calc d ⬝ᵥ d = ∑ i, d i ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _i : ι, δ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          have : |d i| ≤ δ := by
            simpa [d, abs_sub_comm] using h.abs_center_sub_le i
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = n * δ ^ 2 := by simp [hn_def]
  have hAinv (w : ι → ℝ) : w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ m⁻¹ * (w ⬝ᵥ w) := by
    simpa using inv_quad_le PosDef.one hA hm0 (fun v => by simpa using hm v) w
  have hdq : d ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ d) ≤ (1 / (36 * n ^ 2)) ^ 2 := by
    calc d ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ d) ≤ 3 * (m⁻¹ * (d ⬝ᵥ d)) :=
          (quad_inv_enlargedCutShape_le hn hA ha d).trans (by linarith [hAinv d])
      _ ≤ 3 * (m⁻¹ * (n * δ ^ 2)) := by gcongr
      _ = η * δ := by rw [hη_def]; field_simp
      _ ≤ 1 / (36 * n ^ 2) * (1 / (108 * n ^ 3)) :=
          mul_le_mul hη (by rw [le_div_iff₀ (by positivity)]; linarith) hδ0 (by positivity)
      _ ≤ (1 / (36 * n ^ 2)) ^ 2 := by
          rw [sq (1 / (36 * n ^ 2))]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 36 * n ^ 2)
              (by nlinarith : 36 * n ^ 2 ≤ 108 * n ^ 3)) (by positivity)
  -- the triangle inequality in the norm of `A*⁻¹`
  have huq := quad_inv_enlargedCutShape_le_of_mem hn hA ha hy hya
  have htri := sqrt_quad_add_le hE.inv (y - xs) d
  rw [show y - xs + d = y - x by simp [d]] at htri
  have hk := kappa_inv_le hn
  have hsu : √((y - xs) ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ (y - xs))) ≤ 1 - 1 / (18 * n ^ 2) :=
    (Real.sqrt_le_sqrt (huq.trans hk)).trans_eq
      (Real.sqrt_sq (by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith))
  have hsd : √(d ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ d)) ≤ 1 / (36 * n ^ 2) :=
    (Real.sqrt_le_sqrt hdq).trans_eq (Real.sqrt_sq (by positivity))
  set S := (y - x) ⬝ᵥ ((enlargedCutShape A a)⁻¹ *ᵥ (y - x))
  have hS0 : 0 ≤ S := by
    have := hE.inv.posSemidef.dotProduct_mulVec_nonneg (y - x)
    rwa [star_trivial] at this
  have hsS : √S ≤ 1 - η := by
    have : 1 / (18 * n ^ 2) = 2 * (1 / (36 * n ^ 2)) := by field_simp; ring
    linarith
  have hSle : S ≤ 1 - η := by
    have := Real.sq_sqrt hS0
    nlinarith [Real.sqrt_nonneg S]
  rw [mem_ellipsoid]
  refine hinvB.trans ?_
  rw [inv_mul_le_one₀ (sub_pos.2 hη1)]
  exact hSle

/-- The volume shrinks by the factor `exp (-1 / (5n))` (Lemma 4.15 of [KorteVygen2008]). -/
private lemma IsRoundedCut.volume_le :
    volume (ellipsoid B x) ≤
      ENNReal.ofReal (Real.exp (-1 / (5 * Fintype.card ι))) * volume (ellipsoid A c) := by
  have ha := h.ne_zero
  have hE := posDef_enlargedCutShape hn hA ha
  have hB := h.posDef hn hA hm0 hm hδm
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set η := 3 * n * δ / m with hη_def
  have hη := eta_le hm0 hδm hn
  have hη0 : 0 ≤ η := eta_nonneg hm0 hn h
  have hE' : (((1 + η) : ℝ) • enlargedCutShape A a).PosDef := hE.smul (by positivity)
  -- `E(B, x) ⊆ E((1 + η) A*, x)`
  have hsub : ellipsoid B x ⊆ ellipsoid ((1 + η) • enlargedCutShape A a) x := by
    intro y hy
    rw [mem_ellipsoid] at hy ⊢
    have hup (v : ι → ℝ) : 1 * (v ⬝ᵥ (B *ᵥ v)) ≤
        v ⬝ᵥ (((1 + η) • enlargedCutShape A a) *ᵥ v) := by
      have := (abs_le.1 (rounded_quad_bounds hn hA hm0 hm h v)).2
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    have := inv_quad_le hB hE' one_pos hup (y - x)
    rw [inv_one, one_mul] at this
    exact this.trans hy
  refine (measure_mono hsub).trans ?_
  rw [volume_ellipsoid hE', volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  rw [det_smul, det_enlargedCutShape hn hA ha, ← hn_def]
  have hdet := hA.det_pos
  have hρ := enlarged_ratio_lt hn
  rw [← hn_def] at hρ
  set ρ := ((2 * n ^ 2 + 3) / (2 * n ^ 2)) ^ Fintype.card ι * ((n - 1) / (n + 1))
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ (n - 1) / (n + 1) := div_nonneg (by linarith) (by linarith)
    positivity
  have hpow : (1 + η) ^ Fintype.card ι ≤ Real.exp (1 / (36 * n)) := by
    calc (1 + η) ^ Fintype.card ι ≤ Real.exp η ^ Fintype.card ι := by
          gcongr
          linarith [Real.add_one_le_exp η]
      _ = Real.exp (n * η) := by rw [← Real.exp_natCast_mul, ← hn_def]
      _ ≤ Real.exp (1 / (36 * n)) := by
          gcongr
          calc n * η ≤ n * (1 / (36 * n ^ 2)) := by gcongr
            _ = 1 / (36 * n) := by field_simp
  have hprod : (1 + η) ^ Fintype.card ι * ρ ≤ Real.exp (-1 / (5 * n)) ^ 2 := by
    calc (1 + η) ^ Fintype.card ι * ρ ≤ Real.exp (1 / (36 * n)) * Real.exp (-1 / (2 * n)) :=
          mul_le_mul hpow hρ.le hρ0 (Real.exp_pos _).le
      _ = Real.exp (1 / (36 * n) + -1 / (2 * n)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-1 / (5 * n) * 2) := by
          have hn0 : 0 < n := by linarith
          gcongr
          rw [show 1 / (36 * n) + -1 / (2 * n) = -(17 / 36) * (1 / n) by field_simp; ring,
            show -1 / (5 * n) * 2 = -(2 / 5) * (1 / n) by field_simp]
          linarith [one_div_pos.2 hn0]
      _ = Real.exp (-1 / (5 * n)) ^ 2 := by rw [Real.exp_mul]; norm_cast
  rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  gcongr
  calc √((1 + η) ^ Fintype.card ι * ρ) ≤ √(Real.exp (-1 / (5 * n)) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = Real.exp (-1 / (5 * n)) := Real.sqrt_sq (Real.exp_pos _).le

omit [DecidableEq ι] hm0 hm hδm in
/-- The center moves by at most `δ + √M` in each coordinate. -/
private lemma IsRoundedCut.abs_center_sub_le' (hM : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v))
    (i : ι) : |x i - c i| ≤ δ + √M := by
  classical
  have ha := h.ne_zero
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hM0 : 0 < M := by
    have h1 := hA.dotProduct_mulVec_pos (x := Pi.single i₀ 1) (by simp)
    have h2 := hM (Pi.single i₀ 1)
    simp only [star_trivial] at h1
    have : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ (Pi.single i₀ 1) = 1 := by simp
    rw [this] at h2
    linarith
  set s := a ⬝ᵥ (A *ᵥ a)
  have hs : 0 < s := by simpa using hA.dotProduct_mulVec_pos ha
  set b := centralCutDir A a
  -- `‖b‖² ≤ M`, from `A⁻¹ ≥ M⁻¹`
  have hMinv (w : ι → ℝ) : M⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by
    have hMI : (M • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hM0
    have := inv_quad_le hA hMI one_pos (fun v => by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, one_mul]
      exact hM v) w
    have hinv : (M • (1 : Matrix ι ι ℝ))⁻¹ = M⁻¹ • 1 :=
      inv_eq_left_inv (by rw [smul_mul_smul, one_mul, inv_mul_cancel₀ hM0.ne', one_smul])
    rw [hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, inv_one, one_mul] at this
    exact this
  have hAa : A⁻¹ *ᵥ (A *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hbb : b ⬝ᵥ b ≤ M := by
    have := hMinv (A *ᵥ a)
    rw [hAa, dotProduct_comm (A *ᵥ a) a] at this
    have hbb' : b ⬝ᵥ b = s⁻¹ * ((A *ᵥ a) ⬝ᵥ (A *ᵥ a)) := by
      simp only [b, centralCutDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt hs.le, s]
    rw [hbb', inv_mul_le_iff₀ hs]
    rw [inv_mul_le_iff₀ hM0] at this
    linarith
  have hbi : |b i| ≤ √M := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (le_trans ?_ hbb)
    simpa [dotProduct, sq] using
      Finset.single_le_sum (f := fun j => b j * b j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
    linarith
  have hcen : centralCutCenter A c a i - c i = -(((Fintype.card ι : ℝ) + 1)⁻¹ * b i) := by
    simp [centralCutCenter, b]
  calc |x i - c i| = |(x i - centralCutCenter A c a i) + (centralCutCenter A c a i - c i)| := by
        ring_nf
    _ ≤ |x i - centralCutCenter A c a i| + |centralCutCenter A c a i - c i| := abs_add_le _ _
    _ ≤ δ + √M := by
        gcongr
        · exact h.abs_center_sub_le i
        · rw [hcen, abs_neg, abs_mul, abs_inv, abs_of_pos (by linarith)]
          exact (inv_mul_le_of_le_mul₀ (by linarith) (by positivity)
            (by nlinarith [abs_nonneg (b i)])).trans hbi

end Step

/-! ### Runs -/

/-- `N` steps of the rounded central-cut method [KorteVygen2008, Section 4.4], started from the
ball of radius `R` about `x 0`. Step `k` cuts `E(A k, x k)` with normal `a k` and rounds to `δ`. -/
structure IsRoundedRun (R δ : ℝ) (N : ℕ) (A : ℕ → Matrix ι ι ℝ) (x a : ℕ → ι → ℝ) : Prop where
  shape_zero : A 0 = (R ^ 2) • (1 : Matrix ι ι ℝ)
  step : ∀ k < N, IsRoundedCut δ (A k) (x k) (a k) (A (k + 1)) (x (k + 1))

namespace IsRoundedRun

variable {R δ : ℝ} {N : ℕ} {A : ℕ → Matrix ι ι ℝ} {x a : ℕ → ι → ℝ}
  (hn : 2 ≤ Fintype.card ι) (hR : 0 < R)
  (hδR : 108 * (Fintype.card ι : ℝ) ^ 3 * δ * 4 ^ N ≤ R ^ 2)
  (h : IsRoundedRun R δ N A x a)
include hn hR hδR h

omit [DecidableEq ι] h in
private lemma step_hyp {k : ℕ} (hk : k ≤ N) :
    108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ R ^ 2 / 4 ^ k := by
  rw [le_div_iff₀ (by positivity)]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [Fintype.card_eq_zero] at hn
  by_cases hδ : δ ≤ 0
  · have : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ
    nlinarith [(by positivity : (0 : ℝ) < 4 ^ k), sq_nonneg R]
  push Not at hδ
  calc 108 * (Fintype.card ι : ℝ) ^ 3 * δ * 4 ^ k ≤ 108 * (Fintype.card ι : ℝ) ^ 3 * δ * 4 ^ N := by
        gcongr
        norm_num
    _ ≤ R ^ 2 := hδR

/-- The shapes are positive definite with eigenvalues between `R² / 4ᵏ` and `R² 2ᵏ`. -/
private lemma bounds : ∀ k ≤ N, (A k).PosDef ∧
    (∀ v, R ^ 2 / 4 ^ k * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A k *ᵥ v)) ∧
      ∀ v, v ⬝ᵥ (A k *ᵥ v) ≤ R ^ 2 * 2 ^ k * (v ⬝ᵥ v) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨h.shape_zero ▸ PosDef.sq_smul_one hR.ne', fun v => ?_, fun v => ?_⟩ <;>
      simp [h.shape_zero, smul_mulVec, dotProduct_smul]
  | succ k ih =>
    intro hk
    obtain ⟨hA, hm, hM⟩ := ih (by omega)
    have hstep := h.step k (by omega)
    have hm0 : 0 < R ^ 2 / 4 ^ k := by positivity
    have hδm := step_hyp hn hR hδR (k := k) (by omega)
    refine ⟨hstep.posDef hn hA hm0 hm hδm, fun v => ?_, fun v => ?_⟩
    · calc R ^ 2 / 4 ^ (k + 1) * (v ⬝ᵥ v) = R ^ 2 / 4 ^ k / 4 * (v ⬝ᵥ v) := by
            rw [pow_succ (4 : ℝ) k, div_div]
        _ ≤ _ := hstep.le_quad hn hA hm0 hm hδm v
    · have := hstep.quad_le hn hA hm0 hm hδm hM v
      calc v ⬝ᵥ (A (k + 1) *ᵥ v) ≤ 2 * (R ^ 2 * 2 ^ k) * (v ⬝ᵥ v) := this
        _ = R ^ 2 * 2 ^ (k + 1) * (v ⬝ᵥ v) := by ring

/-- Every shape of the run is positive definite (Lemma 4.13 of [KorteVygen2008]). -/
theorem posDef {k : ℕ} (hk : k ≤ N) : (A k).PosDef :=
  (bounds hn hR hδR h k hk).1

/-- The eigenvalues of the `k`-th shape are at least `R² / 4ᵏ` (Lemma 4.13 of [KorteVygen2008]). -/
theorem le_dotProduct_mulVec {k : ℕ} (hk : k ≤ N) (v : ι → ℝ) :
    R ^ 2 / 4 ^ k * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A k *ᵥ v) :=
  (bounds hn hR hδR h k hk).2.1 v

/-- The eigenvalues of the `k`-th shape are at most `R² 2ᵏ` (Lemma 4.13 of [KorteVygen2008]). -/
theorem dotProduct_mulVec_le {k : ℕ} (hk : k ≤ N) (v : ι → ℝ) :
    v ⬝ᵥ (A k *ᵥ v) ≤ R ^ 2 * 2 ^ k * (v ⬝ᵥ v) :=
  (bounds hn hR hδR h k hk).2.2 v

/-- The entries of the `k`-th shape are at most `R² 2ᵏ` in absolute value. -/
theorem abs_shape_le {k : ℕ} (hk : k ≤ N) (i j : ι) : |A k i j| ≤ R ^ 2 * 2 ^ k := by
  obtain ⟨hA, -, hM⟩ := bounds hn hR hδR h k hk
  have hdiag (l : ι) : A k l l ≤ R ^ 2 * 2 ^ k := by simpa using hM (Pi.single l 1)
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
  have he (p q : ι) : star (Pi.single p (1 : ℝ)) ⬝ᵥ (A k *ᵥ Pi.single q 1) = A k p q := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [he, he, he, star_trivial] at hcs
  have hMpos : 0 ≤ R ^ 2 * 2 ^ k := by positivity
  have hi0 : 0 ≤ A k i i := hA.diag_pos.le
  have hj0 : 0 ≤ A k j j := hA.diag_pos.le
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_iff.mpr ⟨hMpos, ?_⟩
  calc A k i j ^ 2 = A k i j * A k i j := sq _
    _ ≤ A k i i * A k j j := hcs
    _ ≤ (R ^ 2 * 2 ^ k) ^ 2 := by rw [sq]; exact mul_le_mul (hdiag i) (hdiag j) hj0 hMpos

/-- Each coordinate of the `k`-th center differs from that of the first by at most
`k (δ + R 2ᵏ)` (compare Lemma 4.13 of [KorteVygen2008]). -/
theorem abs_center_sub_le {k : ℕ} (hk : k ≤ N) (i : ι) : |x k i - x 0 i| ≤ k * (δ + R * 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hA, hm, hM⟩ := bounds hn hR hδR h k (by omega)
    have hstep := (h.step k (by omega)).abs_center_sub_le' hn hA hM i
    have hk' := ih (by omega)
    have hδ : 0 ≤ δ := (abs_nonneg _).trans ((h.step k (by omega)).abs_shape_sub_le i i)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hsq : √(R ^ 2 * 2 ^ k) ≤ R * 2 ^ k :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R, mul_pos hR hR]⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc |x (k + 1) i - x 0 i| ≤ |x (k + 1) i - x k i| + |x k i - x 0 i| := abs_sub_le _ _ _
      _ ≤ (δ + R * 2 ^ k) + k * (δ + R * 2 ^ k) := add_le_add (hstep.trans (by linarith)) hk'
      _ ≤ ((k + 1 : ℕ) : ℝ) * (δ + R * 2 ^ (k + 1)) := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_pos hR (by positivity : (0 : ℝ) < 2 ^ k)]

/-- Each new ellipsoid contains the half of the previous one that the cut keeps (Lemma 4.14 of
[KorteVygen2008], which intersects the half with the first ellipsoid). -/
theorem inter_halfspace_subset (hδ1 : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ 1) {k : ℕ}
    (hk : k < N) :
    ellipsoid (A k) (x k) ∩ {y | a k ⬝ᵥ y ≤ a k ⬝ᵥ x k} ⊆ ellipsoid (A (k + 1)) (x (k + 1)) := by
  obtain ⟨hA, hm, -⟩ := bounds hn hR hδR h k hk.le
  exact (h.step k hk).subset hn hA (by positivity) hm (step_hyp hn hR hδR hk.le) hδ1

/-- Each step shrinks the volume by at least the factor `exp (-1 / (5n))` (Lemma 4.15 of
[KorteVygen2008]). -/
theorem volume_succ_le {k : ℕ} (hk : k < N) :
    volume (ellipsoid (A (k + 1)) (x (k + 1))) ≤
      ENNReal.ofReal (Real.exp (-1 / (5 * Fintype.card ι))) * volume (ellipsoid (A k) (x k)) := by
  obtain ⟨hA, hm, -⟩ := bounds hn hR hδR h k hk.le
  exact (h.step k hk).volume_le hn hA (by positivity) hm (step_hyp hn hR hδR hk.le)

/-- A set inside the first ball that no cut separates lies in every ellipsoid of the run (the
induction in the proof of Theorem 4.18 of [KorteVygen2008]). -/
theorem subset_ellipsoid (hδ1 : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ 1) {K : Set (ι → ℝ)}
    (hK : K ⊆ ellipsoid (A 0) (x 0)) (hcut : ∀ k < N, ∀ y ∈ K, a k ⬝ᵥ y ≤ a k ⬝ᵥ x k) {k : ℕ}
    (hk : k ≤ N) : K ⊆ ellipsoid (A k) (x k) := by
  induction k with
  | zero => exact hK
  | succ k ih =>
    intro y hy
    exact inter_halfspace_subset hn hR hδR h hδ1 (by omega)
      ⟨ih (by omega) hy, hcut k (by omega) y hy⟩

/-- The `k`-th ellipsoid has at most `exp (-k / (5n))` times the volume of the first (Lemma 4.15
of [KorteVygen2008], iterated as in the proof of Theorem 4.18). -/
theorem volume_le {k : ℕ} (hk : k ≤ N) :
    volume (ellipsoid (A k) (x k)) ≤
      ENNReal.ofReal (Real.exp (-k / (5 * Fintype.card ι))) * volume (ellipsoid (A 0) (x 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (volume_succ_le hn hR hδR h (by omega)).trans ?_
    calc ENNReal.ofReal (Real.exp (-1 / (5 * Fintype.card ι))) * volume (ellipsoid (A k) (x k))
        ≤ ENNReal.ofReal (Real.exp (-1 / (5 * Fintype.card ι))) *
          (ENNReal.ofReal (Real.exp (-k / (5 * Fintype.card ι))) *
            volume (ellipsoid (A 0) (x 0))) := by gcongr; exact ih (by omega)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          push_cast
          ring

/-- **The cuts cannot keep a set with a ball for long.** If a set inside the first ball contains a
ball of radius `r` and the run has more than `5 n² ln (R / r)` steps, some cut separates a point of
the set from the center it cuts through (the counting step in the proof of Theorem 4.18 of
[KorteVygen2008]). This bounds how long all cuts can keep the set; it is not a stopping test. -/
theorem exists_lt_of_ball_subset (hδ1 : 108 * (Fintype.card ι : ℝ) ^ 3 * δ ≤ 1)
    {K : Set (ι → ℝ)} {r : ℝ} {z : ι → ℝ} (hr : 0 < r)
    (hball : ellipsoid ((r ^ 2) • (1 : Matrix ι ι ℝ)) z ⊆ K) (hK : K ⊆ ellipsoid (A 0) (x 0))
    (hN : 5 * (Fintype.card ι : ℝ) ^ 2 * Real.log (R / r) < N) :
    ∃ k < N, ∃ y ∈ K, a k ⬝ᵥ x k < a k ⬝ᵥ y := by
  by_contra hcon
  push Not at hcon
  have hsub := subset_ellipsoid hn hR hδR h hδ1 hK hcon le_rfl
  have hv := volume_le hn hR hδR h (k := N) le_rfl
  have h1 := measure_mono (μ := volume) (hball.trans hsub)
  rw [volume_ellipsoid_sq_smul_one hr] at h1
  rw [h.shape_zero, volume_ellipsoid_sq_smul_one hR, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hv
  have hle := (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
    volume_ellipsoid_one_zero_lt_top.ne).mp (h1.trans hv)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hlog := Real.log_le_log (pow_pos hr _) hle
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hR _).ne', Real.log_exp, Real.log_pow,
    Real.log_pow] at hlog
  rw [Real.log_div hR.ne' hr.ne'] at hN
  rw [neg_div] at hlog
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have : (N : ℝ) / (5 * Fintype.card ι) ≤ Fintype.card ι * (Real.log R - Real.log r) := by
    linarith
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

end IsRoundedRun

end Cslib.Algorithms.Ellipsoid
