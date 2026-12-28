/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.Probability.Gaussian.DistanceAndSubspace
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PMFSwap
import Mathlib.MeasureTheory.Function.Floor

/-!
# Fine-Grid Torus LWE Distribution on `ZMod (q * 2 ^ g)`

Distributional foundation for Regev's finite-precision torus LWE model on
`(ι → ZMod q) × ZMod (q * 2 ^ g)` (precision at most `2 ^ (-g)`, after [Regev2009], §2, p. 13 and
Lemma 4.3, p. 31), building directly on `CslibFrontier.Foundations.Probability.Gaussian.RegevSample`
and `CslibFrontier.Foundations.Probability.Gaussian.DistanceAndSubspace` without duplicating any
continuous-torus or smoothing-parameter proofs.

Representing torus coordinates modulo `M = q * 2 ^ g` unifies the continuous-torus and discretized
tracks of [Regev2009]:

1. **Exact secret shifts:** Every multiple `⟨a, u⟩ / q ∈ ℝ ⧸ ℤ` lands on the exact grid point
   `liftToGrid q g ⟨a, u⟩ = (⟨a, u⟩.val * 2 ^ g : ZMod (q * 2 ^ g))`, so secret rerandomization
   `(a, b) ↦ (a, b + liftToGrid q g ⟨a, u⟩)` incurs zero rounding error.
2. **Fine-grid Gaussian noise addition:** Convolving `torusGridGaussian q g β` with independent
   `torusGridGaussian q g γ` shifts width `β` to `√(β ^ 2 + γ ^ 2)` within half-`L¹` statistical
   distance `1 / (2 * q * 2 ^ g * max β γ)` (and exact equality when `β = 0` or `γ = 0`), avoiding
   the non-negligible post-rounding Sheppard-variance mismatch on `ZMod q`.
3. **Width-shift bounds ([Regev2009], Claim 2.2, p. 14):** Pushing
   `ProbabilityTheory.tvDist_gaussianReal_le_of_le` and
   `ProbabilityTheory.tvDist_map_mod_one_gaussianReal_le_of_le` onto the fine grid bounds the
   half-`L¹` distance between widths `α ≤ β` (`0 < β`) by `1 - α / β` per sample (and
   `m * (1 - α / β)` across `m` samples).
4. **Regev Lemma 4.3 discretization bridge ([Regev2009], Lemma 4.3, p. 31):** The `g = 0`-safe
   nearest-grid rounding map `roundGridNat q g b = ((2 * b + 2 ^ g) / 2 ^ (g + 1)) % q` (and its
   typed form `roundGridToMod`) coincides with `roundMod q (b / (q * 2 ^ g))` for every `g : ℕ`
   including `g = 0`, maps `torusGridGaussian q g α` within `1 / 2 ^ g + 3 / (q * 2 ^ g * α)`
   of `roundedGaussian q α`, and is exact at `g = 0`.

## Main definitions

* `Cslib.Crypto.LWE.TorusGrid.liftToGrid`: exact embedding `ZMod q → ZMod (q * 2 ^ g)` scaling by
  `2 ^ g`.
* `Cslib.Crypto.LWE.TorusGrid.roundGridNat`, `Cslib.Crypto.LWE.TorusGrid.roundGridToMod`:
  `g = 0`-safe nearest-integer rounding from `ZMod (q * 2 ^ g)` to `ZMod q`.
* `Cslib.Crypto.LWE.TorusGrid.torusGridGaussian`, `Cslib.Crypto.LWE.TorusGrid.torusGridLWESample`,
  `Cslib.Crypto.LWE.TorusGrid.regevSampleTorusGrid`: fine-grid torus Gaussian, fine-grid torus LWE
  sample law, and discretized `regevSampleMeasure`.
* `Cslib.Crypto.LWE.TorusGrid.shiftTorusGridSample`: exact secret-shift map on fine-grid torus LWE
  samples.
* `Cslib.Crypto.LWE.TorusGrid.torusGridGaussianConv`: independent fine-grid Gaussian convolution
  on `ZMod (q * 2 ^ g)`.

## Main results

* `Cslib.Crypto.LWE.TorusGrid.map_roundUnitAddCircle_torusLWEMeasure_grid`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_regevSampleTorusGrid`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_regevSampleTorusGrid_pi`: exact discretization of
  `torusLWEMeasure` and `CloseTo` bounds from `regevSampleMeasure`.
* `Cslib.Crypto.LWE.TorusGrid.map_shiftTorusGridSample_torusGridLWESample`,
  `Cslib.Crypto.LWE.TorusGrid.map_shiftTorusGridSample_pi`: exact secret rerandomization with zero
  rounding error.
* `Cslib.Crypto.LWE.TorusGrid.closeTo_torusGridGaussianConv`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_addTorusGridNoise_torusGridLWESample`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_addTorusGridNoise_torusGridLWESample_pi`: fine-grid Gaussian
  noise addition with `1 / (2 * q * 2 ^ g * max β γ)` per-sample half-`L¹` error.
* `Cslib.Crypto.LWE.TorusGrid.closeTo_torusGridGaussian_of_le`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_torusGridLWESample_pi_width_le`: width-shift `CloseTo`
  bounds after [Regev2009], Claim 2.2.
* `Cslib.Crypto.LWE.TorusGrid.closeTo_map_roundGridToMod_torusGridGaussian`,
  `Cslib.Crypto.LWE.TorusGrid.closeTo_map_roundGridToMod_torusGridLWESample_pi`,
  `Cslib.Crypto.LWE.TorusGrid.map_roundGridToMod_zero_torusGridLWESample`: Regev Lemma 4.3
  discretization bridge and exact `g = 0` identity.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`): §2 (p. 13,
  finite-precision real approximation; p. 14, Eq. (7) and Claim 2.2; p. 15, Eq. (8)), Lemma 3.11
  (pp. 23–24), and Lemma 4.3 (p. 31).
-/

public section

namespace Cslib.Crypto.LWE.TorusGrid

open MeasureTheory ProbabilityTheory Module Cslib.Probability ZLattice
open Cslib.ForMathlib.MeasureTheory
  (measurable_round tvDist_map_le abs_measureReal_sub_le_tvDist_div_two)
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Cslib.Probability.PMF

/-! ### Part 1: Exact Grid Embedding (`liftToGrid`) and `g = 0`-Safe Rounding (`roundGridToMod`) -/

section GridMaps

/-- Exact embedding of `ZMod q` into `ZMod (q * 2 ^ g)` scaling residues by `2 ^ g`, matching
`(x / q) = (x * 2 ^ g) / (q * 2 ^ g)` on `ℝ ⧸ ℤ` with zero rounding error. -/
@[expose] def liftToGrid (q g : ℕ) (x : ZMod q) : ZMod (q * 2 ^ g) :=
  ((x.val * 2 ^ g : ℕ) : ZMod (q * 2 ^ g))

/-- Canonical least-nonnegative residue of `liftToGrid q g x`. -/
@[simp, scoped grind =]
theorem val_liftToGrid {q : ℕ} (g : ℕ) (x : ZMod q) :
    (liftToGrid q g x).val = x.val * 2 ^ g := by
  cases q with
  | zero => simp only [liftToGrid, zero_mul, ZMod.val_natCast, Nat.mod_zero]
  | succ q =>
    exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right x.val_lt (by positivity))

/-- `liftToGrid` sends `0` to `0`. -/
@[simp, scoped grind =]
theorem liftToGrid_zero (q g : ℕ) : liftToGrid q g 0 = 0 := by
  simp only [liftToGrid, ZMod.val_zero, zero_mul, Nat.cast_zero]

/-- On natural casts, `liftToGrid q g (k : ZMod q)` equals `(k * 2 ^ g : ZMod (q * 2 ^ g))`. -/
theorem liftToGrid_natCast {q : ℕ} (g k : ℕ) :
    liftToGrid q g (k : ZMod q) = ((k * 2 ^ g : ℕ) : ZMod (q * 2 ^ g)) := by
  have hdiv : k * 2 ^ g = (q * 2 ^ g) * (k / q) + (k % q) * 2 ^ g := by
    have hk := Nat.div_add_mod k q
    calc k * 2 ^ g = (q * (k / q) + k % q) * 2 ^ g := by rw [hk]
      _ = (q * 2 ^ g) * (k / q) + (k % q) * 2 ^ g := by ring
  rw [liftToGrid, ZMod.val_natCast]
  conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- On integer casts, `liftToGrid q g (k : ZMod q)` equals `(k * 2 ^ g : ZMod (q * 2 ^ g))`. -/
theorem liftToGrid_intCast {q : ℕ} [NeZero q] (g : ℕ) (k : ℤ) :
    liftToGrid q g (k : ZMod q) = ((k * (2 ^ g : ℤ)) : ZMod (q * 2 ^ g)) := by
  have hmod : (((k : ZMod q).val : ℤ)) = k % (q : ℤ) := ZMod.val_intCast k
  have hdiv : k * (2 ^ g : ℤ) = ((q * 2 ^ g : ℕ) : ℤ) * (k / (q : ℤ)) +
      (((k : ZMod q).val * 2 ^ g : ℕ) : ℤ) := by
    have hk := Int.mul_ediv_add_emod k (q : ℤ)
    push_cast
    rw [hmod]
    calc k * (2 ^ g : ℤ) = ((q : ℤ) * (k / (q : ℤ)) + k % (q : ℤ)) * (2 ^ g : ℤ) := by rw [hk]
      _ = (q : ℤ) * (2 ^ g : ℤ) * (k / (q : ℤ)) + k % (q : ℤ) * (2 ^ g : ℤ) := by ring
  rw [← Int.cast_mul, hdiv, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, Int.cast_natCast, liftToGrid]

/-- `liftToGrid q g` is additive when `q ≠ 0`. -/
@[simp, scoped grind =]
theorem liftToGrid_add {q : ℕ} [NeZero q] (g : ℕ) (x y : ZMod q) :
    liftToGrid q g (x + y) = liftToGrid q g x + liftToGrid q g y := by
  have hx : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod q) = y := ZMod.natCast_zmod_val y
  conv_lhs => rw [← hx, ← hy, ← Nat.cast_add]
  rw [liftToGrid_natCast, Nat.add_mul, Nat.cast_add, liftToGrid, liftToGrid]

/-- `liftToGrid q g` preserves finite sums when `q ≠ 0`. -/
theorem liftToGrid_sum {ι : Type*} {q : ℕ} [NeZero q] (g : ℕ) (s : Finset ι) (f : ι → ZMod q) :
    liftToGrid q g (∑ i ∈ s, f i) = ∑ i ∈ s, liftToGrid q g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, liftToGrid_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, liftToGrid_add, ih]

/-- Inner-product identity for `liftToGrid`: lifting `∑ i, a i * s i` scales the integer dot
product by `2 ^ g` modulo `q * 2 ^ g`. -/
theorem liftToGrid_dotProduct {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (g : ℕ)
    (a s : ι → ZMod q) :
    liftToGrid q g (∑ i, a i * s i) =
      (((∑ i, (a i).val * (s i).val) * 2 ^ g : ℕ) : ZMod (q * 2 ^ g)) := by
  have hsum : (∑ i, a i * s i) = (((∑ i, (a i).val * (s i).val : ℕ) : ZMod q)) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hsum, liftToGrid_natCast]

/-- `g = 0`-safe nearest-integer discretization of a natural grid coordinate `b` modulo `q * 2 ^ g`
to a canonical residue in `{0, ..., q - 1}`: `((2 * b + 2 ^ g) / 2 ^ (g + 1)) % q`, matching
`⌊b / 2 ^ g + 1 / 2⌋ % q` for all `g : ℕ` (including `g = 0`, where it reduces to `b % q`). -/
@[expose] def roundGridNat (q g b : ℕ) : ℕ :=
  ((2 * b + 2 ^ g) / 2 ^ (g + 1)) % q

/-- At depth `g = 0`, `roundGridNat q 0 b` is `b % q` (with no off-by-one shift). -/
@[simp, scoped grind =]
theorem roundGridNat_zero (q b : ℕ) : roundGridNat q 0 b = b % q := by
  rw [roundGridNat, pow_zero, zero_add, pow_one]
  congr 1
  omega

/-- Typed `g = 0`-safe nearest-integer discretization from `ZMod (q * 2 ^ g)` to `ZMod q`
(after [Regev2009], Lemma 4.3, p. 31). -/
@[expose] def roundGridToMod (q g : ℕ) (b : ZMod (q * 2 ^ g)) : ZMod q :=
  (((2 * b.val + 2 ^ g) / 2 ^ (g + 1) : ℕ) : ZMod q)

/-- Canonical residue of `roundGridToMod q g b` equals `roundGridNat q g b.val`. -/
@[simp, scoped grind =]
theorem val_roundGridToMod {q : ℕ} (g : ℕ) (b : ZMod (q * 2 ^ g)) :
    (roundGridToMod q g b).val = roundGridNat q g b.val := by
  rw [roundGridToMod, roundGridNat, ZMod.val_natCast]

/-- `roundGridToMod q g` sends `0` to `0`. -/
@[simp, scoped grind =]
theorem roundGridToMod_zero (q g : ℕ) : roundGridToMod q g 0 = 0 := by
  rw [roundGridToMod, ZMod.val_zero, mul_zero, zero_add,
    Nat.div_eq_of_lt (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) one_lt_two),
    Nat.cast_zero]

/-- Exact real-rounding characterization: for every `g : ℕ` (including `g = 0`) and
`b : ZMod (q * 2 ^ g)`, `roundGridToMod q g b` equals `roundMod q (b.val / (q * 2 ^ g))`. -/
theorem roundGridToMod_eq_roundMod {q : ℕ} [NeZero q] (g : ℕ) (b : ZMod (q * 2 ^ g)) :
    roundGridToMod q g b = roundMod q ((b.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  have harg : (q : ℝ) * ((b.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) + 1 / 2 =
      ((((2 * b.val + 2 ^ g : ℕ) : ℚ) / ((2 ^ (g + 1) : ℕ) : ℚ)) : ℝ) := by
    push_cast [pow_succ]
    field_simp [hq, h2g]
  rw [roundGridToMod, roundMod, round_eq, harg, ← Rat.cast_div, Rat.floor_cast,
    Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat, Int.cast_natCast]

/-- Exact integer-cast characterization: for every `y : ℤ`,
`roundGridToMod q g (y : ZMod (q * 2 ^ g))` equals `roundMod q (y / (q * 2 ^ g))`. -/
theorem roundGridToMod_intCast {q : ℕ} [NeZero q] (g : ℕ) (y : ℤ) :
    roundGridToMod q g (y : ZMod (q * 2 ^ g)) = roundMod q ((y : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) := by
  let M : ℕ := q * 2 ^ g
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by positivity))
  have hval : (((y : ZMod M).val : ℤ)) = y % (M : ℤ) := ZMod.val_intCast y
  have hdiv : (y : ℝ) / (M : ℝ) =
      (((y : ZMod M).val : ℝ) / (M : ℝ)) + ((y / (M : ℤ) : ℤ) : ℝ) := by
    have hy : (y : ℝ) = ((y : ZMod M).val : ℝ) + (M : ℝ) * ((y / (M : ℤ) : ℤ) : ℝ) := by
      have h := Int.mul_ediv_add_emod y (M : ℤ)
      exact_mod_cast (by linarith [hval] : y = ((y : ZMod M).val : ℤ) + (M : ℤ) * (y / (M : ℤ)))
    rw [hy, add_div, mul_div_cancel_left₀ _ hMR]
  rw [roundGridToMod_eq_roundMod, hdiv, roundMod_add_intCast]

/-- Exact natural-cast characterization of `roundGridToMod`. -/
theorem roundGridToMod_natCast {q : ℕ} [NeZero q] (g k : ℕ) :
    roundGridToMod q g (k : ZMod (q * 2 ^ g)) = roundMod q ((k : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) := by
  simpa only [Int.cast_natCast] using roundGridToMod_intCast (q := q) g (k : ℤ)

/-- `roundGridToMod q g` is equivariant under exact grid shifts `liftToGrid q g x`. -/
@[simp, scoped grind =]
theorem roundGridToMod_liftToGrid_add {q : ℕ} [NeZero q] (g : ℕ)
    (x : ZMod q) (b : ZMod (q * 2 ^ g)) :
    roundGridToMod q g (liftToGrid q g x + b) = x + roundGridToMod q g b := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  have hsum : liftToGrid q g x + b = (((x.val * 2 ^ g + b.val : ℕ) : ZMod (q * 2 ^ g))) := by
    rw [liftToGrid, Nat.cast_add, ZMod.natCast_zmod_val]
  have hdiv : ((x.val * 2 ^ g + b.val : ℕ) : ℝ) / ((q * 2 ^ g : ℕ) : ℝ) =
      ((x.val : ℤ) : ℝ) / (q : ℝ) + (b.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ) := by
    push_cast
    field_simp [hq, h2g]
  rw [hsum, roundGridToMod_natCast, hdiv, roundMod_add_div, Int.cast_natCast,
    ZMod.natCast_zmod_val, ← roundGridToMod_eq_roundMod]

/-- Rounding an exact embedded grid point `liftToGrid q g x` recovers `x` with zero error. -/
@[simp, scoped grind =]
theorem roundGridToMod_liftToGrid {q : ℕ} [NeZero q] (g : ℕ) (x : ZMod q) :
    roundGridToMod q g (liftToGrid q g x) = x := by
  simpa only [add_zero, roundGridToMod_zero] using roundGridToMod_liftToGrid_add g x 0

end GridMaps

/-! ### Part 2: Fine-Grid Torus Gaussian, Torus LWE Law, and Closeness to `regevSampleMeasure` -/

section TorusGridDistributions

/-- Fine-grid torus Gaussian on `ZMod (q * 2 ^ g)`: the exact nearest-grid discretization of
`torusGaussian α` onto `(1 / (q * 2 ^ g)) ℤ / ℤ` (reusing `ProbabilityTheory.roundedGaussian`). -/
noncomputable abbrev torusGridGaussian (q g : ℕ) [NeZero q] (α : ℝ) :
    PMF (ZMod (q * 2 ^ g)) :=
  roundedGaussian (q * 2 ^ g) α

/-- At width `0`, `torusGridGaussian q g 0` is the point mass `PMF.pure 0`. -/
@[simp] theorem torusGridGaussian_zero (q g : ℕ) [NeZero q] :
    torusGridGaussian q g 0 = PMF.pure 0 := by
  apply PMF.toMeasure_injective
  rw [torusGridGaussian, roundedGaussian_toMeasure, zero_pow two_ne_zero, zero_div,
    Real.toNNReal_zero, gaussianReal_zero_var, Measure.map_dirac' (measurable_roundMod _),
    PMF.toMeasure_pure]
  congr 1
  simp only [roundMod, mul_zero, round_zero, Int.cast_zero]

/-- Ideal single-sample fine-grid torus LWE distribution on `(ι → ZMod q) × ZMod (q * 2 ^ g)`:
draw `a ~ Uniform(ι → ZMod q)` and `e ~ χ` independently, and output
`(a, liftToGrid q g (∑ i, a i * s i) + e)`. -/
@[expose] noncomputable def torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    PMF ((ι → ZMod q) × ZMod (q * 2 ^ g)) :=
  (PMF.uniformOfFintype (ι → ZMod q)).bind fun a =>
    χ.map fun e => (a, liftToGrid q g (∑ i, a i * s i) + e)

/-- Exact atom probabilities of `torusGridLWESample`. -/
theorem torusGridLWESample_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (χ : PMF (ZMod (q * 2 ^ g)))
    (a : ι → ZMod q) (b : ZMod (q * 2 ^ g)) :
    torusGridLWESample q g s χ (a, b) =
      (Fintype.card (ι → ZMod q) : ℝ≥0∞)⁻¹ * χ (b - liftToGrid q g (∑ i, a i * s i)) := by
  simp only [torusGridLWESample, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
    Prod.mk.injEq, ← sub_eq_iff_eq_add', and_comm (a := a = _), ite_and, tsum_ite_eq',
    mul_ite, mul_zero]

/-- Pushing `discreteLWESample q s χ` forward by `liftToGrid q g` on the second coordinate yields
`torusGridLWESample q g s (χ.map (liftToGrid q g))` exactly. -/
theorem map_liftToGrid_discreteLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (χ : PMF (ZMod q)) :
    (discreteLWESample q s χ).map (Prod.map id (liftToGrid q g)) =
      torusGridLWESample q g s (χ.map (liftToGrid q g)) := by
  simp only [discreteLWESample, torusGridLWESample, PMF.map_bind, PMF.map_comp,
    Function.comp_def, Prod.map_apply, id_eq, liftToGrid_add]

/-- Discretizing the second coordinate of the continuous `torusLWEMeasure q s β` onto
`ZMod (q * 2 ^ g)` via `roundUnitAddCircle (q * 2 ^ g)` recovers
`torusGridLWESample q g s (torusGridGaussian q g β)` exactly, with zero secret-rounding error. -/
theorem map_roundUnitAddCircle_torusLWEMeasure_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (β : ℝ) :
    (torusLWEMeasure q s β).map (Prod.map id (roundUnitAddCircle (q * 2 ^ g))) =
      (torusGridLWESample q g s (torusGridGaussian q g β)).toMeasure := by
  have hdisc_eq : (torusGridLWESample q g s (torusGridGaussian q g β)).toMeasure =
      ((PMF.uniformOfFintype (ι → ZMod q)).toMeasure.prod
        (torusGridGaussian q g β).toMeasure).map
          fun p => (p.1, liftToGrid q g (∑ i, p.1 i * s i) + p.2) := by
    rw [← Cslib.Probability.PMF.toMeasure_bind_pair, PMF.toMeasure_map _ _ (by fun_prop)]
    congr 1
    simp only [torusGridLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [torusLWEMeasure, Measure.map_map (by fun_prop) (by fun_prop), hdisc_eq,
    roundedGaussian_toMeasure_eq_map_torusGaussian,
    Measure.map_map_prod_right _ _ (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨a, u⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  have hdiv : ((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) =
      ((((∑ i, (a i).val * (s i).val) * 2 ^ g : ℕ) : ℤ) : ℝ) / ((q * 2 ^ g : ℕ) : ℝ) := by
    push_cast
    field_simp [hq, h2g]
  rw [hdiv, roundUnitAddCircle_div_add (q * 2 ^ g), Int.cast_natCast, liftToGrid_dotProduct]

/-- Fine-grid discretized single-sample distribution on `(ι → ZMod q) × ZMod (q * 2 ^ g)` produced
from `ZLattice.regevSampleMeasure` via `roundUnitAddCircle (q * 2 ^ g)`. -/
noncomputable def regevSampleTorusGrid {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    (L : Submodule ℤ E) [DiscreteTopology L] (b : Module.Basis ι ℤ L)
    (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (x : E) :
    PMF ((ι → ZMod q) × ZMod (q * 2 ^ g)) :=
  ((regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle (q * 2 ^ g)))).toPMF

/-- The measure induced by `regevSampleTorusGrid` is the fine-grid pushforward of
`regevSampleMeasure`. -/
theorem regevSampleTorusGrid_toMeasure {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    (L : Submodule ℤ E) [DiscreteTopology L] (b : Module.Basis ι ℤ L)
    (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleTorusGrid L b q g r α' hr x).toMeasure =
      (regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle (q * 2 ^ g))) :=
  Measure.toPMF_toMeasure _

/-- Direct real-rounding description of `regevSampleTorusGrid`. -/
theorem regevSampleTorusGrid_toMeasure_eq_map {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (L : Submodule ℤ E) [DiscreteTopology L] (b : Module.Basis ι ℤ L)
    (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleTorusGrid L b q g r α' hr x).toMeasure =
      ((discreteGaussian L r hr 0).toMeasure.prod
        (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p : L × ℝ =>
            (coefficientMod L b q p.1,
              roundMod (q * 2 ^ g) (⟪(p.1 : E), x⟫ / (q : ℝ) + p.2)) := by
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  rw [regevSampleTorusGrid_toMeasure, regevSampleMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_apply, id_eq, roundUnitAddCircle_coe]

/-- Mapping `regevSampleRounded L b (q * 2 ^ g) r α' hr ((2 ^ g : ℝ) • x)` through modulo-`q`
reduction of the first coordinate recovers `regevSampleTorusGrid L b q g r α' hr x` exactly. -/
theorem map_regevSampleRounded_smul_eq_regevSampleTorusGrid {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Fintype ι] (L : Submodule ℤ E) [DiscreteTopology L] (b : Module.Basis ι ℤ L)
    (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleRounded L b (q * 2 ^ g) r α' hr (((2 ^ g : ℕ) : ℝ) • x)).map
        (fun p => (fun j => ZMod.castHom (dvd_mul_right q (2 ^ g)) (ZMod q) (p.1 j), p.2)) =
      regevSampleTorusGrid L b q g r α' hr x := by
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  apply PMF.toMeasure_injective
  have h1 := regevSampleRounded_toMeasure_eq_map L b (q * 2 ^ g) r α' hr (((2 ^ g : ℕ) : ℝ) • x)
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), h1,
    regevSampleTorusGrid_toMeasure_eq_map,
    Measure.map_map (measurable_of_countable _) (by fun_prop)]
  congr 1
  funext ⟨v, e⟩
  refine Prod.ext (funext fun j => ?_) ?_
  · change ZMod.castHom (dvd_mul_right q (2 ^ g)) (ZMod q)
        ((b.equivFun v j : ℤ) : ZMod (q * 2 ^ g)) = ((b.equivFun v j : ℤ) : ZMod q)
    exact map_intCast _ _
  · have h2g : ((2 ^ g : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, inner_smul_right, Nat.cast_mul, mul_comm ((2 ^ g : ℕ) : ℝ),
      mul_div_mul_right _ _ h2g]

/-- Single-sample fine-grid torus closeness (after [Regev2009], Lemma 3.11): pushing
`ZLattice.tvDist_regevSample_le` onto `ZMod (q * 2 ^ g)` bounds the half-`L¹` statistical distance
between `regevSampleTorusGrid` and `torusGridLWESample` by `3 * ε`. -/
theorem closeTo_regevSampleTorusGrid {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2)) :
    CloseTo
      (regevSampleTorusGrid L b q g r α' hr ((x₀ : E) + e))
      (torusGridLWESample q g (dualSecret L b q x₀)
        (torusGridGaussian q g (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))))
      (ENNReal.ofReal (3 * ε)) := by
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), regevSampleTorusGrid_toMeasure,
    ← map_roundUnitAddCircle_torusLWEMeasure_grid]
  exact ((tvDist_map_le (f := Prod.map id (roundUnitAddCircle (q * 2 ^ g))) _ _ (by fun_prop)).trans
    (tvDist_regevSample_le L b q r α' hr hα' x₀ e ε hε0 hη)).trans_eq (by ring)

/-- Simplified-premise corollary of `closeTo_regevSampleTorusGrid` under
`√2 * q * η_ε(L) ≤ r` and `r * ‖e‖ ≤ q * α'` (reusing
`ZLattice.tvDist_regevSample_le_of_mul_norm_le`, including the boundary `α' = 0`). -/
theorem closeTo_regevSampleTorusGrid_of_mul_norm_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter L ε ≤ r)
    (hre : r * ‖e‖ ≤ (q : ℝ) * α') :
    CloseTo
      (regevSampleTorusGrid L b q g r α' hr ((x₀ : E) + e))
      (torusGridLWESample q g (dualSecret L b q x₀)
        (torusGridGaussian q g (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))))
      (ENNReal.ofReal (3 * ε)) := by
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), regevSampleTorusGrid_toMeasure,
    ← map_roundUnitAddCircle_torusLWEMeasure_grid]
  exact ((tvDist_map_le (f := Prod.map id (roundUnitAddCircle (q * 2 ^ g))) _ _ (by fun_prop)).trans
    (tvDist_regevSample_le_of_mul_norm_le L b q r α' hr x₀ e ε hε0 hη hre)).trans_eq (by ring)

/-- `m`-sample tensorization of `closeTo_regevSampleTorusGrid` via `Cslib.Probability.PMF.pi`. -/
theorem closeTo_regevSampleTorusGrid_pi {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q g : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2))
    (m : ℕ) :
    CloseTo
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        regevSampleTorusGrid L b q g r α' hr ((x₀ : E) + e))
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        torusGridLWESample q g (dualSecret L b q x₀)
          (torusGridGaussian q g (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))))
      (ENNReal.ofReal ((m : ℝ) * (3 * ε))) := by
  refine closeTo_of_dist_le_ofReal <| (Cslib.Probability.PMF.dist_pi_le_sum _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (closeTo_ofReal_iff_dist_le (by positivity)).mp
    (closeTo_regevSampleTorusGrid L b q g r α' hr hα' x₀ e ε hε0 hη)
  gcongr

end TorusGridDistributions

/-! ### Part 3: Exact Secret Shifts on `ZMod (q * 2 ^ g)` -/

section SecretShifts

/-- Exact secret-shift transformation `(a, b) ↦ (a, b + liftToGrid q g ⟨a, u⟩)` on fine-grid torus
LWE samples. -/
@[expose] def shiftTorusGridSample {ι : Type*} [Fintype ι] (q g : ℕ) (u : ι → ZMod q)
    (p : (ι → ZMod q) × ZMod (q * 2 ^ g)) : (ι → ZMod q) × ZMod (q * 2 ^ g) :=
  (p.1, p.2 + liftToGrid q g (∑ i, p.1 i * u i))

/-- Exact secret rerandomization on `ZMod (q * 2 ^ g)`: shifting `torusGridLWESample q g s χ` by
`u` produces `torusGridLWESample q g (s + u) χ` with zero rounding error. -/
theorem map_shiftTorusGridSample_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (g : ℕ) (s u : ι → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    (torusGridLWESample q g s χ).map (shiftTorusGridSample q g u) =
      torusGridLWESample q g (s + u) χ := by
  simp only [torusGridLWESample, shiftTorusGridSample, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  refine congrArg _ (funext fun a => congrArg (PMF.map · χ) (funext fun e => Prod.ext rfl ?_))
  have hsum : ∑ i, a i * (s + u) i = (∑ i, a i * s i) + ∑ i, a i * u i := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum, liftToGrid_add]
  ring

/-- `m`-sample product form of `map_shiftTorusGridSample_torusGridLWESample`. -/
theorem map_shiftTorusGridSample_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (g m : ℕ) (s u : ι → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    (Cslib.Probability.PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).map
        (fun X i => shiftTorusGridSample q g u (X i)) =
      Cslib.Probability.PMF.pi fun _ : Fin m => torusGridLWESample q g (s + u) χ := by
  simp_rw [← map_shiftTorusGridSample_torusGridLWESample g s u χ]
  exact (Cslib.Probability.PMF.pi_map (fun _ : Fin m => torusGridLWESample q g s χ)
    fun _ p => shiftTorusGridSample q g u p).symm

/-- `roundGridToMod q g` commutes exactly with fine-grid secret shifts. -/
@[simp, scoped grind =]
theorem roundGridToMod_shiftTorusGridSample {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (g : ℕ)
    (u : ι → ZMod q) (p : (ι → ZMod q) × ZMod (q * 2 ^ g)) :
    roundGridToMod q g (shiftTorusGridSample q g u p).2 =
      roundGridToMod q g p.2 + ∑ i, p.1 i * u i := by
  rw [shiftTorusGridSample, add_comm, roundGridToMod_liftToGrid_add, add_comm]

end SecretShifts

/-! ### Part 4: Fine-Grid Gaussian Noise Addition and Width-Shift TV Bounds (Claim 2.2) -/

section NoiseAdditionAndWidthShift

/-- Independent convolution of two fine-grid torus Gaussians on `ZMod (q * 2 ^ g)`. -/
@[expose] noncomputable def torusGridGaussianConv (q g : ℕ) [NeZero q] (β γ : ℝ) :
    PMF (ZMod (q * 2 ^ g)) :=
  (torusGridGaussian q g β).bind fun e₁ =>
    (torusGridGaussian q g γ).map fun e₂ => e₁ + e₂

/-- Fine-grid Gaussian convolution is commutative. -/
theorem torusGridGaussianConv_comm (q g : ℕ) [NeZero q] (β γ : ℝ) :
    torusGridGaussianConv q g β γ = torusGridGaussianConv q g γ β := by
  rw [torusGridGaussianConv, torusGridGaussianConv]
  pmf_swap with e₂ e₁
  simp only [add_comm]

/-- Adding zero-width noise leaves `torusGridGaussian q g β` unchanged. -/
@[simp] theorem torusGridGaussianConv_zero_right (q g : ℕ) [NeZero q] (β : ℝ) :
    torusGridGaussianConv q g β 0 = torusGridGaussian q g β := by
  simp only [torusGridGaussianConv, torusGridGaussian_zero, PMF.map, PMF.pure_bind,
    Function.comp_apply, add_zero, PMF.bind_pure]

/-- Convolving zero-width noise on the left gives `torusGridGaussian q g γ`. -/
@[simp] theorem torusGridGaussianConv_zero_left (q g : ℕ) [NeZero q] (γ : ℝ) :
    torusGridGaussianConv q g 0 γ = torusGridGaussian q g γ := by
  rw [torusGridGaussianConv_comm, torusGridGaussianConv_zero_right]

private theorem tvDist_gaussianReal_round_shift_le {M : ℕ} [NeZero M] {γ : ℝ} (hγ : 0 < γ)
    (u₁ : ℝ) :
    tvDist
        (gaussianReal (round u₁ : ℝ) (((γ * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal))
        (gaussianReal u₁ (((γ * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal)) ≤
      1 / ((M : ℝ) * γ) := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  set v : ℝ≥0 := ((γ * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal
  have hsqrt : Real.sqrt (2 / (Real.pi * (v : ℝ))) = 2 / ((M : ℝ) * γ) := by
    rw [Real.coe_toNNReal _ (by positivity),
      show 2 / (Real.pi * ((γ * (M : ℝ)) ^ 2 / (2 * Real.pi))) = (2 / ((M : ℝ) * γ)) ^ 2 by
        field_simp [Real.pi_ne_zero, hM.ne', hγ.ne'],
      Real.sqrt_sq (by positivity)]
  refine (tvDist_gaussianReal_shift_le _ u₁
    (ne_of_gt (Real.toNNReal_pos.mpr (by positivity)))).trans ?_
  rw [hsqrt, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round u₁) (by positivity)).trans_eq (by ring)

private theorem torusGridGaussian_toMeasure_eq_scaled_round (M : ℕ) [NeZero M] (α : ℝ) :
    (roundedGaussian M α).toMeasure =
      (gaussianReal 0 (((α * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((round x : ℤ) : ZMod M) := by
  rw [roundedGaussian_eq_toPMF_map_floor M α, Measure.toPMF_toMeasure]
  simp only [round_eq]

private theorem conv_toMeasure_eq_prod_map_round (q g : ℕ) [NeZero q] (β γ : ℝ) :
    (torusGridGaussianConv q g β γ).toMeasure =
      ((gaussianReal 0 (((β * ((q * 2 ^ g : ℕ) : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal)).prod
        (gaussianReal 0 (((γ * ((q * 2 ^ g : ℕ) : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p : ℝ × ℝ => ((round ((round p.1 : ℝ) + p.2) : ℤ) : ZMod (q * 2 ^ g)) := by
  have hrM : Measurable (fun x : ℝ => ((round x : ℤ) : ZMod (q * 2 ^ g))) :=
    (measurable_of_countable _).comp measurable_round
  have hpair : (torusGridGaussianConv q g β γ).toMeasure =
      ((torusGridGaussian q g β).toMeasure.prod (torusGridGaussian q g γ).toMeasure).map
        fun p => p.1 + p.2 := by
    rw [← Cslib.Probability.PMF.toMeasure_bind_pair, PMF.toMeasure_map _ _ (by fun_prop)]
    simp only [torusGridGaussianConv, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hpair, torusGridGaussian, torusGridGaussian, torusGridGaussian_toMeasure_eq_scaled_round,
    torusGridGaussian_toMeasure_eq_scaled_round, Measure.map_prod_map _ _ hrM hrM,
    Measure.map_map (by fun_prop) (hrM.prodMap hrM)]
  exact congrArg (Measure.map · _) (funext fun ⟨_, _⟩ => by
    simp only [Function.comp_def, Prod.map_apply, ← Int.cast_add, round_intCast_add])

private theorem sum_toMeasure_eq_prod_map_round (q g : ℕ) [NeZero q] (β γ : ℝ) :
    (torusGridGaussian q g (Real.sqrt (β ^ 2 + γ ^ 2))).toMeasure =
      ((gaussianReal 0 (((β * ((q * 2 ^ g : ℕ) : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal)).prod
        (gaussianReal 0 (((γ * ((q * 2 ^ g : ℕ) : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p : ℝ × ℝ => ((round (p.1 + p.2) : ℤ) : ZMod (q * 2 ^ g)) := by
  let M : ℕ := q * 2 ^ g
  let v₁ : ℝ≥0 := ((β * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal
  let v₂ : ℝ≥0 := ((γ * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal
  have hv : v₁ + v₂ = ((Real.sqrt (β ^ 2 + γ ^ 2) * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal :=
    NNReal.coe_injective <| by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity), mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
  rw [torusGridGaussian, torusGridGaussian_toMeasure_eq_scaled_round, ← hv,
    ← show Measure.conv (gaussianReal 0 v₁) (gaussianReal 0 v₂) = gaussianReal 0 (v₁ + v₂) by
      simpa only [zero_add] using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0),
    Measure.conv, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussianReal_zero_preimage_add (v : ℝ≥0) (c : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    gaussianReal 0 v ((fun u : ℝ => c + u) ⁻¹' S) = gaussianReal c v S := by
  have h : gaussianReal c v = (gaussianReal 0 v).map (· + c) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h, Measure.map_apply (measurable_add_const c) hS]
  exact congrArg (gaussianReal 0 v) (Set.ext fun _ => by simp only [Set.mem_preimage, add_comm])

private theorem closeTo_torusGridGaussianConv_right (q g : ℕ) [NeZero q] (β : ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    CloseTo (torusGridGaussianConv q g β γ)
      (torusGridGaussian q g (Real.sqrt (β ^ 2 + γ ^ 2)))
      (ENNReal.ofReal (1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * γ))) := by
  let M : ℕ := q * 2 ^ g
  let rM : ℝ → ZMod M := fun x => ((round x : ℤ) : ZMod M)
  have hrM : Measurable rM := (measurable_of_countable _).comp measurable_round
  let v₂ : ℝ≥0 := ((γ * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal
  let μ₁ := gaussianReal 0 (((β * (M : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal)
  intro E
  have hE : MeasurableSet (rM ⁻¹' E) := hrM MeasurableSet.of_discrete
  have hF₁ : Measurable fun p : ℝ × ℝ => rM ((round p.1 : ℝ) + p.2) :=
    hrM.comp (((measurable_from_top.comp measurable_round).comp measurable_fst).add measurable_snd)
  have hF₂ : Measurable fun p : ℝ × ℝ => rM (p.1 + p.2) :=
    hrM.comp (measurable_fst.add measurable_snd)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    conv_toMeasure_eq_prod_map_round, sum_toMeasure_eq_prod_map_round,
    Measure.map_apply hF₁ MeasurableSet.of_discrete,
    Measure.map_apply hF₂ MeasurableSet.of_discrete,
    Measure.prod_apply (hF₁ MeasurableSet.of_discrete),
    Measure.prod_apply (hF₂ MeasurableSet.of_discrete)]
  have hpoint (u₁ : ℝ) :
      gaussianReal 0 v₂ (Prod.mk u₁ ⁻¹' ((fun p : ℝ × ℝ => rM ((round p.1 : ℝ) + p.2)) ⁻¹' E)) ≤
        gaussianReal 0 v₂ (Prod.mk u₁ ⁻¹' ((fun p : ℝ × ℝ => rM (p.1 + p.2)) ⁻¹' E)) +
          ENNReal.ofReal (1 / (2 * (M : ℝ) * γ)) := by
    change gaussianReal 0 v₂ ((fun u : ℝ => (round u₁ : ℝ) + u) ⁻¹' (rM ⁻¹' E)) ≤
      gaussianReal 0 v₂ ((fun u : ℝ => u₁ + u) ⁻¹' (rM ⁻¹' E)) +
        ENNReal.ofReal (1 / (2 * (M : ℝ) * γ))
    rw [gaussianReal_zero_preimage_add v₂ _ hE, gaussianReal_zero_preimage_add v₂ _ hE]
    have hdiff := (abs_le.mp (abs_measureReal_sub_le_tvDist_div_two
      (gaussianReal (round u₁ : ℝ) v₂) (gaussianReal u₁ v₂) (rM ⁻¹' E))).2
    have htv := tvDist_gaussianReal_round_shift_le (M := M) hγ u₁
    have hreal' := ENNReal.ofReal_le_ofReal (show (gaussianReal (round u₁ : ℝ) v₂).real (rM ⁻¹' E) ≤
        (gaussianReal u₁ v₂).real (rM ⁻¹' E) + 1 / (2 * (M : ℝ) * γ) by
      linarith [div_le_div_of_nonneg_right htv zero_le_two,
        show 1 / ((M : ℝ) * γ) / 2 = 1 / (2 * (M : ℝ) * γ) by ring])
    rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hreal'
  calc ∫⁻ u₁, gaussianReal 0 v₂
        (Prod.mk u₁ ⁻¹' ((fun p : ℝ × ℝ => rM ((round p.1 : ℝ) + p.2)) ⁻¹' E)) ∂μ₁
      ≤ ∫⁻ u₁, (gaussianReal 0 v₂
          (Prod.mk u₁ ⁻¹' ((fun p : ℝ × ℝ => rM (p.1 + p.2)) ⁻¹' E)) +
          ENNReal.ofReal (1 / (2 * (M : ℝ) * γ))) ∂μ₁ := lintegral_mono hpoint
    _ = (∫⁻ u₁, gaussianReal 0 v₂
          (Prod.mk u₁ ⁻¹' ((fun p : ℝ × ℝ => rM (p.1 + p.2)) ⁻¹' E)) ∂μ₁) +
          ENNReal.ofReal (1 / (2 * (M : ℝ) * γ)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Symmetric fine-grid Gaussian convolution bound: for any `β, γ` with `0 < max β γ`, adding
independent `torusGridGaussian q g γ` to `torusGridGaussian q g β` lands within half-`L¹`
distance `1 / (2 * q * 2 ^ g * max β γ)` of `torusGridGaussian q g √(β ^ 2 + γ ^ 2)`. -/
theorem closeTo_torusGridGaussianConv (q g : ℕ) [NeZero q] {β γ : ℝ} (hpos : 0 < max β γ) :
    CloseTo (torusGridGaussianConv q g β γ)
      (torusGridGaussian q g (Real.sqrt (β ^ 2 + γ ^ 2)))
      (ENNReal.ofReal (1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * max β γ))) := by
  rcases le_total β γ with hβγ | hγβ
  · rw [max_eq_right hβγ] at hpos ⊢
    exact closeTo_torusGridGaussianConv_right q g β hpos
  · rw [max_eq_left hγβ] at hpos ⊢
    rw [torusGridGaussianConv_comm, add_comm (β ^ 2) (γ ^ 2)]
    exact closeTo_torusGridGaussianConv_right q g γ hpos

/-- Adding independent noise `e₂ ~ χ₂` to the second coordinate of `torusGridLWESample q g s χ₁`
produces `torusGridLWESample q g s (χ₁.bind fun e₁ => χ₂.map fun e₂ => e₁ + e₂)` exactly. -/
theorem bind_addNoise_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (χ₁ χ₂ : PMF (ZMod (q * 2 ^ g))) :
    ((torusGridLWESample q g s χ₁).bind fun p => χ₂.map fun e => (p.1, p.2 + e)) =
      torusGridLWESample q g s (χ₁.bind fun e₁ => χ₂.map fun e₂ => e₁ + e₂) := by
  simp only [torusGridLWESample, pmf_norm, add_assoc]

/-- Single-sample fine-grid Gaussian noise addition on `torusGridLWESample`: adding independent
`torusGridGaussian q g γ` shifts width `β` to `√(β ^ 2 + γ ^ 2)` within half-`L¹` distance
`1 / (2 * q * 2 ^ g * max β γ)`. -/
theorem closeTo_addTorusGridNoise_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) {β γ : ℝ} (hpos : 0 < max β γ) :
    CloseTo
      ((torusGridLWESample q g s (torusGridGaussian q g β)).bind fun p =>
        (torusGridGaussian q g γ).map fun e => (p.1, p.2 + e))
      (torusGridLWESample q g s (torusGridGaussian q g (Real.sqrt (β ^ 2 + γ ^ 2))))
      (ENNReal.ofReal (1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * max β γ))) := by
  rw [bind_addNoise_torusGridLWESample]
  exact CloseTo.bind_right _ fun a _ =>
    (closeTo_torusGridGaussianConv q g hpos).map fun e =>
      (a, liftToGrid q g (∑ i, a i * s i) + e)

/-- `m`-sample fine-grid Gaussian noise addition on `torusGridLWESample` via `PMF.pi`. -/
theorem closeTo_addTorusGridNoise_torusGridLWESample_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g m : ℕ) [NeZero q] (s : ι → ZMod q) {β γ : ℝ} (hpos : 0 < max β γ) :
    CloseTo
      ((Cslib.Probability.PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        (Cslib.Probability.PMF.pi fun _ : Fin m => torusGridGaussian q g γ).map fun E i =>
          ((X i).1, (X i).2 + E i))
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g (Real.sqrt (β ^ 2 + γ ^ 2))))
      (ENNReal.ofReal ((m : ℝ) * (1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * max β γ)))) := by
  have hpi :
      ((Cslib.Probability.PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        (Cslib.Probability.PMF.pi fun _ : Fin m => torusGridGaussian q g γ).map fun E i =>
          ((X i).1, (X i).2 + E i)) =
      Cslib.Probability.PMF.pi fun _ : Fin m =>
        (torusGridLWESample q g s (torusGridGaussian q g β)).bind fun p =>
          (torusGridGaussian q g γ).map fun e => (p.1, p.2 + e) := by
    rw [Cslib.Probability.PMF.pi_bind]
    refine congrArg _ (funext fun X => ?_)
    exact (Cslib.Probability.PMF.pi_map (fun _ : Fin m => torusGridGaussian q g γ)
      fun i e => ((X i).1, (X i).2 + e)).symm
  rw [hpi]
  refine closeTo_of_dist_le_ofReal <| (Cslib.Probability.PMF.dist_pi_le_sum _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (closeTo_ofReal_iff_dist_le (by positivity)).mp
    (closeTo_addTorusGridNoise_torusGridLWESample q g s hpos)
  gcongr

/-- Fine-grid torus Gaussian width-shift `CloseTo` bound ([Regev2009], Claim 2.2, p. 14): for all
`0 ≤ α ≤ β` with `0 < β`, `torusGridGaussian q g α` and `torusGridGaussian q g β` are within
half-`L¹` distance `1 - α / β`. -/
theorem closeTo_torusGridGaussian_of_le (q g : ℕ) [NeZero q] {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β) :
    CloseTo (torusGridGaussian q g α) (torusGridGaussian q g β) (ENNReal.ofReal (1 - α / β)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · intro E
    rw [zero_div, sub_zero, ENNReal.ofReal_one]
    exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ E).trans le_add_self
  · have hnonneg : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
    rw [closeTo_ofReal_iff_tvDist_le hnonneg, roundedGaussian_toMeasure_eq_map_torusGaussian,
      roundedGaussian_toMeasure_eq_map_torusGaussian]
    exact (tvDist_map_le _ _ (measurable_roundUnitAddCircle _)).trans
      (tvDist_map_mod_one_gaussianReal_le_of_le hα_pos hαβ)

/-- Single-sample width-shift `CloseTo` bound for `torusGridLWESample`. -/
theorem closeTo_torusGridLWESample_width_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β) :
    CloseTo
      (torusGridLWESample q g s (torusGridGaussian q g α))
      (torusGridLWESample q g s (torusGridGaussian q g β))
      (ENNReal.ofReal (1 - α / β)) :=
  CloseTo.bind_right _ fun a _ =>
    (closeTo_torusGridGaussian_of_le q g hα hαβ hβ).map fun e =>
      (a, liftToGrid q g (∑ i, a i * s i) + e)

/-- `m`-sample width-shift `CloseTo` bound for `torusGridLWESample` ([Regev2009], Claim 2.2). -/
theorem closeTo_torusGridLWESample_pi_width_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g m : ℕ) [NeZero q] (s : ι → ZMod q) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β) :
    CloseTo
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g α))
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g β))
      (ENNReal.ofReal ((m : ℝ) * (1 - α / β))) := by
  have hnonneg : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  refine closeTo_of_dist_le_ofReal <| (Cslib.Probability.PMF.dist_pi_le_sum _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (closeTo_ofReal_iff_dist_le hnonneg).mp
    (closeTo_torusGridLWESample_width_le q g s hα hαβ hβ)
  gcongr

end NoiseAdditionAndWidthShift

/-! ### Part 5: Regev Lemma 4.3 Discretization Bridge (`roundGridToMod`) -/

section Lemma43Bridge

private theorem round_div_ne_subset_iUnion (g : ℕ) :
    {t : ℝ | ⌊(round t : ℝ) / (2 : ℝ) ^ g + 1 / 2⌋ ≠ ⌊t / (2 : ℝ) ^ g + 1 / 2⌋} ⊆
      ⋃ j : ℤ, Set.Ico (-(2 : ℝ) ^ g / 2 - 1 / 2 + (j : ℝ) * (2 : ℝ) ^ g)
        (-(2 : ℝ) ^ g / 2 - 1 / 2 + (j : ℝ) * (2 : ℝ) ^ g + 1) := by
  intro t ht
  have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have hround : (round t : ℝ) = (⌊t + 1 / 2⌋ : ℝ) := congrArg _ (round_eq t)
  have hlo : t - 1 / 2 < (round t : ℝ) := by linarith [hround, Int.sub_one_lt_floor (t + 1 / 2)]
  have hhi : (round t : ℝ) ≤ t + 1 / 2 := by linarith [hround, Int.floor_le (t + 1 / 2)]
  have hsplit {a b : ℝ} (h : ⌊b / (2 : ℝ) ^ g + 1 / 2⌋ < ⌊a / (2 : ℝ) ^ g + 1 / 2⌋) :
      ∃ j : ℤ, b < ((j : ℝ) - 1 / 2) * (2 : ℝ) ^ g ∧ ((j : ℝ) - 1 / 2) * (2 : ℝ) ^ g ≤ a :=
    ⟨⌊a / (2 : ℝ) ^ g + 1 / 2⌋, (div_lt_iff₀ h2g).mp (by linarith [Int.floor_lt.mp h]),
      (le_div_iff₀ h2g).mp (by linarith [Int.floor_le (a / (2 : ℝ) ^ g + 1 / 2)])⟩
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨j, _, _⟩ := hsplit hlt
    exact Set.mem_iUnion.mpr ⟨j, by linarith, by linarith⟩
  · obtain ⟨j, _, _⟩ := hsplit hgt
    exact Set.mem_iUnion.mpr ⟨j, by linarith, by linarith⟩

/-- At depth `g = 0`, rounding `torusGridGaussian q 0 α` recovers `roundedGaussian q α` exactly. -/
theorem map_roundGridToMod_zero_torusGridGaussian (q : ℕ) [NeZero q] (α : ℝ) :
    (torusGridGaussian q 0 α).map (roundGridToMod q 0) = roundedGaussian q α := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ measurable_from_top, torusGridGaussian, roundedGaussian_toMeasure,
    roundedGaussian_toMeasure, Measure.map_map measurable_from_top (measurable_roundMod _)]
  congr 1
  funext x
  simp only [Function.comp_def, roundMod]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h := roundGridToMod_intCast (q := q) 0 (round (((q * 2 ^ 0 : ℕ) : ℝ) * x))
  simpa only [pow_zero, mul_one, roundMod, mul_div_cancel₀ _ hqR, round_intCast] using h

/-- Regev Lemma 4.3 noise discretization ([Regev2009], Lemma 4.3, p. 31): applying the
`g = 0`-safe rounding map `roundGridToMod q g` to `torusGridGaussian q g α` recovers
`roundedGaussian q α` within half-`L¹` distance `1 / 2 ^ g + 3 / ((q * 2 ^ g) * α)`. -/
theorem closeTo_map_roundGridToMod_torusGridGaussian (q g : ℕ) [NeZero q] {α : ℝ} (hα : 0 < α) :
    CloseTo ((torusGridGaussian q g α).map (roundGridToMod q g))
      (roundedGaussian q α)
      (ENNReal.ofReal (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α))) := by
  let M : ℕ := q * 2 ^ g
  let s : ℝ := (M : ℝ) * α
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos q) (by positivity))
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  set vs : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
  let f₁ : ℝ → ZMod q := fun t => ((⌊(round t : ℝ) / (2 : ℝ) ^ g + 1 / 2⌋ : ℤ) : ZMod q)
  let f₂ : ℝ → ZMod q := fun t => ((⌊t / (2 : ℝ) ^ g + 1 / 2⌋ : ℤ) : ZMod q)
  have hf₁ : Measurable f₁ := (measurable_of_countable _).comp <|
    Int.measurable_floor.comp (((measurable_from_top.comp measurable_round).div_const _).add
      measurable_const)
  have hf₂ : Measurable f₂ := (measurable_of_countable _).comp <|
    Int.measurable_floor.comp ((measurable_id.div_const _).add measurable_const)
  have hμ₁ : ((torusGridGaussian q g α).map (roundGridToMod q g)).toMeasure =
      (gaussianReal 0 vs).map f₁ := by
    rw [← PMF.toMeasure_map _ _ measurable_from_top, torusGridGaussian,
      torusGridGaussian_toMeasure_eq_scaled_round M α, show α * (M : ℝ) = s from mul_comm _ _,
      Measure.map_map (f := fun x : ℝ => ((round x : ℤ) : ZMod M))
        measurable_from_top (by fun_prop)]
    refine congrArg (Measure.map · _) (funext fun t => ?_)
    dsimp only [M, Function.comp_def, f₁]
    rw [roundGridToMod_intCast, roundMod, round_eq,
      show (q : ℝ) * ((round t : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) = (round t : ℝ) / (2 : ℝ) ^ g by
        push_cast
        field_simp [hq, h2g.ne']]
  have hμ₂ : (roundedGaussian q α).toMeasure = (gaussianReal 0 vs).map f₂ := by
    have hvar : NNReal.mk (((M : ℝ)⁻¹) ^ 2) (sq_nonneg _) * vs =
        (α ^ 2 / (2 * Real.pi)).toNNReal := NNReal.coe_injective <| by
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      dsimp only [s]
      field_simp [hM.ne', Real.pi_ne_zero]
    have hgm : (gaussianReal 0 vs).map (fun t : ℝ => t / (M : ℝ)) =
        gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal) := by
      simpa only [div_eq_inv_mul, mul_zero, hvar] using
        gaussianReal_map_const_mul (μ := 0) (v := vs) ((M : ℝ)⁻¹)
    rw [roundedGaussian_toMeasure, ← hgm, Measure.map_map (measurable_roundMod q) (by fun_prop)]
    refine congrArg (Measure.map · _) (funext fun t => ?_)
    dsimp only [M, Function.comp_def, f₂]
    rw [roundMod, round_eq, show (q : ℝ) * (t / (M : ℝ)) = t / (2 : ℝ) ^ g by
      dsimp only [M]
      push_cast
      field_simp [hq, h2g.ne']]
  intro E
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    hμ₁, hμ₂, Measure.map_apply hf₁ MeasurableSet.of_discrete,
    Measure.map_apply hf₂ MeasurableSet.of_discrete]
  have hsub : f₁ ⁻¹' E ⊆ f₂ ⁻¹' E ∪ {t : ℝ | f₁ t ≠ f₂ t} := fun t ht =>
    (eq_or_ne (f₁ t) (f₂ t)).imp (fun h => by simpa only [Set.mem_preimage, h] using ht) id
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans <| add_le_add le_rfl <|
    (measure_mono ((show {t : ℝ | f₁ t ≠ f₂ t} ⊆
        {t : ℝ | ⌊(round t : ℝ) / (2 : ℝ) ^ g + 1 / 2⌋ ≠ ⌊t / (2 : ℝ) ^ g + 1 / 2⌋} from
        fun _ ht hEq => ht (by simp only [f₁, f₂, hEq])).trans
      (round_div_ne_subset_iUnion g))).trans
      (Cslib.ForMathlib.ProbabilityTheory.gaussianReal_iUnion_unitIco_le (mul_pos hM hα) h2g)

/-- Exact algebraic compatibility between `torusGridLWESample` and `discreteLWESample` under
`roundGridToMod q g`: rounding the second coordinate maps any fine-grid noise law `χ` to
`χ.map (roundGridToMod q g)` while preserving the secret `s` identically. -/
theorem map_roundGridToMod_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    (torusGridLWESample q g s χ).map (Prod.map id (roundGridToMod q g)) =
      discreteLWESample q s (χ.map (roundGridToMod q g)) := by
  simp only [torusGridLWESample, discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.map_apply, id_eq, roundGridToMod_liftToGrid_add]

/-- At depth `g = 0`, rounding `torusGridLWESample q 0 s (torusGridGaussian q 0 α)` recovers
`discreteLWESample q s (roundedGaussian q α)` with zero error. -/
theorem map_roundGridToMod_zero_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] (s : ι → ZMod q) (α : ℝ) :
    (torusGridLWESample q 0 s (torusGridGaussian q 0 α)).map (Prod.map id (roundGridToMod q 0)) =
      discreteLWESample q s (roundedGaussian q α) := by
  rw [map_roundGridToMod_torusGridLWESample, map_roundGridToMod_zero_torusGridGaussian]

/-- Single-sample Regev Lemma 4.3 discretization bridge: rounding `torusGridLWESample` via
`roundGridToMod q g` lands within `1 / 2 ^ g + 3 / ((q * 2 ^ g) * α)` of
`discreteLWESample q s (roundedGaussian q α)`. -/
theorem closeTo_map_roundGridToMod_torusGridLWESample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g : ℕ) [NeZero q] (s : ι → ZMod q) {α : ℝ} (hα : 0 < α) :
    CloseTo
      ((torusGridLWESample q g s (torusGridGaussian q g α)).map
        (Prod.map id (roundGridToMod q g)))
      (discreteLWESample q s (roundedGaussian q α))
      (ENNReal.ofReal (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α))) := by
  rw [map_roundGridToMod_torusGridLWESample]
  exact CloseTo.bind_right _ fun a _ =>
    (closeTo_map_roundGridToMod_torusGridGaussian q g hα).map fun e => (a, (∑ i, a i * s i) + e)

/-- `m`-sample Regev Lemma 4.3 discretization bridge on `PMF.pi` with per-sample error
`1 / 2 ^ g + 3 / ((q * 2 ^ g) * α)`. -/
theorem closeTo_map_roundGridToMod_torusGridLWESample_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q g m : ℕ) [NeZero q] (s : ι → ZMod q) {α : ℝ} (hα : 0 < α) :
    CloseTo
      ((Cslib.Probability.PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g α)).map
        (fun X i => Prod.map id (roundGridToMod q g) (X i)))
      (Cslib.Probability.PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q α))
      (ENNReal.ofReal ((m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)))) := by
  rw [← Cslib.Probability.PMF.pi_map]
  refine closeTo_of_dist_le_ofReal <| (Cslib.Probability.PMF.dist_pi_le_sum _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (closeTo_ofReal_iff_dist_le (by positivity)).mp
    (closeTo_map_roundGridToMod_torusGridLWESample q g s hα)
  gcongr

end Lemma43Bridge

/-! ### Part 6: Boundary and Non-Vacuity Witnesses (`n = 0`, `g = 0`, `q = 0`, `q = 2`) -/

-- `q = 0` boundary witness for `val_liftToGrid` (requires no `[NeZero q]`).
private example : (liftToGrid 0 2 (-3 : ZMod 0)).val = 12 := by
  rw [val_liftToGrid]
  decide

-- `g = 0` boundary witness: `roundGridNat` and `roundGridToMod` are exact identities modulo `q`
-- (avoiding the off-by-one bug of `((b + 2 ^ (g - 1)) / 2 ^ g) % q` at `g = 0`).
private example :
    roundGridNat 2 0 0 = 0 ∧ roundGridNat 2 0 1 = 1 ∧ roundGridToMod 5 0 3 = 3 := by
  decide

-- `q = 2, g = 1` half-integer tie wrap-around witness.
private example :
    roundGridNat 2 1 0 = 0 ∧ roundGridNat 2 1 1 = 1 ∧
    roundGridNat 2 1 2 = 1 ∧ roundGridNat 2 1 3 = 0 := by
  decide

-- `n = 0` (`Fin 0`) boundary witness for `shiftTorusGridSample` and `torusGridLWESample`.
private example (q g : ℕ) [NeZero q] (s u : Fin 0 → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    (torusGridLWESample q g s χ).map (shiftTorusGridSample q g u) =
      torusGridLWESample q g (s + u) χ :=
  map_shiftTorusGridSample_torusGridLWESample g s u χ

-- Quantitative non-vacuity witness at `q = 2, g = 10, α = 1 / 2`: Lemma 4.3 per-sample error is
-- strictly below `1 / 200 < 1`.
private example :
    1 / (2 : ℝ) ^ (10 : ℕ) + 3 / (((2 * 2 ^ (10 : ℕ) : ℕ) : ℝ) * (1 / 2 : ℝ)) < 1 / 200 := by
  norm_num

end Cslib.Crypto.LWE.TorusGrid
