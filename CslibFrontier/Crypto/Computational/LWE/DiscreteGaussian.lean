/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.IntBox
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.IntBox
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo.IntBox
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.BoxSmudging
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounded prime-modulus LWE noise, truncated discrete Gaussians, and smudging

Defines `Cslib.Crypto.PrimeLWE.BoundedPrimeNoise`, packaging a bounded-support noise law over
`ZMod (q κ)` together with a uniform strict-PPT sampler (`IsPPTOn`), polynomial centered-magnitude
bound on `ZMod.valMinAbs`, and negligible statistical (`CloseTo`) distance between sampler and law.

Provides two concrete instances:

* `Cslib.Crypto.PrimeLWE.uniformBoxPrimeNoise`: symmetric uniform integer noise on `[-B κ, B κ]`
  embedded in `ZMod (q κ)`, backed by `Cslib.Probability.sampleIntBox` and certified within
  `2 ^ (-κ)` of exact `uniformBox1D (B κ)`.
* `Cslib.Crypto.PrimeLWE.truncatedGaussianPrimeNoise`: truncated 1-D discrete Gaussian noise
  `χ_{s, B}` over `[-B κ, B κ]` embedded in `ZMod (q κ)` with `B κ = (κ + 1) * s κ + 3`, backed by
  the strict-PPT rejection sampler `Cslib.Probability.sampleZ` ([GentryPeikertVaikuntanathan2008],
  Section 4.1) and certified within exponentially decaying statistical distance of the exact
  truncated discrete Gaussian.

Also provides the exact 1-D integer statistical smudging bound `smudging_uniformBox1D_closeTo`,
reusing `CslibFrontier.Probability.StatisticalDistance.BoxSmudging`.

## Main definitions

* `Cslib.Crypto.PrimeLWE.BoundedPrimeNoise`: PPT-samplable bounded-support noise family over
  `ZMod (q κ)`.
* `Cslib.Crypto.PrimeLWE.uniformBoxPrimeNoise`: uniform symmetric interval noise on `[-B κ, B κ]`
  embedded in `ZMod (q κ)`.
* `Cslib.Crypto.PrimeLWE.truncatedDiscreteGaussianInt`: exact 1-D discrete Gaussian conditioned on
  `[-B, B]`.
* `Cslib.Crypto.PrimeLWE.gaussianSampleZInput`: strict-PPT `SampleZInput` schedule for width `s κ`.
* `Cslib.Crypto.PrimeLWE.gaussianTruncBound`: polynomial centered-magnitude bound for
  `sampleZ (gaussianSampleZInput s κ)`.
* `Cslib.Crypto.PrimeLWE.truncatedGaussianPrimeNoise`: certified truncated discrete Gaussian
  `BoundedPrimeNoise` over `ZMod (q κ)`.

## Main results

* `Cslib.Crypto.PrimeLWE.isPPTOn_encZMod_intCast`: any strict-PPT integer sampler reduces modulo a
  binary-polytime nonzero modulus `q` in strict PPT under `PrimeLWE.encZMod`.
* `Cslib.Crypto.PrimeLWE.mem_support_truncatedGaussianSampleInt_le`: exact centered integer support
  bound `z.natAbs ≤ (κ + 1) * s κ + 3` for `sampleZ (gaussianSampleZInput s κ)`.
* `Cslib.Crypto.PrimeLWE.closeTo_truncatedGaussianSampleInt`: exponential `CloseTo` bound between
  `sampleZ (gaussianSampleZInput s κ)` and `truncatedDiscreteGaussianInt`.
* `Cslib.Crypto.PrimeLWE.smudging_uniformBox1D_closeTo`: exact 1-D integer statistical smudging
  bound `B_smudge / (2 * B_large + 1)`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Section 2.
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008], Section 4.1, Lemmas 4.2 and 4.3.
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016], Section 2.4.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability ProbabilityTheory Turing.MultiTapeTM ZLattice Cslib.ForMathlib.ZLattice
open scoped ENNReal NNReal

/-! ### Centered integer reduction and strict-PPT modular projection -/

private theorem natAbs_valMinAbs_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    (ZMod.valMinAbs (z : ZMod q)).natAbs ≤ z.natAbs := by
  have h := ZMod.abs_valMinAbs_intCast_le (q := q) z
  have hcast : (((ZMod.valMinAbs (z : ZMod q)).natAbs : ℤ)) ≤ (z.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact Int.ofNat_le.mp hcast

private theorem encZMod_intCast_eq {q : ℕ} [NeZero q] (z : ℤ) :
    encZMod q (z : ZMod q) = encIntBin (Int.ofNat (z % (q : ℤ)).toNat) := by
  have hq : (0 : ℤ) < q := Int.natCast_pos.mpr (NeZero.pos q)
  have hnonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hq.ne'
  have hval : ((z : ZMod q).val : ℤ) = z % (q : ℤ) := ZMod.val_intCast z
  have hcast : (ZMod.cast (z : ZMod q) : ℤ) = ((z % (q : ℤ)).toNat : ℤ) := by
    rw [ZMod.cast_eq_val, hval, Int.toNat_of_nonneg hnonneg]
  simp only [encZMod, Function.Embedding.coeFn_mk, hcast, Int.ofNat_eq_natCast]

/-- Reducing a strict-PPT integer sampler modulo a binary polynomial-time nonzero modulus schedule
`q` and encoding via `PrimeLWE.encZMod` is uniformly strict PPT. -/
theorem isPPTOn_encZMod_intCast {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat)
    {sampleInt : ℕ → ProbComp ℤ} (hsample : IsPPTOn encUnary encIntBin sampleInt) :
    IsPPTOn encUnary encBits
      (fun κ => encZMod (q κ) <$> ((Int.cast : ℤ → ZMod (q κ)) <$> sampleInt κ)) := by
  have hred : ComputableInPolyTime
      (fun p : ℕ × ℤ => encIntBin (Int.ofNat (p.2 % (q p.1 : ℤ)).toNat))
      (encProd encUnary encIntBin) encBits := by
    have hnat : ComputableInPolyTime
        (fun p : ℕ × ℤ => (p.2 % (q p.1 : ℤ)).toNat)
        (encProd encUnary encIntBin) encNat :=
      ComputableInPolyTime.intBin_emodNat'
        (ComputableInPolyTime.snd encUnary encIntBin)
        (hq.comp (ComputableInPolyTime.fst encUnary encIntBin))
    have hint : ComputableInPolyTime
        (fun p : ℕ × ℤ => Int.ofNat (p.2 % (q p.1 : ℤ)).toNat)
        (encProd encUnary encIntBin) encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp hnat
    exact hint.of_enc_eq fun _ => rfl
  refine (hsample.map_with
      (f := fun κ z => encIntBin (Int.ofNat (z % (q κ : ℤ)).toNat)) hred).congr fun κ => ?_
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encZMod_intCast_eq]

/-! ### Bounded prime-modulus noise specification -/

/-- Specification of a strict-PPT samplable bounded-support noise family over `ZMod (q κ)`:
an exact noise law `law κ`, a uniform strict-PPT sampler `sample κ` (certified on `encZMod (q κ)`),
a polynomially bounded centered-magnitude cap `bound κ` holding on the support of both `law κ` and
`sample κ`, and a negligible total-variation (`CloseTo`) approximation bound `tvErr κ`. -/
structure BoundedPrimeNoise (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] where
  /-- Exact noise law over `ZMod (q κ)`. -/
  law : (κ : ℕ) → PMF (ZMod (q κ))
  /-- Strict-PPT sampler approximating `law`. -/
  sample : (κ : ℕ) → ProbComp (ZMod (q κ))
  /-- Uniform strict-PPT certificate for `sample` under `PrimeLWE.encZMod`. -/
  sample_ppt : IsPPTOn encUnary encBits (fun κ => encZMod (q κ) <$> sample κ)
  /-- Polynomial magnitude bound on centered representatives `ZMod.valMinAbs`. -/
  bound : ℕ → ℕ
  /-- Polynomial growth certificate for `bound`. -/
  bound_poly : PolynomiallyBounded bound
  /-- Every element in `(law κ).support` has centered magnitude at most `bound κ`. -/
  support_bounded : ∀ κ (x : ZMod (q κ)), x ∈ (law κ).support →
    (ZMod.valMinAbs x).natAbs ≤ bound κ
  /-- Every element in `(ProbComp.eval (sample κ)).support` has centered magnitude at most
  `bound κ`. -/
  sample_support_bounded : ∀ κ (x : ZMod (q κ)), x ∈ (ProbComp.eval (sample κ)).support →
    (ZMod.valMinAbs x).natAbs ≤ bound κ
  /-- Negligible total-variation error schedule between `sample` and `law`. -/
  tvErr : ℕ → ℝ≥0
  /-- Negligibility of `tvErr`. -/
  tvErr_negligible : Negligible tvErr
  /-- Statistical closeness between `ProbComp.eval (sample κ)` and `law κ`. -/
  sample_closeTo : ∀ κ, CloseTo (ProbComp.eval (sample κ)) (law κ) (tvErr κ)

/-! ### Uniform symmetric interval noise over `[-B κ, B κ]` -/

private def uniformBoxSampleWidth (B : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (2 * B κ + 1).size + κ

private theorem closeTo_sampleIntBox_uniformBox1D_inv_two_pow (B κ : ℕ) :
    CloseTo (ProbComp.eval (sampleIntBox B ((2 * B + 1).size + κ))) (uniformBox1D B)
      (((2 : ℝ≥0) ^ κ)⁻¹ : ℝ≥0) := by
  have h1 := (closeTo_uniformBox1D_sampleIntBox B ((2 * B + 1).size + κ)).symm
  refine h1.mono ?_
  have hlt : (2 * B + 1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (2 * B + 1).size := by
    have hnat : 2 * B + 1 ≤ 2 ^ (2 * B + 1).size := (Nat.lt_size_self (2 * B + 1)).le
    exact_mod_cast hnat
  have hne0 : (2 : ℝ≥0∞) ^ (2 * B + 1).size ≠ 0 := pow_ne_zero _ (by norm_num)
  have hneTop : (2 : ℝ≥0∞) ^ (2 * B + 1).size ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hdiv : ((2 * B + 1 : ℝ≥0∞) / 2 ^ ((2 * B + 1).size + κ)) ≤
      (1 : ℝ≥0∞) / 2 ^ κ := by
    rw [pow_add, mul_comm ((2 : ℝ≥0∞) ^ (2 * B + 1).size),
      ← ENNReal.mul_div_mul_right 1 (2 ^ κ) hne0 hneTop, one_mul]
    exact ENNReal.div_le_div_right hlt _
  simpa only [one_div, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
    ENNReal.coe_ofNat] using hdiv

/-- Symmetric uniform integer noise over `[-B κ, B κ]` embedded in `ZMod (q κ)`, backed by
`Cslib.Probability.sampleIntBox` with statistical distance at most `2 ^ (-κ)` from exact
`uniformBox1D (B κ)`. -/
noncomputable def uniformBoxPrimeNoise (q B : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hB_comp : ComputableInPolyTime B encUnary encNat)
    (hB_poly : PolynomiallyBounded B) : BoundedPrimeNoise q where
  law κ := (uniformBox1D (B κ)).map (Int.cast : ℤ → ZMod (q κ))
  sample κ := (Int.cast : ℤ → ZMod (q κ)) <$> sampleIntBox (B κ) (uniformBoxSampleWidth B κ)
  sample_ppt := by
    have hwidth : ComputableInPolyTime (uniformBoxSampleWidth B) encUnary encUnary := by
      unfold uniformBoxSampleWidth
      have h2B1 : ComputableInPolyTime (fun κ => 2 * B κ + 1) encUnary encNat := by polytime
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.binary_size.comp h2B1) ComputableInPolyTime.id'
    exact isPPTOn_encZMod_intCast hq (isPPTOn_sampleIntBox hB_comp hwidth)
  bound := B
  bound_poly := hB_poly
  support_bounded κ x hx := by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hbox : z.natAbs ≤ B κ := by
      have ⟨hlo, hhi⟩ : -(B κ : ℤ) ≤ z ∧ z ≤ B κ := by simpa [uniformBox1D] using hz
      omega
    exact (natAbs_valMinAbs_intCast_le z).trans hbox
  sample_support_bounded κ x hx := by
    rw [ProbComp.eval_map] at hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have habs := abs_le.mp (abs_le_of_mem_support_sampleIntBox hz)
    exact (natAbs_valMinAbs_intCast_le z).trans (by omega)
  tvErr κ := ((2 : ℝ≥0) ^ κ)⁻¹
  tvErr_negligible := negligible_inv_two_pow
  sample_closeTo κ := by
    rw [ProbComp.eval_map]
    exact (closeTo_sampleIntBox_uniformBox1D_inv_two_pow (B κ) κ).map _

@[simp, scoped grind =]
theorem uniformBoxPrimeNoise_law (q B : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hB_comp : ComputableInPolyTime B encUnary encNat)
    (hB_poly : PolynomiallyBounded B) (κ : ℕ) :
    (uniformBoxPrimeNoise q B hq hB_comp hB_poly).law κ =
      (uniformBox1D (B κ)).map (Int.cast : ℤ → ZMod (q κ)) := by rfl

@[simp, scoped grind =]
theorem uniformBoxPrimeNoise_bound (q B : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hB_comp : ComputableInPolyTime B encUnary encNat)
    (hB_poly : PolynomiallyBounded B) (κ : ℕ) :
    (uniformBoxPrimeNoise q B hq hB_comp hB_poly).bound κ = B κ := by rfl

@[simp, scoped grind =]
theorem uniformBoxPrimeNoise_tvErr (q B : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hB_comp : ComputableInPolyTime B encUnary encNat)
    (hB_poly : PolynomiallyBounded B) (κ : ℕ) :
    (uniformBoxPrimeNoise q B hq hB_comp hB_poly).tvErr κ = ((2 : ℝ≥0) ^ κ)⁻¹ := by rfl

/-! ### Truncated 1-D discrete Gaussian noise over `ZMod (q κ)` -/

private theorem zero_mem_support_discreteGaussianInt (s : ℝ) (hs : 0 < s) :
    (0 : ℤ) ∈ (discreteGaussianInt s hs 0).support := by
  rw [PMF.mem_support_iff, discreteGaussianInt_apply]
  have hw : 0 < gaussianWeight s (((0 : ℤ) : ℝ) - 0) := gaussianWeight_pos s _
  exact ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr hw).ne', ENNReal.ofReal_ne_top⟩

/-- Exact 1-D centered discrete Gaussian `D_{ℤ, s}` conditioned on the symmetric interval
`[-B, B] ∩ ℤ`. -/
noncomputable def truncatedDiscreteGaussianInt (s : ℝ) (hs : 0 < s) (B : ℕ) : PMF ℤ :=
  (discreteGaussianInt s hs 0).filter {z : ℤ | z.natAbs ≤ B}
    ⟨0, Nat.zero_le B, zero_mem_support_discreteGaussianInt s hs⟩

/-- Every element in the support of `truncatedDiscreteGaussianInt s hs B` has magnitude at most
`B`. -/
theorem natAbs_le_of_mem_support_truncatedDiscreteGaussianInt {s : ℝ} {hs : 0 < s} {B : ℕ}
    {z : ℤ} (hz : z ∈ (truncatedDiscreteGaussianInt s hs B).support) :
    z.natAbs ≤ B :=
  ((PMF.mem_support_filter_iff _).mp hz).1

/-- Strict-PPT `SampleZInput` parameter schedule for sampling a centered 1-D discrete Gaussian of
integer width `s κ ≥ 1` with tail cutoff `κ + 1`, dyadic precision `2 * κ + 8`, and trial cap
`16 * (2 * (κ + 1) + 6) * (κ + 1)`. -/
@[expose] def gaussianSampleZInput (s : ℕ → ℕ) (κ : ℕ) : SampleZInput where
  sSq := ((s κ : ℚ) ^ 2)
  center := 0
  tail := κ + 1
  prec := 2 * κ + 8
  maxTrials := 16 * (2 * (κ + 1) + 6) * (κ + 1)

/-- Explicit polynomial centered-magnitude bound `(κ + 1) * s κ + 3` for
`sampleZ (gaussianSampleZInput s κ)`. -/
@[expose] def gaussianTruncBound (s : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (κ + 1) * s κ + 3

/-- Every integer output of `sampleZ (gaussianSampleZInput s κ)` has magnitude at most
`gaussianTruncBound s κ`. -/
theorem mem_support_truncatedGaussianSampleInt_le {s : ℕ → ℕ} (κ : ℕ) (hs : 1 ≤ s κ)
    {z : ℤ} (hz : z ∈ (ProbComp.eval (sampleZ (gaussianSampleZInput s κ))).support) :
    z.natAbs ≤ gaussianTruncBound s κ := by
  have hsSq : (0 : ℚ) < (gaussianSampleZInput s κ).sSq := by
    simp only [gaussianSampleZInput]
    have hpos : (0 : ℚ) < s κ := Nat.cast_pos.mpr hs
    positivity
  have hreal := mem_support_sampleZ_abs_sub_le (gaussianSampleZInput s κ) hsSq hz
  simp only [gaussianSampleZInput, Rat.cast_zero, sub_zero, Rat.cast_pow, Rat.cast_natCast,
    Real.sqrt_sq (Nat.cast_nonneg (s κ))] at hreal
  have hcast : ((z.natAbs : ℕ) : ℝ) ≤ ((gaussianTruncBound s κ : ℕ) : ℝ) := by
    have habs : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    simpa only [gaussianTruncBound, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using hreal
  exact_mod_cast hcast

private theorem gaussian_prec_sufficient (κ : ℕ) :
    8 * (2 * (κ + 1) + 6) ≤ 2 ^ (2 * κ + 8) := by
  induction κ with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 8) = 4 * 2 ^ (2 * k + 8) := by
      rw [show 2 * (k + 1) + 8 = (2 * k + 8) + 2 by omega, pow_add]
      ring
    omega

private theorem gaussian_prec_err_le_inv_two_pow (κ : ℕ) :
    (8 * ((κ + 1 : ℕ) : ℝ) + 24) / (2 : ℝ) ^ (2 * κ + 8) ≤ (1 / 2 : ℝ) ^ κ := by
  have hnum : 8 * (κ + 1) + 24 ≤ 2 ^ (κ + 8) := by
    induction κ with
    | zero => norm_num
    | succ k ih =>
      have hpow : 2 ^ (k + 1 + 8) = 2 * 2 ^ (k + 8) := by
        rw [show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ']
      omega
  have hnumR : (8 * ((κ + 1 : ℕ) : ℝ) + 24) ≤ (2 : ℝ) ^ (κ + 8) := by exact_mod_cast hnum
  have hpow : (2 : ℝ) ^ (2 * κ + 8) = (2 : ℝ) ^ (κ + 8) * (2 : ℝ) ^ κ := by
    rw [← pow_add, show κ + 8 + κ = 2 * κ + 8 by omega]
  rw [hpow, one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) κ]

private theorem closeTo_discreteGaussianInt_truncated {s : ℕ → ℕ} (κ : ℕ) (hs : 1 ≤ s κ) :
    CloseTo (discreteGaussianInt (s κ) (Nat.cast_pos.mpr hs) 0)
      (truncatedDiscreteGaussianInt (s κ) (Nat.cast_pos.mpr hs) (gaussianTruncBound s κ))
      (ENNReal.ofReal ((1 + 1 / 2) / (1 - 1 / 2) *
        (2 * Real.exp (-Real.pi * ((κ + 1 : ℕ) : ℝ) ^ 2)))) := by
  have hs_pos : (0 : ℝ) < s κ := Nat.cast_pos.mpr hs
  have hs1 : (1 : ℝ) ≤ s κ := by exact_mod_cast hs
  have hdual := gaussianMass_dual_intLatticeReal_sub_one_le_half hs1
  have htail := ZLattice.discreteGaussian_real_abs_sub_ge_le_of_dual_mass_le intLatticeReal
    (s κ) hs_pos 0 (Nat.cast_nonneg (κ + 1)) (1 / 2) (by norm_num) hdual
  refine closeTo_self_filter_of_le _ _ _ ?_
  rw [discreteGaussianInt_eq_map, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono fun z hz => ?_).trans htail
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
  have hgt : ((gaussianTruncBound s κ : ℕ) : ℝ) < |(intLatticeRealEquiv.symm z : ℝ)| := by
    have habs : ((intLatticeRealEquiv.symm z).natAbs : ℝ) =
        |(intLatticeRealEquiv.symm z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← habs]
    exact_mod_cast hz
  rw [sub_zero, ← coe_intLatticeRealEquiv_symm]
  simp only [gaussianTruncBound, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hgt ⊢
  linarith

/-- Concrete exponential `CloseTo` bound between the strict-PPT sampler
`sampleZ (gaussianSampleZInput s κ)` and the exact truncated discrete Gaussian
`truncatedDiscreteGaussianInt (s κ) _ (gaussianTruncBound s κ)`. -/
theorem closeTo_truncatedGaussianSampleInt {s : ℕ → ℕ} (κ : ℕ) (hs : 1 ≤ s κ) :
    CloseTo (ProbComp.eval (sampleZ (gaussianSampleZInput s κ)))
      (truncatedDiscreteGaussianInt (s κ) (Nat.cast_pos.mpr hs) (gaussianTruncBound s κ))
      ((8 : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  have hs1 : (1 : ℝ) ≤ s κ := by exact_mod_cast hs
  have hsSq : (0 : ℚ) < (gaussianSampleZInput s κ).sSq := by
    have hpos : (0 : ℚ) < s κ := Nat.cast_pos.mpr hs
    simp only [gaussianSampleZInput]
    positivity
  have hsqrt : Real.sqrt (((gaussianSampleZInput s κ).sSq : ℚ) : ℝ) = (s κ : ℝ) := by
    simp [gaussianSampleZInput, Real.sqrt_sq (Nat.cast_nonneg (s κ))]
  have hsample := closeTo_eval_sampleZ_discreteGaussian (gaussianSampleZInput s κ) hsSq
    (hsqrt.symm ▸ hs1) (Nat.succ_pos κ) (by norm_num) le_rfl
    (hsqrt.symm ▸ gaussianMass_dual_intLatticeReal_sub_one_le_half hs1)
    (gaussian_prec_sufficient κ)
  have hdg : discreteGaussianInt (Real.sqrt (((gaussianSampleZInput s κ).sSq : ℚ) : ℝ))
      (by positivity) ((gaussianSampleZInput s κ).center : ℝ) =
      discreteGaussianInt (s κ) (Nat.cast_pos.mpr hs) 0 := by
    have hc : ((gaussianSampleZInput s κ).center : ℝ) = 0 := by simp [gaussianSampleZInput]
    rw [hc]
    congr 1
  rw [hdg] at hsample
  simp only [gaussianSampleZInput] at hsample
  refine (hsample.trans (closeTo_discreteGaussianInt_truncated κ hs)).mono ?_
  have h1' : (1 - 1 / (16 * (2 * ((κ + 1 : ℕ) : ℝ) + 6))) ^
      (16 * (2 * (κ + 1) + 6) * (κ + 1)) ≤ (1 / 2 : ℝ) ^ (κ + 1) :=
    (Real.one_sub_pow_le_exp (c := ((κ + 1 : ℕ) : ℝ))
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (κ + 1)]) (by positivity))
      (le_of_eq (by push_cast; field_simp))).trans (Real.exp_le_half_pow (κ + 1) le_rfl)
  have hsum :
      ((1 - 1 / (16 * (2 * ((κ + 1 : ℕ) : ℝ) + 6))) ^ (16 * (2 * (κ + 1) + 6) * (κ + 1)) +
        (8 * ((κ + 1 : ℕ) : ℝ) + 24) / 2 ^ (2 * κ + 8) +
        (1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.exp (-Real.pi * ((κ + 1 : ℕ) : ℝ) ^ 2))) +
        (1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.exp (-Real.pi * ((κ + 1 : ℕ) : ℝ) ^ 2)) ≤
      (8 : ℝ) / (2 : ℝ) ^ κ := by
    have h2 := gaussian_prec_err_le_inv_two_pow κ
    have h3 : Real.exp (-Real.pi * ((κ + 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ (κ + 1) :=
      Real.exp_le_half_pow (κ + 1) (by
        have hk1 : (1 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos κ
        nlinarith [Real.pi_gt_three])
    have hhalf : (1 / 2 : ℝ) ^ (κ + 1) = (1 / 2) * (1 / 2 : ℝ) ^ κ := by rw [pow_succ']
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ κ := by positivity
    have h8 : (8 : ℝ) / (2 : ℝ) ^ κ = 8 * (1 / 2 : ℝ) ^ κ := by
      rw [one_div, inv_pow]
      ring
    rw [show (1 + 1 / 2 : ℝ) / (1 - 1 / 2) = 3 by norm_num, h8]
    linarith [h1', h2, h3, hhalf, hpow_nn]
  have hbase := sampleZ_rejectBase_nonneg (κ + 1)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hcoe : ((((8 : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞)) =
      ENNReal.ofReal ((8 : ℝ) / (2 : ℝ) ^ κ) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  rw [hcoe]
  exact ENNReal.ofReal_le_ofReal hsum

private theorem computableInPolyTime_gaussianSampleZInput {s : ℕ → ℕ}
    (hs_comp : ComputableInPolyTime s encUnary encNat) :
    ComputableInPolyTime (gaussianSampleZInput s) encUnary SampleZInput.enc := by
  have hsSq : ComputableInPolyTime (fun κ => ((s κ : ℚ) ^ 2)) encUnary encRat := by
    have hsRat : ComputableInPolyTime (fun κ => (s κ : ℚ)) encUnary encRat :=
      ComputableInPolyTime.rat_natCast.comp hs_comp
    exact (ComputableInPolyTime.rat_mul' hsRat hsRat).of_enc_eq fun κ =>
      congrArg encRat (sq (s κ : ℚ))
  have hcenter : ComputableInPolyTime (fun _ : ℕ => (0 : ℚ)) encUnary encRat :=
    ComputableInPolyTime.const 0
  have htail : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by polytime
  have hprec : ComputableInPolyTime (fun κ : ℕ => 2 * κ + 8) encUnary encUnary := by polytime
  have htrials : ComputableInPolyTime
      (fun κ : ℕ => 16 * (2 * (κ + 1) + 6) * (κ + 1)) encUnary encUnary := by polytime
  exact SampleZInput.enc_mk_polyTime hsSq hcenter htail hprec htrials

/-- Certified truncated 1-D discrete Gaussian noise family over `ZMod (q κ)` with integer width
`s κ ≥ 1`, support radius `gaussianTruncBound s κ = (κ + 1) * s κ + 3`, strict-PPT sampler
`sampleZ (gaussianSampleZInput s κ)` reduced modulo `q κ`, and statistical distance at most
`8 / 2 ^ κ` from the exact truncated discrete Gaussian. -/
noncomputable def truncatedGaussianPrimeNoise (q s : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hs_pos : ∀ κ, 1 ≤ s κ)
    (hs_comp : ComputableInPolyTime s encUnary encNat)
    (hs_poly : PolynomiallyBounded s) : BoundedPrimeNoise q where
  law κ := (truncatedDiscreteGaussianInt (s κ) (Nat.cast_pos.mpr (hs_pos κ))
    (gaussianTruncBound s κ)).map (Int.cast : ℤ → ZMod (q κ))
  sample κ := (Int.cast : ℤ → ZMod (q κ)) <$> sampleZ (gaussianSampleZInput s κ)
  sample_ppt :=
    isPPTOn_encZMod_intCast hq
      (isPPTOn_sampleZ.preprocess (computableInPolyTime_gaussianSampleZInput hs_comp))
  bound := gaussianTruncBound s
  bound_poly := by
    unfold gaussianTruncBound
    fun_prop
  support_bounded κ x hx := by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact (natAbs_valMinAbs_intCast_le z).trans
      (natAbs_le_of_mem_support_truncatedDiscreteGaussianInt hz)
  sample_support_bounded κ x hx := by
    rw [ProbComp.eval_map] at hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact (natAbs_valMinAbs_intCast_le z).trans
      (mem_support_truncatedGaussianSampleInt_le κ (hs_pos κ) hz)
  tvErr κ := (8 : ℝ≥0) / (2 : ℝ≥0) ^ κ
  tvErr_negligible := negligible_const_div_two_pow 8
  sample_closeTo κ := by
    rw [ProbComp.eval_map]
    exact (closeTo_truncatedGaussianSampleInt κ (hs_pos κ)).map _

@[simp, scoped grind =]
theorem truncatedGaussianPrimeNoise_law (q s : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hs_pos : ∀ κ, 1 ≤ s κ)
    (hs_comp : ComputableInPolyTime s encUnary encNat)
    (hs_poly : PolynomiallyBounded s) (κ : ℕ) :
    (truncatedGaussianPrimeNoise q s hq hs_pos hs_comp hs_poly).law κ =
      (truncatedDiscreteGaussianInt (s κ) (Nat.cast_pos.mpr (hs_pos κ))
        (gaussianTruncBound s κ)).map (Int.cast : ℤ → ZMod (q κ)) := by rfl

@[simp, scoped grind =]
theorem truncatedGaussianPrimeNoise_bound (q s : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hs_pos : ∀ κ, 1 ≤ s κ)
    (hs_comp : ComputableInPolyTime s encUnary encNat)
    (hs_poly : PolynomiallyBounded s) (κ : ℕ) :
    (truncatedGaussianPrimeNoise q s hq hs_pos hs_comp hs_poly).bound κ =
      (κ + 1) * s κ + 3 := by rfl

@[simp, scoped grind =]
theorem truncatedGaussianPrimeNoise_tvErr (q s : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (hs_pos : ∀ κ, 1 ≤ s κ)
    (hs_comp : ComputableInPolyTime s encUnary encNat)
    (hs_poly : PolynomiallyBounded s) (κ : ℕ) :
    (truncatedGaussianPrimeNoise q s hq hs_pos hs_comp hs_poly).tvErr κ =
      (8 : ℝ≥0) / (2 : ℝ≥0) ^ κ := by rfl

/-! ### Exact statistical smudging lemmas over `ℤ` and `ZMod q` -/

private theorem uniformBox1D_eq_eval_sampleBox_unit (B : ℕ) :
    uniformBox1D B = (ProbComp.eval (sampleBox Unit B)).map (fun f => f ()) := by
  have h1 : uniformBox1D B =
      (PMF.uniformOfFintype (ZMod (2 * B + 1))).map (fun r => ((r.val : ℤ) - B)) := by
    rw [← uniformOfFintype_zmod_map_boxShift B]
    rfl
  rw [h1, sampleBox, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  let e : (Unit → ZMod (2 * B + 1)) ≃ ZMod (2 * B + 1) := Equiv.funUnique Unit (ZMod (2 * B + 1))
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

/-- **Exact 1-D integer smudging lemma**: adding any fixed shift `β : ℤ` with `β.natAbs ≤ B_smudge`
to the uniform distribution on `[-B_large, B_large]` incurs statistical distance at most
`B_smudge / (2 * B_large + 1)`. -/
theorem smudging_uniformBox1D_closeTo (B_large B_smudge : ℕ) (β : ℤ)
    (hβ : β.natAbs ≤ B_smudge) :
    CloseTo ((uniformBox1D B_large).map (· + β)) (uniformBox1D B_large)
      ((B_smudge : ℝ≥0) / (2 * B_large + 1 : ℝ≥0) : ℝ≥0) := by
  have h := (smudging_closeTo (ι := Unit) B_large (fun _ => β) (fun _ => hβ)).map (fun f => f ())
  rw [PMF.map_comp] at h
  have hl : (ProbComp.eval (sampleBox Unit B_large)).map ((fun f : Unit → ℤ => f ()) ∘
      (· + fun _ => β)) = (uniformBox1D B_large).map (· + β) := by
    rw [uniformBox1D_eq_eval_sampleBox_unit, PMF.map_comp]
    rfl
  rw [hl, ← uniformBox1D_eq_eval_sampleBox_unit] at h
  simpa only [Fintype.card_unique, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using h

end Cslib.Crypto.PrimeLWE
