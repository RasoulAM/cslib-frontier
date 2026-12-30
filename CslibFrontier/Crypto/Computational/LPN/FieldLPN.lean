/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.SubExp
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Large-field primal LPN over `ZMod p` and multi-secret batching

Formalizes the large-field Learning Parity with Noise (LPN) assumption over `ZMod p` with
Bernoulli sparse noise `D_r(p)` ([JainLinSahai2021], Definition 2.3, p. 6; background in
[BoyleCouteauGilboaIshaiKohlScholl2019], Section 3.3, Definition 6, p. 15), together with a
uniform strict-PPT dyadic/rational noise sampler and multi-secret batching corollaries reusing the
noise-parametric matrix-secret reduction in `CslibFrontier.Crypto.Computational.LWE.SubExp`.

1. **Bernoulli sparse field noise `bernoulliFieldNoise p r hr`:** outputs `0 : ZMod p` with
   probability `1 - r` and a uniform element of `ZMod p` with probability `r`.
2. **Strict-PPT dyadic and rational samplers (`sampleDyadicBernoulli`,
   `sampleBernoulliFieldNoiseNat`, `sampleRationalFieldNoiseNat`):** certified `IsPPTOn` samplers
   whose induced `ZMod p` distributions are within explicit total-variation (`CloseTo`) bounds of
   `bernoulliFieldNoise p r hr` (exact coin law for dyadic rates `a / 2 ^ b`, exact PMF equality
   at `p = 2`, and negligible TV distance for arbitrary real or rational rates).
3. **Sub-exponential primal LPN (`SubExpFieldLPNWithRate`, `SubExpFieldLPN`):** reuses
   `PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble` with `bernoulliFieldNoise`, specialized
   to sparse rate `lpnRate (ℓ κ) δ = (ℓ κ) ^ (-δ)` (`0 < δ < 1`) in `SubExpFieldLPN`.
4. **Multi-secret batching (`SubExpFieldLPNWithRate.multiSecret`, `SubExpFieldLPN.multiSecret`):**
   specializes `PrimeLWE.subExp_matrixSecret` to Bernoulli sparse noise, lifting single-secret
   primal LPN to `k`-secret `PrimeLWE.matrixRealEnsemble` vs `PrimeLWE.matrixUniformEnsemble` for
   every polynomially bounded batch size `k`.

## Main definitions

* `Cslib.Crypto.FieldLPN.bernoulliFieldNoise`: Bernoulli sparse noise `D_r(p)` over `ZMod p`.
* `Cslib.Crypto.FieldLPN.lpnRate`: sparse error rate `Real.toNNReal ((ℓ : ℝ) ^ (-δ))`.
* `Cslib.Crypto.FieldLPN.sampleDyadicBernoulli`: exact strict-PPT dyadic Bernoulli coin sampler.
* `Cslib.Crypto.FieldLPN.sampleBernoulliFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.sampleRationalFieldNoiseNat`: strict-PPT dyadic and rational samplers
  approximating `bernoulliFieldNoise`.
* `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate`, `Cslib.Crypto.FieldLPN.SubExpFieldLPN`:
  sub-exponential primal LPN assumptions over `ZMod (p κ)`.

## Main results

* `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_zero`, `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_one`,
  `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_apply_zero`,
  `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_apply_of_ne_zero`: noise normalization and masses.
* `Cslib.Crypto.FieldLPN.lpnRate_le_one`, `Cslib.Crypto.FieldLPN.lpnRate_zero`,
  `Cslib.Crypto.FieldLPN.lpnRate_one`, `Cslib.Crypto.FieldLPN.lpnRate_lt_one`: rate bounds.
* `Cslib.Crypto.FieldLPN.eval_sampleDyadicBernoulli_eq_coin`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleDyadicBernoulli`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleBernoulliFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleRationalFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_dyadic`,
  `Cslib.Crypto.FieldLPN.eval_sampleBernoulliFieldNoise_dyadic_two`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_rational`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_real`: PPT and TV-distance bounds.
* `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.nonuniformlyIndistinguishable`,
  `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.computationallyIndistinguishable`: standard-model
  implications of sub-exponential LPN.
* `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.multiSecret`,
  `Cslib.Crypto.FieldLPN.SubExpFieldLPN.multiSecret`: sub-exponential `k`-secret batching
  corollaries on `PrimeLWE.matrixRealEnsemble` and `PrimeLWE.matrixUniformEnsemble`.

## Relation to the source

Definition 2.3 of [JainLinSahai2021] (`arXiv:2008.09317v1`, Section 2, p. 6; Theorem 5.5, p. 23)
writes row vectors `(A, s * A + e)` with `A ∈ ZMod p ^ (ℓ × n)`, `s ∈ ZMod p ^ (1 × ℓ)`, and
`e ← D_r(p) ^ (1 × n)`, taking `r = ℓ ^ (-δ)` (`0 < δ < 1`) and `n = ℓ ^ c` (`c > 1`). Reusing
`PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble` transposes `A` to `n × ℓ` and serializes the
augmented matrix `[A *ᵥ s + e | A]` via `PrimeLWE.encMatrix`, which is bijectively equivalent.
Adversaries are non-uniform De Morgan circuits in the integer-root sub-exponential model
`SubExpCircuitIndistinguishable` (`m ^ d ≤ κ`, size `2 ^ m`, advantage `≤ (2 ^ m)⁻¹`), and `p` is
an arbitrary prime schedule rather than bundling an efficient prime generator inside the assumption.
Degenerate parameter regimes (`n κ = 0`, `r κ = 1`, or `ℓ κ = 1` where `lpnRate 1 δ = 1`) make the
real and uniform ensembles identical.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 2 (Definition 2.3,
  p. 6) and Section 5 (Theorem 5.5, p. 23).
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, Section 3.3 (Definition 6, p. 15 of HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.FieldLPN

open Cslib Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open scoped NNReal ENNReal unitInterval

/-! ### 1. Bernoulli sparse field noise `D_r(p)` -/

/-- Sparse Bernoulli-uniform noise `D_r(p)` over `ZMod p` ([JainLinSahai2021], Definition 2.3,
p. 6): outputs `0` with probability `1 - r`, and a uniformly random element of `ZMod p` with
probability `r`. -/
@[expose] noncomputable def bernoulliFieldNoise (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1) :
    PMF (ZMod p) :=
  (Probability.PMF.coin ⟨(r : ℝ), r.coe_nonneg, NNReal.coe_le_one.mpr hr⟩).bind fun b =>
    if b then PMF.uniformOfFintype (ZMod p) else PMF.pure 0

/-- At rate `r = 0`, `bernoulliFieldNoise` is the point mass at `0`. -/
@[simp, scoped grind =]
theorem bernoulliFieldNoise_zero (p : ℕ) [NeZero p] :
    bernoulliFieldNoise p 0 zero_le_one = PMF.pure 0 := by
  ext x
  simp [bernoulliFieldNoise, Probability.PMF.coin_apply]

/-- At rate `r = 1`, `bernoulliFieldNoise` is the uniform distribution on `ZMod p`. -/
@[simp, scoped grind =]
theorem bernoulliFieldNoise_one (p : ℕ) [NeZero p] :
    bernoulliFieldNoise p 1 le_rfl = PMF.uniformOfFintype (ZMod p) := by
  ext x
  simp [bernoulliFieldNoise, Probability.PMF.coin_apply]

/-- Real-valued probability mass of `0` under `bernoulliFieldNoise p r hr`: `(1 - r) + r / p`. -/
theorem bernoulliFieldNoise_apply_zero (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1) :
    (bernoulliFieldNoise p r hr 0).toReal = (1 - (r : ℝ)) + (r : ℝ) / p := by
  have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr (NNReal.coe_le_one.mpr hr)
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [bernoulliFieldNoise, PMF.bind_apply, tsum_bool, Probability.PMF.coin_apply,
    ↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply_self,
    mul_one]
  ennreal_to_real
  rw [div_eq_mul_inv]

/-- Real-valued probability mass of any nonzero element under `bernoulliFieldNoise p r hr`:
`r / p`. -/
theorem bernoulliFieldNoise_apply_of_ne_zero (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (bernoulliFieldNoise p r hr x).toReal = (r : ℝ) / p := by
  simp only [bernoulliFieldNoise, PMF.bind_apply, tsum_bool, Probability.PMF.coin_apply,
    ↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, ZMod.card,
    PMF.pure_apply_of_ne _ _ hx, mul_zero, zero_add]
  ennreal_to_real
  rw [div_eq_mul_inv]

/-- Sparse Bernoulli LPN rate `ℓ ^ (-δ)` cast to `ℝ≥0` ([JainLinSahai2021], Definition 2.3,
p. 6). For `ℓ = 0` and `δ > 0`, `Real.zero_rpow` evaluates to `0` (noiseless). -/
@[expose] noncomputable def lpnRate (ℓ : ℕ) (δ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((ℓ : ℝ) ^ (-δ))

/-- For every `ℓ : ℕ` and `δ ≥ 0`, `lpnRate ℓ δ ≤ 1`. -/
theorem lpnRate_le_one (ℓ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : lpnRate ℓ δ ≤ 1 := by
  rw [lpnRate, Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simp
    · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hδpos.ne')]
      norm_num
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hℓ) (neg_nonpos.mpr hδ)

scoped grind_pattern lpnRate_le_one => lpnRate ℓ δ

/-- At dimension `ℓ = 0` and any `δ > 0`, `lpnRate 0 δ = 0`. -/
@[simp, scoped grind =]
theorem lpnRate_zero {δ : ℝ} (hδ : 0 < δ) : lpnRate 0 δ = 0 := by
  simp [lpnRate, Real.zero_rpow (neg_ne_zero.mpr hδ.ne')]

/-- At dimension `ℓ = 1`, `lpnRate 1 δ = 1`. -/
@[simp, scoped grind =]
theorem lpnRate_one (δ : ℝ) : lpnRate 1 δ = 1 := by
  simp [lpnRate]

/-- For `ℓ ≥ 2` and `δ > 0`, `lpnRate ℓ δ < 1`. -/
theorem lpnRate_lt_one {ℓ : ℕ} {δ : ℝ} (hℓ : 2 ≤ ℓ) (hδ : 0 < δ) : lpnRate ℓ δ < 1 := by
  rw [lpnRate, ← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_lt_zero.mpr hδ)

/-! ### 2. Strict-PPT dyadic and rational noise samplers -/

/-- Exact dyadic Bernoulli coin sampler using `coinBits` fair bits: draws a uniform `coinBits`-bit
natural number `x < 2 ^ coinBits` and returns `decide (x < num)`. -/
@[expose] noncomputable def sampleDyadicBernoulli (coinBits num : ℕ) : ProbComp Bool := do
  let x ← sampleBinaryNat coinBits
  return decide (x < num)

/-- When `num ≤ 2 ^ coinBits`, `sampleDyadicBernoulli coinBits num` realizes the exact Bernoulli
coin with probability `num / 2 ^ coinBits` and zero statistical error. -/
theorem eval_sampleDyadicBernoulli_eq_coin {coinBits num : ℕ} (h : num ≤ 2 ^ coinBits) :
    ProbComp.eval (sampleDyadicBernoulli coinBits num) =
      Probability.PMF.coin
        ⟨(num : ℝ) / (2 : ℝ) ^ coinBits, by positivity,
          (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩ := by
  have htrue : ProbComp.eval (sampleDyadicBernoulli coinBits num) true =
      ENNReal.ofReal ((num : ℝ) / (2 : ℝ) ^ coinBits) := by
    simp only [sampleDyadicBernoulli, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleBinaryNat, PMF.bind_map, Function.comp_def]
    change ((PMF.uniformOfFintype (Fin (2 ^ coinBits))).map
        fun x : Fin (2 ^ coinBits) => decide (x.val < num)) true = _
    rw [uniformFin_decide_lt, Nat.min_eq_right h,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  ext b
  cases b
  · have hsum := PMF.tsum_coe (ProbComp.eval (sampleDyadicBernoulli coinBits num))
    rw [tsum_bool, htrue] at hsum
    have hfalse : ProbComp.eval (sampleDyadicBernoulli coinBits num) false =
        1 - ENNReal.ofReal ((num : ℝ) / (2 : ℝ) ^ coinBits) :=
      ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum
    rw [hfalse, Probability.PMF.coin_apply]
    simp only [Bool.false_eq_true, ↓reduceIte,
      ENNReal.ofReal_sub 1 (by positivity : (0 : ℝ) ≤ (num : ℝ) / (2 : ℝ) ^ coinBits),
      ENNReal.ofReal_one]
  · simp [htrue, Probability.PMF.coin_apply]

/-- Strict-PPT sampler approximating `bernoulliFieldNoise p (num / 2 ^ coinBits)`: flips the
exact dyadic coin `sampleDyadicBernoulli coinBits num`, returning an approximately uniform residue
`sampleModNat modWidth p` on `true` and `0` on `false`. -/
@[expose] noncomputable def sampleBernoulliFieldNoiseNat
    (coinBits num modWidth p : ℕ) : ProbComp ℕ := do
  let active ← sampleDyadicBernoulli coinBits num
  if active then sampleModNat modWidth p else pure 0

/-- Strict-PPT sampler approximating `bernoulliFieldNoise p (num / den)` for an arbitrary rational
rate `num / den` (`num ≤ den`, `0 < den`) by rounding to `coinBits`-bit dyadic precision
`a = (num * 2 ^ coinBits) / den` and calling `sampleBernoulliFieldNoiseNat`. When
`den = 2 ^ coinBits`, `a = num` identically. -/
@[expose] noncomputable def sampleRationalFieldNoiseNat
    (coinBits num den modWidth p : ℕ) : ProbComp ℕ :=
  sampleBernoulliFieldNoiseNat coinBits ((num * 2 ^ coinBits) / den) modWidth p

/-- `sampleDyadicBernoulli` is uniform strict PPT for unary `coinBits` and binary `num`. -/
@[program_certificate]
theorem isPPTOn_sampleDyadicBernoulli {α : Type} {input : α ↪ List Bool}
    {coinBits num : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat) :
    IsPPTOn input encBool (fun a => sampleDyadicBernoulli (coinBits a) (num a)) := by
  unfold sampleDyadicBernoulli
  realize_ppt

/-- `sampleBernoulliFieldNoiseNat` is uniform strict PPT for unary `coinBits`, `modWidth` and
binary `num`, `p` (supporting exponentially large prime moduli `p`). -/
@[program_certificate]
theorem isPPTOn_sampleBernoulliFieldNoiseNat {α : Type} {input : α ↪ List Bool}
    {coinBits num modWidth p : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat)
    (hwidth : ComputableInPolyTime modWidth input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input encNat
      (fun a => sampleBernoulliFieldNoiseNat (coinBits a) (num a) (modWidth a) (p a)) := by
  have hmod : IsPPTOn (encProd input encBool) encNat
      (fun q => sampleModNat (modWidth q.1) (p q.1)) :=
    isPPTOn_sampleModNat (by polytime) (by polytime)
  unfold sampleBernoulliFieldNoiseNat
  realize_ppt

/-- `sampleRationalFieldNoiseNat` is uniform strict PPT for unary `coinBits`, `modWidth` and
binary `num`, `den`, `p`. -/
@[program_certificate]
theorem isPPTOn_sampleRationalFieldNoiseNat {α : Type} {input : α ↪ List Bool}
    {coinBits num den modWidth p : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat)
    (hden : ComputableInPolyTime den input encNat)
    (hwidth : ComputableInPolyTime modWidth input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input encNat
      (fun a => sampleRationalFieldNoiseNat (coinBits a) (num a) (den a) (modWidth a) (p a)) := by
  unfold sampleRationalFieldNoiseNat
  realize_ppt

private theorem eval_sampleBernoulliFieldNoiseNat_map {coinBits num modWidth p : ℕ}
    (hnum : num ≤ 2 ^ coinBits) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    (ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth p)).map
        (Nat.cast : ℕ → ZMod p) =
      (Probability.PMF.coin ⟨(r : ℝ), r.coe_nonneg, NNReal.coe_le_one.mpr hr⟩).bind fun b =>
        if b then (ProbComp.eval (sampleModNat modWidth p)).map (Nat.cast : ℕ → ZMod p)
        else PMF.pure 0 := by
  intro r hr
  simp only [sampleBernoulliFieldNoiseNat, ProbComp.eval_bind, PMF.map_bind,
    eval_sampleDyadicBernoulli_eq_coin hnum]
  refine congrArg₂ PMF.bind (congrArg Probability.PMF.coin (Subtype.ext (by simp [r]))) ?_
  funext b
  cases b <;> simp

/-- **Exact dyadic coin TV bound:** when `r = num / 2 ^ coinBits` (`num ≤ 2 ^ coinBits`),
`sampleBernoulliFieldNoiseNat` cast into `ZMod p` is within statistical distance `p / 2 ^ modWidth`
of `bernoulliFieldNoise p r hr` (zero coin-rounding error). -/
theorem closeTo_bernoulliFieldNoise_of_dyadic {coinBits num modWidth p : ℕ} [NeZero p]
    (hnum : num ≤ 2 ^ coinBits) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    CloseTo
      ((ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((p : ℝ≥0) / 2 ^ modWidth : ℝ≥0)) := by
  intro r hr
  have hcoe : (((p : ℝ≥0) / 2 ^ modWidth : ℝ≥0) : ℝ≥0∞) = (p : ℝ≥0∞) / 2 ^ modWidth := by
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  rw [hcoe, eval_sampleBernoulliFieldNoiseNat_map hnum, bernoulliFieldNoise]
  refine CloseTo.bind_right _ fun b _ => ?_
  cases b
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_uniform_sampleModNat modWidth p).symm

/-- **Exact PMF equality for dyadic rates over `ZMod 2`:** when `p = 2`, `1 ≤ modWidth`, and
`num ≤ 2 ^ coinBits`, `sampleBernoulliFieldNoiseNat` realizes `bernoulliFieldNoise 2` with zero
statistical error. -/
theorem eval_sampleBernoulliFieldNoise_dyadic_two {coinBits num modWidth : ℕ}
    (hnum : num ≤ 2 ^ coinBits) (hw : 1 ≤ modWidth) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    (ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth 2)).map
        (Nat.cast : ℕ → ZMod 2) =
      bernoulliFieldNoise 2 r hr := by
  intro r hr
  have hmod2 :
      (ProbComp.eval (sampleModNat modWidth 2)).map (Nat.cast : ℕ → ZMod 2) =
        PMF.uniformOfFintype (ZMod 2) := by
    rw [eval_sampleModNat, PMF.map_comp]
    let φ : ZMod (2 ^ modWidth) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
    have : NeZero (2 ^ modWidth) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
    let e : Fin (2 ^ modWidth) ≃ ZMod (2 ^ modWidth) :=
      { toFun := fun x => (x.val : ZMod (2 ^ modWidth))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hfin :
        (PMF.uniformOfFintype (Fin (2 ^ modWidth))).map
            ((Nat.cast : ℕ → ZMod 2) ∘ fun x : Fin (2 ^ modWidth) => x.val % 2) =
          (PMF.uniformOfFintype (ZMod (2 ^ modWidth))).map φ := by
      relabel_uniform e with x
      simp only [Function.comp_def, ZMod.natCast_mod, φ, e, Equiv.coe_fn_mk, map_natCast]
    rw [hfin]
    exact Probability.PMF.uniformOfFintype_map_addHom φ.toAddMonoidHom (ZMod.ringHom_surjective φ)
  rw [eval_sampleBernoulliFieldNoiseNat_map hnum, bernoulliFieldNoise, hmod2]

/-- **General real-rate TV bound:** rounding any rate `r ≤ 1` to `a = ⌊(r : ℝ) * 2 ^ coinBits⌋₊`
and sampling residues with `modWidth = p.size + prec` yields a distribution within statistical
distance `1 / 2 ^ coinBits + 1 / 2 ^ prec` of `bernoulliFieldNoise p r hr`. -/
theorem closeTo_bernoulliFieldNoise_of_real {coinBits prec p : ℕ} [NeZero p]
    {r : ℝ≥0} (hr : r ≤ 1) :
    CloseTo
      ((ProbComp.eval
        (sampleBernoulliFieldNoiseNat coinBits ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊
          (p.size + prec) p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0)) := by
  have hcoe : ((((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 2 ^ coinBits + 1 / 2 ^ prec := by
    rw [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hcoe]
  let a : ℕ := ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊
  have ha : a ≤ 2 ^ coinBits := Nat.floor_le_of_le <| by
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ coinBits := by positivity
    simpa [Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (NNReal.coe_le_one.mpr hr) hpow
  let rA : ℝ≥0 := (a : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
  have hrA : rA ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  have hstep1 :
      CloseTo
        ((ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits a (p.size + prec) p)).map
          (Nat.cast : ℕ → ZMod p))
        (bernoulliFieldNoise p rA hrA)
        ((1 : ℝ≥0∞) / 2 ^ prec) := by
    rw [eval_sampleBernoulliFieldNoiseNat_map ha, bernoulliFieldNoise]
    refine CloseTo.bind_right _ fun b _ => ?_
    cases b
    · exact (CloseTo.refl _).mono bot_le
    · exact (closeTo_uniform_sampleModNat_residue p prec).symm
  have hdiff : |(rA : ℝ) - r| ≤ 1 / (2 : ℝ) ^ coinBits := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ coinBits := by positivity
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ coinBits)
    have hlt := Nat.lt_floor_add_one ((r : ℝ) * (2 : ℝ) ^ coinBits)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr <| by
      simpa [rA, div_le_iff₀ hpos] using hfl), sub_le_iff_le_add]
    dsimp only [rA]
    push_cast
    rw [← add_div, le_div_iff₀ hpos]
    linarith
  have hstep2 : CloseTo (bernoulliFieldNoise p rA hrA) (bernoulliFieldNoise p r hr)
      ((1 : ℝ≥0∞) / 2 ^ coinBits) := by
    have h1 : ENNReal.ofReal (1 / (2 : ℝ) ^ coinBits) = (1 : ℝ≥0∞) / 2 ^ coinBits := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [← h1]
    exact (closeTo_of_dist_le_ofReal <| by
      rw [Probability.PMF.dist_bool, Probability.PMF.coin_apply_toReal,
        Probability.PMF.coin_apply_toReal]
      simpa using hdiff).bind_left _
  rw [add_comm ((1 : ℝ≥0∞) / 2 ^ coinBits)]
  exact hstep1.trans hstep2

/-- **Rational-rate TV bound:** for `num ≤ den` and `0 < den`, `sampleRationalFieldNoiseNat` at
`modWidth = p.size + prec` is within statistical distance `1 / 2 ^ coinBits + 1 / 2 ^ prec` of
`bernoulliFieldNoise p (num / den)`. -/
theorem closeTo_bernoulliFieldNoise_of_rational {coinBits num den prec p : ℕ} [NeZero p]
    (hden : 0 < den) (hnum : num ≤ den) :
    let r : ℝ≥0 := (num : ℝ≥0) / (den : ℝ≥0)
    have hr : r ≤ 1 := (div_le_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hnum)
    CloseTo
      ((ProbComp.eval (sampleRationalFieldNoiseNat coinBits num den (p.size + prec) p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0)) := by
  intro r hr
  have hfl : (num * 2 ^ coinBits) / den = ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊ := by
    have hpos : (0 : ℝ) < den := by exact_mod_cast hden
    have heq : (r : ℝ) * (2 : ℝ) ^ coinBits = ((num * 2 ^ coinBits : ℕ) : ℝ) / (den : ℝ) := by
      dsimp only [r]
      push_cast
      ring
    rw [heq]
    symm
    exact (Nat.floor_eq_iff (by positivity)).mpr
      ⟨(le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self (num * 2 ^ coinBits) den),
        (div_lt_iff₀ hpos).mpr
          (by exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hden)⟩
  simpa only [sampleRationalFieldNoiseNat, hfl] using
    closeTo_bernoulliFieldNoise_of_real (coinBits := coinBits) (prec := prec) (p := p) hr

/-! ### 3. Sub-exponential large-field primal LPN (`SubExpFieldLPN`) and multi-secret batching -/

/-- **Sub-exponential primal LPN over `ZMod (p κ)` with noise-rate schedule `r`**
([JainLinSahai2021], Definition 2.3, p. 6; background in
[BoyleCouteauGilboaIshaiKohlScholl2019], Section 3.3, Definition 6, p. 15):
for polynomially bounded secret dimension `ℓ`, sample count `n`, prime modulus `p`, and Bernoulli
error rate `r κ ≤ 1`, the encoded primal LPN ensemble `PrimeLWE.realEnsemble ℓ n p` with noise
`bernoulliFieldNoise (p κ) (r κ)` is sub-exponentially indistinguishable against De Morgan circuits
from `PrimeLWE.uniformEnsemble ℓ n p` at some polynomially bounded word width `w`.

Deviations from [JainLinSahai2021] Definition 2.3:
* Transposes `A ∈ ZMod p ^ (ℓ × n)` to `n × ℓ` and serializes `[A *ᵥ s + e | A]` via
  `PrimeLWE.encMatrix` (bijectively equivalent to `(A, s * A + e)`).
* Uses the integer-root De Morgan circuit model `SubExpCircuitIndistinguishable` (`m ^ d ≤ κ`,
  size `2 ^ m`, error `≤ (2 ^ m)⁻¹`).
* Allows an arbitrary prime schedule `p` rather than bundling a PPT prime generator.
* Degenerate parameter regimes `n κ = 0` or `r κ = 1` make the real and uniform ensembles
  identical. -/
@[expose] def SubExpFieldLPNWithRate (p ℓ n : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (r : ℕ → ℝ≥0) (hr : ∀ κ, r κ ≤ 1) : Prop :=
  PolynomiallyBounded ℓ ∧ PolynomiallyBounded n ∧
  ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
    SubExpCircuitIndistinguishable w
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p)

/-- **Sub-exponential primal LPN over `ZMod (p κ)` at sparse rate `ℓ ^ (-δ)`**
([JainLinSahai2021], Definition 2.3, p. 6, and Theorem 5.5, p. 23):
specializes `SubExpFieldLPNWithRate` to `0 < δ < 1` and `r κ = lpnRate (ℓ κ) δ = (ℓ κ) ^ (-δ)`.
Degenerate parameter regimes `n κ = 0` or `ℓ κ = 1` (where `lpnRate 1 δ = 1`) make the real and
uniform ensembles identical. -/
@[expose] def SubExpFieldLPN (p ℓ n : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))] (δ : ℝ) : Prop :=
  ∃ hpos : 0 < δ, δ < 1 ∧
    SubExpFieldLPNWithRate p ℓ n (fun κ => lpnRate (ℓ κ) δ)
      (fun κ => lpnRate_le_one (ℓ κ) hpos.le)

/-- Forget the sparse-rate formula to view `SubExpFieldLPN` as `SubExpFieldLPNWithRate`. -/
theorem SubExpFieldLPN.toWithRate {p ℓ n : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))] {δ : ℝ}
    (h : SubExpFieldLPN p ℓ n δ) :
    SubExpFieldLPNWithRate p ℓ n (fun κ => lpnRate (ℓ κ) δ)
      (fun κ => lpnRate_le_one (ℓ κ) h.1.le) :=
  h.2.2

/-- `SubExpFieldLPNWithRate` implies non-uniform (`P/poly`) indistinguishability. -/
theorem SubExpFieldLPNWithRate.nonuniformlyIndistinguishable {p ℓ n : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (h : SubExpFieldLPNWithRate p ℓ n r hr) :
    NonuniformlyIndistinguishable
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p) := by
  obtain ⟨-, -, w, hw, hsec⟩ := h
  exact hsec.nonuniformlyIndistinguishable hw

/-- `SubExpFieldLPNWithRate` implies uniform strict-PPT computational indistinguishability. -/
theorem SubExpFieldLPNWithRate.computationallyIndistinguishable {p ℓ n : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (h : SubExpFieldLPNWithRate p ℓ n r hr) :
    ComputationallyIndistinguishable
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p) :=
  h.nonuniformlyIndistinguishable.computationallyIndistinguishable

/-- **Sub-exponential `k`-secret batching reduction for `SubExpFieldLPNWithRate`:**
for every polynomially bounded batch-size schedule `k : ℕ → ℕ`, sub-exponential single-secret
primal LPN over `ZMod (p κ)` implies sub-exponential `k`-secret matrix-secret LPN
(`PrimeLWE.matrixRealEnsemble` vs `PrimeLWE.matrixUniformEnsemble`). -/
theorem SubExpFieldLPNWithRate.multiSecret {p ℓ n k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (hLPN : SubExpFieldLPNWithRate p ℓ n r hr) (hk : PolynomiallyBounded k) :
    ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
      SubExpCircuitIndistinguishable w
        (PrimeLWE.matrixRealEnsemble ℓ n k p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
        (PrimeLWE.matrixUniformEnsemble ℓ n k p) := by
  obtain ⟨hℓ, hn, w₁, hw₁, _, hsec⟩ := hLPN
  obtain ⟨hwOut, hmat⟩ := PrimeLWE.subExp_matrixSecret hℓ hn hk hw₁ hsec
  exact ⟨_, hwOut, hmat.subExp⟩

/-- **Sub-exponential `k`-secret batching reduction for `SubExpFieldLPN`:**
for every polynomially bounded batch-size schedule `k : ℕ → ℕ`, `SubExpFieldLPN p ℓ n δ` implies
sub-exponential `k`-secret matrix-secret LPN over `ZMod (p κ)` at sparse rate `(ℓ κ) ^ (-δ)`. -/
theorem SubExpFieldLPN.multiSecret {p ℓ n k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))] {δ : ℝ}
    (hLPN : SubExpFieldLPN p ℓ n δ) (hk : PolynomiallyBounded k) :
    ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
      SubExpCircuitIndistinguishable w
        (PrimeLWE.matrixRealEnsemble ℓ n k p fun κ =>
          bernoulliFieldNoise (p κ) (lpnRate (ℓ κ) δ) (lpnRate_le_one (ℓ κ) hLPN.1.le))
        (PrimeLWE.matrixUniformEnsemble ℓ n k p) :=
  hLPN.toWithRate.multiSecret hk

end Cslib.Crypto.FieldLPN
