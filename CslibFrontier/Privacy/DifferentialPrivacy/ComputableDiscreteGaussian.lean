/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict-PPT computable 1-D discrete Gaussian differential privacy mechanism

This module bridges the finite-parameter strict probabilistic polynomial-time (`IsPPTOn`) 1-D
discrete Gaussian sampler `Cslib.Probability.sampleZ`
(`CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D`) with the ideal discrete Gaussian
zCDP and sub-Gaussian tail bounds (`CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian`).

For an integer-valued query `q : D → ℤ`, rational squared width `sSq : ℚ`, tail-cutoff multiplier
`tail : ℕ`, dyadic acceptance-coin precision `prec : ℕ`, and trial cap `maxTrials : ℕ`, the
mechanism `computableDiscreteGaussian q sSq tail prec maxTrials` draws centered noise via
`sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩` and outputs `q x + Z`. Although
`computableDiscreteGaussian` is `noncomputable` in Lean's logic (inheriting `ProbComp`'s `PMF`
distribution semantics), all three operational properties are proved on this exact named `ProbComp`
mechanism:

1. **Uniform strict-PPT computability** (`isPPTOn_computableDiscreteGaussian`): whenever the query
   value `q` (`encIntBin`), squared width `sSq` (`encRat`), and unary parameters `tail`, `prec`,
   `maxTrials` (`encUnary`) are polynomial-time computable functions of the encoded input,
   `fun a => computableDiscreteGaussian q (sSq a) (tail a) (prec a) (maxTrials a) a` is uniformly
   strict-PPT (`IsPPTOn`). Fixed-parameter instances specialize via `ComputableInPolyTime.const`.
2. **Explicit approximate DP via TV-slack transfer**
   (`differentiallyPrivate_computableDiscreteGaussian`): for `1 ≤ sSq`,
   `8 * (2 * tail + 6) ≤ 2 ^ prec`, sensitivity `Δ`, and any `ε : ℝ`, combining
   `closeTo_eval_sampleZ_discreteGaussian` (using the 1-D dual-mass bound
   `ρ_{1/√sSq}(ℤ* \ {0}) ≤ 1 / 2` for `1 ≤ sSq`, and handling `tail = 0` directly from
   `sampleZTVSlack ≥ 6 ≥ 1`), the ideal `(π Δ² / sSq)`-zCDP guarantee of `discreteGaussian`,
   `ZeroConcentratedDP.differentiallyPrivate_sharp`, and `DifferentiallyPrivate.of_closeTo` yields
   `(ε, zcdpDelta (π Δ² / sSq) ε + (1 + exp ε) * sampleZTVSlack tail prec maxTrials)`-DP.
3. **Explicit accuracy and support bounds**
   (`toOuterMeasure_eval_computableDiscreteGaussian_abs_sub_le`,
   `mem_support_eval_computableDiscreteGaussian_abs_sub_le`): transferring the sub-Gaussian tail
   bound of `discreteGaussian` across `CloseTo` gives
   `Pr[r ≤ |y - q x|] ≤ 2 exp (-π r² / sSq) + sampleZTVSlack tail prec maxTrials` for all `0 ≤ r`,
   alongside the deterministic worst-case support bound `|y - q x| ≤ tail * √sSq + 3` for `0 < sSq`.

Finally, an **impossibility / separation theorem** shows why finite-trial PPT samplers
intrinsically require additive TV slack: for any finite-support noise `ν : PMF ℤ` (and in
particular `sampleZ` for every `sSq : ℚ`, via `ProbComp.eval_support_finite`), whenever adjacent
datasets `x, y` satisfy `q x ≠ q y`, the shifted supports are not nested, so `renyiDiv α = ⊤` for
all `1 < α` (`renyiDiv_addNoise_eq_top_of_finite_support`) and the mechanism satisfies neither
pure `(ε, 0)`-DP (`not_differentiallyPrivate_zero_computableDiscreteGaussian`), nor `(α, τ)`-RDP
(via `eval_computableDiscreteGaussian` and
`not_renyiDifferentiallyPrivate_addNoise_of_finite_support`), nor `ρ`-zCDP
(`not_zeroConcentratedDP_computableDiscreteGaussian`) for any parameters. Achieving exact zCDP or
pure DP requires unbounded-support (e.g., Las Vegas) sampling.

## Main definitions

* `Cslib.Privacy.computableDiscreteGaussian`: strict-PPT 1-D discrete Gaussian `ProbComp ℤ`
  mechanism releasing `q x + Z` with `Z ← sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩`.
* `Cslib.Privacy.sampleZTVSlack`: explicit three-term total-variation slack between `sampleZ` and
  `ZLattice.discreteGaussianInt` for `1 ≤ sSq`.

## Main results

* `Cslib.Privacy.isPPTOn_computableDiscreteGaussian`: uniform strict-PPT certificate (`IsPPTOn`)
  for `computableDiscreteGaussian` across polynomial-time scaling query and sampler parameters.
* `Cslib.Privacy.closeTo_eval_computableDiscreteGaussian`: explicit `CloseTo` bound against
  `ZLattice.discreteGaussianInt (√sSq) _ (q x)`.
* `Cslib.Privacy.differentiallyPrivate_computableDiscreteGaussian`: explicit
  `(ε, zcdpDelta (π Δ² / sSq) ε + (1 + exp ε) * sampleZTVSlack)`-DP guarantee via the sharp
  zCDP-to-DP conversion and TV-slack transfer.
* `Cslib.Privacy.toOuterMeasure_eval_computableDiscreteGaussian_abs_sub_le`,
  `Cslib.Privacy.mem_support_eval_computableDiscreteGaussian_abs_sub_le`: sub-Gaussian tail + TV
  slack accuracy bound and deterministic support bound.
* `Cslib.Privacy.renyiDiv_addNoise_eq_top_of_finite_support`,
  `Cslib.Privacy.not_differentiallyPrivate_zero_addNoise_of_finite_support`,
  `Cslib.Privacy.not_renyiDifferentiallyPrivate_addNoise_of_finite_support`,
  `Cslib.Privacy.not_differentiallyPrivate_zero_computableDiscreteGaussian`,
  `Cslib.Privacy.not_zeroConcentratedDP_computableDiscreteGaussian`: separation showing that
  finite-support additive noise (and `computableDiscreteGaussian` in particular) cannot achieve
  exact pure DP, RDP, or zCDP on any query distinguishing an adjacent pair.

## References

* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020] (ideal discrete Gaussian zCDP and tails via
  `CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian`)
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008] (finite-parameter capped-trial
  1-D sampler `sampleZ` via `CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D`)
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section Mechanism

/-- Finite-parameter computable 1-D discrete Gaussian mechanism releasing `q x + Z`, where `Z` is
drawn from the strict-PPT capped-trial 1-D discrete Gaussian sampler `Cslib.Probability.sampleZ`
at squared width `sSq`, center `0`, tail-cutoff multiplier `tail`, dyadic coin precision `prec`,
and trial cap `maxTrials`.

Like `ProbComp` and `sampleZ`, this definition is `noncomputable` in Lean's logic; its uniform
strict-PPT computability across polynomial-time scaling query and sampler parameters is certified
by `isPPTOn_computableDiscreteGaussian`. -/
@[expose] noncomputable def computableDiscreteGaussian {D : Type*} (q : D → ℤ) (sSq : ℚ)
    (tail prec maxTrials : ℕ) (x : D) : ProbComp ℤ :=
  (q x + ·) <$> Probability.sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩

/-- Output distribution of `computableDiscreteGaussian`: additive noise using the law of
`sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩`. -/
theorem eval_computableDiscreteGaussian {D : Type*} (q : D → ℤ) (sSq : ℚ)
    (tail prec maxTrials : ℕ) (x : D) :
    ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x) =
      addNoise q (ProbComp.eval (Probability.sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩)) x := by
  rw [computableDiscreteGaussian, ProbComp.eval_map, addNoise_eq_map]

/-- Explicit three-term total-variation slack between `sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩`
and `ZLattice.discreteGaussianInt (√sSq) _ 0` when `1 ≤ sSq` and `8 * (2 * tail + 6) ≤ 2 ^ prec`,
specializing `Cslib.Probability.closeTo_eval_sampleZ_discreteGaussian` at the 1-D dual-mass bound
`ρ_{1/√sSq}(ℤ* \ {0}) ≤ 1 / 2` (for `1 ≤ sSq`). -/
@[expose] noncomputable def sampleZTVSlack (tail prec maxTrials : ℕ) : ℝ :=
  (1 - 1 / (16 * (2 * (tail : ℝ) + 6))) ^ maxTrials
    + (8 * (tail : ℝ) + 24) / (2 : ℝ) ^ prec
    + 6 * Real.exp (-Real.pi * (tail : ℝ) ^ 2)

/-- `sampleZTVSlack` is nonnegative for all parameters. -/
theorem sampleZTVSlack_nonneg (tail prec maxTrials : ℕ) :
    0 ≤ sampleZTVSlack tail prec maxTrials := by
  have hbase := Probability.sampleZ_rejectBase_nonneg tail
  unfold sampleZTVSlack
  positivity

/-- **Uniform strict-PPT certificate** for `computableDiscreteGaussian`: whenever the query value
`q` (`encIntBin`), squared width `sSq` (`encRat`), and unary parameters `tail`, `prec`, and
`maxTrials` (`encUnary`) are polynomial-time computable functions of an encoded input `a : α`, the
parameterized mechanism
`fun a => computableDiscreteGaussian q (sSq a) (tail a) (prec a) (maxTrials a) a` is uniformly
strict-PPT (`IsPPTOn`). Fixed-parameter instances specialize via `ComputableInPolyTime.const`. -/
theorem isPPTOn_computableDiscreteGaussian {α : Type} {encIn : α ↪ List Bool}
    {q : α → ℤ} {sSq : α → ℚ} {tail prec maxTrials : α → ℕ}
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q encIn Turing.MultiTapeTM.encIntBin)
    (hsSq : Turing.MultiTapeTM.ComputableInPolyTime sSq encIn Turing.MultiTapeTM.encRat)
    (htail : Turing.MultiTapeTM.ComputableInPolyTime tail encIn Turing.MultiTapeTM.encUnary)
    (hprec : Turing.MultiTapeTM.ComputableInPolyTime prec encIn Turing.MultiTapeTM.encUnary)
    (hmaxTrials :
      Turing.MultiTapeTM.ComputableInPolyTime maxTrials encIn Turing.MultiTapeTM.encUnary) :
    Probability.IsPPTOn encIn Turing.MultiTapeTM.encIntBin
      (fun a => computableDiscreteGaussian q (sSq a) (tail a) (prec a) (maxTrials a) a) := by
  have hprep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α => ({ sSq := sSq a, center := 0, tail := tail a,
                       prec := prec a, maxTrials := maxTrials a } : Probability.SampleZInput))
      encIn Probability.SampleZInput.enc :=
    Probability.SampleZInput.enc_mk_polyTime hsSq
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0) htail hprec hmaxTrials
  exact (Probability.isPPTOn_sampleZ.preprocess hprep).map_with (by polytime)

/-- **Deterministic support bound** for `computableDiscreteGaussian`: for `0 < sSq`, every
supported output `y` lies within `tail * √sSq + 3` of `q x`. -/
theorem mem_support_eval_computableDiscreteGaussian_abs_sub_le {D : Type*} (q : D → ℤ) {sSq : ℚ}
    (hsSq : 0 < sSq) (tail prec maxTrials : ℕ) {x : D} {y : ℤ}
    (hy : y ∈ (ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)).support) :
    |(y : ℝ) - (q x : ℝ)| ≤ (tail : ℝ) * Real.sqrt (sSq : ℝ) + 3 := by
  rw [eval_computableDiscreteGaussian, addNoise_eq_map, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have h := Probability.mem_support_sampleZ_abs_sub_le ⟨sSq, 0, tail, prec, maxTrials⟩ hsSq hz
  simpa only [Int.cast_add, add_sub_cancel_left, Rat.cast_zero, sub_zero] using h

private theorem sigma_of_sSq_pos {sSq : ℚ} (hsSq : 0 < sSq) :
    0 < Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi) :=
  div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) (Real.sqrt_pos.mpr (by positivity))

private theorem sigma_of_sSq_mul_sqrt_two_pi (sSq : ℚ) :
    Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) =
      Real.sqrt (sSq : ℝ) :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem two_mul_sigma_of_sSq_sq {sSq : ℚ} (hsSq : 0 < sSq) :
    2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2 = (sSq : ℝ) / Real.pi := by
  have hsSqR : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq
  rw [div_pow, Real.sq_sqrt hsSqR.le, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne']

private theorem discreteGaussian_of_sSq_eq {sSq : ℚ} (hsSq : 0 < sSq) (μ : ℝ) :
    discreteGaussian (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) (sigma_of_sSq_pos hsSq) μ =
      ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) μ := by
  rw [discreteGaussian_eq_discreteGaussianInt]
  congr 1
  exact sigma_of_sSq_mul_sqrt_two_pi sSq

private theorem addNoise_discreteGaussian_of_sSq_eq {D : Type*} (q : D → ℤ) {sSq : ℚ}
    (hsSq : 0 < sSq) (x : D) :
    addNoise q
        (discreteGaussian (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi))
          (sigma_of_sSq_pos hsSq) 0) x =
      ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) (q x : ℝ) := by
  rw [addNoise_discreteGaussian, discreteGaussian_of_sSq_eq hsSq]

/-- **Statistical-distance (`CloseTo`) bound** for `computableDiscreteGaussian` against the ideal
1-D discrete Gaussian `ZLattice.discreteGaussianInt (√sSq) _ (q x)` for `1 ≤ sSq` and
`8 * (2 * tail + 6) ≤ 2 ^ prec` (all `tail : ℕ`; at `tail = 0` the slack is at least `6 ≥ 1`). -/
theorem closeTo_eval_computableDiscreteGaussian {D : Type*} (q : D → ℤ) {sSq : ℚ}
    {tail prec : ℕ} (maxTrials : ℕ) (hsSq : (1 : ℚ) ≤ sSq)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) (x : D) :
    Probability.CloseTo
      (ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x))
      (ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast zero_lt_one.trans_le hsSq)) (q x : ℝ))
      (ENNReal.ofReal (sampleZTVSlack tail prec maxTrials)) := by
  rcases Nat.eq_zero_or_pos tail with rfl | ht
  · intro E
    have h1 : (1 : ℝ) ≤ sampleZTVSlack 0 prec maxTrials := by
      have hbase := Probability.sampleZ_rejectBase_nonneg 0
      unfold sampleZTVSlack
      have hterm1 : 0 ≤ (1 - 1 / (16 * (2 * ((0 : ℕ) : ℝ) + 6))) ^ maxTrials :=
        pow_nonneg (by simpa only [Nat.cast_zero] using hbase) _
      have hterm2 : 0 ≤ (8 * ((0 : ℕ) : ℝ) + 24) / (2 : ℝ) ^ prec := by positivity
      simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at *
      linarith
    exact (Probability.PMF.toOuterMeasure_le_one _ E).trans
      ((ENNReal.one_le_ofReal.mpr h1).trans le_add_self)
  have hsSqPos : 0 < sSq := zero_lt_one.trans_le hsSq
  have hsSqR1 : (1 : ℝ) ≤ (sSq : ℝ) := by exact_mod_cast hsSq
  have hs1 : 1 ≤ Real.sqrt (sSq : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsSqR1
  have hsz := Probability.closeTo_eval_sampleZ_discreteGaussian ⟨sSq, 0, tail, prec, maxTrials⟩
    hsSqPos hs1 ht (ε := 1 / 2) (by norm_num) le_rfl
    (Cslib.ForMathlib.ZLattice.gaussianMass_dual_intLatticeReal_sub_one_le_half hs1) hprec
  have hshift :
      (ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast hsSqPos)) 0).map (q x + ·) =
      ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast hsSqPos)) (q x : ℝ) := by
    rw [← discreteGaussian_of_sSq_eq hsSqPos 0, ← addNoise_eq_map,
      addNoise_discreteGaussian_of_sSq_eq q hsSqPos x]
  rw [eval_computableDiscreteGaussian, addNoise_eq_map, ← hshift]
  have hmap := hsz.map (q x + ·)
  simp only [Rat.cast_zero] at hmap
  refine hmap.mono (le_of_eq (congrArg ENNReal.ofReal ?_))
  unfold sampleZTVSlack
  ring

/-- **Approximate `(ε, δ)`-differential privacy** of `computableDiscreteGaussian` via zCDP and
total-variation slack transfer: for `1 ≤ sSq`, `8 * (2 * tail + 6) ≤ 2 ^ prec`, a query
`q : D → ℤ` of sensitivity `Δ` relative to an arbitrary adjacency `Adj`, and any `ε : ℝ`, the
mechanism is `(ε, zcdpDelta (π Δ² / sSq) ε + (1 + exp ε) · sampleZTVSlack tail prec maxTrials)`-DP.
-/
theorem differentiallyPrivate_computableDiscreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ : ℝ} {sSq : ℚ} {tail prec : ℕ} (maxTrials : ℕ)
    (hsSq : (1 : ℚ) ≤ sSq) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) (ε : ℝ) :
    DifferentiallyPrivate Adj
      (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x))
      ε
      (zcdpDelta (Real.pi * Δ ^ 2 / (sSq : ℝ)) ε +
        (1 + ENNReal.ofReal (Real.exp ε)) *
          ENNReal.ofReal (sampleZTVSlack tail prec maxTrials)) := by
  have hsSqPos : 0 < sSq := zero_lt_one.trans_le hsSq
  have hzcdp := zeroConcentratedDP_addNoise_discreteGaussian (sigma_of_sSq_pos hsSqPos) hq
  have hρ : Δ ^ 2 / (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2) =
      Real.pi * Δ ^ 2 / (sSq : ℝ) := by
    have hsSqR : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSqPos
    rw [two_mul_sigma_of_sSq_sq hsSqPos]
    field_simp [hsSqR.ne', Real.pi_pos.ne']
  rw [hρ] at hzcdp
  refine (hzcdp.differentiallyPrivate_sharp ε).of_closeTo fun x => ?_
  rw [addNoise_discreteGaussian_of_sSq_eq q hsSqPos x]
  exact closeTo_eval_computableDiscreteGaussian q maxTrials hsSq hprec x

/-- **Two-sided accuracy / tail bound** for `computableDiscreteGaussian`: for `1 ≤ sSq`,
`8 * (2 * tail + 6) ≤ 2 ^ prec`, and `0 ≤ r`, the additive error `|y - q x|` is at least `r` with
probability at most `2 exp (-π r² / sSq) + sampleZTVSlack tail prec maxTrials`. -/
theorem toOuterMeasure_eval_computableDiscreteGaussian_abs_sub_le {D : Type*}
    (q : D → ℤ) {sSq : ℚ} {tail prec : ℕ} (maxTrials : ℕ)
    (hsSq : (1 : ℚ) ≤ sSq) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {r : ℝ} (hr : 0 ≤ r) (x : D) :
    (ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)).toOuterMeasure
        {y : ℤ | r ≤ |(y : ℝ) - (q x : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * r ^ 2 / (sSq : ℝ))) +
        ENNReal.ofReal (sampleZTVSlack tail prec maxTrials) := by
  have hsSqPos : 0 < sSq := zero_lt_one.trans_le hsSq
  have hclose := closeTo_eval_computableDiscreteGaussian q maxTrials hsSq hprec x
    {y : ℤ | r ≤ |(y : ℝ) - (q x : ℝ)|}
  rw [← addNoise_discreteGaussian_of_sSq_eq q hsSqPos x] at hclose
  have htail :=
    addNoise_discreteGaussian_toOuterMeasure_abs_sub_le q (sigma_of_sSq_pos hsSqPos) hr x
  have hset : {y : ℤ | r ≤ |(y : ℝ) - (q x : ℝ)|} = {y : ℤ | r ≤ |((y - q x : ℤ) : ℝ)|} := by
    ext y
    simp only [Set.mem_ofPred_eq, Int.cast_sub]
  rw [hset] at hclose ⊢
  refine hclose.trans (add_le_add (htail.trans_eq ?_) le_rfl)
  have hsSqR : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSqPos
  congr 2
  rw [two_mul_sigma_of_sSq_sq hsSqPos]
  field_simp [hsSqR.ne', Real.pi_pos.ne']

end Mechanism

section Separation

private theorem exists_apply_ne_zero_and_eq_zero_addNoise_of_finite_support {D : Type*}
    {q : D → ℤ} {ν : PMF ℤ} (hfin : ν.support.Finite) {x y : D} (hxy : q x ≠ q y) :
    ∃ r : ℤ, addNoise q ν x r ≠ 0 ∧ addNoise q ν y r = 0 := by
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ν.support_nonempty
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · set m := hfin.toFinset.min' hne
    have hm : m ∈ ν.support := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
    refine ⟨q x + m, ?_, ?_⟩
    · simpa only [addNoise_apply, add_sub_cancel_left] using (PMF.mem_support_iff ν m).mp hm
    · rw [addNoise_apply, PMF.apply_eq_zero_iff]
      intro hmem
      have hle := Finset.min'_le _ _ (hfin.mem_toFinset.mpr hmem)
      omega
  · set m := hfin.toFinset.max' hne
    have hm : m ∈ ν.support := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
    refine ⟨q x + m, ?_, ?_⟩
    · simpa only [addNoise_apply, add_sub_cancel_left] using (PMF.mem_support_iff ν m).mp hm
    · rw [addNoise_apply, PMF.apply_eq_zero_iff]
      intro hmem
      have hle := Finset.le_max' _ _ (hfin.mem_toFinset.mpr hmem)
      omega

/-- **Infinite Rényi divergence for shifted finite-support integer noise:** if `ν : PMF ℤ` has
finite support and `q x ≠ q y`, then `D_α(addNoise q ν x ‖ addNoise q ν y) = ⊤` for every
`1 < α`. -/
theorem renyiDiv_addNoise_eq_top_of_finite_support {D : Type*} {q : D → ℤ} {ν : PMF ℤ}
    (hfin : ν.support.Finite) {x y : D} (hxy : q x ≠ q y) {α : ℝ} (hα : 1 < α) :
    Probability.PMF.renyiDiv α (addNoise q ν x) (addNoise q ν y) = ⊤ := by
  obtain ⟨r, hpx, hpy⟩ := exists_apply_ne_zero_and_eq_zero_addNoise_of_finite_support hfin hxy
  rw [Probability.PMF.renyiDiv_eq_top_iff]
  have hterm : addNoise q ν x r * (addNoise q ν x r / addNoise q ν y r) ^ (α - 1) = ⊤ := by
    rw [hpy, ENNReal.div_zero hpx, ENNReal.top_rpow_of_pos (sub_pos.mpr hα), ENNReal.mul_top hpx]
  exact top_unique (hterm ▸ le_tsum
    (f := fun z => addNoise q ν x z * (addNoise q ν x z / addNoise q ν y z) ^ (α - 1)) r)

/-- **Impossibility of pure `(ε, 0)`-DP for finite-support integer noise:** no additive-noise
mechanism `addNoise q ν` with finite-support noise `ν : PMF ℤ` can satisfy `(ε, 0)`-DP for any
`ε : ℝ` when `q` distinguishes at least one adjacent pair. -/
theorem not_differentiallyPrivate_zero_addNoise_of_finite_support {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} {ν : PMF ℤ} (hfin : ν.support.Finite)
    (hne : ∃ x y, Adj x y ∧ q x ≠ q y) (ε : ℝ) :
    ¬ DifferentiallyPrivate Adj (addNoise q ν) ε 0 := by
  intro hdp
  obtain ⟨x, y, hadj, hxy⟩ := hne
  obtain ⟨r, hpx, hpy⟩ := exists_apply_ne_zero_and_eq_zero_addNoise_of_finite_support hfin hxy
  have hle := DifferentiallyPrivate.iff_apply_le.mp hdp hadj r
  rw [hpy, mul_zero] at hle
  exact hpx (le_antisymm hle zero_le)

/-- **Impossibility of finite-order RDP for finite-support integer noise:** no additive-noise
mechanism `addNoise q ν` with finite-support noise `ν : PMF ℤ` can satisfy `(α, τ)`-RDP for any
`α, τ : ℝ` when `q` distinguishes at least one adjacent pair. -/
theorem not_renyiDifferentiallyPrivate_addNoise_of_finite_support {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} {ν : PMF ℤ} (hfin : ν.support.Finite)
    (hne : ∃ x y, Adj x y ∧ q x ≠ q y) (α τ : ℝ) :
    ¬ RenyiDifferentiallyPrivate Adj (addNoise q ν) α τ := by
  intro hrdp
  obtain ⟨x, y, hadj, hxy⟩ := hne
  have hle := hrdp.bound hadj
  rw [renyiDiv_addNoise_eq_top_of_finite_support hfin hxy hrdp.order] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

/-- **Separation (pure DP):** because `sampleZ` has finite support (`ProbComp.eval_support_finite`),
`computableDiscreteGaussian` cannot satisfy exact pure `(ε, 0)`-DP for any `ε : ℝ` or any
parameters `(sSq, tail, prec, maxTrials)` whenever `q` distinguishes an adjacent pair. -/
theorem not_differentiallyPrivate_zero_computableDiscreteGaussian {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} (sSq : ℚ) (tail prec maxTrials : ℕ)
    (hne : ∃ x y, Adj x y ∧ q x ≠ q y) (ε : ℝ) :
    ¬ DifferentiallyPrivate Adj
      (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)) ε 0 := by
  have heq : (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)) =
      addNoise q (ProbComp.eval (Probability.sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩)) :=
    funext fun x => eval_computableDiscreteGaussian q sSq tail prec maxTrials x
  rw [heq]
  exact not_differentiallyPrivate_zero_addNoise_of_finite_support
    (ProbComp.eval_support_finite _) hne ε

/-- **Separation (zCDP):** because `sampleZ` has finite support (`ProbComp.eval_support_finite`),
`computableDiscreteGaussian` cannot satisfy exact `ρ`-zCDP for any `ρ : ℝ` or any parameters
`(sSq, tail, prec, maxTrials)` whenever `q` distinguishes an adjacent pair (forcing the use of
TV-slack approximate DP for finite-trial PPT samplers, or unbounded-support Las Vegas samplers for
exact zCDP). -/
theorem not_zeroConcentratedDP_computableDiscreteGaussian {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} (sSq : ℚ) (tail prec maxTrials : ℕ)
    (hne : ∃ x y, Adj x y ∧ q x ≠ q y) (ρ : ℝ) :
    ¬ ZeroConcentratedDP Adj
      (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)) ρ := by
  intro hzcdp
  have heq : (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x)) =
      addNoise q (ProbComp.eval (Probability.sampleZ ⟨sSq, 0, tail, prec, maxTrials⟩)) :=
    funext fun x => eval_computableDiscreteGaussian q sSq tail prec maxTrials x
  rw [heq] at hzcdp
  exact not_renyiDifferentiallyPrivate_addNoise_of_finite_support
    (ProbComp.eval_support_finite _) hne 2 (ρ * 2) (hzcdp.toRenyi one_lt_two)

end Separation

end Cslib.Privacy
