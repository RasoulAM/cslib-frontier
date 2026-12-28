/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat -- shake: keep
import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
import CslibFrontier.Privacy.DifferentialPrivacy.ComputableDiscreteGaussian
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Non-vacuous `module` client tests for the strict-PPT 1-D discrete Gaussian sampler `sampleZ`
and the 1-D integer lattice distribution `ZLattice.discreteGaussianInt`.
-/

set_option linter.privateModule false

open Module ProbabilityTheory Cslib Cslib.Probability ZLattice
open scoped ENNReal RealInnerProductSpace

namespace CslibFrontierTests.DiscreteGaussian1D

private theorem concrete_sampleZ_err_le_quarter :
    (1 - 1 / (16 * (2 * (2 : ℕ) + 6 : ℝ))) ^ 340 +
      (8 * (2 : ℕ) + 24 : ℝ) / (2 : ℝ) ^ 10 +
      (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) * (2 * Real.exp (-Real.pi * ((2 : ℕ) : ℝ) ^ 2)) ≤
    1 / 4 := by
  have hterm1 : (1 - 1 / (16 * (2 * (2 : ℕ) + 6 : ℝ))) ^ 340 ≤ 1 / 8 := by
    have h1 : (1 - 1 / (16 * (2 * (2 : ℕ) + 6 : ℝ))) ≤ Real.exp (-1 / 160) := by
      have hexp := Real.add_one_le_exp (-1 / 160 : ℝ)
      push_cast; linarith
    have hnn : 0 ≤ 1 - 1 / (16 * (2 * (2 : ℕ) + 6 : ℝ)) := by norm_num
    have hpow : (1 - 1 / (16 * (2 * (2 : ℕ) + 6 : ℝ))) ^ 340 ≤
        (Real.exp (-1 / 160)) ^ 340 := pow_le_pow_left₀ hnn h1 340
    have hexp_mul : (Real.exp (-1 / 160)) ^ 340 = Real.exp (-340 / 160) := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    have hlog : 3 * Real.log 2 < 340 / 160 := by linarith [Real.log_two_lt_d9]
    have hlt : Real.exp (-340 / 160) < Real.exp (-3 * Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hval : Real.exp (-3 * Real.log 2) = 1 / 8 := by
      rw [show (-3 : ℝ) * Real.log 2 = -((3 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
        Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hexp_mul] at hpow
    rw [hval] at hlt
    exact hpow.trans hlt.le
  have hterm2 : (8 * (2 : ℕ) + 24 : ℝ) / (2 : ℝ) ^ 10 ≤ 1 / 16 := by norm_num
  have hterm3 : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) *
      (2 * Real.exp (-Real.pi * ((2 : ℕ) : ℝ) ^ 2)) ≤ 1 / 16 := by
    have hlog : 7 * Real.log 2 < 4 * Real.pi := by linarith [Real.log_two_lt_d9, Real.pi_gt_three]
    have hlt : Real.exp (-Real.pi * ((2 : ℕ) : ℝ) ^ 2) < Real.exp (-7 * Real.log 2) := by
      apply Real.exp_lt_exp.mpr
      push_cast; linarith
    have hval : Real.exp (-7 * Real.log 2) = 1 / 128 := by
      rw [show (-7 : ℝ) * Real.log 2 = -((7 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
        Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hcoef : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    rw [hcoef]
    rw [hval] at hlt
    linarith
  exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans (by norm_num)

private def concreteSampleZInput : SampleZInput :=
  { sSq := 4, center := 1 / 3, tail := 2, prec := 10, maxTrials := 340 }

private theorem concreteSampleZInput_sqrt :
    Real.sqrt ((concreteSampleZInput.sSq : ℚ) : ℝ) = 2 := by
  simp only [concreteSampleZInput, Rat.cast_ofNat]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem concreteSampleZInput_dg_eq :
    discreteGaussianInt (Real.sqrt ((concreteSampleZInput.sSq : ℚ) : ℝ))
      (by rw [concreteSampleZInput_sqrt]; norm_num) (concreteSampleZInput.center : ℝ) =
      discreteGaussianInt 2 (by norm_num) (1 / 3 : ℝ) := by
  have hcenter : (concreteSampleZInput.center : ℝ) = 1 / 3 := by simp [concreteSampleZInput]
  have hsqrt4 := concreteSampleZInput_sqrt
  congr 1

example :
    CloseTo (ProbComp.eval (sampleZ concreteSampleZInput))
      (discreteGaussianInt 2 (by norm_num) (1 / 3 : ℝ))
      (ENNReal.ofReal (1 / 4)) := by
  have h := closeTo_eval_sampleZ_discreteGaussian concreteSampleZInput
    (by decide : (0 : ℚ) < 4) (by rw [concreteSampleZInput_sqrt]; norm_num) (by decide : 1 ≤ 2)
    (ε := 1 / 2) (by norm_num) (by norm_num)
    (by
      rw [concreteSampleZInput_sqrt]
      exact Cslib.ForMathlib.ZLattice.gaussianMass_dual_intLatticeReal_sub_one_le_half
        (by norm_num))
    (by decide : 8 * (2 * 2 + 6) ≤ 2 ^ 10)
  rw [concreteSampleZInput_dg_eq] at h
  exact h.mono (ENNReal.ofReal_le_ofReal concrete_sampleZ_err_le_quarter)

example {z : ℤ} (hz : z ∈ (ProbComp.eval (sampleZ concreteSampleZInput)).support) :
    |(z : ℝ) - (1 / 3 : ℝ)| ≤ 7 := by
  have h := mem_support_sampleZ_abs_sub_le concreteSampleZInput (by decide : (0 : ℚ) < 4) hz
  rw [concreteSampleZInput_sqrt] at h
  dsimp only [concreteSampleZInput] at h
  norm_num at h
  exact h

end CslibFrontierTests.DiscreteGaussian1D

namespace CslibFrontierTests.ComputableDiscreteGaussianDP

open Cslib Cslib.Privacy Cslib.Probability
open scoped ENNReal

private theorem sampleZTVSlack_2_12_640_le :
    sampleZTVSlack 2 12 640 ≤ 1 / 16 := by
  unfold sampleZTVSlack
  have h1 : (1 - 1 / (16 * (2 * (2 : ℝ) + 6))) ^ 640 ≤ 1 / 32 := by
    have hbase : 1 - 1 / (16 * (2 * (2 : ℝ) + 6)) ≤ Real.exp (-1 / 160) := by
      have := Real.add_one_le_exp (-1 / 160 : ℝ)
      linarith
    have hpow := pow_le_pow_left₀ (by norm_num) hbase 640
    have hexp : (Real.exp (-1 / 160 : ℝ)) ^ 640 = Real.exp (-1) ^ 4 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; norm_num
    have hnum : Real.exp (-1) ^ 4 ≤ (1 / 32 : ℝ) := by
      calc Real.exp (-1) ^ 4 ≤ (0.3678794412 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 4
        _ ≤ 1 / 32 := by norm_num
    exact hpow.trans (hexp ▸ hnum)
  have h2 : (8 * (2 : ℝ) + 24) / (2 : ℝ) ^ 12 ≤ 1 / 64 := by norm_num
  have h3 : 6 * Real.exp (-Real.pi * (2 : ℝ) ^ 2) ≤ 1 / 64 := by
    have hexp : Real.exp (-Real.pi * (2 : ℝ) ^ 2) ≤ Real.exp (-1) ^ 12 := by
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith [Real.pi_gt_three])
    calc 6 * Real.exp (-Real.pi * (2 : ℝ) ^ 2)
        ≤ 6 * (0.3678794412 : ℝ) ^ 12 := by
          gcongr
          exact hexp.trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 12)
      _ ≤ 1 / 64 := by norm_num
  simpa only [Nat.cast_ofNat] using (add_le_add (add_le_add h1 h2) h3).trans (by norm_num)

/-- Non-vacuous infinite-domain witness coupling strict-PPT computability, `(1, 1 / 2)`-DP
(`1 / 2 < 1`), and impossibility of exact pure DP and exact zCDP on the exact same named
mechanism `computableDiscreteGaussian id 100 2 12 640 : ℤ → ProbComp ℤ` under adjacency
`|x - y| ≤ 1`. -/
example :
    let Adj : ℤ → ℤ → Prop := fun x y => |(x : ℝ) - y| ≤ 1
    let M : ℤ → ProbComp ℤ := computableDiscreteGaussian id 100 2 12 640
    IsPPTOn Turing.MultiTapeTM.encIntBin Turing.MultiTapeTM.encIntBin M ∧
    DifferentiallyPrivate Adj (fun x => ProbComp.eval (M x)) 1 (ENNReal.ofReal (1 / 2)) ∧
    (∀ ε : ℝ, ¬ DifferentiallyPrivate Adj (fun x => ProbComp.eval (M x)) ε 0) ∧
    (∀ ρ : ℝ, ¬ ZeroConcentratedDP Adj (fun x => ProbComp.eval (M x)) ρ) := by
  intro Adj M
  have hppt : IsPPTOn Turing.MultiTapeTM.encIntBin Turing.MultiTapeTM.encIntBin M :=
    isPPTOn_computableDiscreteGaussian Turing.MultiTapeTM.ComputableInPolyTime.id'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 100)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 12)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 640)
  have hsens : Sensitivity Adj (fun x : ℤ => ((id x : ℤ) : ℝ)) 1 := fun _ _ h => h
  have hdp_raw := differentiallyPrivate_computableDiscreteGaussian
    (Adj := Adj) (q := id) (Δ := 1) (sSq := 100) (tail := 2) (prec := 12) 640
    (by norm_num) (by decide) hsens 1
  have hzcdp_le : zcdpDelta (Real.pi * 1 ^ 2 / ((100 : ℚ) : ℝ)) 1 ≤ ENNReal.ofReal (1 / 4) := by
    refine (zcdpDelta_le one_lt_two _ 1).trans ?_
    have hexp_le : Real.exp ((2 - 1) * (2 * (Real.pi * 1 ^ 2 / ((100 : ℚ) : ℝ)) - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
      linarith [Real.pi_lt_four]
    have hval : Real.exp ((2 - 1) * (2 * (Real.pi * 1 ^ 2 / ((100 : ℚ) : ℝ)) - 1)) / (2 - 1) *
        (1 - 1 / 2) ^ (2 : ℝ) ≤ 1 / 4 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        Real.rpow_two]
      linarith
    exact ENNReal.ofReal_le_ofReal hval
  have htv_le : (1 + ENNReal.ofReal (Real.exp 1)) * ENNReal.ofReal (sampleZTVSlack 2 12 640) ≤
      ENNReal.ofReal (1 / 4) := by
    have h1e : 1 + ENNReal.ofReal (Real.exp 1) ≤ ENNReal.ofReal 4 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_lt_d9])
    calc (1 + ENNReal.ofReal (Real.exp 1)) * ENNReal.ofReal (sampleZTVSlack 2 12 640)
        ≤ ENNReal.ofReal 4 * ENNReal.ofReal (1 / 16) :=
          mul_le_mul' h1e (ENNReal.ofReal_le_ofReal sampleZTVSlack_2_12_640_le)
      _ = ENNReal.ofReal (1 / 4) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hdp : DifferentiallyPrivate Adj (fun x => ProbComp.eval (M x)) 1 (ENNReal.ofReal (1 / 2)) :=
    hdp_raw.mono le_rfl ((add_le_add hzcdp_le htv_le).trans_eq (by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
  have hne : ∃ x y : ℤ, Adj x y ∧ id x ≠ id y := ⟨0, 1, by simp [Adj], by decide⟩
  exact ⟨hppt, hdp,
    not_differentiallyPrivate_zero_computableDiscreteGaussian 100 2 12 640 hne,
    not_zeroConcentratedDP_computableDiscreteGaussian 100 2 12 640 hne⟩

/-- Non-vacuous accuracy (`Pr[10 ≤ |y - x|] ≤ 1 / 4 < 1`) and deterministic support bound
(`|y - x| ≤ 23`) on the exact same named mechanism `computableDiscreteGaussian id 100 2 12 640`. -/
example :
    let M : ℤ → ProbComp ℤ := computableDiscreteGaussian id 100 2 12 640
    (∀ x : ℤ, (ProbComp.eval (M x)).toOuterMeasure {y : ℤ | 10 ≤ |(y : ℝ) - x|} ≤
      ENNReal.ofReal (1 / 4)) ∧
    (∀ x y : ℤ, y ∈ (ProbComp.eval (M x)).support → |(y : ℝ) - x| ≤ 23) := by
  intro M
  refine ⟨fun x => ?_, fun x y hy => ?_⟩
  · have h := toOuterMeasure_eval_computableDiscreteGaussian_abs_sub_le id
      (sSq := 100) (tail := 2) (prec := 12) 640 (by norm_num) (by decide)
      (r := 10) (by norm_num) x
    have htail : 2 * Real.exp (-Real.pi * 10 ^ 2 / ((100 : ℚ) : ℝ)) ≤ 3 / 16 := by
      have hexp : Real.exp (-Real.pi * 10 ^ 2 / ((100 : ℚ) : ℝ)) ≤ Real.exp (-1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith [Real.pi_gt_three]
      calc 2 * Real.exp (-Real.pi * 10 ^ 2 / ((100 : ℚ) : ℝ))
          ≤ 2 * (0.3678794412 : ℝ) ^ 3 := by
            gcongr
            exact hexp.trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3)
        _ ≤ 3 / 16 := by norm_num
    refine h.trans ?_
    calc ENNReal.ofReal (2 * Real.exp (-Real.pi * 10 ^ 2 / ((100 : ℚ) : ℝ))) +
            ENNReal.ofReal (sampleZTVSlack 2 12 640)
        ≤ ENNReal.ofReal (3 / 16) + ENNReal.ofReal (1 / 16) :=
          add_le_add (ENNReal.ofReal_le_ofReal htail)
            (ENNReal.ofReal_le_ofReal sampleZTVSlack_2_12_640_le)
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · have h := mem_support_eval_computableDiscreteGaussian_abs_sub_le id
      (by norm_num : (0 : ℚ) < 100) 2 12 640 hy
    have hsqrt : Real.sqrt ((100 : ℚ) : ℝ) = 10 := by
      rw [Rat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at h
    simpa only [id_eq, Nat.cast_ofNat] using h.trans_eq (by norm_num)

/-- Parameter-varying uniform strict-PPT witness on `(κ, x) : ℕ × ℤ` (encoded by
`encProd encUnary encIntBin`) where every sampler parameter (`sSq`, `tail`, `prec`, `maxTrials`)
scales unboundedly with `κ`, paired with the explicit approximate-DP guarantee for every `κ : ℕ`.
-/
example :
    let encIn := Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encIntBin
    let sSq : ℕ → ℚ := fun κ => ((100 * (κ + 1) : ℕ) : ℚ)
    let tail : ℕ → ℕ := fun κ => κ + 2
    let prec : ℕ → ℕ := fun κ => κ + 12
    let maxTrials : ℕ → ℕ := fun κ => 640 * (κ + 1)
    let Adj : ℤ → ℤ → Prop := fun x y => |(x : ℝ) - y| ≤ 1
    IsPPTOn encIn Turing.MultiTapeTM.encIntBin
      (fun p : ℕ × ℤ =>
        computableDiscreteGaussian Prod.snd (sSq p.1) (tail p.1) (prec p.1) (maxTrials p.1) p) ∧
    ∀ κ : ℕ, DifferentiallyPrivate Adj
      (fun x => ProbComp.eval
        (computableDiscreteGaussian id (sSq κ) (tail κ) (prec κ) (maxTrials κ) x))
      1
      (zcdpDelta (Real.pi * 1 ^ 2 / (sSq κ : ℝ)) 1 +
        (1 + ENNReal.ofReal (Real.exp 1)) *
          ENNReal.ofReal (sampleZTVSlack (tail κ) (prec κ) (maxTrials κ))) := by
  intro encIn sSq tail prec maxTrials Adj
  refine ⟨?_, fun κ => ?_⟩
  · exact isPPTOn_computableDiscreteGaussian (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime)
  · have hsSq : (1 : ℚ) ≤ sSq κ := by
      dsimp only [sSq]
      exact_mod_cast (show 1 ≤ 100 * (κ + 1) by omega)
    have hprec : 8 * (2 * tail κ + 6) ≤ 2 ^ prec κ := by
      dsimp only [tail, prec]
      have hpow : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self
      rw [pow_add]
      have h212 : 2 ^ 12 = 4096 := by decide
      rw [h212]
      omega
    exact differentiallyPrivate_computableDiscreteGaussian (maxTrials κ) hsSq hprec
      (fun _ _ h => h) 1

end CslibFrontierTests.ComputableDiscreteGaussianDP
