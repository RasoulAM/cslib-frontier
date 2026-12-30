/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LPN.FieldLPN
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and multi-secret batching tests for large-field primal LPN

Exercises `Cslib.Crypto.FieldLPN` on:
1. Zero-noise non-vacuity (`not_subExpFieldLPNWithRate_zeroNoise`, `not_subExpFieldLPN_zeroNoise`).
2. Small constant-dimension non-vacuity (`not_subExpFieldLPNWithRate_smallDim`,
   `not_subExpFieldLPN_smallDim`) at `ℓ = 2, n = 1, p = 2` with nonzero sparse noise `r = 2 ^ (-δ)`.
3. Exact dyadic (`p = 2, r = 1 / 4`) and rational (`p = 5, r = 1 / 3`) strict-PPT noise samplers.
4. Concrete `k = 3` multi-secret batching boundary witness (`concrete_multiSecret_batching_witness`)
   on distinct ensembles (`bernoulliFieldNoise 2 (15 / 16)` vs uniform), plus `k = 1` agreement.
-/

public section

namespace CslibFrontierTests.Crypto.FieldLPN

open Cslib Cslib.Crypto Cslib.Crypto.FieldLPN Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### 1. Zero-matrix acceptance probabilities over `ZMod 2` -/

/-- Deterministic PPT distinguisher checking whether the encoded matrix word equals
`PrimeLWE.encMatrix 1 (ℓ + 1) 2 0`. -/
private def isZeroMatrixWord (ℓ : ℕ) : ℕ → List Bool → ProbComp Bool :=
  fun _ word => pure (decide (word = PrimeLWE.encMatrix 1 (ℓ + 1) 2 0))

private theorem isPPT_isZeroMatrixWord (ℓ : ℕ) : IsPPT encBool (isZeroMatrixWord ℓ) :=
  ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
    (ComputableInPolyTime.const (PrimeLWE.encMatrix 1 (ℓ + 1) 2 0))).isPPTOn

private theorem isZeroMatrixWord_eval (ℓ : ℕ) (M : Matrix (Fin 1) (Fin (ℓ + 1)) (ZMod 2)) :
    ProbComp.eval (isZeroMatrixWord ℓ 0 (PrimeLWE.encMatrix 1 (ℓ + 1) 2 M)) =
      PMF.pure (decide (M = 0)) := by
  simp [isZeroMatrixWord, EmbeddingLike.apply_eq_iff_eq]

private noncomputable abbrev testReal (ℓ : ℕ) (r : ℝ≥0) (hr : r ≤ 1) : ℕ → PMF (List Bool) :=
  PrimeLWE.realEnsemble (fun _ => ℓ) (fun _ => 1) (fun _ => 2)
    (fun _ => bernoulliFieldNoise 2 r hr)

private noncomputable abbrev testUnif (ℓ : ℕ) : ℕ → PMF (List Bool) :=
  PrimeLWE.uniformEnsemble (fun _ => ℓ) (fun _ => 1) (fun _ => 2)

private theorem real_zeroMatrix_prob (ℓ : ℕ) (r : ℝ≥0) (hr : r ≤ 1) :
    (Game.succProbability (distinguishingGame (testReal ℓ r hr 0) (isZeroMatrixWord ℓ 0)) : ℝ) =
      ((1 - (r : ℝ)) + (r : ℝ) / 2) / (2 : ℝ) ^ ℓ := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, testReal, PrimeLWE.realEnsemble,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  have hiff (A : Matrix (Fin 1) (Fin ℓ) (ZMod 2)) (s : Fin ℓ → ZMod 2) (e : Fin 1 → ZMod 2) :
      LWE.publicMatrix A s e = 0 ↔ A = 0 ∧ e = 0 := by
    refine ⟨fun h => ?_, fun ⟨hA, he⟩ => ?_⟩
    · have hA : A = 0 := by
        ext i j
        simpa [LWE.publicMatrix] using congrFun (congrFun h i) j.succ
      subst hA
      exact ⟨rfl, funext fun i => by simpa [LWE.publicMatrix] using congrFun (congrFun h i) 0⟩
    · subst hA
      subst he
      ext i j
      refine Fin.cases ?_ (fun c => ?_) j <;> simp [LWE.publicMatrix]
  have hcardA : Fintype.card (Matrix (Fin 1) (Fin ℓ) (ZMod 2)) = 2 ^ ℓ := by
    change Fintype.card (Fin 1 → Fin ℓ → ZMod 2) = 2 ^ ℓ
    simp [ZMod.card]
  have hprob :
      ((LWE.publicMatrixLaw ℓ 1 (bernoulliFieldNoise 2 r hr)).bind fun M =>
        ProbComp.eval (isZeroMatrixWord ℓ 0 (PrimeLWE.encMatrix 1 (ℓ + 1) 2 M))) true =
        ((2 : ℝ≥0∞) ^ ℓ)⁻¹ * bernoulliFieldNoise 2 r hr 0 := by
    simp only [isZeroMatrixWord_eval, LWE.publicMatrixLaw, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hiff, PMF.bind_const]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : Matrix (Fin 1) (Fin ℓ) (ZMod 2))]
    · simp only [PMF.uniformOfFintype_apply, hcardA, true_and, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
      · simp [PMF.pi_apply]
      · exact fun e _ he => by simp [he]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · exact fun A _ hA => by simp [hA]
    · exact fun h => (h (Finset.mem_univ _)).elim
  change (((LWE.publicMatrixLaw ℓ 1 (bernoulliFieldNoise 2 r hr)).bind fun M =>
    ProbComp.eval (isZeroMatrixWord ℓ 0 (PrimeLWE.encMatrix 1 (ℓ + 1) 2 M))) true).toReal = _
  rw [hprob, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    bernoulliFieldNoise_apply_zero, Nat.cast_ofNat]
  ring

private theorem uniform_zeroMatrix_prob (ℓ : ℕ) :
    (Game.succProbability (distinguishingGame (testUnif ℓ 0) (isZeroMatrixWord ℓ 0)) : ℝ) =
      1 / (2 : ℝ) ^ (ℓ + 1) := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, testUnif, PrimeLWE.uniformEnsemble,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  have hcard : Fintype.card (Matrix (Fin 1) (Fin (ℓ + 1)) (ZMod 2)) = 2 ^ (ℓ + 1) := by
    change Fintype.card (Fin 1 → Fin (ℓ + 1) → ZMod 2) = 2 ^ (ℓ + 1)
    simp [ZMod.card]
  have hprob :
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin (ℓ + 1)) (ZMod 2))).bind fun M =>
        ProbComp.eval (isZeroMatrixWord ℓ 0 (PrimeLWE.encMatrix 1 (ℓ + 1) 2 M))) true =
        ((2 : ℝ≥0∞) ^ (ℓ + 1))⁻¹ := by
    simp only [isZeroMatrixWord_eval]
    rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (0 : Matrix (Fin 1) (Fin (ℓ + 1)) (ZMod 2))]
    · simp [PMF.uniformOfFintype_apply, hcard]
    · exact fun M _ hM => by simp [hM]
    · exact fun h => (h (Finset.mem_univ _)).elim
  change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin (ℓ + 1)) (ZMod 2))).bind fun M =>
    ProbComp.eval (isZeroMatrixWord ℓ 0 (PrimeLWE.encMatrix 1 (ℓ + 1) 2 M))) true).toReal = _
  rw [hprob, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]

private theorem not_subExpFieldLPNWithRate_of_lt_one (ℓ : ℕ) {r : ℝ≥0} (hr : r < 1) :
    ¬ SubExpFieldLPNWithRate (fun _ => 2) (fun _ => ℓ) (fun _ => 1)
        (fun _ => r) (fun _ => hr.le) := by
  intro hLPN
  have hneg := hLPN.computationallyIndistinguishable (isZeroMatrixWord ℓ) (isPPT_isZeroMatrixWord ℓ)
  let c : ℝ≥0 := Real.toNNReal ((1 - (r : ℝ)) / (2 : ℝ) ^ (ℓ + 1))
  have hc_pos : 0 < (1 - (r : ℝ)) / (2 : ℝ) ^ (ℓ + 1) := by
    have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr
    positivity
  have hc_ne : c ≠ 0 := fun h0 => by
    have hle := Real.toNNReal_eq_zero.mp h0
    linarith
  have hadv (κ : ℕ) :
      Game.advantage (distinguishingGame (testReal ℓ r hr.le κ) (isZeroMatrixWord ℓ κ))
        (distinguishingGame (testUnif ℓ κ) (isZeroMatrixWord ℓ κ)) = c := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage, Real.coe_toNNReal _ hc_pos.le]
    change |(Game.succProbability (distinguishingGame (testReal ℓ r hr.le 0)
        (isZeroMatrixWord ℓ 0)) : ℝ) -
      (Game.succProbability (distinguishingGame (testUnif ℓ 0) (isZeroMatrixWord ℓ 0)) : ℝ)| = _
    rw [real_zeroMatrix_prob, uniform_zeroMatrix_prob,
      show ((1 - (r : ℝ)) + (r : ℝ) / 2) / (2 : ℝ) ^ ℓ - 1 / (2 : ℝ) ^ (ℓ + 1) =
        (1 - (r : ℝ)) / (2 : ℝ) ^ (ℓ + 1) by
        rw [pow_succ]
        ring,
      abs_of_pos hc_pos]
  rw [show (fun κ => Game.advantage _ _) = fun _ => c from funext hadv] at hneg
  exact not_negligible_const hc_ne hneg

/-! ### 2. Non-vacuity refutations (`assumptions.md`) -/

/-- **Zero-noise non-vacuity (`SubExpFieldLPNWithRate`):** `r = 0` (`ℓ = 1, n = 1, p = 2`) yields
constant distinguishing advantage `1 / 4` and refutes `SubExpFieldLPNWithRate`. -/
theorem not_subExpFieldLPNWithRate_zeroNoise :
    ¬ SubExpFieldLPNWithRate (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => 0) (fun _ => zero_le_one) :=
  not_subExpFieldLPNWithRate_of_lt_one 1 zero_lt_one

/-- **Small-dimension non-vacuity (`SubExpFieldLPNWithRate`):** at `ℓ = 2, n = 1, p = 2` and any
rate `r < 1`, `SubExpFieldLPNWithRate` fails with constant advantage `(1 - r) / 8`. -/
theorem not_subExpFieldLPNWithRate_smallDim {r : ℝ≥0} (hr : r < 1) :
    ¬ SubExpFieldLPNWithRate (fun _ => 2) (fun _ => 2) (fun _ => 1)
        (fun _ => r) (fun _ => hr.le) :=
  not_subExpFieldLPNWithRate_of_lt_one 2 hr

/-- **Zero-noise non-vacuity (`SubExpFieldLPN`):** at `ℓ = 0`, `lpnRate 0 δ = 0` yields literal
zero noise `PMF.pure 0`, refuting `SubExpFieldLPN` for every `δ : ℝ`. -/
theorem not_subExpFieldLPN_zeroNoise (δ : ℝ) :
    ¬ SubExpFieldLPN (fun _ => 2) (fun _ => 0) (fun _ => 1) δ := by
  rintro ⟨hpos, -, hrate⟩
  have h0 : (fun _ : ℕ => lpnRate 0 δ) = fun _ => 0 := funext fun _ => lpnRate_zero hpos
  exact not_subExpFieldLPNWithRate_of_lt_one 0 zero_lt_one (by simpa only [h0] using hrate)

/-- **Small-dimension non-vacuity (`SubExpFieldLPN`):** at `ℓ = 2, n = 1, p = 2`, the sparse rate
`2 ^ (-δ)` lies in `(0, 1)` for `0 < δ < 1`, refuting `SubExpFieldLPN` for every `δ : ℝ`. -/
theorem not_subExpFieldLPN_smallDim (δ : ℝ) :
    ¬ SubExpFieldLPN (fun _ => 2) (fun _ => 2) (fun _ => 1) δ := by
  rintro ⟨hpos, -, hrate⟩
  exact not_subExpFieldLPNWithRate_smallDim (lpnRate_lt_one le_rfl hpos) hrate

/-! ### 3. Exact dyadic and rational PPT sampler witnesses -/

/-- Exact PMF equality for dyadic rate `1 / 4` over `ZMod 2`, plus rational approximation over
`ZMod 5` for `r = 1 / 3` and uniform strict-PPT certification. -/
theorem sampler_dyadic_and_rational_witness :
    ((ProbComp.eval (sampleBernoulliFieldNoiseNat 2 1 1 2)).map (Nat.cast : ℕ → ZMod 2) =
      bernoulliFieldNoise 2 ((1 : ℝ≥0) / 2 ^ 2) ((div_le_one (by positivity)).mpr (by norm_num))) ∧
    CloseTo
      ((ProbComp.eval (sampleRationalFieldNoiseNat 8 1 3 ((5 : ℕ).size + 8) 5)).map
        (Nat.cast : ℕ → ZMod 5))
      (bernoulliFieldNoise 5 ((1 : ℝ≥0) / 3) ((div_le_one (by positivity)).mpr (by norm_num)))
      (((1 : ℝ≥0) / 2 ^ 8 + 1 / 2 ^ 8 : ℝ≥0)) ∧
    IsPPTOn encUnary encNat
      (fun κ => sampleRationalFieldNoiseNat κ 1 3 ((5 : ℕ).size + κ) 5) := by
  have hid : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.cast_one] using
      eval_sampleBernoulliFieldNoise_dyadic_two (coinBits := 2) (num := 1) (modWidth := 1)
        (by decide) le_rfl
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      closeTo_bernoulliFieldNoise_of_rational (coinBits := 8) (num := 1) (den := 3)
        (prec := 8) (p := 5) (by omega) (by omega)
  · exact isPPTOn_sampleRationalFieldNoiseNat hid
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (5 : ℕ).size) hid)
      (ComputableInPolyTime.const 5)

/-! ### 4. Concrete multi-secret batching boundary witness -/

private theorem closeTo_bernoulliFieldNoise_uniform {p : ℕ} [NeZero p] {r : ℝ≥0} (hr : r ≤ 1) :
    CloseTo (bernoulliFieldNoise p r hr) (PMF.uniformOfFintype (ZMod p)) (1 - (r : ℝ≥0∞)) := by
  refine CloseTo.of_one_sub_mul_le fun x => ?_
  have hsub : (1 : ℝ≥0∞) - (1 - (r : ℝ≥0∞)) = (r : ℝ≥0∞) :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (by exact_mod_cast hr)
  rw [hsub, bernoulliFieldNoise, PMF.bind_apply, tsum_bool]
  simp only [Probability.PMF.coin_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.ofReal_coe_nnreal]
  exact le_add_self

private theorem closeTo_real_uniform_1x1 :
    let r : ℝ≥0 := 15 / 16
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
    CloseTo
      ((LWE.publicMatrixLaw 1 1 (bernoulliFieldNoise 2 r hr)).map (PrimeLWE.encMatrix 1 (1 + 1) 2))
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin (1 + 1)) (ZMod 2))).map
        (PrimeLWE.encMatrix 1 (1 + 1) 2))
      ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  intro r hr
  have h1 : CloseTo (bernoulliFieldNoise 2 r hr) (PMF.uniformOfFintype (ZMod 2))
      ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    have hc := closeTo_bernoulliFieldNoise_uniform (p := 2) hr
    have heq : (1 : ℝ≥0∞) - (r : ℝ≥0∞) = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
      exact congrArg ENNReal.ofNNReal (NNReal.eq (by rw [NNReal.coe_sub hr]; norm_num [r]))
    rwa [heq] at hc
  refine CloseTo.map ?_ _
  rw [show PMF.uniformOfFintype (Matrix (Fin 1) (Fin (1 + 1)) (ZMod 2)) =
      LWE.publicMatrixLaw 1 1 (PMF.uniformOfFintype (ZMod 2)) by
    dsimp only [LWE.publicMatrixLaw]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pi_uniformOfFintype]
    simpa only [PrimeLWE.uniform_bind_publicMatrix] using (PMF.bind_const _ _).symm]
  dsimp only [LWE.publicMatrixLaw]
  refine CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun A _ => ?_
  rw [← PMF.iid_eq_pi, ← PMF.iid_eq_pi]
  simpa only [PMF.monad_bind_eq_bind, Nat.cast_one, one_mul] using (h1.iid 1).bind_left _

/-- **Concrete `k = 3` multi-secret batching boundary witness:**
exercises `PrimeLWE.circuitIndistinguishableAt_matrixSecret` on distinct single-secret ensembles
(`bernoulliFieldNoise 2 (15 / 16)` vs uniform at `ℓ = 1, n = 1, p = 2`, statistical distance
`≤ 1 / 16`), deriving the concrete `3`-secret bound `3 / 16 < 1` alongside `k = 1` agreement. -/
theorem concrete_multiSecret_batching_witness (sizeBound : ℕ) :
    let r : ℝ≥0 := 15 / 16
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
    PrimeLWE.matrixRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => bernoulliFieldNoise 2 r hr) 0 =
      PrimeLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => bernoulliFieldNoise 2 r hr) 0 ∧
    PrimeLWE.matrixUniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) 0 =
      PrimeLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0 ∧
    CircuitIndistinguishableAt (PrimeLWE.encMatrixMaxLen 1 (3 + 1) 2) sizeBound (3 / 16)
      ((PrimeLWE.publicMatrixMultiSecretLaw 1 1 3 2 (bernoulliFieldNoise 2 r hr)).map
        (PrimeLWE.encMatrix 1 (3 + 1) 2))
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin (3 + 1)) (ZMod 2))).map
        (PrimeLWE.encMatrix 1 (3 + 1) 2)) := by
  intro r hr
  obtain ⟨redPoly, -, -, hbatch⟩ := PrimeLWE.circuitIndistinguishableAt_matrixSecret
  have hsupp (μ : PMF (Matrix (Fin 1) (Fin (1 + 1)) (ZMod 2))) :
      ∀ bs ∈ (μ.map (PrimeLWE.encMatrix 1 (1 + 1) 2)).support,
        bs.length ≤ PrimeLWE.encMatrixMaxLen 1 (1 + 1) 2 := fun bs hbs => by
    obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact PrimeLWE.length_encMatrix_le M
  have hsingle := SubExp.circuitIndistinguishableAt_of_closeTo
    (w := PrimeLWE.encMatrixMaxLen 1 (1 + 1) 2)
    (sizeBound := sizeBound + redPoly (PrimeLWE.multiSecretOverheadArg 1 1 3 2))
    (hsupp _) (hsupp _) closeTo_real_uniform_1x1
  have hres := hbatch (r := 3) (sizeBound := sizeBound) (bernoulliFieldNoise 2 r hr) hsingle
  rw [show ((3 : ℕ) : ℝ≥0) * (1 / 16 : ℝ≥0) = (3 / 16 : ℝ≥0) from NNReal.eq (by norm_num)] at hres
  exact ⟨PrimeLWE.matrixRealEnsemble_one _ _ _ _ 0,
    PrimeLWE.matrixUniformEnsemble_one _ _ _ 0, hres⟩

end CslibFrontierTests.Crypto.FieldLPN
