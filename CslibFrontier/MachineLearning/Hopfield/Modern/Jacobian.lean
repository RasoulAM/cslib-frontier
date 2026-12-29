/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Modern.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modern continuous Hopfield networks: Jacobian bounds and global fixed point

Computes the Fréchet derivative `jacobian β X ξ` of `update β X` in covariance form and proves the
operator-norm bounds and global-contraction fixed-point theorem of [Ramsauer2021, Appendix A.1.5,
Lemmas A2 and A3] on an arbitrary real inner product space `E` (without assuming `CompleteSpace E`,
since `update β X` maps into the compact set `convexHull ℝ (Set.range X)`).

Two source-statement subtleties are recorded and witnessed by inline `private example`s at the end
of this file:

* **Lemma A2 (`ε ≤ 1 / 2` guard):** the quadratic bound `‖J‖ ≤ 2 β |ι| ‖X‖² (ε - ε²)` from
  `1 - ε ≤ p_i` omits `ε ≤ 1 / 2` in [Ramsauer2021, Appendix A.1.5, Lemma A2]; it fails at
  `ε = 3 / 4` (where `‖J‖ = 1 > 3 / 4` for `X = ![1, -1]`, `β = 1`, `ξ = 0`). We prove the
  quadratic bound under `ε ≤ 1 / 2` (`norm_jacobian_le_of_softmax_ge_of_le_half`), the linear bound
  `≤ 2 β |ι| ‖X‖² ε` for all `ε` (`norm_jacobian_le_of_softmax_ge`), and the strict linear bound
  `< 2 β |ι| ‖X‖² ε` for `0 < β`, `0 < ‖X‖`, `0 < ε` (`norm_jacobian_lt_of_softmax_ge`).
* **Lemma A3 (global fixed point):** [Ramsauer2021, Appendix A.1.5, Lemma A3] writes that for
  `β m_max² < 1` there is a unique fixed point "in each compact set"; a compact set need not
  contain the fixed point unless it is nonempty and `update`-invariant (witnessed by `{2}` for
  `X = ![1, -1]`). We prove existence and uniqueness of the fixed point in all of `E`, with
  convergence of every orbit (`existsUnique_fixedPoint_of_center`, specialized to the pattern mean
  `(Fintype.card ι : ℝ)⁻¹ • ∑ j, X j` in `existsUnique_fixedPoint_of_maxDistToMean`).

## Main definitions

* `Cslib.MachineLearning.Hopfield.Modern.patternMapAdj`: the map `v ↦ (i ↦ ⟪X i, v⟫)` into
  `EuclideanSpace ℝ ι`, whose operator norm equals the spectral norm `‖X‖₂` for finite `ι`.
* `Cslib.MachineLearning.Hopfield.Modern.jacobian`: the covariance-form Jacobian operator
  `β • (∑ i, p_i • X_i X_iᵀ - f(ξ) f(ξ)ᵀ)`.

## Main results

* `Cslib.MachineLearning.Hopfield.Modern.hasFDerivAt_update`: `jacobian β X ξ` is the Fréchet
  derivative of `update β X` at `ξ`.
* `Cslib.MachineLearning.Hopfield.Modern.opNorm_patternMapAdj_sq_le`:
  `‖patternMapAdj X‖ ^ 2 ≤ |ι| * ‖X‖ ^ 2`.
* `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_two_mul`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_softmax_ge_of_le_half`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_softmax_ge`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_lt_of_softmax_ge`: spectral-norm bounds
  corresponding to [Ramsauer2021, Appendix A.1.5, Lemma A2] (with `ε ≤ 1 / 2` restored in the
  quadratic bound).
* `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_center`,
  `Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_maxDistToMean`,
  `Cslib.MachineLearning.Hopfield.Modern.contractingWith_update_of_center`,
  `Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_of_center`,
  `Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_of_maxDistToMean`: uniform
  Jacobian bound and unique global fixed point corresponding to
  [Ramsauer2021, Appendix A.1.5, Lemma A3].

## References

* [H. Ramsauer et al., *Hopfield Networks is All You Need*][Ramsauer2021], Appendix A.1.5
  (Lemmas A2 and A3).
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Modern

open Cslib.ForMathlib (softmax softmax_nonneg softmax_apply_le_one sum_softmax_eq_one
  continuous_softmax hasFDerivAt_softmax_apply)
open Filter
open scoped BigOperators NNReal RealInnerProductSpace Topology

section Jacobian

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous linear map `Xᵀ : E →L[ℝ] EuclideanSpace ℝ ι` sending `v ↦ (i ↦ ⟪X i, v⟫)`. -/
def patternMapAdj (X : ι → E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : ι => innerSL ℝ (X i))

/-- Coordinate evaluation of `patternMapAdj X v`. -/
@[simp]
theorem patternMapAdj_apply (X : ι → E) (v : E) (i : ι) :
    (patternMapAdj X v).ofLp i = ⟪X i, v⟫ := by
  simp [patternMapAdj]

variable [Fintype ι]

/-- Frobenius bound on the spectral norm: `‖patternMapAdj X‖ ^ 2 ≤ |ι| * ‖X‖ ^ 2`. -/
theorem opNorm_patternMapAdj_sq_le (X : ι → E) :
    ‖patternMapAdj X‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖X‖ ^ 2 := by
  have hle : ‖patternMapAdj X‖ ≤ Real.sqrt ((Fintype.card ι : ℝ) * ‖X‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hsq : ‖patternMapAdj X v‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : ι, ‖(patternMapAdj X v).ofLp i‖ ^ 2
          ≤ ∑ _i : ι, ‖X‖ ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [patternMapAdj_apply, Real.norm_eq_abs, sq_abs]
            have h1 := (abs_real_inner_le_norm (X i) v).trans
              (mul_le_mul_of_nonneg_right (norm_le_pi_norm X i) (norm_nonneg v))
            nlinarith [sq_abs ⟪X i, v⟫, abs_nonneg ⟪X i, v⟫]
        _ = (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ‖v‖ ^ 2 := by simp [mul_assoc]
    have hrt := Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι : ℝ) * ‖X‖ ^ 2)
    rw [← hrt, ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt (by positivity))

/-- Jacobian `J(ξ) = β • (∑ i, p_i • X_i X_iᵀ - f(ξ) f(ξ)ᵀ)` of `update β X` at `ξ`, as a
continuous linear operator on `E` ([Ramsauer2021, Appendix A.1.5]). -/
def jacobian (β : ℝ) (X : ι → E) (ξ : E) : E →L[ℝ] E :=
  β • ((∑ i : ι,
      softmax (β • fun j => ⟪X j, ξ⟫) i • (innerSL ℝ (X i)).smulRight (X i)) -
    (innerSL ℝ (update β X ξ)).smulRight (update β X ξ))

/-- Action of `jacobian β X ξ` on a vector `v`. -/
theorem jacobian_apply (β : ℝ) (X : ι → E) (ξ v : E) :
    jacobian β X ξ v =
      β • ((∑ i : ι, (softmax (β • fun j => ⟪X j, ξ⟫) i * ⟪X i, v⟫) • X i) -
        ⟪update β X ξ, v⟫ • update β X ξ) := by
  simp [jacobian, smul_smul]

/-- `jacobian β X ξ` is the Fréchet derivative of `update β X` at `ξ`. -/
theorem hasFDerivAt_update (β : ℝ) (X : ι → E) (ξ : E) :
    HasFDerivAt (update β X) (jacobian β X ξ) ξ := by
  have hlin : HasFDerivAt (fun y : E => β • fun j : ι => ⟪X j, y⟫)
      (ContinuousLinearMap.pi fun j => β • innerSL ℝ (X j)) ξ :=
    hasFDerivAt_pi.2 fun j => (innerSL ℝ (X j)).hasFDerivAt.const_mul β
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasFDerivAt_softmax_apply (β • fun j => ⟪X j, ξ⟫) i).comp ξ hlin).smul_const (X i)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => update_def β X y)).congr_fderiv ?_
  ext v
  rw [jacobian_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, innerSL_apply_apply, smul_eq_mul,
    update_def, sum_inner, real_inner_smul_left, Finset.smul_sum, smul_sub,
    ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • X i) ?_
  have hpull : ∑ x : ι, softmax (β • fun j => ⟪X j, ξ⟫) i *
        softmax (β • fun j => ⟪X j, ξ⟫) x * (β * ⟪X x, v⟫) =
      β * ((∑ x : ι, softmax (β • fun j => ⟪X j, ξ⟫) x * ⟪X x, v⟫) *
        softmax (β • fun j => ⟪X j, ξ⟫) i) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull]
  ring

/-- `jacobian β X` depends continuously on `ξ`. -/
@[fun_prop]
theorem continuous_jacobian (β : ℝ) (X : ι → E) : Continuous (jacobian β X) := by
  have hsm : Continuous (fun ξ : E => softmax (β • fun j => ⟪X j, ξ⟫)) :=
    continuous_softmax.comp
      ((continuous_pi fun j => (innerSL ℝ (X j)).continuous).const_smul β)
  have hA : Continuous (fun ξ : E =>
      ∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i • (innerSL ℝ (X i)).smulRight (X i)) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp hsm).smul continuous_const
  have hf := continuous_update β X
  have hB : Continuous (fun ξ : E => (innerSL ℝ (update β X ξ)).smulRight (update β X ξ)) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous.comp
      ((innerSL ℝ).continuous.comp hf)).clm_apply hf
  exact (hA.sub hB).const_smul β

/-- `jacobian β X ξ` is symmetric as a linear map on `E`. -/
theorem isSymmetric_jacobian (β : ℝ) (X : ι → E) (ξ : E) :
    (jacobian β X ξ).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, jacobian_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (X i) u]; ring
  · rw [real_inner_comm (update β X ξ) u]; ring

private theorem inner_jacobian_self_eq_sub_sq (β : ℝ) (X : ι → E) (ξ v : E) :
    ⟪jacobian β X ξ v, v⟫ =
      β * ((∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i * ⟪X i, v⟫ ^ 2) -
        (∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i * ⟪X i, v⟫) ^ 2) := by
  simp only [jacobian_apply, real_inner_smul_left, inner_sub_left, sum_inner, update_def, sq,
    mul_assoc]

/-- Covariance quadratic-form identity ([Ramsauer2021, Appendix A.1.5]):
`⟪jacobian β X ξ v, v⟫ = β * ∑ i, p_i * ⟪X i - update β X ξ, v⟫ ^ 2`. -/
theorem inner_jacobian_self (β : ℝ) (X : ι → E) (ξ v : E) :
    ⟪jacobian β X ξ v, v⟫ =
      β * ∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i * ⟪X i - update β X ξ, v⟫ ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [inner_jacobian_self_eq_sub_sq]
  set p := softmax (β • fun j => ⟪X j, ξ⟫)
  set μ : ℝ := ∑ i : ι, p i * ⟪X i, v⟫
  have hμ : ⟪update β X ξ, v⟫ = μ := by
    simp only [update_def, sum_inner, real_inner_smul_left, μ, p]
  rw [inner_jacobian_self_eq_sub_sq]
  congr 1
  have hterm (i : ι) : p i * ⟪X i - update β X ξ, v⟫ ^ 2 =
      p i * ⟪X i, v⟫ ^ 2 - 2 * μ * (p i * ⟪X i, v⟫) + μ ^ 2 * p i := by
    rw [inner_sub_left, hμ]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_softmax_eq_one]
  dsimp only [μ]
  ring

private theorem norm_jacobian_le_of_inner_le {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (X : ι → E) (ξ : E) (hub : [Nonempty ι] → ∀ v : E, ⟪jacobian β X ξ v, v⟫ ≤ C * ‖v‖ ^ 2) :
    ‖jacobian β X ξ‖ ≤ C := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have h0 : jacobian β X ξ = 0 := by ext v; simp [jacobian_apply, update_def]
    simpa only [h0, norm_zero] using hC
  · rw [(jacobian β X ξ).norm_eq_iSup_rayleighQuotient (isSymmetric_jacobian β X ξ)]
    refine ciSup_le fun v => ?_
    by_cases hv : v = 0
    · simpa [hv] using hC
    · have hnn : 0 ≤ ⟪jacobian β X ξ v, v⟫ := by
        rw [inner_jacobian_self]
        exact mul_nonneg hβ (Finset.sum_nonneg fun i _ =>
          mul_nonneg (softmax_nonneg _ i) (sq_nonneg _))
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, abs_div, abs_sq, abs_of_nonneg hnn,
        div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
      exact hub v

/-- **Jacobian spectral-norm bound** ([Ramsauer2021, Appendix A.1.5, Lemma A2, first inequality]):
for `0 ≤ β` and `∀ i, p_i * (1 - p_i) ≤ m` (in particular `m = max_i p_i (1 - p_i)`),
`‖jacobian β X ξ‖ ≤ 2 * β * ‖patternMapAdj X‖ ^ 2 * m`. Combined with
`opNorm_patternMapAdj_sq_le`, this is at most `2 * β * |ι| * ‖X‖ ^ 2 * m`. -/
theorem norm_jacobian_le_two_mul {β m : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (ξ : E)
    (hm : ∀ i : ι,
      softmax (β • fun j => ⟪X j, ξ⟫) i * (1 - softmax (β • fun j => ⟪X j, ξ⟫) i) ≤ m) :
    ‖jacobian β X ξ‖ ≤ 2 * β * ‖patternMapAdj X‖ ^ 2 * m := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have hJ : jacobian β X ξ = 0 := by
      ext v
      simp [jacobian_apply, update_def]
    have hP : patternMapAdj X = 0 := by
      ext v i
      exact isEmptyElim i
    simp [hJ, hP]
  · obtain ⟨i₀⟩ := hne
    have : Nonempty ι := ⟨i₀⟩
    have hm0 : 0 ≤ m :=
      (mul_nonneg (softmax_nonneg _ i₀) (sub_nonneg.mpr (softmax_apply_le_one _ i₀))).trans (hm i₀)
    refine norm_jacobian_le_of_inner_le hβ (by positivity) X ξ fun v => ?_
    set p := softmax (β • fun j => ⟪X j, ξ⟫)
    let u : ι → ℝ := fun i => ⟪X i, v⟫
    have hdiag : ∑ i : ι, 4 * (p i ^ 2 * u i ^ 2) ≤
        ∑ i : ι, ∑ j : ι, p i * p j * (u i + u j) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        (by ring : 4 * (p i ^ 2 * u i ^ 2) = p i * p i * (u i + u i) ^ 2).trans_le <|
          Finset.single_le_sum
            (f := fun j => p i * p j * (u i + u j) ^ 2)
            (fun j _ => mul_nonneg (mul_nonneg (softmax_nonneg _ i) (softmax_nonneg _ j))
              (sq_nonneg _)) (Finset.mem_univ i)
    have hexpand : ∑ i : ι, ∑ j : ι, p i * p j * (u i + u j) ^ 2 =
        2 * (∑ i : ι, p i * u i ^ 2) + 2 * (∑ i : ι, p i * u i) ^ 2 := by
      have ht (i j : ι) : p i * p j * (u i + u j) ^ 2 =
          (p i * u i ^ 2) * p j + 2 * ((p i * u i) * (p j * u j)) + p i * (p j * u j ^ 2) := by
        ring
      have hp_sum : ∑ k : ι, p k = 1 := sum_softmax_eq_one _
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum]
      ring
    have hsum_m : (∑ i : ι, p i * u i ^ 2) - (∑ i : ι, p i ^ 2 * u i ^ 2) ≤
        m * ∑ i : ι, u i ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (hm i) (sq_nonneg (u i))
        linarith
    have hu : ∑ i : ι, u i ^ 2 ≤ ‖patternMapAdj X‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ∑ i : ι, u i ^ 2 = ‖patternMapAdj X v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by simp [u, Real.norm_eq_abs, sq_abs]
      rw [h1, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((patternMapAdj X).le_opNorm v) 2
    rw [← Finset.mul_sum, hexpand] at hdiag
    have hvar : (∑ i : ι, p i * u i ^ 2) - (∑ i : ι, p i * u i) ^ 2 ≤
        2 * m * (‖patternMapAdj X‖ ^ 2 * ‖v‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * m)]
    rw [inner_jacobian_self_eq_sub_sq]
    linarith [mul_le_mul_of_nonneg_left hvar hβ]

private theorem norm_jacobian_le_two_mul_card {β m : ℝ} (hβ : 0 ≤ β) (hm0 : 0 ≤ m)
    (X : ι → E) (ξ : E)
    (hm : ∀ i : ι,
      softmax (β • fun j => ⟪X j, ξ⟫) i * (1 - softmax (β • fun j => ⟪X j, ξ⟫) i) ≤ m) :
    ‖jacobian β X ξ‖ ≤ 2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * m :=
  (norm_jacobian_le_two_mul hβ X ξ hm).trans <| by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (opNorm_patternMapAdj_sq_le X) (by positivity : 0 ≤ 2 * β)) hm0
    linarith

/-- **Quadratic-in-`ε` Jacobian bound** ([Ramsauer2021, Appendix A.1.5, Lemma A2], with the omitted
guard `ε ≤ 1 / 2` restored): if `0 ≤ β`, `1 - ε ≤ softmax (β • ⟪X ·, ξ⟫) i`, and `ε ≤ 1 / 2`, then
`‖jacobian β X ξ‖ ≤ 2 * β * |ι| * ‖X‖ ^ 2 * (ε - ε ^ 2)`. -/
theorem norm_jacobian_le_of_softmax_ge_of_le_half {β ε : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (ξ : E) (i : ι)
    (hp : 1 - ε ≤ softmax (β • fun j => ⟪X j, ξ⟫) i) (hε : ε ≤ 1 / 2) :
    ‖jacobian β X ξ‖ ≤ 2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * (ε - ε ^ 2) := by
  classical
  have : Nonempty ι := ⟨i⟩
  set p := softmax (β • fun j => ⟪X j, ξ⟫)
  have hε0 : 0 ≤ ε := by linarith [softmax_apply_le_one (β • fun j => ⟪X j, ξ⟫) i]
  refine norm_jacobian_le_two_mul_card hβ (by nlinarith) X ξ fun j => ?_
  by_cases hji : j = i
  · subst hji; nlinarith [softmax_apply_le_one (β • fun k => ⟪X k, ξ⟫) j]
  · have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
    rw [sum_softmax_eq_one] at hsum
    have hpj : p j ≤ 1 - p i := by
      linarith [Finset.single_le_sum (fun k _ => softmax_nonneg (β • fun r => ⟪X r, ξ⟫) k)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    nlinarith [softmax_nonneg (β • fun r => ⟪X r, ξ⟫) j]

private theorem norm_jacobian_le_of_softmax_ge_min {β ε : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (ξ : E) (i : ι) (hp : 1 - ε ≤ softmax (β • fun j => ⟪X j, ξ⟫) i) :
    ‖jacobian β X ξ‖ ≤
      2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * (min ε (1 / 2) - min ε (1 / 2) ^ 2) := by
  rcases le_total ε (1 / 2) with hε | hε
  · rw [min_eq_left hε]
    exact norm_jacobian_le_of_softmax_ge_of_le_half hβ X ξ i hp hε
  · rw [min_eq_right hε]
    exact norm_jacobian_le_two_mul_card hβ (by norm_num) X ξ fun j => by
      nlinarith [sq_nonneg (softmax (β • fun r => ⟪X r, ξ⟫) j - 1 / 2)]

/-- **Linear-in-`ε` Jacobian bound** ([Ramsauer2021, Appendix A.1.5, Lemma A2], valid without
`ε ≤ 1 / 2`): if `0 ≤ β` and `1 - ε ≤ softmax (β • ⟪X ·, ξ⟫) i`, then
`‖jacobian β X ξ‖ ≤ 2 * β * |ι| * ‖X‖ ^ 2 * ε`. -/
theorem norm_jacobian_le_of_softmax_ge {β ε : ℝ} (hβ : 0 ≤ β)
    (X : ι → E) (ξ : E) (i : ι) (hp : 1 - ε ≤ softmax (β • fun j => ⟪X j, ξ⟫) i) :
    ‖jacobian β X ξ‖ ≤ 2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ε :=
  (norm_jacobian_le_of_softmax_ge_min hβ X ξ i hp).trans <|
    mul_le_mul_of_nonneg_left
      (by linarith [min_le_left ε (1 / 2), sq_nonneg (min ε (1 / 2))]) (by positivity)

/-- **Strict linear-in-`ε` Jacobian bound** ([Ramsauer2021, Appendix A.1.5, Lemma A2], valid without
`ε ≤ 1 / 2`): for `0 < β`, `0 < ‖X‖`, and `0 < ε`, if `1 - ε ≤ softmax (β • ⟪X ·, ξ⟫) i`, then
`‖jacobian β X ξ‖ < 2 * β * |ι| * ‖X‖ ^ 2 * ε`. -/
theorem norm_jacobian_lt_of_softmax_ge {β ε : ℝ} (hβ : 0 < β) (X : ι → E) (hM : 0 < ‖X‖)
    (hε : 0 < ε) (ξ : E) (i : ι) (hp : 1 - ε ≤ softmax (β • fun j => ⟪X j, ξ⟫) i) :
    ‖jacobian β X ξ‖ < 2 * β * (Fintype.card ι : ℝ) * ‖X‖ ^ 2 * ε := by
  have : Nonempty ι := ⟨i⟩
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  exact (norm_jacobian_le_of_softmax_ge_min hβ.le X ξ i hp).trans_lt <|
    mul_lt_mul_of_pos_left
      (by linarith [min_le_left ε (1 / 2), sq_pos_of_pos ht]) (by positivity)

/-- **Center-based Jacobian bound** (generalizing [Ramsauer2021, Appendix A.1.5, Lemma A3]): if
`0 ≤ β` and `∀ i, ‖X i - a‖ ≤ R`, then `‖jacobian β X ξ‖ ≤ β * R ^ 2` for every `ξ : E`. -/
theorem norm_jacobian_le_of_center {β R : ℝ} (hβ : 0 ≤ β) (X : ι → E) (a ξ : E)
    (ha : ∀ i : ι, ‖X i - a‖ ≤ R) :
    ‖jacobian β X ξ‖ ≤ β * R ^ 2 := by
  refine norm_jacobian_le_of_inner_le hβ (by positivity) X ξ fun v => ?_
  set p := softmax (β • fun j => ⟪X j, ξ⟫)
  set μ : ℝ := ∑ i : ι, p i * ⟪X i, v⟫
  set c : ℝ := ⟪a, v⟫
  have hid : ∑ i : ι, p i * ⟪X i - a, v⟫ ^ 2 =
      (∑ i : ι, p i * ⟪X i, v⟫ ^ 2) - μ ^ 2 + (μ - c) ^ 2 := by
    have ht (i : ι) : p i * ⟪X i - a, v⟫ ^ 2 =
        p i * ⟪X i, v⟫ ^ 2 - 2 * c * (p i * ⟪X i, v⟫) + c ^ 2 * p i := by
      rw [inner_sub_left]
      ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_softmax_eq_one]
    dsimp only [μ]
    ring
  have hle : ∑ i : ι, p i * ⟪X i - a, v⟫ ^ 2 ≤ R ^ 2 * ‖v‖ ^ 2 :=
    (Finset.sum_le_sum (g := fun i => p i * (R ^ 2 * ‖v‖ ^ 2)) fun i _ =>
      mul_le_mul_of_nonneg_left (by
      have h1 := (abs_real_inner_le_norm (X i - a) v).trans
        (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg v))
      nlinarith [sq_abs ⟪X i - a, v⟫, abs_nonneg ⟪X i - a, v⟫])
      (softmax_nonneg _ i)).trans_eq (by rw [← Finset.sum_mul, sum_softmax_eq_one, one_mul])
  rw [inner_jacobian_self_eq_sub_sq]
  have hvar : (∑ i : ι, p i * ⟪X i, v⟫ ^ 2) - μ ^ 2 ≤ R ^ 2 * ‖v‖ ^ 2 := by
    linarith [sq_nonneg (μ - c)]
  linarith [mul_le_mul_of_nonneg_left hvar hβ]

/-- **Uniform Jacobian bound in terms of `m_max`** ([Ramsauer2021, Appendix A.1.5, Lemma A3]):
`‖jacobian β X ξ‖ ≤ β * ‖fun i => X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j‖ ^ 2`. -/
theorem norm_jacobian_le_maxDistToMean {β : ℝ} (hβ : 0 ≤ β) (X : ι → E) (ξ : E) :
    ‖jacobian β X ξ‖ ≤ β * ‖fun i => X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j‖ ^ 2 :=
  norm_jacobian_le_of_center hβ X ((Fintype.card ι : ℝ)⁻¹ • ∑ j, X j) ξ fun i =>
    norm_le_pi_norm (fun k => X k - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j) i

/-- If `0 ≤ β`, `β * R ^ 2 < 1`, and `∀ i, ‖X i - a‖ ≤ R`, then `update β X` is a global
contraction on `E` with constant `β * R ^ 2`. -/
theorem contractingWith_update_of_center {β R : ℝ} (hβ : 0 ≤ β) (hlt : β * R ^ 2 < 1)
    (X : ι → E) (a : E) (ha : ∀ i : ι, ‖X i - a‖ ≤ R) :
    ContractingWith ⟨β * R ^ 2, by positivity⟩ (update β X) :=
  ⟨hlt, lipschitzOnWith_univ.mp <|
    Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun ξ _ => (hasFDerivAt_update β X ξ).hasFDerivWithinAt)
      (fun ξ _ => norm_jacobian_le_of_center hβ X a ξ ha) convex_univ⟩

/-- **Unique global fixed point** (generalizing [Ramsauer2021, Appendix A.1.5, Lemma A3], without
assuming `CompleteSpace E`): if `0 ≤ β`, `β * R ^ 2 < 1`, and `∀ i, ‖X i - a‖ ≤ R`, then
`update β X` has a unique fixed point `ξ_star` in all of `E`, and every orbit converges to
`ξ_star`. -/
theorem existsUnique_fixedPoint_of_center {β R : ℝ} (hβ : 0 ≤ β) (hlt : β * R ^ 2 < 1)
    (X : ι → E) (a : E) (ha : ∀ i : ι, ‖X i - a‖ ≤ R) :
    ∃ ξ_star : E, update β X ξ_star = ξ_star ∧
      (∀ y, update β X y = y → y = ξ_star) ∧
      ∀ ξ₀, Tendsto (fun t => (update β X)^[t] ξ₀) atTop (𝓝 ξ_star) := by
  have hcon := contractingWith_update_of_center hβ hlt X a ha
  rcases isEmpty_or_nonempty ι with _ | hne
  · have h0 : ∀ y, update β X y = 0 := fun y => by simp [update_def]
    refine ⟨0, h0 0, fun y hy => by rw [← hy, h0], fun ξ₀ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Function.iterate_succ_apply', h0]
  · obtain ⟨i₀⟩ := hne
    have : Nonempty ι := ⟨i₀⟩
    set K : Set E := convexHull ℝ (Set.range X)
    have hKc : IsComplete K := ((Set.finite_range X).isCompact_convexHull ℝ).isComplete
    have hmaps : Set.MapsTo (update β X) K K := fun ξ _ => update_mem_convexHull β X ξ
    have hconK : ContractingWith ⟨β * R ^ 2, by positivity⟩ (hmaps.restrict _ K K) :=
      ⟨hlt, fun x y => hcon.toLipschitzWith x.val y.val⟩
    obtain ⟨ξ_star, _, hfix, _, _⟩ :=
      hconK.exists_fixedPoint' hKc hmaps (subset_convexHull ℝ _ ⟨i₀, rfl⟩) (edist_ne_top _ _)
    refine ⟨ξ_star, hfix, fun y hy => hcon.fixedPoint_unique' hy hfix, fun ξ₀ => ?_⟩
    obtain ⟨y, _, hy_fix, hy_lim, _⟩ :=
      hconK.exists_fixedPoint' hKc hmaps (update_mem_convexHull β X ξ₀) (edist_ne_top _ _)
    rw [hcon.fixedPoint_unique' hy_fix hfix] at hy_lim
    exact (tendsto_add_atTop_iff_nat 1).mp <|
      hy_lim.congr fun t => (Function.iterate_succ_apply (update β X) t ξ₀).symm

/-- **Unique global fixed point when `β * m_max ^ 2 < 1`** ([Ramsauer2021, Appendix A.1.5,
Lemma A3], stated over all of `E` rather than arbitrary non-invariant compact sets). -/
theorem existsUnique_fixedPoint_of_maxDistToMean {β : ℝ} (hβ : 0 ≤ β) (X : ι → E)
    (hlt : β * ‖fun i => X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j‖ ^ 2 < 1) :
    ∃ ξ_star : E, update β X ξ_star = ξ_star ∧
      (∀ y, update β X y = y → y = ξ_star) ∧
      ∀ ξ₀, Tendsto (fun t => (update β X)^[t] ξ₀) atTop (𝓝 ξ_star) :=
  existsUnique_fixedPoint_of_center hβ hlt X ((Fintype.card ι : ℝ)⁻¹ • ∑ j, X j) fun i =>
    norm_le_pi_norm (fun k => X k - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j) i

end Jacobian

/-! ### Lemma A2 and Lemma A3 counterexample witnesses -/

/-- Boundary witness for Lemma A2: without `ε ≤ 1 / 2`, the quadratic bound
`‖jacobian β X ξ‖ ≤ 2 * β * |ι| * ‖X‖ ^ 2 * (ε - ε ^ 2)` fails even for `ε = 3 / 4 ∈ (1 / 2, 1)`. -/
private example :
    let X : Fin 2 → ℝ := ![1, -1]
    let ε : ℝ := 3 / 4
    1 - ε ≤ softmax ((1 : ℝ) • fun j => ⟪X j, (0 : ℝ)⟫) 0 ∧
      2 * (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * ‖X‖ ^ 2 * (ε - ε ^ 2) <
        ‖jacobian 1 X (0 : ℝ)‖ := by
  intro X ε
  have hsm (i : Fin 2) : softmax ((1 : ℝ) • fun j => ⟪X j, (0 : ℝ)⟫) i = 1 / 2 := by
    simp [softmax]
  have hX : ‖X‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) ?_
    · fin_cases i <;> simp [X]
    · simpa [X] using norm_le_pi_norm X 0
  have hJ1 : jacobian 1 X (0 : ℝ) 1 = 1 := by
    rw [jacobian_apply, update_def]
    simp only [hsm]
    simp [Fin.sum_univ_two, X]
    norm_num
  have hJnorm : (1 : ℝ) ≤ ‖jacobian 1 X (0 : ℝ)‖ := by
    simpa [hJ1] using (jacobian 1 X (0 : ℝ)).le_opNorm 1
  refine ⟨by rw [hsm 0]; norm_num [ε], ?_⟩
  rw [hX, Fintype.card_fin]
  dsimp only [ε]
  norm_num
  linarith

/-- Boundary witness for Lemma A3: when `β * m_max ^ 2 < 1`, a nonempty compact set that is not
`update`-invariant (`{2}`) need not contain a fixed point of `update`. -/
private example :
    let X : Fin 2 → ℝ := ![1, -1]
    (1 / 2 : ℝ) * ‖fun i => X i - (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j, X j‖ ^ 2 < 1 ∧
      IsCompact ({2} : Set ℝ) ∧
      ∀ y ∈ ({2} : Set ℝ), update (1 / 2) X y ≠ y := by
  intro X
  have hmean : (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, X j = 0 := by
    rw [Fin.sum_univ_two]
    simp [X]
  have hX : ‖X‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    fin_cases i <;> simp [X]
  refine ⟨?_, isCompact_singleton, fun y hy hfix => ?_⟩
  · simp only [hmean, sub_zero]
    nlinarith [norm_nonneg X]
  · rw [Set.mem_singleton_iff.mp hy] at hfix
    have hle := norm_update_le (1 / 2 : ℝ) X 2
    rw [hfix, Real.norm_ofNat] at hle
    linarith

end Cslib.MachineLearning.Hopfield.Modern
