/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral

/-!
# Quotient POVMs, probability scaling, and Euclidean Lipschitz stability

Given a finite family of positive semidefinite matrices `E : α → Matrix ι ι ℂ` with sum
`M = ∑ b, E b`, conjugating each `E a` by the Moore-Penrose pseudoinverse square root of `M`
and completing on the kernel of `M` at a default outcome `a₀` defines a valid POVM on the
original space `ℂ^ι` without dimension dilation (`Cslib.Quantum.POVM.quotient`). Sandwiching
its effects by `√M` recovers `E a` exactly (`Cslib.Quantum.POVM.sqrt_mul_quotient_effect_mul_sqrt`).

This module also provides basic reusable POVM facts on vector states: quadratic homogeneity under
scalar multiplication (`Cslib.Quantum.POVM.prob_smul`, `Cslib.Quantum.POVM.prob_real_smul`,
`Cslib.Quantum.POVM.prob_eq_norm_sq_mul_normalize`), `2`-Lipschitz stability of subset outcome
probabilities on subnormalized vectors (`Cslib.Quantum.POVM.abs_sum_prob_sub_le_two_mul_norm_sub`),
and nonemptiness of the outcome type on any nonempty register
(`Cslib.Quantum.POVM.nonempty_outcomes`).

## Main definitions

* `Cslib.Quantum.POVM.quotient`: the pseudoinverse-conjugated POVM on `ℂ^ι` with kernel completion.

## Main results

* `Cslib.Quantum.POVM.sqrt_mul_quotient_effect_mul_sqrt`: conjugating `POVM.quotient` by
  `√(∑ b, E b)` recovers each original effect `E a`.
* `Cslib.Quantum.POVM.prob_smul`, `Cslib.Quantum.POVM.prob_real_smul`,
  `Cslib.Quantum.POVM.prob_eq_norm_sq_mul_normalize`: quadratic scaling of POVM probabilities
  under scalar multiplication and normalization.
* `Cslib.Quantum.POVM.abs_sum_prob_sub_le_two_mul_norm_sub`: `2`-Lipschitz continuity of subset
  outcome probabilities on the closed unit ball.
* `Cslib.Quantum.POVM.nonempty_outcomes`: any POVM on a nonempty register has a nonempty outcome
  type.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004] (§2).
* [Bavarian, Vidick and Yuen, §6.1][BavarianVidickYuen2022] (arXiv:1509.07466v2, printed pp. 34-36)
  for the pseudoinverse-conjugated quotient POVM construction without dimension dilation.
-/

public section

namespace Cslib.Quantum.POVM

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

private noncomputable def invSqrtMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) M

private noncomputable def kerProjMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (0 : ℝ) else 1) M

private noncomputable def suppProjMat (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) M

private theorem isHermitian_cfc (M : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    (cfc f M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f M)

private theorem posSemidef_kerProjMat {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (kerProjMat M).PosSemidef := by
  rw [kerProjMat, ← Matrix.nonneg_iff_posSemidef, ← cfc_zero ℝ M]
  exact hM.cfc_le_cfc_iff.mpr fun _ => by split_ifs <;> norm_num

private theorem invSqrtMat_mul_self_add_kerProj {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    invSqrtMat M * M * invSqrtMat M + kerProjMat M = 1 := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  have h1 : invSqrtMat M * M =
      cfc (fun x : ℝ => (if 0 < x then (Real.sqrt x)⁻¹ else 0) * x) M := by
    conv_lhs =>
      rhs
      rw [← cfc_id ℝ M (ha := hH.isSelfAdjoint)]
    exact (cfc_mul _ id M (hc _) continuousOn_id).symm
  have h2 : invSqrtMat M * M * invSqrtMat M =
      cfc (fun x : ℝ => (if 0 < x then (Real.sqrt x)⁻¹ else 0) * x *
        (if 0 < x then (Real.sqrt x)⁻¹ else 0)) M := by
    rw [h1]
    exact (cfc_mul _ _ M (hc _) (hc _)).symm
  rw [h2, kerProjMat, ← cfc_add (R := ℝ) (a := M) (hf := hc _) (hg := hc _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_const_one ℝ M (ha := hH.isSelfAdjoint))
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp only [hpos, ↓reduceIte, add_zero]
    rw [mul_right_comm, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [hpos]

private theorem sqrt_mul_invSqrtMat {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * invSqrtMat M = suppProjMat M := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    invSqrtMat, suppProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine cfc_congr fun x hx => ?_
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp only [hpos, ↓reduceIte, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  · simp [hpos]

private theorem invSqrtMat_mul_sqrt {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    invSqrtMat M * CFC.sqrt M = suppProjMat M := by
  have hS : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  have hI : (invSqrtMat M)ᴴ = invSqrtMat M := (isHermitian_cfc M _).eq
  have hP : (suppProjMat M)ᴴ = suppProjMat M := (isHermitian_cfc M _).eq
  rw [← conjTranspose_conjTranspose (invSqrtMat M * CFC.sqrt M), conjTranspose_mul, hS, hI,
    sqrt_mul_invSqrtMat hM, hP]

private theorem sqrt_mul_kerProjMat {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * kerProjMat M = 0 := by
  have hH := hM.isHermitian
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    kerProjMat, ← cfc_mul _ _ M (hc _) (hc _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_zero ℝ M)
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  by_cases hpos : 0 < hH.eigenvalues i
  · simp [hpos]
  · have hzero : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg i)
    simp [hzero]

private theorem suppProjMat_add_kerProjMat {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    suppProjMat M + kerProjMat M = 1 := by
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix M
  rw [suppProjMat, kerProjMat, ← cfc_add (R := ℝ) (a := M) (hf := hc _) (hg := hc _)]
  refine (cfc_congr fun x _ => ?_).trans (cfc_const_one ℝ M (ha := hM.isSelfAdjoint))
  by_cases hpos : 0 < x <;> simp [hpos]

private theorem suppProjMat_mul_eq_of_le {E M : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hM : M.PosSemidef) (hEM : E ≤ M) :
    suppProjMat M * E * suppProjMat M = E := by
  set P := kerProjMat M
  have hPh : Pᴴ = P := (isHermitian_cfc M _).eq
  have hP0 : P * M * P = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self M hM.nonneg, Matrix.mul_assoc, Matrix.mul_assoc,
      sqrt_mul_kerProjMat hM, Matrix.mul_zero, Matrix.mul_zero]
  have hPEP0 : P * E * P = 0 := by
    have hlow : 0 ≤ P * E * P := by
      simpa only [hPh] using (hE.conjTranspose_mul_mul_same P).nonneg
    have hhigh : P * E * P ≤ 0 := by
      rw [← hP0]
      have hdiff := (Matrix.le_iff.mp hEM).conjTranspose_mul_mul_same P
      rw [hPh, Matrix.mul_sub, Matrix.sub_mul] at hdiff
      exact Matrix.le_iff.mpr hdiff
    exact le_antisymm hhigh hlow
  have hEP : E * P = 0 := by
    set L := CFC.sqrt E
    have hLh : Lᴴ = L := (CFC.sqrt_nonneg E).posSemidef.isHermitian.eq
    have hL2 : L * L = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
    have hLP0 : (L * P)ᴴ * (L * P) = 0 := by
      rw [conjTranspose_mul, hPh, hLh, Matrix.mul_assoc, ← Matrix.mul_assoc L L, hL2,
        ← Matrix.mul_assoc, hPEP0]
    have hLP : L * P = 0 :=
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hLP0, trace_zero])
    rw [← hL2, Matrix.mul_assoc, hLP, Matrix.mul_zero]
  have hPE : P * E = 0 := by
    rw [← conjTranspose_conjTranspose (P * E), conjTranspose_mul, hPh, hE.isHermitian.eq, hEP,
      conjTranspose_zero]
  have hS : suppProjMat M = 1 - P := eq_sub_of_add_eq (suppProjMat_add_kerProjMat hM.isHermitian)
  rw [hS, sub_mul, one_mul, hPE, sub_zero, mul_sub, mul_one, hEP, sub_zero]

/-- Given a family of positive semidefinite matrices `E : α → Matrix ι ι ℂ` with sum
`M = ∑ b, E b`, construct a POVM on `ℂ^ι` by conjugating each `E a` by the pseudoinverse square
root of `M` and assigning the kernel projector of `M` to a default outcome `a₀`. -/
noncomputable def quotient [DecidableEq α] (E : α → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a₀ : α) : POVM α ι where
  effect a :=
    let M := ∑ b, E b
    invSqrtMat M * E a * invSqrtMat M + if a = a₀ then kerProjMat M else 0
  posSemidef a := by
    set M := ∑ b, E b
    have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
    have hinv : (invSqrtMat M)ᴴ = invSqrtMat M := (isHermitian_cfc M _).eq
    refine PosSemidef.add ?_ ?_
    · simpa only [hinv] using (hE a).conjTranspose_mul_mul_same (invSqrtMat M)
    · split_ifs
      · exact posSemidef_kerProjMat hM.isHermitian
      · exact PosSemidef.zero
  sum_effect := by
    set M := ∑ b, E b
    have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact invSqrtMat_mul_self_add_kerProj hM

/-- Conjugating each effect of `POVM.quotient E hE a₀` by `√(∑ b, E b)` recovers `E a`,
annihilating the kernel completion on `a₀`. -/
@[simp, scoped grind =]
theorem sqrt_mul_quotient_effect_mul_sqrt [DecidableEq α] (E : α → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a₀ a : α) :
    CFC.sqrt (∑ b, E b) * (quotient E hE a₀).effect a * CFC.sqrt (∑ b, E b) = E a := by
  set M := ∑ b, E b
  have hM : M.PosSemidef := posSemidef_sum _ fun b _ => hE b
  have hEM : E a ≤ M :=
    Finset.single_le_sum (fun b _ => (hE b).nonneg) (Finset.mem_univ a)
  change CFC.sqrt M * (invSqrtMat M * E a * invSqrtMat M +
      if a = a₀ then kerProjMat M else 0) * CFC.sqrt M = E a
  rw [Matrix.mul_add, Matrix.add_mul]
  have hker : CFC.sqrt M * (if a = a₀ then kerProjMat M else 0) * CFC.sqrt M = 0 := by
    split_ifs
    · rw [sqrt_mul_kerProjMat hM, Matrix.zero_mul]
    · simp
  rw [hker, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sqrt_mul_invSqrtMat hM,
    Matrix.mul_assoc (suppProjMat M * E a), invSqrtMat_mul_sqrt hM]
  exact suppProjMat_mul_eq_of_le (hE a) hM hEM

/-- Scaling a state vector by `c : ℂ` scales every POVM outcome probability by `‖c‖ ^ 2`. -/
@[simp, scoped grind =]
theorem prob_smul (M : POVM α ι) (c : ℂ) (ψ : EuclideanSpace ℂ ι) (a : α) :
    M.prob (c • ψ) a = ‖c‖ ^ 2 * M.prob ψ a := by
  have hsmul : (c • ψ).ofLp = c • ψ.ofLp := rfl
  rw [POVM.prob, hsmul, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    POVM.prob]

/-- Scaling a state vector by a real scalar `r : ℝ` scales every POVM outcome probability by
`r ^ 2`. -/
@[simp, scoped grind =]
theorem prob_real_smul (M : POVM α ι) (r : ℝ) (ψ : EuclideanSpace ℂ ι) (a : α) :
    M.prob (r • ψ) a = r ^ 2 * M.prob ψ a := by
  have h : r • ψ = (r : ℂ) • ψ := by
    ext i
    simp [Complex.real_smul]
  rw [h, M.prob_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Every unnormalized outcome probability factors as the squared norm times the outcome
probability of the normalized state `NormedSpace.normalize ψ`. -/
theorem prob_eq_norm_sq_mul_normalize (M : POVM α ι) (ψ : EuclideanSpace ℂ ι) (a : α) :
    M.prob ψ a = ‖ψ‖ ^ 2 * M.prob (NormedSpace.normalize ψ) a := by
  conv_lhs => rw [← NormedSpace.norm_smul_normalize ψ]
  exact M.prob_real_smul ‖ψ‖ (NormedSpace.normalize ψ) a

/-- For any outcome subset `S` and subnormalized vectors `u, v` (`‖u‖ ≤ 1`, `‖v‖ ≤ 1`), the
total outcome probability on `S` is `2`-Lipschitz in the Euclidean norm. -/
theorem abs_sum_prob_sub_le_two_mul_norm_sub (M : POVM α ι) (S : Finset α)
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(∑ a ∈ S, M.prob u a) - (∑ a ∈ S, M.prob v a)| ≤ 2 * ‖u - v‖ := by
  set Q : Matrix ι ι ℂ := ∑ a ∈ S, M.effect a
  have hQ : Q.PosSemidef := posSemidef_sum _ fun a _ => M.posSemidef a
  set R : Matrix ι ι ℂ := CFC.sqrt Q
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  have hR2 : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  let f := toEuclideanCLM (𝕜 := ℂ) R
  have hprob (w : EuclideanSpace ℂ ι) : ∑ a ∈ S, M.prob w a = ‖f w‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [POVM.ofReal_prob]
    rw [← dotProduct_sum, ← sum_mulVec]
    change star w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) = (‖f w‖ : ℂ) ^ 2
    rw [← hR2, ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq]
    change star w.ofLp ⬝ᵥ ((R * R) *ᵥ w.ofLp) = star (R *ᵥ w.ofLp) ⬝ᵥ (R *ᵥ w.ofLp)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRh]
  have hle (w : EuclideanSpace ℂ ι) : ‖f w‖ ≤ ‖w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← hprob w, ← M.sum_prob w]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => POVM.prob_nonneg _ _ _
  rw [hprob u, hprob v]
  have hsub : |‖f u‖ - ‖f v‖| ≤ ‖u - v‖ :=
    (abs_norm_sub_norm_le _ _).trans <|
      (by rw [← map_sub] : ‖f u - f v‖ = ‖f (u - v)‖).trans_le (hle (u - v))
  have hadd : ‖f u‖ + ‖f v‖ ≤ 2 := by linarith [hle u, hle v]
  have hsq : |‖f u‖ ^ 2 - ‖f v‖ ^ 2| = |‖f u‖ - ‖f v‖| * (‖f u‖ + ‖f v‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  rw [hsq]
  nlinarith [abs_nonneg (‖f u‖ - ‖f v‖), norm_nonneg (f u), norm_nonneg (f v)]

/-- Any POVM on a nonempty finite register has a nonempty outcome type. -/
theorem nonempty_outcomes (M : POVM α ι) [Nonempty ι] : Nonempty α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := congrFun (congrFun M.sum_effect i) i
  simp [Finset.univ_eq_empty] at hsum

end Cslib.Quantum.POVM
