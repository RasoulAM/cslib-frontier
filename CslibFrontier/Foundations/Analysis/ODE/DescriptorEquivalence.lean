/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/DescriptorEquivalence.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorIndex
public import CslibFrontier.Foundations.Analysis.ODE.DescriptorTransferFunction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strict equivalence of descriptor systems

Two descriptor systems `E ż = F z + G u + b` and `E' ż' = F' z' + G' u + b'` are **strictly
equivalent** if an invertible change of the equations `R` and an invertible change of the unknowns
`U` turn one into the other: `R E = E' U`, `R F = F' U`, `R G = G'` and `R b = b'`. Then `z` solves
the first system exactly when `U z` solves the second, and everything that depends only on the
solutions or on the pencil `s E - F` agrees.

This is the strict equivalence of the matrix pencils `s E - F` and `s E' - F'`, with the inputs and
the constant term carried along. The unknowns of the two systems may have different index types.

## Main definitions

* `Cslib.ForMathlib.DescriptorSystem.StrictEquiv`.

## Main results

* `Cslib.ForMathlib.DescriptorSystem.StrictEquiv.isSolutionOn_iff`: solutions correspond.
* `Cslib.ForMathlib.DescriptorSystem.StrictEquiv.isStableFromEveryState_iff`: one system is stable
  from every differential state with the rate `α` exactly when the other is.
* `Cslib.ForMathlib.DescriptorSystem.StrictEquiv.isUnit_pencil_iff`: the pencils are invertible at
  the same `s`.
* `Cslib.ForMathlib.DescriptorSystem.StrictEquiv.transferFunction_eq`: the transfer functions
  `H (s E - F)⁻¹ G` to an output agree.
-/

public section

open Set Matrix

namespace Cslib.ForMathlib.DescriptorSystem

variable {ι ι' m p : Type*} [Fintype ι] [Fintype ι'] [Fintype m]

/-- **Strict equivalence** of the descriptor systems `S` and `S'`: a linear equivalence `row` of the
equations and a linear equivalence `unknown` of the unknowns that take `S` to `S'`. -/
structure StrictEquiv (S : _root_.DescriptorSystem ι m) (S' : _root_.DescriptorSystem ι' m) where
  /-- The change of the equations. -/
  row : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)
  /-- The change of the unknowns. -/
  unknown : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)
  row_E : ∀ z, row (S.E *ᵥ z) = S'.E *ᵥ unknown z
  row_F : ∀ z, row (S.F *ᵥ z) = S'.F *ᵥ unknown z
  row_G : ∀ v, row (S.G *ᵥ v) = S'.G *ᵥ v
  row_b : row S.b = S'.b

namespace StrictEquiv

variable {S : _root_.DescriptorSystem ι m} {S' : _root_.DescriptorSystem ι' m}

/-- Strict equivalence is symmetric. -/
@[expose, simps row unknown] def symm (e : StrictEquiv S S') : StrictEquiv S' S where
  row := e.row.symm
  unknown := e.unknown.symm
  row_E z := by rw [LinearEquiv.symm_apply_eq, e.row_E, LinearEquiv.apply_symm_apply]
  row_F z := by rw [LinearEquiv.symm_apply_eq, e.row_F, LinearEquiv.apply_symm_apply]
  row_G v := by rw [LinearEquiv.symm_apply_eq, e.row_G]
  row_b := by rw [LinearEquiv.symm_apply_eq, e.row_b]

private theorem isSolutionOn (e : StrictEquiv S S') {u : ℝ → m → ℝ} {z : ℝ → ι → ℝ} {s : Set ℝ}
    (h : S.IsSolutionOn u z s) : S'.IsSolutionOn u (fun t => e.unknown (z t)) s := fun t ht => by
  have := e.row.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  simpa [Function.comp_def, e.row_E, e.row_F, e.row_G, e.row_b] using this

/-- **Solutions correspond**: `z` solves `S` exactly when `unknown z` solves `S'`, with the same
input. -/
theorem isSolutionOn_iff (e : StrictEquiv S S') {u : ℝ → m → ℝ} {z : ℝ → ι → ℝ} {s : Set ℝ} :
    S.IsSolutionOn u z s ↔ S'.IsSolutionOn u (fun t => e.unknown (z t)) s :=
  ⟨e.isSolutionOn, fun h => by simpa using e.symm.isSolutionOn h⟩

/-- A linear map between coordinate spaces is bounded in the Euclidean norms. -/
private theorem exists_norm_le (f : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ)) :
    ∃ K, 0 ≤ K ∧ ∀ x, ‖WithLp.toLp 2 (f x)‖ ≤ K * ‖WithLp.toLp 2 x‖ := by
  let L : WithLp 2 (ι → ℝ) →ₗ[ℝ] WithLp 2 (ι' → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι' → ℝ)).symm.toLinearMap ∘ₗ f ∘ₗ
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  refine ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun x => ?_⟩
  simpa [L] using (LinearMap.toContinuousLinearMap L).le_opNorm (WithLp.toLp 2 x)

private theorem isStableFromEveryState (e : StrictEquiv S S') {α : ℝ}
    (h : ∃ M, IsStableFromEveryState S M α) : ∃ M, IsStableFromEveryState S' M α := by
  obtain ⟨M, z₀, hz₀, hex, hdec⟩ := h
  obtain ⟨K, hK, hK'⟩ := exists_norm_le e.unknown.toLinearMap
  obtain ⟨L, hL, hL'⟩ := exists_norm_le e.unknown.symm.toLinearMap
  refine ⟨K * max M 0 * L, e.unknown z₀, ?_, fun ζ => ?_, fun z hz t ht => ?_⟩
  · rw [_root_.DescriptorSystem.IsEquilibrium] at hz₀ ⊢
    rw [← e.row_F, ← e.row_b, ← map_add, hz₀, map_zero]
  · obtain ⟨z, hz, h0⟩ := hex (e.unknown.symm ζ)
    exact ⟨_, e.isSolutionOn hz, by simp [← e.row_E, h0]; simp [e.row_E]⟩
  · have hz' := hdec _ (e.symm.isSolutionOn hz) t ht
    have h1 := hK' (e.unknown.symm (z t) - z₀)
    have h2 := hL' (z 0 - e.unknown z₀)
    simp only [LinearEquiv.coe_toLinearMap, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply, symm_unknown] at h1 h2 hz'
    calc _ ≤ K * ‖WithLp.toLp 2 (e.unknown.symm (z t) - z₀)‖ := h1
      _ ≤ K * (max M 0 * Real.exp (-(α * t)) * (L * ‖WithLp.toLp 2 (z 0 - e.unknown z₀)‖)) := by
        refine mul_le_mul_of_nonneg_left (hz'.trans ?_) hK
        gcongr
        exact le_max_left _ _
      _ = _ := by ring

/-- **Stability agrees**, with the same rate; the constant `M` depends on the change of the
unknowns. -/
theorem isStableFromEveryState_iff (e : StrictEquiv S S') {α : ℝ} :
    (∃ M, IsStableFromEveryState S M α) ↔ ∃ M, IsStableFromEveryState S' M α :=
  ⟨e.isStableFromEveryState, e.symm.isStableFromEveryState⟩

section Pencil

variable [DecidableEq ι] [DecidableEq ι']

/-- The matrix of a linear map, read over `ℂ`. -/
local notation "mat " f:max => Matrix.map (LinearMap.toMatrix' (LinearEquiv.toLinearMap f))
  (algebraMap ℝ ℂ)

private theorem mat_mul_mat_symm (f : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)) : mat f * mat f.symm = 1 := by
  rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
  simp

omit [DecidableEq ι'] in
/-- The changes of coordinates intertwine the pencils. -/
private theorem mat_mul_pencil (e : StrictEquiv S S') (s : ℂ) :
    mat e.row * pencil S s = pencil S' s * mat e.unknown := by
  have h (A : Matrix ι ι ℝ) (A' : Matrix ι' ι' ℝ)
      (h : ∀ z, e.row (A *ᵥ z) = A' *ᵥ e.unknown z) :
      mat e.row * A.map (algebraMap ℝ ℂ) = A'.map (algebraMap ℝ ℂ) * mat e.unknown := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    refine Matrix.mulVec_injective (funext fun z => ?_)
    simpa [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] using h z
  rw [pencil, pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    h _ _ e.row_E, h _ _ e.row_F]

private theorem isUnit_pencil (e : StrictEquiv S S') {s : ℂ} (h : IsUnit (pencil S s)) :
    IsUnit (pencil S' s) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse
    (B := mat e.unknown * (pencil S s)⁻¹ * mat e.row.symm) ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e.mat_mul_pencil, Matrix.mul_assoc (mat e.row),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h), Matrix.mul_one,
    mat_mul_mat_symm]

/-- **The pencils are invertible at the same `s`.** -/
theorem isUnit_pencil_iff (e : StrictEquiv S S') {s : ℂ} :
    IsUnit (pencil S s) ↔ IsUnit (pencil S' s) :=
  ⟨e.isUnit_pencil, e.symm.isUnit_pencil⟩

/-- **The transfer functions agree** wherever the pencil is invertible, for output maps `H` and `H'`
that read the same from corresponding unknowns. -/
theorem transferFunction_eq (e : StrictEquiv S S') {s : ℂ} (hs : IsUnit (pencil S s))
    {H : Matrix p ι ℝ} {H' : Matrix p ι' ℝ} (hH : ∀ z, H *ᵥ z = H' *ᵥ e.unknown z) :
    H.map (algebraMap ℝ ℂ) * (pencil S s)⁻¹ * S.G.map (algebraMap ℝ ℂ) =
      H'.map (algebraMap ℝ ℂ) * (pencil S' s)⁻¹ * S'.G.map (algebraMap ℝ ℂ) := by
  classical
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hs
  have hu' := (Matrix.isUnit_iff_isUnit_det _).1 (e.isUnit_pencil hs)
  have h1 : H.map (algebraMap ℝ ℂ) = H'.map (algebraMap ℝ ℂ) * mat e.unknown := by
    rw [← Matrix.map_mul]
    congr 1
    refine Matrix.mulVec_injective (funext fun z => ?_)
    simpa [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] using hH z
  have h2 : S'.G.map (algebraMap ℝ ℂ) = mat e.row * S.G.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.map_mul]
    congr 1
    refine Matrix.mulVec_injective (funext fun v => ?_)
    simpa [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] using (e.row_G v).symm
  have h3 : mat e.unknown * (pencil S s)⁻¹ = (pencil S' s)⁻¹ * mat e.row := by
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (mat e.unknown) hu', ← e.mat_mul_pencil,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  rw [h1, h2, Matrix.mul_assoc (H'.map _), h3]
  simp only [Matrix.mul_assoc]

end Pencil

end StrictEquiv

end Cslib.ForMathlib.DescriptorSystem
