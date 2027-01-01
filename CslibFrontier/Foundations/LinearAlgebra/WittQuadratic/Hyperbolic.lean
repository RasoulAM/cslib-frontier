/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.WittExtension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Witt Hyperbolic Decomposition, Witt Index, and Anisotropic Kernels

Develops hyperbolic sums `hyperbolicSum K w`, anisotropy (`IsAnisotropic`), the Witt index
(`wittIndex`), E. Witt's (1937) hyperbolic decomposition `A ≅ H_{wittIndex A} ⊕ C` with
anisotropic kernel `C`, and uniqueness of the Witt index and anisotropic kernel up to congruence.

## Main definitions

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsAnisotropic`: predicate stating that `symmQuad A`
  has no nonzero isotropic vectors.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.wittIndex`: maximal dimension of a totally
  isotropic subspace for `A`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.hyperbolicSum`: orthogonal direct sum of `w`
  hyperbolic planes `H_w = ⨁_{k < w} !![0, 1; 1, 0]`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.hyperbolicPlaneFrontEquiv`: index equivalence
  rotating the last hyperbolic plane of `H_{w + 1} ⊕ C` to the front to match `H_1 ⊕ (H_w ⊕ C)`.

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.hyperbolicSum_spec`: symmetry, determinant `(-1)^w`,
  and base plane `H_1 = !![0, 1; 1, 0]`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.hyperbolicSum_succ_blockDiag_eq_submatrix`:
  reindexing identity `H_{w + 1} ⊕ C = (H_1 ⊕ (H_w ⊕ C)).submatrix σ σ`, reused by both the
  inductive hyperbolic splitting and finite-field quadric counting.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.witt_hyperbolic_decomposition`: every nondegenerate
  symmetric matrix splits as `H_{wittIndex A} ⊕ C` with `C` anisotropic, and every maximal totally
  isotropic subspace has dimension `wittIndex A`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.witt_hyperbolic_uniqueness`: uniqueness of the
  hyperbolic rank `w = wittIndex A` and congruence class of the anisotropic kernel `C`.

## Implementation notes

* `split_one_hyperbolic_plane` extracts a single hyperbolic plane `H_1` from any nondegenerate
  isotropic form and reuses `isUnit_directSum_colMatrix` for invertibility of the basis change.
* `hyperbolicSum_succ_blockDiag_eq_submatrix` factors out the index-rotation equivalence shared
  between `exists_hyperbolic_split` and finite-field quadric zero-counting in
  `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/ChevalleyDickson.lean`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section HyperbolicDefs

variable {K : Type u} [Field K] {n : ℕ}

/-- A symmetric matrix `A` is anisotropic if `symmQuad A x = 0` implies `x = 0`. -/
@[expose] def IsAnisotropic (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x : Fin n → K, x ≠ 0 → symmQuad A x ≠ 0

/-- The Witt index of `A`: maximal dimension of a totally isotropic subspace. -/
@[expose] noncomputable def wittIndex (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ |
    ∃ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = d}

/-- The orthogonal direct sum of `w` hyperbolic planes `H_w = ⨁_{k < w} !![0, 1; 1, 0]`. -/
@[expose] def hyperbolicSum (K : Type u) [Field K] (w : ℕ) :
    Matrix (Fin (2 * w)) (Fin (2 * w)) K :=
  Matrix.of fun i j => if i.val / 2 = j.val / 2 ∧ i.val ≠ j.val then 1 else 0

/-- Index equivalence `Fin (2 * (w + 1) + r) ≃ Fin (2 + (2 * w + r))` rotating the final
hyperbolic plane `{2 * w, 2 * w + 1}` to `{0, 1}` while fixing the `r`-tail. -/
@[expose] def hyperbolicPlaneFrontEquiv (w r : ℕ) :
    Fin (2 * (w + 1) + r) ≃ Fin (2 + (2 * w + r)) where
  toFun i :=
    if h1 : i.val < 2 * w then ⟨i.val + 2, by omega⟩
    else if h2 : i.val < 2 * (w + 1) then ⟨i.val - 2 * w, by omega⟩
    else ⟨i.val, by omega⟩
  invFun i :=
    if h1 : i.val < 2 then ⟨i.val + 2 * w, by omega⟩
    else if h2 : i.val < 2 * (w + 1) then ⟨i.val - 2, by omega⟩
    else ⟨i.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h1 : i.val < 2 * w
    · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 < 2 by omega,
        show i.val + 2 < 2 * (w + 1) by omega]
      omega
    · by_cases h2 : i.val < 2 * (w + 1)
      · simp only [h1, h2, ↓reduceDIte, show i.val - 2 * w < 2 by omega]
        omega
      · simp only [h1, h2, ↓reduceDIte, show ¬ i.val < 2 by omega]
  right_inv i := by
    apply Fin.ext
    by_cases h1 : i.val < 2
    · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 * w < 2 * w by omega,
        show i.val + 2 * w < 2 * (w + 1) by omega]
      omega
    · by_cases h2 : i.val < 2 * (w + 1)
      · simp only [h1, h2, ↓reduceDIte, show i.val - 2 < 2 * w by omega]
        omega
      · simp only [h1, h2, ↓reduceDIte, show ¬ i.val < 2 * w by omega]

private theorem hyperbolicSum_succ_eq (K : Type u) [Field K] (w : ℕ) :
    hyperbolicSum K (w + 1) =
      (matBlockDiag (hyperbolicSum K w) !![(0 : K), 1; 1, 0]).submatrix
        (finCongr (by omega)) (finCongr (by omega)) := by
  ext i j
  simp only [hyperbolicSum, Matrix.submatrix_apply, matBlockDiag_apply, finCongr_apply,
    Fin.val_cast, Matrix.of_apply]
  by_cases hi : i.val < 2 * w <;> by_cases hj : j.val < 2 * w
  · rw [dite_eq_left hi, dite_eq_left hj]
  · rw [dite_eq_left hi, dite_eq_right hj]
    have hdiv : i.val / 2 ≠ j.val / 2 := by omega
    simp [hdiv]
  · rw [dite_eq_right hi, dite_eq_left hj]
    have hdiv : i.val / 2 ≠ j.val / 2 := by omega
    simp [hdiv]
  · rw [dite_eq_right hi, dite_eq_right hj]
    have hi_eq : i.val = 2 * w ∨ i.val = 2 * w + 1 := by omega
    have hj_eq : j.val = 2 * w ∨ j.val = 2 * w + 1 := by omega
    rcases hi_eq with hi0 | hi1 <;> rcases hj_eq with hj0 | hj1
    · simp [hi0, hj0]
    · have hdiv : i.val / 2 = j.val / 2 := by omega
      have hne : i.val ≠ j.val := by omega
      have ha : i.val - 2 * w = 0 := by omega
      have hb : j.val - 2 * w = 1 := by omega
      simp [hdiv, hne, ha, hb]
    · have hdiv : i.val / 2 = j.val / 2 := by omega
      have hne : i.val ≠ j.val := by omega
      have ha : i.val - 2 * w = 1 := by omega
      have hb : j.val - 2 * w = 0 := by omega
      simp [hdiv, hne, ha, hb]
    · simp [hi1, hj1]

/-- Symmetry of `hyperbolicSum K w`. -/
private theorem hyperbolicSum_isSymm (K : Type u) [Field K] (w : ℕ) :
    (hyperbolicSum K w).IsSymm := by
  ext i j
  simp only [hyperbolicSum, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : i.val / 2 = j.val / 2 ∧ i.val ≠ j.val
  · have h' : j.val / 2 = i.val / 2 ∧ j.val ≠ i.val := ⟨h.left.symm, h.right.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (j.val / 2 = i.val / 2 ∧ j.val ≠ i.val) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    rw [ite_eq_right h, ite_eq_right h']

/-- Determinant of `hyperbolicSum K w` is `(-1)^w`. -/
theorem hyperbolicSum_det (K : Type u) [Field K] (w : ℕ) :
    (hyperbolicSum K w).det = (-1 : K) ^ w := by
  induction w with
  | zero => simp [Matrix.det_isEmpty]
  | succ w ih =>
    rw [hyperbolicSum_succ_eq, Matrix.det_submatrix_equiv_self, matBlockDiag_det, ih,
      Matrix.det_fin_two_of]
    ring

/-- Basic properties of `hyperbolicSum K w`: symmetry, determinant `(-1)^w`, and `H_1`. -/
theorem hyperbolicSum_spec (K : Type u) [Field K] (w : ℕ) :
    (hyperbolicSum K w).IsSymm ∧
    (hyperbolicSum K w).det = (-1 : K) ^ w ∧
    hyperbolicSum K 1 = !![(0 : K), 1; 1, 0] := by
  refine ⟨hyperbolicSum_isSymm K w, hyperbolicSum_det K w, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyperbolicSum]

/-- Entry characterization of `H_1 ⊕ (H_w ⊕ C)` used to rotate one hyperbolic plane to the front. -/
private theorem matBlockDiag_hyperbolic_cons_apply {r : ℕ} (w : ℕ) (C : Matrix (Fin r) (Fin r) K)
    (a b : Fin (2 + (2 * w + r))) :
    matBlockDiag !![(0 : K), 1; 1, 0] (matBlockDiag (hyperbolicSum K w) C) a b =
      if ha : a.val < 2 then
        if hb : b.val < 2 then if a.val ≠ b.val then 1 else 0 else 0
      else if ha2 : a.val < 2 * (w + 1) then
        if hb : b.val < 2 then 0
        else if hb2 : b.val < 2 * (w + 1) then
          if (a.val - 2) / 2 = (b.val - 2) / 2 ∧ a.val ≠ b.val then 1 else 0
        else 0
      else
        if hb : b.val < 2 * (w + 1) then 0
        else C ⟨a.val - 2 * (w + 1), by omega⟩ ⟨b.val - 2 * (w + 1), by omega⟩ := by
  rw [matBlockDiag_apply]
  by_cases ha : a.val < 2
  · rw [dite_eq_left ha, dite_eq_left ha]
    by_cases hb : b.val < 2
    · rw [dite_eq_left hb, dite_eq_left hb]
      have ha01 : a.val = 0 ∨ a.val = 1 := by omega
      have hb01 : b.val = 0 ∨ b.val = 1 := by omega
      rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
      · simp [ha0, hb0]
      · simp [ha0, hb1]
      · simp [ha1, hb0]
      · simp [ha1, hb1]
    · rw [dite_eq_right hb, dite_eq_right hb]
  · rw [dite_eq_right ha, dite_eq_right ha]
    by_cases ha2 : a.val < 2 * (w + 1)
    · rw [dite_eq_left ha2]
      by_cases hb : b.val < 2
      · rw [dite_eq_left hb, dite_eq_left hb]
      · rw [dite_eq_right hb, dite_eq_right hb, matBlockDiag_apply,
          dite_eq_left (by omega : a.val - 2 < 2 * w)]
        by_cases hb2 : b.val < 2 * (w + 1)
        · rw [dite_eq_left (by omega : b.val - 2 < 2 * w), dite_eq_left hb2]
          simp only [hyperbolicSum, Matrix.of_apply]
          have hneq : (a.val - 2 ≠ b.val - 2) ↔ (a.val ≠ b.val) := by omega
          simp [hneq]
        · rw [dite_eq_right (by omega : ¬ b.val - 2 < 2 * w), dite_eq_right hb2]
    · rw [dite_eq_right ha2]
      by_cases hb : b.val < 2
      · rw [dite_eq_left hb, dite_eq_left (by omega : b.val < 2 * (w + 1))]
      · rw [dite_eq_right hb, matBlockDiag_apply,
          dite_eq_right (by omega : ¬ a.val - 2 < 2 * w)]
        by_cases hb2 : b.val < 2 * (w + 1)
        · rw [dite_eq_left (by omega : b.val - 2 < 2 * w), dite_eq_left hb2]
        · rw [dite_eq_right (by omega : ¬ b.val - 2 < 2 * w), dite_eq_right hb2]
          congr 1 <;> apply Fin.ext <;> dsimp <;> omega

/-- Reindexing identity `H_{w + 1} ⊕ C = (H_1 ⊕ (H_w ⊕ C)).submatrix σ σ` via
`σ = hyperbolicPlaneFrontEquiv w r`. -/
theorem hyperbolicSum_succ_blockDiag_eq_submatrix {r : ℕ} (w : ℕ) (C : Matrix (Fin r) (Fin r) K) :
    matBlockDiag (hyperbolicSum K (w + 1)) C =
      (matBlockDiag !![(0 : K), 1; 1, 0] (matBlockDiag (hyperbolicSum K w) C)).submatrix
        (hyperbolicPlaneFrontEquiv w r) (hyperbolicPlaneFrontEquiv w r) := by
  set σ := hyperbolicPlaneFrontEquiv w r
  ext i j
  rw [matBlockDiag_apply, Matrix.submatrix_apply, matBlockDiag_hyperbolic_cons_apply]
  by_cases hi1 : i.val < 2 * w
  · have hσi : (σ i).val = i.val + 2 := by simp [σ, hyperbolicPlaneFrontEquiv, hi1]
    rw [dite_eq_left (by omega : i.val < 2 * (w + 1)),
      dite_eq_right (by omega : ¬ (σ i).val < 2), dite_eq_left (by omega : (σ i).val < 2 * (w + 1))]
    by_cases hj1 : j.val < 2 * w
    · have hσj : (σ j).val = j.val + 2 := by simp [σ, hyperbolicPlaneFrontEquiv, hj1]
      rw [dite_eq_left (by omega : j.val < 2 * (w + 1)),
        dite_eq_right (by omega : ¬ (σ j).val < 2),
        dite_eq_left (by omega : (σ j).val < 2 * (w + 1))]
      simp only [hyperbolicSum, Matrix.of_apply]
      have hcond : (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) ↔
          ((σ i).val - 2) / 2 = ((σ j).val - 2) / 2 ∧ (σ i).val ≠ (σ j).val := by omega
      simp [hcond]
    · by_cases hj2 : j.val < 2 * (w + 1)
      · have hσj : (σ j).val = j.val - 2 * w := by simp [σ, hyperbolicPlaneFrontEquiv, hj1, hj2]
        rw [dite_eq_left hj2, dite_eq_left (by omega : (σ j).val < 2)]
        simp only [hyperbolicSum, Matrix.of_apply]
        have hnot : ¬ (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) := by omega
        simp [hnot]
      · have hσj : (σ j).val = j.val := by simp [σ, hyperbolicPlaneFrontEquiv, hj1, hj2]
        rw [dite_eq_right hj2, dite_eq_right (by omega : ¬ (σ j).val < 2),
          dite_eq_right (by omega : ¬ (σ j).val < 2 * (w + 1))]
  · by_cases hi2 : i.val < 2 * (w + 1)
    · have hσi : (σ i).val = i.val - 2 * w := by simp [σ, hyperbolicPlaneFrontEquiv, hi1, hi2]
      rw [dite_eq_left hi2, dite_eq_left (by omega : (σ i).val < 2)]
      by_cases hj1 : j.val < 2 * w
      · have hσj : (σ j).val = j.val + 2 := by simp [σ, hyperbolicPlaneFrontEquiv, hj1]
        rw [dite_eq_left (by omega : j.val < 2 * (w + 1)),
          dite_eq_right (by omega : ¬ (σ j).val < 2)]
        simp only [hyperbolicSum, Matrix.of_apply]
        have hnot : ¬ (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) := by omega
        simp [hnot]
      · by_cases hj2 : j.val < 2 * (w + 1)
        · have hσj : (σ j).val = j.val - 2 * w := by simp [σ, hyperbolicPlaneFrontEquiv, hj1, hj2]
          rw [dite_eq_left hj2, dite_eq_left (by omega : (σ j).val < 2)]
          simp only [hyperbolicSum, Matrix.of_apply]
          have hcond : (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) ↔ (σ i).val ≠ (σ j).val := by omega
          simp [hcond]
        · have hσj : (σ j).val = j.val := by simp [σ, hyperbolicPlaneFrontEquiv, hj1, hj2]
          rw [dite_eq_right hj2, dite_eq_right (by omega : ¬ (σ j).val < 2)]
    · have hσi : (σ i).val = i.val := by simp [σ, hyperbolicPlaneFrontEquiv, hi1, hi2]
      rw [dite_eq_right hi2, dite_eq_right (by omega : ¬ (σ i).val < 2),
        dite_eq_right (by omega : ¬ (σ i).val < 2 * (w + 1))]
      by_cases hj2 : j.val < 2 * (w + 1)
      · have hσj : (σ j).val < 2 * (w + 1) := by
          by_cases hj1 : j.val < 2 * w <;> simp [σ, hyperbolicPlaneFrontEquiv, hj1, hj2] <;> omega
        rw [dite_eq_left hj2, dite_eq_left hσj]
      · have hσj : (σ j).val = j.val := by
          simp [σ, hyperbolicPlaneFrontEquiv, show ¬ j.val < 2 * w by omega, hj2]
        rw [dite_eq_right hj2, dite_eq_right (by omega : ¬ (σ j).val < 2 * (w + 1))]
        congr 1 <;> apply Fin.ext <;> dsimp <;> omega

end HyperbolicDefs

section HyperbolicDecomposition

variable {K : Type u} [Field K]

/-- Given a nondegenerate symmetric matrix `A` with a nonzero isotropic vector `x`, splits off a
hyperbolic plane: `2 ≤ n` and `A ≅ H_1 ⊕ A'` for a nondegenerate symmetric `A'` of size `n - 2`. -/
private theorem split_one_hyperbolic_plane (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    {x : Fin n → K} (hx_ne : x ≠ 0) (hx_q : symmQuad A x = 0) :
    ∃ (hn2 : 2 ≤ n) (A' : Matrix (Fin (n - 2)) (Fin (n - 2)) K),
      A'.IsSymm ∧ IsUnit A'.det ∧
      IsMatCongruent A
        ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix
          (finCongr (by omega : 2 + (n - 2) = n)).symm
          (finCongr (by omega : 2 + (n - 2) = n)).symm) := by
  -- Step 1: construct a hyperbolic partner `z` with `symmPair A x z = 1` and `symmQuad A z = 0`.
  have hAx_ne : A.mulVec x ≠ 0 := fun h0 => by
    have h1 : x = 0 := by
      have hmul := congrArg A⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
    exact hx_ne h1
  obtain ⟨i₀, hi₀⟩ : ∃ i, A.mulVec x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hAx_ne (funext h)
  set y₀ : Fin n → K := (A.mulVec x i₀)⁻¹ • Pi.single i₀ 1
  have hxy₀ : symmPair A x y₀ = 1 := by
    rw [symmPair_comm hA _ _, symmPair_smul_left, symmPair, single_dotProduct, one_mul,
      inv_mul_cancel₀ hi₀]
  set z : Fin n → K := y₀ - ((2 : K)⁻¹ * symmQuad A y₀) • x
  have hxz : symmPair A x z = 1 := by
    rw [symmPair_sub_right, hxy₀, symmPair_smul_right]
    change 1 - _ * symmQuad A x = 1
    rw [hx_q, mul_zero, sub_zero]
  have hz_q : symmQuad A z = 0 := by
    rw [symmQuad_sub hA, symmPair_smul_right, symmPair_comm hA y₀ x, hxy₀, symmQuad_smul A _ x,
      hx_q]
    field_simp [h2]
    ring
  -- Step 2: form the nondegenerate hyperbolic plane `H = span {x, z}` and its complement `H⊥`.
  let H : Submodule K (Fin n → K) := Submodule.span K ({x, z} : Set (Fin n → K))
  have hH_lin : ∀ a b : K, a • x + b • z = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 := congrArg (symmPair A x) hab
    rw [symmPair_add_right, symmPair_smul_right, symmPair_smul_right, symmPair_zero_right] at h1
    change a * symmQuad A x + b * symmPair A x z = 0 at h1
    rw [hx_q, hxz, mul_zero, zero_add, mul_one] at h1
    have h2' := congrArg (symmPair A z) hab
    rw [symmPair_add_right, symmPair_smul_right, symmPair_smul_right, symmPair_zero_right] at h2'
    change a * symmPair A z x + b * symmQuad A z = 0 at h2'
    rw [symmPair_comm hA z x, hxz, hz_q, mul_zero, add_zero, mul_one] at h2'
    exact ⟨h2', h1⟩
  have hH_rad : H ⊓ orthCompl A H = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvH, hvP⟩
    have hvH' : v ∈ Submodule.span K ({x, z} : Set (Fin n → K)) := hvH
    rw [Submodule.mem_span_pair] at hvH'
    rcases hvH' with ⟨a, b, rfl⟩
    have hvx := hvP x (Submodule.subset_span (Set.mem_insert_self _ _))
    have hvz := hvP z (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_self _)))
    rw [symmPair_add_left, symmPair_smul_left, symmPair_smul_left, symmPair_comm hA z x, hxz] at hvx
    change a * symmQuad A x + b * 1 = 0 at hvx
    rw [hx_q, mul_zero, zero_add, mul_one] at hvx
    rw [symmPair_add_left, symmPair_smul_left, symmPair_smul_left, hxz] at hvz
    change a * 1 + b * symmQuad A z = 0 at hvz
    rw [hz_q, mul_zero, add_zero, mul_one] at hvz
    simp [hvx, hvz]
  have hH_dim : Module.finrank K H = 2 := by
    let f : (Fin 2 → K) →ₗ[K] H :=
      { toFun := fun c => ⟨c 0 • x + c 1 • z,
          Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_self _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton_self _))))⟩
        map_add' := fun c₁ c₂ => by
          apply Subtype.ext
          simp only [Pi.add_apply, add_smul, Submodule.coe_add]
          abel
        map_smul' := fun r c => by
          apply Subtype.ext
          simp [smul_add, mul_smul] }
    have hf_bij : Function.Bijective f := by
      constructor
      · intro c₁ c₂ heq
        have hsub : (c₁ 0 - c₂ 0) • x + (c₁ 1 - c₂ 1) • z = 0 := by
          have hval := congrArg Subtype.val heq
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hval
          rw [sub_smul, sub_smul]
          linear_combination hval
        have ⟨h0, h1⟩ := hH_lin _ _ hsub
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      · rintro ⟨v, hv⟩
        rw [Submodule.mem_span_pair] at hv
        rcases hv with ⟨a, b, rfl⟩
        refine ⟨![a, b], ?_⟩
        apply Subtype.ext
        simp [f]
    rw [← (LinearEquiv.ofBijective f hf_bij).finrank_eq, Module.finrank_fin_fun]
  have hn2 : 2 ≤ n := by
    have hdim := finrank_orthCompl hA hAdet H
    omega
  have hHP_dim : Module.finrank K (orthCompl A H) = n - 2 := by
    have hdim := finrank_orthCompl hA hAdet H
    omega
  -- Step 3: assemble the basis-change matrix `P` for `H ⊕ H⊥` and read off `A ≅ H_1 ⊕ A'`.
  let bHP : Module.Basis (Fin (n - 2)) K (orthCompl A H) :=
    (Module.finBasis K (orthCompl A H)).reindex (finCongr hHP_dim)
  let uH : Fin 2 → Fin n → K := fun r => if r = 0 then x else z
  let P_raw : Matrix (Fin n) (Fin (2 + (n - 2))) K := Matrix.of fun i j =>
    Sum.elim (fun r => uH r i) (fun r => (bHP r).val i) (finSumFinEquiv.symm j)
  let eN : Fin (2 + (n - 2)) ≃ Fin n := finCongr (by omega)
  let P : Matrix (Fin n) (Fin n) K := P_raw.submatrix id eN.symm
  have hP_det : IsUnit P.det := by
    refine isUnit_directSum_colMatrix (by omega : 2 + (n - 2) = n) hH_rad
      uH (fun r => by
        fin_cases r
        · exact Submodule.subset_span (Set.mem_insert_self _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_self _)))
      (fun c hc => by
        rw [Fin.sum_univ_two] at hc
        have ⟨h0, h1⟩ := hH_lin (c 0) (c 1) (by simpa [uH] using hc)
        intro r
        fin_cases r
        · exact h0
        · exact h1)
      (fun r => (bHP r).val) (fun r => (bHP r).property)
      (fun c hc r => by
        have hlin : ∑ i : Fin (n - 2), c i • bHP i = 0 := Subtype.ext (by simpa using hc)
        have hr := congrArg (fun w => bHP.repr w r) hlin
        simpa [map_sum, map_smul, Finsupp.single_apply] using hr)
  let A' : Matrix (Fin (n - 2)) (Fin (n - 2)) K :=
    Matrix.of fun i j => symmPair A (bHP i).val (bHP j).val
  have hA'_symm : A'.IsSymm := by
    ext i j
    exact symmPair_comm hA _ _
  have hP_block : P.transpose * A * P =
      (matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm := by
    have hraw : P_raw.transpose * A * P_raw = matBlockDiag !![(0 : K), 1; 1, 0] A' := by
      ext i j
      rw [← symmPair_single (P_raw.transpose * A * P_raw) i j, symmPair_conj]
      have hcol : ∀ t : Fin (2 + (n - 2)), P_raw.mulVec (Pi.single t 1) =
          match finSumFinEquiv.symm t with
          | Sum.inl r => uH r
          | Sum.inr r => (bHP r).val := by
        intro t
        ext l
        rw [Matrix.mulVec_single]
        simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, mul_one, P_raw, Matrix.of_apply]
        cases finSumFinEquiv.symm t <;> rfl
      rw [hcol i, hcol j]
      simp only [matBlockDiag, Matrix.submatrix_apply]
      cases hi : finSumFinEquiv.symm i with
      | inl r =>
        cases hj : finSumFinEquiv.symm j with
        | inl s =>
          fin_cases r <;> fin_cases s
          · simpa [uH, symmQuad] using hx_q
          · simpa [uH] using hxz
          · simpa [uH] using (symmPair_comm hA z x).trans hxz
          · simpa [uH, symmQuad] using hz_q
        | inr s =>
          fin_cases r
          · exact (symmPair_comm hA _ _).trans
              ((bHP s).property x (Submodule.subset_span (Set.mem_insert_self _ _)))
          · exact (symmPair_comm hA _ _).trans ((bHP s).property z
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_self _))))
      | inr r =>
        cases hj : finSumFinEquiv.symm j with
        | inl s =>
          fin_cases s
          · exact (bHP r).property x (Submodule.subset_span (Set.mem_insert_self _ _))
          · exact (bHP r).property z
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_self _)))
        | inr s => simp [A']
    rw [← hraw]
    ext i j
    simp [P, Matrix.mul_apply, Matrix.transpose_apply]
  have hA'_det : IsUnit A'.det := by
    have hdet : IsUnit
        ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm).det := by
      rw [← hP_block, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hP_det.mul hAdet).mul hP_det
    rw [Matrix.det_submatrix_equiv_self, matBlockDiag_det] at hdet
    exact isUnit_of_mul_isUnit_right hdet
  exact ⟨hn2, A', hA'_symm, hA'_det, ⟨P, hP_det, hP_block⟩⟩

/-- Existence of a hyperbolic-plus-anisotropic splitting `A ≅ H_w ⊕ C` by strong induction on
`n`. -/
private theorem exists_hyperbolic_split (h2 : (2 : K) ≠ 0) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, A.IsSymm → IsUnit A.det →
    ∃ (w : ℕ) (hw : 2 * w ≤ n) (C : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K),
      C.IsSymm ∧ IsUnit C.det ∧ IsAnisotropic C ∧
      IsMatCongruent A
        ((matBlockDiag (hyperbolicSum K w) C).submatrix
          (finCongr (Nat.add_sub_cancel' hw).symm)
          (finCongr (Nat.add_sub_cancel' hw).symm)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hA hAdet
    by_cases han : IsAnisotropic A
    · refine ⟨0, Nat.zero_le n, A.submatrix (finCongr (by omega)) (finCongr (by omega)), ?_, ?_,
        ?_, ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_submatrix, hA.eq]
      · rwa [Matrix.det_submatrix_equiv_self]
      · intro x hx hq
        let x' : Fin n → K := fun i => x (finCongr (by omega) i)
        have hx' : x' ≠ 0 := fun h0 => hx (funext fun i => by
          have hi := congrFun h0 (finCongr (by omega) i)
          simpa [x'] using hi)
        have hq' : symmQuad A x' = 0 := by
          rw [← hq]
          simp [symmQuad, symmPair, dotProduct, Matrix.mulVec, x']
        exact han x' hx' hq'
      · have heq : ((matBlockDiag (hyperbolicSum K 0)
            (A.submatrix (finCongr (by omega)) (finCongr (by omega)))).submatrix
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm)
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm)) = A := by
          ext i j
          simp [matBlockDiag_apply]
        rw [heq]
        exact IsMatCongruent.refl A
    · simp only [IsAnisotropic, not_forall, not_not] at han
      obtain ⟨x, hx_ne, hx_q⟩ := han
      obtain ⟨hn2, A', hA'_symm, hA'_det, hA_step1⟩ :=
        split_one_hyperbolic_plane h2 hA hAdet hx_ne hx_q
      obtain ⟨w', hw', C', hC'_symm, hC'_det, hC'_an, hA'_cong⟩ :=
        ih (n - 2) (by omega) hA'_symm hA'_det
      have hw : 2 * (w' + 1) ≤ n := by omega
      have hdim_eq : n - 2 - 2 * w' = n - 2 * (w' + 1) := by omega
      let C : Matrix (Fin (n - 2 * (w' + 1))) (Fin (n - 2 * (w' + 1))) K :=
        C'.submatrix (finCongr hdim_eq.symm) (finCongr hdim_eq.symm)
      have hC_symm : C.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_submatrix, hC'_symm.eq]
      have hC_det : IsUnit C.det := by
        rwa [Matrix.det_submatrix_equiv_self]
      have hC_an : IsAnisotropic C := by
        intro v hv hq
        let v' : Fin (n - 2 - 2 * w') → K := fun i => v (finCongr hdim_eq i)
        have hv' : v' ≠ 0 := fun h0 => hv (funext fun i => by
          have hi := congrFun h0 (finCongr hdim_eq.symm i)
          simpa [v'] using hi)
        have hq' : symmQuad C' v' = 0 := by
          rw [← hq]
          simp only [C, symmQuad, symmPair, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
          rw [← Equiv.sum_comp (finCongr hdim_eq.symm)]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← Equiv.sum_comp (finCongr hdim_eq.symm)]
          refine Finset.sum_congr rfl fun j _ => by simp [v']
        exact hC'_an v' hv' hq'
      -- Assemble `A ≅ H_1 ⊕ A' ≅ H_1 ⊕ (H_{w'} ⊕ C) ≅ H_{w'+1} ⊕ C`.
      let eN : Fin (2 + (n - 2)) ≃ Fin n := finCongr (by omega)
      have hA_step2 : IsMatCongruent
          ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm)
          ((matBlockDiag !![(0 : K), 1; 1, 0]
            ((matBlockDiag (hyperbolicSum K w') C').submatrix
              (finCongr (Nat.add_sub_cancel' hw').symm)
              (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm) :=
        (matBlockDiag_congr (IsMatCongruent.refl !![(0 : K), 1; 1, 0]) hA'_cong).submatrix eN.symm
      let eMid : Fin (2 + (2 * w' + (n - 2 * (w' + 1)))) ≃ Fin n := finCongr (by omega)
      have hreidx_mid :
          (matBlockDiag !![(0 : K), 1; 1, 0]
            ((matBlockDiag (hyperbolicSum K w') C').submatrix
              (finCongr (Nat.add_sub_cancel' hw').symm)
              (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm =
          (matBlockDiag !![(0 : K), 1; 1, 0]
            (matBlockDiag (hyperbolicSum K w') C)).submatrix eMid.symm eMid.symm := by
        ext i j
        simp only [Matrix.submatrix_apply, matBlockDiag_apply, eN, eMid, finCongr_symm,
          finCongr_apply, Fin.val_cast]
        by_cases hi : i.val < 2
        · by_cases hj : j.val < 2 <;> simp [hi, hj]
        · by_cases hj : j.val < 2
          · simp [hi, hj]
          · simp only [hi, hj, ↓reduceDIte]
            by_cases hi2 : i.val - 2 < 2 * w' <;> by_cases hj2 : j.val - 2 < 2 * w'
            · simp [hi2, hj2]
            · simp [hi2, hj2]
            · simp [hi2, hj2]
            · simp [hi2, hj2, C]
      let eOut : Fin (2 * (w' + 1) + (n - 2 * (w' + 1))) ≃ Fin n :=
        finCongr (Nat.add_sub_cancel' hw)
      let σ : Equiv.Perm (Fin n) :=
        eOut.symm.trans ((hyperbolicPlaneFrontEquiv w' (n - 2 * (w' + 1))).trans eMid)
      have hperm_eq :
          ((matBlockDiag !![(0 : K), 1; 1, 0]
            (matBlockDiag (hyperbolicSum K w') C)).submatrix eMid.symm eMid.symm).submatrix σ σ =
          (matBlockDiag (hyperbolicSum K (w' + 1)) C).submatrix eOut.symm eOut.symm := by
        rw [hyperbolicSum_succ_blockDiag_eq_submatrix w' C]
        ext i j
        simp [σ]
      have hA_step3 : IsMatCongruent
          ((matBlockDiag !![(0 : K), 1; 1, 0]
            (matBlockDiag (hyperbolicSum K w') C)).submatrix eMid.symm eMid.symm)
          ((matBlockDiag (hyperbolicSum K (w' + 1)) C).submatrix eOut.symm eOut.symm) := by
        rw [← hperm_eq]
        exact isMatCongruent_of_perm _ σ
      rw [hreidx_mid] at hA_step2
      exact ⟨w' + 1, hw, C, hC_symm, hC_det, hC_an, hA_step1.trans (hA_step2.trans hA_step3)⟩

/-- Standard `w`-dimensional inclusion-maximal totally isotropic subspace of `H_w ⊕ C` when `C` is
anisotropic (spanned by the even hyperbolic basis vectors). -/
private theorem exists_maximal_totallyIsotropic_hyperbolicBlock {n w : ℕ} (hw : 2 * w ≤ n)
    {C : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K} (han : IsAnisotropic C) :
    let M : Matrix (Fin n) (Fin n) K :=
      (matBlockDiag (hyperbolicSum K w) C).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm)
    ∃ W0M : Submodule K (Fin n → K),
      IsTotallyIsotropicSubspace M W0M ∧
      Module.finrank K W0M = w ∧
      ∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace M W' → W0M ≤ W' → W0M = W' := by
  intro M
  let W0M : Submodule K (Fin n → K) :=
    { carrier := {x | ∀ i : Fin n, (i.val < 2 * w → i.val % 2 = 1 → x i = 0) ∧
        (2 * w ≤ i.val → x i = 0)}
      add_mem' := fun ha hb i => ⟨fun h1 h2 => by simp [(ha i).left h1 h2, (hb i).left h1 h2],
        fun h1 => by simp [(ha i).right h1, (hb i).right h1]⟩
      zero_mem' := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c _ hx i => ⟨fun h1 h2 => by simp [(hx i).left h1 h2],
        fun h1 => by simp [(hx i).right h1]⟩ }
  have hM_entry : ∀ i j : Fin n, M i j =
      if hi : i.val < 2 * w then
        if hj : j.val < 2 * w then
          if i.val / 2 = j.val / 2 ∧ i.val ≠ j.val then 1 else 0
        else 0
      else
        if hj : j.val < 2 * w then 0
        else C ⟨i.val - 2 * w, by omega⟩ ⟨j.val - 2 * w, by omega⟩ := by
    intro i j
    simp only [M, Matrix.submatrix_apply, matBlockDiag_apply, finCongr_apply, Fin.val_cast]
    by_cases hi : i.val < 2 * w <;> by_cases hj : j.val < 2 * w <;>
      simp [hi, hj, hyperbolicSum]
  have hmulVec_even : ∀ (v : Fin n → K),
      (∀ j : Fin n, j.val < 2 * w → j.val % 2 = 1 → v j = 0) →
      ∀ i : Fin n, i.val < 2 * w → i.val % 2 ≠ 1 → ∑ j : Fin n, M i j * v j = 0 := by
    intro v hv i hi hio
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hM_entry i j, dite_eq_left hi]
    by_cases hj : j.val < 2 * w
    · rw [dite_eq_left hj]
      by_cases hpair : i.val / 2 = j.val / 2 ∧ i.val ≠ j.val
      · rw [hv j hj (by omega), mul_zero]
      · simp [hpair]
    · simp [hj]
  have hW0M_iso : IsTotallyIsotropicSubspace M W0M := by
    intro x hx y hy
    simp only [symmPair, dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < 2 * w
    · by_cases hio : i.val % 2 = 1
      · rw [(hx i).left hi hio, zero_mul]
      · rw [hmulVec_even y (fun j hj hjo => (hy j).left hj hjo) i hi hio, mul_zero]
    · rw [(hx i).right (by omega), zero_mul]
  have hW0M_dim : Module.finrank K W0M = w := by
    let e : (Fin w → K) ≃ₗ[K] W0M :=
      { toFun := fun c => ⟨fun i =>
          if h : i.val < 2 * w ∧ i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else 0,
          fun i => ⟨fun _ h2 => by simp [h2], fun h1 => by simp [show ¬ i.val < 2 * w by omega]⟩⟩
        invFun := fun x k => x.val ⟨2 * k.val, by omega⟩
        map_add' := fun c₁ c₂ => Subtype.ext <| funext fun i => by
          dsimp
          split_ifs <;> simp
        map_smul' := fun r c => Subtype.ext <| funext fun i => by
          dsimp
          split_ifs <;> simp
        left_inv := fun c => funext fun k => by
          have hcond : 2 * k.val < 2 * w ∧ (2 * k.val) % 2 = 0 := ⟨by omega, by omega⟩
          dsimp
          rw [dite_eq_left hcond]
          congr 1
          exact Fin.ext (Nat.mul_div_cancel_left k.val Nat.two_pos)
        right_inv := fun x => Subtype.ext <| funext fun i => by
          dsimp
          by_cases h : i.val < 2 * w ∧ i.val % 2 = 0
          · rw [dite_eq_left h]
            exact congrArg x.val (Fin.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.right)))
          · rw [dite_eq_right h]
            by_cases hi : i.val < 2 * w
            · exact ((x.property i).left hi (by omega)).symm
            · exact ((x.property i).right (by omega)).symm }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hW0M_max : ∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace M W' →
      W0M ≤ W' → W0M = W' := by
    intro W' hW'iso hle
    apply le_antisymm hle
    intro x hxW'
    have hodd : ∀ i : Fin n, i.val < 2 * w → i.val % 2 = 1 → x i = 0 := by
      intro i hi hio
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hi'_val : i'.val = i.val - 1 := rfl
      have hi' : i'.val < 2 * w := by omega
      let e : Fin n → K := Pi.single i' 1
      have heW0 : e ∈ W0M := by
        have hne : ∀ j : Fin n, j.val ≠ i'.val → e j = 0 := fun j hj =>
          Pi.single_eq_of_ne (mt (congrArg Fin.val) hj) _
        exact fun j => ⟨fun _ hjo => hne j (by omega), fun hj => hne j (by omega)⟩
      have h0 : symmPair M e x = 0 := hW'iso e (hle heW0) x hxW'
      dsimp only [e] at h0
      rw [symmPair, single_dotProduct, one_mul, Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single i] at h0
      · rw [hM_entry i' i, dite_eq_left hi', dite_eq_left hi] at h0
        have hcond : i'.val / 2 = i.val / 2 ∧ i'.val ≠ i.val := ⟨by omega, by omega⟩
        simpa [hcond] using h0
      · intro j _ hji
        rw [hM_entry i' j, dite_eq_left hi']
        by_cases hj : j.val < 2 * w
        · rw [dite_eq_left hj]
          have hnot : ¬ (i'.val / 2 = j.val / 2 ∧ i'.val ≠ j.val) := fun ⟨_, _⟩ =>
            hji (Fin.ext (by omega))
          simp [hnot]
        · rw [dite_eq_right hj, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have htail : ∀ i : Fin n, 2 * w ≤ i.val → x i = 0 := by
      let y : Fin (n - 2 * w) → K := fun k => x ⟨2 * w + k.val, by omega⟩
      have hqM : symmQuad M x = 0 := hW'iso x hxW' x hxW'
      have hqC : symmQuad C y = 0 := by
        rw [← hqM]
        simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec]
        have hsum_eq : ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * w ≤ i.val),
              x i * ∑ j ∈ Finset.univ.filter (fun j : Fin n => 2 * w ≤ j.val), M i j * x j := by
          rw [← Finset.sum_subset
            (Finset.filter_subset (fun i : Fin n => 2 * w ≤ i.val) Finset.univ)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi2 : 2 * w ≤ i.val := (Finset.mem_filter.mp hi).right
            congr 1
            rw [← Finset.sum_subset
              (Finset.filter_subset (fun j : Fin n => 2 * w ≤ j.val) Finset.univ)]
            intro j _ hj
            have hj2 : j.val < 2 * w := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
              exact hj
            rw [hM_entry i j, dite_eq_right (by omega), dite_eq_left hj2, zero_mul]
          · intro i _ hi
            have hi2 : i.val < 2 * w := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
              exact hi
            by_cases hio : i.val % 2 = 1
            · rw [hodd i hi2 hio, zero_mul]
            · rw [hmulVec_even x hodd i hi2 hio, mul_zero]
        have hsum_tail : ∀ g : Fin n → K,
            ∑ k : Fin (n - 2 * w), g ⟨2 * w + k.val, by omega⟩ =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * w ≤ i.val), g i := fun g =>
          Finset.sum_bij (fun k _ => (⟨2 * w + k.val, by omega⟩ : Fin n))
            (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
            (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
            (fun i hi =>
              ⟨⟨i.val - 2 * w, Nat.sub_lt_sub_right (Finset.mem_filter.mp hi).right i.isLt⟩,
                Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel' (Finset.mem_filter.mp hi).right)⟩)
            (fun _ _ => rfl)
        have hge : ∀ k : Fin (n - 2 * w), ¬ (⟨2 * w + k.val, by omega⟩ : Fin n).val < 2 * w :=
          fun _ => Nat.not_lt.mpr (Nat.le_add_right _ _)
        rw [hsum_eq, ← hsum_tail]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [y]
        congr 1
        rw [← hsum_tail]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hM_entry _ _, dite_eq_right (hge k), dite_eq_right (hge l)]
        simp only [Nat.add_sub_cancel_left, Fin.eta]
      have hy0 : y = 0 := by
        by_contra hne
        exact han y hne hqC
      intro i hi
      have hcoord := congrFun hy0 ⟨i.val - 2 * w, by omega⟩
      dsimp only [y] at hcoord
      have hfin : (⟨2 * w + (i.val - 2 * w), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel' hi)
      rwa [hfin] at hcoord
    exact fun i => ⟨hodd i, htail i⟩
  exact ⟨W0M, hW0M_iso, hW0M_dim, hW0M_max⟩

/-- By Witt extension, any totally isotropic subspace `U` of dimension `≤ dim V` embeds into a
totally isotropic superspace `W'` of the same dimension as `V`. -/
private theorem exists_totallyIsotropic_sup_of_finrank_le (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    {U V : Submodule K (Fin n → K)} (hUiso : IsTotallyIsotropicSubspace A U)
    (hViso : IsTotallyIsotropicSubspace A V) (hdim : Module.finrank K U ≤ Module.finrank K V) :
    ∃ W' : Submodule K (Fin n → K),
      IsTotallyIsotropicSubspace A W' ∧ U ≤ W' ∧ Module.finrank K W' = Module.finrank K V := by
  let bU := Module.finBasis K U
  let bV := Module.finBasis K V
  let f : U →ₗ[K] (Fin n → K) :=
    V.subtype.comp (bU.constr K fun i => bV ⟨i.val, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hval : (bU.constr K fun i => bV ⟨i.val, by omega⟩) (x - y) = 0 := Subtype.ext hsub
    have hcoeff : ∀ i : Fin (Module.finrank K U), bU.repr (x - y) i = 0 := by
      intro i
      have hcoord := congrArg (fun z => bV.equivFun z ⟨i.val, by omega⟩) hval
      rw [← bU.sum_repr (x - y), map_sum, map_sum, Finset.sum_apply, map_zero,
        Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single i] at hcoord
      · simpa [map_smul, Module.Basis.constr_basis, bV.equivFun_self] using hcoord
      · intro j _ hji
        have hne : (⟨j.val, by omega⟩ : Fin (Module.finrank K V)) ≠ ⟨i.val, by omega⟩ :=
          fun h => hji (Fin.ext (Fin.mk.inj h))
        simp [map_smul, Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h0 : bU.repr (x - y) = 0 := Finsupp.ext hcoeff
    exact sub_eq_zero.mp (bU.repr.injective (h0.trans (map_zero _).symm))
  have hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val := fun x y => by
    have h1 : symmPair A (f x) (f y) = 0 :=
      hViso _ ((bU.constr K fun i => bV ⟨i.val, by omega⟩) x).property
        _ ((bU.constr K fun i => bV ⟨i.val, by omega⟩) y).property
    have h2' : symmPair A x.val y.val = 0 := hUiso x.val x.property y.val y.property
    rw [h1, h2']
  obtain ⟨Q, hQdet, hQorth, hQext⟩ := witt_isometric_extension h2 hA hAdet U f hf_inj hf_iso
  let LQ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul Q hQdet) (Matrix.mul_nonsing_inv Q hQdet)
  have hLQ : ∀ v, LQ v = Q.mulVec v := fun _ => rfl
  refine ⟨V.map LQ.symm.toLinearMap, ?_, ?_, LinearEquiv.finrank_map_eq _ V⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    have h1 : symmPair A (Q.mulVec (LQ.symm x)) (Q.mulVec (LQ.symm y)) =
        symmPair A (LQ.symm x) (LQ.symm y) := by
      rw [← symmPair_conj, hQorth]
    rw [← h1, ← hLQ, ← hLQ, LQ.apply_symm_apply, LQ.apply_symm_apply]
    exact hViso x hx y hy
  · intro x hx
    refine ⟨Q.mulVec x, ?_, by simp only [LinearEquiv.coe_toLinearMap, ← hLQ, LQ.symm_apply_apply]⟩
    rw [hQext ⟨x, hx⟩]
    exact ((bU.constr K fun i => bV ⟨i.val, by omega⟩) ⟨x, hx⟩).property

/-- From a splitting `A ≅ H_w ⊕ C` with `C` anisotropic, identifies `wittIndex A = w`, exhibits
an attaining `w`-dimensional totally isotropic subspace, and proves every inclusion-maximal
totally isotropic subspace has dimension `w`. -/
private theorem wittIndex_and_maximal_of_split (h2 : (2 : K) ≠ 0) {n w : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hw : 2 * w ≤ n)
    {C : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K} (han : IsAnisotropic C)
    (hsplit : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm))) :
    wittIndex A = w ∧
    (∃ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = w) ∧
    (∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
      Module.finrank K W = w) := by
  set M : Matrix (Fin n) (Fin n) K :=
    (matBlockDiag (hyperbolicSum K w) C).submatrix
      (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm)
  rcases hsplit with ⟨P, hPdet, hPeq⟩
  obtain ⟨W0M, hW0M_iso, hW0M_dim, hW0M_max⟩ :=
    exists_maximal_totallyIsotropic_hyperbolicBlock hw han
  -- Transport `W0M` back to `A` along `P` and apply Witt extension to compare dimensions.
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul P hPdet) (Matrix.mul_nonsing_inv P hPdet)
  have hL_pair : ∀ x y, symmPair A (L x) (L y) = symmPair M x y := fun x y => by
    have hL : ∀ v, L v = P.mulVec v := fun _ => rfl
    rw [hL, hL, ← symmPair_conj, hPeq]
  let W0 : Submodule K (Fin n → K) := W0M.map L.toLinearMap
  have hW0_iso : IsTotallyIsotropicSubspace A W0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hL_pair]
    exact hW0M_iso x hx y hy
  have hW0_dim : Module.finrank K W0 = w := by
    rw [LinearEquiv.finrank_map_eq, hW0M_dim]
  have hW0_max : ∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' →
      W0 ≤ W' → W0 = W' := by
    intro W' hW'iso hle
    let W'M := W'.map L.symm.toLinearMap
    have hW'M_iso : IsTotallyIsotropicSubspace M W'M := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      rw [← hL_pair, L.apply_symm_apply, L.apply_symm_apply]
      exact hW'iso x hx y hy
    have hleM : W0M ≤ W'M := fun x hx => ⟨L x, hle ⟨x, hx, rfl⟩, L.symm_apply_apply x⟩
    have heqM := hW0M_max W'M hW'M_iso hleM
    ext y
    constructor
    · exact fun hy => hle hy
    · intro hy
      have hyM : L.symm y ∈ W0M := heqM ▸ ⟨y, hy, rfl⟩
      exact ⟨L.symm y, hyM, L.apply_symm_apply y⟩
  have hle_w : ∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      Module.finrank K W ≤ w := by
    intro W hWiso
    by_contra hgt
    obtain ⟨W', hW'_iso, hW0_le, hdimW'⟩ :=
      exists_totallyIsotropic_sup_of_finrank_le h2 hA hAdet hW0_iso hWiso (by omega)
    have heq := hW0_max W' hW'_iso hW0_le
    rw [← heq, hW0_dim] at hdimW'
    omega
  have hmax_eq : ∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
      Module.finrank K W = w := by
    intro W hWiso hWmax
    have hle := hle_w W hWiso
    by_contra hne
    obtain ⟨W', hW'_iso, hW_le, hdimW'⟩ :=
      exists_totallyIsotropic_sup_of_finrank_le h2 hA hAdet hWiso hW0_iso (by omega)
    have heq := hWmax W' hW'_iso hW_le
    rw [← heq, hW0_dim] at hdimW'
    omega
  have hwitt : wittIndex A = w := by
    unfold wittIndex
    have hgr : IsGreatest
        {d : ℕ | ∃ W : Submodule K (Fin n → K),
          IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = d} w := by
      refine ⟨⟨W0, hW0_iso, hW0_dim⟩, ?_⟩
      rintro d ⟨W, hWiso, rfl⟩
      exact hle_w W hWiso
    exact hgr.csSup_eq
  exact ⟨hwitt, ⟨W0, hW0_iso, hW0_dim⟩, hmax_eq⟩

/-- **E. Witt's (1937) Hyperbolic Decomposition Theorem**: every nondegenerate symmetric matrix `A`
splits as `H_{wittIndex A} ⊕ C` with `C` anisotropic, and every inclusion-maximal totally isotropic
subspace has dimension `wittIndex A`. -/
theorem witt_hyperbolic_decomposition (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det) :
    ∃ hw : 2 * wittIndex A ≤ n,
      (∃ W : Submodule K (Fin n → K),
        IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = wittIndex A) ∧
      (∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
        (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
        Module.finrank K W = wittIndex A) ∧
      ∃ C : Matrix (Fin (n - 2 * wittIndex A)) (Fin (n - 2 * wittIndex A)) K,
        C.IsSymm ∧ IsUnit C.det ∧ IsAnisotropic C ∧
        IsMatCongruent A
          ((matBlockDiag (hyperbolicSum K (wittIndex A)) C).submatrix
            (finCongr (Nat.add_sub_cancel' hw).symm)
            (finCongr (Nat.add_sub_cancel' hw).symm)) := by
  obtain ⟨w, hw, C, hCsymm, hCdet, hCan, hsplit⟩ := exists_hyperbolic_split h2 hA hAdet
  obtain ⟨hwitt, hex, hmax⟩ := wittIndex_and_maximal_of_split h2 hA hAdet hw hCan hsplit
  subst hwitt
  exact ⟨hw, hex, hmax, C, hCsymm, hCdet, hCan, hsplit⟩

/-- **Uniqueness of Witt's Hyperbolic Decomposition**: if `A ≅ H_w ⊕ C₁` with `C₁` anisotropic and
`A ≅ H_w ⊕ C₂`, then `w = wittIndex A` and `C₁ ≅ C₂`. -/
theorem witt_hyperbolic_uniqueness (h2 : (2 : K) ≠ 0) {n w : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hw : 2 * w ≤ n)
    {C₁ C₂ : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K}
    (han₁ : IsAnisotropic C₁)
    (hsplit₁ : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C₁).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm)))
    (hsplit₂ : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C₂).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm))) :
    w = wittIndex A ∧ IsMatCongruent C₁ C₂ := by
  have hC₁_det : IsUnit C₁.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    obtain ⟨x, hx_ne, hCx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact han₁ x hx_ne (by simp [symmQuad, symmPair, hCx])
  have hAdet : IsUnit A.det := by
    rcases hsplit₁ with ⟨P, _, hPeq⟩
    have hdet := congrArg Matrix.det hPeq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_submatrix_equiv_self, matBlockDiag_det, hyperbolicSum_det] at hdet
    have hrhs : IsUnit ((-1 : K) ^ w * C₁.det) := (isUnit_one.neg.pow w).mul hC₁_det
    rw [← hdet] at hrhs
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hrhs)
  obtain ⟨hwitt, _, _⟩ := wittIndex_and_maximal_of_split h2 hA hAdet hw han₁ hsplit₁
  refine ⟨hwitt.symm, ?_⟩
  have hcong_sub := hsplit₁.symm.trans hsplit₂
  let e := finCongr (Nat.add_sub_cancel' hw).symm
  have hC₁ : C₁.IsSymm := by
    rcases hsplit₁ with ⟨P, _, hPeq⟩
    have hsym : ((matBlockDiag (hyperbolicSum K w) C₁).submatrix e e).IsSymm :=
      hPeq ▸ isSymm_conj hA P
    ext i j
    have h := congrFun (congrFun hsym (e.symm (Fin.natAdd (2 * w) i)))
      (e.symm (Fin.natAdd (2 * w) j))
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply, matBlockDiag_apply] using h
  have hcong_bl : IsMatCongruent (matBlockDiag (hyperbolicSum K w) C₁)
      (matBlockDiag (hyperbolicSum K w) C₂) := by
    have hsub1 : ((matBlockDiag (hyperbolicSum K w) C₁).submatrix e e).submatrix e.symm e.symm =
        matBlockDiag (hyperbolicSum K w) C₁ := by
      ext i j
      simp [e]
    have hsub2 : ((matBlockDiag (hyperbolicSum K w) C₂).submatrix e e).submatrix e.symm e.symm =
        matBlockDiag (hyperbolicSum K w) C₂ := by
      ext i j
      simp [e]
    rw [← hsub1, ← hsub2]
    exact hcong_sub.submatrix e.symm
  exact witt_cancellation h2 (hyperbolicSum_isSymm K w) hC₁ hcong_bl

end HyperbolicDecomposition

end Cslib.LinearAlgebra.WittAndCartanDieudonne
