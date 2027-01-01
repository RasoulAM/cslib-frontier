/-
Copyright (c) 2026 Michael Amir, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Shared Matrix-Rank, Specialization, and Base-Change Descent Helpers

This module consolidates general-width and width-2 matrix-rank characterizations, specialization
rank bounds, base-change rank preservation, and ROABP interval-product rank monotonicity helpers
shared across `ConcentrationW2`, `RankPreservationW2`, and `RankAndSchur`, reusing
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`.

## Main results

* `isUnit_iff_rank_eq`, `genericRank_eq_full_iff_det_ne_zero`:
  full-rank characterizations for square field and polynomial matrices.
* `rank_map_le_genericRank`, `genericRank_map_eq`: specialization upper bound and scalar-extension
  invariance for `genericRank`.
* `rank_one_iff_two_by_two`, `genericRank_one_iff_two_by_two`, `smul_eq_outer_of_det_zero`:
  exact rank-1 characterizations and division-free outer-product factorization for `2 × 2` matrices.
* `rank_eval_eq_genericRank_baseChange`: exact rank-preservation descent along field extensions.
* `genericRank_intervalProd_le_sub`, `genericRank_paddedIntervalProd_le_sub`,
  `paddedIntervalProd_eq_zero_of_sub`: interval and padded-interval rank monotonicity.
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial

/-! ### §1. General-Width Matrix Rank and `genericRank` Lemmas -/

/-- A square matrix over a field is invertible iff its rank equals its dimension. -/
theorem isUnit_iff_rank_eq {K : Type*} [Field K] {w : ℕ} (A : Matrix (Fin w) (Fin w) K) :
    IsUnit A ↔ A.rank = w := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card, Fintype.card_fin]

/-- A polynomial matrix has generic rank zero iff it is the zero matrix. -/
theorem genericRank_eq_zero_iff {σ F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) : genericRank A = 0 ↔ A = 0 := by
  unfold genericRank
  rw [Matrix.rank_eq_zero_iff]
  constructor
  · intro h
    refine Matrix.ext fun i j =>
      IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) ?_
    rw [Matrix.zero_apply, map_zero]
    exact congrFun (congrFun h i) j
  · rintro rfl
    exact Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]

/-- Generic rank of a product is at most the generic rank of the left factor. -/
theorem genericRank_le_of_mul_left {σ F : Type*} [Field F] {m k l : ℕ}
    (A : Matrix (Fin m) (Fin k) (MvPolynomial σ F))
    (B : Matrix (Fin k) (Fin l) (MvPolynomial σ F)) :
    genericRank (A * B) ≤ genericRank A := by
  unfold genericRank
  rw [Matrix.map_mul]
  exact Matrix.rank_mul_le_left _ _

/-- Generic rank of a product is at most the generic rank of the right factor. -/
theorem genericRank_le_of_mul_right {σ F : Type*} [Field F] {m k l : ℕ}
    (A : Matrix (Fin m) (Fin k) (MvPolynomial σ F))
    (B : Matrix (Fin k) (Fin l) (MvPolynomial σ F)) :
    genericRank (A * B) ≤ genericRank B := by
  unfold genericRank
  rw [Matrix.map_mul]
  exact Matrix.rank_mul_le_right _ _

/-- The `w × w` identity polynomial matrix has generic rank `w`. -/
theorem genericRank_one {σ F : Type*} [Field F] {w : ℕ} :
    genericRank (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ F)) = w := by
  unfold genericRank
  have h1 : (1 : Matrix (Fin w) (Fin w) (MvPolynomial σ F)).map
      (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))) = 1 :=
    map_one (RingHom.mapMatrix (algebraMap _ _))
  rw [h1, Matrix.rank_one, Fintype.card_fin]

/-- A square polynomial matrix has full generic rank iff its determinant is nonzero. -/
theorem genericRank_eq_full_iff_det_ne_zero {σ F : Type*} [Field F] {w : ℕ}
    (A : Matrix (Fin w) (Fin w) (MvPolynomial σ F)) :
    genericRank A = w ↔ A.det ≠ 0 := by
  let ι := algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  have hinj := IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  change (A.map ι).rank = w ↔ A.det ≠ 0
  rw [show (A.map ι).rank = w ↔ (A.map ι).det ≠ 0 by
    simpa only [Fintype.card_fin] using
      (Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card (A.map ι)).symm]
  change (ι.mapMatrix A).det ≠ 0 ↔ A.det ≠ 0
  rw [← ι.map_det A]
  exact ⟨fun h hd => h (by rw [hd, map_zero]), fun h hd => h (hinj (hd.trans (map_zero ι).symm))⟩

/-- Applying any ring homomorphism `φ : MvPolynomial σ F →+* K` into a field never increases
matrix rank beyond `genericRank A`. -/
theorem rank_map_le_genericRank {σ F K : Type*} [Field F] [Field K] {m n : ℕ}
    (φ : MvPolynomial σ F →+* K) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ F)) :
    (A.map φ).rank ≤ genericRank A :=
  Matrix.rank_map_le_rank_map_of_injective A φ
    (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))
    (IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))

/-- Extending scalars preserves `genericRank` for matrices of arbitrary dimensions. -/
theorem genericRank_map_eq {σ F K : Type*} [Field F] [Field K] [Algebra F K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MvPolynomial σ F)) :
    genericRank (A.map (MvPolynomial.map (algebraMap F K))) = genericRank A := by
  let ψ := MvPolynomial.map (σ := σ) (algebraMap F K)
  let ιF := algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  let ιK := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hcomp : (A.map ψ).map ιK = A.map (ιK.comp ψ) := Matrix.ext fun _ _ => rfl
  have hψinj := MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective (σ := σ)
  have hιKinj := IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  change ((A.map ψ).map ιK).rank = (A.map ιF).rank
  rw [hcomp]
  exact le_antisymm
    (Matrix.rank_map_le_rank_map_of_injective A (ιK.comp ψ) ιF
      (IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))))
    (Matrix.rank_map_le_rank_map_of_injective A ιF (ιK.comp ψ) (hιKinj.comp hψinj))

/-! ### §2. Width-2 Exact Rank Characterizations and Outer Factorization -/

/-- A `2 × 2` matrix over a field has rank `1` iff it is nonzero with determinant `0`. -/
theorem rank_one_iff_two_by_two {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.rank = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have hle : A.rank ≤ 2 := Matrix.rank_le_height A
  have h0 := Matrix.rank_eq_zero_iff (C := A)
  have h2 : A.rank = 2 ↔ A.det ≠ 0 := by
    simpa only [Fintype.card_fin] using
      (Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card A).symm
  constructor
  · intro h
    refine ⟨fun hz => Nat.one_ne_zero (h.symm.trans (h0.mpr hz)), ?_⟩
    by_contra hd
    rw [h2.mpr hd] at h
    omega
  · rintro ⟨hne, hd⟩
    have hne0 : A.rank ≠ 0 := fun h => hne (h0.mp h)
    have hne2 : A.rank ≠ 2 := fun h => h2.mp h hd
    omega

/-- A `2 × 2` polynomial matrix has generic rank `1` iff it is nonzero with determinant `0`. -/
theorem genericRank_one_iff_two_by_two {σ F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F)) :
    genericRank A = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have hle : genericRank A ≤ 2 := Matrix.rank_le_height _
  have h0 := genericRank_eq_zero_iff A
  have h2 := genericRank_eq_full_iff_det_ne_zero A
  constructor
  · intro h
    refine ⟨fun hz => Nat.one_ne_zero (h.symm.trans (h0.mpr hz)), ?_⟩
    by_contra hd
    rw [h2.mpr hd] at h
    omega
  · rintro ⟨hne, hd⟩
    have hne0 : genericRank A ≠ 0 := fun h => hne (h0.mp h)
    have hne2 : genericRank A ≠ 2 := fun h => h2.mp h hd
    omega

/-- A ring homomorphism into a field preserves the exact generic rank of a `2 × 2` polynomial
matrix whenever it preserves nonvanishing of the determinant and of every entry. -/
theorem rank_map_eq_genericRank_two_by_two {σ F L : Type*} [Field F] [Field L]
    (φ : MvPolynomial σ F →+* L) (A : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F))
    (hdet : A.det ≠ 0 → φ A.det ≠ 0) (hent : ∀ i j, A i j ≠ 0 → φ (A i j) ≠ 0) :
    (A.map φ).rank = genericRank A := by
  refine le_antisymm (rank_map_le_genericRank φ A) ?_
  by_cases h0 : genericRank A = 0
  · rw [h0]
    exact Nat.zero_le _
  by_cases h2 : genericRank A = 2
  · rw [h2]
    refine le_of_eq
      (((Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card _).mp ?_).trans
        (Fintype.card_fin 2)).symm
    change (φ.mapMatrix A).det ≠ 0
    rw [← φ.map_det A]
    exact hdet ((genericRank_eq_full_iff_det_ne_zero A).mp h2)
  have h1 : genericRank A = 1 := by
    have : genericRank A ≤ 2 := Matrix.rank_le_height _
    omega
  rw [h1]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ((genericRank_one_iff_two_by_two A).mp h1).left
  obtain ⟨j, hij⟩ := Function.ne_iff.mp hi
  have hmne : A.map φ ≠ 0 := fun hz => hent i j hij (congrFun (congrFun hz i) j)
  have hrne : (A.map φ).rank ≠ 0 := fun hz => hmne (Matrix.rank_eq_zero_iff.mp hz)
  omega

/-- Division-free rank-`≤ 1` `2 × 2` outer-product identity over any commutative ring. -/
theorem smul_eq_outer_of_det_zero {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : A.det = 0) (i₀ j₀ : Fin 2) :
    A i₀ j₀ • A = Matrix.of fun i j => A i j₀ * A i₀ j := by
  rw [Matrix.det_fin_two] at hdet
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have h := sub_eq_zero.mp hdet
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first | (rw [h]; ring) | (rw [← h]; ring) | ring

/-! ### §3. Base-Change Rank Descent -/

/-- Evaluating a scalar-extended polynomial matrix at the image of `a : σ → K` in an extension
field `L` preserves both evaluated rank and `genericRank`. -/
theorem rank_eval_eq_genericRank_baseChange {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    {m k : ℕ} (M : Matrix (Fin m) (Fin k) (MvPolynomial σ K)) (a : σ → K) :
    ((M.map (MvPolynomial.map (algebraMap K L))).map
        (MvPolynomial.eval (fun i => algebraMap K L (a i)))).rank =
      genericRank (M.map (MvPolynomial.map (algebraMap K L))) ↔
    (M.map (MvPolynomial.eval a)).rank = genericRank M := by
  have hev : (M.map (MvPolynomial.map (algebraMap K L))).map
      (MvPolynomial.eval (fun i => algebraMap K L (a i))) =
      (M.map (MvPolynomial.eval a)).map (algebraMap K L) :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply]
      exact (MvPolynomial.eval_map (algebraMap K L) _ _).trans
        (MvPolynomial.eval₂_comp (algebraMap K L) a _).symm
  rw [hev, Matrix.rank_map_of_field, genericRank_map_eq]

/-! ### §4. Interval and Padded-Interval Generic-Rank Monotonicity -/

/-- The generic rank of an unpadded interval product `[p, q)` is at most that of any sub-interval
`[a, b) ⊆ [p, q)`. -/
theorem genericRank_intervalProd_le_sub {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) {p a b q : ℕ}
    (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) :
    genericRank (P.intervalProd p q) ≤ genericRank (P.intervalProd a b) := by
  have hfac : P.intervalProd p q =
      P.intervalProd p a * P.intervalProd a b * P.intervalProd b q := by
    rw [P.intervalProd_mul hpa hab, P.intervalProd_mul (hpa.trans hab) hbq]
  rw [hfac]
  exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)

/-- The generic rank of a padded interval product `[p, q]` is at most that of any sub-interval
`[a, b] ⊆ [p, q]`. -/
theorem genericRank_paddedIntervalProd_le_sub {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) {p a b q : ℕ}
    (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) :
    genericRank (P.paddedIntervalProd p q) ≤ genericRank (P.paddedIntervalProd a b) := by
  have hright :
      genericRank (P.paddedIntervalProd p q) ≤ genericRank (P.paddedIntervalProd p b) := by
    by_cases hbq_eq : b = q
    · rw [hbq_eq]
    · rw [← P.paddedIntervalProd_mul (m := b) (by omega) (by omega)]
      exact genericRank_le_of_mul_left _ _
  refine hright.trans ?_
  by_cases hpa_eq : p = a
  · rw [hpa_eq]
  · rw [← P.paddedIntervalProd_mul (m := a - 1) (by omega) (by omega),
      show a - 1 + 1 = a by omega]
    exact genericRank_le_of_mul_right _ _

/-- If a padded sub-interval `[a, b] ⊆ [p, q]` vanishes, then so does `[p, q]`. -/
theorem paddedIntervalProd_eq_zero_of_sub {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) {p a b q : ℕ}
    (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q)
    (h0 : P.paddedIntervalProd a b = 0) :
    P.paddedIntervalProd p q = 0 := by
  have hle := genericRank_paddedIntervalProd_le_sub P hpa hab hbq
  rw [(genericRank_eq_zero_iff _).mpr h0] at hle
  exact (genericRank_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hle)

end Cslib.Circuits.Arithmetic.SumROABPPit
