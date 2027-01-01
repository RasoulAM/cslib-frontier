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
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# E. Witt's (1937) Cancellation and Isometric Extension Theorems

Formalizes Witt's cancellation theorem (in both `matBlockDiag` and `Matrix.fromBlocks` forms,
allowing singular `C, A, B`) and Witt's isometric extension theorem (from arbitrary, possibly
degenerate or totally isotropic, subspaces) over every field of characteristic `≠ 2`.

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.witt_cancellation`: block-diagonal Witt cancellation
  `C ⊕ A ≅ C ⊕ B → A ≅ B` for arbitrary symmetric `C, A` (including singular `C`; symmetry of `B`
  follows from congruence).
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.witt_cancellation_fromBlocks`: `Matrix.fromBlocks`
  variant of Witt cancellation.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.witt_isometric_extension`: every injective isometry
  from an arbitrary subspace `U` of `(Fin n → K, A)` extends to an orthogonal matrix `P`
  (`Pᵀ A P = A`).

## Implementation notes

* `witt_cancellation` diagonalizes `C` via `exists_isMatCongruent_diagonal` and inducts on the
  size of `C`, canceling nonzero 1×1 blocks via Householder exchange (`witt_cancellation_one`) and
  zero 1×1 blocks by direct block perturbation (`witt_cancellation_zero`).
* `witt_isometric_extension` inducts on `Module.finrank K (U ⊓ orthCompl A U)`:
  - the nondegenerate base case (`witt_isometric_extension_nondegenerate`) applies
    `witt_cancellation` to the Gram matrices on `U⊥` and `f(U)⊥`;
  - the degenerate step (`witt_isometric_extension_step`) picks matching hyperbolic partners via
    `exists_hyperbolic_partner` to extend `f` to `U ⊔ K ∙ z` with strictly smaller radical.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section WittCancellation

variable {K : Type u} [Field K]

/-- One-dimensional Witt cancellation: canceling a nonzero `1 × 1` diagonal block `![α]` from
`matBlockDiag (Matrix.diagonal ![α]) A ≅ matBlockDiag (Matrix.diagonal ![α]) B`. -/
private theorem witt_cancellation_one (h2 : (2 : K) ≠ 0) {n : ℕ}
    {α : K} (hα : α ≠ 0) {A B : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (hcong : IsMatCongruent (matBlockDiag (Matrix.diagonal ![α]) A)
      (matBlockDiag (Matrix.diagonal ![α]) B)) :
    IsMatCongruent A B := by
  rcases hcong with ⟨P, hPdet, hPeq⟩
  set M₁ := matBlockDiag (Matrix.diagonal ![α]) A
  set M₂ := matBlockDiag (Matrix.diagonal ![α]) B
  have hM₁_symm : M₁.IsSymm := matBlockDiag_isSymm (Matrix.isSymm_diagonal _) hA
  let z0 : Fin (1 + n) := ⟨0, Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left Nat.zero_lt_one)⟩
  let e₀ : Fin (1 + n) → K := Pi.single z0 1
  let u : Fin (1 + n) → K := P.mulVec e₀
  -- Step 1: use Householder exchange to align `u = P e₀` with `e₀`.
  have hQ_e₀ : symmQuad M₁ e₀ = α := by
    rw [symmQuad, symmPair_single]
    simp [M₁, matBlockDiag_apply, z0]
  have hQ_u : symmQuad M₁ u = α := by
    dsimp only [u]
    rw [← symmQuad_conj, hPeq, symmQuad, symmPair_single]
    simp [M₂, matBlockDiag_apply, z0]
  have hex := householderRefl_exchange h2 hM₁_symm (hQ_u.symm ▸ hα) (hQ_u.trans hQ_e₀.symm)
  have hQ_exists : ∃ Q : Matrix (Fin (1 + n)) (Fin (1 + n)) K,
      IsUnit Q.det ∧ Q.transpose * M₁ * Q = M₂ ∧ Q.mulVec e₀ = e₀ := by
    rcases hex with ⟨hsub, hmv⟩ | ⟨hadd, hmv⟩
    · let R := householderRefl M₁ (u - e₀)
      refine ⟨R * P, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, householderRefl_det hM₁_symm hsub]
        exact (isUnit_one.neg).mul hPdet
      · exact (householderRefl_mul_conj hM₁_symm hsub).trans hPeq
      · rw [← Matrix.mulVec_mulVec]
        exact hmv
    · let R := -(householderRefl M₁ (u + e₀))
      refine ⟨R * P, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, householderRefl_det hM₁_symm hadd]
        have h1 : IsUnit ((-1 : K) ^ (1 + n)) := (isUnit_one.neg).pow _
        exact (h1.mul isUnit_one.neg).mul hPdet
      · dsimp only [R]
        simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]
        exact (householderRefl_mul_conj hM₁_symm hadd).trans hPeq
      · dsimp only [R]
        rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hmv, neg_neg]
  obtain ⟨Q, hQdet, hQeq, hQe₀⟩ := hQ_exists
  -- Step 2: deduce that `Q` is block-diagonal `1 ⊕ Q'`.
  have hcol0 : ∀ i : Fin (1 + n), Q i z0 = if i = z0 then 1 else 0 := by
    intro i
    have hi := congrFun hQe₀ i
    simpa [e₀, Matrix.mulVec_single, Pi.single_apply, eq_comm] using hi
  have hrow0 : ∀ j : Fin n, Q z0 (Fin.natAdd 1 j) = 0 := by
    intro j
    have h0j : M₂ z0 (Fin.natAdd 1 j) = 0 := by
      simp [M₂, matBlockDiag_apply, z0]
    rw [← hQeq, ← symmPair_single (Q.transpose * M₁ * Q) z0 (Fin.natAdd 1 j),
      symmPair_conj] at h0j
    have hpair_e₀ : symmPair M₁ (Q.mulVec (Pi.single z0 1))
        (Q.mulVec (Pi.single (Fin.natAdd 1 j) 1)) = α * Q z0 (Fin.natAdd 1 j) := by
      change symmPair M₁ (Q.mulVec e₀) (Q.mulVec (Pi.single (Fin.natAdd 1 j) 1)) = _
      rw [hQe₀, symmPair, single_dotProduct, one_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single z0]
      · have hM00 : M₁ z0 z0 = α := by
          simp [M₁, matBlockDiag_apply, z0]
        rw [hM00, Matrix.mulVec_single]
        simp
      · intro k _ hk
        have hMk : M₁ z0 k = 0 := by
          have hk0 : ¬ k.val < 1 := by
            intro hlt
            apply hk
            apply Fin.ext
            dsimp only [z0]
            omega
          simp [M₁, matBlockDiag_apply, z0, hk0]
        rw [hMk, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hpair_e₀] at h0j
    exact (mul_eq_zero.mp h0j).resolve_left hα
  let Q' : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => Q (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  have hQ_eq_block : Q = matBlockDiag (1 : Matrix (Fin 1) (Fin 1) K) Q' := by
    ext i j
    rw [matBlockDiag_apply]
    by_cases hi : i.val < 1
    · have hi0 : i = z0 := Fin.ext (by
        dsimp only [z0]
        omega)
      rw [dite_eq_left hi]
      by_cases hj : j.val < 1
      · have hj0 : j = z0 := Fin.ext (by
          dsimp only [z0]
          omega)
        have hij1 : (⟨i.val, hi⟩ : Fin 1) = ⟨j.val, hj⟩ := Fin.ext (by
          dsimp
          omega)
        rw [dite_eq_left hj, hij1, Matrix.one_apply_eq]
        rw [hi0, hj0, hcol0]
        simp
      · have hj' : j = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext
          simp
          omega
        rw [dite_eq_right hj, hi0, hj', hrow0]
    · have hi' : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext
        simp
        omega
      rw [dite_eq_right hi]
      by_cases hj : j.val < 1
      · have hj0 : j = z0 := Fin.ext (by
          dsimp only [z0]
          omega)
        have hne : i ≠ z0 := fun h => hi (by
          rw [h]
          dsimp only [z0]
          omega)
        rw [dite_eq_left hj, hj0, hcol0]
        simp [hne]
      · have hj' : j = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext
          simp
          omega
        rw [dite_eq_right hj]
        conv_lhs => rw [hi', hj']
        simp [Q']
  -- Step 3: read off `Q'ᵀ A Q' = B` and invertibility of `Q'`.
  have hQ'_det : IsUnit Q'.det := by
    rw [hQ_eq_block, matBlockDiag_det, Matrix.det_one, one_mul] at hQdet
    exact hQdet
  refine ⟨Q', hQ'_det, ?_⟩
  rw [hQ_eq_block, matBlockDiag_transpose, Matrix.transpose_one] at hQeq
  dsimp only [M₁, M₂] at hQeq
  rw [matBlockDiag_mul, matBlockDiag_mul] at hQeq
  ext i j
  have hij := congrFun (congrFun hQeq (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
  simpa [matBlockDiag_apply] using hij

/-- Reindexing `matBlockDiag (Matrix.diagonal d) X` from `(m + 1) + n` to `1 + (m + n)` peels off
the leading `1 × 1` diagonal entry `d 0`. -/
private theorem matBlockDiag_diag_succ_reidx {m n : ℕ} (d : Fin (m + 1) → K)
    (X : Matrix (Fin n) (Fin n) K) :
    (matBlockDiag (Matrix.diagonal d) X).submatrix
        (finCongr (by omega : m + 1 + n = 1 + (m + n))).symm
        (finCongr (by omega : m + 1 + n = 1 + (m + n))).symm =
      matBlockDiag (Matrix.diagonal ![d 0])
        (matBlockDiag (Matrix.diagonal fun i : Fin m => d i.succ) X) := by
  ext i j
  simp only [Matrix.submatrix_apply, matBlockDiag_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  by_cases hi0 : i.val < 1
  · rw [dite_eq_left (by omega : i.val < m + 1), dite_eq_left hi0]
    by_cases hj0 : j.val < 1
    · rw [dite_eq_left (by omega : j.val < m + 1), dite_eq_left hj0]
      have hi_eq : (⟨i.val, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by
        dsimp
        omega)
      have hj_eq : (⟨j.val, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by
        dsimp
        omega)
      have hi1 : (⟨i.val, hi0⟩ : Fin 1) = 0 := Fin.ext (by
        dsimp
        omega)
      have hj1 : (⟨j.val, hj0⟩ : Fin 1) = 0 := Fin.ext (by
        dsimp
        omega)
      simp [hi_eq, hj_eq, hi1, hj1]
    · rw [dite_eq_right hj0]
      by_cases hjm : j.val < m + 1
      · rw [dite_eq_left hjm]
        have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ ⟨j.val, hjm⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        simp [hne]
      · rw [dite_eq_right hjm]
  · rw [dite_eq_right hi0]
    by_cases hj0 : j.val < 1
    · rw [dite_eq_left hj0]
      by_cases him : i.val < m + 1
      · rw [dite_eq_left him, dite_eq_left (by omega : j.val < m + 1)]
        have hne : (⟨i.val, him⟩ : Fin (m + 1)) ≠ ⟨j.val, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        simp [hne]
      · rw [dite_eq_right him, dite_eq_left (by omega : j.val < m + 1)]
    · rw [dite_eq_right hj0]
      by_cases him : i.val < m + 1 <;> by_cases hjm : j.val < m + 1
      · rw [dite_eq_left him, dite_eq_left hjm, dite_eq_left (by omega : i.val - 1 < m),
          dite_eq_left (by omega : j.val - 1 < m)]
        by_cases hij : i.val = j.val
        · have h1 : (⟨i.val, him⟩ : Fin (m + 1)) = ⟨j.val, hjm⟩ := Fin.ext hij
          have h2 : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩ := Fin.ext (by
            dsimp
            omega)
          rw [h1, h2]
          simp only [Matrix.diagonal_apply_eq]
          congr 1
          apply Fin.ext
          simp
          omega
        · have h1 : (⟨i.val, him⟩ : Fin (m + 1)) ≠ ⟨j.val, hjm⟩ := fun h => hij (Fin.mk.inj h)
          have h2 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val - 1, by omega⟩ := by
            intro h
            have hval := Fin.mk.inj h
            omega
          simp [h1, h2]
      · rw [dite_eq_left him, dite_eq_right hjm, dite_eq_left (by omega : i.val - 1 < m),
          dite_eq_right (by omega : ¬ j.val - 1 < m)]
      · rw [dite_eq_right him, dite_eq_left hjm, dite_eq_right (by omega : ¬ i.val - 1 < m),
          dite_eq_left (by omega : j.val - 1 < m)]
      · rw [dite_eq_right him, dite_eq_right hjm, dite_eq_right (by omega : ¬ i.val - 1 < m),
          dite_eq_right (by omega : ¬ j.val - 1 < m)]
        congr 1 <;> apply Fin.ext <;> dsimp <;> omega

/-- One-dimensional zero-block Witt cancellation: canceling a `1 × 1` zero block from
`matBlockDiag (Matrix.diagonal ![0]) A ≅ matBlockDiag (Matrix.diagonal ![0]) B` by direct block
perturbation of the congruence matrix (characteristic-free, no diagonalization needed). -/
private theorem witt_cancellation_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hcong : IsMatCongruent (matBlockDiag (Matrix.diagonal ![(0 : K)]) A)
      (matBlockDiag (Matrix.diagonal ![(0 : K)]) B)) :
    IsMatCongruent A B := by
  rcases hcong with ⟨P, hPdet, hPeq⟩
  let P' : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K := P.submatrix finSumFinEquiv finSumFinEquiv
  have hP'det : IsUnit P'.det := by simpa [P', Matrix.det_submatrix_equiv_self] using hPdet
  have hdiag0 : (Matrix.diagonal ![(0 : K)]) = 0 := Matrix.ext fun i j => by simp [Fin.eq_zero]
  have hP'eq : P'.transpose * Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0 A * P' =
      Matrix.fromBlocks 0 0 0 B := by
    rw [show Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0 A =
        (matBlockDiag (Matrix.diagonal ![(0 : K)]) A).submatrix finSumFinEquiv finSumFinEquiv by
          simp [matBlockDiag, hdiag0]]
    dsimp only [P']
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hPeq]
    simp [matBlockDiag, hdiag0]
  let u : Matrix (Fin n) (Fin 1) K := P'.toBlocks₂₁
  let Q₀ : Matrix (Fin n) (Fin n) K := P'.toBlocks₂₂
  rw [← Matrix.fromBlocks_toBlocks P', Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hP'eq
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at hP'eq
  have huAu : u.transpose * A * u = 0 := by
    simpa [u, Matrix.mul_assoc] using congrArg Matrix.toBlocks₁₁ hP'eq
  have huAQ : u.transpose * A * Q₀ = 0 := by
    simpa [u, Q₀, Matrix.mul_assoc] using congrArg Matrix.toBlocks₁₂ hP'eq
  have hQAu : Q₀.transpose * A * u = 0 := by
    simpa [u, Q₀, Matrix.mul_assoc] using congrArg Matrix.toBlocks₂₁ hP'eq
  have hQAQ : Q₀.transpose * A * Q₀ = B := by
    simpa [Q₀, Matrix.mul_assoc] using congrArg Matrix.toBlocks₂₂ hP'eq
  by_cases hQ₀ : IsUnit Q₀.det
  · exact ⟨Q₀, hQ₀, hQAQ⟩
  · obtain ⟨v₀, hv₀_ne, hQ₀v₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by simpa using hQ₀)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀_ne
    let u₀ : Fin n → K := fun i => u i 0
    let X : Matrix (Fin 1) (Fin n) K := fun _ j => if j = i₀ then 1 else 0
    let Q : Matrix (Fin n) (Fin n) K := Q₀ + u * X
    have hQeq : Q.transpose * A * Q = B := by
      have hexp : Q.transpose * A * Q = Q₀.transpose * A * Q₀ + (Q₀.transpose * A * u) * X +
          X.transpose * (u.transpose * A * Q₀) + X.transpose * ((u.transpose * A * u) * X) := by
        simp only [Q, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc]
        abel
      simp [hexp, hQAQ, hQAu, huAQ, huAu]
    have hQ_surj : Function.Surjective Q.mulVecLin := fun y => by
      let v : Fin 1 ⊕ Fin n → K := P'⁻¹.mulVec (Sum.elim (0 : Fin 1 → K) y)
      have hPv : P'.mulVec v = Sum.elim (0 : Fin 1 → K) y := by
        simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P' hP'det]
      have hy : Q₀.mulVec (v ∘ Sum.inr) + v (Sum.inl 0) • u₀ = y := by
        ext i
        have hi := congrFun hPv (Sum.inr i)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Sum.elim_inr] at hi
        simpa [Matrix.mulVec, dotProduct, Q₀, u₀, u, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          add_comm, mul_comm] using hi
      refine ⟨(v ∘ Sum.inr) + ((v (Sum.inl 0) - v (Sum.inr i₀)) * (v₀ i₀)⁻¹) • v₀, ?_⟩
      change Q.mulVec _ = y
      have hXu : ∀ w : Fin n → K, (u * X).mulVec w = w i₀ • u₀ := fun w => by
        ext i
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, X, u₀, mul_comm]
      have hwi₀ : ((v ∘ Sum.inr) + ((v (Sum.inl 0) - v (Sum.inr i₀)) * (v₀ i₀)⁻¹) • v₀) i₀ =
          v (Sum.inl 0) := by
        simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_assoc,
          inv_mul_cancel₀ hi₀, mul_one, add_sub_cancel]
      rw [show Q = Q₀ + u * X from rfl, Matrix.add_mulVec, hXu, hwi₀, Matrix.mulVec_add,
        Matrix.mulVec_smul, hQ₀v₀, smul_zero, add_zero, hy]
    have hQdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr fun h0 => by
      obtain ⟨w, hw_ne, hQw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hw_ne (LinearMap.injective_iff_surjective.mpr hQ_surj (by simpa using hQw))
    exact ⟨Q, hQdet, hQeq⟩

/-- **E. Witt's (1937) Cancellation Theorem** (block-diagonal form, allowing singular `C, A, B`):
if `C` and `A` are symmetric over a field of characteristic `≠ 2` and `C ⊕ A ≅ C ⊕ B`, then
`A ≅ B` (symmetry of `B` follows from congruence). -/
theorem witt_cancellation (h2 : (2 : K) ≠ 0) {m n : ℕ}
    {C : Matrix (Fin m) (Fin m) K} {A B : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hA : A.IsSymm)
    (hcong : IsMatCongruent (matBlockDiag C A) (matBlockDiag C B)) :
    IsMatCongruent A B := by
  obtain ⟨d, hCd⟩ := exists_isMatCongruent_diagonal h2 hC
  have hdiag_cong : IsMatCongruent (matBlockDiag (Matrix.diagonal d) A)
      (matBlockDiag (Matrix.diagonal d) B) := by
    have h1 := matBlockDiag_congr hCd (IsMatCongruent.refl A)
    have h2' := matBlockDiag_congr hCd (IsMatCongruent.refl B)
    exact h1.symm.trans (hcong.trans h2')
  clear hC hCd hcong C
  induction m with
  | zero =>
    let e : Fin (0 + n) ≃ Fin n := finCongr (Nat.zero_add n)
    have hAeq : (matBlockDiag (Matrix.diagonal d) A).submatrix e.symm e.symm = A := by
      ext i j
      simp [matBlockDiag_apply, e]
    have hBeq : (matBlockDiag (Matrix.diagonal d) B).submatrix e.symm e.symm = B := by
      ext i j
      simp [matBlockDiag_apply, e]
    rw [← hAeq, ← hBeq]
    exact hdiag_cong.submatrix e.symm
  | succ m ih =>
    let d_tail : Fin m → K := fun i => d i.succ
    let eAssoc : Fin ((m + 1) + n) ≃ Fin (1 + (m + n)) := finCongr (by omega)
    have hstep_cong : IsMatCongruent
        (matBlockDiag (Matrix.diagonal ![d 0]) (matBlockDiag (Matrix.diagonal d_tail) A))
        (matBlockDiag (Matrix.diagonal ![d 0]) (matBlockDiag (Matrix.diagonal d_tail) B)) := by
      rw [← matBlockDiag_diag_succ_reidx d A, ← matBlockDiag_diag_succ_reidx d B]
      exact hdiag_cong.submatrix eAssoc.symm
    have hA_tail := matBlockDiag_isSymm (Matrix.isSymm_diagonal d_tail) hA
    by_cases h0 : d 0 = 0
    · rw [h0] at hstep_cong
      exact ih (d := d_tail) (witt_cancellation_zero hstep_cong)
    · exact ih (d := d_tail) (witt_cancellation_one h2 h0 hA_tail hstep_cong)

/-- **E. Witt's (1937) Cancellation Theorem** (`Matrix.fromBlocks` form, allowing singular
`C, A, B`). -/
theorem witt_cancellation_fromBlocks (h2 : (2 : K) ≠ 0) {m n : ℕ}
    {C : Matrix (Fin m) (Fin m) K} {A B : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hA : A.IsSymm)
    (hcong : ∃ P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K,
      IsUnit P.det ∧ P.transpose * Matrix.fromBlocks C 0 0 A * P = Matrix.fromBlocks C 0 0 B) :
    IsMatCongruent A B := by
  refine witt_cancellation h2 hC hA ?_
  rcases hcong with ⟨P, hP, hPeq⟩
  refine ⟨P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
  simp only [matBlockDiag, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hPeq]

end WittCancellation

section WittExtension

variable {K : Type u} [Field K] {n : ℕ}

/-- Column-matrix invertibility for an internal direct sum `W ⊓ W' = ⊥` with `m + k = n`:
assembling linearly independent families `u : Fin m → Fin n → K` in `W` and
`p : Fin k → Fin n → K` in `W'` produces an invertible `n × n` matrix. -/
theorem isUnit_directSum_colMatrix {m k : ℕ} (hmk : m + k = n)
    {W W' : Submodule K (Fin n → K)} (hdisj : W ⊓ W' = ⊥)
    (u : Fin m → Fin n → K) (hu_mem : ∀ r, u r ∈ W)
    (hu_indep : ∀ c : Fin m → K, (∑ r, c r • u r) = 0 → ∀ r, c r = 0)
    (p : Fin k → Fin n → K) (hp_mem : ∀ r, p r ∈ W')
    (hp_indep : ∀ c : Fin k → K, (∑ r, c r • p r) = 0 → ∀ r, c r = 0) :
    IsUnit (((Matrix.of fun i j =>
      Sum.elim (fun r => u r i) (fun r => p r i) (finSumFinEquiv.symm j)) :
        Matrix (Fin n) (Fin (m + k)) K).submatrix
        id (finCongr hmk).symm).det := by
  let E : Matrix (Fin n) (Fin (m + k)) K := Matrix.of fun i j =>
    Sum.elim (fun r => u r i) (fun r => p r i) (finSumFinEquiv.symm j)
  change IsUnit (E.submatrix id (finCongr hmk).symm).det
  let eFin : Fin (m + k) ≃ Fin n := finCongr hmk
  have hE_inj : ∀ c : Fin (m + k) → K, E.mulVec c = 0 → c = 0 := by
    intro c hc
    let uVec : Fin n → K := ∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • u r
    let pVec : Fin n → K := ∑ r : Fin k, c (finSumFinEquiv (Sum.inr r)) • p r
    have huVec_mem : uVec ∈ W := Submodule.sum_mem _ fun r _ => W.smul_mem _ (hu_mem r)
    have hpVec_mem : pVec ∈ W' := Submodule.sum_mem _ fun r _ => W'.smul_mem _ (hp_mem r)
    have hsum_eq : uVec + pVec = E.mulVec c := by
      ext i
      have hsplit : E.mulVec c i =
          (∑ r : Fin m, u r i * c (finSumFinEquiv (Sum.inl r))) +
          (∑ r : Fin k, p r i * c (finSumFinEquiv (Sum.inr r))) := by
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp [E]
      rw [hsplit]
      simp only [uVec, pVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hu0 : uVec = 0 := by
      have hmem : uVec ∈ W ⊓ W' := by
        refine ⟨huVec_mem, ?_⟩
        have heq : uVec = -pVec := eq_neg_of_add_eq_zero_left (hsum_eq.trans hc)
        rw [heq]
        exact W'.neg_mem hpVec_mem
      rwa [hdisj, Submodule.mem_bot] at hmem
    have hp0 : pVec = 0 := by
      have hzero : uVec + pVec = 0 := hsum_eq.trans hc
      rw [hu0, zero_add] at hzero
      exact hzero
    have hcL := hu_indep (fun r => c (finSumFinEquiv (Sum.inl r))) hu0
    have hcR := hp_indep (fun r => c (finSumFinEquiv (Sum.inr r))) hp0
    ext j
    cases hj : finSumFinEquiv.symm j with
    | inl r =>
      have hj_eq : j = finSumFinEquiv (Sum.inl r) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj_eq]
      exact hcL r
    | inr r =>
      have hj_eq : j = finSumFinEquiv (Sum.inr r) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj_eq]
      exact hcR r
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have h0 : E.mulVec (x ∘ eFin) = 0 := by
    ext i
    have hi := congrFun hmul i
    simpa [eFin, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eFin.symm] using hi
  have hc0 := hE_inj _ h0
  exact hx (funext fun j => by simpa using congrFun hc0 (eFin.symm j))

/-- Gram matrix of two mutually `A`-orthogonal column families `u` and `p` is block-diagonal. -/
private theorem directSum_colMatrix_gram {m k : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (u : Fin m → Fin n → K) (p : Fin k → Fin n → K)
    (horth : ∀ (a : Fin k) (b : Fin m), symmPair A (p a) (u b) = 0) :
    let E : Matrix (Fin n) (Fin (m + k)) K := Matrix.of fun i j =>
      Sum.elim (fun r => u r i) (fun r => p r i) (finSumFinEquiv.symm j)
    E.transpose * A * E =
      matBlockDiag (Matrix.of fun i j => symmPair A (u i) (u j))
        (Matrix.of fun i j => symmPair A (p i) (p j)) := by
  intro E
  ext i j
  rw [← symmPair_single (E.transpose * A * E) i j, symmPair_conj]
  have hcol : ∀ t : Fin (m + k), E.mulVec (Pi.single t 1) =
      Sum.elim u p (finSumFinEquiv.symm t) := by
    intro t
    ext l
    rw [Matrix.mulVec_single]
    simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_one, E, Matrix.of_apply]
    cases finSumFinEquiv.symm t <;> rfl
  rw [hcol i, hcol j]
  simp only [matBlockDiag, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b => simp
    | inr b => exact (symmPair_comm hA _ _).trans (horth b a)
  | inr a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b => exact horth a b
    | inr b => simp

/-- Base case of Witt's isometric extension theorem: when `U` is nondegenerate (`U ⊓ U⊥ = ⊥`),
any injective isometry `f : U →ₗ[K] (Fin n → K)` extends to an orthogonal matrix `P` via Witt
cancellation on the orthogonal complements `U⊥` and `f(U)⊥`. -/
private theorem witt_isometric_extension_nondegenerate (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)) (hf_inj : Function.Injective f)
    (hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val)
    (hrad_bot : U ⊓ orthCompl A U = ⊥) :
    ∃ P : Matrix (Fin n) (Fin n) K,
      IsUnit P.det ∧ P.transpose * A * P = A ∧ ∀ x : U, P.mulVec x.val = f x := by
  let V : Submodule K (Fin n → K) := LinearMap.range f
  have hV_dim : Module.finrank K V = Module.finrank K U := LinearMap.finrank_range_of_inj hf_inj
  have hV_rad : V ⊓ orthCompl A V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y ⟨hyV, hyP⟩
    obtain ⟨x, rfl⟩ := hyV
    have hxP : x.val ∈ orthCompl A U := by
      intro z hz
      rw [← hf_iso x ⟨z, hz⟩]
      exact hyP (f ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩
    have hx0 : x.val = 0 := by
      have hmem : x.val ∈ U ⊓ orthCompl A U := ⟨x.property, hxP⟩
      rwa [hrad_bot, Submodule.mem_bot] at hmem
    have hx_zero : x = 0 := Subtype.ext hx0
    rw [hx_zero, map_zero]
  set m := Module.finrank K U
  set k := Module.finrank K (orthCompl A U)
  have hmk : m + k = n := by
    have hdim := finrank_orthCompl hA hAdet U
    omega
  have hV_perp_dim : Module.finrank K (orthCompl A V) = k := by
    have hdim := finrank_orthCompl hA hAdet V
    omega
  -- Phase 1: assemble basis matrices `E₁'` for `U ⊕ U⊥` and `E₂'` for `V ⊕ V⊥`.
  let bU : Module.Basis (Fin m) K U := Module.finBasis K U
  let bUP : Module.Basis (Fin k) K (orthCompl A U) := Module.finBasis K (orthCompl A U)
  let bVP : Module.Basis (Fin k) K (orthCompl A V) :=
    (Module.finBasis K (orthCompl A V)).reindex (finCongr hV_perp_dim)
  let E₁ : Matrix (Fin n) (Fin (m + k)) K := Matrix.of fun i j =>
    Sum.elim (fun r => (bU r).val i) (fun r => (bUP r).val i) (finSumFinEquiv.symm j)
  let E₂ : Matrix (Fin n) (Fin (m + k)) K := Matrix.of fun i j =>
    Sum.elim (fun r => f (bU r) i) (fun r => (bVP r).val i) (finSumFinEquiv.symm j)
  let eFin : Fin (m + k) ≃ Fin n := finCongr hmk
  let E₁' : Matrix (Fin n) (Fin n) K := E₁.submatrix id eFin.symm
  let E₂' : Matrix (Fin n) (Fin n) K := E₂.submatrix id eFin.symm
  have hE₁'_det : IsUnit E₁'.det :=
    isUnit_directSum_colMatrix hmk hrad_bot
      (fun r => (bU r).val) (fun r => (bU r).property)
      (fun c hc => Fintype.linearIndependent_iff.mp bU.linearIndependent c
        (Subtype.ext (by simpa using hc)))
      (fun r => (bUP r).val) (fun r => (bUP r).property)
      (fun c hc => Fintype.linearIndependent_iff.mp bUP.linearIndependent c
        (Subtype.ext (by simpa using hc)))
  have hE₂'_det : IsUnit E₂'.det :=
    isUnit_directSum_colMatrix hmk hV_rad
      (fun r => f (bU r)) (fun r => ⟨bU r, rfl⟩)
      (fun c hc => Fintype.linearIndependent_iff.mp bU.linearIndependent c
        (hf_inj (by simpa [map_sum, map_smul] using hc)))
      (fun r => (bVP r).val) (fun r => (bVP r).property)
      (fun c hc => Fintype.linearIndependent_iff.mp bVP.linearIndependent c
        (Subtype.ext (by simpa using hc)))
  -- Phase 2: compute Gram matrices `C ⊕ D₁` and `C ⊕ D₂` and cancel `C` via Witt cancellation.
  let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => symmPair A (bU i).val (bU j).val
  let D₁ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => symmPair A (bUP i).val (bUP j).val
  let D₂ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => symmPair A (bVP i).val (bVP j).val
  have hE₁_block : E₁.transpose * A * E₁ = matBlockDiag C D₁ :=
    directSum_colMatrix_gram hA (fun r => (bU r).val) (fun r => (bUP r).val)
      fun a b => (bUP a).property (bU b).val (bU b).property
  have hE₂_block : E₂.transpose * A * E₂ = matBlockDiag C D₂ := by
    have hgram := directSum_colMatrix_gram hA (fun r => f (bU r)) (fun r => (bVP r).val)
      fun a b => (bVP a).property (f (bU b)) ⟨bU b, rfl⟩
    have hCeq : (Matrix.of fun i j => symmPair A (f (bU i)) (f (bU j))) = C := by
      ext i j
      exact hf_iso (bU i) (bU j)
    simpa [E₂, D₂, hCeq] using hgram
  have hE₁'_A : E₁'.transpose * A * E₁' = (matBlockDiag C D₁).submatrix eFin.symm eFin.symm := by
    rw [← hE₁_block]
    ext i j
    simp [E₁', Matrix.mul_apply, Matrix.transpose_apply]
  have hE₂'_A : E₂'.transpose * A * E₂' = (matBlockDiag C D₂).submatrix eFin.symm eFin.symm := by
    rw [← hE₂_block]
    ext i j
    simp [E₂', Matrix.mul_apply, Matrix.transpose_apply]
  have hC_symm : C.IsSymm := Matrix.IsSymm.ext fun _ _ => symmPair_comm hA _ _
  have hD₁_symm : D₁.IsSymm := Matrix.IsSymm.ext fun _ _ => symmPair_comm hA _ _
  have hcong_block : IsMatCongruent (matBlockDiag C D₁) (matBlockDiag C D₂) := by
    let T : Matrix (Fin (m + k)) (Fin (m + k)) K := (E₁'⁻¹ * E₂').submatrix eFin eFin
    have hT_det : IsUnit T.det := by
      dsimp only [T]
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_nonsing_inv]
      exact hE₁'_det.ringInverse.mul hE₂'_det
    refine ⟨T, hT_det, ?_⟩
    have hE₁_eq : E₁ = E₁'.submatrix id eFin := by
      ext i j
      simp [E₁']
    have hE₂_eq : E₂ = E₂'.submatrix id eFin := by
      ext i j
      simp [E₂']
    have hT_mul : E₁ * T = E₂ := by
      rw [hE₁_eq, hE₂_eq]
      dsimp only [T]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : E₁' * (E₁'⁻¹ * E₂') = E₂' := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE₁'_det, Matrix.one_mul]
      rw [hmul]
    rw [← hE₁_block, ← hE₂_block, ← hT_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨S, hS_det, hS_eq⟩ := witt_cancellation h2 hC_symm hD₁_symm hcong_block
  -- Phase 3: assemble the global orthogonal extension `P = E₂' * (1 ⊕ S)⁻¹ * E₁'⁻¹`.
  let Bmat : Matrix (Fin n) (Fin n) K :=
    (matBlockDiag (1 : Matrix (Fin m) (Fin m) K) S).submatrix eFin.symm eFin.symm
  have hB_det : IsUnit Bmat.det := by
    dsimp only [Bmat]
    rw [Matrix.det_submatrix_equiv_self, matBlockDiag_det, Matrix.det_one, one_mul]
    exact hS_det
  let P : Matrix (Fin n) (Fin n) K := E₂' * Bmat⁻¹ * E₁'⁻¹
  have hP_det : IsUnit P.det := by
    dsimp only [P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    exact (hE₂'_det.mul hB_det.ringInverse).mul hE₁'_det.ringInverse
  have hB_conj : Bmat.transpose * (E₁'.transpose * A * E₁') * Bmat =
      E₂'.transpose * A * E₂' := by
    rw [hE₁'_A, hE₂'_A]
    dsimp only [Bmat]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      matBlockDiag_transpose, Matrix.transpose_one, matBlockDiag_mul, matBlockDiag_mul,
      Matrix.one_mul, Matrix.mul_one, hS_eq]
  have hP_orth : P.transpose * A * P = A := by
    have hconj_cancel : ∀ {M X : Matrix (Fin n) (Fin n) K}, IsUnit M.det →
        M⁻¹.transpose * (M.transpose * X * M) * M⁻¹ = X := fun {M X} hM => by
      calc M⁻¹.transpose * (M.transpose * X * M) * M⁻¹
          = (M * M⁻¹).transpose * X * (M * M⁻¹) := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = X := by
            rw [Matrix.mul_nonsing_inv _ hM, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    dsimp only [P]
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc E₁'⁻¹.transpose * (Bmat⁻¹.transpose * E₂'.transpose) * A * (E₂' * Bmat⁻¹ * E₁'⁻¹)
        = E₁'⁻¹.transpose * (Bmat⁻¹.transpose * (E₂'.transpose * A * E₂') * Bmat⁻¹) * E₁'⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = E₁'⁻¹.transpose * (E₁'.transpose * A * E₁') * E₁'⁻¹ := by
          rw [← hB_conj, hconj_cancel hB_det]
      _ = A := hconj_cancel hE₁'_det
  have hP_ext : ∀ x : U, P.mulVec x.val = f x := by
    suffices hbasis : ∀ r : Fin m, P.mulVec (bU r).val = f (bU r) by
      intro x
      have hx : x = ∑ r : Fin m, bU.repr x r • bU r := (bU.sum_repr x).symm
      have hxval : x.val = ∑ r : Fin m, bU.repr x r • (bU r).val := by
        conv_lhs => rw [hx]
        simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [hxval, Matrix.mulVec_sum]
      conv_rhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_smul, map_smul, hbasis r]
    intro r
    let j : Fin n := eFin (finSumFinEquiv (Sum.inl r))
    have hE₁_j : E₁'.mulVec (Pi.single j 1) = (bU r).val := by
      ext i
      simp [E₁', E₁, j, Matrix.mulVec_single]
    have hE₂_j : E₂'.mulVec (Pi.single j 1) = f (bU r) := by
      ext i
      simp [E₂', E₂, j, Matrix.mulVec_single]
    have hB_j : Bmat.mulVec (Pi.single j 1) = Pi.single j 1 := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [Bmat, matBlockDiag, j, Matrix.mulVec_single]
      · have hne : finSumFinEquiv.symm (eFin.symm i) ≠ Sum.inl r := by
          intro h
          apply hij
          apply eFin.symm.injective
          apply finSumFinEquiv.symm.injective
          simpa [j] using h
        cases hs : finSumFinEquiv.symm (eFin.symm i) with
        | inl r' =>
          have hr' : r' ≠ r := fun h => hne (by rw [hs, h])
          rw [Pi.single_eq_of_ne hij]
          simp [Bmat, matBlockDiag, j, Matrix.mulVec_single, hs, hr']
        | inr r' =>
          rw [Pi.single_eq_of_ne hij]
          simp [Bmat, matBlockDiag, j, Matrix.mulVec_single, hs]
    have hBinv_j : Bmat⁻¹.mulVec (Pi.single j 1) = Pi.single j 1 := by
      conv_lhs => rw [← hB_j]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
    have hE₁inv_j : E₁'⁻¹.mulVec (bU r).val = Pi.single j 1 := by
      rw [← hE₁_j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE₁'_det, Matrix.one_mulVec]
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE₁inv_j, hBinv_j,
      hE₂_j]
  exact ⟨P, hP_det, hP_orth, hP_ext⟩

/-- Given a radical vector `v ∈ W ⊓ W⊥` and a complement `W'` of `K ∙ v` in `W`, produces an
isotropic hyperbolic partner `z ∈ (W')⊥` with `symmPair A z v = 1`, `symmQuad A z = 0`, and
`z ∉ W`. -/
private theorem exists_hyperbolic_partner (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (W W' : Submodule K (Fin n → K)) (v : Fin n → K)
    (hW_sup : W = Submodule.span K {v} ⊔ W')
    (hW'dim : Module.finrank K W' + 1 = Module.finrank K W)
    (hvW : v ∈ W ⊓ orthCompl A W) :
    ∃ z : Fin n → K, z ∈ orthCompl A W' ∧ symmPair A z v = 1 ∧ symmQuad A z = 0 ∧ z ∉ W := by
  have hW'W : W' ≤ W := hW_sup ▸ le_sup_right
  have hlt_perp : Module.finrank K (orthCompl A W) < Module.finrank K (orthCompl A W') := by
    have h1 := finrank_orthCompl hA hAdet W
    have h2' := finrank_orthCompl hA hAdet W'
    omega
  have hne_perp : orthCompl A W ≠ orthCompl A W' := fun h => by
    rw [h] at hlt_perp
    omega
  have hle_perp : orthCompl A W ≤ orthCompl A W' := fun x hx y hy => hx y (hW'W hy)
  have hex : ∃ w ∈ orthCompl A W', w ∉ orthCompl A W := by
    by_contra hall
    push Not at hall
    exact hne_perp (le_antisymm hle_perp hall)
  obtain ⟨w, hwW', hwnotW⟩ := hex
  have hwv : symmPair A w v ≠ 0 := by
    intro h0
    apply hwnotW
    intro x hx
    rw [hW_sup] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    rw [symmPair_add_right, symmPair_smul_right, h0, mul_zero, zero_add, hwW' b hb]
  set w₁ : Fin n → K := (symmPair A w v)⁻¹ • w
  have hw₁_W' : w₁ ∈ orthCompl A W' := (orthCompl A W').smul_mem _ hwW'
  have hw₁_v : symmPair A w₁ v = 1 := by
    rw [symmPair_smul_left, inv_mul_cancel₀ hwv]
  set z : Fin n → K := w₁ - ((2 : K)⁻¹ * symmQuad A w₁) • v
  have hvP : ∀ x ∈ W, symmPair A v x = 0 := hvW.right
  have hz_W' : z ∈ orthCompl A W' := by
    intro x hx
    rw [symmPair_sub_left, hw₁_W' x hx, symmPair_smul_left, hvP x (hW'W hx), mul_zero, sub_zero]
  have hz_v : symmPair A z v = 1 := by
    rw [symmPair_sub_left, hw₁_v, symmPair_smul_left, hvP v hvW.left, mul_zero, sub_zero]
  have hz_q : symmQuad A z = 0 := by
    rw [symmQuad_sub hA, symmPair_smul_right, hw₁_v, symmQuad_smul A _ v]
    have hvv : symmQuad A v = 0 := hvP v hvW.left
    rw [hvv]
    field_simp [h2]
    ring
  have hz_not_W : z ∉ W := fun hzW => by
    have h0 : symmPair A z v = 0 := (symmPair_comm hA z v).trans (hvP z hzW)
    rw [hz_v] at h0
    exact one_ne_zero h0
  exact ⟨z, hz_W', hz_v, hz_q, hz_not_W⟩

/-- Splits a subspace `U` at a nonzero vector `r ∈ U` into `U = K ∙ r ⊔ U'` and transports the
codimension-1 decomposition along an injective linear map `f : U →ₗ[K] (Fin n → K)`. -/
private theorem exists_hyperplane_split_under_inj (U : Submodule K (Fin n → K))
    (f : U →ₗ[K] (Fin n → K)) (hf_inj : Function.Injective f)
    {r : Fin n → K} (hr_in : r ∈ U) (hr_ne : r ≠ 0) :
    ∃ U'sub : Submodule K U,
      IsCompl (Submodule.span K ({⟨r, hr_in⟩} : Set U)) U'sub ∧
      U = Submodule.span K {r} ⊔ U'sub.map U.subtype ∧
      Module.finrank K (U'sub.map U.subtype) + 1 = Module.finrank K U ∧
      LinearMap.range f = Submodule.span K {f ⟨r, hr_in⟩} ⊔ U'sub.map f ∧
      Module.finrank K (U'sub.map f) + 1 = Module.finrank K (LinearMap.range f) := by
  let Rsub : Submodule K U := Submodule.span K ({⟨r, hr_in⟩} : Set U)
  obtain ⟨U'sub, hcompl⟩ := Submodule.exists_isCompl Rsub
  let U' : Submodule K (Fin n → K) := U'sub.map U.subtype
  have hU'_le : U' ≤ U := Submodule.map_subtype_le U U'sub
  have hr_not_U' : r ∉ U' := by
    rintro ⟨x, hx, hxr⟩
    have hx_eq : x = ⟨r, hr_in⟩ := Subtype.ext hxr
    have hmem_both : (⟨r, hr_in⟩ : U) ∈ Rsub ⊓ U'sub :=
      ⟨Submodule.subset_span (Set.mem_singleton_self _), hx_eq ▸ hx⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_both
    exact hr_ne (congrArg Subtype.val hmem_both)
  have hU_eq_sup : U = Submodule.span K {r} ⊔ U' := by
    apply le_antisymm
    · intro x hx
      have hmem : (⟨x, hx⟩ : U) ∈ Rsub ⊔ U'sub := by
        rw [hcompl.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      refine Submodule.mem_sup.mpr ⟨c • r, Submodule.smul_mem _ c
        (Submodule.subset_span (Set.mem_singleton_self r)), b.val, ⟨b, hb, rfl⟩, ?_⟩
      exact congrArg Subtype.val hab
    · exact sup_le ((Submodule.span_singleton_le_iff_mem r U).mpr hr_in) hU'_le
  have hU'_dim : Module.finrank K U' + 1 = Module.finrank K U := by
    have hdisj : Disjoint (Submodule.span K {r}) U' := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rw [Submodule.mem_span_singleton] at hx1
      rcases hx1 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hr_mem_U' : r ∈ U' := by
          have h := U'.smul_mem c⁻¹ hx2
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
        exact hr_not_U' hr_mem_U'
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {r}) U'
    rw [← hU_eq_sup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hr_ne] at hdim
    omega
  have hV_sup : LinearMap.range f = Submodule.span K {f ⟨r, hr_in⟩} ⊔ U'sub.map f := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hmem : x ∈ Rsub ⊔ U'sub := by
        rw [hcompl.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      rw [map_add, map_smul]
      exact Submodule.mem_sup.mpr ⟨c • f ⟨r, hr_in⟩,
        Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton_self _)),
        f b, ⟨b, hb, rfl⟩, rfl⟩
    · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨r, hr_in⟩, rfl⟩) ?_
      rintro _ ⟨b, _, rfl⟩
      exact ⟨b, rfl⟩
  have hV'_dim : Module.finrank K (U'sub.map f) + 1 = Module.finrank K (LinearMap.range f) := by
    have hVdim : Module.finrank K (LinearMap.range f) = Module.finrank K U :=
      LinearMap.finrank_range_of_inj hf_inj
    have hU'dim : Module.finrank K U'sub = Module.finrank K U' :=
      (Submodule.equivMapOfInjective U.subtype Subtype.val_injective U'sub).finrank_eq
    have hV'dim : Module.finrank K (U'sub.map f) = Module.finrank K U'sub :=
      (Submodule.equivMapOfInjective f hf_inj U'sub).finrank_eq.symm
    omega
  exact ⟨U'sub, hcompl, hU_eq_sup, hU'_dim, hV_sup, hV'_dim⟩

/-- Inductive step for Witt's isometric extension theorem: given a nonzero radical vector
`r ∈ U ⊓ U⊥`, extends an injective isometry `f : U →ₗ[K] (Fin n → K)` to `Utilde = U ⊔ K ∙ z`
whose radical `Utilde ⊓ Utilde⊥` has strictly smaller dimension. -/
private theorem witt_isometric_extension_step (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)) (hf_inj : Function.Injective f)
    (hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val)
    (hrad_ne : (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≠ ⊥) :
    ∃ (Utilde : Submodule K (Fin n → K)) (hU_le : U ≤ Utilde) (ftilde : Utilde →ₗ[K] (Fin n → K)),
      Function.Injective ftilde ∧
      (∀ x y : Utilde, symmPair A (ftilde x) (ftilde y) = symmPair A x.val y.val) ∧
      (∀ x : U, ftilde ⟨x.val, hU_le x.property⟩ = f x) ∧
      Module.finrank K (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) <
        Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
  -- Phase 1: split `U = K ∙ r ⊔ U'` and transport the splitting to `V = range f`.
  let Rsub : Submodule K U := Submodule.span K ({⟨r, hr_mem.left⟩} : Set U)
  obtain ⟨U'sub, hcompl, hU_eq_sup, hU'_dim, hV_sup, hV'_dim⟩ :=
    exists_hyperplane_split_under_inj U f hf_inj hr_mem.left hr_ne
  let U' : Submodule K (Fin n → K) := U'sub.map U.subtype
  let V : Submodule K (Fin n → K) := LinearMap.range f
  let V' : Submodule K (Fin n → K) := U'sub.map f
  have hfr_rad : f ⟨r, hr_mem.left⟩ ∈ V ⊓ orthCompl A V := by
    refine ⟨⟨⟨r, hr_mem.left⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hf_iso]
    exact hr_mem.right x.val x.property
  -- Phase 2: choose hyperbolic partners `z` for `r` and `z'` for `f r`.
  obtain ⟨z, hz_U', hz_r, hz_q, hz_not_U⟩ :=
    exists_hyperbolic_partner h2 hA hAdet U U' r hU_eq_sup hU'_dim hr_mem
  obtain ⟨z', hz'_V', hz'_r, hz'_q, hz'_not_V⟩ :=
    exists_hyperbolic_partner h2 hA hAdet V V' (f ⟨r, hr_mem.left⟩) hV_sup hV'_dim hfr_rad
  -- Phase 3: extend `f` linearly to `Utilde = U ⊔ K ∙ z` sending `u + c • z ↦ f u + c • z'`.
  let Utilde : Submodule K (Fin n → K) := U ⊔ Submodule.span K {z}
  have huniq : ∀ {u₁ u₂ : Fin n → K} {c₁ c₂ : K}, u₁ ∈ U → u₂ ∈ U →
      u₁ + c₁ • z = u₂ + c₂ • z → u₁ = u₂ ∧ c₁ = c₂ := by
    intro u₁ u₂ c₁ c₂ hu₁ hu₂ heq
    have hc : c₁ = c₂ := by
      by_contra hne
      have hsub : (c₁ - c₂) • z = u₂ - u₁ := by
        rw [sub_smul]
        linear_combination heq
      have hz_mem : z ∈ U := by
        have h := U.smul_mem (c₁ - c₂)⁻¹ (U.sub_mem hu₂ hu₁)
        rwa [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
      exact hz_not_U hz_mem
    subst hc
    exact ⟨add_right_cancel heq, rfl⟩
  have hdecomp : ∀ x : Utilde, ∃! p : U × K, x.val = p.fst.val + p.snd • z := by
    intro x
    rcases Submodule.mem_sup.mp x.property with ⟨u, hu, w, hw, huw⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    refine ⟨(⟨u, hu⟩, c), huw.symm, ?_⟩
    rintro ⟨⟨u', hu'⟩, c'⟩ heq
    have ⟨hu_eq, hc_eq⟩ := huniq hu' hu (heq.symm.trans huw.symm)
    exact Prod.ext (Subtype.ext hu_eq) hc_eq
  choose pVal hpEq using fun x : Utilde => (hdecomp x).exists
  have hp_eq_of : ∀ (x : Utilde) (u : U) (c : K), x.val = u.val + c • z → pVal x = (u, c) := by
    intro x u c h
    have ⟨hu_eq, hc_eq⟩ := huniq (pVal x).fst.property u.property ((hpEq x).symm.trans h)
    exact Prod.ext (Subtype.ext hu_eq) hc_eq
  let ftilde : Utilde →ₗ[K] (Fin n → K) :=
    { toFun := fun x => f (pVal x).fst + (pVal x).snd • z'
      map_add' := fun x y => by
        have hsum : (x + y).val = ((pVal x).fst + (pVal y).fst).val +
            ((pVal x).snd + (pVal y).snd) • z := by
          change x.val + y.val = (pVal x).fst.val + (pVal y).fst.val + _
          rw [hpEq x, hpEq y, add_smul]
          abel
        rw [hp_eq_of (x + y) ((pVal x).fst + (pVal y).fst) ((pVal x).snd + (pVal y).snd) hsum]
        simp only [map_add, add_smul]
        abel
      map_smul' := fun c x => by
        have hsm : (c • x).val = (c • (pVal x).fst).val + (c * (pVal x).snd) • z := by
          change c • x.val = c • (pVal x).fst.val + _
          rw [hpEq x, smul_add, mul_smul]
        rw [hp_eq_of (c • x) (c • (pVal x).fst) (c * (pVal x).snd) hsm]
        simp only [map_smul, mul_smul, RingHom.id_apply, smul_add] }
  have hftilde_U : ∀ x : U, ftilde ⟨x.val, Submodule.mem_sup_left x.property⟩ = f x := by
    intro x
    have hp := hp_eq_of ⟨x.val, Submodule.mem_sup_left x.property⟩ x 0 (by simp)
    change f (pVal _).fst + (pVal _).snd • z' = f x
    rw [hp]
    simp
  have hftilde_inj : Function.Injective ftilde := by
    intro x y hxy
    have hdiff : f ((pVal x).fst - (pVal y).fst) + ((pVal x).snd - (pVal y).snd) • z' = 0 := by
      change f (pVal x).fst + (pVal x).snd • z' = f (pVal y).fst + (pVal y).snd • z' at hxy
      rw [map_sub, sub_smul]
      linear_combination hxy
    have hc : (pVal x).snd = (pVal y).snd := by
      by_contra hne
      have hz'_mem : z' ∈ V := by
        have h1 : ((pVal x).snd - (pVal y).snd) • z' =
            -f ((pVal x).fst - (pVal y).fst) := eq_neg_of_add_eq_zero_right hdiff
        have h2 := V.smul_mem ((pVal x).snd - (pVal y).snd)⁻¹
          (V.neg_mem ⟨(pVal x).fst - (pVal y).fst, rfl⟩)
        rwa [← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h2
      exact hz'_not_V hz'_mem
    rw [hc, sub_self, zero_smul, add_zero, map_sub] at hdiff
    have hu : (pVal x).fst = (pVal y).fst := hf_inj (sub_eq_zero.mp hdiff)
    apply Subtype.ext
    rw [hpEq x, hpEq y, hu, hc]
  -- Phase 4: verify `ftilde` is an isometry and strictly decreases the radical dimension.
  have hz_pair_U : ∀ u : U, symmPair A (f u) z' = symmPair A u.val z := by
    intro u
    have hmem : u ∈ Rsub ⊔ U'sub := by
      rw [hcompl.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    rw [map_add, map_smul, symmPair_add_left, symmPair_smul_left,
      symmPair_comm hA _ z', hz'_r, symmPair_comm hA (f b) z', hz'_V' (f b) ⟨b, hb, rfl⟩]
    change c * 1 + 0 = symmPair A (c • r + b.val) z
    rw [symmPair_add_left, symmPair_smul_left, symmPair_comm hA r z, hz_r,
      symmPair_comm hA b.val z, hz_U' b.val ⟨b, hb, rfl⟩]
  have hftilde_iso : ∀ x y : Utilde,
      symmPair A (ftilde x) (ftilde y) = symmPair A x.val y.val := by
    intro x y
    change symmPair A (f (pVal x).fst + (pVal x).snd • z')
        (f (pVal y).fst + (pVal y).snd • z') = _
    conv_rhs => rw [hpEq x, hpEq y]
    rw [symmPair_add_left, symmPair_add_right, symmPair_add_right, symmPair_add_left,
      symmPair_add_right, symmPair_add_right, symmPair_smul_left, symmPair_smul_right,
      symmPair_smul_left, symmPair_smul_right, symmPair_smul_left, symmPair_smul_right,
      symmPair_smul_left, symmPair_smul_right, hf_iso, hz_pair_U,
      symmPair_comm hA z' (f (pVal y).fst), hz_pair_U,
      symmPair_comm hA z (pVal y).fst.val]
    change symmPair A (pVal x).fst.val (pVal y).fst.val +
        (pVal y).snd * symmPair A (pVal x).fst.val z +
        ((pVal x).snd * symmPair A (pVal y).fst.val z +
          (pVal x).snd * ((pVal y).snd * symmQuad A z')) =
      symmPair A (pVal x).fst.val (pVal y).fst.val +
        (pVal y).snd * symmPair A (pVal x).fst.val z +
        ((pVal x).snd * symmPair A (pVal y).fst.val z +
          (pVal x).snd * ((pVal y).snd * symmQuad A z))
    rw [hz_q, hz'_q]
  have hrad_tilde_lt :
      Module.finrank K (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) <
      Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
    have hsub : (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) <
        (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x ⟨hxUt, hxP⟩
        have hx_pair_r : symmPair A x r = 0 := hxP r (Submodule.mem_sup_left hr_mem.left)
        rcases Submodule.mem_sup.mp hxUt with ⟨u, hu, w, hw, rfl⟩
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        have hc0 : c = 0 := by
          rw [symmPair_add_left, symmPair_smul_left, symmPair_comm hA u r,
            hr_mem.right u hu, zero_add, hz_r, mul_one] at hx_pair_r
          exact hx_pair_r
        subst hc0
        simp only [zero_smul, add_zero] at hxP ⊢
        exact ⟨hu, fun y hy => hxP y (Submodule.mem_sup_left hy)⟩
      · intro heq
        have hr_in : r ∈ (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) :=
          heq ▸ hr_mem
        have h0 : symmPair A r z = 0 :=
          hr_in.right z (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton_self z)))
        rw [symmPair_comm hA r z, hz_r] at h0
        exact one_ne_zero h0
    exact Submodule.finrank_lt_finrank_of_lt hsub
  exact ⟨Utilde, le_sup_left, ftilde, hftilde_inj, hftilde_iso, hftilde_U, hrad_tilde_lt⟩

/-- **E. Witt's (1937) Isometric Extension Theorem**: every injective isometry from an arbitrary
(possibly degenerate or totally isotropic) subspace `U` into `(Fin n → K, A)` extends to an
orthogonal matrix `P` (`Pᵀ A P = A`). -/
theorem witt_isometric_extension (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)) (hf_inj : Function.Injective f)
    (hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val) :
    ∃ P : Matrix (Fin n) (Fin n) K,
      IsUnit P.det ∧ P.transpose * A * P = A ∧ ∀ x : U, P.mulVec x.val = f x := by
  suffices hmain : ∀ s : ℕ, ∀ (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)),
      Function.Injective f →
      (∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val) →
      Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≤ s →
      ∃ P : Matrix (Fin n) (Fin n) K,
        IsUnit P.det ∧ P.transpose * A * P = A ∧ ∀ x : U, P.mulVec x.val = f x by
    exact hmain _ U f hf_inj hf_iso le_rfl
  intro s
  induction s with
  | zero =>
    intro U f hf_inj hf_iso hrad0
    have hrad_bot : U ⊓ orthCompl A U = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hrad0)
    exact witt_isometric_extension_nondegenerate h2 hA hAdet U f hf_inj hf_iso hrad_bot
  | succ s ih =>
    intro U f hf_inj hf_iso hrad_le
    by_cases hle : Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≤ s
    · exact ih U f hf_inj hf_iso hle
    · have hrad_ne : (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) = 0 := by
          rw [hbot, finrank_bot]
        omega
      obtain ⟨Utilde, hU_le, ftilde, hftilde_inj, hftilde_iso, hftilde_U, hrad_lt⟩ :=
        witt_isometric_extension_step h2 hA hAdet U f hf_inj hf_iso hrad_ne
      obtain ⟨P, hPdet, hPorth, hPext⟩ :=
        ih Utilde ftilde hftilde_inj hftilde_iso (by omega)
      refine ⟨P, hPdet, hPorth, fun x => ?_⟩
      have h := hPext ⟨x.val, hU_le x.property⟩
      rwa [hftilde_U x] at h

end WittExtension

end Cslib.LinearAlgebra.WittAndCartanDieudonne
