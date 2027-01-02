/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeadingMinor
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness

/-!
# Packed outer product LU

[GolubVanLoan2013], §3.2, Theorem 3.2.1 and Algorithm 3.2.1, pp. 114 and 116.
Store the strict lower part of the unit lower factor below the diagonal of the
upper factor. A zero last pivot requires no division and is accepted.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix

variable {F : Type*} {n : ℕ}

/-- Extract the unit lower factor, supplying its implicit diagonal. -/
@[expose] def packedLower [Zero F] [One F] (P : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then P i j else if i = j then 1 else 0

/-- Extract the upper factor, including its diagonal. -/
@[expose] def packedUpper [Zero F] (P : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then 0 else P i j

variable [Field F]

private def trailing (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

private def pack (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (P : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (A i.succ 0 / A 0 0) (P i)))

variable [DecidableEq F]

/-- Eliminate a column by dividing its tail by the pivot, then subtract the
outer product from the trailing block and recurse. Reject only zero pivots
with a nonempty column tail. -/
def packedLU : {m : ℕ} → Matrix (Fin m) (Fin m) F → Option (Matrix (Fin m) (Fin m) F)
  | 0, A => some A
  | m + 1, A =>
    if m ≠ 0 ∧ A 0 0 = 0 then none
    else (packedLU (trailing A)).map (pack A)

theorem packedLU_zero (A : Matrix (Fin 0) (Fin 0) F) : packedLU A = some A := by
  rw [packedLU]

/-- Packed elimination keeps the first row and writes the multipliers below the pivot. -/
theorem packedLU_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    packedLU A = if n ≠ 0 ∧ A 0 0 = 0 then none else
      (packedLU (Matrix.of fun i j : Fin n =>
        A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ)).map
          (fun P => Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (A i.succ 0 / A 0 0) (P i)))) := by
  rw [packedLU]
  rfl

omit [DecidableEq F] in
private theorem pack_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (P : Matrix (Fin n) (Fin n) F) (hp : n ≠ 0 → A 0 0 ≠ 0)
    (h : packedLower P * packedUpper P = trailing A) :
    packedLower (pack A P) * packedUpper (pack A P) = A := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => simp [packedLower, packedUpper, pack,
      show ∀ i : Fin n, 0 ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [packedLower, packedUpper, pack, div_mul_cancel₀ _ (hp (Fin.pos i).ne')]
    | succ j =>
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i j) h
      simp only [Matrix.mul_apply, trailing, of_apply] at hij
      simp only [packedLower, packedUpper, pack, of_apply, Fin.cons_succ, Fin.cons_zero,
        Fin.succ_lt_succ_iff, Fin.succ_inj, Fin.succ_pos, ite_true, Fin.not_lt_zero,
        ite_false] at hij ⊢
      rw [hij, add_sub_cancel]

omit [DecidableEq F] in
private theorem proper_step (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    (∀ k : Fin (n + 1), k.val + 1 < n + 1 → sylvesterLeadingMinor A k ≠ 0) ↔
      (n ≠ 0 → A 0 0 ≠ 0) ∧
      ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor (trailing A) k ≠ 0 := by
  have hzero := sylvesterLeadingMinor_zero A
  have hstep (k : Fin n) (hp : A 0 0 ≠ 0) :
      sylvesterLeadingMinor A k.succ = A 0 0 * sylvesterLeadingMinor (trailing A) k := by
    simpa only [trailing, div_eq_mul_inv] using sylvesterLeadingMinor_succ A k hp
  constructor
  · intro h
    have hp : n ≠ 0 → A 0 0 ≠ 0 := fun hn => hzero ▸ h 0 (by simp; omega)
    refine ⟨hp, fun k hk => ?_⟩
    have he := h k.succ (Nat.succ_lt_succ hk)
    rw [hstep k (hp (Fin.pos k).ne')] at he
    exact right_ne_zero_of_mul he
  · rintro ⟨hp, ht⟩ k
    cases k using Fin.cases with
    | zero =>
      rw [hzero]
      intro h
      exact hp (by simp at h; omega)
    | succ k =>
      intro h
      have he := hp (Fin.pos k).ne'
      rw [hstep k he]
      exact mul_ne_zero he (ht k (Nat.lt_of_succ_lt_succ h))

/-- Exactly the proper leading minors control success. A failed test signals
breakdown of this unpivoted algorithm, not necessarily singularity of the input. -/
theorem packedLU_isSome_iff (A : Matrix (Fin n) (Fin n) F) :
    (packedLU A).isSome ↔
      ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0 := by
  induction n with
  | zero => simp [packedLU]
  | succ n ih =>
    rw [proper_step, packedLU]
    by_cases h : n ≠ 0 ∧ A 0 0 = 0
    · simp [h]
    · simp only [h, ite_false, Option.isSome_map, ih]
      exact (and_iff_right (fun hn he => h ⟨hn, he⟩)).symm

/-- The successful packed output contains a unit lower factor and an upper
factor whose product reconstructs the input, even when its last pivot is zero. -/
theorem packedLU_spec (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P) :
    (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      (packedUpper P).IsUpperTriangular ∧ packedLower P * packedUpper P = A := by
  refine ⟨?_, fun i => by simp [packedLower], ?_, ?_⟩
  · intro i j hij
    have ht : i < j := hij
    simp [packedLower, ht.not_gt, ht.ne]
  · intro i j hij
    have ht : j < i := hij
    simp [packedUpper, ht]
  · induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      rw [packedLU] at h
      split at h
      · contradiction
      · rename_i hp
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact pack_mul A Q (fun hn he => hp ⟨hn, he⟩) (ih _ _ hQ)

/-- All pivots used as divisors are nonzero, even when the final pivot vanishes. -/
theorem packedLU_pivot_ne_zero (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P)
    (k : Fin n) (hk : k.val + 1 < n) : P k k ≠ 0 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [packedLU] at h
    split at h
    · contradiction
    · rename_i hp
      obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k using Fin.cases with
      | zero => simpa [pack] using (show A 0 0 ≠ 0 from fun he => hp ⟨by omega, he⟩)
      | succ k => simpa [pack] using ih _ _ hQ k (by simp only [Fin.val_succ] at hk; omega)

/-- Theorem 3.2.1 for the actual output of Algorithm 3.2.1. The last pivot may
vanish. The determinant formula still holds, as does uniqueness
among all unit lower and upper factorizations. -/
theorem packedLU_factorization (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, packedLU A = some P ∧
      (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      (packedUpper P).IsUpperTriangular ∧ packedLower P * packedUpper P = A ∧
      A.det = ∏ i, packedUpper P i i ∧
      (∀ L U : Matrix (Fin n) (Fin n) F,
        L.IsLowerTriangular → (∀ i, L i i = 1) → U.IsUpperTriangular → L * U = A →
        L = packedLower P ∧ U = packedUpper P) := by
  obtain ⟨P, hp⟩ := Option.isSome_iff_exists.mp ((packedLU_isSome_iff A).mpr h)
  obtain ⟨hl, hd, hu, he⟩ := packedLU_spec A P hp
  refine ⟨P, hp, hl, hd, hu, he, ?_, ?_⟩
  · rw [← he, det_mul_of_unitLower_upper hl hd hu]
  · intro L U hL hD hU hLU
    have hpiv (j : Fin n) (hj : j.val + 1 < n) : packedUpper P j j ≠ 0 := by
      simpa [packedUpper] using packedLU_pivot_ne_zero A P hp j hj
    obtain ⟨rfl, rfl⟩ := lu_unique hl hd hu hL hD hU (he.trans hLU.symm) hpiv
    exact ⟨rfl, rfl⟩

private example : (packedLU !![(1 : ℚ), 2; 3, 6]).isSome := by decide +kernel

private example : (packedLU !![(0 : ℚ), 1; 1, 0]).isNone := by decide +kernel

private example : (packedLU (0 : Matrix (Fin 0) (Fin 0) ℚ)).isSome := by decide

end Cslib.LinearAlgebra
