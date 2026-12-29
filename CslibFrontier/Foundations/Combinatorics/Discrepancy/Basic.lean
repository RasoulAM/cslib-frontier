/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Combinatorial discrepancy of real matrices and finite set systems

This module defines the core discrepancy quantities for finite real matrices `A : Matrix m n ℝ`
and finite set systems `F : m → Finset n`:

* `Cslib.Combinatorics.Discrepancy.colorDiscrepancy A χ`: the `ℓ∞`-discrepancy
  `max_{i ∈ m} |∑ j, A i j * χ j|` of a real coloring `χ : n → ℝ` (equal to `0` when `m` is empty).
* `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy A`: the combinatorial discrepancy
  `min_{x : n → Bool} colorDiscrepancy A (fun j => if x j then 1 else -1)` over all `±1`
  colorings.
* `Cslib.Combinatorics.Discrepancy.hereditaryDiscrepancy A`: the maximum of `matrixDiscrepancy`
  over all column-restricted submatrices `A.submatrix id (Subtype.val : J → n)`.
* `Cslib.Combinatorics.Discrepancy.incidenceMatrix F` and
  `Cslib.Combinatorics.Discrepancy.setSystemDiscrepancy F`: the `{0, 1}` incidence matrix and
  computable natural-number combinatorial discrepancy of a finite set system `F : m → Finset n`.

## Main results

* `Cslib.Combinatorics.Discrepancy.colorDiscrepancy_add_le`,
  `Cslib.Combinatorics.Discrepancy.colorDiscrepancy_submatrix_le`,
  `Cslib.Combinatorics.Discrepancy.sum_sq_mulVec_le_card_mul_sq_colorDiscrepancy`: subadditivity,
  submatrix/reindexing monotonicity, and squared `ℓ₂` row-sum bound for `ℓ∞`-coloring discrepancy.
* `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy_nonneg`,
  `Cslib.Combinatorics.Discrepancy.exists_coloring_eq_matrixDiscrepancy`,
  `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy_le_iff`,
  `Cslib.Combinatorics.Discrepancy.le_matrixDiscrepancy_iff`: basic extremal characterizations.
* `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy_le_hereditaryDiscrepancy`: discrepancy is
  bounded by hereditary discrepancy.
* `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy_le_add_of_compl`: column-partition
  subadditivity `disc(A) ≤ disc(A|_S) + disc(A|_{Sᶜ})`.
* `Cslib.Combinatorics.Discrepancy.matrixDiscrepancy_incidenceMatrix_eq_setSystemDiscrepancy`:
  exact bridge `(setSystemDiscrepancy F : ℝ) = matrixDiscrepancy (incidenceMatrix F)`.
-/

public section

namespace Cslib.Combinatorics.Discrepancy

open Finset

/-! ### 1. Core definitions -/

/-- `ℓ∞`-discrepancy `max_{i ∈ m} |∑ j, A i j * χ j|` of a coloring `χ : n → ℝ` (equals `0` when
`m` is empty). -/
@[expose] noncomputable def colorDiscrepancy {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (χ : n → ℝ) : ℝ :=
  if hm : (Finset.univ : Finset m).Nonempty then
    Finset.univ.sup' hm fun i => |∑ j : n, A i j * χ j|
  else 0

/-- Combinatorial discrepancy `min_{χ ∈ {±1}^n} max_{i ∈ m} |∑ j, A i j * χ j|` of a finite real
matrix `A : Matrix m n ℝ`. -/
@[expose] noncomputable def matrixDiscrepancy {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : n → Bool =>
    colorDiscrepancy A fun j => if x j then 1 else -1

/-- Hereditary discrepancy `max_{J ⊆ n} disc(A|_{m × J})` of a finite real matrix
`A : Matrix m n ℝ`. -/
@[expose] noncomputable def hereditaryDiscrepancy {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun J : Finset n =>
    matrixDiscrepancy (A.submatrix id (Subtype.val : J → n))

/-- `{0, 1}` incidence matrix of a finite set system `F : m → Finset n`. -/
@[expose] def incidenceMatrix {m n : Type*} [DecidableEq n] (F : m → Finset n) : Matrix m n ℝ :=
  Matrix.of fun i j => if j ∈ F i then 1 else 0

/-- Computable combinatorial discrepancy `min_{x : n → Bool} max_{i ∈ m} |∑_{j ∈ F i} ±1|` of a
finite set system `F : m → Finset n`. -/
@[expose] def setSystemDiscrepancy {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : m → Finset n) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : n → Bool =>
    Finset.univ.sup fun i : m => (∑ j ∈ F i, if x j then (1 : ℤ) else -1).natAbs

/-! ### 2. Basic characterizations and subadditivity -/

section BasicProperties

variable {m n : Type*} [Fintype m] [Fintype n]

theorem colorDiscrepancy_nonneg (A : Matrix m n ℝ) (χ : n → ℝ) : 0 ≤ colorDiscrepancy A χ := by
  unfold colorDiscrepancy
  split_ifs with hm
  · obtain ⟨i₀, hi₀⟩ := hm
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun i => |∑ j : n, A i j * χ j|) hi₀)
  · exact le_rfl

theorem abs_sum_mul_le_colorDiscrepancy (A : Matrix m n ℝ) (χ : n → ℝ) (i : m) :
    |∑ j : n, A i j * χ j| ≤ colorDiscrepancy A χ := by
  unfold colorDiscrepancy
  have hm : (Finset.univ : Finset m).Nonempty := ⟨i, mem_univ i⟩
  rw [dite_eq_left hm]
  exact Finset.le_sup' (f := fun i => |∑ j : n, A i j * χ j|) (mem_univ i)

/-- The squared `ℓ₂` norm of the row sums `A *ᵥ χ` is at most
`|m| * (colorDiscrepancy A χ) ^ 2`. -/
theorem sum_sq_mulVec_le_card_mul_sq_colorDiscrepancy (A : Matrix m n ℝ) (χ : n → ℝ) :
    ∑ i : m, (A.mulVec χ i) ^ 2 ≤ (Fintype.card m : ℝ) * colorDiscrepancy A χ ^ 2 := by
  calc ∑ i : m, (A.mulVec χ i) ^ 2
      ≤ ∑ _i : m, colorDiscrepancy A χ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 : |A.mulVec χ i| ≤ colorDiscrepancy A χ :=
          abs_sum_mul_le_colorDiscrepancy A χ i
        have h2 : |A.mulVec χ i| ^ 2 ≤ colorDiscrepancy A χ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
    _ = (Fintype.card m : ℝ) * colorDiscrepancy A χ ^ 2 := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul]

theorem colorDiscrepancy_le_iff (A : Matrix m n ℝ) (χ : n → ℝ) {B : ℝ} :
    colorDiscrepancy A χ ≤ B ↔ 0 ≤ B ∧ ∀ i : m, |∑ j : n, A i j * χ j| ≤ B := by
  constructor
  · intro h
    exact ⟨(colorDiscrepancy_nonneg A χ).trans h,
      fun i => (abs_sum_mul_le_colorDiscrepancy A χ i).trans h⟩
  · rintro ⟨hB, hi⟩
    unfold colorDiscrepancy
    split_ifs with hm
    · exact Finset.sup'_le hm _ fun i _ => hi i
    · exact hB

theorem colorDiscrepancy_add_le (A : Matrix m n ℝ) (χ₁ χ₂ : n → ℝ) :
    colorDiscrepancy A (χ₁ + χ₂) ≤ colorDiscrepancy A χ₁ + colorDiscrepancy A χ₂ := by
  rw [colorDiscrepancy_le_iff]
  refine ⟨add_nonneg (colorDiscrepancy_nonneg A χ₁) (colorDiscrepancy_nonneg A χ₂), fun i => ?_⟩
  have hsum : ∑ j : n, A i j * (χ₁ + χ₂) j =
      (∑ j : n, A i j * χ₁ j) + ∑ j : n, A i j * χ₂ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, mul_add]
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sum_mul_le_colorDiscrepancy A χ₁ i) (abs_sum_mul_le_colorDiscrepancy A χ₂ i))

/-- Reindexing rows by `f : m' → m` and columns by an equivalence `e₂ : n' ≃ n` cannot increase
`colorDiscrepancy`. -/
theorem colorDiscrepancy_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (A : Matrix m n ℝ) (f : m' → m) (e₂ : n' ≃ n) (χ : n → ℝ) :
    colorDiscrepancy (A.submatrix f e₂) (χ ∘ e₂) ≤ colorDiscrepancy A χ := by
  rw [colorDiscrepancy_le_iff]
  refine ⟨colorDiscrepancy_nonneg A χ, fun i' => ?_⟩
  have hrow :
      ∑ j', A.submatrix f e₂ i' j' * (χ ∘ e₂) j' = ∑ j, A (f i') j * χ j := by
    have hcomp : (χ ∘ e₂) ∘ e₂.symm = χ := funext fun j => congrArg χ (e₂.apply_symm_apply j)
    simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, hcomp] using
      congrFun (Matrix.submatrix_mulVec_equiv A (χ ∘ e₂) f e₂) i'
  rw [hrow]
  exact abs_sum_mul_le_colorDiscrepancy A χ (f i')

theorem matrixDiscrepancy_nonneg [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ matrixDiscrepancy A := by
  unfold matrixDiscrepancy
  exact Finset.le_inf' Finset.univ_nonempty _ fun x _ => colorDiscrepancy_nonneg A _

theorem matrixDiscrepancy_le_colorDiscrepancy [DecidableEq n] (A : Matrix m n ℝ) (x : n → Bool) :
    matrixDiscrepancy A ≤ colorDiscrepancy A (fun j => if x j then 1 else -1) :=
  Finset.inf'_le (f := fun x : n → Bool => colorDiscrepancy A fun j => if x j then 1 else -1)
    (mem_univ x)

theorem exists_coloring_eq_matrixDiscrepancy [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ x : n → Bool,
      colorDiscrepancy A (fun j => if x j then 1 else -1) = matrixDiscrepancy A := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : n → Bool => colorDiscrepancy A fun j => if x j then 1 else -1)
  exact ⟨x, hx.symm⟩

theorem le_matrixDiscrepancy_iff [DecidableEq n] (A : Matrix m n ℝ) {B : ℝ} :
    B ≤ matrixDiscrepancy A ↔
      ∀ x : n → Bool, B ≤ colorDiscrepancy A (fun j => if x j then 1 else -1) := by
  unfold matrixDiscrepancy
  simp only [Finset.le_inf'_iff, mem_univ, true_implies]

theorem matrixDiscrepancy_le_iff [DecidableEq n] (A : Matrix m n ℝ) {B : ℝ} :
    matrixDiscrepancy A ≤ B ↔
      ∃ x : n → Bool, 0 ≤ B ∧ ∀ i : m, |∑ j : n, A i j * (if x j then 1 else -1)| ≤ B := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_coloring_eq_matrixDiscrepancy A
    exact ⟨x, (matrixDiscrepancy_nonneg A).trans h,
      ((colorDiscrepancy_le_iff A _).1 (hx.le.trans h)).2⟩
  · rintro ⟨x, hB, hi⟩
    exact (matrixDiscrepancy_le_colorDiscrepancy A x).trans
      ((colorDiscrepancy_le_iff A _).2 ⟨hB, hi⟩)

private theorem matrixDiscrepancy_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) (f : m' → m) (e₂ : n' ≃ n) :
    matrixDiscrepancy (A.submatrix f e₂) ≤ matrixDiscrepancy A := by
  obtain ⟨x, hx⟩ := exists_coloring_eq_matrixDiscrepancy A
  calc matrixDiscrepancy (A.submatrix f e₂)
      ≤ colorDiscrepancy (A.submatrix f e₂) ((fun j => if x j then 1 else -1) ∘ e₂) :=
        matrixDiscrepancy_le_colorDiscrepancy _ (x ∘ e₂)
    _ ≤ colorDiscrepancy A (fun j => if x j then 1 else -1) :=
        colorDiscrepancy_submatrix_le A f e₂ _
    _ = matrixDiscrepancy A := hx

/-- Reindexing rows and columns by equivalences preserves `matrixDiscrepancy`. -/
theorem matrixDiscrepancy_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    matrixDiscrepancy (A.submatrix e₁ e₂) = matrixDiscrepancy A := by
  refine le_antisymm (matrixDiscrepancy_submatrix_le A e₁ e₂) ?_
  have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  simpa only [hback] using matrixDiscrepancy_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

theorem matrixDiscrepancy_submatrix_le_hereditaryDiscrepancy [DecidableEq n]
    (A : Matrix m n ℝ) (J : Finset n) :
    matrixDiscrepancy (A.submatrix id (Subtype.val : J → n)) ≤ hereditaryDiscrepancy A :=
  Finset.le_sup' (f := fun J : Finset n => matrixDiscrepancy (A.submatrix id (Subtype.val : J → n)))
    (mem_univ J)

theorem matrixDiscrepancy_le_hereditaryDiscrepancy [DecidableEq n] (A : Matrix m n ℝ) :
    matrixDiscrepancy A ≤ hereditaryDiscrepancy A := by
  rw [← matrixDiscrepancy_submatrix_equiv A (Equiv.refl m)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)]
  exact matrixDiscrepancy_submatrix_le_hereditaryDiscrepancy A Finset.univ

theorem hereditaryDiscrepancy_nonneg [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ hereditaryDiscrepancy A :=
  (matrixDiscrepancy_nonneg A).trans (matrixDiscrepancy_le_hereditaryDiscrepancy A)

/-- Column-partition subadditivity: `disc(A) ≤ disc(A|_S) + disc(A|_{Sᶜ})`. -/
theorem matrixDiscrepancy_le_add_of_compl [DecidableEq n] (A : Matrix m n ℝ) (S : Finset n) :
    matrixDiscrepancy A ≤
      matrixDiscrepancy (A.submatrix id (Subtype.val : S → n)) +
        matrixDiscrepancy (A.submatrix id (Subtype.val : (Sᶜ : Finset n) → n)) := by
  obtain ⟨xS, hxS⟩ :=
    exists_coloring_eq_matrixDiscrepancy (A.submatrix id (Subtype.val : S → n))
  obtain ⟨xC, hxC⟩ :=
    exists_coloring_eq_matrixDiscrepancy (A.submatrix id (Subtype.val : (Sᶜ : Finset n) → n))
  let x : n → Bool := fun j =>
    if hj : j ∈ S then xS ⟨j, hj⟩ else xC ⟨j, mem_compl.2 hj⟩
  rw [matrixDiscrepancy_le_iff]
  refine ⟨x, add_nonneg (matrixDiscrepancy_nonneg _) (matrixDiscrepancy_nonneg _), fun i => ?_⟩
  have hsplit : ∑ j : n, A i j * (if x j then (1 : ℝ) else -1) =
      (∑ j : S, A.submatrix id (Subtype.val : S → n) i j * (if xS j then (1 : ℝ) else -1)) +
      (∑ j : (Sᶜ : Finset n), A.submatrix id (Subtype.val : (Sᶜ : Finset n) → n) i j *
        (if xC j then (1 : ℝ) else -1)) := by
    rw [← Finset.sum_add_sum_compl S (fun j => A i j * (if x j then (1 : ℝ) else -1))]
    congr 1
    · rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [x, j.property, ↓reduceDIte, Matrix.submatrix_apply, id_eq]
    · rw [← Finset.sum_attach Sᶜ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : j.val ∉ S := mem_compl.1 j.property
      simp only [x, hnot, ↓reduceDIte, Matrix.submatrix_apply, id_eq]
  rw [hsplit]
  calc _ ≤ |∑ j : S, A.submatrix id (Subtype.val : S → n) i j * (if xS j then (1 : ℝ) else -1)| +
          |∑ j : (Sᶜ : Finset n), A.submatrix id (Subtype.val : (Sᶜ : Finset n) → n) i j *
            (if xC j then (1 : ℝ) else -1)| := abs_add_le _ _
    _ ≤ colorDiscrepancy (A.submatrix id (Subtype.val : S → n))
          (fun j => if xS j then 1 else -1) +
        colorDiscrepancy (A.submatrix id (Subtype.val : (Sᶜ : Finset n) → n))
          (fun j => if xC j then 1 else -1) :=
        add_le_add (abs_sum_mul_le_colorDiscrepancy _ _ i) (abs_sum_mul_le_colorDiscrepancy _ _ i)
    _ = _ := by rw [hxS, hxC]

theorem matrixDiscrepancy_of_isEmpty_left [DecidableEq n] [IsEmpty m] (A : Matrix m n ℝ) :
    matrixDiscrepancy A = 0 := by
  apply le_antisymm
  · rw [matrixDiscrepancy_le_iff]
    exact ⟨fun _ => false, le_rfl, fun i => IsEmpty.elim ‹IsEmpty m› i⟩
  · exact matrixDiscrepancy_nonneg A

theorem matrixDiscrepancy_of_isEmpty_right [DecidableEq n] [IsEmpty n] (A : Matrix m n ℝ) :
    matrixDiscrepancy A = 0 := by
  apply le_antisymm
  · rw [matrixDiscrepancy_le_iff]
    refine ⟨fun _ => false, le_rfl, fun i => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, le_refl]
  · exact matrixDiscrepancy_nonneg A

/-- Exact bridge between `setSystemDiscrepancy F` and `matrixDiscrepancy (incidenceMatrix F)`. -/
theorem matrixDiscrepancy_incidenceMatrix_eq_setSystemDiscrepancy [DecidableEq n]
    (F : m → Finset n) :
    matrixDiscrepancy (incidenceMatrix F) = (setSystemDiscrepancy F : ℝ) := by
  have hrow (x : n → Bool) (i : m) :
      |∑ j : n, incidenceMatrix F i j * (if x j then (1 : ℝ) else -1)| =
        ((∑ j ∈ F i, if x j then (1 : ℤ) else -1).natAbs : ℝ) := by
    have hsum : ∑ j : n, incidenceMatrix F i j * (if x j then (1 : ℝ) else -1) =
        ((∑ j ∈ F i, if x j then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      simp only [incidenceMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        ← Finset.sum_filter, Int.cast_sum]
      have hfil : (Finset.univ.filter fun j : n => j ∈ F i) = F i := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
      rw [hfil]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases x j <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg]
    rw [hsum, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcol (x : n → Bool) :
      colorDiscrepancy (incidenceMatrix F) (fun j => if x j then 1 else -1) =
        ((Finset.univ.sup fun i : m => (∑ j ∈ F i, if x j then (1 : ℤ) else -1).natAbs : ℕ) :
          ℝ) := by
    apply le_antisymm
    · rw [colorDiscrepancy_le_iff]
      refine ⟨Nat.cast_nonneg _, fun i => ?_⟩
      rw [hrow x i]
      exact Nat.cast_le.2
        (Finset.le_sup (f := fun i : m => (∑ j ∈ F i, if x j then (1 : ℤ) else -1).natAbs)
          (mem_univ i))
    · have hnat : (Finset.univ.sup fun i : m =>
          (∑ j ∈ F i, if x j then (1 : ℤ) else -1).natAbs) ≤
          Nat.floor (colorDiscrepancy (incidenceMatrix F) (fun j => if x j then 1 else -1)) := by
        refine Finset.sup_le fun i _ => Nat.le_floor ?_
        rw [← hrow x i]
        exact abs_sum_mul_le_colorDiscrepancy (incidenceMatrix F) _ i
      exact (Nat.cast_le.2 hnat).trans (Nat.floor_le (colorDiscrepancy_nonneg _ _))
  unfold matrixDiscrepancy setSystemDiscrepancy
  simp_rw [hcol]
  have hmono : ∀ (s : Finset (n → Bool)) (hs : s.Nonempty) (g : (n → Bool) → ℕ),
      (s.inf' hs fun x => (g x : ℝ)) = ((s.inf' hs g : ℕ) : ℝ) := fun s hs g => by
    apply le_antisymm
    · obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_inf' hs g
      rw [hxeq]
      exact Finset.inf'_le (f := fun x => (g x : ℝ)) hx
    · refine Finset.le_inf' hs _ fun x hx => Nat.cast_le.2 (Finset.inf'_le (f := g) hx)
  exact hmono _ _ _

end BasicProperties

end Cslib.Combinatorics.Discrepancy
