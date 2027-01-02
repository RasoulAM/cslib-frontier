/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# Solving rectangular systems by substitution over a field

These recursive functions specify the mathematics. For execution use the tableau RAM
programs, which store intermediate entries instead of recomputing them per coordinate.

Eliminate the first variable using a row where its coefficient is nonzero. When that
column is zero the supplied free value is used. The recursive system retains the zeroed
row. A final check detects inconsistency. This gives the solution set in Exercise 2.7
of [GuruswamiRudraSudan2025]. See Algorithms.WordRAM.FieldElimination for running times.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}

private def tailRows (A : Matrix (Fin m) (Fin (n + 1)) F) : Matrix (Fin m) (Fin n) F :=
  A.submatrix id Fin.succ

private def pivotRow (A : Matrix (Fin m) (Fin (n + 1)) F) :=
  (List.finRange m).find? fun i => decide (A i 0 ≠ 0)

/-- Back-substitute pivot variables, assigning the supplied values to free variables.
On inconsistent systems the result is an unchecked candidate. -/
noncomputable def eliminationCandidate : {n : ℕ} → Matrix (Fin m) (Fin n) F → (Fin m → F) →
    (Fin n → F) → (Fin n → F)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, A, b, free =>
    let B := tailRows A
    match pivotRow A with
    | none => Fin.cons (free 0) (eliminationCandidate B b (Fin.tail free))
    | some p =>
      let c := (A p 0)⁻¹ • B p
      let d := (A p 0)⁻¹ * b p
      let x := eliminationCandidate (Matrix.of fun i => B i - A i 0 • c)
        (fun i => b i - A i 0 * d) (Fin.tail free)
      Fin.cons (d - c ⬝ᵥ x) x

omit [DecidableEq F] in
private theorem row_cons (A : Matrix (Fin m) (Fin (n + 1)) F) (x : Fin n → F) (a : F)
    (i : Fin m) : (A *ᵥ Fin.cons a x) i = A i 0 * a + tailRows A i ⬝ᵥ x := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, tailRows]

omit [DecidableEq F] in
private theorem reduced_iff (A : Matrix (Fin m) (Fin (n + 1)) F) (b : Fin m → F)
    (c x : Fin n → F) (d : F) :
    (Matrix.of fun i => tailRows A i - A i 0 • c) *ᵥ x = (fun i => b i - A i 0 * d) ↔
      A *ᵥ Fin.cons (d - c ⬝ᵥ x) x = b := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (tailRows A i - A i 0 • c) ⬝ᵥ x = _ ↔ _
  rw [row_cons, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

/-- Every consistent system yields a solution for every free assignment. Supplying
a solution itself as the free assignment recovers it exactly. -/
theorem eliminationCandidate_spec (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (free x : Fin n → F) (hx : A *ᵥ x = b) :
    A *ᵥ eliminationCandidate A b free = b ∧ eliminationCandidate A b x = x := by
  induction n generalizing b with
  | zero =>
    have he : ∀ z, eliminationCandidate A b z = x := fun _ => Subsingleton.elim _ _
    simp [he, hx]
  | succ n ih =>
    let B := tailRows A
    have he (i : Fin m) : A i 0 * x 0 + B i ⬝ᵥ Fin.tail x = b i := by
      rw [← show (A *ᵥ Fin.cons (x 0) (Fin.tail x)) i = _ from row_cons A _ _ i,
        Fin.cons_self_tail, hx]
    rw [eliminationCandidate, eliminationCandidate]
    dsimp only
    cases hp : pivotRow A with
    | none =>
      have hz (i : Fin m) : A i 0 = 0 := by
        simpa using List.find?_eq_none.mp hp i (List.mem_finRange i)
      have ht : B *ᵥ Fin.tail x = b := funext fun i => by simpa [hz, mulVec] using he i
      obtain ⟨hs, hr⟩ := ih B b (Fin.tail free) (Fin.tail x) ht
      constructor
      · funext i
        rw [row_cons, hz, zero_mul, zero_add]
        exact congrFun hs i
      · change Fin.cons (x 0) (eliminationCandidate B b (Fin.tail x)) = x
        rw [hr, Fin.cons_self_tail]
    | some p =>
      have hn : A p 0 ≠ 0 := by simpa using List.find?_some hp
      let c := (A p 0)⁻¹ • B p
      let d := (A p 0)⁻¹ * b p
      have h0 : d - c ⬝ᵥ Fin.tail x = x 0 := by
        dsimp only [d, c]
        rw [smul_dotProduct, smul_eq_mul, ← mul_sub, ← he p, add_sub_cancel_right,
          inv_mul_cancel_left₀ hn]
      have ht := (reduced_iff A b c (Fin.tail x) d).mpr (by rw [h0, Fin.cons_self_tail, hx])
      obtain ⟨hs, hr⟩ := ih _ _ (Fin.tail free) (Fin.tail x) ht
      constructor
      · exact (reduced_iff A b c _ d).mp hs
      · dsimp only
        rw [hr, h0, Fin.cons_self_tail]

/-- Solve, returning failure exactly for inconsistent systems. -/
noncomputable def solveField (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Option (Fin n → F) :=
  let x := eliminationCandidate A b 0
  if A *ᵥ x = b then some x else none

theorem solveField_eq_none_iff (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    solveField A b = none ↔ ∀ x, A *ᵥ x ≠ b := by
  simp only [solveField]
  split
  · rename_i h
    exact iff_of_false (by simp) (fun hn => hn _ h)
  · rename_i h
    exact iff_of_true rfl (fun x hx => h (eliminationCandidate_spec A b 0 x hx).1)

theorem solveField_sound {A : Matrix (Fin m) (Fin n) F} {b : Fin m → F} {x : Fin n → F}
    (h : solveField A b = some x) : A *ᵥ x = b := by
  simp only [solveField] at h
  split at h
  · rwa [← Option.some.inj h]
  · contradiction

/-- An injective system recovers its input. -/
theorem solveField_mulVec {A : Matrix (Fin m) (Fin n) F} (ha : Function.Injective A.mulVec)
    (x : Fin n → F) : solveField A (A *ᵥ x) = some x := by
  have he := ha (eliminationCandidate_spec A (A *ᵥ x) 0 x rfl).1
  simp [solveField, he]

private theorem free_independent (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (he : eliminationCandidate A b 0 = eliminationCandidate A b 1) (x : Fin n → F) :
    eliminationCandidate A b x = eliminationCandidate A b 0 := by
  induction n generalizing b with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [eliminationCandidate] at he ⊢
    cases h : pivotRow A with
    | none =>
      rw [h] at he
      simpa using congrFun he 0
    | some p =>
      rw [h] at he
      dsimp only at he ⊢
      have ht := congrArg Fin.tail he
      simp only [Fin.tail_cons] at ht
      rw [ih _ _ ht (Fin.tail x)]
      rfl

/-- Two free assignments suffice to detect a free column. Thus the unique-solution
variant reports failure on a singular square system even if it is consistent. -/
noncomputable def solveUniqueField (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    Option (Fin n → F) :=
  if eliminationCandidate A b 0 = eliminationCandidate A b 1 then solveField A b else none

theorem solveUniqueField_eq_some_iff (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (x : Fin n → F) :
    solveUniqueField A b = some x ↔ A *ᵥ x = b ∧ ∀ y, A *ᵥ y = b → y = x := by
  unfold solveUniqueField
  constructor
  · split
    · rename_i he
      intro hs
      refine ⟨solveField_sound hs, fun y hy => ?_⟩
      rw [← (eliminationCandidate_spec A b 0 y hy).2, free_independent A b he y]
      simp only [solveField] at hs
      split at hs
      · exact Option.some.inj hs
      · contradiction
    · simp
  · rintro ⟨hx, hu⟩
    have he (z) := hu _ (eliminationCandidate_spec A b z x hx).1
    simp [solveField, he, hx]

/-- Back substitution in an upper triangular matrix. -/
noncomputable def backSubstitute : {n : ℕ} → Matrix (Fin n) (Fin n) F → (Fin n → F) → Fin n → F
  | 0, _, _ => Fin.elim0
  | _ + 1, A, b =>
    let x := backSubstitute (A.submatrix Fin.succ Fin.succ) (Fin.tail b)
    Fin.cons ((A 0 0)⁻¹ * (b 0 - tailRows A 0 ⬝ᵥ x)) x

omit [DecidableEq F] in
theorem mulVec_backSubstitute (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (ht : A.BlockTriangular id) (hd : ∀ i, A i i ≠ 0) : A *ᵥ backSubstitute A b = b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have he := ih (A.submatrix Fin.succ Fin.succ) (Fin.tail b)
      (fun _ _ h => ht (Fin.succ_lt_succ_iff.mpr h)) (fun i => hd i.succ)
    rw [backSubstitute]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [row_cons, mul_inv_cancel_left₀ (hd 0), sub_add_cancel]
    · rw [row_cons, ht (show id 0 < id j.succ from j.succ_pos), zero_mul, zero_add]
      exact congrFun he j

/-- For a square matrix the unique solver fails precisely on rank deficiency. -/
theorem solveUniqueField_square_iff (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    (∃ x, solveUniqueField A b = some x) ↔ A.rank = n := by
  rw [show A.rank = n ↔ A.rank = Fintype.card (Fin n) by rw [Fintype.card_fin]]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, hu⟩ := (solveUniqueField_eq_some_iff A b x).mp hx
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
    apply (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mp
    intro y z he
    have ht := hu (x + (y - z)) (by
      rw [mulVec_add, mulVec_sub, show A *ᵥ y = A *ᵥ z from he, sub_self, add_zero, h])
    exact sub_eq_zero.mp (add_eq_left.mp ht)
  · intro h
    have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h
    have hi := (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr hs
    obtain ⟨x, hx⟩ := hs b
    exact ⟨x, (solveUniqueField_eq_some_iff A b x).mpr
      ⟨hx, fun _ hy => hi (hy.trans hx.symm)⟩⟩

/-- Row operation in Exercise 2.7(3a) after permuting the pivot column to the
front. Rows with a zero leading coefficient already have the required form. -/
def clearFirst (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (A 0) fun i : Fin n =>
    if A i.succ 0 = 0 then A i.succ else (A 0 0 / A i.succ 0) • A i.succ - A 0)

theorem clearFirst_succ_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i : Fin n) :
    clearFirst A i.succ 0 = 0 := by
  simp only [clearFirst, of_apply, Fin.cons_succ]
  split
  · assumption
  next h => simp [div_mul_cancel₀ _ h]

private theorem clearFirst_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (x : Fin (n + 1) → F) (i : Fin n) :
    (clearFirst A *ᵥ x) i.succ =
      if A i.succ 0 = 0 then (A *ᵥ x) i.succ
      else (A 0 0 / A i.succ 0) * (A *ᵥ x) i.succ - (A *ᵥ x) 0 := by
  simp only [clearFirst, mulVec, of_apply, Fin.cons_succ]
  split
  · rfl
  · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The trailing square at the next recursive call has full rank exactly when
the original matrix does, for any nonzero leading pivot. -/
theorem clearFirst_rank_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : A 0 0 ≠ 0) :
    ((clearFirst A).submatrix Fin.succ Fin.succ).rank = n ↔ A.rank = n + 1 := by
  let B := (clearFirst A).submatrix Fin.succ Fin.succ
  have htail (x : Fin (n + 1) → F) (i : Fin n) :
      (B *ᵥ Fin.tail x) i = (clearFirst A *ᵥ x) i.succ := by
    conv => rhs; rw [← Fin.cons_self_tail x, row_cons, clearFirst_succ_zero, zero_mul, zero_add]
    rfl
  have hr {k : ℕ} (M : Matrix (Fin k) (Fin k) F) :
      M.rank = k ↔ Function.Surjective M.mulVec := by
    rw [mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  rw [hr, hr]
  constructor
  · intro hs b
    let c := fun i : Fin n => if A i.succ 0 = 0 then b i.succ
      else A 0 0 / A i.succ 0 * b i.succ - b 0
    obtain ⟨y, hy⟩ := hs c
    let x : Fin (n + 1) → F := Fin.cons ((A 0 0)⁻¹ * (b 0 - tailRows A 0 ⬝ᵥ y)) y
    have hx : (A *ᵥ x) 0 = b 0 := by
      dsimp only [x]
      rw [row_cons, mul_inv_cancel_left₀ hp, sub_add_cancel]
    refine ⟨x, funext fun i => Fin.cases hx (fun j => ?_) i⟩
    have he := htail x j
    rw [clearFirst_mulVec, hx, show Fin.tail x = y by simp [x], show B *ᵥ y = c from hy] at he
    dsimp only [c] at he
    split at he
    · exact he.symm
    next h => exact mul_left_cancel₀ (div_ne_zero hp h) (sub_left_inj.mp he.symm)
  · intro hs c
    let b : Fin (n + 1) → F := Fin.cons (0 : F) fun i : Fin n =>
      if A i.succ 0 = 0 then c i else (A 0 0 / A i.succ 0)⁻¹ * c i
    obtain ⟨x, hx⟩ := hs b
    refine ⟨Fin.tail x, funext fun i => ?_⟩
    change (B *ᵥ Fin.tail x) i = _
    rw [htail, clearFirst_mulVec, hx]
    by_cases h : A i.succ 0 = 0
    · simp [b, h]
    · simp only [b, h, ite_false, Fin.cons_succ, Fin.cons_zero, sub_zero,
        mul_inv_cancel_left₀ (div_ne_zero hp h)]

/-- The output of elimination by column swaps and lower row operations. -/
structure TriangularForm (F : Type*) (n : ℕ) where
  /-- Original column at each new position. -/
  columns : Equiv.Perm (Fin n)
  /-- Coefficients in the new order. -/
  upper : Matrix (Fin n) (Fin n) F
  /-- The same row operations applied to a right side. -/
  rhs : (Fin n → F) → Fin n → F

private def lowerRhs (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (b : Fin (n + 1) → F) (i : Fin n) :=
  if A i.succ 0 = 0 then b i.succ else A 0 0 / A i.succ 0 * b i.succ - b 0

private def extendForm (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Equiv.Perm (Fin (n + 1))) (t : TriangularForm F n) : TriangularForm F (n + 1) :=
  { columns := ((finSuccEquiv n).trans
      ((Equiv.optionCongr t.columns).trans (finSuccEquiv n).symm)).trans p
    upper := Matrix.of (Fin.cons
      (Fin.cons (A 0 0) (fun j : Fin n => A 0 (t.columns j).succ) : Fin (n + 1) → F)
      fun i : Fin n => Fin.cons 0 (t.upper i))
    rhs := fun b => Fin.cons (b 0) (t.rhs (lowerRhs A b)) }

/-- Scan for a pivot in the first row, swap its column to the front and
clear the first column. Recursion permutes the remaining columns, including
the top row. A zero first row signals failure. -/
noncomputable def triangulate : {n : ℕ} → Matrix (Fin n) (Fin n) F → Option (TriangularForm F n)
  | 0, A => some ⟨Equiv.refl _, A, id⟩
  | _ + 1, A =>
    match pivotRow Aᵀ with
    | none => none
    | some j => do
      let p := Equiv.swap 0 j
      let B := A.submatrix (Equiv.refl _) p
      let t ← triangulate ((clearFirst B).submatrix Fin.succ Fin.succ)
      return extendForm B p t

/-- The corrected algorithm in Exercise 2.7(3) succeeds precisely on full-rank
matrices, yielding a triangular system with no zero on the diagonal. -/
theorem triangulate_spec (A : Matrix (Fin n) (Fin n) F) :
    (triangulate A).isSome = true ↔ A.rank = n ∧
      ∀ t ∈ triangulate A, t.upper.BlockTriangular id ∧ ∀ i, t.upper i i ≠ 0 := by
  induction n with
  | zero =>
    have hr := A.rank_le_card_width
    simp only [Fintype.card_fin] at hr
    simp [triangulate, Nat.eq_zero_of_le_zero hr, Matrix.BlockTriangular]
  | succ n ih =>
    rw [triangulate]
    cases hj : pivotRow Aᵀ with
    | none =>
      have hn : A.rank ≠ n + 1 := by
        intro h
        have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
          (show A.rank = Fintype.card (Fin (n + 1)) by simpa)
        obtain ⟨x, hx⟩ := hs 1
        have hz (i : Fin (n + 1)) : A 0 i = 0 := by
          by_contra h
          have he := List.find?_eq_none.mp hj i (List.mem_finRange i)
          exact he (decide_eq_true h)
        have he := congrFun hx 0
        simp [mulVec, dotProduct, hz] at he
      simp [hn]
    | some j =>
      let p := Equiv.swap 0 j
      let B := A.submatrix (Equiv.refl _) p
      let D := (clearFirst B).submatrix Fin.succ Fin.succ
      have hp : B 0 0 ≠ 0 := by
        have he := List.find?_some hj
        have h : Aᵀ j 0 ≠ 0 := of_decide_eq_true he
        simpa [B, p] using h
      have hr : D.rank = n ↔ A.rank = n + 1 := by
        unfold D B
        rw [clearFirst_rank_iff _ hp, rank_submatrix]
      have ht := ih D
      change (Option.bind (triangulate D) (fun t => some (extendForm B p t))).isSome = true ↔
        A.rank = n + 1 ∧ ∀ t ∈ Option.bind (triangulate D) (fun t => some (extendForm B p t)), _
      cases he : triangulate D with
      | none => simp [he, hr] at ht; simp [ht]
      | some t =>
        simp only [he, Option.isSome_some, hr, Option.mem_def, Option.some.injEq, ne_eq,
          forall_eq', true_iff] at ht
        simp only [Option.bind_some, Option.isSome_some, true_iff, Option.mem_def,
          Option.some.injEq, forall_eq']
        refine ⟨ht.1, ?_, ?_⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp only [id_eq, lt_self_iff_false, not_lt_zero, Fin.succ_pos, extendForm,
              of_apply, Fin.cons_succ, Fin.cons_zero, Fin.succ_lt_succ_iff] at hij ⊢
          exact ht.2.1 hij
        · intro i
          cases i using Fin.cases <;> simp [extendForm, hp, ht.2.2]

private theorem clear_system (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hp : A 0 0 ≠ 0) (b x : Fin (n + 1) → F) :
    (A *ᵥ x) 0 = b 0 ∧
      (clearFirst A).submatrix Fin.succ Fin.succ *ᵥ Fin.tail x = lowerRhs A b ↔
    A *ᵥ x = b := by
  rw [funext_iff (f := A *ᵥ x) (g := b), Fin.forall_fin_succ]
  apply and_congr_right
  intro h
  rw [funext_iff]
  apply forall_congr'
  intro i
  have he : ((clearFirst A).submatrix Fin.succ Fin.succ *ᵥ Fin.tail x) i =
      (clearFirst A *ᵥ x) i.succ := by
    conv => rhs; rw [← Fin.cons_self_tail x, row_cons, clearFirst_succ_zero, zero_mul, zero_add]
    rfl
  rw [he, clearFirst_mulVec, lowerRhs, h]
  split
  · rfl
  next hn => rw [sub_left_inj, mul_right_inj' (div_ne_zero hp hn)]

private theorem extend_system (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Equiv.Perm (Fin (n + 1))) (t : TriangularForm F n) (x b : Fin (n + 1) → F) :
    let s := extendForm A p t
    s.upper *ᵥ (x ∘ s.columns) = s.rhs b ↔
      (A *ᵥ (x ∘ p)) 0 = b 0 ∧
        t.upper *ᵥ (Fin.tail (x ∘ p) ∘ t.columns) = t.rhs (lowerRhs A b) := by
  intro s
  have hzero : s.columns 0 = p 0 := by simp [s, extendForm]
  have hs (i : Fin n) : s.columns i.succ = p (t.columns i).succ := by
    simp [s, extendForm]
  rw [funext_iff, Fin.forall_fin_succ, funext_iff (f := t.upper *ᵥ _)]
  apply and_congr
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, Function.comp_apply, hzero, hs]
    simp only [s, extendForm, of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Equiv.sum_comp t.columns (fun j => A 0 j.succ * x (p j.succ))]
  · apply forall_congr'
    intro i
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Function.comp_apply, hs]
    simp [s, extendForm, Fin.tail]

/-- The returned column permutation takes exactly the solutions of the
original system to those of the triangular system with transformed right side. -/
theorem triangulate_solutions (A : Matrix (Fin n) (Fin n) F) {t : TriangularForm F n}
    (ht : triangulate A = some t) (x b : Fin n → F) :
    t.upper *ᵥ (x ∘ t.columns) = t.rhs b ↔ A *ᵥ x = b := by
  induction n with
  | zero => exact iff_of_true (Subsingleton.elim ..) (Subsingleton.elim ..)
  | succ n ih =>
    rw [triangulate] at ht
    cases hj : pivotRow Aᵀ with
    | none => simp [hj] at ht
    | some j =>
      let p := Equiv.swap 0 j
      let B := A.submatrix (Equiv.refl _) p
      have hp : B 0 0 ≠ 0 := by
        have he := List.find?_some hj
        have h : Aᵀ j 0 ≠ 0 := of_decide_eq_true he
        simpa [B, p] using h
      rw [hj] at ht
      change Option.bind (triangulate ((clearFirst B).submatrix Fin.succ Fin.succ))
        (fun u => some (extendForm B p u)) = some t at ht
      obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.mp ht
      obtain rfl := Option.some.inj he
      refine (extend_system B p u x b).trans ?_
      rw [ih _ hu, clear_system B hp]
      simp [B, submatrix_mulVec_equiv, Function.comp_def]

/-- Back substitution followed by undoing the accumulated column permutation
solves the input system. -/
theorem mulVec_of_triangulate (A : Matrix (Fin n) (Fin n) F) {t : TriangularForm F n}
    (ht : triangulate A = some t) (b : Fin n → F) :
    A *ᵥ (backSubstitute t.upper (t.rhs b) ∘ t.columns.symm) = b := by
  have hs := (triangulate_spec A).mp (by rw [ht]; rfl)
  obtain ⟨htri, hd⟩ := hs.2 t ht
  apply (triangulate_solutions A ht _ b).mp
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact mulVec_backSubstitute _ _ htri hd

end Cslib.LinearAlgebra
