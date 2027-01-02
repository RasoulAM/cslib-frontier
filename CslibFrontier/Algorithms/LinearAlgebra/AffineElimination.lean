/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Substitution on augmented rows

The recursive tableaux are mathematical specifications. The RAM program stores each
entry once. For [GuruswamiRudraSudan2025, Exercise 2.7], substitute one pivot variable at
a time in every equation and every requested linear observable. Column zero
stores the constant term. The first m rows are constraints. Additional rows
can request any linear forms on the solution, including a decoded word.
-/

@[expose] public section

namespace Cslib.LinearAlgebra.AffineElimination

open Matrix Finset

variable {F : Type*} [Field F] {n : ℕ}

/-- An affine equation or observable, constant term first. -/
abbrev Row (F : Type*) (n : ℕ) := Fin (n + 1) → F

/-- Evaluate the affine expression at a variable assignment. -/
def eval (a : Row F n) (x : Fin n → F) := a ⬝ᵥ Fin.cons 1 x

/-- Processed equations must evaluate to zero. -/
def Solves (A : ℕ → Row F n) (m : ℕ) (x : Fin n → F) := ∀ i < m, eval (A i) x = 0

variable [DecidableEq F]

/-- Rightmost nonzero variable in the scanned prefix, with zero for no pivot. -/
def scan (a : Row F n) : ℕ → Fin (n + 1)
  | 0 => 0
  | k + 1 => if h : k < n then
      if a (Fin.succ ⟨k, h⟩) = 0 then scan a k else Fin.succ ⟨k, h⟩
    else scan a k

private theorem scan_spec (a : Row F n) (k : ℕ) :
    (scan a k ≠ 0 → a (scan a k) ≠ 0) ∧
    (scan a k = 0 → ∀ j : Fin n, j.val < k → a j.succ = 0) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    split
    next h =>
      split
      next he =>
        refine ⟨ih.1, fun hz j hj => ?_⟩
        by_cases hjk : j.val = k
        · exact (show j = ⟨k, h⟩ from Fin.ext hjk) ▸ he
        exact ih.2 hz j (by omega)
      next he => exact ⟨fun _ => he, fun h => (Fin.succ_ne_zero _ h).elim⟩
    next h => exact ⟨ih.1, fun hz j _ => ih.2 hz j (by omega)⟩

/-- Substitute the equation a = 0 into b at the selected column. -/
def reduce (a b : Row F n) (p : Fin (n + 1)) : Row F n :=
  b - (b p / a p) • a

/-- The full tableau after k substitutions. Old tableaux retain the triangular
system, one row per stage, for back substitution with arbitrary free values. -/
noncomputable def stage (A : ℕ → Row F n) : ℕ → ℕ → Row F n
  | 0 => A
  | k + 1 =>
    let B := stage A k
    fun i => reduce (B k) (B i) (scan (B k) n)

/-- Current triangular equation. -/
noncomputable def equation (A : ℕ → Row F n) (k : ℕ) := stage A k k

/-- Positions that are chosen as pivots in the first m rows. -/
noncomputable def pivots (A : ℕ → Row F n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 => pivots A k ∪ (univ : Finset (Fin n)).filter (fun j => j.succ = scan (equation A k) n)

/-- A failed equation has no variable and a nonzero constant. -/
def Consistent (A : ℕ → Row F n) (m : ℕ) : Prop :=
  ∀ i < m, scan (equation A i) n = 0 → equation A i 0 = 0

omit [DecidableEq F] in
theorem eval_reduce (a b : Row F n) (p : Fin (n + 1)) (x : Fin n → F) :
    eval (reduce a b p) x = eval b x - b p / a p * eval a x := by
  rw [eval, reduce, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

omit [DecidableEq F] in
theorem solves_succ (A : ℕ → Row F n) (k : ℕ) (x : Fin n → F) :
    Solves A (k + 1) x ↔ Solves A k x ∧ eval (A k) x = 0 :=
  Nat.forall_lt_succ_right

/-- Substitution never changes an observable on a solution. -/
theorem eval_stage {A : ℕ → Row F n} {k : ℕ} {x : Fin n → F} (h : Solves A k x) (i : ℕ) :
    eval (stage A k i) x = eval (A i) x := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h, hk⟩ := (solves_succ ..).mp h
    simp [stage, eval_reduce, ih h, hk]

/-- All bound variables have disappeared from the remaining expressions. -/
theorem stage_zero {A : ℕ → Row F n} {k : ℕ} {j : Fin n} (hj : j ∈ pivots A k) (i : ℕ) :
    stage A k i j.succ = 0 := by
  induction k generalizing i with
  | zero => simp [pivots] at hj
  | succ k ih =>
    simp only [pivots, mem_union, mem_filter, mem_univ, true_and] at hj
    rw [stage]
    rcases hj with h | h
    · simp [reduce, ih h]
    · have hn := (scan_spec (equation A k) n).1 (h ▸ j.succ_ne_zero)
      rw [h]
      unfold equation at *
      simp [reduce, div_mul_cancel₀ _ hn]

omit [DecidableEq F] in
theorem eval_split (a : Row F n) (x : Fin n → F) :
    eval a x = a 0 + (fun j : Fin n => a j.succ) ⬝ᵥ x := by
  simp [eval, dotProduct, Fin.sum_univ_succ]

omit [DecidableEq F] in
private theorem eval_sub (a b : Row F n) (j : Fin n) (x : Fin n → F) :
    eval b (x - (eval a x / a j.succ) • Pi.single j 1) =
      eval (reduce a b j.succ) x := by
  rw [eval_reduce, eval_split b, eval_split b, dotProduct_sub, dotProduct_smul,
    dotProduct_single, smul_eq_mul]
  ring

theorem consistent_succ (A : ℕ → Row F n) (k : ℕ) :
    Consistent A (k + 1) ↔ Consistent A k ∧
      (scan (equation A k) n = 0 → equation A k 0 = 0) :=
  Nat.forall_lt_succ_right

/-- A row with no eligible pivot is constant. -/
theorem eval_no_pivot {a : Row F n} (hp : scan a n = 0) (x : Fin n → F) :
    eval a x = a 0 := by
  have h : (fun j : Fin n => a j.succ) = 0 :=
    funext fun j => (scan_spec a n).2 hp j j.isLt
  rw [eval_split, h, zero_dotProduct, add_zero]

/-- Every free assignment extends to a solution. The last tableau evaluates
every requested observable on this same solution. -/
theorem extend_solution {A : ℕ → Row F n} {k : ℕ} (h : Consistent A k) (x : Fin n → F) :
    ∃ y, Solves A k y ∧ (∀ j ∉ pivots A k, y j = x j) ∧
      ∀ i, eval (A i) y = eval (stage A k i) x := by
  induction k generalizing x with
  | zero => exact ⟨x, by simp [Solves], fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hc, hk⟩ := (consistent_succ ..).mp h
    let a := equation A k
    suffices ∃ z, eval a z = 0 ∧ (∀ j : Fin n, j.succ ≠ scan a n → z j = x j) ∧
        ∀ b, eval b z = eval (reduce a b (scan a n)) x by
      obtain ⟨z, hz, hf, hb⟩ := this
      obtain ⟨y, hy, he, hw⟩ := ih hc z
      refine ⟨y, (solves_succ ..).mpr ⟨hy, (hw k).trans hz⟩, ?_, fun i => (hw i).trans (hb _)⟩
      intro j hj
      simp only [pivots, mem_union, mem_filter, mem_univ, true_and, not_or] at hj
      exact (he j hj.1).trans (hf j hj.2)
    generalize hp : scan a n = p
    cases p using Fin.cases with
    | zero =>
      have hz : eval a x = 0 := (eval_no_pivot hp x).trans (hk hp)
      exact ⟨x, hz, fun _ _ => rfl, fun b => by simp [eval_reduce, hz]⟩
    | succ j =>
      have hn := (scan_spec a n).1 (show scan a n ≠ 0 by rw [hp]; exact j.succ_ne_zero)
      rw [hp] at hn
      refine ⟨_, ?_, ?_, (fun b => eval_sub a b j x)⟩
      · rw [eval_sub, eval_reduce, div_self hn, one_mul, sub_self]
      · intro i hi
        simp [show i ≠ j from fun h => hi (h ▸ rfl)]

/-- The obstruction reported by the scan is exact. -/
theorem consistent_iff (A : ℕ → Row F n) (m : ℕ) :
    Consistent A m ↔ ∃ x, Solves A m x := by
  constructor
  · intro h
    obtain ⟨y, hy, _⟩ := extend_solution h 0
    exact ⟨y, hy⟩
  · rintro ⟨x, hx⟩ i hi hp
    rw [← eval_no_pivot hp x]
    exact (eval_stage (k := i) (A := A) (x := x)
      (fun j hj => hx j (hj.trans hi)) i).trans (hx i hi)

/-- The nontrivial steps bind distinct variables. -/
theorem card_pivots_succ (A : ℕ → Row F n) (k : ℕ) :
    (pivots A (k + 1)).card = (pivots A k).card +
      if scan (equation A k) n = 0 then 0 else 1 := by
  rw [pivots]
  generalize hp : scan (equation A k) n = p
  cases p using Fin.cases with
  | zero => simp
  | succ j =>
    have hn := (scan_spec (equation A k) n).1 (show scan (equation A k) n ≠ 0 by
      rw [hp]; exact j.succ_ne_zero)
    rw [hp] at hn
    have hj : j ∉ pivots A k := fun h => hn (stage_zero h k)
    have he : ((univ : Finset (Fin n)).filter fun i => i.succ = j.succ) = {j} := by
      ext; simp
    rw [he, union_comm, singleton_union, card_insert_of_notMem hj, ite_eq_right j.succ_ne_zero]

theorem card_pivots_le (A : ℕ → Row F n) (k : ℕ) : (pivots A k).card ≤ k := by
  induction k with
  | zero => simp [pivots]
  | succ k ih => rw [card_pivots_succ]; split <;> omega

/-- When the solution is unique the machine must have bound all n variables. -/
theorem card_pivots_of_unique {A : ℕ → Row F n} {m : ℕ} (hc : Consistent A m)
    (hu : ∀ x y, Solves A m x → Solves A m y → x = y) : (pivots A m).card = n := by
  obtain ⟨x, hx, ex, _⟩ := extend_solution hc 0
  obtain ⟨y, hy, ey, _⟩ := extend_solution hc 1
  have he : pivots A m = univ := eq_univ_of_forall fun j => by
    by_contra h
    exact zero_ne_one ((ex j h).symm.trans ((congrFun (hu x y hx hy) j).trans (ey j h)))
  rw [he, card_univ, Fintype.card_fin]

/-- If no free variable remains, every output expression is constant. -/
theorem eval_of_all_pivots {A : ℕ → Row F n} {m : ℕ} (hc : (pivots A m).card = n)
    {x : Fin n → F} (hx : Solves A m x) (i : ℕ) : eval (A i) x = stage A m i 0 := by
  have he := eq_univ_of_card _ (show (pivots A m).card = Fintype.card (Fin n) by simpa)
  have hz : (fun j : Fin n => stage A m i j.succ) = 0 :=
    funext fun j => stage_zero (by rw [he]; exact mem_univ j) i
  rw [← eval_stage hx, eval_split, hz, zero_dotProduct, add_zero]

/-- The retained diagonal rows of the successive tableaux represent exactly
the original solution set. Each new pivot is absent from every later equation. -/
theorem solves_iff_equation (A : ℕ → Row F n) (m : ℕ) (x : Fin n → F) :
    Solves A m x ↔ ∀ i < m, eval (equation A i) x = 0 := by
  induction m with
  | zero => simp [Solves]
  | succ m ih =>
    rw [solves_succ, Nat.forall_lt_succ_right, ← ih]
    exact and_congr_right fun h => by rw [equation, eval_stage h]

end Cslib.LinearAlgebra.AffineElimination
