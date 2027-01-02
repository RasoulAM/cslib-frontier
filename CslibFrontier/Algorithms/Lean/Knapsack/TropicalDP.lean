/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Knapsack.TropicalPolynomial
import Mathlib.Algebra.BigOperators.Fin

/-!
# A rolling table for tropical integer programming

Only exponents in the box from zero to the target can contribute, since all
column entries are natural numbers. A layer stores one cost per exponent.
The counter measures candidate terms formed, including rejected columns.
It excludes association-list lookup time, coordinate work and bit costs.
-/

public section

namespace Cslib.Algorithms.Tropical

open MinTropical

variable {d n : ℕ} {G : Type*}

section Table

/-- Enumerate the inclusive box, with one empty vector in dimension zero. -/
private def exponentBox : {d : ℕ} → (Fin d → ℕ) → List (Fin d → ℕ)
  | 0, _ => [0]
  | _ + 1, b => (List.range (b 0 + 1)).flatMap fun k =>
      (exponentBox (Fin.tail b)).map (Fin.cons k)

private theorem mem_exponentBox {x b : Fin d → ℕ} : x ∈ exponentBox b ↔ x ≤ b := by
  induction d with
  | zero => simp [exponentBox, Subsingleton.elim x 0, Subsingleton.elim b 0]
  | succ d ih =>
    rw [exponentBox, List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact Fin.forall_fin_succ.mpr ⟨by simpa using Nat.le_of_lt_succ (List.mem_range.mp hk),
        fun i => by simpa [Fin.tail] using (ih.mp hy) i⟩
    · intro h
      exact ⟨x 0, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),
        List.mem_map.mpr ⟨Fin.tail x, ih.mpr (fun i => h i.succ), Fin.cons_self_tail x⟩⟩

private theorem length_exponentBox (b : Fin d → ℕ) :
    (exponentBox b).length = ∏ i, (b i + 1) := by
  induction d with
  | zero => simp [exponentBox]
  | succ d ih =>
    simp [exponentBox, List.length_flatMap, ih, Fin.prod_univ_succ, Fin.tail]

/-- An association list of costs for the current layer and the cumulative number of
column candidates generated since layer zero. -/
structure CoeffTable (d : ℕ) (G : Type*) where
  /-- Each key is a partial right-hand side. -/
  entries : List ((Fin d → ℕ) × MinTropical (WithTop G))
  /-- Number of entries in all candidate lists generated so far. -/
  candidates : ℕ

/-- Missing entries are unreachable. -/
def CoeffTable.read (T : CoeffTable d G) (x : Fin d → ℕ) : MinTropical (WithTop G) :=
  (T.entries.lookup x).getD 0

variable [AddCommMonoid G] [LinearOrder G]
  (A : Matrix (Fin d) (Fin n) ℕ) (w : Fin n → G) (b : Fin d → ℕ)

/-- Multiply by the column polynomial once per layer. Each cell tests all columns,
reading from the preceding layer only after checking that subtraction is exact. -/
def coefficientTable : ℕ → CoeffTable d G
  | 0 => ⟨[(0, 1)], 0⟩
  | m + 1 =>
    let prev := coefficientTable m
    let rows := (exponentBox b).map fun x =>
      (x, List.ofFn fun j : Fin n =>
        if (fun i => A i j) ≤ x then
          prev.read (x - fun i => A i j) * trop (w j : WithTop G)
        else 0)
    ⟨rows.map fun row => (row.1, row.2.sum),
      prev.candidates + (rows.map fun row => row.2.length).sum⟩

/-- Exact number of column candidates evaluated by the rolling table. -/
theorem coefficientTable_candidates (m : ℕ) :
    (coefficientTable A w b m).candidates = m * ((∏ i, (b i + 1)) * n) := by
  induction m with
  | zero => simp [coefficientTable]
  | succ m ih =>
    simp [coefficientTable, List.map_map, Function.comp_def, ih, length_exponentBox, Nat.succ_mul]

end Table

open MvPolynomial

variable [AddCancelCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]
  (A : Matrix (Fin d) (Fin n) ℕ) (w : Fin n → G) (b : Fin d → ℕ)

/-- All entries inside the box agree with the corresponding formal coefficients. -/
theorem coefficientTable_read (m : ℕ) {x : Fin d → ℕ} (hx : x ≤ b) :
    (coefficientTable A w b m).read x =
      (columnPolynomial A w ^ m).coeff (Finsupp.equivFunOnFinite.symm x) := by
  classical
  induction m generalizing x with
  | zero =>
    rw [pow_zero, coeff_one]
    have hzero : Finsupp.equivFunOnFinite.symm x = 0 ↔ x = 0 := by
      simp [Finsupp.ext_iff, funext_iff]
    simp only [hzero]
    by_cases h : x = 0
    · simp [coefficientTable, CoeffTable.read, h]
    · simp [coefficientTable, CoeffTable.read, List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]
  | succ m ih =>
    rw [coefficientTable, CoeffTable.read]
    simp only [List.map_map, Function.comp_def]
    rw [List.lookup_graph _ (mem_exponentBox.mpr hx), Option.getD_some, List.sum_ofFn, pow_succ]
    rw [columnPolynomial, Finset.mul_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_mul_monomial']
    let a := fun i => A i j
    have hle : Finsupp.equivFunOnFinite.symm a ≤ Finsupp.equivFunOnFinite.symm x ↔ a ≤ x := by
      simp [Finsupp.le_def, Pi.le_def]
    have hsub : Finsupp.equivFunOnFinite.symm x - Finsupp.equivFunOnFinite.symm a =
        Finsupp.equivFunOnFinite.symm (x - a) := by
      ext i
      simp
    by_cases h : a ≤ x
    · rw [ite_eq_left h, ite_eq_left (hle.mpr h), hsub,
        ih (x := x - a) (fun i => (Nat.sub_le _ _).trans (hx i))]
      rfl
    · rw [ite_eq_right h, ite_eq_right (mt hle.mp h)]

/-- Decide whether a fixed number of columns can meet a target within a cost budget. -/
theorem coefficientTable_le_iff (m : ℕ) (c : G) :
    untrop ((coefficientTable A w b m).read b) ≤ (c : WithTop G) ↔
      ∃ u : Fin n → ℕ, ∑ j, u j = m ∧ A.mulVec u = b ∧ ∑ j, u j • w j ≤ c := by
  rw [coefficientTable_read A w b m le_rfl, coeff_pow_le_iff]

/-- With equal positive column sums the table solves the unrestricted equation. -/
theorem coefficientTable_eq_iff_isLeast {a m : ℕ} (ha : 0 < a)
    (hA : ∀ j, ∑ i, A i j = a) (hb : ∑ i, b i = m * a) (c : G) :
    untrop ((coefficientTable A w b m).read b) = (c : WithTop G) ↔
      IsLeast ((fun u : Fin n → ℕ => ∑ j, u j • w j) '' {u | A.mulVec u = b}) c := by
  rw [coefficientTable_read A w b m le_rfl, coeff_pow_eq_iff_isLeast A w b ha hA hb]

end Cslib.Algorithms.Tropical

namespace Cslib.Algorithms.Lean.Knapsack

open Cslib.Algorithms.Tropical MinTropical

variable {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (weight : Fin n → ℕ) (profit : Fin n → G) (B : ℕ)

/-- Unbounded knapsack with positive item weights. The first two columns pad the
number of picks and unused capacity respectively. Negating profit turns maximization
into minimization. -/
def unboundedProfit : G :=
  let A := Matrix.of fun _ : Fin 1 => Fin.cons 0 (Fin.cons 1 weight)
  let w : Fin (n + 2) → G := Fin.cons 0 (Fin.cons 0 (-profit))
  let z := untrop ((coefficientTable A w (fun _ => B) B).read (fun _ => B))
  Neg.neg (z.untopD 0)

omit [IsOrderedAddMonoid G] in
/-- The two padding columns turn a weight inequality into an exact weight and count.
For each unit left unused, take a unit of slack. Fill remaining slots with zeroes. -/
private theorem padded_iff (hw : ∀ j, 0 < weight j) (c : G) :
    (∃ u : Fin (n + 2) → ℕ, ∑ j, u j = B ∧
      (Matrix.of fun _ : Fin 1 => Fin.cons 0 (Fin.cons 1 weight)).mulVec u = (fun _ => B) ∧
      ∑ j, u j • Fin.cons 0 (Fin.cons 0 (-profit)) j ≤ c) ↔
    ∃ t : Fin n → ℕ, ∑ j, weight j * t j ≤ B ∧ -(∑ j, t j • profit j) ≤ c := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, funext_iff, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, one_mul, smul_zero, Pi.neg_apply,
    smul_neg, Finset.sum_neg_distrib, forall_const]
  constructor
  · rintro ⟨u, _, hu, hc⟩
    refine ⟨fun i => u i.succ.succ, ?_, hc⟩
    exact le_trans (Nat.le_add_left _ _) hu.le
  · rintro ⟨t, ht, hc⟩
    let q := ∑ j, weight j * t j
    have hq : ∑ j, t j ≤ q :=
      Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hw i)
    refine ⟨Fin.cons (q - ∑ j, t j) (Fin.cons (B - q) t), ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨by omega, Nat.sub_add_cancel ht, hc⟩

/-- The executable value is attained by some multiplicities and is at least the
profit of every feasible selection, allowing unlimited copies of each item. -/
theorem isGreatest_unboundedProfit (hw : ∀ j, 0 < weight j) :
    IsGreatest ((fun t : Fin n → ℕ => ∑ j, t j • profit j) ''
      {t | ∑ j, weight j * t j ≤ B}) (unboundedProfit weight profit B) := by
  let A := Matrix.of fun _ : Fin 1 => Fin.cons 0 (Fin.cons 1 weight)
  let w : Fin (n + 2) → G := Fin.cons 0 (Fin.cons 0 (-profit))
  let z := untrop ((coefficientTable A w (fun _ => B) B).read (fun _ => B))
  have spec (c : G) : z ≤ (c : WithTop G) ↔
      ∃ t : Fin n → ℕ, ∑ j, weight j * t j ≤ B ∧ -(∑ j, t j • profit j) ≤ c :=
    (coefficientTable_le_iff A w (fun _ => B) B c).trans (padded_iff weight profit B hw c)
  obtain ⟨v, hv, _⟩ := WithTop.le_coe_iff.mp ((spec 0).mpr ⟨0, by simp, by simp⟩)
  change IsGreatest _ (-z.untopD 0)
  rw [hv, WithTop.untopD_coe]
  have upper (t : Fin n → ℕ) (ht : ∑ j, weight j * t j ≤ B) : ∑ j, t j • profit j ≤ -v :=
    le_neg.mpr (WithTop.coe_le_coe.mp (hv.ge.trans ((spec _).mpr ⟨t, ht, le_rfl⟩)))
  obtain ⟨t, ht, hc⟩ := (spec v).mp hv.le
  refine ⟨⟨t, ht, (upper t ht).antisymm (neg_le.mp hc)⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact upper s hs

end Cslib.Algorithms.Lean.Knapsack
