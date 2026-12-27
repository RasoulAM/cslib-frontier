/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.ValuedColumnSelection
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Order

/-!
# Retaining separated subsets by column selection

A pair of linear tests on labels gives a linear functional on coefficient columns
indexed by pairs of monomials. If a test distinguishes a set of labels, the product
has a unique maximum on that set among all sets of its size. Selecting columns from
each successive upper shadow therefore keeps every subset of every separated set.

## Main definitions

* `Cslib.Complexity.OCT.Shadow.Separates` asks for an isolating test for each subset.
* `Cslib.Complexity.OCT.Shadow.ordered` uses the valued-field column selector with fixed orders.
* `Cslib.Complexity.OCT.Shadow.layer` takes an upper shadow and selects columns at each step.

## Main results

* `Cslib.Complexity.OCT.Shadow.isolated_column` turns a test on labels into a test on columns.
* `Cslib.Complexity.OCT.Shadow.layer_spec` bounds each layer by its row count and proves retention.

## References

Adapted from SiliconRaven's [OCT/Shadow.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Shadow.lean
-/

public section

namespace Cslib.Complexity.OCT.Shadow

variable {U S T K Γ : Type*} [Fintype S] [Fintype T]
variable [DecidableEq S] [DecidableEq T]

/-- A pair of degree-`j` monomials, one in each set of variables. -/
abbrev Row (S T : Type*) (j : ℕ) := Sym S j × Sym T j

section
variable [CommSemiring K]

/-- Evaluate a monomial pair at the two supplied vectors. -/
private def monomial (p : S → K) (q : T → K) {j : ℕ} (u : Row S T j) : K :=
  (u.1.val.map p).prod * (u.2.val.map q).prod

/-- The linear functional that evaluates a coefficient column. -/
private def eval (p : S → K) (q : T → K) (j : ℕ) : (Row S T j → K) →ₗ[K] K :=
  dotProductBilin K K (monomial p q)

variable {L : Type*} [AddCommMonoid L] [Mul L]

/-- Multiply a degree-`j` column by the product of two linear forms. -/
@[expose] def step (a : S → L) (b : T → L) {j : ℕ} (c : Row S T j → L) :
    Row S T (j + 1) → L :=
  ∑ i, ∑ l, ∑ u : Row S T j,
    Pi.single (Sym.cons i u.1, Sym.cons l u.2) (a i * b l * c u)

/-- Evaluation turns a coefficient update into multiplication by both linear forms. -/
private theorem eval_step (a p : S → K) (b q : T → K) (j : ℕ) (c : Row S T j → K) :
    eval p q (j + 1) (step a b c) = (a ⬝ᵥ p) * (b ⬝ᵥ q) * eval p q j c := by
  unfold step
  simp only [map_sum]
  change (∑ i, ∑ l, ∑ u : Row S T j, monomial p q ⬝ᵥ
    Pi.single (Sym.cons i u.1, Sym.cons l u.2) (a i * b l * c u)) =
      (a ⬝ᵥ p) * (b ⬝ᵥ q) * (monomial p q ⬝ᵥ c)
  simp only [dotProduct_single]
  simp only [dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum _ _ (a i * p i), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [monomial, Sym.cons, Multiset.map_cons, Multiset.prod_cons]
  ac_rfl

variable [One L]

/-- Compute the degree-`j` coefficient vector recursively from the first `j` labels.
At positive degree an empty list gives the zero vector. -/
@[expose] def coeff (a : U → S → L) (b : U → T → L) : (j : ℕ) → List U → Row S T j → L
  | 0, _ => Pi.single (Sym.nil, Sym.nil) 1
  | _ + 1, [] => 0
  | j + 1, u :: us => step (a u) (b u) (coeff a b j us)

/-- Evaluating the coefficient vector gives the product of the paired linear forms. -/
private theorem eval_coeff (a : U → S → K) (b : U → T → K) (p : S → K) (q : T → K)
    (us : List U) (j : ℕ) (hlen : us.length = j) :
    eval p q j (coeff a b j us) =
      (us.map fun u => (a u ⬝ᵥ p) * (b u ⬝ᵥ q)).prod := by
  subst j
  induction us with
  | nil =>
    change monomial p q ⬝ᵥ Pi.single (Sym.nil, Sym.nil) 1 = 1
    rw [dotProduct_single]
    simp [monomial, Sym.nil]
  | cons u us ih =>
    simp only [List.length_cons, coeff, eval_step, ih, List.map_cons, List.prod_cons]

variable [LinearOrder U]

/-- Build a coefficient vector in increasing label order. -/
@[expose] def column (a : U → S → L) (b : U → T → L) (j : ℕ) (Y : Finset U) :=
  coeff a b j (Y.sort (· ≤ ·))

/-- Evaluating the column of a set gives a product indexed by that set. -/
private theorem eval_column (a : U → S → K) (b : U → T → K) (p : S → K) (q : T → K)
    (Y : Finset U) (j : ℕ) (hj : Y.card = j) :
    eval p q j (column a b j Y) = ∏ u ∈ Y, (a u ⬝ᵥ p) * (b u ⬝ᵥ q) := by
  unfold column
  rw [eval_coeff _ _ _ _ _ _ (by simpa using hj)]
  unfold Finset.prod
  rw [← Finset.sort_eq Y (· ≤ ·)]
  rfl

end

section
variable [LinearOrderedCommMonoidWithZero Γ]

/-- Each subset admits a test of valuation one on the subset and smaller valuation off it. -/
@[expose] def Separates [Ring K] (v : Valuation K Γ) (a : U → S → K) (b : U → T → K)
    (X : Finset U) : Prop :=
  ∀ Y ⊆ X, ∃ (p : S → K) (q : T → K),
    (∀ i ∈ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) = 1) ∧
    (∀ i ∉ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) < 1)

variable [LinearOrder U] [CommRing K]

/-- A test on labels singles out the column indexed by the tested set among all
columns of the same degree. -/
theorem isolated_column (v : Valuation K Γ) (a : U → S → K) (b : U → T → K)
    {Y : Finset U} (j : ℕ) (hj : Y.card = j)
    (test : ∃ (p : S → K) (q : T → K),
      (∀ i ∈ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) = 1) ∧
      (∀ i ∉ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) < 1)) :
    ∃ f : (Row S T j → K) →ₗ[K] K, v (f (column a b j Y)) = 1 ∧
      ∀ Z : Finset U, Z.card = j → Z ≠ Y → v (f (column a b j Z)) < 1 := by
  obtain ⟨p, q, on, off⟩ := test
  refine ⟨eval p q j, ?_, ?_⟩
  · rw [eval_column _ _ _ _ _ _ hj, map_prod]
    exact Finset.prod_eq_one on
  · intro Z hz ne
    have hn : ¬ Z ⊆ Y := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨u, hu, hnot⟩ := Finset.not_subset.mp hn
    rw [eval_column _ _ _ _ _ _ hz, map_prod, ← Finset.mul_prod_erase _ _ hu]
    have small : (∏ i ∈ Z.erase u, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q))) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => zero_le)
      intro i _
      by_cases h : i ∈ Y
      · exact le_of_eq (on i h)
      · exact le_of_lt (off i h)
    refine lt_of_le_of_lt ?_ (off u hnot)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left small (show 0 ≤ v ((a u ⬝ᵥ p) * (b u ⬝ᵥ q)) from zero_le)

end

variable [LinearOrderedCommGroupWithZero Γ]

/-- The three guarantees needed from each selection step. Different traversals can
choose different generators when the pivot values tie. -/
structure Selector [Ring K] (U S T : Type*) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (v : Valuation K Γ) where
  /-- Choose column labels from one degree. -/
  select : (j : ℕ) → (Finset U → Row S T j → K) → Finset (Finset U) → Finset (Finset U)
  /-- The selected input labels number at most one per row and suffice to span every
  input column over the valuation ring. -/
  spec : ∀ j c s, select j c s ⊆ s ∧ (select j c s).card ≤ Fintype.card (Row S T j) ∧
    ∀ i ∈ s, c i ∈ Submodule.span v.integer (c '' (select j c s : Set (Finset U)))

open scoped Classical in
open Cslib.ForMathlib.Valuation in
/-- Use fixed well-orders on the column labels and the rows to break ties.
This mathematical choice imposes no order on the original vertex type. -/
noncomputable def ordered (U S T : Type*) [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] {L : Type*} [DivisionRing L] (v : Valuation L Γ) :
    Selector U S T v :=
  letI : LinearOrder (Finset U) := linearOrderOfSTO WellOrderingRel
  letI (j : ℕ) : LinearOrder (Row S T j) := linearOrderOfSTO WellOrderingRel
  ⟨fun _ => selectColumns v, fun _ => selectColumns_spec v⟩

variable [LinearOrder U] [Fintype U]

/-- Start with the empty set. At each step, add one fresh label and retain
a spanning family of the resulting columns. -/
@[expose] def layer [Ring K] {v : Valuation K Γ} (sel : Selector U S T v)
    (a : U → S → K) (b : U → T → K) : ℕ → Finset (Finset U)
  | 0 => {∅}
  | j + 1 => sel.select (j + 1) (column a b (j + 1)) (Finset.upShadow (layer sel a b j))

variable [CommRing K] {v : Valuation K Γ}
variable (sel : Selector U S T v) (a : U → S → K) (b : U → T → K)

/-- The same layers work for every separated set. The selector has no access
to those sets or their witnessing vectors. -/
theorem layer_spec (j : ℕ) :
    let L := layer sel a b j
    L.card ≤ Fintype.card (Row S T j) ∧ (∀ Y ∈ L, Y.card = j) ∧
      ∀ X : Finset U, Separates v a b X → ∀ Y ⊆ X, Y.card = j → Y ∈ L := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    let L := layer sel a b j
    let s := Finset.upShadow L
    obtain ⟨_, size, allX⟩ := ih
    have uniform : (L : Set (Finset U)).Sized j := fun Y hY => size Y hY
    have sizes : (s : Set (Finset U)).Sized (j + 1) := uniform.upShadow
    obtain ⟨sub, count, gen⟩ := sel.spec (j + 1) (column a b (j + 1)) s
    refine ⟨count, fun _ hy => sizes (sub hy), ?_⟩
    intro X hs Y hY hj
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have hZ : Y.erase u ∈ L := allX X hs (Y.erase u) ((Finset.erase_subset _ _).trans hY)
      (by rw [Finset.card_erase_of_mem hu, hj]; omega)
    have hy : Y ∈ s := Finset.mem_upShadow_iff_erase_mem.mpr ⟨u, hu, hZ⟩
    obtain ⟨f, unit, rest⟩ := isolated_column v a b (j + 1) hj (hs Y hY)
    exact Cslib.ForMathlib.Valuation.mem_of_mem_span_of_forall_lt v (gen Y hy) f
      (unit.trans_ne one_ne_zero) fun Z hZ hne =>
        (rest Z (sizes (sub hZ)) hne).trans_eq unit.symm

-- A singleton survives when only its label is visible to the test.
private example {L : Type*} [Field L] (w : Valuation L Γ) :
    {false} ∈ layer (ordered Bool Unit Unit w)
      (fun i _ => if i then 0 else 1) (fun _ _ => 1) 1 := by
  let a : Bool → Unit → L := fun i _ => if i then 0 else 1
  let b : Bool → Unit → L := fun _ _ => 1
  have h : Separates w a b {false} := by
    intro Y hY
    by_cases hy : false ∈ Y
    · have he : Y = {false} := Finset.Subset.antisymm hY (Finset.singleton_subset_iff.mpr hy)
      subst Y
      refine ⟨1, 1, ?_, ?_⟩
      · simp [a, b, dotProduct]
      · rintro (_ | _) hi <;> simp_all [a, b, dotProduct]
    · have he : Y = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        have : i = false := Finset.mem_singleton.mp (hY hi)
        exact hy (this ▸ hi)
      subst Y
      exact ⟨0, 0, by simp, by simp⟩
  exact (layer_spec (ordered Bool Unit Unit w) a b 1).2.2 _ h _ Finset.Subset.rfl (by simp)

-- With two identical labels the same singleton cannot be separated.
private example (w : Valuation K Γ) :
    ¬ Separates w (fun (_ : Bool) (_ : Unit) => 1) (fun _ (_ : Unit) => 1) {false} := by
  intro h
  obtain ⟨p, q, on, off⟩ := h {false} Finset.Subset.rfl
  exact (off true (by simp)).ne (on false (by simp))

end Cslib.Complexity.OCT.Shadow
