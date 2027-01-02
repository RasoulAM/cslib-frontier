/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyTransfer
public import Mathlib.Algebra.Polynomial.CoeffList
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Coefficients
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Pivot

/-!
# Selecting shadow layers by polynomial minors

For each candidate in the upper shadow, build its column from the two lists
of polynomial labels. The pivot scan visits all rows of one candidate before
the next. Its input lists can contain repeated letters. The proof compares
the scan with valued elimination in exactly this order, including ties.

## Main results

* `Cslib.Complexity.OCT.Layers.layer_eq` identifies the integer computation
  with the layers of the corresponding valued selector.

## References

Adapted from SiliconRaven's [OCT/Layers.lean][original] and [OCT/Scan.lean][scan].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Layers.lean
[scan]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Scan.lean
-/

public section

namespace Cslib.Complexity.OCT.Layers

open Cslib.ForMathlib.Valuation Shadow Coefficients Polynomial

variable {U S T : Type*} [LinearOrder U]

@[instance_reducible] private def subsetOrder (U : Type*) [LinearOrder U] :
    LinearOrder (Finset U) :=
  LinearOrder.lift' (fun s => s.sort (· ≤ ·)) fun s t h => by
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

private def ordered {α : Type*} [LinearOrder α] (s : Finset α) := s.sort (· ≤ ·)

/-- Enumerate sets lexicographically by their increasing lists of labels. -/
def columns (s : Finset (Finset U)) : List (Finset U) :=
  letI := subsetOrder U
  ordered s

/-- The enumeration contains each candidate exactly once. -/
theorem columns_spec (s : Finset (Finset U)) : (columns s).Nodup ∧ (columns s).toFinset = s :=
  by simp [columns, ordered]

/-- Column enumeration preserves membership. -/
@[simp] theorem mem_columns {Y : Finset U} {F : Finset (Finset U)} :
    Y ∈ columns F ↔ Y ∈ F := by
  rw [← List.mem_toFinset, (columns_spec _).2]

/-- The increasing lists of labels occur in strict lexicographic order. -/
theorem pairwise_columns (s : Finset (Finset U)) :
    (columns s).Pairwise (fun Y Z => Y.sort (· ≤ ·) < Z.sort (· ≤ ·)) :=
  letI := subsetOrder U
  letI : PartialOrder (Finset U) := (subsetOrder U).toPartialOrder
  s.sortedLT_sort.pairwise

variable [DecidableEq S] [DecidableEq T] (xs : List S) (ys : List T)

private def rows (j : ℕ) : List (Row S T j) :=
  monomials xs j ×ˢ monomials ys j

private theorem mem_entries (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (j : ℕ) (s : Finset (Finset U)) (Y : Finset U) (r : Row S T j) :
    (Y, r) ∈ columns s ×ˢ rows xs ys j ↔ Y ∈ s := by
  have hr : r ∈ rows xs ys j :=
    List.mem_product.mpr ⟨mem_monomials hx _, mem_monomials hy _⟩
  rw [List.mem_product, and_iff_left hr, mem_columns]

variable [Fintype S] [Fintype T]

/-- Use the given letter lists to determine the traversal of the symmetric powers.
Only the comparison theorem needs this rational-function selector. -/
noncomputable def selector (U : Type*) [LinearOrder U] (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) :
    Selector U S T atZero where
  select j c s := pivots atZero (columns s ×ˢ rows xs ys j) (Fintype.card (Row S T j)) c
  spec j c s := pivots_spec atZero s _ (mem_entries xs ys hx hy j s) _ Finset.univ
    Finset.card_univ c (by simp)

variable [Fintype U]

/-- Grow the empty set one label at a time and keep the columns chosen by integer pivots.
The degree bound `d` refers to a single entry in either input matrix. -/
@[nospecialize] def layer (d : ℕ) (a : U → S → List ℤ) (b : U → T → List ℤ) : ℕ → Finset (Finset U)
  | 0 => {∅}
  | j + 1 =>
    let rs := rows xs ys (j + 1)
    let s := Finset.upShadow (layer d a b j)
    Pivot.run rs.toFinset.card ((j + 1) * (d + d)) (columns s ×ˢ rs)
      (fun Y => build xs ys d a b (j + 1) (Y.sort (· ≤ ·)))

/-- The initial layer contains just the empty set, even over an empty alphabet. -/
@[simp] theorem layer_zero (d : ℕ) (a : U → S → List ℤ) (b : U → T → List ℤ) :
    layer xs ys d a b 0 = {∅} := by rw [layer]

/-- The exact scan order for one successor layer, including the order within ties. -/
theorem layer_succ (d : ℕ) (a : U → S → List ℤ) (b : U → T → List ℤ) (j : ℕ) :
    layer xs ys d a b (j + 1) =
      let rs := monomials xs (j + 1) ×ˢ monomials ys (j + 1)
      let s := Finset.upShadow (layer xs ys d a b j)
      Pivot.run rs.toFinset.card ((j + 1) * (d + d)) (columns s ×ˢ rs)
        (fun Y => build xs ys d a b (j + 1) (Y.sort (· ≤ ·))) := by
  rw [layer]
  rfl

/-- Even with truncated products the pivot scan can only select candidates. -/
theorem layer_succ_subset (d : ℕ) (a : U → S → List ℤ) (b : U → T → List ℤ) (j : ℕ) :
    layer xs ys d a b (j + 1) ⊆ (layer xs ys d a b j).upShadow := by
  rw [layer_succ]
  refine Finset.Subset.trans (Pivot.run_subset _ _ _ _) ?_
  intro Y hY
  obtain ⟨⟨Z, r⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hY)
  exact mem_columns.mp (List.mem_product.mp hm).1

/-- The layer index determines the size of every selected set, independently of
the truncation width and of the input polynomials. -/
theorem layer_sized (d : ℕ) (a : U → S → List ℤ) (b : U → T → List ℤ) (j : ℕ) :
    (layer xs ys d a b j : Set (Finset U)).Sized j := by
  induction j with
  | zero =>
    intro Y hY
    have : Y = ∅ := Finset.mem_singleton.mp hY
    simp [this]
  | succ j ih => exact fun Y hY => ih.upShadow (layer_succ_subset xs ys d a b j hY)

/-- The computed layers agree with selection at zero after decoding the coefficient lists. -/
theorem layer_eq (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    {d : ℕ} {a : U → S → List ℤ} {b : U → T → List ℤ}
    (ha : ∀ u i, (ofCoeffList (a u i)).natDegree ≤ d)
    (hb : ∀ u i, (ofCoeffList (b u i)).natDegree ≤ d) (j : ℕ) :
    layer xs ys d a b j = Shadow.layer (selector xs ys U hx hy)
      (fun u i => toRatFunc (ofCoeffList (a u i)))
      (fun u i => toRatFunc (ofCoeffList (b u i))) j := by
  let A := fun u i => ofCoeffList (a u i)
  let B := fun u i => ofCoeffList (b u i)
  induction j with
  | zero => rfl
  | succ j ih =>
    have full : (rows xs ys (j + 1)).toFinset = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun r => List.mem_toFinset.mpr ?_
      exact List.mem_product.mpr ⟨mem_monomials hx _, mem_monomials hy _⟩
    have rect (s : Finset (Finset U)) :
        ∀ x ∈ columns s ×ˢ rows xs ys (j + 1), ∀ y ∈ columns s ×ˢ rows xs ys (j + 1),
          (x.1, y.2) ∈ columns s ×ˢ rows xs ys (j + 1) :=
      fun _ h _ k => List.mem_product.mpr ⟨(List.mem_product.mp h).1, (List.mem_product.mp k).2⟩
    have eqn : (fun Y r => toRatFunc (column A B (j + 1) Y r)) =
        column (fun u i => toRatFunc (A u i)) (fun u i => toRatFunc (B u i)) (j + 1) := by
      funext Y r
      exact map_coeff toRatFunc A B _ _ r
    simp only [layer, ih, Shadow.layer, full, Finset.card_univ]
    rw [Pivot.run_eq (a := column A B (j + 1)) _ (rect _)
      (fun e _ => coeff_degree ha hb _ _ _) (fun e _ => build_spec xs ys hx hy ha hb _ _ _)]
    rw [eqn]
    rfl

end Cslib.Complexity.OCT.Layers
