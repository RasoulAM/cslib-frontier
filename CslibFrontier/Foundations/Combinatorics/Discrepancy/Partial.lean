/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Discrepancy.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import Mathlib.Basic.Sign.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Partial discrepancy, hereditary partial discrepancy, and spectral lower bounds

This module extends `CslibFrontier.Foundations.Combinatorics.Discrepancy.Basic` with the partial
discrepancy notions and lower bounds from [Vadhan2016, §5.1]:

* `Cslib.Combinatorics.Discrepancy.partialColorings`: the finite set of `{0, +1, -1}` partial
  colorings `z : n → SignType` with strictly more than `|n| / 10` nonzero coordinates
  (`|n| < 10 · #{j | z j ≠ 0}`).
* `Cslib.Combinatorics.Discrepancy.partialDiscrepancy`: the partial discrepancy
  `PDisc(A) = min_{z ∈ {0, +1, -1}^n, ‖z‖₁ > |n| / 10} ‖A z‖_∞` ([Vadhan2016, Definition 5.4,
  printed p. 35 / PDF p. 36]), defined as `0` when `n` is empty.
* `Cslib.Combinatorics.Discrepancy.hereditaryPartialDiscrepancy`: the hereditary partial
  discrepancy `HerPDisc(A) = max_{J ⊆ n} PDisc(A|_{m × J})` ([Vadhan2016, §5.1.2, printed p. 38 /
  PDF p. 39]).

## Main results

* `Cslib.Combinatorics.Discrepancy.partialDiscrepancy_le_matrixDiscrepancy` and
  `Cslib.Combinatorics.Discrepancy.hereditaryPartialDiscrepancy_le_hereditaryDiscrepancy`:
  `PDisc(A) ≤ Disc(A)` and `HerPDisc(A) ≤ HerDisc(A)` ([Vadhan2016, §5.1.2, eq. (5), p. 38]).
* `Cslib.Combinatorics.Discrepancy.partialDiscrepancy_submatrix_rows_le` and
  `Cslib.Combinatorics.Discrepancy.partialDiscrepancy_submatrix_le_erase_add_one`: row-restriction
  monotonicity and single-column removal bound `PDisc(A_J) ≤ PDisc(A_{J \ {a}}) + 1` whenever
  column `a` has entries in `[-1, 1]`.
* `Cslib.Combinatorics.Discrepancy.card_div_twenty_lt_partialDiscrepancy_of_forall_bool`: if `n`
  is nonempty and the rows of `A` realize every `{0, 1}` vector on `n`, then
  `|n| / 20 < PDisc(A)` ([Vadhan2016, §5.1.1, p. 35; §5.1.3, Proposition 5.11(2) proof, p. 39]).
* `Cslib.Combinatorics.Discrepancy.sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy`,
  `Cslib.Combinatorics.Discrepancy.sqrt_div_ten_mul_singularValues_le_partialDiscrepancy`,
  `Cslib.Combinatorics.Discrepancy.singularValues_mul_sqrt_le_partialDiscrepancy`,
  `Cslib.Combinatorics.Discrepancy.singularValues_submatrix_lt_partialDiscrepancy`, and
  `Cslib.Combinatorics.Discrepancy.singularValues_submatrix_le_partialDiscrepancy`: sharper
  spectral lower bound `√(|n| / (10 |m|)) σ_min(A) < PDisc(A)` and the printed `(1 / 10)` full- and
  submatrix forms `PDisc(A_S) > (1 / 10) √(|S| / |T|) σ_min(A_S^T)` (and non-strict companions)
  ([Vadhan2016, §5.1.3, Proposition 5.11(1), printed p. 39 / PDF p. 40]).

## Scope and model notes

* When `n` is empty, no `z : n → SignType` satisfies `‖z‖₁ > 0`, so `partialDiscrepancy A = 0`.
* For `{0, ±1}` partial colorings, `‖z‖₂² = ‖z‖₁ > |n| / 10` yields the `√10`-sharper constant
  `√(|n| / (10 |m|))` in `sqrt_div_ten_mul_singularValues_{lt,le}_partialDiscrepancy`, from which
  the printed `(1 / 10) √(|S| / |T|)` form of [Vadhan2016, Proposition 5.11(1), p. 39] follows
  immediately in `singularValues_submatrix_{lt,le}_partialDiscrepancy`.
* In Proposition 5.11(1), [Vadhan2016, p. 39] writes a strict inequality `PDisc(Q_S) > (1 / 10)
  √(|S| / |T|) σ_min(Q_S^T)`. When `σ_min(Q_S^T) = 0` (e.g. `Q = 0` or `|T| < |S|`), both sides can
  be `0`, so the non-strict inequality holds for all nonempty `S` and nonempty `T` while the strict
  inequality holds whenever `0 < σ_min(Q_S^T)` (which automatically implies `|S| ≤ |T|`, hence `T`
  nonempty).

## References

* [Vadhan2016]
-/

public section

namespace Cslib.Combinatorics.Discrepancy

open Finset Matrix

/-! ### 1. Core definitions -/

/-- Partial `±1` colorings `z : n → SignType` with strictly more than `|n| / 10` nonzero entries
([Vadhan2016, Definition 5.4, p. 35]). -/
@[expose] def partialColorings (n : Type*) [Fintype n] [DecidableEq n] : Finset (n → SignType) :=
  Finset.univ.filter fun z => Fintype.card n < 10 * (Finset.univ.filter fun j => z j ≠ 0).card

theorem mem_partialColorings {n : Type*} [Fintype n] [DecidableEq n] {z : n → SignType} :
    z ∈ partialColorings n ↔ Fintype.card n < 10 * (Finset.univ.filter fun j => z j ≠ 0).card := by
  simp only [partialColorings, mem_filter, mem_univ, true_and]

theorem partialColorings_nonempty_iff {n : Type*} [Fintype n] [DecidableEq n] :
    (partialColorings n).Nonempty ↔ Nonempty n := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_partialColorings] at hz
    have hpos : 0 < (Finset.univ.filter fun j => z j ≠ 0).card := by omega
    obtain ⟨j, _⟩ := Finset.card_pos.mp hpos
    exact ⟨j⟩
  · intro _
    refine ⟨fun _ => SignType.pos, mem_partialColorings.mpr ?_⟩
    have hcard : (Finset.univ.filter fun _ : n => (SignType.pos : SignType) ≠ 0).card =
        Fintype.card n := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, filter_true, card_univ]
    rw [hcard]
    have := Fintype.card_pos (α := n)
    omega

/-- Partial discrepancy `PDisc(A) = min_{z ∈ {0, +1, -1}^n, ‖z‖₁ > |n| / 10} ‖A z‖_∞` of a finite
real matrix `A : Matrix m n ℝ` ([Vadhan2016, Definition 5.4, p. 35]); equals `0` when `n` is
empty. -/
@[expose] noncomputable def partialDiscrepancy {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  if h : 0 < Fintype.card n then
    (partialColorings n).inf' (partialColorings_nonempty_iff.mpr (Fintype.card_pos_iff.mp h))
      fun z => colorDiscrepancy A fun j => (z j : ℝ)
  else 0

/-- Hereditary partial discrepancy `HerPDisc(A) = max_{J ⊆ n} PDisc(A|_{m × J})` of a finite real
matrix `A : Matrix m n ℝ` ([Vadhan2016, §5.1.2, p. 38]). -/
@[expose] noncomputable def hereditaryPartialDiscrepancy {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun J : Finset n =>
    partialDiscrepancy (A.submatrix id (Subtype.val : J → n))

/-! ### 2. Basic characterizations and structural properties -/

section BasicProperties

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem partialDiscrepancy_nonneg (A : Matrix m n ℝ) : 0 ≤ partialDiscrepancy A := by
  unfold partialDiscrepancy
  split_ifs with h
  · exact Finset.le_inf' _ _ fun z _ => colorDiscrepancy_nonneg A _
  · exact le_rfl

theorem partialDiscrepancy_of_isEmpty_right [IsEmpty n] (A : Matrix m n ℝ) :
    partialDiscrepancy A = 0 := by
  unfold partialDiscrepancy
  have h0 : ¬ 0 < Fintype.card n := by simp
  rw [dite_eq_right h0]

theorem le_partialDiscrepancy_iff [Nonempty n] (A : Matrix m n ℝ) {B : ℝ} :
    B ≤ partialDiscrepancy A ↔
      ∀ z ∈ partialColorings n, B ≤ colorDiscrepancy A fun j => (z j : ℝ) := by
  unfold partialDiscrepancy
  rw [dite_eq_left (Fintype.card_pos (α := n)), Finset.le_inf'_iff]

theorem partialDiscrepancy_le_colorDiscrepancy (A : Matrix m n ℝ) {z : n → SignType}
    (hz : z ∈ partialColorings n) :
    partialDiscrepancy A ≤ colorDiscrepancy A fun j => (z j : ℝ) := by
  have : Nonempty n := partialColorings_nonempty_iff.mp ⟨z, hz⟩
  exact (le_partialDiscrepancy_iff A).mp le_rfl z hz

theorem partialDiscrepancy_of_isEmpty_left [IsEmpty m] (A : Matrix m n ℝ) :
    partialDiscrepancy A = 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact partialDiscrepancy_of_isEmpty_right A
  · apply le_antisymm
    · obtain ⟨z, hz⟩ := partialColorings_nonempty_iff.mpr ‹Nonempty n›
      refine (partialDiscrepancy_le_colorDiscrepancy A hz).trans ?_
      rw [colorDiscrepancy_le_iff]
      exact ⟨le_rfl, fun i => IsEmpty.elim ‹IsEmpty m› i⟩
    · exact partialDiscrepancy_nonneg A

theorem exists_partialColoring_eq_partialDiscrepancy [Nonempty n] (A : Matrix m n ℝ) :
    ∃ z ∈ partialColorings n, colorDiscrepancy A (fun j => (z j : ℝ)) = partialDiscrepancy A := by
  unfold partialDiscrepancy
  rw [dite_eq_left (Fintype.card_pos (α := n))]
  obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_inf'
    (partialColorings_nonempty_iff.mpr ‹Nonempty n›)
    (fun z => colorDiscrepancy A fun j => (z j : ℝ))
  exact ⟨z, hz, hzeq.symm⟩

theorem partialDiscrepancy_le_iff [Nonempty n] (A : Matrix m n ℝ) {B : ℝ} :
    partialDiscrepancy A ≤ B ↔
      ∃ z ∈ partialColorings n, 0 ≤ B ∧ ∀ i : m, |∑ j : n, A i j * (z j : ℝ)| ≤ B := by
  constructor
  · intro h
    obtain ⟨z, hz, hzeq⟩ := exists_partialColoring_eq_partialDiscrepancy A
    exact ⟨z, hz, (partialDiscrepancy_nonneg A).trans h,
      ((colorDiscrepancy_le_iff A _).mp (hzeq.le.trans h)).2⟩
  · rintro ⟨z, hz, hB, hi⟩
    exact (partialDiscrepancy_le_colorDiscrepancy A hz).trans
      ((colorDiscrepancy_le_iff A _).mpr ⟨hB, hi⟩)

/-- Partial discrepancy is at most ordinary discrepancy: `PDisc(A) ≤ Disc(A)`. -/
theorem partialDiscrepancy_le_matrixDiscrepancy (A : Matrix m n ℝ) :
    partialDiscrepancy A ≤ matrixDiscrepancy A := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [partialDiscrepancy_of_isEmpty_right]
    exact matrixDiscrepancy_nonneg A
  · obtain ⟨x, hx⟩ := exists_coloring_eq_matrixDiscrepancy A
    let z : n → SignType := fun j => if x j then SignType.pos else SignType.neg
    have hz : z ∈ partialColorings n := by
      rw [mem_partialColorings]
      have hcard : (Finset.univ.filter fun j => z j ≠ 0).card = Fintype.card n := by
        have hfil : (Finset.univ.filter fun j => z j ≠ 0) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ => by
            dsimp only [z]
            cases x j <;> decide
        rw [hfil, card_univ]
      rw [hcard]
      have := Fintype.card_pos (α := n)
      omega
    have hfun : (fun j => (z j : ℝ)) = (fun j => if x j then (1 : ℝ) else -1) := by
      funext j
      dsimp only [z]
      cases x j <;> simp
    calc partialDiscrepancy A
        ≤ colorDiscrepancy A (fun j => (z j : ℝ)) := partialDiscrepancy_le_colorDiscrepancy A hz
      _ = colorDiscrepancy A (fun j => if x j then 1 else -1) := by rw [hfun]
      _ = matrixDiscrepancy A := hx

private theorem partialDiscrepancy_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (A : Matrix m n ℝ) (f : m' → m) (e₂ : n' ≃ n) :
    partialDiscrepancy (A.submatrix f e₂) ≤ partialDiscrepancy A := by
  rcases isEmpty_or_nonempty n with _ | _
  · have : IsEmpty n' := e₂.isEmpty
    rw [partialDiscrepancy_of_isEmpty_right, partialDiscrepancy_of_isEmpty_right]
  · obtain ⟨z, hz, hzeq⟩ := exists_partialColoring_eq_partialDiscrepancy A
    have hz' : (z ∘ e₂) ∈ partialColorings n' := by
      rw [mem_partialColorings] at hz ⊢
      have hcard_eq : (Finset.univ.filter fun j' : n' => (z ∘ e₂) j' ≠ 0).card =
          (Finset.univ.filter fun j : n => z j ≠ 0).card :=
        Finset.card_bij (fun j' _ => e₂ j') (fun j' hj' => by simpa using hj')
          (fun _ _ _ _ h => e₂.injective h)
          (fun j hj => ⟨e₂.symm j, by simpa using hj, e₂.apply_symm_apply j⟩)
      rw [hcard_eq, Fintype.card_congr e₂]
      exact hz
    calc partialDiscrepancy (A.submatrix f e₂)
        ≤ colorDiscrepancy (A.submatrix f e₂) ((fun j => (z j : ℝ)) ∘ e₂) :=
          partialDiscrepancy_le_colorDiscrepancy _ hz'
      _ ≤ colorDiscrepancy A (fun j => (z j : ℝ)) :=
          colorDiscrepancy_submatrix_le A f e₂ _
      _ = partialDiscrepancy A := hzeq

/-- Restricting or reindexing rows cannot increase `partialDiscrepancy`. -/
theorem partialDiscrepancy_submatrix_rows_le {m' : Type*} [Fintype m'] (A : Matrix m n ℝ)
    (f : m' → m) :
    partialDiscrepancy (A.submatrix f id) ≤ partialDiscrepancy A :=
  partialDiscrepancy_submatrix_le A f (Equiv.refl n)

/-- Reindexing rows and columns by equivalences preserves `partialDiscrepancy`. -/
theorem partialDiscrepancy_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    partialDiscrepancy (A.submatrix e₁ e₂) = partialDiscrepancy A := by
  refine le_antisymm (partialDiscrepancy_submatrix_le A e₁ e₂) ?_
  have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  simpa only [hback] using
    partialDiscrepancy_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

theorem partialDiscrepancy_submatrix_le_hereditaryPartialDiscrepancy (A : Matrix m n ℝ)
    (J : Finset n) :
    partialDiscrepancy (A.submatrix id (Subtype.val : J → n)) ≤
      hereditaryPartialDiscrepancy A :=
  Finset.le_sup' (f := fun J : Finset n =>
    partialDiscrepancy (A.submatrix id (Subtype.val : J → n))) (mem_univ J)

theorem partialDiscrepancy_le_hereditaryPartialDiscrepancy (A : Matrix m n ℝ) :
    partialDiscrepancy A ≤ hereditaryPartialDiscrepancy A := by
  rw [← partialDiscrepancy_submatrix_equiv A (Equiv.refl m)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)]
  exact partialDiscrepancy_submatrix_le_hereditaryPartialDiscrepancy A Finset.univ

theorem hereditaryPartialDiscrepancy_nonneg (A : Matrix m n ℝ) :
    0 ≤ hereditaryPartialDiscrepancy A :=
  (partialDiscrepancy_nonneg A).trans (partialDiscrepancy_le_hereditaryPartialDiscrepancy A)

/-- Hereditary partial discrepancy is at most hereditary discrepancy:
`HerPDisc(A) ≤ HerDisc(A)` ([Vadhan2016, §5.1.2, eq. (5), p. 38]). -/
theorem hereditaryPartialDiscrepancy_le_hereditaryDiscrepancy (A : Matrix m n ℝ) :
    hereditaryPartialDiscrepancy A ≤ hereditaryDiscrepancy A := by
  unfold hereditaryPartialDiscrepancy
  exact Finset.sup'_le Finset.univ_nonempty _ fun J _ =>
    (partialDiscrepancy_le_matrixDiscrepancy _).trans
      (matrixDiscrepancy_submatrix_le_hereditaryDiscrepancy A J)

private theorem sum_subtype_erase {n α : Type*} [DecidableEq n] [AddCommMonoid α]
    {J : Finset n} {a : n} (ha : a ∈ J) (f : J → α) (g : ↥(J.erase a) → α)
    (hfg : ∀ (x : n) (hx : x ∈ J.erase a), f ⟨x, (mem_erase.mp hx).2⟩ = g ⟨x, hx⟩) :
    ∑ j : J, f j = f ⟨a, ha⟩ + ∑ j : ↥(J.erase a), g j := by
  let F : n → α := fun x => if hx : x ∈ J then f ⟨x, hx⟩ else 0
  have hJ : ∑ j : J, f j = ∑ x ∈ J, F x := by
    simpa [F] using Finset.sum_coe_sort J F
  have hE : ∑ j : ↥(J.erase a), g j = ∑ x ∈ J.erase a, F x := by
    rw [← Finset.sum_coe_sort (J.erase a) F]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [F, (mem_erase.mp j.property).2, hfg j.val j.property]
  rw [hJ, hE, ← Finset.add_sum_erase J F ha]
  simp [F, ha]

omit [Fintype n] in
/-- Deleting one column `a` from `J` reduces `PDisc(A_J)` by at most `1` whenever every entry of
column `a` has absolute value at most `1`. Used to pass from arbitrary subsets `J` to even-sized
subsets in [Vadhan2016, Theorem 5.9, p. 38]. -/
theorem partialDiscrepancy_submatrix_le_erase_add_one (A : Matrix m n ℝ)
    {J : Finset n} {a : n} (ha : a ∈ J) (hA : ∀ i, |A i a| ≤ 1) :
    partialDiscrepancy (A.submatrix id (Subtype.val : J → n)) ≤
      partialDiscrepancy (A.submatrix id (Subtype.val : ↥(J.erase a) → n)) + 1 := by
  have : Nonempty J := ⟨⟨a, ha⟩⟩
  set E : Finset n := J.erase a
  have hE_nn : 0 ≤ partialDiscrepancy (A.submatrix id (Subtype.val : E → n)) :=
    partialDiscrepancy_nonneg _
  rcases E.eq_empty_or_nonempty with hE | hE
  · have hJsing : J = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
      by_contra fun hxa => Finset.notMem_empty x (hE ▸ mem_erase.mpr ⟨hxa, hx⟩)⟩
    rw [partialDiscrepancy_le_iff]
    refine ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by
      have hfil : (Finset.univ.filter fun _ : J => (SignType.pos : SignType) ≠ 0) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => by decide
      rw [hfil, card_univ]
      have := Fintype.card_pos (α := J)
      omega), by linarith, fun i => ?_⟩
    have hsum : ∑ j : J, A i j.val * ((SignType.pos : SignType) : ℝ) = A i a := by
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        exact absurd (Subtype.ext (mem_singleton.mp (hJsing ▸ j.property))) hj
      · intro h
        exact absurd (mem_univ _) h
    simpa only [Matrix.submatrix_apply, id_eq, hsum] using (hA i).trans (by linarith)
  · have : Nonempty E := hE.to_subtype
    obtain ⟨z', hz', hz'eq⟩ := exists_partialColoring_eq_partialDiscrepancy
      (A.submatrix id (Subtype.val : E → n))
    let z : J → SignType := fun j =>
      if hj : j.val = a then SignType.pos else z' ⟨j.val, mem_erase.mpr ⟨hj, j.property⟩⟩
    have hz : z ∈ partialColorings J := by
      rw [mem_partialColorings] at hz' ⊢
      have hcard_nz : (Finset.univ.filter fun j : J => z j ≠ 0).card =
          1 + (Finset.univ.filter fun j : E => z' j ≠ 0).card := by
        simp only [Finset.card_filter]
        simpa only [z, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte] using
          sum_subtype_erase ha (fun j => if z j ≠ 0 then 1 else 0)
            (fun j => if z' j ≠ 0 then 1 else 0) fun x hx => by
              simp only [z, (mem_erase.mp hx).1, ↓reduceDIte]
      have hJcard : Fintype.card J = Fintype.card E + 1 := by
        simpa only [Fintype.card_coe] using (Finset.card_erase_add_one ha).symm
      omega
    rw [partialDiscrepancy_le_iff]
    refine ⟨z, hz, by linarith, fun i => ?_⟩
    have hsplit : ∑ j : J, A i j.val * (z j : ℝ) = A i a + ∑ j : E, A i j.val * (z' j : ℝ) := by
      have h1 := sum_subtype_erase ha (fun j => A i j.val * (z j : ℝ))
        (fun j => A i j.val * (z' j : ℝ)) fun x hx => by
          simp only [z, (mem_erase.mp hx).1, ↓reduceDIte]
      simpa [z] using h1
    have hrow' : |∑ j : E, A i j.val * (z' j : ℝ)| ≤
        partialDiscrepancy (A.submatrix id (Subtype.val : E → n)) := by
      rw [← hz'eq]
      simpa only [Matrix.submatrix_apply, id_eq] using
        abs_sum_mul_le_colorDiscrepancy (A.submatrix id (Subtype.val : E → n))
          (fun j => (z' j : ℝ)) i
    simpa only [Matrix.submatrix_apply, id_eq, hsplit] using
      (abs_add_le _ _).trans (by linarith [hA i, hrow'])

end BasicProperties

/-! ### 3. All-subsets lower bound -/

section AllSubsets

/-- If `n` is nonempty and the rows of `A : Matrix m n ℝ` realize every `{0, 1}` vector
`f : n → Bool`, then `|n| / 20 < PDisc(A)` ([Vadhan2016, §5.1.1, p. 35; Proposition 5.11(2)
proof, p. 39]). -/
theorem card_div_twenty_lt_partialDiscrepancy_of_forall_bool {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ)
    (hsurj : ∀ f : n → Bool, ∃ i : m, ∀ j : n, A i j = if f j then 1 else 0) :
    (Fintype.card n : ℝ) / 20 < partialDiscrepancy A := by
  obtain ⟨z, hz, hzeq⟩ := exists_partialColoring_eq_partialDiscrepancy A
  rw [← hzeq]
  rw [mem_partialColorings] at hz
  set P := Finset.univ.filter fun j : n => z j = SignType.pos
  set N := Finset.univ.filter fun j : n => z j = SignType.neg
  have hcard_pn : (Finset.univ.filter fun j : n => z j ≠ 0).card = P.card + N.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, P, N]
      cases z j <;> decide
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => absurd (h1.symm.trans h2) nofun
  have hbig : Fintype.card n < 20 * P.card ∨ Fintype.card n < 20 * N.card := by omega
  rcases hbig with hP | hN
  · obtain ⟨i, hi⟩ := hsurj (fun j => decide (z j = SignType.pos))
    have hsum : ∑ j : n, A i j * (z j : ℝ) = (P.card : ℝ) := by
      have hterm : ∀ j : n, A i j * (z j : ℝ) = if z j = SignType.pos then 1 else 0 := fun j => by
        rw [hi j]
        cases z j <;> simp
      simp only [hterm, Finset.sum_boole, P]
    have hle := abs_sum_mul_le_colorDiscrepancy A (fun j => (z j : ℝ)) i
    rw [hsum, abs_of_nonneg (Nat.cast_nonneg _)] at hle
    have hP' : (Fintype.card n : ℝ) < 20 * (P.card : ℝ) := by
      simpa [Nat.cast_mul] using Nat.cast_lt (α := ℝ).mpr hP
    linarith
  · obtain ⟨i, hi⟩ := hsurj (fun j => decide (z j = SignType.neg))
    have hsum : ∑ j : n, A i j * (z j : ℝ) = -(N.card : ℝ) := by
      have hterm : ∀ j : n, A i j * (z j : ℝ) = if z j = SignType.neg then -1 else 0 := fun j => by
        rw [hi j]
        cases z j <;> simp
      simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, N]
    have hle := abs_sum_mul_le_colorDiscrepancy A (fun j => (z j : ℝ)) i
    rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hle
    have hN' : (Fintype.card n : ℝ) < 20 * (N.card : ℝ) := by
      simpa [Nat.cast_mul] using Nat.cast_lt (α := ℝ).mpr hN
    linarith

end AllSubsets

/-! ### 4. Spectral lower bound (Vadhan 2016, Proposition 5.11(1)) -/

section Spectral

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Every vector `v` stretches by at least the smallest singular value of `A`. -/
private theorem singularValues_last_mul_norm_le [Nonempty n] (A : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) :
    Cslib.ForMathlib.Matrix.singularValues A
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ * ‖v‖ ≤
      ‖Matrix.toEuclideanLin A v‖ := by
  obtain ⟨W, hdim, hW⟩ := Cslib.ForMathlib.Matrix.exists_finrank_eq_le_norm_toEuclideanLin A
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [hdim, finrank_euclideanSpace]
    dsimp only
    have := Fintype.card_pos (α := n)
    omega)
  exact hW v (htop ▸ Submodule.mem_top)

/-- Sharper quadratic-form lower bound on `PDisc(A)`: for `[Nonempty n]` and `σ_min = σ_{|n|-1}(A)`,
`σ_min ^ 2 * |n| ≤ 10 * |m| * PDisc(A) ^ 2` (with strict `<` whenever `0 < σ_min`). -/
private theorem singularValues_last_sq_mul_card_lt [Nonempty n] (A : Matrix m n ℝ)
    (hσ : 0 < Cslib.ForMathlib.Matrix.singularValues A
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) :
    Cslib.ForMathlib.Matrix.singularValues A
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ^ 2 * (Fintype.card n : ℝ) <
      10 * (Fintype.card m : ℝ) * partialDiscrepancy A ^ 2 := by
  set σ := Cslib.ForMathlib.Matrix.singularValues A
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  obtain ⟨z, hz, hzeq⟩ := exists_partialColoring_eq_partialDiscrepancy A
  rw [mem_partialColorings] at hz
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun j => (z j : ℝ)
  have hv_sq : ‖v‖ ^ 2 = ((Finset.univ.filter fun j => z j ≠ 0).card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : n, ‖v.ofLp j‖ ^ 2 = if z j ≠ 0 then (1 : ℝ) else 0 := fun j => by
      dsimp only [v]
      cases z j <;> simp
    simp only [hterm, Finset.sum_boole]
  have hAv_sq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤
      (Fintype.card m : ℝ) * partialDiscrepancy A ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hzeq]
    simpa only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, v] using
      sum_sq_mulVec_le_card_mul_sq_colorDiscrepancy A (fun j => (z j : ℝ))
  have hstretch : σ ^ 2 * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A v‖ ^ 2 := by
    have h := singularValues_last_mul_norm_le A v
    have hsq := pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg v)) h 2
    rwa [mul_pow] at hsq
  have hzR : (Fintype.card n : ℝ) < 10 * ((Finset.univ.filter fun j => z j ≠ 0).card : ℝ) := by
    exact_mod_cast hz
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  nlinarith [hv_sq, hAv_sq, hstretch]

/-- **Sharper spectral lower bound on partial discrepancy, strict form** (strengthening
[Vadhan2016, §5.1.3, Proposition 5.11(1), printed p. 39 / PDF p. 40] by a factor of `√10` via
`‖z‖₂² = ‖z‖₁` for `z ∈ {0, ±1}^n`): for nonempty `n`, whenever the smallest singular value
`σ_min(A)` is positive (which forces `|n| ≤ |m|`, hence `m` nonempty),
`√(|n| / (10 |m|)) · σ_min(A) < PDisc(A)`. -/
theorem sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy [Nonempty n]
    (A : Matrix m n ℝ)
    (hσ : 0 < Cslib.ForMathlib.Matrix.singularValues A
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) :
    Real.sqrt ((Fintype.card n : ℝ) / (10 * Fintype.card m)) *
        Cslib.ForMathlib.Matrix.singularValues A
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ <
      partialDiscrepancy A := by
  set σ := Cslib.ForMathlib.Matrix.singularValues A
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hm_pos : 0 < Fintype.card m := by
    by_contra hm0
    have hle : Fintype.card m ≤ Fintype.card n - 1 := by omega
    have hzero := Cslib.ForMathlib.Matrix.singularValues_eq_zero_of_card_le A
      (k := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) hle
    exact hσ.ne' hzero
  have hmR : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm_pos
  have hlt := singularValues_last_sq_mul_card_lt A hσ
  have hsq_lt : (Real.sqrt ((Fintype.card n : ℝ) / (10 * Fintype.card m)) * σ) ^ 2 <
      partialDiscrepancy A ^ 2 := by
    have hsqrt : Real.sqrt ((Fintype.card n : ℝ) / (10 * Fintype.card m)) ^ 2 =
        (Fintype.card n : ℝ) / (10 * Fintype.card m) := Real.sq_sqrt (by positivity)
    rw [mul_pow, hsqrt, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * Fintype.card m)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (partialDiscrepancy_nonneg A) hsq_lt

/-- **Sharper spectral lower bound on partial discrepancy, non-strict form** (strengthening
[Vadhan2016, §5.1.3, Proposition 5.11(1), p. 39] by `√10`): for nonempty `m` and `n`,
`√(|n| / (10 |m|)) · σ_min(A) ≤ PDisc(A)`. -/
theorem sqrt_div_ten_mul_singularValues_le_partialDiscrepancy [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    Real.sqrt ((Fintype.card n : ℝ) / (10 * Fintype.card m)) *
        Cslib.ForMathlib.Matrix.singularValues A
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      partialDiscrepancy A := by
  -- Guard against `|m| = 0` (`x / 0 = 0` junk) in the statement; `hpos` provides `|m| > 0`.
  have _ : 0 < Fintype.card m := Fintype.card_pos
  rcases eq_or_lt_of_le (Cslib.ForMathlib.Matrix.singularValues_nonneg A
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) with h0 | hpos
  · rw [← h0, mul_zero]
    exact partialDiscrepancy_nonneg A
  · exact (sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy A hpos).le

private theorem one_tenth_mul_sqrt_div_le_sqrt_div_ten {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 10 : ℝ) * Real.sqrt (a / b) ≤ Real.sqrt (a / (10 * b)) := by
  have hsq : ((1 / 10 : ℝ) * Real.sqrt (a / b)) ^ 2 ≤ Real.sqrt (a / (10 * b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_mul_eq_div_div_swap]
    have hnn : 0 ≤ a / b := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) hsq

/-- **Spectral lower bound on partial discrepancy, printed constant**
([Vadhan2016, §5.1.3, Proposition 5.11(1), p. 39]): for nonempty `m` and `n`,
`(1 / 10) √(|n| / |m|) · σ_min(A) ≤ PDisc(A)`. -/
theorem singularValues_mul_sqrt_le_partialDiscrepancy [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    (1 / 10 : ℝ) * Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) *
        Cslib.ForMathlib.Matrix.singularValues A
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      partialDiscrepancy A :=
  (mul_le_mul_of_nonneg_right
      (one_tenth_mul_sqrt_div_le_sqrt_div_ten (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Cslib.ForMathlib.Matrix.singularValues_nonneg _ _)).trans
    (sqrt_div_ten_mul_singularValues_le_partialDiscrepancy A)

omit [Fintype n] in
/-- **Submatrix spectral lower bound on partial discrepancy, strict form** ([Vadhan2016, §5.1.3,
Proposition 5.11(1), printed p. 39 / PDF p. 40]): for nonempty `S : Finset n` and `T : Finset m`,
whenever `0 < σ_min(A_S^T)`, `(1 / 10) √(|S| / |T|) · σ_min(A_S^T) < PDisc(A_S)`. -/
theorem singularValues_submatrix_lt_partialDiscrepancy
    (A : Matrix m n ℝ) {S : Finset n} (hS : S.Nonempty) (T : Finset m)
    (hσ : 0 < Cslib.ForMathlib.Matrix.singularValues
      (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n))
      ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩) :
    (1 / 10 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
        Cslib.ForMathlib.Matrix.singularValues
          (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n))
          ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ <
      partialDiscrepancy (A.submatrix id (Subtype.val : S → n)) := by
  have : Nonempty S := hS.to_subtype
  have h1 := sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy
    (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n)) hσ
  have h2 : partialDiscrepancy (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n)) ≤
      partialDiscrepancy (A.submatrix id (Subtype.val : S → n)) := by
    simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using
      partialDiscrepancy_submatrix_rows_le (A.submatrix id (Subtype.val : S → n))
        (Subtype.val : T → m)
  have hmul := mul_le_mul_of_nonneg_right
    (one_tenth_mul_sqrt_div_le_sqrt_div_ten (Nat.cast_nonneg (Fintype.card S))
      (Nat.cast_nonneg (Fintype.card T))) hσ.le
  have hratio : (S.card : ℝ) / T.card = (Fintype.card S : ℝ) / Fintype.card T := by simp
  rw [hratio]
  exact (hmul.trans_lt h1).trans_le h2

omit [Fintype n] in
/-- **Submatrix spectral lower bound on partial discrepancy, non-strict form**
([Vadhan2016, §5.1.3, Proposition 5.11(1), p. 39]): for nonempty `S : Finset n` and nonempty
`T : Finset m`, `(1 / 10) √(|S| / |T|) · σ_min(A_S^T) ≤ PDisc(A_S)`. -/
theorem singularValues_submatrix_le_partialDiscrepancy
    (A : Matrix m n ℝ) {S : Finset n} (hS : S.Nonempty) {T : Finset m} (hT : T.Nonempty) :
    (1 / 10 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
        Cslib.ForMathlib.Matrix.singularValues
          (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n))
          ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ ≤
      partialDiscrepancy (A.submatrix id (Subtype.val : S → n)) := by
  -- Guard against `T = ∅` (`x / 0 = 0` junk) in the statement; `hpos` provides `T.Nonempty`.
  have _ := hT
  rcases eq_or_lt_of_le (Cslib.ForMathlib.Matrix.singularValues_nonneg
      (A.submatrix (Subtype.val : T → m) (Subtype.val : S → n))
      ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩)
    with h0 | hpos
  · rw [← h0, mul_zero]
    exact partialDiscrepancy_nonneg _
  · exact (singularValues_submatrix_lt_partialDiscrepancy A hS T hpos).le

end Spectral

section Witnesses

/-- Concrete `PDisc` and `HerPDisc` witness: the `2 × 2` identity matrix satisfies `PDisc(I₂) = 1`
and `1 ≤ HerPDisc(I₂)`. -/
private example :
    partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      (1 : ℝ) ≤ hereditaryPartialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hge : (1 : ℝ) ≤ partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [le_partialDiscrepancy_iff]
    intro z hz
    rw [mem_partialColorings] at hz
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter fun j : Fin 2 => z j ≠ 0).card by omega)
    have hle :=
      abs_sum_mul_le_colorDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun k => (z k : ℝ)) j
    have hsum : ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j k * (z k : ℝ) = (z j : ℝ) := by
      simp [Matrix.one_apply]
    rw [hsum] at hle
    cases hz' : z j
    · exact absurd hz' (Finset.mem_filter.mp hj).2
    · simpa [hz'] using hle
    · simpa [hz'] using hle
  have hle : partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
    rw [partialDiscrepancy_le_iff]
    refine ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by decide), zero_le_one, fun i => ?_⟩
    simp [Matrix.one_apply]
  exact ⟨le_antisymm hle hge, hge.trans (partialDiscrepancy_le_hereditaryPartialDiscrepancy _)⟩

/-- Concrete strict spectral witness on `I₂`: the sharper full-matrix bound
`sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy` holds strictly on `I₂`. -/
private example :
    Real.sqrt ((Fintype.card (Fin 2) : ℝ) / (10 * Fintype.card (Fin 2))) *
        Cslib.ForMathlib.Matrix.singularValues (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨Fintype.card (Fin 2) - 1, by decide⟩ <
      partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy _ ?_
  rw [Cslib.ForMathlib.Matrix.singularValues_eq]
  refine Real.sqrt_pos.mpr ?_
  have h1 := Cslib.ForMathlib.Matrix.eigenvalues_conjTranspose_mul_self_pos
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun v hv => by simpa using hv)
  simpa [Matrix.IsHermitian.eigenvalues] using
    h1 (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨Fintype.card (Fin 2) - 1, by decide⟩)

/-- Degenerate Proposition 5.11(1) boundary witness: on the nonempty zero matrix
`0 : Matrix (Fin 2) (Fin 2) ℝ`, both `σ_min(0)` and `PDisc(0)` equal `0`, so the non-strict bound
holds while strict inequality fails (`0 < σ_min` is sharp). -/
private example :
    Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ⟨Fintype.card (Fin 2) - 1, by decide⟩ = 0 ∧
      partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      ¬ (Real.sqrt ((Fintype.card (Fin 2) : ℝ) / (10 * Fintype.card (Fin 2))) *
          Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
            ⟨Fintype.card (Fin 2) - 1, by decide⟩ <
        partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hpd0 : partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    apply le_antisymm
    · rw [partialDiscrepancy_le_iff]
      exact ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by decide), le_rfl, fun _ => by simp⟩
    · exact partialDiscrepancy_nonneg _
  have hσ_eq : Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
      ⟨Fintype.card (Fin 2) - 1, by decide⟩ = 0 :=
    Cslib.ForMathlib.Matrix.singularValues_zero _
  refine ⟨hσ_eq, hpd0, ?_⟩
  rw [hσ_eq, hpd0]
  norm_num

/-- Concrete all-subsets witness (`card_div_twenty_lt_partialDiscrepancy_of_forall_bool`): the
`2 × 1` matrix with rows `[0]` and `[1]` realizes every Boolean row on `Fin 1`, yielding
`1 / 20 < PDisc(A)` and `PDisc(A) = 1`. -/
private example :
    let A : Matrix Bool (Fin 1) ℝ := Matrix.of fun b _ => if b then 1 else 0
    (1 / 20 : ℝ) < partialDiscrepancy A ∧ partialDiscrepancy A = 1 := by
  intro A
  have hlt : (1 / 20 : ℝ) < partialDiscrepancy A := by
    simpa only [Fintype.card_fin, Nat.cast_one] using
      card_div_twenty_lt_partialDiscrepancy_of_forall_bool A fun f =>
        ⟨f 0, fun j => by simp only [A, Matrix.of_apply, Fin.eq_zero j]⟩
  have hle : partialDiscrepancy A ≤ 1 := by
    rw [partialDiscrepancy_le_iff]
    refine ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by decide), zero_le_one, fun b => ?_⟩
    cases b <;> simp [A]
  have hge : 1 ≤ partialDiscrepancy A := by
    rw [le_partialDiscrepancy_iff]
    intro z hz
    rw [mem_partialColorings] at hz
    have hz0 : z 0 ≠ 0 := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (show 0 < (Finset.univ.filter fun j : Fin 1 => z j ≠ 0).card by omega)
      rw [Fin.eq_zero j] at hj
      exact (Finset.mem_filter.mp hj).2
    have hrow := abs_sum_mul_le_colorDiscrepancy A (fun j => (z j : ℝ)) true
    cases hz' : z 0
    · exact absurd hz' hz0
    · simpa [A, hz'] using hrow
    · simpa [A, hz'] using hrow
  exact ⟨hlt, le_antisymm hle hge⟩

end Witnesses

end Cslib.Combinatorics.Discrepancy
