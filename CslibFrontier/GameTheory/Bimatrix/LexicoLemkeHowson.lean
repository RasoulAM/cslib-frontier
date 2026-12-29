/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.IntegerTableau
public import CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegMulVec
import CslibFrontier.GameTheory.Bimatrix.RationalVertex
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic integer Lemke–Howson algorithm for arbitrary bimatrix games

This module implements the standalone Lemke–Howson complementary pivoting algorithm using exact
integer tableaux (`IntegerTableau`) and lexicographic perturbation ([vonStengel2007], Sections
3.5–3.6, eqs. (3.8)–(3.19), Exercise 3.10).

For a bimatrix game `(A, B)` with integer payoffs satisfying condition (3.5) of [vonStengel2007]
(nonnegative matrices with no zero column in `A` or `Bᵀ`), the best-response polytopes `(P, Q)` in
slack equality form (3.8) are `Bᵀ x + s = 1` (`lexLHMatP B`) and `r + A y = 1` (`lexLHMatQ A`),
with variables indexed by `Fin m ⊕ Fin n`. A basis pair `(S_P, S_Q)` is *completely labelled* when
`Disjoint S_P S_Q` (so every label in `Fin m ⊕ Fin n` is nonbasic in at least one tableau), and
*`k`-almost completely labelled* when `S_P ∩ S_Q ⊆ {k}`.

By exact involution of lexicographic pivoting (`IntegerTableau.IsValid.lexPivot_involutive`) and
boundedness of `(P, Q)` under (3.5), the lexicographic Lemke–Howson graph `lexGraph A B k` on
`k`-almost completely labelled lexicographically feasible basis pairs has degree `1` at completely
labelled nodes and degree `2` at all other nodes. This gives:

* **Odd parity for arbitrary (possibly degenerate) bimatrix games**: there is an odd number of
  non-origin lexicographically completely labelled basis pairs
  (`odd_ncard_lexCompletelyLabeled_ne_origin`).
* **Standalone executable algorithm with guaranteed termination**: starting from the artificial
  origin basis `(inr, inl)` and dropping any initial label `k : Fin m ⊕ Fin n`, `lexLHRun A B k`
  walks the unique non-backtracking path of `lexGraph A B k` without revisiting any node,
  terminates in at most `Nat.choose (m + n) n * Nat.choose (m + n) m + 1` pivots, and outputs an
  exact rational Nash equilibrium (`lexLHRun_isNash`).
* **Arbitrary integer and rational games**: `lexLHOfInt` shifts arbitrary integer payoffs positive,
  and `lexLHOfRat` clears denominators of arbitrary rational payoff matrices and shifts positive,
  computing an exact rational Nash equilibrium for every finite rational bimatrix game
  (`lexLHOfInt_isNash`, `lexLHOfRat_isNash`).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.lexLHMatP`, `lexLHMatQ`: equality-form matrices (3.8).
* `Cslib.GameTheory.BimatrixGame.IsLexFeasibleBasisP`, `IsLexFeasibleBasisQ`,
  `LexBasisAdjP`, `LexBasisAdjQ`, `LexNode`, `lexGraph`: lexicographic Lemke–Howson graph.
* `Cslib.GameTheory.BimatrixGame.lexLHTableaux`, `lexLHRun`, `lexLHOfInt`, `lexLHOfRat`:
  executable exact-integer lexicographic Lemke–Howson solvers.
* `Cslib.GameTheory.BimatrixGame.lexLHLoopImpl`: materialized compiler backend for `lexLHLoop`.

## Main results

* `Cslib.GameTheory.BimatrixGame.even_ncard_lexCompletelyLabeled`,
  `odd_ncard_lexCompletelyLabeled_ne_origin`: parity of lexicographically completely labelled basis
  pairs for arbitrary (possibly degenerate) bimatrix games under (3.5).
* `Cslib.GameTheory.BimatrixGame.lexLHLoop_eq_lexLHLoopImpl`: `@[csimp]` replacement routing
  `lexLHLoop` to the materialized backend `lexLHLoopImpl`.
* `Cslib.GameTheory.BimatrixGame.lexLHTableaux_spec`: guaranteed termination at a non-origin
  completely labelled tableau pair for any missing label `k`.
* `Cslib.GameTheory.BimatrixGame.lexLHRun_isNash`, `lexLHOfInt_isNash`, `lexLHOfRat_isNash`:
  soundness and termination producing an exact rational Nash equilibrium.

## References

* [C. E. Lemke and J. T. Howson, Jr., *Equilibrium points of bimatrix games*][LemkeHowson1964]
* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Sections 3.4–3.6 (pp. 61–66) and Exercise 3.10 (p. 78)
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Cslib.Algorithms.Lean.Simplex Finset Matrix

/-! ### Standard equality-form matrices (3.8) and boundedness under (3.5) -/

/-- Equality-form constraint matrix `[Bᵀ | I_n]` for `Bᵀ x + s = 1`
([vonStengel2007], eq. (3.8)). -/
@[expose] def lexLHMatP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℤ :=
  Matrix.fromCols Bᵀ 1

/-- Equality-form constraint matrix `[I_m | A]` for `r + A y = 1`
([vonStengel2007], eq. (3.8)). -/
@[expose] def lexLHMatQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin m ⊕ Fin n) ℤ :=
  Matrix.fromCols 1 A

@[simp]
theorem lexLHMatP_submatrix_inr {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) :
    (lexLHMatP B).submatrix id Sum.inr = 1 := by
  ext i j
  simp [lexLHMatP]

@[simp]
theorem lexLHMatQ_submatrix_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (lexLHMatQ A).submatrix id Sum.inl = 1 := by
  ext i j
  simp [lexLHMatQ]

/-- Under condition (3.5) for `Bᵀ` (`B ≥ 0` and every row of `B` has a positive entry),
the homogeneous cone `{z ≥ 0 | [Bᵀ | I] z = 0}` is trivial. -/
theorem eq_zero_of_lexLHMatP_mulVec_eq_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) {z : Fin m ⊕ Fin n → ℚ}
    (hz : ∀ l, 0 ≤ z l) (hAz : (lexLHMatP B).map (Int.cast : ℤ → ℚ) *ᵥ z = 0) : z = 0 := by
  refine Matrix.eq_zero_of_mulVec_nonpos_of_nonneg ?_ ?_ hz hAz.le
  · intro j l
    cases l with
    | inl i => simpa [lexLHMatP] using hBnn i j
    | inr j' => by_cases h : j = j' <;> simp [lexLHMatP, h]
  · rintro (i | j)
    · obtain ⟨j, hj⟩ := hBcol i
      exact ⟨j, by simpa [lexLHMatP] using hj⟩
    · exact ⟨j, by simp [lexLHMatP]⟩

/-- Under condition (3.5) for `A` (`A ≥ 0` and every column of `A` has a positive entry),
the homogeneous cone `{z ≥ 0 | [I | A] z = 0}` is trivial. -/
theorem eq_zero_of_lexLHMatQ_mulVec_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j) {z : Fin m ⊕ Fin n → ℚ}
    (hz : ∀ l, 0 ≤ z l) (hAz : (lexLHMatQ A).map (Int.cast : ℤ → ℚ) *ᵥ z = 0) : z = 0 := by
  refine Matrix.eq_zero_of_mulVec_nonpos_of_nonneg ?_ ?_ hz hAz.le
  · intro i l
    cases l with
    | inl i' => by_cases h : i = i' <;> simp [lexLHMatQ, h]
    | inr j => simpa [lexLHMatQ] using hAnn i j
  · rintro (i | j)
    · exact ⟨i, by simp [lexLHMatQ]⟩
    · obtain ⟨i, hi⟩ := hAcol j
      exact ⟨i, by simpa [lexLHMatQ] using hi⟩

/-! ### Basis-set invariance and lexicographic pivoting graph -/

private theorem basisSet_pivot {r : ℕ} {ι : Type*} [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) (pRow : Fin r) (enter : ι) :
    (T.pivot pRow enter).basisSet = insert enter (T.basisSet.erase (T.basis pRow)) := by
  ext x
  simp only [IntegerTableau.basisSet, IntegerTableau.pivot_basis, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hir : i = pRow
    · subst hir; simp at hi; exact Or.inl hi.symm
    · simp only [Function.update_of_ne hir] at hi
      exact Or.inr ⟨fun heq => hir (hT.basis_injective (hi.trans heq)), i, hi⟩
  · rintro (rfl | ⟨hne, i, hi⟩)
    · exact ⟨pRow, by simp⟩
    · have hir : i ≠ pRow := fun heq => hne (hi.symm.trans (congrArg T.basis heq))
      exact ⟨i, by simp [hir, hi]⟩

private theorem mem_basisSet_pivot_enter {r : ℕ} {ι : Type*} [DecidableEq ι]
    (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) :
    enter ∈ (T.pivot pRow enter).basisSet :=
  Finset.mem_image.2 ⟨pRow, Finset.mem_univ pRow, by simp [IntegerTableau.pivot_basis]⟩

private theorem basis_notMem_pivot {r : ℕ} {ι : Type*} [DecidableEq ι]
    {M : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι}
    (hT : T.IsValid M b) (row : Fin r) {enter : ι} (he : enter ∉ T.basisSet) :
    T.basis row ∉ (T.pivot row enter).basisSet := by
  rw [basisSet_pivot hT row enter]
  simp only [Finset.mem_insert, Finset.mem_erase, not_or]
  exact ⟨fun h => he (h ▸ Finset.mem_image_of_mem T.basis (Finset.mem_univ row)),
    fun h => h.1 rfl⟩

/-- `S` is a lexicographically feasible basis set for player 1's equality system `Bᵀ x + s = 1`. -/
def IsLexFeasibleBasisP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (S : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ T : IntegerTableau n (Fin m ⊕ Fin n),
    T.IsValid (lexLHMatP B) 1 ∧ T.IsLexFeasible Sum.inr ∧ T.basisSet = S

/-- `S` is a lexicographically feasible basis set for player 2's equality system `r + A y = 1`. -/
def IsLexFeasibleBasisQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (S : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ T : IntegerTableau m (Fin m ⊕ Fin n),
    T.IsValid (lexLHMatQ A) 1 ∧ T.IsLexFeasible Sum.inl ∧ T.basisSet = S

/-- Two lexicographically feasible basis sets of `P` are adjacent if one is obtained from the other
by a single lexicographic minimum-ratio pivot on some nonbasic variable. -/
def LexBasisAdjP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (S₁ S₂ : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ (T : IntegerTableau n (Fin m ⊕ Fin n)) (pRow : Fin n) (enter : Fin m ⊕ Fin n),
    T.IsValid (lexLHMatP B) 1 ∧ T.IsLexFeasible Sum.inr ∧ T.basisSet = S₁ ∧
      enter ∉ S₁ ∧ T.lexMinRatioRow? Sum.inr enter = some pRow ∧
      (T.pivot pRow enter).basisSet = S₂

/-- Two lexicographically feasible basis sets of `Q` are adjacent if one is obtained from the other
by a single lexicographic minimum-ratio pivot on some nonbasic variable. -/
def LexBasisAdjQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (S₁ S₂ : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ (T : IntegerTableau m (Fin m ⊕ Fin n)) (pRow : Fin m) (enter : Fin m ⊕ Fin n),
    T.IsValid (lexLHMatQ A) 1 ∧ T.IsLexFeasible Sum.inl ∧ T.basisSet = S₁ ∧
      enter ∉ S₁ ∧ T.lexMinRatioRow? Sum.inl enter = some pRow ∧
      (T.pivot pRow enter).basisSet = S₂

private theorem lexBasisAdj_symm_aux {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) {T : IntegerTableau r ι}
    (hT : T.IsValid A b) (hlex : T.IsLexFeasible slack) {pRow : Fin r} {enter : ι}
    (henter : enter ∉ T.basisSet) (hrow : T.lexMinRatioRow? slack enter = some pRow) :
    let T' := T.pivot pRow enter
    T'.IsValid A b ∧ T'.IsLexFeasible slack ∧ T.basis pRow ∉ T'.basisSet ∧
      T'.lexMinRatioRow? slack (T.basis pRow) = some pRow ∧
      (T'.pivot pRow (T.basis pRow)).basisSet = T.basisSet := by
  obtain ⟨hp, -⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  obtain ⟨hback, hinv⟩ := hT.lexPivot_involutive hslack hlex enter hrow
  exact ⟨hT.pivot pRow enter hp, hT.isLexFeasible_pivot hslack hlex enter hrow,
    basis_notMem_pivot hT pRow henter, hback, congrArg IntegerTableau.basisSet hinv⟩

theorem LexBasisAdjP.symm {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjP B S₁ S₂) : LexBasisAdjP B S₂ S₁ := by
  obtain ⟨T, pRow, enter, hT, hlex, rfl, henter, hrow, rfl⟩ := h
  obtain ⟨hT', hlex', hnotmem, hback, hset⟩ :=
    lexBasisAdj_symm_aux (lexLHMatP_submatrix_inr B) hT hlex henter hrow
  exact ⟨T.pivot pRow enter, pRow, T.basis pRow, hT', hlex', rfl, hnotmem, hback, hset⟩

theorem LexBasisAdjQ.symm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjQ A S₁ S₂) : LexBasisAdjQ A S₂ S₁ := by
  obtain ⟨T, pRow, enter, hT, hlex, rfl, henter, hrow, rfl⟩ := h
  obtain ⟨hT', hlex', hnotmem, hback, hset⟩ :=
    lexBasisAdj_symm_aux (lexLHMatQ_submatrix_inl A) hT hlex henter hrow
  exact ⟨T.pivot pRow enter, pRow, T.basis pRow, hT', hlex', rfl, hnotmem, hback, hset⟩

theorem LexBasisAdjP.ne {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjP B S₁ S₂) : S₁ ≠ S₂ := by
  obtain ⟨T, pRow, enter, -, -, rfl, henter, -, rfl⟩ := h
  exact fun heq => henter (heq ▸ mem_basisSet_pivot_enter T pRow enter)

theorem LexBasisAdjQ.ne {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjQ A S₁ S₂) : S₁ ≠ S₂ := by
  obtain ⟨T, pRow, enter, -, -, rfl, henter, -, rfl⟩ := h
  exact fun heq => henter (heq ▸ mem_basisSet_pivot_enter T pRow enter)

/-- Pivoting the same entering variable from two valid tableaux with the same basis set yields the
same new basis set and leaving variable. -/
private theorem pivot_basisSet_eq_of_basisSet_eq {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) {T₁ T₂ : IntegerTableau r ι}
    (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b) (hset : T₁.basisSet = T₂.basisSet)
    {enter : ι} {r₁ r₂ : Fin r}
    (hr₁ : T₁.lexMinRatioRow? slack enter = some r₁)
    (hr₂ : T₂.lexMinRatioRow? slack enter = some r₂) :
    T₁.basis r₁ = T₂.basis r₂ ∧
      (T₁.pivot r₁ enter).basisSet = (T₂.pivot r₂ enter).basisSet := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_comp_eq_of_range_subset (f := T₁.basis) h₂.basis_injective
    (by
      rintro _ ⟨i, rfl⟩
      have hx : T₂.basis i ∈ T₁.basisSet := by
        rw [hset]
        exact Finset.mem_image_of_mem T₂.basis (Finset.mem_univ i)
      simpa only [IntegerTableau.basisSet, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_range] using hx)
  have hmap := (h₁.lex_perm h₂ hslack π hπ.symm).2 enter
  rw [hr₁, hr₂] at hmap
  have hleave : T₁.basis r₁ = T₂.basis r₂ := (Option.some.inj hmap).symm
  refine ⟨hleave, ?_⟩
  rw [basisSet_pivot h₁ r₁ enter, basisSet_pivot h₂ r₂ enter, hset, hleave]

/-- A node of the lexicographic Lemke–Howson graph for missing label `k`: a pair of
lexicographically feasible basis sets `(basisP, basisQ)` with `basisP ∩ basisQ ⊆ {k}`
(equivalently, every label other than `k` is nonbasic in at least one tableau). -/
@[ext]
structure LexNode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) where
  /-- Basic variable set for player 1's equality system `Bᵀ x + s = 1`. -/
  basisP : Finset (Fin m ⊕ Fin n)
  /-- Basic variable set for player 2's equality system `r + A y = 1`. -/
  basisQ : Finset (Fin m ⊕ Fin n)
  /-- `basisP` is lexicographically feasible for `P`. -/
  isLexP : IsLexFeasibleBasisP B basisP
  /-- `basisQ` is lexicographically feasible for `Q`. -/
  isLexQ : IsLexFeasibleBasisQ A basisQ
  /-- Every label other than `k` is nonbasic in at least one tableau. -/
  almostCL : basisP ∩ basisQ ⊆ {k}

/-- A `LexNode` is completely labelled iff its basic variable sets are disjoint (every label in
`Fin m ⊕ Fin n` is nonbasic in at least one tableau). -/
@[expose] def LexNode.IsCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} (u : LexNode A B k) : Prop :=
  Disjoint u.basisP u.basisQ

/-- The artificial origin node `(inr, inl)` of the lexicographic Lemke–Howson graph. -/
def originLexNode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    LexNode A B k where
  basisP := Finset.univ.image Sum.inr
  basisQ := Finset.univ.image Sum.inl
  isLexP := ⟨IntegerTableau.init (lexLHMatP B) 1 Sum.inr,
    IntegerTableau.isValid_init (lexLHMatP_submatrix_inr B),
    IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr B) (fun _ => zero_le_one), rfl⟩
  isLexQ := ⟨IntegerTableau.init (lexLHMatQ A) 1 Sum.inl,
    IntegerTableau.isValid_init (lexLHMatQ_submatrix_inl A),
    IntegerTableau.isLexFeasible_init (lexLHMatQ_submatrix_inl A) (fun _ => zero_le_one), rfl⟩
  almostCL := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    exact absurd (hi.trans hj.symm) Sum.inl_ne_inr

theorem originLexNode_isCompletelyLabeled {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin m ⊕ Fin n) : (originLexNode A B k).IsCompletelyLabeled := by
  rw [LexNode.IsCompletelyLabeled, Finset.disjoint_left]
  intro x hxP hxQ
  simp only [originLexNode, Finset.mem_image, Finset.mem_univ, true_and] at hxP hxQ
  rcases hxP with ⟨j, rfl⟩
  rcases hxQ with ⟨i, hi⟩
  exact Sum.inl_ne_inr hi

/-- The lexicographic Lemke–Howson graph on `k`-almost completely labelled basis pairs
([vonStengel2007], Sections 3.4 and 3.6). -/
def lexGraph {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    SimpleGraph (LexNode A B k) where
  Adj u v :=
    (u.basisQ = v.basisQ ∧ LexBasisAdjP B u.basisP v.basisP) ∨
      (u.basisP = v.basisP ∧ LexBasisAdjQ A u.basisQ v.basisQ)
  symm := ⟨fun _ _ h => h.elim
    (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.2.ne rfl)⟩

theorem lexNode_card_basisP {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) : u.basisP.card = n := by
  obtain ⟨T, hT, -, hset⟩ := u.isLexP
  rw [← hset]
  exact hT.card_basisSet

theorem lexNode_card_basisQ {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) : u.basisQ.card = m := by
  obtain ⟨T, hT, -, hset⟩ := u.isLexQ
  rw [← hset]
  exact hT.card_basisSet

private theorem union_eq_univ_of_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    u.basisP ∪ u.basisQ = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint hcl, lexNode_card_basisP, lexNode_card_basisQ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]

/-- Upper bound on the total number of `LexNode`s: at most `choose (m + n) n * choose (m + n) m`. -/
theorem fintype_card_lexNode_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n)
    [Fintype (LexNode A B k)] :
    Fintype.card (LexNode A B k) ≤ Nat.choose (m + n) n * Nat.choose (m + n) m := by
  let f : LexNode A B k →
      ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n) ×
        ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m) :=
    fun u =>
      (⟨u.basisP, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, lexNode_card_basisP u⟩⟩,
       ⟨u.basisQ, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, lexNode_card_basisQ u⟩⟩)
  have hfinj : Function.Injective f := fun u v huv => by
    have h1 := congrArg (fun p => p.1.val) huv
    have h2 := congrArg (fun p => p.2.val) huv
    exact LexNode.ext h1 h2
  calc Fintype.card (LexNode A B k)
      ≤ Fintype.card (↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n) ×
          ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m)) :=
        Fintype.card_le_of_injective f hfinj
    _ = ((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n).card *
          ((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m).card := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    _ = Nat.choose (m + n) n * Nat.choose (m + n) m := by
        simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum]

/-- At a completely labelled node, `k` belongs to exactly one of `basisP` and `basisQ`. -/
private theorem mem_basisP_xor_basisQ_of_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    (k ∉ u.basisP ∧ k ∈ u.basisQ) ∨ (k ∈ u.basisP ∧ k ∉ u.basisQ) := by
  have hk : k ∈ u.basisP ∪ u.basisQ := union_eq_univ_of_cl hcl ▸ Finset.mem_univ k
  rcases Finset.mem_union.1 hk with hP | hQ
  · exact Or.inr ⟨hP, Finset.disjoint_left.1 hcl hP⟩
  · exact Or.inl ⟨Finset.disjoint_right.1 hcl hQ, hQ⟩

/-- At a non-completely-labelled node, `basisP ∩ basisQ = {k}` and there is a unique duplicate
label `l ∉ basisP ∪ basisQ` (with `l ≠ k`). -/
private theorem existsUnique_notMem_union_of_not_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hncl : ¬ u.IsCompletelyLabeled) :
    u.basisP ∩ u.basisQ = {k} ∧ ∃! l : Fin m ⊕ Fin n, l ∉ u.basisP ∧ l ∉ u.basisQ := by
  have hinter : u.basisP ∩ u.basisQ = {k} := by
    finset_card [u.almostCL, LexNode.IsCompletelyLabeled]
  have hcardSdiff : (Finset.univ \ (u.basisP ∪ u.basisQ)).card = 1 := by
    finset_card [lexNode_card_basisP u, lexNode_card_basisQ u,
      (by simp : Fintype.card (Fin m ⊕ Fin n) = m + n)]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hcardSdiff
  refine ⟨hinter, l, ?_, ?_⟩
  · have hmem : l ∈ Finset.univ \ (u.basisP ∪ u.basisQ) := hl ▸ Finset.mem_singleton_self l
    simpa [Finset.mem_sdiff, Finset.mem_union] using hmem
  · intro l' ⟨hl'P, hl'Q⟩
    have hmem : l' ∈ Finset.univ \ (u.basisP ∪ u.basisQ) := by
      simp [Finset.mem_sdiff, Finset.mem_union, hl'P, hl'Q]
    rw [hl, Finset.mem_singleton] at hmem
    exact hmem

/-- Exact entering-variable characterization of `lexGraph` edges: pivoting on `P` can only enter
`k` (when completely labelled with `k ∉ basisP`) or the unique duplicate label `l ∉ basisP ∪
basisQ`. -/
private theorem lexGraph_adj_enter {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u v : LexNode A B k} (hadj : (lexGraph A B k).Adj u v) :
    (u.basisQ = v.basisQ ∧ LexBasisAdjP B u.basisP v.basisP ∧
      ∃ enter, enter ∉ u.basisP ∧ (enter = k ∨ enter ∉ u.basisQ) ∧ enter ∈ v.basisP) ∨
    (u.basisP = v.basisP ∧ LexBasisAdjQ A u.basisQ v.basisQ ∧
      ∃ enter, enter ∉ u.basisQ ∧ (enter = k ∨ enter ∉ u.basisP) ∧ enter ∈ v.basisQ) := by
  have hok {S' other : Finset (Fin m ⊕ Fin n)} {enter : Fin m ⊕ Fin n}
      (halm : S' ∩ other ⊆ {k}) (hS' : enter ∈ S') : enter = k ∨ enter ∉ other :=
    (em (enter ∈ other)).imp
      (fun ho => Finset.mem_singleton.1 (halm (Finset.mem_inter.2 ⟨hS', ho⟩))) id
  rcases hadj with ⟨hQ, hAdj⟩ | ⟨hP, hAdj⟩
  · refine Or.inl ⟨hQ, hAdj, ?_⟩
    obtain ⟨T, pRow, enter, -, -, -, henter, -, hnext⟩ := hAdj
    have hmem : enter ∈ v.basisP := hnext ▸ mem_basisSet_pivot_enter T pRow enter
    exact ⟨enter, henter, hok (hQ ▸ v.almostCL) hmem, hmem⟩
  · refine Or.inr ⟨hP, hAdj, ?_⟩
    obtain ⟨T, pRow, enter, -, -, -, henter, -, hnext⟩ := hAdj
    have hmem : enter ∈ v.basisQ := hnext ▸ mem_basisSet_pivot_enter T pRow enter
    exact ⟨enter, henter, hok (hP ▸ Finset.inter_comm v.basisQ v.basisP ▸ v.almostCL) hmem, hmem⟩

private theorem almostCL_inter_pivot {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b)
    (pRow : Fin r) {enter k : ι} {S other : Finset ι} (hset : T.basisSet = S)
    (halmost : S ∩ other ⊆ {k}) (hok : enter = k ∨ enter ∉ other) :
    (T.pivot pRow enter).basisSet ∩ other ⊆ {k} := by
  intro x hx
  obtain ⟨hxP', hxQ⟩ := Finset.mem_inter.1 hx
  rw [basisSet_pivot hT pRow enter, hset] at hxP'
  rcases Finset.mem_insert.1 hxP' with rfl | hxE
  · exact Finset.mem_singleton.2 (hok.resolve_right fun h => h hxQ)
  · exact halmost (Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hxE).2, hxQ⟩)

/-- Single-tableau lexicographic pivot step: given a valid lexicographically feasible tableau `T`
with basis `S`, a partner basis `other` with `S ∩ other ⊆ {k}`, and a nonbasic entering variable
`enter ∉ S` with `enter = k ∨ enter ∉ other`, pivoting `enter` produces a row `pRow`, leaving
variable `leave = T.basis pRow`, and pivoted tableau `T'` preserving validity, lexicographic
feasibility, and the almost-completely-labelled invariant, and giving disjointness when `leave = k`
or `leave ∉ other` when `leave ≠ k`. -/
private theorem lexPivot_step {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : M.submatrix id slack = 1)
    (hbounded : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → M.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {T : IntegerTableau r ι} (hT : T.IsValid M b) (hlex : T.IsLexFeasible slack)
    {S other : Finset ι} {enter k : ι}
    (hset : T.basisSet = S) (henter : enter ∉ S)
    (halmost : S ∩ other ⊆ {k}) (hok : enter = k ∨ enter ∉ other) :
    ∃ pRow : Fin r,
      let leave := T.basis pRow
      let T' := T.pivot pRow enter
      T.lexMinRatioRow? slack enter = some pRow ∧
      T'.IsValid M b ∧ T'.IsLexFeasible slack ∧
      T'.basisSet ∩ other ⊆ {k} ∧
      leave ∉ T'.basisSet ∧
      (leave = k → Disjoint T'.basisSet other) ∧
      (leave ≠ k → leave ∉ other) := by
  obtain ⟨pRow, hrow⟩ := hT.exists_lexMinRatioRow?_of_bounded hslack hbounded (hset ▸ henter)
  obtain ⟨hp, -⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  have halmost' : (T.pivot pRow enter).basisSet ∩ other ⊆ {k} :=
    almostCL_inter_pivot hT pRow hset halmost hok
  have hnot' : T.basis pRow ∉ (T.pivot pRow enter).basisSet :=
    basis_notMem_pivot hT pRow (hset ▸ henter)
  refine ⟨pRow, hrow, hT.pivot pRow enter hp, hT.isLexFeasible_pivot hslack hlex enter hrow,
    halmost', hnot', fun hlk => ?_, fun hlk hmemO => ?_⟩
  · rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hnot' (hlk.symm ▸ (Finset.mem_singleton.1 (halmost' hx)) ▸ (Finset.mem_inter.1 hx).1)
  · have hmemS : T.basis pRow ∈ S :=
      hset ▸ Finset.mem_image_of_mem T.basis (Finset.mem_univ pRow)
    exact hlk (Finset.mem_singleton.1 (halmost (Finset.mem_inter.2 ⟨hmemS, hmemO⟩)))

/-- Parametric single-side lexicographic pivot existence and uniqueness: given a lexicographically
feasible basis set `S` and an entering nonbasic variable `enter ∉ S`, there is a unique basis set
`S'` reachable by a single lexicographic minimum-ratio pivot from `S` with `enter ∈ S'`, and it is
itself lexicographically feasible and preserves the almost-completely-labelled intersection
condition. -/
private theorem existsUnique_lexPivot_basisSet {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1)
    (hbounded : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → A.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {S other : Finset ι} {enter k : ι}
    (hS : ∃ T : IntegerTableau r ι, T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S)
    (henter : enter ∉ S) (halmost : S ∩ other ⊆ {k}) (hok : enter = k ∨ enter ∉ other) :
    ∃ S' : Finset ι,
      (∃ T : IntegerTableau r ι, T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S') ∧
      (S' ∩ other ⊆ {k}) ∧
      (∃ (T : IntegerTableau r ι) (pRow : Fin r) (e : ι),
        T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S ∧ e ∉ S ∧
        T.lexMinRatioRow? slack e = some pRow ∧ (T.pivot pRow e).basisSet = S') ∧
      enter ∈ S' ∧
      (∀ (S₂ : Finset ι) (T₂ : IntegerTableau r ι) (pRow₂ : Fin r) (e₂ : ι),
        T₂.IsValid A b → T₂.basisSet = S →
        T₂.lexMinRatioRow? slack e₂ = some pRow₂ →
        (T₂.pivot pRow₂ e₂).basisSet = S₂ → enter ∈ S₂ → S₂ = S') := by
  obtain ⟨T, hT, hlex, hset⟩ := hS
  obtain ⟨pRow, hrow, hT', hlex', halmost', -, -, -⟩ :=
    lexPivot_step hslack hbounded hT hlex hset henter halmost hok
  refine ⟨(T.pivot pRow enter).basisSet, ⟨T.pivot pRow enter, hT', hlex', rfl⟩, halmost',
    ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, rfl⟩, mem_basisSet_pivot_enter T pRow enter,
    fun S₂ T₂ pRow₂ e₂ hT₂ hset₂ hrow₂ hnext₂ henter₂ => ?_⟩
  rw [← hnext₂, basisSet_pivot hT₂ pRow₂ e₂, hset₂, Finset.mem_insert] at henter₂
  obtain rfl : enter = e₂ := henter₂.resolve_right fun h => henter (Finset.mem_erase.1 h).2
  have hnext_eq := (pivot_basisSet_eq_of_basisSet_eq hslack hT hT₂
    (hset.trans hset₂.symm) hrow hrow₂).2
  exact hnext₂.symm.trans hnext_eq.symm

/-- Constructing the unique `P`-neighbor of `u` when entering `enter ∉ u.basisP` with
`enter = k ∨ enter ∉ u.basisQ`. -/
private theorem existsUnique_adjP {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) {enter : Fin m ⊕ Fin n} (henter : enter ∉ u.basisP)
    (hok : enter = k ∨ enter ∉ u.basisQ) :
    ∃! v : LexNode A B k, u.basisQ = v.basisQ ∧ LexBasisAdjP B u.basisP v.basisP ∧
      enter ∈ v.basisP := by
  obtain ⟨S', hlex', halm', hadj', henter', huniq⟩ := existsUnique_lexPivot_basisSet
    (lexLHMatP_submatrix_inr B)
    (fun _ hz hAz => eq_zero_of_lexLHMatP_mulVec_eq_zero hBnn hBcol hz hAz)
    u.isLexP henter u.almostCL hok
  exact ⟨⟨S', u.basisQ, hlex', u.isLexQ, halm'⟩, ⟨rfl, hadj', henter'⟩,
    fun v ⟨hQ, ⟨T₂, pRow₂, e₂, hT₂, _, hset₂, _, hrow₂, hnext₂⟩, henterV⟩ =>
      LexNode.ext (huniq v.basisP T₂ pRow₂ e₂ hT₂ hset₂ hrow₂ hnext₂ henterV) hQ.symm⟩

/-- Constructing the unique `Q`-neighbor of `u` when entering `enter ∉ u.basisQ` with
`enter = k ∨ enter ∉ u.basisP`. -/
private theorem existsUnique_adjQ {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j) {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) {enter : Fin m ⊕ Fin n} (henter : enter ∉ u.basisQ)
    (hok : enter = k ∨ enter ∉ u.basisP) :
    ∃! v : LexNode A B k, u.basisP = v.basisP ∧ LexBasisAdjQ A u.basisQ v.basisQ ∧
      enter ∈ v.basisQ := by
  obtain ⟨S', hlex', halm', hadj', henter', huniq⟩ := existsUnique_lexPivot_basisSet
    (lexLHMatQ_submatrix_inl A)
    (fun _ hz hAz => eq_zero_of_lexLHMatQ_mulVec_eq_zero hAnn hAcol hz hAz)
    u.isLexQ henter (Finset.inter_comm u.basisQ u.basisP ▸ u.almostCL) hok
  exact ⟨⟨u.basisP, S', u.isLexP, hlex', Finset.inter_comm u.basisP S' ▸ halm'⟩,
    ⟨rfl, hadj', henter'⟩,
    fun v ⟨hP, ⟨T₂, pRow₂, e₂, hT₂, _, hset₂, _, hrow₂, hnext₂⟩, henterV⟩ =>
      LexNode.ext hP.symm (huniq v.basisQ T₂ pRow₂ e₂ hT₂ hset₂ hrow₂ hnext₂ henterV)⟩

/-- Under condition (3.5), every completely labelled node of `lexGraph A B k` has a unique
neighbor (degree `1`). -/
theorem existsUnique_adj_of_isCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    ∃! v : LexNode A B k, (lexGraph A B k).Adj u v := by
  have hunion : u.basisP ∪ u.basisQ = Finset.univ := union_eq_univ_of_cl hcl
  have hcl_enter : ∀ {S₁ S₂ S₁' : Finset (Fin m ⊕ Fin n)}, S₁ ∪ S₂ = Finset.univ →
      (∃ enter, enter ∉ S₁ ∧ (enter = k ∨ enter ∉ S₂) ∧ enter ∈ S₁') →
      k ∉ S₁ ∧ k ∈ S₁' := by
    rintro S₁ S₂ S₁' hu ⟨enter, h1, hok, h1'⟩
    have h2 : enter ∈ S₂ := (Finset.mem_union.1 (hu ▸ Finset.mem_univ enter)).resolve_left h1
    obtain rfl := hok.resolve_right (not_not.2 h2)
    exact ⟨h1, h1'⟩
  rcases mem_basisP_xor_basisQ_of_cl hcl with ⟨hkP, hkQ⟩ | ⟨hkP, hkQ⟩
  · obtain ⟨v₀, ⟨hQ₀, hAdj₀, -⟩, hv₀_uniq⟩ := existsUnique_adjP hBnn hBcol u hkP (Or.inl rfl)
    refine ⟨v₀, Or.inl ⟨hQ₀, hAdj₀⟩, fun v hv => ?_⟩
    rcases lexGraph_adj_enter hv with ⟨hQ, hAdj, hent⟩ | ⟨-, -, hent⟩
    · exact hv₀_uniq v ⟨hQ, hAdj, (hcl_enter hunion hent).2⟩
    · exact absurd hkQ (hcl_enter (Finset.union_comm u.basisP u.basisQ ▸ hunion) hent).1
  · obtain ⟨v₀, ⟨hP₀, hAdj₀, -⟩, hv₀_uniq⟩ := existsUnique_adjQ hAnn hAcol u hkQ (Or.inl rfl)
    refine ⟨v₀, Or.inr ⟨hP₀, hAdj₀⟩, fun v hv => ?_⟩
    rcases lexGraph_adj_enter hv with ⟨-, -, hent⟩ | ⟨hP, hAdj, hent⟩
    · exact absurd hkP (hcl_enter hunion hent).1
    · exact hv₀_uniq v ⟨hP, hAdj, (hcl_enter (Finset.union_comm u.basisP u.basisQ ▸ hunion) hent).2⟩

/-- Under condition (3.5), every non-completely-labelled node of `lexGraph A B k` has exactly two
distinct neighbors: one pivoting the unique duplicate label into `P` and one into `Q`. -/
theorem exists_two_adj_of_not_isCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hncl : ¬ u.IsCompletelyLabeled) :
    ∃ v₁ v₂ : LexNode A B k, v₁ ≠ v₂ ∧
      ∀ v : LexNode A B k, (lexGraph A B k).Adj u v ↔ v = v₁ ∨ v = v₂ := by
  obtain ⟨hinter, l, ⟨hlP, hlQ⟩, hl_uniq⟩ := existsUnique_notMem_union_of_not_cl hncl
  have hkP : k ∈ u.basisP := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self k)).1
  have hkQ : k ∈ u.basisQ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self k)).2
  obtain ⟨v₁, ⟨hQ₁, hAdj₁, -⟩, hv₁_uniq⟩ := existsUnique_adjP hBnn hBcol u hlP (Or.inr hlQ)
  obtain ⟨v₂, ⟨hP₂, hAdj₂, -⟩, hv₂_uniq⟩ := existsUnique_adjQ hAnn hAcol u hlQ (Or.inr hlP)
  have hne : v₁ ≠ v₂ := fun heq => hAdj₁.ne (heq ▸ hP₂)
  refine ⟨v₁, v₂, hne, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rcases lexGraph_adj_enter hv with ⟨hQ, hAdj, enter, heP, hok, heV⟩ |
        ⟨hP, hAdj, enter, heQ, hok, heV⟩
    · have hent_eq : enter = l := hl_uniq enter ⟨heP, hok.resolve_left fun h => heP (h ▸ hkP)⟩
      exact Or.inl (hv₁_uniq v ⟨hQ, hAdj, hent_eq ▸ heV⟩)
    · have hent_eq : enter = l := hl_uniq enter ⟨hok.resolve_left fun h => heQ (h ▸ hkQ), heQ⟩
      exact Or.inr (hv₂_uniq v ⟨hP, hAdj, hent_eq ▸ heV⟩)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hQ₁, hAdj₁⟩
    · exact Or.inr ⟨hP₂, hAdj₂⟩

/-- **Parity of lexicographically completely labelled basis pairs** ([vonStengel2007], Sections 3.4
and 3.6): for any bimatrix game satisfying (3.5) (without assuming nondegeneracy), the number of
lexicographically feasible completely labelled basis pairs is even. -/
theorem even_ncard_lexCompletelyLabeled {m n : ℕ} [NeZero (m + n)]
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) :
    Even {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2}.ncard := by
  classical
  obtain ⟨k⟩ : Nonempty (Fin m ⊕ Fin n) := Fintype.card_pos_iff.1 (by simp [NeZero.pos])
  have : Finite (LexNode A B k) :=
    Finite.of_injective (fun u : LexNode A B k => (u.basisP, u.basisQ))
      (fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := Fintype.ofFinite (LexNode A B k)
  have heven := (lexGraph A B k).even_card_odd_degree_vertices
  have hodd :
      (Finset.univ.filter fun u : LexNode A B k => Odd ((lexGraph A B k).degree u)) =
        Finset.univ.filter fun u : LexNode A B k => u.IsCompletelyLabeled := by
    refine Finset.filter_congr fun u _ => ?_
    by_cases hcl : u.IsCompletelyLabeled
    · obtain ⟨v₀, hv₀, hv₀_uniq⟩ :=
        existsUnique_adj_of_isCompletelyLabeled hAnn hAcol hBnn hBcol hcl
      have hnb : (lexGraph A B k).neighborFinset u = {v₀} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hv₀_uniq v, fun h => h ▸ hv₀⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
      simp [hcl]
    · obtain ⟨v₁, v₂, hne, hiff⟩ :=
        exists_two_adj_of_not_isCompletelyLabeled hAnn hAcol hBnn hBcol hcl
      have hnb : (lexGraph A B k).neighborFinset u = {v₁, v₂} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact hiff v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
      simp [hcl]
  rw [hodd, ← Set.ncard_coe_finset] at heven
  let toProd : LexNode A B k → Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) :=
    fun u => (u.basisP, u.basisQ)
  have hinj : Function.Injective toProd :=
    fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Set.ncard_image_of_injective _ hinj] at heven
  convert heven using 2
  ext ⟨S₁, S₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and, toProd, Prod.mk.injEq]
  constructor
  · rintro ⟨hP, hQ, hdisj⟩
    refine ⟨⟨S₁, S₂, hP, hQ, ?_⟩, hdisj, rfl, rfl⟩
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]
    exact Finset.empty_subset _
  · rintro ⟨u, hdisj, rfl, rfl⟩
    exact ⟨u.isLexP, u.isLexQ, hdisj⟩

/-- **Odd number of non-origin lexicographically completely labelled basis pairs** for any
(possibly degenerate) bimatrix game satisfying (3.5). -/
theorem odd_ncard_lexCompletelyLabeled_ne_origin {m n : ℕ} [NeZero (m + n)]
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) :
    Odd {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2 ∧
      p ≠ (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)}.ncard := by
  let p₀ : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) :=
    (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)
  let S := {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
    IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2}
  let S' := {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
    IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2 ∧ p ≠ p₀}
  obtain ⟨k⟩ : Nonempty (Fin m ⊕ Fin n) := Fintype.card_pos_iff.1 (by simp [NeZero.pos])
  have hp₀ : p₀ ∈ S :=
    ⟨(originLexNode A B k).isLexP, (originLexNode A B k).isLexQ,
      originLexNode_isCompletelyLabeled A B k⟩
  have heq : S = insert p₀ S' := by
    ext p
    simp only [S, S', Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp => (eq_or_ne p p₀).imp id fun h => ⟨hp.1, hp.2.1, hp.2.2, h⟩,
      fun h => h.elim (· ▸ hp₀) fun hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩
  have hnotmem : p₀ ∉ S' := fun h => h.2.2.2 rfl
  have heven : Even S.ncard := even_ncard_lexCompletelyLabeled hAnn hAcol hBnn hBcol
  rw [heq, Set.ncard_insert_of_notMem hnotmem (Set.toFinite S'),
    Nat.even_add_one, Nat.not_even_iff_odd] at heven
  exact heven

/-! ### Standalone executable lexicographic Lemke–Howson solver -/

/-- Fuel-bounded inner loop of the lexicographic integer Lemke–Howson algorithm
([vonStengel2007], Algorithm 3.6 with Sections 3.5–3.6). `side = false` pivots in `P`;
`side = true` pivots in `Q`. Terminates as soon as the initial missing label `k` leaves a basis. -/
@[expose] def lexLHLoop {m n : ℕ} (k : Fin m ⊕ Fin n) :
    ℕ → IntegerTableau n (Fin m ⊕ Fin n) → IntegerTableau m (Fin m ⊕ Fin n) →
    Bool → Fin m ⊕ Fin n →
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n))
  | 0, _, _, _, _ => none
  | fuel + 1, tabP, tabQ, false, enter =>
    match tabP.lexMinRatioRow? Sum.inr enter with
    | none => none
    | some pRow =>
      let leave := tabP.basis pRow
      let tabP' := tabP.pivot pRow enter
      if leave = k then some (tabP', tabQ)
      else lexLHLoop k fuel tabP' tabQ true leave
  | fuel + 1, tabP, tabQ, true, enter =>
    match tabQ.lexMinRatioRow? Sum.inl enter with
    | none => none
    | some pRow =>
      let leave := tabQ.basis pRow
      let tabQ' := tabQ.pivot pRow enter
      if leave = k then some (tabP, tabQ')
      else lexLHLoop k fuel tabP tabQ' false leave

/-- Tabulate an `IntegerTableau` over `Fin m ⊕ Fin n` into flat `Vector` buffers so subsequent
entry lookups take `O(1)` time without traversing nested pivot closures. -/
private def materializeTableau {r m n : ℕ}
    (T : IntegerTableau r (Fin m ⊕ Fin n)) : IntegerTableau r (Fin m ⊕ Fin n) :=
  let basisVec : Vector (Fin m ⊕ Fin n) r := Vector.ofFn T.basis
  let rhsVec : Vector ℤ r := Vector.ofFn T.rhs
  let matL : Vector ℤ (m * r) := Vector.ofFn fun idx =>
    let hm : 0 < m := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt)
    T.mat ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩ (.inl ⟨idx.val % m, Nat.mod_lt _ hm⟩)
  let matR : Vector ℤ (n * r) := Vector.ofFn fun idx =>
    let hn : 0 < n := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt)
    T.mat ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ (.inr ⟨idx.val % n, Nat.mod_lt _ hn⟩)
  { basis := fun i => basisVec[i.val]
    mat := fun i j =>
      match j with
      | .inl a => matL[m * i.val + a.val]'(
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) (Nat.mul_le_mul_left m i.isLt))
      | .inr b => matR[n * i.val + b.val]'(
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) (Nat.mul_le_mul_left n i.isLt))
    rhs := fun i => rhsVec[i.val]
    detVal := T.detVal }

private theorem materializeTableau_eq {r m n : ℕ}
    (T : IntegerTableau r (Fin m ⊕ Fin n)) :
    materializeTableau T = T := by
  apply IntegerTableau.ext
  · funext i
    simp only [materializeTableau, Vector.getElem_ofFn, Fin.eta]
  · ext i j
    cases j with
    | inl a =>
      have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
      simp only [materializeTableau, Vector.getElem_ofFn, Nat.mul_add_div hm,
        Nat.div_eq_of_lt a.isLt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt, Fin.eta]
    | inr b =>
      have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
      simp only [materializeTableau, Vector.getElem_ofFn, Nat.mul_add_div hn,
        Nat.div_eq_of_lt b.isLt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Fin.eta]
  · funext i
    simp only [materializeTableau, Vector.getElem_ofFn, Fin.eta]
  · rfl

private def lexLHLoopAux {m n : ℕ} (k : Fin m ⊕ Fin n) :
    ℕ → IntegerTableau n (Fin m ⊕ Fin n) → IntegerTableau m (Fin m ⊕ Fin n) →
    Bool → Fin m ⊕ Fin n →
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n))
  | 0, _, _, _, _ => none
  | fuel + 1, tabP, tabQ, false, enter =>
    match tabP.lexMinRatioRow? Sum.inr enter with
    | none => none
    | some pRow =>
      let leave := tabP.basis pRow
      let tabP' := materializeTableau (tabP.pivot pRow enter)
      if leave = k then some (tabP', tabQ)
      else lexLHLoopAux k fuel tabP' tabQ true leave
  | fuel + 1, tabP, tabQ, true, enter =>
    match tabQ.lexMinRatioRow? Sum.inl enter with
    | none => none
    | some pRow =>
      let leave := tabQ.basis pRow
      let tabQ' := materializeTableau (tabQ.pivot pRow enter)
      if leave = k then some (tabP, tabQ')
      else lexLHLoopAux k fuel tabP tabQ' false leave

/-- Materialized compiler implementation of `lexLHLoop`: tabulates both tableaux at entry and
after each pivot into flat `Vector` buffers so compiled runs avoid exponential pivot closure
blowup while leaving kernel reduction of `lexLHLoop` unchanged. -/
def lexLHLoopImpl {m n : ℕ} (k : Fin m ⊕ Fin n) (fuel : ℕ)
    (tabP : IntegerTableau n (Fin m ⊕ Fin n)) (tabQ : IntegerTableau m (Fin m ⊕ Fin n))
    (side : Bool) (enter : Fin m ⊕ Fin n) :
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n)) :=
  if fuel = 0 then none
  else lexLHLoopAux k fuel (materializeTableau tabP) (materializeTableau tabQ) side enter

/-- Compiled code replaces `lexLHLoop` with `lexLHLoopImpl`, materializing both tableaux on entry
and after every pivot while preserving the exact specification of `lexLHLoop`. -/
@[csimp] theorem lexLHLoop_eq_lexLHLoopImpl : @lexLHLoop = @lexLHLoopImpl := by
  funext m n k fuel tabP tabQ side enter
  have haux : ∀ (f : ℕ) (tP : IntegerTableau n (Fin m ⊕ Fin n))
      (tQ : IntegerTableau m (Fin m ⊕ Fin n)) (s : Bool) (e : Fin m ⊕ Fin n),
      lexLHLoopAux k f tP tQ s e = lexLHLoop k f tP tQ s e := by
    intro f
    induction f with
    | zero =>
      intro _ _ _ _
      rfl
    | succ f ih =>
      intro tP tQ s e
      cases s <;> simp only [lexLHLoopAux, lexLHLoop]
      · cases tP.lexMinRatioRow? Sum.inr e with
        | none => rfl
        | some pRow =>
          dsimp only
          rw [materializeTableau_eq]
          split_ifs
          · rfl
          · exact ih _ _ _ _
      · cases tQ.lexMinRatioRow? Sum.inl e with
        | none => rfl
        | some pRow =>
          dsimp only
          rw [materializeTableau_eq]
          split_ifs
          · rfl
          · exact ih _ _ _ _
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [lexLHLoopImpl, Nat.add_one_ne_zero, ↓reduceIte, haux, materializeTableau_eq]

/-- Run lexicographic integer Lemke–Howson from the artificial origin `(0, 0)` with missing label
`k`, returning the terminal completely labelled integer tableau pair. -/
@[expose] def lexLHTableaux {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n)) :=
  let tabP₀ := IntegerTableau.init (lexLHMatP B) 1 Sum.inr
  let tabQ₀ := IntegerTableau.init (lexLHMatQ A) 1 Sum.inl
  let fuel := Nat.choose (m + n) n * Nat.choose (m + n) m + 1
  let side₀ := match k with | .inl _ => false | .inr _ => true
  lexLHLoop k fuel tabP₀ tabQ₀ side₀ k

/-- Extract normalized rational mixed strategies `(x / ∑ x, y / ∑ y)` from a terminal tableau
pair `(tabP, tabQ)`. -/
@[expose] def extractRatStrategies {m n : ℕ}
    (p : IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n)) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let x : Fin m → ℚ := fun i => p.1.basicSolRat (.inl i)
  let y : Fin n → ℚ := fun j => p.2.basicSolRat (.inr j)
  let sx : ℚ := ∑ i : Fin m, x i
  let sy : ℚ := ∑ j : Fin n, y j
  (fun i => x i / sx, fun j => y j / sy)

/-- Standalone executable lexicographic integer Lemke–Howson algorithm for integer payoff matrices
`(A, B)` satisfying condition (3.5) and any missing label `k`. -/
@[expose] def lexLHRun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  (lexLHTableaux A B k).map extractRatStrategies

/-- A non-backtracking walk in a graph starting from a degree-1 vertex whose interior vertices
have at most two neighbors (namely their predecessor and successor) visits no vertex twice. -/
private theorem nodup_nonbacktracking_walk {V : Type*} (G : SimpleGraph V) (w : List V)
    (hw_ne : w ≠ [])
    (hhead_deg1 : ∀ u, G.Adj (w.head hw_ne) u → ∀ v, G.Adj (w.head hw_ne) v → u = v)
    (hint_deg2 : ∀ i (hi : i + 1 < w.length), 0 < i →
      ∀ u, G.Adj w[i] u → u = w[i - 1] ∨ u = w[i + 1])
    (hadj : ∀ i (hi : i + 1 < w.length), G.Adj w[i] w[i + 1])
    (hnb : ∀ i (hi : i + 2 < w.length), w[i] ≠ w[i + 2]) :
    w.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  by_contra hne
  have hex : ∃ j : ℕ, ∃ hjl : j < w.length, ∃ i : ℕ, ∃ hil : i < j,
      w[i]'(Nat.lt_trans hil hjl) = w[j] := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨b.val, b.isLt, a.val, hlt, hab⟩
    · exact (hne (Fin.ext heq)).elim
    · exact ⟨a.val, a.isLt, b.val, hgt, hab.symm⟩
  classical
  let j₀ := Nat.find hex
  obtain ⟨hj₀_lt, i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex
  have hmin : ∀ j < j₀, ∀ (hjl : j < w.length) i (hil : i < j),
      w[i]'(Nat.lt_trans hil hjl) ≠ w[j] := by
    intro j hj hjl i hil heq
    exact Nat.find_min hex hj ⟨hjl, i, hil, heq⟩
  have hj₀_ge2 : 2 ≤ j₀ := by
    by_contra hlt2
    have hj1 : j₀ = 1 := by omega
    have hi0 : i₀ = 0 := by omega
    have hadj0 := hadj 0 (by omega)
    have hEq : w[0]'(by omega) = w[1]'(by omega) := by
      calc w[0]'(by omega) = w[i₀]'(by omega) := by congr 1; omega
        _ = w[j₀]'hj₀_lt := hi₀_eq
        _ = w[1]'(by omega) := by congr 1
    exact G.ne_of_adj hadj0 hEq
  have hadj_prev : G.Adj w[j₀ - 1] w[j₀] := by
    have h := hadj (j₀ - 1) (by omega)
    convert h using 2; omega
  have hadj_symm : G.Adj w[i₀] w[j₀ - 1] := hi₀_eq ▸ hadj_prev.symm
  by_cases hi0 : i₀ = 0
  · subst hi0
    have hhead : w.head hw_ne = w[0] := List.head_eq_getElem hw_ne
    have h1 : G.Adj (w.head hw_ne) w[1] := hhead ▸ hadj 0 (by omega)
    have h2 : G.Adj (w.head hw_ne) w[j₀ - 1] := hhead ▸ hadj_symm
    have heq1 : w[j₀ - 1] = w[1] := hhead_deg1 _ h2 _ h1
    by_cases hj2 : j₀ = 2
    · exact hnb 0 (by omega) (hi₀_eq.trans (by congr 1))
    · exact hmin (j₀ - 1) (by omega) (by omega) 1 (by omega) heq1.symm
  · have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero hi0
    have hcase := hint_deg2 i₀ (by omega) hi₀_pos w[j₀ - 1] hadj_symm
    rcases hcase with hprev | hnext
    · exact hmin (j₀ - 1) (by omega) (by omega) (i₀ - 1) (by omega) hprev.symm
    · by_cases hj_eq : j₀ = i₀ + 2
      · exact hnb i₀ (by omega) (hi₀_eq.trans (by congr 1))
      · by_cases hlt' : i₀ + 1 < j₀ - 1
        · exact hmin (j₀ - 1) (by omega) (by omega) (i₀ + 1) hlt' hnext.symm
        · have hj1 : j₀ = i₀ + 1 := by omega
          have hadj_i := hadj i₀ (by omega)
          exact G.ne_of_adj hadj_i (hi₀_eq.trans (by congr 1))

/-- Walk invariant for a reversed prefix `hist` of the lexicographic Lemke–Howson path starting at
`originLexNode A B k` and currently at `u`. -/
private structure LexWalkInv {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n)
    (u : LexNode A B k) (hist : List (LexNode A B k)) : Prop where
  ne_nil : hist ≠ []
  start_eq : hist.reverse.head (List.reverse_ne_nil_iff.2 ne_nil) = originLexNode A B k
  head_eq : hist.head ne_nil = u
  adj : ∀ i (hi : i + 1 < hist.reverse.length),
    (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i + 1]
  nonback : ∀ i (hi : i + 2 < hist.reverse.length),
    hist.reverse[i] ≠ hist.reverse[i + 2]
  interior_ncl : ∀ i (hi : i + 1 < hist.reverse.length), 0 < i →
    ¬ hist.reverse[i].IsCompletelyLabeled

private theorem LexWalkInv.nodup {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} {hist : List (LexNode A B k)}
    (hw : LexWalkInv A B k u hist) : hist.reverse.Nodup := by
  refine nodup_nonbacktracking_walk (lexGraph A B k) hist.reverse
    (List.reverse_ne_nil_iff.2 hw.ne_nil) ?_ ?_ hw.adj hw.nonback
  · rw [hw.start_eq]
    intro x hx y hy
    obtain ⟨v₀, -, hv₀⟩ := existsUnique_adj_of_isCompletelyLabeled hAnn hAcol hBnn hBcol
      (originLexNode_isCompletelyLabeled A B k)
    exact (hv₀ x hx).trans (hv₀ y hy).symm
  · intro i hi hi_pos w hwu
    have hncl_i := hw.interior_ncl i hi hi_pos
    obtain ⟨v₁, v₂, -, hiff⟩ :=
      exists_two_adj_of_not_isCompletelyLabeled hAnn hAcol hBnn hBcol hncl_i
    have hprev_adj : (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i - 1] := by
      have h := hw.adj (i - 1) (by omega)
      convert h.symm using 2; omega
    have hnext_adj : (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i + 1] := hw.adj i hi
    have hpn_ne : hist.reverse[i - 1] ≠ hist.reverse[i + 1] := by
      have h := hw.nonback (i - 1) (by omega)
      convert h using 2; omega
    rcases (hiff _).1 hprev_adj with hp | hp <;>
      rcases (hiff _).1 hnext_adj with hn | hn
    · exact (hpn_ne (hp.trans hn.symm)).elim
    · exact ((hiff w).1 hwu).imp (·.trans hp.symm) (·.trans hn.symm)
    · exact ((hiff w).1 hwu).symm.imp (·.trans hp.symm) (·.trans hn.symm)
    · exact (hpn_ne (hp.trans hn.symm)).elim

/-- Extending a `LexWalkInv` by a forward step `u' ≠ prev` preserves `LexWalkInv` and shows
`u' ≠ originLexNode A B k`. -/
private theorem LexWalkInv.extend {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u u' : LexNode A B k} {hist : List (LexNode A B k)}
    (hw : LexWalkInv A B k u hist) (hadj_uu' : (lexGraph A B k).Adj u u')
    (hprev_ne : ∀ prev, hist.tail.head? = some prev → prev ≠ u')
    (hu_ncl : hist.length ≠ 1 → ¬ u.IsCompletelyLabeled) :
    LexWalkInv A B k u' (u' :: hist) ∧ u' ≠ originLexNode A B k := by
  have hlast_eq :
      hist.reverse[hist.reverse.length - 1]'(by simp [List.length_pos_iff.2 hw.ne_nil]) = u := by
    have h1 := List.getLast_eq_getElem (List.reverse_ne_nil_iff.2 hw.ne_nil)
    rw [← h1, List.getLast_reverse]
    exact hw.head_eq
  have hget_last : ∀ i (hi : i < hist.reverse.length), i + 1 = hist.reverse.length →
      hist.reverse[i] = u := fun i _ heq => by
    convert hlast_eq using 2
    omega
  have hrev_cons : (u' :: hist).reverse = hist.reverse ++ [u'] := List.reverse_cons
  have hstart' : (u' :: hist).reverse.head (by simp) = originLexNode A B k := by
    simp only [hrev_cons]
    rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.2 hw.ne_nil)]
    exact hw.start_eq
  have hadj' : ∀ i (hi : i + 1 < (u' :: hist).reverse.length),
      (lexGraph A B k).Adj (u' :: hist).reverse[i] (u' :: hist).reverse[i + 1] := by
    intro i hi
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    by_cases hilt : i + 1 < hist.reverse.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
      exact hw.adj i hilt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx0 : i + 1 - hist.reverse.length = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      rw [hget_last i (by omega) (by omega)]
      exact hadj_uu'
  have hnb' : ∀ i (hi : i + 2 < (u' :: hist).reverse.length),
      (u' :: hist).reverse[i] ≠ (u' :: hist).reverse[i + 2] := by
    intro i hi
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    by_cases hilt : i + 2 < hist.reverse.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
      exact hw.nonback i hilt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx0 : i + 2 - hist.reverse.length = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      have hlen2 : 2 ≤ hist.length := by
        have := List.length_reverse (as := hist)
        omega
      have hidx1 : hist.length - 1 - i = 1 := by
        have := List.length_reverse (as := hist)
        omega
      have hget_rev : hist.reverse[i]'(by omega) = hist[1]'(by omega) := by
        rw [List.getElem_reverse]
        congr 1
      rw [hget_rev]
      have hprev : hist.tail.head? = some (hist[1]'(by omega)) := by
        rcases hist with _ | ⟨a, _ | ⟨b, tl'⟩⟩
        · simp at hlen2
        · simp at hlen2
        · rfl
      exact hprev_ne _ hprev
  have hint' : ∀ i (hi : i + 1 < (u' :: hist).reverse.length), 0 < i →
      ¬ (u' :: hist).reverse[i].IsCompletelyLabeled := by
    intro i hi hi_pos
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    rw [List.getElem_append_left (by omega)]
    by_cases hilt : i + 1 < hist.reverse.length
    · exact hw.interior_ncl i hilt hi_pos
    · rw [hget_last i (by omega) (by omega)]
      exact hu_ncl (by have := List.length_reverse (as := hist); omega)
  let hw' : LexWalkInv A B k u' (u' :: hist) :=
    ⟨List.cons_ne_nil _ _, hstart', rfl, hadj', hnb', hint'⟩
  refine ⟨hw', ?_⟩
  intro heq
  have hmem_orig : originLexNode A B k ∈ hist.reverse :=
    hw.start_eq ▸ List.head_mem (List.reverse_ne_nil_iff.2 hw.ne_nil)
  have hnd := List.nodup_reverse.1 (hw'.nodup hAnn hAcol hBnn hBcol)
  exact (List.nodup_cons.1 hnd).1 (heq ▸ List.mem_reverse.1 hmem_orig)

/-- Loop invariant for proving termination and correctness of `lexLHLoop`. -/
private theorem lexLHLoop_spec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) [Fintype (LexNode A B k)] :
    ∀ (fuel : ℕ) (tabP : IntegerTableau n (Fin m ⊕ Fin n))
      (tabQ : IntegerTableau m (Fin m ⊕ Fin n)) (side : Bool) (enter : Fin m ⊕ Fin n)
      (u : LexNode A B k) (hist : List (LexNode A B k)),
      tabP.IsValid (lexLHMatP B) 1 → tabP.IsLexFeasible Sum.inr → tabP.basisSet = u.basisP →
      tabQ.IsValid (lexLHMatQ A) 1 → tabQ.IsLexFeasible Sum.inl → tabQ.basisSet = u.basisQ →
      LexWalkInv A B k u hist →
      (if hist.length = 1 then
        u = originLexNode A B k ∧ enter = k ∧
          (side = false ∧ k ∉ u.basisP ∨ side = true ∧ k ∉ u.basisQ)
      else
        ¬ u.IsCompletelyLabeled ∧ enter ∉ u.basisP ∧ enter ∉ u.basisQ ∧
        ∃ prev : LexNode A B k, hist.tail.head? = some prev ∧
          (side = false → prev.basisP = u.basisP ∧ prev.basisQ ≠ u.basisQ) ∧
          (side = true → prev.basisQ = u.basisQ ∧ prev.basisP ≠ u.basisP)) →
      Fintype.card (LexNode A B k) - hist.length < fuel →
      ∃ tabP' tabQ',
        lexLHLoop k fuel tabP tabQ side enter = some (tabP', tabQ') ∧
        tabP'.IsValid (lexLHMatP B) 1 ∧ tabP'.IsLexFeasible Sum.inr ∧
        tabQ'.IsValid (lexLHMatQ A) 1 ∧ tabQ'.IsLexFeasible Sum.inl ∧
        Disjoint tabP'.basisSet tabQ'.basisSet ∧
        (tabP'.basisSet, tabQ'.basisSet) ≠
          (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro tabP tabQ side enter u hist hTP hlexP hsetP hTQ hlexQ hsetQ hw hstep hfuel
    have hside_ok :
        (side = false → enter ∉ u.basisP ∧ (enter = k ∨ enter ∉ u.basisQ)) ∧
        (side = true → enter ∉ u.basisQ ∧ (enter = k ∨ enter ∉ u.basisP)) := by
      by_cases h1 : hist.length = 1
      · rw [ite_eq_left h1] at hstep
        rcases hstep.2.2 with ⟨hs, hnotP⟩ | ⟨hs, hnotQ⟩
        · exact ⟨fun _ => ⟨hstep.2.1 ▸ hnotP, Or.inl hstep.2.1⟩, fun h => by simp [hs] at h⟩
        · exact ⟨fun h => by simp [hs] at h, fun _ => ⟨hstep.2.1 ▸ hnotQ, Or.inl hstep.2.1⟩⟩
      · rw [ite_eq_right h1] at hstep
        exact ⟨fun _ => ⟨hstep.2.1, Or.inr hstep.2.2.1⟩, fun _ => ⟨hstep.2.2.1, Or.inr hstep.2.1⟩⟩
    have hstep_ex :
        ∃ (tabP' : IntegerTableau n (Fin m ⊕ Fin n)) (tabQ' : IntegerTableau m (Fin m ⊕ Fin n))
          (u' : LexNode A B k) (leave : Fin m ⊕ Fin n),
          tabP'.IsValid (lexLHMatP B) 1 ∧ tabP'.IsLexFeasible Sum.inr ∧
          tabP'.basisSet = u'.basisP ∧
          tabQ'.IsValid (lexLHMatQ A) 1 ∧ tabQ'.IsLexFeasible Sum.inl ∧
          tabQ'.basisSet = u'.basisQ ∧
          (lexGraph A B k).Adj u u' ∧
          (leave = k → Disjoint tabP'.basisSet tabQ'.basisSet) ∧
          (leave ≠ k → leave ∉ u'.basisP ∧ leave ∉ u'.basisQ) ∧
          ((!side) = false → u.basisP = u'.basisP ∧ u.basisQ ≠ u'.basisQ) ∧
          ((!side) = true → u.basisQ = u'.basisQ ∧ u.basisP ≠ u'.basisP) ∧
          lexLHLoop k (fuel + 1) tabP tabQ side enter =
            if leave = k then some (tabP', tabQ')
            else lexLHLoop k fuel tabP' tabQ' (!side) leave := by
      cases side with
      | false =>
        obtain ⟨henter, hok⟩ := hside_ok.1 rfl
        obtain ⟨pRow, hrow, hTP', hlexP', halm', hnotP', hdisj', hnotQ'⟩ :=
          lexPivot_step (lexLHMatP_submatrix_inr B)
            (fun _ hz hAz => eq_zero_of_lexLHMatP_mulVec_eq_zero hBnn hBcol hz hAz)
            hTP hlexP hsetP henter u.almostCL hok
        have hadjP : LexBasisAdjP B u.basisP (tabP.pivot pRow enter).basisSet :=
          ⟨tabP, pRow, enter, hTP, hlexP, hsetP, henter, hrow, rfl⟩
        exact ⟨_, tabQ, ⟨_, u.basisQ, ⟨_, hTP', hlexP', rfl⟩, u.isLexQ, halm'⟩, tabP.basis pRow,
          hTP', hlexP', rfl, hTQ, hlexQ, hsetQ, Or.inl ⟨rfl, hadjP⟩,
          fun h => hsetQ ▸ hdisj' h, fun h => ⟨hnotP', hnotQ' h⟩,
          fun h => by simp at h, fun _ => ⟨rfl, hadjP.ne⟩,
          by simp only [lexLHLoop, hrow, Bool.not_false]⟩
      | true =>
        obtain ⟨henter, hok⟩ := hside_ok.2 rfl
        obtain ⟨pRow, hrow, hTQ', hlexQ', halm', hnotQ', hdisj', hnotP'⟩ :=
          lexPivot_step (lexLHMatQ_submatrix_inl A)
            (fun _ hz hAz => eq_zero_of_lexLHMatQ_mulVec_eq_zero hAnn hAcol hz hAz)
            hTQ hlexQ hsetQ henter (Finset.inter_comm u.basisQ u.basisP ▸ u.almostCL) hok
        have hadjQ : LexBasisAdjQ A u.basisQ (tabQ.pivot pRow enter).basisSet :=
          ⟨tabQ, pRow, enter, hTQ, hlexQ, hsetQ, henter, hrow, rfl⟩
        exact ⟨tabP, _, ⟨u.basisP, _, u.isLexP, ⟨_, hTQ', hlexQ', rfl⟩,
            Finset.inter_comm u.basisP _ ▸ halm'⟩, tabQ.basis pRow,
          hTP, hlexP, hsetP, hTQ', hlexQ', rfl, Or.inr ⟨rfl, hadjQ⟩,
          fun h => hsetP ▸ (hdisj' h).symm, fun h => ⟨hnotP' h, hnotQ'⟩,
          fun _ => ⟨rfl, hadjQ.ne⟩, fun h => by simp at h,
          by simp only [lexLHLoop, hrow, Bool.not_true]⟩
    obtain ⟨tabP', tabQ', u', leave, hTP', hlexP', hsetP', hTQ', hlexQ', hsetQ',
      hadj, hdisj_of_eq, hnot_of_ne, hmoveF, hmoveT, hloop⟩ := hstep_ex
    have hprev_ne : ∀ prev, hist.tail.head? = some prev → prev ≠ u' := by
      intro prev hprev heq
      by_cases h1 : hist.length = 1
      · rcases hist with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp at h1 hprev
      · rw [ite_eq_right h1] at hstep
        obtain ⟨prev', hprev', hprevP, hprevQ⟩ := hstep.2.2.2
        cases Option.some.inj (hprev.symm.trans hprev')
        cases side
        · exact (hprevP rfl).2 (heq ▸ (hmoveT rfl).1.symm)
        · exact (hprevQ rfl).2 (heq ▸ (hmoveF rfl).1.symm)
    obtain ⟨hw', hu'_ne_orig⟩ := hw.extend hAnn hAcol hBnn hBcol hadj hprev_ne fun h1 => by
      rw [ite_eq_right h1] at hstep
      exact hstep.1
    rw [hloop]
    by_cases hlk : leave = k
    · rw [ite_eq_left hlk]
      exact ⟨tabP', tabQ', rfl, hTP', hlexP', hTQ', hlexQ', hdisj_of_eq hlk, fun heq =>
        hu'_ne_orig (LexNode.ext (hsetP'.symm.trans (congrArg Prod.fst heq))
          (hsetQ'.symm.trans (congrArg Prod.snd heq)))⟩
    · rw [ite_eq_right hlk]
      obtain ⟨hnotP', hnotQ'⟩ := hnot_of_ne hlk
      have hncl' : ¬ u'.IsCompletelyLabeled := fun hcl' =>
        (Finset.mem_union.1 (union_eq_univ_of_cl hcl' ▸ Finset.mem_univ leave)).elim hnotP' hnotQ'
      have hnextFuel : Fintype.card (LexNode A B k) - (u' :: hist).length < fuel := by
        have hlen := (hw'.nodup hAnn hAcol hBnn hBcol).length_le_card
        simp only [List.length_reverse, List.length_cons] at hlen ⊢
        omega
      have hlong : (u' :: hist).length ≠ 1 := by
        have := List.length_pos_iff.2 hw.ne_nil
        simp only [List.length_cons]
        omega
      refine ih tabP' tabQ' (!side) leave u' (u' :: hist) hTP' hlexP' hsetP' hTQ' hlexQ' hsetQ'
        hw' ?_ hnextFuel
      rw [ite_eq_right hlong]
      refine ⟨hncl', hnotP', hnotQ', u, ?_, hmoveF, hmoveT⟩
      rw [List.tail_cons, List.head?_eq_some_head hw.ne_nil, hw.head_eq]

/-- **Termination and structural soundness of `lexLHTableaux`** ([vonStengel2007], Algorithm 3.6
with Sections 3.5–3.6): under condition (3.5), for any missing label `k`, `lexLHTableaux A B k`
terminates and outputs a valid, lexicographically feasible, completely labelled integer tableau
pair distinct from the artificial origin. -/
theorem lexLHTableaux_spec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) :
    ∃ tabP tabQ,
      lexLHTableaux A B k = some (tabP, tabQ) ∧
      tabP.IsValid (lexLHMatP B) 1 ∧ tabP.IsLexFeasible Sum.inr ∧
      tabQ.IsValid (lexLHMatQ A) 1 ∧ tabQ.IsLexFeasible Sum.inl ∧
      Disjoint tabP.basisSet tabQ.basisSet ∧
      (tabP.basisSet, tabQ.basisSet) ≠
        (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl) := by
  classical
  have : Finite (LexNode A B k) :=
    Finite.of_injective (fun u : LexNode A B k => (u.basisP, u.basisQ))
      (fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := Fintype.ofFinite (LexNode A B k)
  let tabP₀ := IntegerTableau.init (lexLHMatP B) 1 Sum.inr
  let tabQ₀ := IntegerTableau.init (lexLHMatQ A) 1 Sum.inl
  let u₀ := originLexNode A B k
  let side₀ := match k with | .inl _ => false | .inr _ => true
  have hcard := fintype_card_lexNode_le A B k
  have hw₀ : LexWalkInv A B k u₀ [u₀] :=
    ⟨List.cons_ne_nil _ _, rfl, rfl,
      fun i hi => by simp at hi, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  refine lexLHLoop_spec hAnn hAcol hBnn hBcol k
    (Nat.choose (m + n) n * Nat.choose (m + n) m + 1) tabP₀ tabQ₀ side₀ k u₀ [u₀]
    (IntegerTableau.isValid_init (lexLHMatP_submatrix_inr B))
    (IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr B) fun _ => zero_le_one) rfl
    (IntegerTableau.isValid_init (lexLHMatQ_submatrix_inl A))
    (IntegerTableau.isLexFeasible_init (lexLHMatQ_submatrix_inl A) fun _ => zero_le_one) rfl
    hw₀ ?_ ?_
  · simp only [List.length_singleton, ↓reduceIte]
    refine ⟨rfl, trivial, ?_⟩
    cases k with
    | inl i =>
      refine Or.inl ⟨rfl, ?_⟩
      simp [u₀, originLexNode]
    | inr j =>
      refine Or.inr ⟨rfl, ?_⟩
      simp [u₀, originLexNode]
  · simp only [List.length_singleton]
    omega

/-- If a valid tableau has nonzero basic solution on every element of an injective `r`-element
image `univ.image f`, then that image is its entire basis set. -/
private theorem basisSet_eq_image_of_basicSolRat_ne_zero {r : ℕ} {ι : Type*} [DecidableEq ι]
    {M : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid M b)
    {f : Fin r → ι} (hf : Function.Injective f) (hne : ∀ i, T.basicSolRat (f i) ≠ 0) :
    T.basisSet = Finset.univ.image f := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    by_contra hnot
    exact hne i (IntegerTableau.basicSolRat_of_notMem_basisSet T hnot)
  · rw [hT.card_basisSet, Finset.card_image_of_injective _ hf, Finset.card_fin]

/-- Any valid, lexicographically feasible, completely labelled, non-origin tableau pair extracts via
`extractRatStrategies` to an exact rational Nash equilibrium of `(A, B)`. -/
theorem isNash_extractRatStrategies {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {tabP : IntegerTableau n (Fin m ⊕ Fin n)} {tabQ : IntegerTableau m (Fin m ⊕ Fin n)}
    (hTP : tabP.IsValid (lexLHMatP B) 1) (hlexP : tabP.IsLexFeasible Sum.inr)
    (hTQ : tabQ.IsValid (lexLHMatQ A) 1) (hlexQ : tabQ.IsLexFeasible Sum.inl)
    (hdisj : Disjoint tabP.basisSet tabQ.basisSet)
    (hne : (tabP.basisSet, tabQ.basisSet) ≠
      (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)) :
    let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
    let xy := extractRatStrategies (tabP, tabQ)
    G.IsNash (fun i => (xy.1 i : ℝ)) (fun j => (xy.2 j : ℝ)) := by
  let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
  let xq : Fin m → ℚ := fun i => tabP.basicSolRat (.inl i)
  let sq : Fin n → ℚ := fun j => tabP.basicSolRat (.inr j)
  let rq : Fin m → ℚ := fun i => tabQ.basicSolRat (.inl i)
  let yq : Fin n → ℚ := fun j => tabQ.basicSolRat (.inr j)
  let xr : Fin m → ℝ := fun i => (xq i : ℝ)
  let yr : Fin n → ℝ := fun j => (yq j : ℝ)
  have hP_eq (j : Fin n) : (xr ᵥ* G.B) j + (sq j : ℝ) = 1 := by
    have h := hTP.mulVec_basicSolRat
    rw [lexLHMatP, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.fromCols_mulVec, Matrix.one_mulVec] at h
    have hq : (∑ i : Fin m, (B i j : ℚ) * xq i) + sq j = 1 := by
      simpa only [Pi.add_apply, Pi.one_apply, Int.cast_one, Function.comp_apply, Matrix.mulVec,
        dotProduct, Matrix.map_apply, Matrix.transpose_apply, xq, sq] using congrFun h j
    simpa [G, Matrix.vecMul, dotProduct, xr, mul_comm] using congrArg (Rat.cast : ℚ → ℝ) hq
  have hQ_eq (i : Fin m) : (rq i : ℝ) + (G.A *ᵥ yr) i = 1 := by
    have h := hTQ.mulVec_basicSolRat
    rw [lexLHMatQ, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.fromCols_mulVec, Matrix.one_mulVec] at h
    have hq : rq i + (∑ j : Fin n, (A i j : ℚ) * yq j) = 1 := by
      simpa only [Pi.add_apply, Pi.one_apply, Int.cast_one, Function.comp_apply, Matrix.mulVec,
        dotProduct, Matrix.map_apply, rq, yq] using congrFun h i
    simpa [G, Matrix.mulVec, dotProduct, yr] using congrArg (Rat.cast : ℚ → ℝ) hq
  have hP_feas : G.matP *ᵥ xr ≤ rhsP (Fin m) (Fin n) := by
    rw [matP_mulVec_le_iff]
    refine ⟨fun i => Rat.cast_nonneg.2 (hlexP.basicSolRat_nonneg hTP (.inl i)), fun j => ?_⟩
    have hsq : (0 : ℝ) ≤ sq j := Rat.cast_nonneg.2 (hlexP.basicSolRat_nonneg hTP (.inr j))
    linarith [hP_eq j]
  have hQ_feas : G.matQ *ᵥ yr ≤ rhsQ (Fin m) (Fin n) := by
    rw [matQ_mulVec_le_iff]
    refine ⟨fun i => ?_, fun j => Rat.cast_nonneg.2 (hlexQ.basicSolRat_nonneg hTQ (.inr j))⟩
    have hrq : (0 : ℝ) ≤ rq i := Rat.cast_nonneg.2 (hlexQ.basicSolRat_nonneg hTQ (.inl i))
    linarith [hQ_eq i]
  have hcl : LemkeHowson.CompletelyLabeled G.matP (rhsP (Fin m) (Fin n))
      G.matQ (rhsQ (Fin m) (Fin n)) xr yr := by
    rw [completelyLabeled_iff_forall]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases hi : Sum.inl i ∈ tabP.basisSet
      · right
        have hr0 : rq i = 0 :=
          IntegerTableau.basicSolRat_of_notMem_basisSet tabQ (Finset.disjoint_left.1 hdisj hi)
        linarith [hQ_eq i, show (rq i : ℝ) = 0 by exact_mod_cast hr0]
      · left
        simp [xr, xq, IntegerTableau.basicSolRat_of_notMem_basisSet tabP hi]
    · by_cases hj : Sum.inr j ∈ tabQ.basisSet
      · left
        have hs0 : sq j = 0 :=
          IntegerTableau.basicSolRat_of_notMem_basisSet tabP (Finset.disjoint_right.1 hdisj hj)
        linarith [hP_eq j, show (sq j : ℝ) = 0 by exact_mod_cast hs0]
      · right
        simp [yr, yq, IntegerTableau.basicSolRat_of_notMem_basisSet tabQ hj]
  have hxr_ne : xr ≠ 0 := by
    intro hx0
    have hy0 : yr = 0 := (eq_zero_iff_eq_zero_of_completelyLabeled hP_feas hQ_feas hcl).1 hx0
    refine hne (Prod.ext
      (basisSet_eq_image_of_basicSolRat_ne_zero hTP Sum.inr_injective fun j hs0 => ?_)
      (basisSet_eq_image_of_basicSolRat_ne_zero hTQ Sum.inl_injective fun i hr0 => ?_))
    · simpa [hx0, sq, hs0] using hP_eq j
    · simpa [hy0, rq, hr0] using hQ_eq i
  have hnorm {k : ℕ} (v : Fin k → ℚ) :
      (fun i => ((v i / ∑ j, v j : ℚ) : ℝ)) = (∑ j, (v j : ℝ))⁻¹ • (fun i => (v i : ℝ)) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  dsimp only [extractRatStrategies]
  rw [hnorm xq, hnorm yq]
  exact isNash_of_completelyLabeled hP_feas hQ_feas hcl hxr_ne

/-- **Soundness and termination of standalone lexicographic Lemke–Howson** ([vonStengel2007],
Algorithm 3.6 with Sections 3.5–3.6): for any integer bimatrix game `(A, B)` satisfying (3.5)
(even if degenerate) and any missing label `k`, `lexLHRun A B k` returns an exact rational Nash
equilibrium. -/
theorem lexLHRun_isNash {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHRun A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Int.cast) (B.map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  obtain ⟨tabP, tabQ, hrun, hTP, hlexP, hTQ, hlexQ, hdisj, hne⟩ :=
    lexLHTableaux_spec hAnn hAcol hBnn hBcol k
  refine ⟨(extractRatStrategies (tabP, tabQ)).1, (extractRatStrategies (tabP, tabQ)).2,
    by simp [lexLHRun, hrun], isNash_extractRatStrategies hTP hlexP hTQ hlexQ hdisj hne⟩

/-! ### Arbitrary integer and rational bimatrix games -/

/-- Explicit integer shift making all entries of `A` and `B` strictly positive. -/
@[expose] def positiveShift {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  1 + (List.finRange m).foldl (fun acc i =>
    (List.finRange n).foldl (fun acc' j => max acc' (max (-A i j) (-B i j))) acc) 0

private theorem le_positiveShift_sub_one {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    max (-A i j) (-B i j) ≤ positiveShift A B - 1 := by
  have h : max (-A i j) (-B i j) ≤ ((List.finRange m).flatMap fun i' =>
      (List.finRange n).map fun j' => max (-A i' j') (-B i' j')).foldl max 0 :=
    List.mem_le_foldl_max <| List.mem_flatMap.2
      ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  rw [List.foldl_flatMap] at h
  simp only [List.foldl_map] at h
  rw [positiveShift, add_sub_cancel_left]
  exact h

/-- Executable lexicographic Lemke–Howson solver for arbitrary integer bimatrix games `(A, B)`:
shifts all payoffs strictly positive and invokes `lexLHRun`. -/
@[expose] def lexLHOfInt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  let c := positiveShift A B
  lexLHRun (A + Matrix.of fun _ _ => c) (B + Matrix.of fun _ _ => c) k

/-- For any finite nonempty integer bimatrix game `(A, B)` and any missing label `k`,
`lexLHOfInt A B k` terminates and returns an exact rational Nash equilibrium. -/
theorem lexLHOfInt_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHOfInt A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Int.cast) (B.map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  let c := positiveShift A B
  let A' := A + Matrix.of fun _ _ => c
  let B' := B + Matrix.of fun _ _ => c
  have hApos (i : Fin m) (j : Fin n) : 0 < A' i j := by
    have h := (le_max_left (-A i j) (-B i j)).trans (le_positiveShift_sub_one A B i j)
    simp only [A', Matrix.add_apply, Matrix.of_apply, c]
    linarith
  have hBpos (i : Fin m) (j : Fin n) : 0 < B' i j := by
    have h := (le_max_right (-A i j) (-B i j)).trans (le_positiveShift_sub_one A B i j)
    simp only [B', Matrix.add_apply, Matrix.of_apply, c]
    linarith
  obtain ⟨x, y, hrun, hNash⟩ := lexLHRun_isNash (A := A') (B := B')
    (fun i j => (hApos i j).le) (fun j => ⟨0, hApos 0 j⟩)
    (fun i j => (hBpos i j).le) (fun i => ⟨0, hBpos i 0⟩) k
  refine ⟨x, y, hrun, ?_⟩
  let G₀ : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
  have hAeq : A'.map (Int.cast : ℤ → ℝ) = (G₀.addConst (c : ℝ)).A := by
    ext i j; simp [A', G₀, addConst_A_apply]
  have hBeq : B'.map (Int.cast : ℤ → ℝ) = (G₀.addConst (c : ℝ)).B := by
    ext i j; simp [B', G₀, addConst_B_apply]
  have hGeq : BimatrixGame.mk (A'.map Int.cast) (B'.map Int.cast) = G₀.addConst (c : ℝ) := by
    rw [hAeq, hBeq]
  rw [hGeq, isNash_addConst] at hNash
  exact hNash

/-- Common positive integer denominator clearing all entries of rational matrices `A, B`. -/
@[expose] def commonDenom {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∏ i : Fin m, ∏ j : Fin n, ((A i j).den * (B i j).den)

private theorem commonDenom_pos {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) :
    0 < commonDenom A B :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Nat.mul_pos (A i j).pos (B i j).pos

private theorem mul_den_dvd_commonDenom {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (A i j).den * (B i j).den ∣ commonDenom A B :=
  (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin n, ((A i' j').den * (B i' j').den))
      (Finset.mem_univ i))

private theorem rat_den_dvd_commonDenom_A {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (A i j).den ∣ commonDenom A B :=
  (dvd_mul_right _ _).trans (mul_den_dvd_commonDenom A B i j)

private theorem rat_den_dvd_commonDenom_B {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (B i j).den ∣ commonDenom A B :=
  (dvd_mul_left _ _).trans (mul_den_dvd_commonDenom A B i j)

/-- Executable lexicographic Lemke–Howson solver for arbitrary rational bimatrix games `(A, B)`:
clears denominators to integers and calls `lexLHOfInt`. -/
@[expose] def lexLHOfRat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  let D := commonDenom A B
  let A_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (A i j).num * ((D / (A i j).den : ℕ) : ℤ)
  let B_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (B i j).num * ((D / (B i j).den : ℕ) : ℤ)
  lexLHOfInt A_int B_int k

private theorem int_mul_div_cast_eq {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ)
      = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ) / (q.den : ℝ)) := by
          rw [mul_div_cancel_right₀ _ hden_ne]
    _ = (q.num : ℝ) * ((D : ℝ) / (q.den : ℝ)) := by rw [hmulR]
    _ = (D : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) := by ring

/-- **Standalone exact rational Lemke–Howson theorem**: for any finite nonempty rational bimatrix
game `(A, B)` (possibly degenerate, arbitrary signs) and any missing label `k`, `lexLHOfRat A B k`
terminates and outputs an exact rational Nash equilibrium. -/
theorem lexLHOfRat_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHOfRat A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Rat.cast) (B.map Rat.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  let D := commonDenom A B
  let A_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (A i j).num * ((D / (A i j).den : ℕ) : ℤ)
  let B_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (B i j).num * ((D / (B i j).den : ℕ) : ℤ)
  obtain ⟨x, y, hrun, hNash⟩ := lexLHOfInt_isNash A_int B_int k
  refine ⟨x, y, hrun, ?_⟩
  let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (commonDenom_pos A B)
  have hGeq : BimatrixGame.mk (A_int.map Int.cast) (B_int.map Int.cast) =
      ⟨(D : ℝ) • G.A, (D : ℝ) • G.B⟩ := by
    congr 1
    · ext i j
      exact int_mul_div_cast_eq (rat_den_dvd_commonDenom_A A B i j)
    · ext i j
      exact int_mul_div_cast_eq (rat_den_dvd_commonDenom_B A B i j)
  rw [hGeq, isNash_smul hDpos G] at hNash
  exact hNash

end Cslib.GameTheory.BimatrixGame
