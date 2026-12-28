/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedOddCut
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Odd-set separation for fractional matchings

Padberg–Rao's reduction for uncapacitated b-matchings adds a dummy vertex to absorb unused
degree, as described in [LetchfordReineltTheis2008], Section 2.3, equation (7) and pp. 1482–83.
Here we prove an independent real, unit-demand specialization using the all-vertex cut tree
approach of Rizzi via `GomoryHu.exists_min_odd_cutWeight_edgeSide` (see Section 4 of the same
account). The weight of a cut oriented away from the dummy is the cardinality of the
original-vertex side minus its ordered internal sum. Each undirected internal edge contributes
twice in the loop-free matching setting.

## Main definitions

* `degreeSlackWeights` augments the matrix with a dummy vertex incident to each original
  vertex by its unused degree.

## Main results

* `exists_max_odd_edgeSide` certifies a maximum of the ordered internal sum minus cardinality
  at a fundamental cut. Testing that side for a violation detects whether any odd set
  violates its inequality. This is an existence statement.

## References

* [LetchfordReineltTheis2008]
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Finset GomoryHu
open Cslib.ForMathlib.SimpleGraph (edgeSide edgeSide_swap)
open Cslib.WeightedCut (cutWeight cutWeight_compl_of_symm)

variable {V : Type*} [Fintype V]

/-- Extend the weights by a dummy vertex `none` joined to `u` by the slack in its row sum. -/
@[expose] noncomputable def degreeSlackWeights (x : V → V → ℝ) : Option V → Option V → ℝ
  | some u, some v => x u v
  | some u, none | none, some u => 1 - ∑ v, x u v
  | none, none => 0

variable [DecidableEq V]

private theorem cutWeight_degreeSlackWeights_map_some (x : V → V → ℝ) (S : Finset V) :
    cutWeight (degreeSlackWeights x) (S.map Function.Embedding.some) =
      (S.card : ℝ) - ∑ u ∈ S, ∑ v ∈ S, x u v := by
  have hrow (u : V) :
      (∑ v : Option V, degreeSlackWeights x (some u) v) = 1 := by
    rw [Fintype.sum_option]
    change (1 - ∑ v, x u v) + (∑ v, x u v) = 1
    exact sub_add_cancel _ _
  calc
    _ = ∑ u ∈ S, (1 - ∑ v ∈ S, x u v) := by
      rw [cutWeight, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsplit := (S.map Function.Embedding.some).sum_add_sum_compl
        (degreeSlackWeights x (some u))
      rw [hrow, Finset.sum_map] at hsplit
      rw [← Finset.compl_eq_univ_sdiff]
      exact eq_sub_of_add_eq (by rw [add_comm]; exact hsplit)
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

/-- A Gomory–Hu tree of the augmented weights has a fundamental side missing `none`
whose original vertices form an odd set maximizing the ordered internal sum minus
cardinality. Its odd-set inequality fails exactly when some odd-set inequality fails.
The cut identity also works for arbitrary diagonal entries, which enter both the row sum
and the internal sum. -/
theorem exists_max_odd_edgeSide [Nonempty V] {x : V → V → ℝ}
    (hsymm : ∀ u v, x u v = x v u) (hnonneg : ∀ u v, u ≠ v → 0 ≤ x u v)
    (hdegree : ∀ u, ∑ v, x u v ≤ 1) :
    ∃ (T : SimpleGraph (Option V)) (d : T.Dart),
      IsGomoryHuTree (cutWeight (degreeSlackWeights x)) T ∧
      none ∉ edgeSide T d.fst d.snd ∧
      let S := (edgeSide T d.fst d.snd).eraseNone
      Odd S.card ∧
      (∀ A : Finset V, Odd A.card →
        (∑ u ∈ A, ∑ v ∈ A, x u v) - (A.card : ℝ) ≤
          (∑ u ∈ S, ∑ v ∈ S, x u v) - (S.card : ℝ)) ∧
      ((S.card : ℝ) - 1 < (∑ u ∈ S, ∑ v ∈ S, x u v) ↔
        ∃ A : Finset V, Odd A.card ∧ (A.card : ℝ) - 1 < ∑ u ∈ A, ∑ v ∈ A, x u v) := by
  let U : Finset (Option V) :=
    if Even (Fintype.card V) then univ.erase none else univ
  have hU : Even U.card := by
    dsimp only [U]
    split_ifs with h
    · rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Nat.add_sub_cancel]
    · rw [card_univ, Fintype.card_option, Nat.even_iff]
      rw [Nat.even_iff] at h
      omega
  have hsome (u : V) : some u ∈ U := by
    dsimp only [U]
    split_ifs <;> simp
  have hWs (a b : Option V) : degreeSlackWeights x a b = degreeSlackWeights x b a := by
    cases a <;> cases b <;> first | rfl | exact hsymm _ _
  have hWn (a b : Option V) (hab : a ≠ b) : 0 ≤ degreeSlackWeights x a b := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact sub_nonneg.mpr (hdegree _)
    · exact sub_nonneg.mpr (hdegree _)
    · exact hnonneg _ _ (fun huv ↦ hab (congrArg some huv))
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨T, d, hT, hOdd, hmin, _⟩ :=
    exists_min_odd_cutWeight_edgeSide hWs hWn hU ⟨some u, hsome u⟩
  have horient : ∃ e : T.Dart, none ∉ edgeSide T e.fst e.snd ∧
      Odd (edgeSide T e.fst e.snd ∩ U).card ∧
      cutWeight (degreeSlackWeights x) (edgeSide T e.fst e.snd) =
        cutWeight (degreeSlackWeights x) (edgeSide T d.fst d.snd) := by
    by_cases hd : none ∈ edgeSide T d.fst d.snd
    · refine ⟨d.symm, ?_⟩
      change none ∉ edgeSide T d.snd d.fst ∧
        Odd (edgeSide T d.snd d.fst ∩ U).card ∧
        cutWeight (degreeSlackWeights x) (edgeSide T d.snd d.fst) = _
      rw [edgeSide_swap hT.isTree d.adj, cutWeight_compl_of_symm hWs]
      have hcard := card_inter_add_card_sdiff U (edgeSide T d.fst d.snd)
      rw [inter_comm U, sdiff_eq_inter_compl, inter_comm U] at hcard
      refine ⟨fun hn ↦ (mem_compl.mp hn) hd, ?_, rfl⟩
      rw [Nat.even_iff] at hU
      rw [Nat.odd_iff] at hOdd ⊢
      omega
    · exact ⟨d, hd, hOdd, rfl⟩
  obtain ⟨e, he, hOddE, hweight⟩ := horient
  have hmap (A : Finset V) : A.map Function.Embedding.some ∩ U = A.map Function.Embedding.some :=
    inter_eq_left.mpr fun _ ha ↦ by
      obtain ⟨a, _, rfl⟩ := mem_map.mp ha
      exact hsome a
  let S := (edgeSide T e.fst e.snd).eraseNone
  have hS : S.map Function.Embedding.some = edgeSide T e.fst e.snd := by
    rw [map_some_eraseNone, erase_eq_of_notMem he]
  rw [← hS, hmap, card_map] at hOddE
  have hmax (A : Finset V) (hA : Odd A.card) :
      (∑ u ∈ A, ∑ v ∈ A, x u v) - (A.card : ℝ) ≤
        (∑ u ∈ S, ∑ v ∈ S, x u v) - (S.card : ℝ) := by
    have hle := hmin (A.map Function.Embedding.some) (by rwa [hmap, card_map])
    rw [← hweight, ← hS, cutWeight_degreeSlackWeights_map_some,
      cutWeight_degreeSlackWeights_map_some] at hle
    linarith
  refine ⟨T, e, hT, he, hOddE, hmax, fun h ↦ ⟨S, hOddE, h⟩, ?_⟩
  rintro ⟨A, hA, hlt⟩
  have := hmax A hA
  linarith

/-! ## Boundary witnesses -/

private example {V : Type*} [IsEmpty V] (S : Finset V) : ¬Odd S.card := by
  rw [Finset.eq_empty_of_isEmpty S, card_empty]
  decide

private noncomputable def halfTriangle {n : ℕ} (u v : Fin n) : ℝ :=
  if u.val < 3 ∧ v.val < 3 ∧ u ≠ v then 1 / 2 else 0

private theorem halfTriangle_symm {n : ℕ} (u v : Fin n) :
    halfTriangle u v = halfTriangle v u := by
  simp only [halfTriangle, and_left_comm, ne_comm]

private theorem halfTriangle_nonneg {n : ℕ} (u v : Fin n) : 0 ≤ halfTriangle u v := by
  unfold halfTriangle
  split <;> norm_num

/-- On a singleton with zero degree the certificate attains equality. -/
private example :
    ∃ (T : SimpleGraph (Option (Fin 1))) (d : T.Dart),
      IsGomoryHuTree (cutWeight (degreeSlackWeights (fun _ _ : Fin 1 ↦ 0))) T ∧
      none ∉ edgeSide T d.fst d.snd ∧
      let S := (edgeSide T d.fst d.snd).eraseNone
      Odd S.card ∧ (∑ _u ∈ S, ∑ _v ∈ S, (0 : ℝ)) = (S.card : ℝ) - 1 := by
  obtain ⟨T, d, hT, hd, hodd, _, _⟩ :=
    exists_max_odd_edgeSide (x := fun _ _ : Fin 1 ↦ 0) (by simp) (by simp) (by simp)
  have hle := card_le_univ (s := (edgeSide T d.fst d.snd).eraseNone)
  rw [Fintype.card_fin] at hle
  have hmod := Nat.odd_iff.mp hodd
  have hcard : ((edgeSide T d.fst d.snd).eraseNone).card = 1 := by omega
  refine ⟨T, d, hT, hd, hodd, ?_⟩
  simp [hcard]

/-- A negative diagonal contributes to the slack and cut weight while the singleton
satisfies its odd-set inequality. -/
private example :
    let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
    let S : Finset (Fin 1) := {0}
    degreeSlackWeights x none (some 0) = 2 ∧
      cutWeight (degreeSlackWeights x) (S.map Function.Embedding.some) = 2 ∧
      Odd S.card ∧ (∑ u ∈ S, ∑ v ∈ S, x u v) ≤ (S.card : ℝ) - 1 := by
  dsimp only
  refine ⟨?_, ?_, by decide, ?_⟩
  · norm_num [degreeSlackWeights, Fin.sum_univ_one]
  · rw [cutWeight_degreeSlackWeights_map_some]
    norm_num
  · norm_num

/-- The saturated half triangle gives a violated fundamental side both on its own and
with an isolated fourth vertex. -/
private example {n : ℕ} (hn : n = 0 ∨ n = 1) :
    ∃ (T : SimpleGraph (Option (Fin (n + 3)))) (d : T.Dart),
      IsGomoryHuTree (cutWeight (degreeSlackWeights (halfTriangle (n := n + 3)))) T ∧
      none ∉ edgeSide T d.fst d.snd ∧
      let S := (edgeSide T d.fst d.snd).eraseNone
      Odd S.card ∧ (S.card : ℝ) - 1 < ∑ u ∈ S, ∑ v ∈ S, halfTriangle u v := by
  have hrow (u : Fin (n + 3)) : (∑ v, halfTriangle u v) ≤ 1 := by
    rcases hn with rfl | rfl <;> fin_cases u <;> norm_num [halfTriangle, Fin.sum_univ_succ]
  obtain ⟨T, d, hT, hd, hodd, _, hviol⟩ :=
    exists_max_odd_edgeSide halfTriangle_symm (fun u v _ ↦ halfTriangle_nonneg u v) hrow
  refine ⟨T, d, hT, hd, hodd, hviol.mpr ?_⟩
  rcases hn with rfl | rfl <;> refine ⟨{0, 1, 2}, by decide, ?_⟩ <;>
    norm_num [halfTriangle, sum_insert]

private def singleEdge (u v : Fin 3) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0

/-- A unit edge and an isolated vertex give equality for every odd set. -/
private theorem singleEdge_odd_equality (S : Finset (Fin 3)) (hodd : Odd S.card) :
    (∑ u ∈ S, ∑ v ∈ S, singleEdge u v) = (S.card : ℝ) - 1 := by
  have hle := card_le_univ (s := S)
  rw [Fintype.card_fin] at hle
  rw [Nat.odd_iff] at hodd
  have hcard : S.card = 1 ∨ S.card = 3 := by omega
  rcases hcard with h | h
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h
    fin_cases u <;> norm_num [singleEdge]
  · have hS : S = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h.ge)
    subst S
    simp only [Fin.sum_univ_three]
    norm_num [singleEdge]

/-- A feasible instance with saturated and zero rows attains equality at the certificate side. -/
private example :
    ∃ (T : SimpleGraph (Option (Fin 3))) (d : T.Dart),
      IsGomoryHuTree (cutWeight (degreeSlackWeights singleEdge)) T ∧
      none ∉ edgeSide T d.fst d.snd ∧
      let S := (edgeSide T d.fst d.snd).eraseNone
      Odd S.card ∧ (∑ u ∈ S, ∑ v ∈ S, singleEdge u v) = (S.card : ℝ) - 1 := by
  have hrow (u : Fin 3) : (∑ v, singleEdge u v) ≤ 1 := by
    fin_cases u <;> simp only [Fin.sum_univ_three] <;> norm_num [singleEdge]
  obtain ⟨T, d, hT, hd, hodd, _, _⟩ := exists_max_odd_edgeSide
    (fun u v ↦ by simp only [singleEdge, and_comm, or_comm])
    (fun u v _ ↦ by
      unfold singleEdge
      split <;> norm_num) hrow
  exact ⟨T, d, hT, hd, hodd, singleEdge_odd_equality _ hodd⟩

end Cslib.Algorithms.Lean.Matching
