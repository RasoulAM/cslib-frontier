/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Jet
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import CslibFrontier.Computability.Circuit.Bird
import CslibFrontier.Foundations.Data.List.Blocks
import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Bird's determinant recurrence on coefficient lists

The input consists of polynomials of degree at most `d`, with coefficients in
ascending order. Starting with the input at stage zero, stage `t` stores the
coefficients through degree `(t + 1) * d`. Each step multiplies the previous
entries by original entries, so the truncations preserve the full polynomials.

## Main definitions

* `Cslib.Complexity.OCT.Determinant.det` uses a supplied enumeration for both
  rows and columns and returns the padded coefficient list.

## Main results

* `Cslib.Complexity.OCT.Determinant.rep_det` proves correctness over a commutative ring.
* `Cslib.Complexity.OCT.Determinant.length_det` gives the exact output length.
* `Cslib.Complexity.OCT.Determinant.iterate_degree` bounds the degree at every stage.
* `Cslib.Complexity.OCT.Determinant.iterate_small` bounds the sum of absolute
  coefficients of each intermediate entry over the integers.

## References

Adapted from SiliconRaven's [OCT/Determinant.lean][original]. The recurrence uses
[R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Determinant.lean
-/

public section

namespace Cslib.Complexity.OCT.Determinant

open Polynomial
open Cslib.ForMathlib.Polynomial.CoeffList
variable {n : ℕ}

/-- Bird's update written as one sum of differences, with the diagonal correction
distributed over the strict upper interval. -/
theorem stepEntry_eq_sum {R : Type*} [CommRing R] (M N : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    BirdDet.Spec.stepEntry M N i j = ∑ k ∈ Finset.Ioi i, (N i k * M k j - N k k * M i j) := by
  simp only [BirdDet.Spec.stepEntry_eq, Matrix.of_apply, neg_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, add_comm]

/-- A step multiplies each intermediate entry by just one original entry. -/
theorem iterate_degree {R : Type*} [CommRing R] {d : ℕ}
    {M : Matrix (Fin n) (Fin n) (Polynomial R)}
    (hM : ∀ i j, (M i j).natDegree ≤ d) (t : ℕ) (i j : Fin n) :
    ((BirdDet.Spec.stepEntry M)^[t] M i j).natDegree ≤ (t + 1) * d := by
  induction t generalizing i j with
  | zero => simpa using hM i j
  | succ t ih =>
    rw [Function.iterate_succ_apply', stepEntry_eq_sum, Nat.succ_mul (t + 1)]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_sub_le _ _).trans ?_
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add (ih i k) (hM k j)))
      (natDegree_mul_le.trans (Nat.add_le_add (ih k k) (hM i j)))

/-- An input bound on the sum of absolute coefficients suffices to control
every intermediate entry. The exponent is independent of the polynomial degrees. -/
theorem iterate_small {b : ℕ} {M : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
    (hM : ∀ i j, (M i j).coeffNorm1 ≤ 2 ^ b) (t : ℕ) (i j : Fin n) :
    ((BirdDet.Spec.stepEntry M)^[t] M i j).coeffNorm1 ≤ 2 ^ (b + t * (b + 1 + n)) := by
  induction t generalizing i j with
  | zero => simpa using hM i j
  | succ t ih =>
    have card : (Finset.Ioi i).card ≤ 2 ^ n :=
      (by simpa using Finset.card_le_univ (Finset.Ioi i) : _ ≤ n).trans Nat.lt_two_pow_self.le
    rw [Function.iterate_succ_apply', stepEntry_eq_sum]
    refine (coeffNorm1_sum_le _ _).trans ?_
    let B := 2 ^ (b + t * (b + 1 + n)) * 2 ^ b
    calc
      _ ≤ ∑ _k ∈ Finset.Ioi i, (B + B) := by
        refine Finset.sum_le_sum fun k _ => (coeffNorm1_sub_le _ _).trans ?_
        exact Nat.add_le_add ((coeffNorm1_mul_le _ _).trans (Nat.mul_le_mul (ih i k) (hM k j)))
          ((coeffNorm1_mul_le _ _).trans (Nat.mul_le_mul (ih k k) (hM i j)))
      _ ≤ 2 ^ n * (B + B) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ card
      _ = _ := by
        rw [Nat.succ_mul t, ← Nat.add_assoc, pow_add _ _ (b + 1 + n), pow_add _ (b + 1),
          pow_succ, ← Nat.mul_two]
        unfold B
        ac_rfl

variable {R U : Type*}

private abbrev Table (n : ℕ) (R : Type*) := Vector (Vector (List R) n) n

private def initial [Zero R] (d : ℕ) (A : Matrix (Fin n) (Fin n) (List R)) : Table n R :=
  Vector.ofFn fun i => Vector.ofFn fun j => truncJet (d + 1) (A i j)

-- Materialize the previous table and the terms of each sum before reading them.
private def stage [Ring R] (d : ℕ) (A : Table n R) : ℕ → Table n R
  | 0 => A
  | t + 1 =>
    let F := stage d A t
    let J := (t + 2) * d + 1
    Vector.ofFn fun i => Vector.ofFn fun j =>
      let terms := Vector.ofFn fun k =>
        subJet J (mulJet J ((F.get i).get k) ((A.get k).get j))
          (mulJet J ((F.get k).get k) ((A.get i).get j))
      sumJet J (Finset.Ioi i) terms.get

private theorem stage_correct [CommRing R] {d : ℕ} {A : Table n R}
    {M : Matrix (Fin n) (Fin n) (Polynomial R)}
    (hA : ∀ i j, ofCoeffList ((A.get i).get j) = M i j)
    (hM : ∀ i j, (M i j).natDegree ≤ d) (t : ℕ) (i j : Fin n) :
    let N := (BirdDet.Spec.stepEntry M)^[t] M
    ofCoeffList (((stage d A t).get i).get j) = N i j := by
  induction t generalizing i j with
  | zero => exact hA i j
  | succ t ih =>
    let N := (BirdDet.Spec.stepEntry M)^[t] M
    have mul (u v x y) : (N u v * M x y).natDegree ≤ (t + 2) * d := by
      rw [Nat.succ_mul (t + 1)]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (iterate_degree hM t u v) (hM x y))
    have sub (k) : (N i k * M k j - N k k * M i j).natDegree ≤ (t + 2) * d :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (mul ..) (mul ..))
    have hd := Polynomial.natDegree_sum_le_of_forall_le (Finset.Ioi i) _ (fun k _ => sub k)
    simp only [stage, Vector.get_ofFn, Function.iterate_succ_apply', stepEntry_eq_sum]
    refine ofCoeffList_sumJet ?_ (Nat.lt_succ_of_le hd)
    intro k _
    rw [Vector.get_ofFn]
    exact ofCoeffList_subJet
      (ofCoeffList_mulJet (ih i k) (hA k j) (Nat.lt_succ_of_le (mul ..)))
      (ofCoeffList_mulJet (ih k k) (hA i j) (Nat.lt_succ_of_le (mul ..)))
      (Nat.lt_succ_of_le (sub k))

/-- Evaluate the signed top-left entry of the last Bird table using input degree
bound `d`. The empty determinant is one. The same enumeration indexes both axes. -/
def det [Ring R] (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List R)) : List R :=
  match n, ρ with
  | 0, _ => [1]
  | k + 1, ρ =>
    let F := stage d (initial d (A.submatrix ρ ρ)) k
    let x := (F.get 0).get 0
    if k % 2 = 0 then x else x.map Neg.neg

/-- Truncating or padding entries to the initial width leaves the entire output list
unchanged, even if the input has terms of degree greater than `d`. -/
theorem det_truncJet [Ring R] (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List R)) :
    det ρ d (A.map (truncJet (d + 1))) = det ρ d A := by
  have h (l : List R) : truncJet (d + 1) (truncJet (d + 1) l) = truncJet (d + 1) l := by
    have ht := List.map_getD_range (truncJet (d + 1) l) 0
    rw [length_truncJet] at ht
    exact ht
  cases n <;> simp [det, initial, h]

/-- Keep all positions up to the degree bound, including any trailing zeros. -/
theorem length_det [Ring R] (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List R)) :
    (det ρ d A).length = n * d + 1 := by
  cases n with
  | zero => simp [det]
  | succ k =>
    have len (t : ℕ) :
        (((stage d (initial d (A.submatrix ρ ρ)) t).get 0).get 0).length = (t + 1) * d + 1 := by
      cases t <;> simp [stage, initial]
    by_cases h : k % 2 = 0 <;> simp [det, h, len]

/-- Given the entrywise degree bound, the output represents the determinant
regardless of the chosen enumeration or the lengths of the input lists. -/
theorem rep_det [CommRing R] [Fintype U] [DecidableEq U] (ρ : Fin n ≃ U) {d : ℕ}
    {A : Matrix U U (List R)} {M : Matrix U U (Polynomial R)}
    (hA : ∀ i j, ofCoeffList (A i j) = M i j) (hM : ∀ i j, (M i j).natDegree ≤ d) :
    ofCoeffList (det ρ d A) = M.det := by
  rw [← Matrix.det_submatrix_equiv_self ρ M, ← Circuits.Bird.spec_eq_det]
  cases n with
  | zero => simp [det, Polynomial.ofCoeffList_cons]
  | succ k =>
    have hi (i j : Fin (k + 1)) :
        ofCoeffList (((initial d (A.submatrix ρ ρ)).get i).get j) = M (ρ i) (ρ j) := by
      simp only [initial, Vector.get_ofFn, Matrix.submatrix_apply]
      exact ofCoeffList_truncJet (hA _ _) (Nat.lt_succ_of_le (hM _ _))
    have h := stage_correct (M := M.submatrix ρ ρ) hi (fun i j => hM (ρ i) (ρ j)) k 0 0
    rw [BirdDet.Spec.birdDetSpec_succ, neg_one_pow_eq_pow_mod_two]
    by_cases he : k % 2 = 0
    · simpa [det, he] using h
    · have ho : k % 2 = 1 := by omega
      simp [det, ho, Polynomial.ofCoeffList_map_neg, h]

-- A degree bound of zero loses the only nonzero coefficient of the one-entry matrix [X].
private example : ofCoeffList [0, 1] = (X : Polynomial ℤ) ∧
    ofCoeffList (det (Equiv.refl (Fin 1)) 0 (fun _ _ => [0, 1])) ≠ (X : Polynomial ℤ) := by
  refine ⟨by simp [ofCoeffList_cons], ?_⟩
  change ofCoeffList [0] ≠ (X : Polynomial ℤ)
  simpa [ofCoeffList_cons] using (X_ne_zero (R := ℤ)).symm

end Cslib.Complexity.OCT.Determinant
