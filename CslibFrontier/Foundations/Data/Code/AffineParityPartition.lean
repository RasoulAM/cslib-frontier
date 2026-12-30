/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# The affine parity-code partition

Radius-one neighborhoods of the affine parity-check code partition the
complement of the single-parity-check code. The first row of the affine
matrix determines the error value and the remaining rows determine its position.

## Main definitions

* `Cslib.Code.affineParityCheckMatrix` has the affine columns `(1, w)`.

## Main results

* `Cslib.Code.card_filter_parity_complement_hammingDist_le_one` counts each neighborhood.
* `Cslib.Code.existsUnique_affineParityCheck_hammingDist_le_one` proves the partition.
* `Cslib.Code.natCard_affineParityCheckCode` counts its blocks.
* `Cslib.Code.card_filter_parity_complement` counts the partitioned set.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 4.11, p. 122][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix

/-- The affine parity-check matrix from Roth's Problem 4.11: one column
`(1, w)` for each word `w : Fin m → F`. -/
@[expose] def affineParityCheckMatrix (F : Type*) [One F] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m → F) F :=
  Matrix.of fun j w => Fin.cons (α := fun _ => F) 1 w j

private theorem eq_add_single_of_hammingDist_eq_one {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup F] [DecidableEq F]
    {x y : ι → F} (h : hammingDist x y = 1) :
    ∃ i a, a ≠ 0 ∧ y = x + Pi.single i a := by
  obtain ⟨i, hi, hj⟩ := hammingDist_eq_one_iff.mp h
  refine ⟨i, y i - x i, sub_ne_zero.mpr hi.symm, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, hj j hji]

private theorem hammingDist_add_single {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup F] [DecidableEq F]
    (x : ι → F) (i : ι) {a : F} (ha : a ≠ 0) :
    hammingDist x (x + Pi.single i a) = 1 := by
  refine hammingDist_eq_one_iff.mpr ⟨i, ?_, fun j hj => ?_⟩
  · simpa using ha
  · simp [Pi.single_eq_of_ne hj]

/-- Every center with zero parity sum has exactly `|ι| (|F| - 1)`
words in its radius-one neighborhood outside the parity code. -/
theorem card_filter_parity_complement_hammingDist_le_one {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F] [DecidableEq F]
    (c : ι → F) (hc : (∑ i, c i) = 0) :
    #{y : ι → F | (∑ i, y i) ≠ 0 ∧ hammingDist c y ≤ 1} =
      Fintype.card ι * (Fintype.card F - 1) := by
  classical
  calc
    _ = #{y : ι → F | hammingDist c y = 1} := by
      congr 1
      apply Finset.ext
      intro y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hy, hd⟩
        rcases Nat.eq_zero_or_pos (hammingDist c y) with h | h
        · exact False.elim (hy ((hammingDist_eq_zero.mp h) ▸ hc))
        · omega
      · intro hd
        obtain ⟨i, a, ha, rfl⟩ := eq_add_single_of_hammingDist_eq_one hd
        exact ⟨by simpa [sum_add_distrib, hc] using ha, hd.le⟩
    _ = _ := by
      rw [card_filter_hammingDist_eq_choose_mul_pow (fun _ => rfl) c 1,
        Nat.choose_one_right, pow_one]

private theorem affineParityCheck_apply_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (x : (Fin m → F) → F) :
    ((affineParityCheckMatrix F m).mulVecLin x) 0 = ∑ i, x i := by
  simp [affineParityCheckMatrix, Matrix.mulVec, dotProduct]

private theorem affineParityCheck_single {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (w : Fin m → F) (a : F) :
    (affineParityCheckMatrix F m).mulVecLin (Pi.single w a) = a • Fin.cons 1 w := by
  ext i
  simp [affineParityCheckMatrix, Matrix.mulVec, dotProduct_single, mul_comm]

/-- For a nonzero parity sum there is a unique affine-check codeword at distance
at most one. Thus its radius-one neighborhoods partition the parity-code complement. -/
theorem existsUnique_affineParityCheck_hammingDist_le_one {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (y : (Fin m → F) → F) (hy : (∑ i, y i) ≠ 0) :
    ∃! c, c ∈ parityCheckCode (affineParityCheckMatrix F m) ∧ hammingDist c y ≤ 1 := by
  let H := affineParityCheckMatrix F m
  let s := H.mulVecLin y
  let a := s 0
  let w := a⁻¹ • Fin.tail s
  have ha : a ≠ 0 := (affineParityCheck_apply_zero y).trans_ne hy
  have hs : a • Fin.cons 1 w = s := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [a]
    · simp [w, a, Fin.tail, ha]
  let c := y - Pi.single w a
  have hHc : H.mulVecLin c = 0 := by
    rw [map_sub, affineParityCheck_single]
    exact sub_eq_zero.mpr hs.symm
  have hc : hammingDist c y ≤ 1 := by
    have h := hammingDist_add_single c w ha
    rw [sub_add_cancel] at h
    exact h.le
  refine ⟨c, ⟨hHc, hc⟩, ?_⟩
  rintro z ⟨hz, hd⟩
  have hHz : H.mulVecLin z = 0 := hz
  have hdist : hammingDist z y = 1 := by
    rcases Nat.eq_zero_or_pos (hammingDist z y) with h | h
    · rw [hammingDist_eq_zero.mp h] at hHz
      exact False.elim (ha (congrFun hHz 0))
    · omega
  obtain ⟨j, b, hb, hj⟩ := eq_add_single_of_hammingDist_eq_one hdist
  have hsyn : s = b • Fin.cons 1 j := by
    dsimp only [s]
    rw [hj, map_add, hHz, zero_add, affineParityCheck_single]
  have hab : a = b := by
    simpa [a] using congrFun hsyn 0
  have hwj : w = j := by
    ext i
    have h := congrFun hsyn i.succ
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, ← hab] at h
    simp [w, Fin.tail, h, ha]
  rw [← hwj, ← hab] at hj
  exact eq_sub_of_add_eq hj.symm

/-- The affine parity-check code has `q^(q^m-m-1)` words. For nonzero parity sum
these words index the distinct nonempty parts of the partition. -/
theorem natCard_affineParityCheckCode {F : Type*} [Field F] [Fintype F]
    (m : ℕ) :
    Nat.card (parityCheckCode (affineParityCheckMatrix F m)) =
      Fintype.card F ^ (Fintype.card F ^ m - (m + 1)) := by
  classical
  let H := affineParityCheckMatrix F m
  have hsurj : Function.Surjective H.mulVecLin := by
    intro s
    refine ⟨Pi.single (Fin.tail s) 1 - Pi.single 0 1 + Pi.single 0 (s 0), ?_⟩
    rw [map_add, map_sub, affineParityCheck_single, affineParityCheck_single,
      affineParityCheck_single]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  have hrank : H.rank = m + 1 := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj,
      finrank_top, Module.finrank_fin_fun]
  have hdim := finrank_parityCheckCode_add_rank H
  rw [hrank, Fintype.card_fun, Fintype.card_fin] at hdim
  have hd : Module.finrank F (parityCheckCode H) = Fintype.card F ^ m - (m + 1) := by omega
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hd]

/-- The complement of the single-parity-check code has `(q-1)q^(n-1)` words
for positive length. -/
theorem card_filter_parity_complement {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field F] [Fintype F] [DecidableEq F] :
    #{y : ι → F | (∑ i, y i) ≠ 0} =
      (Fintype.card F - 1) * Fintype.card F ^ (Fintype.card ι - 1) := by
  classical
  have h₀ : (1 : ι → F) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.choice inferInstance))
  have hcard := Finset.card_filter_dotProduct_eq h₀ 0
  rw [show (#{y : ι → F | y ⬝ᵥ (1 : ι → F) = 0}) = #{y : ι → F | (∑ i, y i) = 0}
    from congrArg Finset.card (Finset.ext fun y => by simp [dotProduct_one])] at hcard
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (ι → F))) (fun y => (∑ i, y i) = 0)
  rw [hcard, card_univ, Fintype.card_fun,
    show Fintype.card ι = (Fintype.card ι - 1) + 1 from
      (Nat.sub_add_cancel Fintype.card_pos).symm] at hsum
  simp only [Nat.add_sub_cancel] at hsum
  refine Nat.add_left_cancel (n := Fintype.card F ^ (Fintype.card ι - 1)) ?_
  calc
    _ = Fintype.card F ^ (Fintype.card ι - 1 + 1) := hsum
    _ = _ := by
      rw [pow_succ, mul_comm (Fintype.card F ^ (Fintype.card ι - 1)), Nat.sub_one_mul]
      have hle : Fintype.card F ^ (Fintype.card ι - 1) ≤
          Fintype.card F * Fintype.card F ^ (Fintype.card ι - 1) :=
        Nat.le_mul_of_pos_left _ Fintype.card_pos
      omega

open Classical in
/-- The sum of the sizes of the disjoint affine-check neighborhoods is the
size of the parity-code complement, Roth 4.11(3). -/
theorem sum_card_affineParityCheck_complement {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    ∑ c ∈ (univ.filter fun c => c ∈ parityCheckCode (affineParityCheckMatrix F m)),
      #{y : (Fin m → F) → F | (∑ i, y i) ≠ 0 ∧ hammingDist c y ≤ 1} =
      (Fintype.card F - 1) * Fintype.card F ^ (Fintype.card F ^ m - 1) := by
  classical
  let C := univ.filter fun c => c ∈ parityCheckCode (affineParityCheckMatrix F m)
  let S (c : (Fin m → F) → F) : Finset ((Fin m → F) → F) :=
    {y | (∑ i, y i) ≠ 0 ∧ hammingDist c y ≤ 1}
  have hd : (C : Set _).PairwiseDisjoint S := by
    intro c hc d hd hne
    change Disjoint (S c) (S d)
    apply Finset.disjoint_left.mpr
    intro y hcy hdy
    obtain ⟨z, _, hz⟩ := existsUnique_affineParityCheck_hammingDist_le_one y
      (mem_filter.mp hcy).2.1
    exact hne ((hz c ⟨(mem_filter.mp hc).2, (mem_filter.mp hcy).2.2⟩).trans
      (hz d ⟨(mem_filter.mp hd).2, (mem_filter.mp hdy).2.2⟩).symm)
  have hC : C.biUnion S = univ.filter (fun y : (Fin m → F) → F => (∑ i, y i) ≠ 0) := by
    ext y
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, C, S]
    constructor
    · rintro ⟨c, hc, hy, hd⟩
      exact hy
    · intro hy
      obtain ⟨c, hc, _⟩ := existsUnique_affineParityCheck_hammingDist_le_one y hy
      exact ⟨c, hc.1, hy, hc.2⟩
  change (∑ c ∈ C, (S c).card) = _
  rw [← card_biUnion hd, hC, card_filter_parity_complement, Fintype.card_fun, Fintype.card_fin]

end Cslib.Code
