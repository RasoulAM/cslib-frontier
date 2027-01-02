/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ProjectiveHamming
import CslibFrontier.Foundations.Data.Code.CoveringRadiusBounds

/-!
# List decoding of Hamming codes with radius two

A Hamming code with `m ≥ 2` checks corrects one error. Every ball of radius two contains at most
`(q ^ m - q) / 2 + 1` of its codewords, so listing them is a list decoder with decoding radius two.
The bound holds for any code of minimum distance at least three and covering radius at most one.

## Main results

* `Cslib.Code.two_mul_card_hammingDist_le_two`: the bound for a ball whose centre is within
  distance one of a codeword.
* `Cslib.Code.isListDecodable_projectiveHamming`: the list decoder for Hamming codes.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 9.1, p. 291.
-/

public section

namespace Cslib.Code

open Finset

section

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

/-- A code of minimum distance at least three has at most `(n - 1)(q - 1) / 2 + 1` codewords within
distance two of a word `y` that is within distance one of a codeword `c₀`. The codewords other than
`c₀` are at distance two from `y`, and the positions and values of their changes are disjoint. -/
theorem two_mul_card_hammingDist_le_two {C : Finset (ι → A)}
    (hC : (3 : ℕ∞) ≤ minDist (C : Set (ι → A))) {y c₀ : ι → A} (h₀ : c₀ ∈ C)
    (hy : hammingDist y c₀ ≤ 1) :
    2 * #{c ∈ C | hammingDist y c ≤ 2} ≤
      (Fintype.card ι - 1) * (Fintype.card A - 1) + 2 := by
  classical
  replace hC := le_minDist_iff.mp hC
  set S := {c ∈ C | hammingDist y c ≤ 2}.erase c₀ with hS
  have hmem {c} (hc : c ∈ S) : c ≠ c₀ ∧ c ∈ C ∧ hammingDist y c ≤ 2 := by simpa [hS] using hc
  have hc0 : c₀ ∈ ({c ∈ C | hammingDist y c ≤ 2} : Finset _) := by simp [h₀]; omega
  have hcard : #S + 1 = _ := card_erase_add_one hc0
  suffices 2 * #S ≤ (Fintype.card ι - 1) * (Fintype.card A - 1) by omega
  rcases S.eq_empty_or_nonempty with h | ⟨c₁, hc₁⟩
  · simp [h]
  have tri {c} (hc : c ∈ S) : hammingDist y c = 2 ∧ hammingDist y c₀ = 1 := by
    obtain ⟨h1, h2, h3⟩ := hmem hc
    have : 3 ≤ hammingDist c c₀ := by exact_mod_cast hC c h2 c₀ h₀ h1
    have := hammingDist_triangle_left c c₀ y
    omega
  obtain ⟨i, hi⟩ := card_eq_one.mp (show #{j | y j ≠ c₀ j} = 1 from (tri hc₁).2)
  have hi' (j) : y j ≠ c₀ j ↔ j = i := by simpa using Finset.ext_iff.mp hi j
  let N (c : ι → A) : Finset ι := {j | y j ≠ c j}
  have hN {c : ι → A} {j : ι} : j ∈ N c ↔ y j ≠ c j := by simp [N]
  have hN2 {c} (hc : c ∈ S) : #(N c) = 2 := (tri hc).1
  let P (c : ι → A) : Finset (Σ _ : ι, A) := (N c).image fun j => ⟨j, c j⟩
  have hP {c : ι → A} {j : ι} {a : A} : (⟨j, a⟩ : Σ _ : ι, A) ∈ P c ↔ y j ≠ c j ∧ a = c j := by
    simp only [P, mem_image, hN, Sigma.mk.injEq]
    constructor
    · rintro ⟨k, h, rfl, h'⟩; exact ⟨h, (eq_of_heq h').symm⟩
    · rintro ⟨h, rfl⟩; exact ⟨j, h, rfl, HEq.rfl⟩
  have hP2 {c} (hc : c ∈ S) : #(P c) = 2 := by
    rw [card_image_of_injective _ fun _ _ h => congrArg Sigma.fst h, hN2 hc]
  have near {c c' : ι → A} (D : Finset ι) (hD : #D ≤ 2)
      (h : ∀ k, c k ≠ c' k → k ∈ D) (hc : c ∈ C) (hc' : c' ∈ C) : c = c' := by
    by_contra hne
    have : 3 ≤ hammingDist c c' := by exact_mod_cast hC c hc c' hc' hne
    have : hammingDist c c' ≤ #D := card_le_card fun k hk => h k (by simpa using hk)
    omega
  have hdis : (S : Set (ι → A)).PairwiseDisjoint P := by
    refine fun c hc c' hc' hne => disjoint_left.mpr fun ⟨j, a⟩ h1 h2 => hne ?_
    obtain ⟨h3, rfl⟩ := hP.mp h1
    obtain ⟨h2, e⟩ := hP.mp h2
    refine near ((N c ∪ N c').erase j) ?_ (fun k hk => ?_) (hmem hc).2.1 (hmem hc').2.1
    · have := card_union_add_card_inter (N c) (N c')
      have : 0 < #(N c ∩ N c') := card_pos.mpr ⟨j, mem_inter.mpr ⟨hN.mpr h3, hN.mpr h2⟩⟩
      rw [card_erase_of_mem (mem_union_left _ (hN.mpr h3))]
      have := hN2 hc
      have := hN2 hc'
      omega
    · refine mem_erase.mpr ⟨fun h => hk (h ▸ e), ?_⟩
      by_contra h
      simp only [mem_union, hN, not_or, not_not] at h
      exact hk (h.1.symm.trans h.2)
  calc 2 * #S = #(S.biUnion P) := by
        rw [card_biUnion hdis, sum_const_nat fun c hc => hP2 hc, mul_comm]
    _ ≤ #((univ.erase i).sigma fun j => univ.erase (y j)) := card_le_card fun ⟨j, a⟩ h => by
        obtain ⟨c, hc, h⟩ := mem_biUnion.mp h
        obtain ⟨h1, rfl⟩ := hP.mp h
        refine mem_sigma.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, mem_erase.mpr ⟨h1.symm, mem_univ _⟩⟩
        rintro rfl
        refine (hmem hc).1 (near (N c) (hN2 hc).le (fun k hk => hN.mpr fun e => ?_)
          (hmem hc).2.1 h₀)
        obtain rfl := (hi' k).mp (e ▸ hk)
        exact h1 e
    _ = _ := by simp [card_sigma, card_erase_of_mem]

end

/-- [Roth2006], Problem 9.1, p. 291. The code with `m` checks over a field of `q` elements has at
most `(q ^ m - q) / 2 + 1` codewords in each ball of radius two. -/
theorem isListDecodable_projectiveHamming {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (e : Fin n ≃ SimplexPoint F m) :
    IsListDecodable (parityCheckCode (projectiveCheckMatrix e) : Set (Fin n → F)) (2 / n)
      ((Fintype.card F ^ m - Fintype.card F) / 2 + 1) := by
  classical
  let C : Finset (Fin n → F) := {c | c ∈ parityCheckCode (projectiveCheckMatrix e)}
  have hC : (parityCheckCode (projectiveCheckMatrix e) : Set (Fin n → F)) = C := by ext; simp [C]
  have hn : n * (Fintype.card F - 1) = Fintype.card F ^ m - 1 := by
    rw [← card_simplexPoint_mul F m, ← Fintype.card_congr e, Fintype.card_fin]
  rw [hC, isListDecodable_finset_iff]
  intro y
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : n = 0 := by
      have := Fintype.one_lt_card (α := F)
      rw [pow_zero, Nat.sub_self, mul_eq_zero] at hn
      omega
    exact (card_le_one_of_subsingleton _).trans (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by
    have h1 := Nat.one_lt_pow hm.ne' (Fintype.one_lt_card (α := F))
    rintro h
    rw [Nat.cast_eq_zero.mp h] at hn
    omega
  obtain ⟨c₀, h₀, hy⟩ := hammingCoveringRadius_le_iff.mp
    (hammingCoveringRadius_projectiveHamming hm e).le y
  have hd : (3 : ℕ∞) ≤ minDist (C : Set (Fin n → F)) :=
    hC ▸ (le_minDist_iff_hammingNorm _).mpr fun x hx hx0 => Nat.cast_le.mpr
      (three_le_card_ne_zero_of_projectiveCheckMatrix_mulVec_eq_zero e
        (mem_parityCheckCode.mp hx) hx0)
  have h := two_mul_card_hammingDist_le_two hd (by simpa [C] using h₀) hy
  have hset : #{c ∈ C | (hammingDist c y : ℝ) ≤ 2 / n * Fintype.card (Fin n)} =
      #{c ∈ C | hammingDist y c ≤ 2} := by
    refine congrArg card (filter_congr fun c _ => ?_)
    rw [Fintype.card_fin, div_mul_cancel₀ _ hn0, hammingDist_comm y c]
    norm_cast
  rw [hset]
  rw [Fintype.card_fin, Nat.sub_mul, one_mul, hn] at h
  have := Fintype.one_lt_card (α := F)
  omega

end Cslib.Code
