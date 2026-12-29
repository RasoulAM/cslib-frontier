/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Combinatorics.SmallSubsets

/-!
# Rao / Alon–Babai–Itai support lower bound for `k`-wise independent distributions

If a distribution `X` on the `n`-bit hypercube `ι → Bool` is `k`-wise independent
(`IsKWiseSmallBias k 0 X`) and `ℱ` is a family of subsets of `ι` such that `#(symmDiff S T) ≤ k`
for all `S, T ∈ ℱ` (in particular whenever `#(S ∪ T) ≤ k`), then the weighted character vectors
`x ↦ √(X x).toReal * χ_S(x)` supported on `X.support` are orthonormal in `ℝ^{supp(X)}`
(`Cslib.BitString.orthonormal_weightedChi_of_isKWiseSmallBias`), and for a uniform multiset sample
space `a : Fin m → ι → Bool` the vectors `j ↦ (1 / √m) * χ_S(a j)` are orthonormal in `ℝ^m`
(`Cslib.BitString.orthonormal_sampleChi_of_isKWiseSmallBias`,
[O'Donnell, Exercise 6.28(a)][ODonnell2014]). Comparing dimensions gives `#ℱ ≤ X.support.ncard` and
`#ℱ ≤ m` (`Cslib.BitString.card_le_card_support_of_isKWiseSmallBias`,
`Cslib.BitString.card_le_of_isKWiseSmallBias_map`).

Choosing `ℱ` to be all subsets of size at most `k / 2` (for any `k`, matching even `k`), and
adjoining all subsets of size `(k + 1) / 2` containing a fixed coordinate `i₀` when `k` is odd,
gives the explicit Rao / Alon–Babai–Itai lower bounds
`X.support.ncard ≥ ∑_{j=0}^{k/2} C(n, j)` and (for odd `k` and nonempty `ι`)
`X.support.ncard ≥ ∑_{j=0}^{(k-1)/2} C(n, j) + C(n - 1, (k - 1) / 2)`
(`Cslib.BitString.sum_choose_le_card_support_of_isKWiseSmallBias`,
`Cslib.BitString.sum_choose_add_choose_le_card_support_of_isKWiseSmallBias_odd`,
[O'Donnell, Exercise 6.28(b)][ODonnell2014]; Rao, 1947; Alon, Babai, and Itai, 1986).

## Main definitions

* `Cslib.BitString.weightedChi`: the `L²(X)`-weighted character vector on `X.support`.
* `Cslib.BitString.sampleChi`: the normalized character vector `(1 / √m) χ_S|_A` of a multiset
  sample space `a : Fin m → ι → Bool`.

## Main results

* `Cslib.BitString.orthonormal_sampleChi_of_isKWiseSmallBias`,
  `Cslib.BitString.card_le_of_isKWiseSmallBias_map`: Exercise 6.28(a) for multiset sample spaces.
* `Cslib.BitString.orthonormal_weightedChi_of_isKWiseSmallBias`,
  `Cslib.BitString.card_le_card_support_of_isKWiseSmallBias`: general support-size lower bound for
  any `k`-wise independent distribution.
* `Cslib.BitString.sum_choose_le_card_support_of_isKWiseSmallBias`,
  `Cslib.BitString.sum_choose_add_choose_le_card_support_of_isKWiseSmallBias_odd`,
  `Cslib.BitString.sum_choose_le_of_isKWiseSmallBias_map`,
  `Cslib.BitString.sum_choose_add_choose_le_of_isKWiseSmallBias_map_odd`: Rao / Alon–Babai–Itai
  lower bounds on support size and multiset size.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 6.28][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section OrthonormalityAndSupportBound

/-- The `L²(X)`-weighted character vector `x ↦ √(X x).toReal * χ_S(x)` restricted to
`X.support`, viewed in `EuclideanSpace ℝ X.support`. -/
noncomputable def weightedChi (X : PMF (ι → Bool)) (S : Finset ι) :
    EuclideanSpace ℝ X.support :=
  WithLp.toLp 2 fun x => Real.sqrt (X x.val).toReal * chi ℝ S x.val

/-- The normalized character vector `j ↦ (1 / √m) * χ_S(a j)` of a multiset sample space
`a : Fin m → ι → Bool`, viewed in `EuclideanSpace ℝ (Fin m)`
[O'Donnell, Exercise 6.28(a)][ODonnell2014]. -/
noncomputable def sampleChi {m : ℕ} (a : Fin m → ι → Bool) (S : Finset ι) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j => (Real.sqrt (m : ℝ))⁻¹ * chi ℝ S (a j)

private theorem inner_weightedChi (X : PMF (ι → Bool)) [Fintype X.support] (S T : Finset ι) :
    ⟪weightedChi X S, weightedChi X T⟫ = bias X (symmDiff S T) := by
  classical
  rw [PiLp.inner_apply]
  have hterm : ∀ x : X.support,
      (weightedChi X T).ofLp x * (weightedChi X S).ofLp x =
        (X x.val).toReal * chi ℝ (symmDiff S T) x.val := fun x => by
    simp only [weightedChi, WithLp.ofLp_toLp]
    calc Real.sqrt (X x.val).toReal * chi ℝ T x.val *
          (Real.sqrt (X x.val).toReal * chi ℝ S x.val)
        = (Real.sqrt (X x.val).toReal * Real.sqrt (X x.val).toReal) *
            (chi ℝ S x.val * chi ℝ T x.val) := by ring
      _ = (X x.val).toReal * chi ℝ (symmDiff S T) x.val := by
          rw [Real.mul_self_sqrt ENNReal.toReal_nonneg, chi_mul_chi]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_congr _ _ hterm, bias]
  have hsum : ∑ x : X.support, (X x.val).toReal * chi ℝ (symmDiff S T) x.val =
      ∑ x ∈ univ.filter (· ∈ X.support), (X x).toReal * chi ℝ (symmDiff S T) x := by
    rw [← Finset.sum_coe_sort (univ.filter (· ∈ X.support))]
    refine Fintype.sum_equiv
      { toFun := fun x => ⟨x.val, mem_filter.2 ⟨mem_univ x.val, x.property⟩⟩
        invFun := fun x => ⟨x.val, (mem_filter.1 x.property).right⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  rw [hsum]
  refine Finset.sum_subset (subset_univ _) fun x _ hx => ?_
  have hzero : X x = 0 := by
    by_contra hne
    exact hx (mem_filter.2 ⟨mem_univ x, (PMF.mem_support_iff X x).2 hne⟩)
  simp [hzero]

private theorem inner_sampleChi {m : ℕ} [NeZero m] (a : Fin m → ι → Bool) (S T : Finset ι) :
    ⟪sampleChi a S, sampleChi a T⟫ =
      bias ((PMF.uniformOfFintype (Fin m)).map a) (symmDiff S T) := by
  rw [PiLp.inner_apply, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, sampleChi, WithLp.ofLp_toLp]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (Real.sqrt (m : ℝ))⁻¹ * chi ℝ T (a j) * ((Real.sqrt (m : ℝ))⁻¹ * chi ℝ S (a j))
      = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))⁻¹ * (chi ℝ S (a j) * chi ℝ T (a j)) := by ring
    _ = (m : ℝ)⁻¹ * chi ℝ (symmDiff S T) (a j) := by
        rw [Real.mul_self_sqrt hm, chi_mul_chi]

private theorem bias_symmDiff_eq_zero_of_ne {k : ℕ} {X : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k 0 X) {S T : Finset ι} (hne : S ≠ T)
    (hcard : #(symmDiff S T) ≤ k) : bias X (symmDiff S T) = 0 := by
  have hne' : (symmDiff S T).Nonempty := Finset.ne_empty_iff_nonempty.1 fun hemp =>
    hne (symmDiff_eq_bot.1 hemp)
  have h := hX (symmDiff S T) hne' hcard
  exact abs_nonpos_iff.1 h

/-- **Orthonormality of `L²(X)` characters under `k`-wise independence**: if `X` is `k`-wise
independent and `#(symmDiff S T) ≤ k` for all `S, T ∈ ℱ`, then `{weightedChi X S : S ∈ ℱ}` is
orthonormal in `EuclideanSpace ℝ X.support`. -/
theorem orthonormal_weightedChi_of_isKWiseSmallBias {k : ℕ} {X : PMF (ι → Bool)}
    [Fintype X.support] (hX : IsKWiseSmallBias k 0 X) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ S ∈ ℱ, ∀ T ∈ ℱ, #(symmDiff S T) ≤ k) :
    Orthonormal ℝ (fun S : ℱ => weightedChi X S.val) := by
  rw [orthonormal_iff_ite]
  intro S T
  rw [inner_weightedChi]
  by_cases hST : S = T
  · subst hST
    simp
  · rw [ite_eq_right hST]
    exact bias_symmDiff_eq_zero_of_ne hX (fun h => hST (Subtype.ext h))
      (hℱ S.val S.property T.val T.property)

/-- **Orthonormality of normalized characters on a `k`-wise independent multiset**
[O'Donnell, Exercise 6.28(a)][ODonnell2014]: if `a : Fin m → ι → Bool` is a `k`-wise independent
multiset sample space and `#(symmDiff S T) ≤ k` for all `S, T ∈ ℱ`, then
`{sampleChi a S : S ∈ ℱ}` is orthonormal in `EuclideanSpace ℝ (Fin m)`. -/
theorem orthonormal_sampleChi_of_isKWiseSmallBias {k m : ℕ} [NeZero m] {a : Fin m → ι → Bool}
    (ha : IsKWiseSmallBias k 0 ((PMF.uniformOfFintype (Fin m)).map a)) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ S ∈ ℱ, ∀ T ∈ ℱ, #(symmDiff S T) ≤ k) :
    Orthonormal ℝ (fun S : ℱ => sampleChi a S.val) := by
  rw [orthonormal_iff_ite]
  intro S T
  rw [inner_sampleChi]
  by_cases hST : S = T
  · subst hST
    simp
  · rw [ite_eq_right hST]
    exact bias_symmDiff_eq_zero_of_ne ha (fun h => hST (Subtype.ext h))
      (hℱ S.val S.property T.val T.property)

/-- **General dimension bound on support size**: if `X` is `k`-wise independent and
`#(symmDiff S T) ≤ k` for all `S, T ∈ ℱ`, then `#ℱ ≤ X.support.ncard`. -/
theorem card_le_card_support_of_isKWiseSmallBias {k : ℕ} {X : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k 0 X) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ S ∈ ℱ, ∀ T ∈ ℱ, #(symmDiff S T) ≤ k) :
    #ℱ ≤ X.support.ncard := by
  classical
  have hli := (orthonormal_weightedChi_of_isKWiseSmallBias hX hℱ).linearIndependent
  have hle := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hle
  exact hle

/-- **Multiset size lower bound** [O'Donnell, Exercise 6.28(a)][ODonnell2014]: if
`a : Fin m → ι → Bool` is a `k`-wise independent multiset sample space and `#(symmDiff S T) ≤ k`
for all `S, T ∈ ℱ`, then `#ℱ ≤ m`. -/
theorem card_le_of_isKWiseSmallBias_map {k m : ℕ} [NeZero m] {a : Fin m → ι → Bool}
    (ha : IsKWiseSmallBias k 0 ((PMF.uniformOfFintype (Fin m)).map a)) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ S ∈ ℱ, ∀ T ∈ ℱ, #(symmDiff S T) ≤ k) :
    #ℱ ≤ m := by
  have hli := (orthonormal_sampleChi_of_isKWiseSmallBias ha hℱ).linearIndependent
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hle

end OrthonormalityAndSupportBound

section ExplicitFamiliesAndRaoBound

/-- **Even-`k` subset family** [O'Donnell, Exercise 6.28(b)][ODonnell2014]: all subsets of size at
most `k / 2` have pairwise unions of size at most `k`, and their count is
`∑ j ∈ range (k / 2 + 1), C(n, j)`. -/
private theorem exists_union_card_le_even (k : ℕ) :
    ∃ ℱ : Finset (Finset ι),
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, #(S ∪ T) ≤ k) ∧
      #ℱ = ∑ j ∈ range (k / 2 + 1), (Fintype.card ι).choose j := by
  refine ⟨univ.filter fun S : Finset ι => #S ≤ k / 2, fun S hS T hT => ?_,
    Finset.card_filter_card_le_eq_sum_choose _⟩
  have hSc := (mem_filter.1 hS).right
  have hTc := (mem_filter.1 hT).right
  exact (card_union_le S T).trans (by omega)

/-- **Odd-`k` subset family** [O'Donnell, Exercise 6.28(b)][ODonnell2014]: for odd `k` and nonempty
`ι`, taking all subsets of size at most `(k - 1) / 2` together with all subsets of size
`(k + 1) / 2` containing a fixed coordinate gives a family `ℱ` with `#(S ∪ T) ≤ k` for all
`S, T ∈ ℱ` and `#ℱ = ∑ j ∈ range ((k - 1) / 2 + 1), C(n, j) + C(n - 1, (k - 1) / 2)`. -/
private theorem exists_union_card_le_odd [Nonempty ι] {k : ℕ} (hk : Odd k) :
    ∃ ℱ : Finset (Finset ι),
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, #(S ∪ T) ≤ k) ∧
      #ℱ = (∑ j ∈ range ((k - 1) / 2 + 1), (Fintype.card ι).choose j) +
        (Fintype.card ι - 1).choose ((k - 1) / 2) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set r := (k - 1) / 2
  have hk_eq : k = 2 * r + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  let A : Finset (Finset ι) := univ.filter fun S => #S ≤ r
  let B : Finset (Finset ι) := (univ.powersetCard (r + 1)).filter fun S => {i₀} ⊆ S
  have hdisj : Disjoint A B := Finset.disjoint_left.2 fun S hSA hSB => by
    have h1 := (mem_filter.1 hSA).right
    have h2 := (mem_powersetCard.1 (mem_filter.1 hSB).left).right
    omega
  refine ⟨A ∪ B, fun S hS T hT => ?_, ?_⟩
  · rcases mem_union.1 hS with hSA | hSB
    · rcases mem_union.1 hT with hTA | hTB
      · have h1 := (mem_filter.1 hSA).right
        have h2 := (mem_filter.1 hTA).right
        exact (card_union_le S T).trans (by omega)
      · have h1 := (mem_filter.1 hSA).right
        have h2 := (mem_powersetCard.1 (mem_filter.1 hTB).left).right
        exact (card_union_le S T).trans (by omega)
    · rcases mem_union.1 hT with hTA | hTB
      · have h1 := (mem_powersetCard.1 (mem_filter.1 hSB).left).right
        have h2 := (mem_filter.1 hTA).right
        exact (card_union_le S T).trans (by omega)
      · have hScard := (mem_powersetCard.1 (mem_filter.1 hSB).left).right
        have hTcard := (mem_powersetCard.1 (mem_filter.1 hTB).left).right
        have hSmem : i₀ ∈ S := singleton_subset_iff.1 (mem_filter.1 hSB).right
        have hTmem : i₀ ∈ T := singleton_subset_iff.1 (mem_filter.1 hTB).right
        have hinter : 1 ≤ #(S ∩ T) := card_pos.2 ⟨i₀, mem_inter.2 ⟨hSmem, hTmem⟩⟩
        have hu := card_union_add_card_inter S T
        omega
  · have hBcard : #B = (Fintype.card ι - 1).choose r := by
      simpa [B] using Finset.card_powersetCard_filter_subset (s := (univ : Finset ι))
        (t := {i₀}) (k := r + 1) (subset_univ _) (by simp)
    rw [card_union_of_disjoint hdisj, Finset.card_filter_card_le_eq_sum_choose r, hBcard]

/-- **Rao / Alon–Babai–Itai lower bound on support size**
[O'Donnell, Exercise 6.28][ODonnell2014]: any `k`-wise independent distribution `X` on `ι → Bool`
has support size at least `∑_{j=0}^{k/2} C(|ι|, j)`. -/
theorem sum_choose_le_card_support_of_isKWiseSmallBias {k : ℕ} {X : PMF (ι → Bool)}
    (hX : IsKWiseSmallBias k 0 X) :
    ∑ j ∈ range (k / 2 + 1), (Fintype.card ι).choose j ≤ X.support.ncard := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_union_card_le_even (ι := ι) k
  rw [← hcard]
  exact card_le_card_support_of_isKWiseSmallBias hX fun S hS T hT =>
    (card_le_card symmDiff_subset_union).trans (hℱ S hS T hT)

/-- **Odd-`k` Rao / Alon–Babai–Itai lower bound on support size**
[O'Donnell, Exercise 6.28][ODonnell2014]: for odd `k` and nonempty `ι`, any `k`-wise independent
distribution `X` on `ι → Bool` has support size at least
`∑_{j=0}^{(k-1)/2} C(|ι|, j) + C(|ι| - 1, (k - 1) / 2)`. -/
theorem sum_choose_add_choose_le_card_support_of_isKWiseSmallBias_odd [Nonempty ι] {k : ℕ}
    (hk : Odd k) {X : PMF (ι → Bool)} (hX : IsKWiseSmallBias k 0 X) :
    (∑ j ∈ range ((k - 1) / 2 + 1), (Fintype.card ι).choose j) +
      (Fintype.card ι - 1).choose ((k - 1) / 2) ≤ X.support.ncard := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_union_card_le_odd (ι := ι) hk
  rw [← hcard]
  exact card_le_card_support_of_isKWiseSmallBias hX fun S hS T hT =>
    (card_le_card symmDiff_subset_union).trans (hℱ S hS T hT)

/-- **Rao / Alon–Babai–Itai lower bound on multiset size**
[O'Donnell, Exercise 6.28][ODonnell2014]: any `k`-wise independent multiset `a : Fin m → ι → Bool`
has size `m ≥ ∑_{j=0}^{k/2} C(|ι|, j)`. -/
theorem sum_choose_le_of_isKWiseSmallBias_map {k m : ℕ} [NeZero m] {a : Fin m → ι → Bool}
    (ha : IsKWiseSmallBias k 0 ((PMF.uniformOfFintype (Fin m)).map a)) :
    ∑ j ∈ range (k / 2 + 1), (Fintype.card ι).choose j ≤ m := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_union_card_le_even (ι := ι) k
  rw [← hcard]
  exact card_le_of_isKWiseSmallBias_map ha fun S hS T hT =>
    (card_le_card symmDiff_subset_union).trans (hℱ S hS T hT)

/-- **Odd-`k` Rao / Alon–Babai–Itai lower bound on multiset size**
[O'Donnell, Exercise 6.28][ODonnell2014]: for odd `k` and nonempty `ι`, any `k`-wise independent
multiset `a : Fin m → ι → Bool` has size
`m ≥ ∑_{j=0}^{(k-1)/2} C(|ι|, j) + C(|ι| - 1, (k - 1) / 2)`. -/
theorem sum_choose_add_choose_le_of_isKWiseSmallBias_map_odd [Nonempty ι] {k m : ℕ} [NeZero m]
    (hk : Odd k) {a : Fin m → ι → Bool}
    (ha : IsKWiseSmallBias k 0 ((PMF.uniformOfFintype (Fin m)).map a)) :
    (∑ j ∈ range ((k - 1) / 2 + 1), (Fintype.card ι).choose j) +
      (Fintype.card ι - 1).choose ((k - 1) / 2) ≤ m := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_union_card_le_odd (ι := ι) hk
  rw [← hcard]
  exact card_le_of_isKWiseSmallBias_map ha fun S hS T hT =>
    (card_le_card symmDiff_subset_union).trans (hℱ S hS T hT)

end ExplicitFamiliesAndRaoBound

end Cslib.BitString
