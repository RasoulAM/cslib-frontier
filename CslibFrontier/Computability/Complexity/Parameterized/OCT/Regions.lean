/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Dimension
public import Mathlib.Data.Finset.Powerset

/-!
# A frequency cover from bounded layers

Keep the smaller layers directly. In the final layer, inspect only subsets of sets
in the layer. For each such subset, collect the labels occurring frequently among
its extensions. A double count bounds the size of this region. If a label is
missing, adding it to the subset decreases the number of extensions geometrically.

## Main definitions

* `Cslib.Complexity.OCT.Regions.region` collects labels meeting the frequency threshold.
* `Cslib.Complexity.OCT.Regions.build` constructs the family of candidate regions.

## Main results

* `Cslib.Complexity.OCT.Regions.build_spec` bounds the size and number of regions
  and covers every set whose small subsets all occur in their respective layers.

## References

Adapted from SiliconRaven's [OCT/Regions.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Regions.lean
-/

public section

namespace Cslib.Complexity.OCT.Regions

open Finset
variable {U : Type*} [DecidableEq U] [Fintype U]

/-- A finite family of candidate vertex sets. -/
abbrev Family (U : Type*) := Finset (Finset U)

/-- Number of sets in a layer containing the given subset. -/
@[expose] def weight (F : Family U) (J : Finset U) : ℕ := (F.filter (J ⊆ ·)).card

/-- Include a label when adding it reduces the extension count by at most a factor of `B`. -/
@[expose] def region (B : ℕ) (F : Family U) (J : Finset U) : Finset U :=
  univ.filter fun u => weight F J ≤ B * weight F (insert u J)

omit [Fintype U] in
private theorem positive (F : Family U) (J : Finset U) :
    0 < weight F J ↔ J ∈ F.biUnion powerset := by
  simp [weight, card_pos, filter_nonempty_iff]

private theorem mass (F : Family U) (J : Finset U) (b : ℕ) (hsize : ∀ Z ∈ F, Z.card ≤ b) :
    ∑ u : U, weight F (insert u J) ≤ b * weight F J := by
  let A := F.filter (J ⊆ ·)
  have eqn (u : U) : weight F (insert u J) = (A.filter (u ∈ ·)).card := by
    unfold weight
    congr 1
    ext Z
    simp [A, insert_subset_iff, and_left_comm, and_comm, and_assoc]
  simp_rw [eqn, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ A, b := sum_le_sum fun Z hz => by simpa using hsize Z (mem_filter.mp hz).1
    _ = _ := by simp [weight, A, mul_comm]

private theorem region_size (B b : ℕ) (F : Family U) (J : Finset U) (hj : J ∈ F.biUnion powerset)
    (size : ∀ Z ∈ F, Z.card ≤ b) : (region B F J).card ≤ B * b := by
  apply Nat.le_of_mul_le_mul_right _ ((positive F J).mpr hj)
  calc
    _ = ∑ _ ∈ region B F J, weight F J := by simp
    _ ≤ ∑ u ∈ region B F J, B * weight F (insert u J) :=
      sum_le_sum (fun _ hu => (mem_filter.mp hu).2)
    _ ≤ ∑ u : U, B * weight F (insert u J) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact Nat.mul_le_mul_left _ (mass F J b size)

private theorem covers (B b : ℕ) (F : Family U) (X : Finset U)
    (small : F.card < B ^ b) (large : b ≤ X.card)
    (listed : ∀ Y ⊆ X, Y.card = b → Y ∈ F) :
    ∃ J ∈ F.biUnion powerset, X ⊆ region B F J := by
  have extn (J : Finset U) (sub : J ⊆ X) (valid : J.card ≤ b) : J ∈ F.biUnion powerset := by
    obtain ⟨Y, jY, yX, cnt⟩ := exists_subsuperset_card_eq sub valid large
    exact mem_biUnion.mpr ⟨Y, listed Y yX cnt, mem_powerset.mpr jY⟩
  have find (i : ℕ) : ∀ J ⊆ X, J.card + i ≤ b → weight F J < B ^ i →
      ∃ Z ∈ F.biUnion powerset, X ⊆ region B F Z := by
    induction i with
    | zero =>
      intro J hJ sz h
      have hpos := (positive F J).mpr (extn J hJ (by omega))
      simp only [pow_zero] at h
      omega
    | succ i ih =>
      intro J hJ sz h
      by_cases hit : X ⊆ region B F J
      · exact ⟨J, extn J hJ (by omega), hit⟩
      obtain ⟨u, hu, miss⟩ := not_subset.mp hit
      have rare : B * weight F (insert u J) < weight F J := by simpa [region] using miss
      have next : weight F (insert u J) < B ^ i := by
        rw [pow_succ'] at h
        exact Nat.lt_of_mul_lt_mul_left (rare.trans h)
      have bound := card_insert_le u J
      exact ih (insert u J) (insert_subset hu hJ) (by omega) next
  exact find b ∅ (by simp) (by simp) (by simpa [weight] using small)

/-- Use the lower layers directly and take the frequency regions of the top layer. -/
@[expose] def build (m b : ℕ) (L : ℕ → Family U) : Family U :=
  (range b).biUnion L ∪ ((L b).biUnion powerset).image (region (Dimension.B m b) (L b))

/-- Every set whose subsets up to size `b` are listed lies in a candidate region.
The size and count bounds hold for the whole family, independently of that set. -/
theorem build_spec (m b : ℕ) (L : ℕ → Family U) (hb : 0 < b) (hm : b ≤ m)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card ≤ j)
    (cnt : ∀ j ≤ b, (L j).card ≤ Dimension.d m j) :
    let C := build m b L
    (∀ X, (∀ j ≤ b, ∀ Y ⊆ X, Y.card = j → Y ∈ L j) → ∃ J ∈ C, X ⊆ J) ∧
      (∀ J ∈ C, J.card * b ≤ 101 * m ^ 2) ∧
      C.card ≤ maxRegions m b := by
  let B := Dimension.B m b
  have sz := size b le_rfl
  have cardB := cnt b le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    by_cases hx : X.card < b
    · exact ⟨X, mem_union_left _ (mem_biUnion.mpr
        ⟨X.card, mem_range.mpr hx, hX _ hx.le _ Subset.rfl rfl⟩), Subset.rfl⟩
    obtain ⟨J, hj, inc⟩ := covers B b (L b) X
      (cardB.trans_lt (Dimension.saturation hb hm)) (by omega) (hX b le_rfl)
    exact ⟨_, mem_union_right _ (mem_image.mpr ⟨J, hj, rfl⟩), inc⟩
  · intro J hj
    have h : J.card ≤ B * b := by
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨j, jb, mem⟩ := mem_biUnion.mp hj
        have le := (mem_range.mp jb).le
        exact (size j le J mem).trans (le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      obtain ⟨Y, hy, rfl⟩ := mem_image.mp hj
      exact region_size B b (L b) Y hy sz
    exact (Nat.mul_le_mul_right b h).trans (Dimension.region_bound hm)
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · refine card_biUnion_le.trans ((sum_le_sum (fun j hj => cnt j (mem_range.mp hj).le)).trans ?_)
      exact sum_le_sum_of_subset (range_mono (by omega))
    · apply card_image_le.trans
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (g := fun _ => 2 ^ b) fun Y hY => ?_).trans ?_
      · rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (sz Y hY)
      simpa [mul_comm] using Nat.mul_le_mul_left (2 ^ b) cardB

-- Each label occurs in exactly half the sets, so equality at the threshold is enough.
private example : region 2 {{false}, {true}} ∅ = univ := by decide

-- Degree zero cannot cover a nonempty set even if every zero-element subset is listed.
private example : ¬ ∃ J ∈ build 1 0 (fun _ => ({∅} : Family Bool)), {false} ⊆ J := by
  decide

end Cslib.Complexity.OCT.Regions
