/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Assignment.TropicalRank
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Separation of min-plus ranks on the ordinary identity matrix

The matrix `Cₙ` of [MaclaganSturmfels2014], (5.3.5), has cost one on the diagonal
and zero elsewhere. Zero-cost routes through one intermediate vertex form a rectangle
avoiding the diagonal. The possible source sets therefore encode an antichain.
-/

public section

namespace Cslib.Algorithms.Tropical

open Finset Lean.Assignment

variable {n r : ℕ} {G : Type*} [AddCommGroup G] [One G] [LinearOrder G]
  [IsOrderedAddMonoid G] [ZeroLEOneClass G] [NeZero (1 : G)]

private theorem choose_bound {X : Matrix (Fin n) (Fin r) G} {Y : Matrix (Fin r) (Fin n) G}
    (h : IsFactorization 1 X Y) : n ≤ r.choose (r / 2) := by
  classical
  let S (i : Fin n) := univ.filter fun k => ∃ j, X i k + Y k j = 0
  have sep {i j : Fin n} (hij : S i ⊆ S j) : i = j := by
    by_contra hne
    obtain ⟨k, hk⟩ := (h i j).1
    simp only [Matrix.one_apply, ite_eq_right hne] at hk
    obtain ⟨l, hl⟩ := (mem_filter.mp (hij (mem_filter.mpr ⟨mem_univ k, j, hk⟩))).2
    have low : 0 ≤ X i k + Y k l := by
      apply le_trans _ ((h i l).2 ⟨k, rfl⟩)
      rw [Matrix.one_apply]
      split <;> simp
    have pos : 0 < X j k + Y k j := by
      apply lt_of_lt_of_le _ ((h j j).2 ⟨k, rfl⟩)
      simp
    have he : X i k + Y k l + (X j k + Y k j) = 0 := by
      rw [add_add_add_comm, add_comm (Y k l), ← add_add_add_comm, hk, hl, zero_add]
    exact (add_pos_of_nonneg_of_pos low pos).ne' he
  have ha : IsAntichain (· ⊆ ·) (↑(univ.image S) : Set (Finset (Fin r))) := by
    intro a ha b hb hne hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact hne (congrArg S (sep hab))
  have hinj : Function.Injective S := fun _ _ h => sep h.subset
  simpa only [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] using ha.sperner

omit [NeZero (1 : G)] in
private theorem factor_of_choose [NeZero r] (hn : n ≤ r.choose (r / 2)) :
    ∃ (X : Matrix (Fin n) (Fin r) G) (Y : Matrix (Fin r) (Fin n) G), IsFactorization 1 X Y := by
  let A := powersetCard (r / 2) (univ : Finset (Fin r))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card A by simpa [A, card_powersetCard] using hn)
  let S (i : Fin n) := (e i).val
  have size (i : Fin n) : (S i).card = r / 2 := (mem_powersetCard.mp (e i).property).2
  let X := Matrix.of fun i k => if k ∈ S i then (1 : G) else 0
  let Y := Matrix.of fun k j => if k ∈ S j then (0 : G) else 1
  refine ⟨X, Y, fun i j => ?_⟩
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have he (k : Fin r) : X i k + Y k i = 1 := by
      by_cases hk : k ∈ S i <;> simp [X, Y, hk]
    refine ⟨⟨0, by simpa using he 0⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp [he]
  rw [ite_eq_right hij]
  have hns : ¬ S j ⊆ S i := fun h => hij (e.injective (Subtype.ext
    (eq_of_subset_of_card_le h ((size i).trans (size j).symm).le).symm))
  obtain ⟨k, hkj, hki⟩ := not_subset.mp hns
  refine ⟨⟨k, by simp [X, Y, hkj, hki]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact add_nonneg (by simp [X]; split <;> simp) (by simp [Y]; split <;> simp)

/-- Proposition 5.3.9. The minimum number of two-leg routes is the first positive
width whose middle binomial coefficient accommodates every index. -/
theorem barvinokRank_one_le_iff [NeZero n] :
    barvinokRank (1 : Matrix (Fin n) (Fin n) G) ≤ r ↔ 0 < r ∧ n ≤ r.choose (r / 2) := by
  rw [barvinokRank_le_iff]
  constructor
  · rintro ⟨X, Y, h⟩
    obtain ⟨k, _⟩ := (h 0 0).1
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) k.isLt, choose_bound h⟩
  · rintro ⟨hr, hn⟩
    have : NeZero r := ⟨hr.ne'⟩
    exact factor_of_choose hn

/-- Complete the partial matching of equal labels to a permutation. -/
private theorem align (u v : Fin r ↪ Fin n) :
    ∃ p : Equiv.Perm (Fin r), ∀ i j, u i = v j → p i = j := by
  let P := {q : Fin r × Fin r // u q.1 = v q.2}
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (fun q : P => q.val.1)
    (fun q : P => q.val.2)
    (fun a b h => Subtype.ext (Prod.ext h (v.injective
      (a.property.symm.trans ((congrArg u h).trans b.property)))))
    (fun a b h => Subtype.ext (Prod.ext (u.injective
      (a.property.trans ((congrArg v h).trans b.property.symm))) h))
  exact ⟨p, fun i j h => hp ⟨(i, j), h⟩⟩

omit [NeZero (1 : G)] in
private theorem no_large_minor (hr : 2 < r) (u v : Fin r ↪ Fin n) :
    IsTropicallySingular (tropicalCostMatrix fun p =>
      (1 : Matrix (Fin n) (Fin n) G) (u p.1) (v p.2)) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨p, hp⟩ := align u v
  by_contra hn
  obtain ⟨σ, hs⟩ := (not_isTropicallySingular_iff _).mp hn
  have eq (a : Fin r) (ha : a ≠ 0) : (Equiv.addRight a).trans p = σ := by
    by_contra he
    apply (hs _ he).not_ge
    apply sum_le_sum
    intro i _
    have hne : u i ≠ v (p (i + a)) := by
      intro h
      exact ha (add_left_cancel (show i + a = i + 0 by
        rw [add_zero]; exact (p.injective (hp _ _ h)).symm))
    change (1 : Matrix (Fin n) (Fin n) G) (u i) (v (p (i + a))) ≤ _
    rw [Matrix.one_apply, ite_eq_right hne, Matrix.one_apply]
    split <;> simp
  have h := (eq ⟨1, by omega⟩ (by simp)).trans (eq ⟨2, hr⟩ (by simp)).symm
  have bad := p.injective (DFunLike.congr_fun h 0)
  simp at bad

/-- Example 5.3.18. A principal pair has a unique minimum, whereas in every larger
minor two different shifts of the aligned columns avoid every diagonal entry. -/
theorem tropicalRank_one (hn : 2 ≤ n) :
    tropicalRank (1 : Matrix (Fin n) (Fin n) G) = 2 := by
  let M : Matrix (Fin n) (Fin n) G := 1
  have h := isGreatest_tropicalRank M
  refine le_antisymm (le_of_not_gt fun hk => ?_) (h.2 ?_)
  · obtain ⟨u, v, hm⟩ := h.1
    exact hm (no_large_minor hk u v)
  let e := Fin.castLEEmb hn
  refine ⟨e, e, (not_isTropicallySingular_iff _).mpr ⟨Equiv.swap 0 1, ?_⟩⟩
  intro τ hτ
  have ht : τ = 1 := by
    have : ∀ σ : Equiv.Perm (Fin 2), σ ≠ Equiv.swap 0 1 → σ = 1 := by decide
    exact this τ hτ
  simp only [M, Fin.sum_univ_two, ht, Matrix.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.Perm.one_apply]
  simp

/-- Arbitrarily large factor width even at tropical rank two. -/
theorem exists_tropicalRank_two_and_barvinokRank_gt (r : ℕ) :
    ∃ n, tropicalRank (1 : Matrix (Fin n) (Fin n) G) = 2 ∧
      r < barvinokRank (1 : Matrix (Fin n) (Fin n) G) := by
  refine ⟨r.choose (r / 2) + 2, tropicalRank_one (by omega), lt_of_not_ge fun h => ?_⟩
  have := (barvinokRank_one_le_iff.mp h).2
  omega

-- Example 5.3.10: four factors suffice at size six, three do not.
private example : barvinokRank (1 : Matrix (Fin 6) (Fin 6) ℤ) = 4 := by
  apply le_antisymm (barvinokRank_one_le_iff.mpr (by decide))
  exact Nat.lt_of_not_ge fun h => (by decide : ¬ (0 < 3 ∧ 6 ≤ Nat.choose 3 (3 / 2)))
    (barvinokRank_one_le_iff.mp h)

end Cslib.Algorithms.Tropical
