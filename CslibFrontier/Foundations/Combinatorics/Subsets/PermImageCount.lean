/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting permutations by their image on a finite subset

`Cslib.ForMathlib.Finset.card_filter_perm_image` counts images satisfying a predicate
on any finite type, including a product of finite sets.

A uniform permutation of `Fin n` maps a `k`-element subset `S_x` to each `k`-element subset `U`
equally often, `k! * (n - k)!` times (`Equiv.Perm.card_filter_image_eq`). Consequently, the number
of permutations `σ` whose image `S_x.image σ` satisfies a predicate `P` equals the number of
`k`-element subsets satisfying `P` multiplied by `k! * (n - k)!`
(`Cslib.ForMathlib.Finset.perm_image_card_eq_subset_card_mul`).
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- The permutations sending a fixed set to an allowed image have equal-sized fibers. -/
theorem card_filter_perm_image {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    #{σ : Equiv.Perm α | P (S.image σ)} =
      #{T ∈ powersetCard #S univ | P T} * (#S).factorial *
        (Fintype.card α - #S).factorial := by
  let A := (powersetCard #S univ).filter P
  have he (σ : Equiv.Perm α) : S.image σ ∈ A ↔ P (S.image σ) := by
    simp [A, mem_powersetCard, card_image_of_injective S σ.injective]
  have h := sum_card_fiberwise_eq_card_filter univ A (fun σ : Equiv.Perm α => S.image σ)
  simp only [he] at h
  rw [← h, mul_assoc]
  refine sum_const_nat fun T ht => ?_
  have hc := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  simp only [Equiv.Perm.card_filter_image_eq, hc, ↓reduceIte]

/-- Counting permutations of `Fin n` whose image on a `k`-element subset `S_x` satisfies `P`. -/
theorem perm_image_card_eq_subset_card_mul {n k : ℕ} (S_x : Finset (Fin n)) (hSx : S_x.card = k)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (univ.filter fun σ : Equiv.Perm (Fin n) => P (S_x.image (σ : Fin n → Fin n))).card =
      (univ.filter fun U : Finset (Fin n) => U.card = k ∧ P U).card *
        (k.factorial * (n - k).factorial) := by
  rw [card_filter_perm_image, hSx, Fintype.card_fin, mul_assoc]
  congr 2
  ext
  simp [and_comm]

end Cslib.ForMathlib.Finset
