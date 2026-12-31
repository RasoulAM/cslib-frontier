/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Code.ProjectiveHamming
import Mathlib.Algebra.Field.ZMod

/-!
# Restricting a syndrome class to a smaller alphabet

For Exercise 2.23 of [GuruswamiRudraSudan2025], restrict the ambient alphabet before
choosing a largest syndrome class. The resulting code need not be linear.
-/

public section

namespace Cslib.Code

open Finset

/-- Some syndrome on the restricted cube keeps at least the average number of words
and inherits the distance of the kernel. -/
theorem exists_subalphabet_code {ι κ F α : Type*} [Fintype ι] [Fintype κ]
    [Field F] [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α]
    (H : Matrix κ ι F) (e : α ↪ F) :
    ∃ C : Finset (ι → α), Fintype.card α ^ Fintype.card ι ≤
      Fintype.card F ^ Fintype.card κ * C.card ∧
      minDist (parityCheckCode H : Set (ι → F)) ≤ minDist (C : Set (ι → α)) := by
  classical
  let f (x : ι → α) := syndrome H (e ∘ x)
  let S (s : κ → F) := univ.filter fun x => f x = s
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun s => (S s).card) univ_nonempty
  refine ⟨S s, ?_, le_minDist_iff.mpr ?_⟩
  · have h := sum_le_sum (s := univ) hs
    simp only [S, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true, card_univ,
      Fintype.card_fun, sum_const, smul_eq_mul] at h
    exact h
  · intro x hx y hy hxy
    have hin : e ∘ x ≠ e ∘ y := fun h => hxy (funext fun i => e.injective (congrFun h i))
    have hd := le_minDist_iff.mp (minDist_parityCheckCode_le_syndrome_preimage H s)
      (e ∘ x) (mem_filter.mp hx).2 (e ∘ y) (mem_filter.mp hy).2 hin
    rwa [show hammingDist (e ∘ x) (e ∘ y) = hammingDist x y from
      hammingDist_comp (fun _ => e) (fun _ => e.injective)] at hd

/-- For every redundancy, a six-letter code of length `(7^r-1)/6`
and distance at least three retains at least `6^n / (6n+1)` words. -/
theorem exists_sixary_distance_three (r : ℕ) :
    ∃ (n : ℕ) (C : Finset (Fin n → Fin 6)), n * 6 = 7 ^ r - 1 ∧
      6 ^ n ≤ 7 ^ r * C.card ∧ 3 ≤ minDist (C : Set (Fin n → Fin 6)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let E := (Fintype.equivFin (SimplexPoint (ZMod 7) r)).symm
  let e := (Fin.castLEEmb (by decide : 6 ≤ 7)).trans
    (Fintype.equivFinOfCardEq (ZMod.card 7)).symm.toEmbedding
  obtain ⟨C, hc, hd⟩ := exists_subalphabet_code (projectiveCheckMatrix E) e
  refine ⟨_, C, ?_, ?_, le_trans ?_ hd⟩
  · simpa [ZMod.card] using card_simplexPoint_mul (ZMod 7) r
  · simpa [ZMod.card] using hc
  · exact (le_minDist_iff_hammingNorm _).mpr fun x hx hx0 =>
      Nat.cast_le.mpr (three_le_card_ne_zero_of_projectiveCheckMatrix_mulVec_eq_zero E
        (mem_parityCheckCode.mp hx) hx0)

end Cslib.Code
