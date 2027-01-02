/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.ErasureChannel
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Probability.Coding.ErasureAchievability

/-!
# Reliable linear transmission through erasures

Exercise 6.7(4) of [GuruswamiRudraSudan2025]. Here `η` denotes retention, so the book's
erasure probability is `1 - η`. Select a worst message separately for every candidate code
before averaging. The exponent is uniform in the dimension for rates below a fixed ceiling.
-/

public section

namespace Cslib.Code

open Finset Probability Real
open scoped unitInterval

private theorem no_erasure_failure {F : Type*} [Finite F] {n : ℕ} {η : I}
    (hb : n = 0 ∨ η.val = 1) {C : Set (Fin n → F)} (c : C) :
    (PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
      {y | uniqueErasureDecode C y ≠ some c} = 0 := by
  classical
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro y hy hfail
  have ha := erasureAgrees_of_mem_support η hy
  have he := (uniqueErasureDecode_ne_some_iff_eq_none_of_agrees _ c y ha).mp hfail
  apply (uniqueErasureDecode_eq_none_iff _ _).mp he
  refine ⟨c, ha, fun z hz => Subtype.ext (funext fun i => ?_)⟩
  cases hi : y i with
  | some a =>
    exact (erasureAgrees_iff.mp hz i a hi).trans (erasureAgrees_iff.mp ha i a hi).symm
  | none =>
    have hfull := hb.resolve_left (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
    have hi' := (PMF.mem_support_pi_iff _ _).mp hy i
    rw [PMF.mem_support_iff, Function.comp_apply, hi] at hi'
    have hp := ENNReal.toReal_pos hi' (PMF.apply_ne_top _ _)
    simp [erasureChannel_apply_toReal, hfull] at hp

/-- At every rate strictly below retention, some linear code has exponentially small maximal
error under unique erasure decoding. -/
theorem exists_linear_erasure_error_le_exp (F : Type*) [Field F] [Finite F]
    (η : I) {R : ℝ} (hR : R < η.val) :
    ∃ δ > 0, ∀ n k : ℕ, (k : ℝ) ≤ R * n →
      ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ ∀ c : C,
        ((PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
          {y | uniqueErasureDecode (C : Set _) y ≠ some c}).toReal ≤
            2 * exp (-(n * δ)) := by
  classical
  let := Fintype.ofFinite F
  let d := (η.val - R) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hR)
  have hl : 0 < log (Fintype.card F) := log_pos (by exact_mod_cast Fintype.one_lt_card)
  let δ := min (d * log (Fintype.card F)) (2 * d ^ 2)
  refine ⟨δ, lt_min (by positivity) (by positivity), fun n k hk => ?_⟩
  have hkn : k ≤ n := by
    exact_mod_cast hk.trans (mul_le_of_le_one_left n.cast_nonneg (hR.le.trans η.property.2))
  by_cases hb : n = 0 ∨ η.val = 1
  · obtain ⟨C, hC⟩ := linearCodes_nonempty (F := F) hkn
    refine ⟨C, mem_linearCodes.mp hC, fun c => ?_⟩
    rw [no_erasure_failure hb, ENNReal.toReal_zero]
    positivity
  push Not at hb
  have hn := Nat.pos_of_ne_zero hb.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := (div_le_iff₀ hn').mpr hk
  have hη : η.val ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hn'.le) (hr.trans_lt hR),
      lt_of_le_of_ne η.property.2 hb.2⟩
  let err := fun (C : Submodule F (Fin n → F)) (c : C) =>
    ((PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
      {y | uniqueErasureDecode (C : Set _) y ≠ some c}).toReal
  have worst (C : Submodule F (Fin n → F)) : ∃ c : C, ∀ x : C, err C x ≤ err C c := by
    obtain ⟨c, _, h⟩ := exists_max_image univ (err C) univ_nonempty
    exact ⟨c, fun x => h x (mem_univ _)⟩
  choose c hc using worst
  obtain ⟨θ, ⟨⟨hθ, he⟩, hav⟩, _⟩ :=
    existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp η hη (hr.trans_lt hR) c
  have hb : δ ≤ binaryKL θ (1 - η.val) := by
    rcases le_total d (θ - (1 - η.val)) with h | h
    · have hθ1 : θ ≤ 1 := hθ.2.le.trans (sub_le_self _ (by positivity))
      refine (min_le_right _ _).trans (le_trans ?_ (two_mul_sq_le_binaryKL
        ⟨(sub_pos.mpr hη.2).le.trans hθ.1.le, hθ1⟩ (sub_pos.mpr hη.2) (sub_lt_self _ hη.1)))
      gcongr
    · apply (min_le_left _ _).trans
      rw [← le_div_iff₀ hl]
      unfold d at *
      linarith
  let S := linearCodes F n k
  have hS : S.Nonempty := linearCodes_nonempty hkn
  obtain ⟨C, hC, hmin⟩ := exists_min_image S (fun U => err U (c U)) hS
  refine ⟨C, mem_linearCodes.mp hC, fun x => (hc C x).trans ?_⟩
  have hsum := sum_le_sum (s := S) (fun U hU => hmin U hU)
  rw [sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact ((le_div_iff₀ (by exact_mod_cast card_pos.mpr hS : (0 : ℝ) < S.card)).mpr hsum).trans
    (hav.le.trans (by gcongr))

end Cslib.Code
