/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Weight and coordinate counts for binary linear codes

[GuruswamiRudraSudan2025, Exercises 1.14–1.15, p. 25]: a generator matrix has
at least one minimum-distance worth of ones per row, and each coordinate of a
binary linear code is either identically zero or balanced.

## Main results

* `Cslib.Code.mul_le_card_generator_entries`: the lower bound on the weight of a generator matrix.
* `Cslib.Code.coordinate_eq_false_or_balanced`: the coordinate dichotomy.
-/

public section

namespace Cslib.Code

open Finset Function Matrix

/-- Each generator row is a nonzero codeword, so a full-row-rank generator of a binary code
of distance at least `d` has at least `k * d` ones
[GuruswamiRudraSudan2025, Exercise 1.14]. -/
theorem mul_le_card_generator_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : Matrix κ ι Bool} (hG : Injective (fun x => x ᵥ* G)) {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (Set.range (fun x => x ᵥ* G))) :
    Fintype.card κ * d ≤ #{p : κ × ι | G p.1 p.2 = true} := by
  classical
  have hrow (i : κ) : d ≤ hammingNorm (G i) := by
    have hi : (Pi.single i 1 : κ → Bool) ≠ 0 := by
      intro h
      have he := congrFun h i
      rw [Pi.single_eq_same, Pi.zero_apply] at he
      exact Bool.noConfusion he
    have hm := le_minDist_iff.mp hd (Pi.single i 1 ᵥ* G) (Set.mem_range_self _)
      (0 ᵥ* G) (Set.mem_range_self _) (hG.ne hi)
    simpa only [Matrix.single_one_vecMul, Matrix.row, Matrix.zero_vecMul, hammingDist_zero_right,
      Nat.cast_le] using hm
  rw [card_filter, Fintype.sum_prod_type]
  calc
    Fintype.card κ * d = ∑ _i : κ, d := by simp
    _ ≤ _ := ?_
  refine sum_le_sum fun i _ => (hrow i).trans_eq ?_
  rw [hammingNorm, card_filter]
  exact sum_congr rfl fun j _ => by cases h : G i j <;> rfl

/-- Every coordinate of a binary linear code is identically zero or takes each bit
on exactly half of the codewords [GuruswamiRudraSudan2025, Exercise 1.15]. -/
theorem coordinate_eq_false_or_balanced {ι : Type*}
    (C : Submodule Bool (ι → Bool)) (i : ι) [Fintype C] :
    (∀ x : C, x.val i = false) ∨
      ∀ b : Bool, 2 * #{x : C | x.val i = b} = Fintype.card C := by
  by_cases h : ∀ x : C, x.val i = false
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := not_forall.mp h
    let f : C →ₗ[Bool] Bool := (LinearMap.proj i).comp C.subtype
    have hs : Surjective f := by
      intro b
      cases b
      · exact ⟨0, f.map_zero⟩
      · exact ⟨x, Bool.eq_true_of_ne_false hx⟩
    refine Or.inr fun b => ?_
    have hc := AddMonoidHom.card_filter_eq_mul_card_of_surjective f.toAddMonoidHom hs b
    have he : #{x : C | f.toAddMonoidHom x = b} = #{x : C | x.val i = b} := by
      congr 1
    rw [mul_comm, ← he]
    simpa only [Fintype.card_bool] using hc

end Cslib.Code
