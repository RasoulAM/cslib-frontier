/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CoveringRadius
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
import Mathlib.Algebra.Field.ZMod -- shake: keep
import CslibFrontier.Foundations.Data.Hamming

/-!
# Covering radius of generalized Reed–Solomon codes

Every ambient word agrees with a GRS codeword at any chosen information set.
A word obtained by evaluating a polynomial of degree exactly `k` cannot agree
with a GRS word at more than `k` distinct nodes.

## Main results

* `Cslib.Code.generalizedReedSolomon_lt_succ`: increasing the degree bound enlarges
  the code strictly below the length.
* `Cslib.Code.hammingCoveringRadius_generalizedReedSolomon`: the covering radius is
  the length minus the dimension parameter.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.5][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] {α v : ι → F} {k : ℕ}

/-- Increasing the dimension parameter below the length gives a strict GRS supercode
at the same locators and weights [Roth2006], Problem 5.5(1). -/
theorem generalizedReedSolomon_lt_succ (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hk : k < Fintype.card ι) :
    generalizedReedSolomon α v k < generalizedReedSolomon α v (k + 1) := by
  refine Submodule.lt_of_le_of_finrank_lt_finrank
    (Submodule.map_mono (reedSolomon_mono (Nat.le_succ k))) ?_
  rw [finrank_generalizedReedSolomon hv, finrank_generalizedReedSolomon hv,
    finrank_reedSolomon hα hk.le, finrank_reedSolomon hα hk]
  exact Nat.lt_succ_self k

/-- Every ambient word is within the length minus the dimension parameter of a
GRS codeword. Interpolation gives exact agreement on the chosen information set. -/
theorem exists_mem_generalizedReedSolomon_hammingDist_le [DecidableEq F]
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) (y : ι → F) :
    ∃ c ∈ generalizedReedSolomon α v k, hammingDist y c ≤ Fintype.card ι - k := by
  classical
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := min k (Fintype.card ι)) (by rw [card_univ]; exact min_le_right _ _)
  let a (i : ι) := y i / v i
  let p := Lagrange.interpolate s α a
  have hp : p.degree < k := (Lagrange.degree_interpolate_lt a hα.injOn).trans_le
    (by rw [hs]; exact_mod_cast min_le_left k (Fintype.card ι))
  let c (i : ι) := v i * p.eval (α i)
  refine ⟨c, mem_generalizedReedSolomon.mpr ⟨_, eval_mem_reedSolomon α hp, rfl⟩, ?_⟩
  have hDist := Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := s) (x := y) (y := c)
    (fun i hi => by
      change y i = v i * p.eval (α i)
      rw [Lagrange.eval_interpolate_at_node a hα.injOn hi]
      exact (mul_div_cancel₀ _ (hv i)).symm)
  rw [hs] at hDist
  omega

/-- The word obtained by evaluating `X^k` is at distance at least length minus
`k` from every GRS codeword [Roth2006], Problem 5.5(2). -/
theorem le_hammingDist_of_mem_generalizedReedSolomon [DecidableEq F]
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    {c : ι → F} (hc : c ∈ generalizedReedSolomon α v k) :
    Fintype.card ι - k ≤ hammingDist (fun i => v i * α i ^ k) c := by
  obtain ⟨w, hw, rfl⟩ := mem_generalizedReedSolomon.mp hc
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hw
  have hpNe : (X ^ k : F[X]) ≠ p := by
    intro he
    rw [← he, degree_X_pow] at hp
    exact (lt_irrefl _ hp)
  have hAgree := card_filter_eval_eq_eval_le (α := α) hα
    (P := (X ^ k : F[X])) (Q := p) (by rw [natDegree_X_pow]) (natDegree_le_of_degree_le hp.le) hpNe
  simp only [eval_pow, eval_X] at hAgree
  have hDist := card_filter_eq_add_hammingDist (fun i => α i ^ k) (fun i => p.eval (α i))
  rw [hammingDist_comp (fun i x => v i * x) (fun i => mul_right_injective₀ (hv i))]
  omega

/-- The covering radius of a generalized Reed–Solomon code is the redundancy
[Roth2006], Problem 5.5(3). -/
theorem hammingCoveringRadius_generalizedReedSolomon [DecidableEq F]
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) :
    hammingCoveringRadius (generalizedReedSolomon α v k : Set (ι → F)) =
      (Fintype.card ι - k : ℕ) := by
  refine le_antisymm
    (hammingCoveringRadius_le_iff.mpr (exists_mem_generalizedReedSolomon_hammingDist_le hα hv)) ?_
  exact le_hammingCoveringRadius_of_forall_le
    (y := fun i => v i * α i ^ k) (fun _ hc =>
      le_hammingDist_of_mem_generalizedReedSolomon hα hv hc)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- A length-three repetition code over GF(3) has a word at distance two from it.
private example :
    hammingCoveringRadius (generalizedReedSolomon (id : ZMod 3 → ZMod 3) 1 1 :
      Set (ZMod 3 → ZMod 3)) = 2 := by
  simpa using hammingCoveringRadius_generalizedReedSolomon
    (α := (id : ZMod 3 → ZMod 3)) (v := 1) (k := 1)
    Function.injective_id (fun _ => one_ne_zero)

end Cslib.Code
