/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.LinearConcatenation
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-!
# The length-42 binary simplex concatenation

[Roth2006], Examples 5.2 and 5.3, concatenate a length-six Reed–Solomon code over the
cubic extension of `ZMod 2` with the binary simplex encoder in the power basis.

* `Cslib.Code.rothSimplexConcat_word_mem` checks the word displayed in Figure 5.3.
* `Cslib.Code.rothSimplexConcat_parameters` gives the exact dimension and minimum distance.
* `Cslib.Code.minDist_le_of_binary_length_forty_two` gives the Griesmer upper bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.4, pp. 155–157][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial

private abbrev B := ZMod 2
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private noncomputable def cubic : B[X] := X ^ 3 + X + 1

private theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

private theorem cubic_irreducible : Irreducible cubic := by
  refine irreducible_of_degree_le_three_of_not_isRoot (p := cubic) ?_ ?_
  · rw [cubic_degree]
    decide
  · intro x
    fin_cases x
    · change ¬ (X ^ 3 + X + 1 : B[X]).eval 0 = 0
      simp only [eval_add, eval_pow, eval_X, eval_one, zero_pow (by decide : (3 : ℕ) ≠ 0),
        zero_add, one_ne_zero, not_false_eq_true]
    · change ¬ (X ^ 3 + X + 1 : B[X]).eval 1 = 0
      simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]
      decide

private abbrev Extension := AdjoinRoot cubic

private instance : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩

private noncomputable def root : Extension := AdjoinRoot.root cubic

private noncomputable def cubicBasis : Module.Basis (Fin 3) B Extension :=
  let basis := AdjoinRoot.powerBasis (K := B) (f := cubic) cubic_irreducible.ne_zero
  basis.basis.reindex (finCongr (show basis.dim = 3 from cubic_degree))

private theorem cubicBasis_apply (i : Fin 3) : cubicBasis i = root ^ (i : ℕ) := by
  rw [cubicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem two_eq_zero : (2 : Extension) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap B Extension) (show (2 : B) = 0 by decide)

private theorem root_cube : root ^ 3 = root + 1 := by
  have h : root ^ 3 + root + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root cubic
    change (X ^ 3 + X + 1 : B[X]).eval₂ (AdjoinRoot.of cubic) root = 0 at h
    simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h
  linear_combination h - two_eq_zero * (root + 1)

private theorem root_order : orderOf root = 7 := by
  have h₇ : root ^ 7 = 1 := by
    calc
      root ^ 7 = (root ^ 3) ^ 2 * root := by ring
      _ = 1 := by
        rw [root_cube]
        linear_combination root_cube + two_eq_zero * (root ^ 2 + root)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one h₇) with h | h
  · have hc := root_cube
    rw [orderOf_eq_one_iff.mp h, one_pow, one_add_one_eq_two, two_eq_zero] at hc
    exact (one_ne_zero hc).elim
  · exact h

private noncomputable def locators (i : Fin 6) : Extension := root ^ ((i : ℕ) + 1)

private theorem locators_injective : Function.Injective locators := by
  intro i j hij
  apply Fin.ext
  have hFin : IsOfFinOrder root := orderOf_pos_iff.mp (root_order ▸ by decide)
  have h := hFin.pow_eq_pow_iff_modEq.mp hij
  change ((i : ℕ) + 1) % orderOf root = ((j : ℕ) + 1) % orderOf root at h
  rw [root_order, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 7 by omega),
    Nat.mod_eq_of_lt (show (j : ℕ) + 1 < 7 by omega)] at h
  omega

private def simplexMap : (Fin 3 → B) →ₗ[B] (Fin 7 → B) :=
  (Matrix.of ![![0, 0, 0, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 0, 1]] : Matrix (Fin 3) (Fin 7) B).transpose.mulVecLin

private theorem simplexMap_dist (a b : Fin 3 → B) (hab : a ≠ b) :
    4 ≤ hammingDist (simplexMap a) (simplexMap b) := by
  revert a b
  decide

private noncomputable def inner : Extension →ₗ[B] (Fin 7 → B) :=
  simplexMap.comp cubicBasis.equivFun.toLinearMap

private theorem inner_injective : Function.Injective inner := by
  intro a b he
  by_contra hab
  have h := simplexMap_dist (cubicBasis.equivFun a) (cubicBasis.equivFun b)
    (fun h => hab (cubicBasis.equivFun.injective h))
  change 4 ≤ hammingDist (inner a) (inner b) at h
  rw [he, hammingDist_self] at h
  omega

/-- Roth's binary concatenation using six ordered locators and the printed simplex matrix. -/
noncomputable def rothSimplexConcat : Submodule (ZMod 2) (Fin 6 × Fin 7 → ZMod 2) :=
  linearConcatCode (fun _ => inner) (reedSolomon locators 2)

/-- The six consecutive binary blocks from [Roth2006], Figure 5.3. -/
def rothSimplexConcatWord (i : Fin 6 × Fin 7) : ZMod 2 :=
  (![![0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 1],
    ![1, 0, 1, 1, 0, 1, 0], ![1, 1, 0, 1, 0, 0, 1]] : Fin 6 → Fin 7 → B) i.1 i.2

private def outerCoordinates : Fin 6 → Fin 3 → B :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1]]

private theorem outerCoordinates_spec (i : Fin 6) :
    cubicBasis.equivFun (root + locators i) = outerCoordinates i := by
  apply cubicBasis.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  simp only [Fin.sum_univ_three, cubicBasis_apply, locators]
  have h3 := root_cube
  have h4 : root ^ 4 = root ^ 2 + root := by linear_combination root * h3
  have h5 : root ^ 5 = root ^ 2 + root + 1 := by linear_combination root * h4 + h3
  have h6 : root ^ 6 = root ^ 2 + 1 := by
    linear_combination root * h5 + h3 + two_eq_zero * root
  fin_cases i <;>
    simp only [outerCoordinates, Nat.reduceAdd, Matrix.cons_val_succ',
      Matrix.cons_val_zero', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons,
      Matrix.tail_cons,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, zero_smul, one_smul,
      zero_add, add_zero]
  · linear_combination two_eq_zero * root
  · linear_combination h3 + two_eq_zero * root
  · linear_combination h4 + two_eq_zero * root
  · linear_combination h5 + two_eq_zero * root
  · linear_combination h6

/-- The worked word really is the concatenation of the evaluation word for
`X + root` with the printed simplex encoder [Roth2006], Example 5.2. -/
theorem rothSimplexConcat_word_mem : rothSimplexConcatWord ∈ rothSimplexConcat := by
  rw [rothSimplexConcat, linearConcatCode, Submodule.mem_map]
  refine ⟨fun i => root + locators i, ?_, ?_⟩
  · change (fun i => root + locators i) ∈ reedSolomon locators 2
    refine mem_reedSolomon.mpr ⟨X + C root, by compute_degree!, funext fun i => ?_⟩
    simp only [eval_add, eval_X, eval_C, add_comm]
  · funext i
    change simplexMap (cubicBasis.equivFun (root + locators i.1)) i.2 = _
    rw [outerCoordinates_spec]
    revert i
    decide

/-- The concatenated code has dimension six and minimum distance exactly twenty
[Roth2006], Example 5.3. -/
theorem rothSimplexConcat_parameters :
    Module.finrank (ZMod 2) rothSimplexConcat = 6 ∧
      minDist (rothSimplexConcat : Set (Fin 6 × Fin 7 → ZMod 2)) = 20 := by
  constructor
  · rw [rothSimplexConcat, finrank_linearConcatCode (enc := fun _ : Fin 6 => inner)
      (fun _ => inner_injective), Module.finrank_eq_card_basis cubicBasis,
      finrank_reedSolomon locators_injective (by decide)]
    decide
  · apply le_antisymm
    · have h := (le_minDist_iff_hammingNorm rothSimplexConcat).mp le_rfl rothSimplexConcatWord
        rothSimplexConcat_word_mem (by decide)
      exact h.trans_eq (by decide)
    · exact le_minDist_image_concat (dOut := 5) (dIn := 4)
        (le_minDist_reedSolomon locators_injective 2) fun a b hab =>
          simplexMap_dist _ _ (fun h => hab (cubicBasis.equivFun.injective h))

/-- The Griesmer bound excludes a binary linear length-42, dimension-six code of
distance greater than twenty [Roth2006], Example 5.3. -/
theorem minDist_le_of_binary_length_forty_two {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (hn : Fintype.card ι = 42)
    (hk : Module.finrank (ZMod 2) C = 6) : minDist (C : Set (ι → ZMod 2)) ≤ 20 := by
  by_contra! h
  have hd : ((21 : ℕ) : ℕ∞) ≤ minDist (C : Set (ι → ZMod 2)) :=
    ENat.natCast_add_one_le_iff.mpr h
  have hGriesmer := sum_ceilDiv_pow_le_card C (d := 21) hd
  rw [hk, hn, ZMod.card] at hGriesmer
  exact (by decide : ¬ 44 ≤ 42) hGriesmer

end Cslib.Code
