/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.Data.Code.RootGenerator
import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# BCH codes from consecutive roots

For a root of unity `α` of order `n`, prescribe `δ - 1` consecutive powers starting at
`α ^ b`. The product of their distinct minimal polynomials generates the BCH code over
the alphabet field. For positive length `n`, order `n` and `1 ≤ δ ≤ n`, taking the extension
field as alphabet gives the conventional Reed–Solomon code in coefficient order.
In this range, natural representatives modulo `n` cover Roth's integer starts.
The definitions also allow repeated roots in the sequence and empty check sets.

## Main results

* `mem_bchCode_iff` and `mem_bchCode_iff_map` give the vanishing and subfield descriptions.
* `rootGenerator_bchRoots_self_eq_prod` gives the conventional Reed–Solomon generator.
* `mem_bchCode_iff_reedSolomon` identifies the scaled word in the evaluation code.
* `isCyclicSubmodule_bchCode` and `le_minDist_bchCode` give cyclicity and designed distance.
* `finrank_bchCode` computes the dimension and `card_excessRoots` measures its loss.
* `redundancy_bchCode_le` and its two binary refinements bound the codimension.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006][Roth2006], §5.2, pp. 151–152,
  §8.1, pp. 243–244, and §8.4, pp. 250–252.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {E : Type*} [Field E] {n : ℕ} {α : E}

open Classical in
/-- The prescribed powers in [Roth2006], (8.5). At designed distance one the set is empty. -/
@[expose] noncomputable def bchRoots (α : E) (b δ : ℕ) : Finset E :=
  (range (δ - 1)).image fun j => α ^ (b + j)

/-- Over the alphabet field itself, the generator in [Roth2006], §5.2, p. 152,
is the product of the linear factors for the consecutive prescribed powers.
The starting exponent is arbitrary and the product is empty at designed distance one. -/
theorem rootGenerator_bchRoots_self_eq_prod (hα : orderOf α = n) (b : ℕ)
    {δ : ℕ} (hδ : δ - 1 ≤ n) :
    rootGenerator E (bchRoots α b δ) = ∏ j ∈ range (δ - 1), (X - C (α ^ (b + j))) := by
  classical
  rw [rootGenerator_self_eq_prod, bchRoots, prod_image]
  intro i hi j hj h
  have hi' := mem_range.mp (Finset.mem_coe.mp hi)
  have hj' := mem_range.mp (Finset.mem_coe.mp hj)
  have hRoot := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hα0 := hRoot.ne_zero (by omega)
  simp only [pow_add] at h
  exact hRoot.pow_inj (by omega) (by omega) (mul_left_cancel₀ (pow_ne_zero b hα0) h)

/-- The conventional Reed–Solomon generator has degree equal to the number of
prescribed powers in [Roth2006], §5.2, p. 152. -/
theorem natDegree_rootGenerator_bchRoots_self (hα : orderOf α = n) (b : ℕ)
    {δ : ℕ} (hδ : δ - 1 ≤ n) :
    (rootGenerator E (bchRoots α b δ)).natDegree = δ - 1 := by
  rw [rootGenerator_bchRoots_self_eq_prod hα b hδ]
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (α ^ (b + j)))]
  simp only [natDegree_X_sub_C, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]

-- The sequence starting at exponent three wraps around the fourth root of unity.
private example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    rootGenerator (ZMod 5) (bchRoots (2 : ZMod 5) 3 3) = (X - C 3) * (X - C 1) := by
  intro
  have hRoot : IsPrimitiveRoot (2 : ZMod 5) 4 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 5) (by decide) (by decide) (by
      intro l hl hlt
      interval_cases l <;> decide)
  rw [rootGenerator_bchRoots_self_eq_prod (IsPrimitiveRoot.iff_orderOf.mp hRoot) 3 (by decide)]
  simp only [Nat.reduceSub, prod_range_succ, prod_range_zero, Nat.reduceAdd, one_mul,
    show (2 : ZMod 5) ^ 3 = 3 by decide,
    show (2 : ZMod 5) ^ 4 = 1 by decide]

section

variable (F : Type*) [Field F] [Algebra F E]

/-- BCH code on `n` coefficients with roots starting at `α ^ b` and designed distance `δ`.
The construction also defines a polynomial code when the order differs from the length. -/
@[expose] noncomputable def bchCode (n : ℕ) (α : E) (b δ : ℕ) : Submodule F (Fin n → F) :=
  cyclicCodeOfGen n (rootGenerator F (bchRoots α b δ))

/-- The prescribed powers suffice for membership, including when several are conjugate. -/
theorem mem_bchCode_iff (α : E) (b δ : ℕ) (x : Fin n → F) :
    x ∈ bchCode F n α b δ ↔ ∀ j < δ - 1, aeval (α ^ (b + j)) (wordToPolyF x) = 0 := by
  simp only [bchCode, mem_cyclicCodeOfGen_iff, rootGenerator_dvd_iff, bchRoots,
    forall_mem_image, mem_range]

/-- Restricting the extension-field code to base-field symbols gives exactly
the BCH code ([Roth2006], §8.4, p. 250). -/
theorem mem_bchCode_iff_map (α : E) (b δ : ℕ) (x : Fin n → F) :
    x ∈ bchCode F n α b δ ↔ algebraMap F E ∘ x ∈ bchCode E n α b δ := by
  simp [mem_bchCode_iff, wordToPolyF, aeval_monomial]

/-- With evaluation points `xᵢ = α ^ i`, multiplying coordinate `i` by `xᵢ ^ b / xᵢ`
identifies the BCH checks with ordinary Reed–Solomon evaluation checks. This allows
any starting exponent, including zero. For the narrow-sense code the multiplier is one. -/
theorem mem_bchCode_iff_reedSolomon (hα : orderOf α = n) (b δ : ℕ) (c : Fin n → F) :
    c ∈ bchCode F n α b δ ↔
      (fun i => algebraMap F E (c i) * (α ^ i.val) ^ b / (α ^ i.val)) ∈
        reedSolomon (fun i : Fin n => α ^ i.val) (n - (δ - 1)) := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  rw [mem_bchCode_iff, mem_reedSolomon_iff_syndromes_of_pow_eq_one
    (fun i j h => Fin.ext (hp.pow_inj i.isLt j.isLt h))
    (fun i => by rw [pow_right_comm, hp.pow_eq_one, one_pow])]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [wordToPolyF, map_sum, aeval_monomial]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne := hp.ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [pow_right_comm, pow_add, pow_add, pow_one,
    ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne)]

private theorem bch_dvd (hα : α ^ n = 1) (b δ : ℕ) :
    rootGenerator F (bchRoots α b δ) ∣ X ^ n - 1 := by
  classical
  apply rootGenerator_dvd_X_pow_sub_one
  rw [bchRoots, forall_mem_image]
  intro j _
  rw [pow_right_comm, hα, one_pow]

/-- Any period of the defining element gives a cyclic code. -/
theorem isCyclicSubmodule_bchCode (hα : α ^ n = 1) (b δ : ℕ) :
    IsCyclicSubmodule (bchCode F n α b δ) := by
  apply isCyclicSubmodule_cyclicCodeOfGen
  exact bch_dvd F hα b δ

/-- The designed distance is a lower bound at the full period of `α`. The minimum
distance of a code with just the zero word is infinite in this library. -/
theorem le_minDist_bchCode [DecidableEq F] (hα : orderOf α = n) (b δ : ℕ) :
    (δ : ℕ∞) ≤ minDist (bchCode F n α b δ : Set (Fin n → F)) := by
  classical
  apply le_minDist_cyclicCodeOfGen (algebraMap F E) hα _ b 1 δ (Nat.coprime_one_left _)
  intro j hj
  rw [mul_one, ← aeval_def]
  exact (rootGenerator_dvd_iff _ _).mp (dvd_refl _) _ (mem_image_of_mem _ (mem_range.mpr hj))

/-- The exact dimension subtracts the sum of degrees of the distinct minimal polynomials
as computed by `natDegree_rootGenerator` ([Roth2006], p. 251). Only the defining element
needs to be integral over the base field. -/
theorem finrank_bchCode (n : ℕ) (hα : IsIntegral F α) (b δ : ℕ) :
    Module.finrank F (bchCode F n α b δ) =
      n - (rootGenerator F (bchRoots α b δ)).natDegree :=
  finrank_cyclicCodeOfGen n _
    (rootGenerator_monic F _ (by
      classical
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact hα.pow _)).ne_zero

end

variable (F : Type*) [Field F] [Algebra F E]

open Classical in
/-- Excess roots account for the loss of dimension relative to the conventional RS code
([Roth2006], §8.4, p. 251). For checks beyond a full period both sides are zero.
The powers of `α` already split `X ^ n - 1`, so no normality hypothesis is needed. -/
theorem card_excessRoots (hn : 0 < n) (hα : orderOf α = n) (b δ : ℕ) :
    let s := bchRoots α b δ
    (((rootGenerator F s).rootSet E).toFinset \ s).card =
      n - (δ - 1) - Module.finrank F (bchCode F n α b δ) := by
  intro s
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hdiv : rootGenerator F s ∣ X ^ n - 1 := bch_dvd F hp.pow_eq_one b δ
  have hne : (X ^ n - 1 : F[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hn (1 : F)
  have hg := ne_zero_of_dvd_ne_zero hne hdiv
  have hs : s ⊆ ((rootGenerator F s).rootSet E).toFinset := by
    intro x hx
    rw [Set.mem_toFinset, mem_rootSet_of_ne hg]
    exact (rootGenerator_dvd_iff s _).mp (dvd_refl _) x hx
  have hc : Fintype.card ((rootGenerator F s).rootSet E) = (rootGenerator F s).natDegree := by
    have : NeZero n := ⟨hn.ne'⟩
    have hnF : (n : F) ≠ 0 := fun h => hp.neZero'.out (by
      simpa using congrArg (algebraMap F E) h)
    apply card_rootSet_eq_natDegree
    · exact (X_pow_sub_one_separable_iff.mpr hnF).of_dvd hdiv
    · refine Splits.of_dvd ?_ (Polynomial.map_ne_zero hne) (Polynomial.map_dvd _ hdiv)
      simpa using X_pow_sub_one_splits hp
  have hdeg := natDegree_le_of_dvd hdiv hne
  rw [show (X ^ n - 1 : F[X]).natDegree = n by
    simpa using natDegree_X_pow_sub_C (n := n) (1 : F)] at hdeg
  have hupper : s.card ≤ δ - 1 := card_image_le.trans (card_range _).le
  have hlower : min n (δ - 1) ≤ s.card := by
    apply le_card_of_inj_on_range (fun i => α ^ (b + i))
    · exact fun i hi => mem_image_of_mem _ (mem_range.mpr (lt_min_iff.mp hi).2)
    intro i hi j hj he
    apply hp.injOn_pow_mul (pow_ne_zero b (hp.ne_zero hn.ne'))
      (mem_range.mpr (lt_min_iff.mp hi).1) (mem_range.mpr (lt_min_iff.mp hj).1)
    simpa only [← pow_add, Nat.add_comm _ b] using he
  rw [card_sdiff_of_subset hs, Set.toFinset_card, hc, bchCode, finrank_cyclicCodeOfGen n _ hg]
  omega

variable [FiniteDimensional F E]

/-- Each of the `δ - 1` root checks costs at most the extension degree in dimensions. -/
theorem redundancy_bchCode_le (n : ℕ) (α : E) (b δ : ℕ) :
    n - Module.finrank F (bchCode F n α b δ) ≤ (δ - 1) * Module.finrank F E := by
  rw [finrank_bchCode F n (Algebra.IsIntegral.isIntegral α)]
  classical
  refine tsub_tsub_le.trans ((natDegree_rootGenerator_le F _).trans ?_)
  apply Nat.mul_le_mul_right
  exact card_image_le.trans (card_image_le.trans (card_range _).le)

section Binary

variable [Fintype F]

omit [FiniteDimensional F E] in
private theorem minpoly_sq_of_card_two (hq : Fintype.card F = 2) (x : E) :
    minpoly F (x ^ 2) = minpoly F x := by
  let σ := FiniteField.frobeniusAlgHom F E
  simpa only [σ, FiniteField.coe_frobeniusAlgHom, hq] using
    minpoly.algHom_eq σ σ.injective x

-- Remove powers of two from the exponent. Squaring preserves minimal polynomials over F₂.
omit [FiniteDimensional F E] in
private theorem odd_representative (hq : Fintype.card F = 2) (α : E) (t i : ℕ)
    (hi : 0 < i) (hit : i ≤ 2 * t) :
    ∃ j < t, minpoly F (α ^ (2 * j + 1)) = minpoly F (α ^ i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨k, hk, he⟩ := ih j (by omega) (by omega) (by omega)
      refine ⟨k, hk, he.trans ?_⟩
      simpa only [← pow_mul, mul_two] using (minpoly_sq_of_card_two F hq (α ^ j)).symm
    · exact ⟨j, by omega, rfl⟩

omit [FiniteDimensional F E] in
/-- The normalized binary BCH code with checks at powers zero through three already
has the fourth-power check [Roth2006], Problem 5.30. -/
theorem bchCode_binary_normalized_five_eq_six (hq : Fintype.card F = 2) (n : ℕ) (α : E) :
    bchCode F n α 0 5 = bchCode F n α 0 6 := by
  classical
  have h₄ : minpoly F (α ^ 4) = minpoly F (α ^ 2) := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by rw [← pow_mul], minpoly_sq_of_card_two _ hq]
  have hRoots : (bchRoots α 0 5).image (minpoly F) =
      (bchRoots α 0 6).image (minpoly F) := by
    rw [bchRoots, bchRoots,
      show range (5 - 1) = {0, 1, 2, 3} by decide,
      show range (6 - 1) = {0, 1, 2, 3, 4} by decide]
    ext p
    simp only [image_insert, image_singleton, zero_add, h₄, mem_insert, mem_singleton]
    tauto
  simp only [bchCode, rootGenerator_eq_prod, hRoots]

omit [FiniteDimensional F E] in
/-- The binary code with checks at powers three and four is also the narrow-sense
code with checks at powers one through four [Roth2006], Problem 5.25.
The first, second and fourth powers have the same minimal polynomial. -/
theorem bchCode_binary_three_three_eq_one_five (hq : Fintype.card F = 2) (n : ℕ) (α : E) :
    bchCode F n α 3 3 = bchCode F n α 1 5 := by
  classical
  have h₂ := minpoly_sq_of_card_two F hq α
  have h₄ : minpoly F (α ^ 4) = minpoly F α := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by rw [← pow_mul], minpoly_sq_of_card_two _ hq, h₂]
  have hRoots : (bchRoots α 3 3).image (minpoly F) =
      (bchRoots α 1 5).image (minpoly F) := by
    rw [bchRoots, bchRoots,
      show range (3 - 1) = {0, 1} by decide, show range (5 - 1) = {0, 1, 2, 3} by decide]
    ext p
    simp only [image_insert, image_singleton, Nat.reduceAdd, pow_one, h₂, h₄, mem_insert,
      mem_singleton]
    tauto
  simp only [bchCode, rootGenerator_eq_prod, hRoots]

omit [FiniteDimensional F E] in
/-- The length-15 binary alternant code in [Roth2006], Example 5.4, has minimum distance five.
The word supported at the multiples of three attains the BCH lower bound. -/
theorem minDist_bchCode_binary_length_fifteen [DecidableEq F] (hq : Fintype.card F = 2)
    (hα : orderOf α = 15) :
    minDist (bchCode F 15 α 3 3 : Set (Fin 15 → F)) = 5 := by
  classical
  apply le_antisymm _ (by
    rw [bchCode_binary_three_three_eq_one_five F hq]
    exact le_minDist_bchCode F hα 1 5)
  let w : Fin 15 → F := fun i => if i.val % 3 = 0 then 1 else 0
  have hEval (z : E) : aeval z (wordToPolyF w) = ∑ j ∈ range 5, (z ^ 3) ^ j := by
    norm_num [w, wordToPolyF, Fin.sum_univ_succ, sum_range_succ, aeval_monomial, ← pow_mul]
    ring
  have hw : w ∈ bchCode F 15 α 3 3 := by
    rw [mem_bchCode_iff]
    intro j hj
    rw [hEval, ← pow_mul]
    have hx : α ^ ((3 + j) * 3) ≠ 1 := by
      intro h
      have hDvd := orderOf_dvd_of_pow_eq_one h
      rw [hα] at hDvd
      interval_cases j <;> norm_num at hDvd
    have hp : (α ^ ((3 + j) * 3)) ^ 5 = 1 := by
      rw [← pow_mul, show (3 + j) * 3 * 5 = 15 * (3 + j) by ring, pow_mul,
        ← hα, pow_orderOf_eq_one, one_pow]
    exact (mul_eq_zero.mp ((geom_sum_mul _ 5).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr hx)
  have hw₀ : w ≠ 0 := by
    intro h
    have hAtZero := congrFun h 0
    simp [w] at hAtZero
  have hWeight : hammingNorm w = 5 := by
    have hSupport : (univ.filter fun i => w i ≠ 0) =
        univ.filter (fun i : Fin 15 => i.val % 3 = 0) := by
      ext i
      by_cases hi : i.val % 3 = 0 <;> simp [w, hi]
    rw [hammingNorm, hSupport]
    decide
  have hUpper := minDist_le_hammingDist hw (bchCode F 15 α 3 3).zero_mem hw₀
  rw [hammingDist_zero_right, hWeight] at hUpper
  exact_mod_cast hUpper

-- In the degree-four source field the order-15 locators exist and the code has positive dimension.
private example : ∃ ξ : GaloisField 2 4, orderOf ξ = 15 ∧
    7 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 15 ξ 3 3) ∧
    minDist (bchCode (ZMod 2) 15 ξ 3 3 : Set (Fin 15 → ZMod 2)) = 5 := by
  let E := GaloisField 2 4
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 15 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 4 (by decide)]
    rfl
  refine ⟨u, hOrder, ?_, minDist_bchCode_binary_length_fifteen (ZMod 2) (by decide) hOrder⟩
  have hRed := redundancy_bchCode_le (ZMod 2) 15 (u : E) 3 3
  rw [GaloisField.finrank 2 (by decide : (4 : ℕ) ≠ 0)] at hRed
  omega

omit [Fintype F] in
open Classical in
private theorem binary_degree_bound (α : E) (t : ℕ) :
    let s := (range t).image fun j => minpoly F (α ^ (2 * j + 1))
    ∑ p ∈ s, p.natDegree ≤ t * Module.finrank F E := by
  let r := (range t).image fun j => α ^ (2 * j + 1)
  have hb := natDegree_rootGenerator_le F r
  unfold r at hb
  rw [natDegree_rootGenerator F _ (fun x _ => Algebra.IsIntegral.isIntegral x), image_image] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (card_image_le.trans (card_range _).le))

/-- The binary narrow-sense bound [Roth2006], (8.6), p. 251. Among the first `2t`
positive powers it suffices to check the odd ones. -/
theorem redundancy_bchCode_binary_narrow (hq : Fintype.card F = 2)
    (n : ℕ) (α : E) (t : ℕ) :
    n - Module.finrank F (bchCode F n α 1 (2 * t + 1)) ≤ t * Module.finrank F E := by
  classical
  rw [finrank_bchCode F n (Algebra.IsIntegral.isIntegral α),
    natDegree_rootGenerator F _ (fun x _ => Algebra.IsIntegral.isIntegral x)]
  refine le_trans ?_ (binary_degree_bound F α t)
  refine tsub_tsub_le.trans ?_
  apply sum_le_sum_of_subset
  rw [bchRoots, image_image, image_subset_iff]
  intro i hi
  rw [mem_range] at hi
  simpa only [mem_image, mem_range, Function.comp_apply] using
    odd_representative F hq α t (1 + i) (by omega) (by omega)

/-- At length `2^m-1`, a binary linear code can attain minimum distance at least five with
redundancy at most `2m`. For positive `m`, the proof uses the narrow-sense BCH construction
from [Roth2006], Example 4.3. At zero length the zero code has infinite minimum distance. -/
theorem exists_binary_linear_code_distance_five (m : ℕ) :
    ∃ C : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2),
      5 ≤ minDist (C : Set (Fin (2 ^ m - 1) → ZMod 2)) ∧
        2 ^ m - 1 ≤ Module.finrank (ZMod 2) C + 2 * m := by
  classical
  by_cases hm0 : m = 0
  · subst m
    refine ⟨⊥, ?_, by simp⟩
    rw [Submodule.bot_coe, minDist_singleton]
    exact le_top
  let E := GaloisField 2 m
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have ho : orderOf (u : E) = 2 ^ m - 1 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 m hm0]
  refine ⟨bchCode (ZMod 2) (2 ^ m - 1) (u : E) 1 5,
    le_minDist_bchCode (F := ZMod 2) ho 1 5, ?_⟩
  have hr := redundancy_bchCode_binary_narrow (F := ZMod 2)
    (by rw [ZMod.card]) (2 ^ m - 1) (u : E) 2
  rw [GaloisField.finrank 2 hm0] at hr
  have hr' : 2 ^ m - 1 - Module.finrank (ZMod 2) (bchCode (ZMod 2) (2 ^ m - 1) (u : E) 1 5) ≤
      2 * m := hr
  omega

/-- The normalized binary bound [Roth2006], (8.7), p. 251. The extra root `1`
contributes only one degree, regardless of the extension degree. -/
theorem redundancy_bchCode_binary_normalized (hq : Fintype.card F = 2)
    (n : ℕ) (α : E) (t : ℕ) :
    n - Module.finrank F (bchCode F n α 0 (2 * t)) ≤
      1 + (t - 1) * Module.finrank F E := by
  classical
  let s := (range (t - 1)).image fun j => minpoly F (α ^ (2 * j + 1))
  have hs : (bchRoots α 0 (2 * t)).image (minpoly F) ⊆ insert (X - 1) s := by
    rw [bchRoots, image_image, image_subset_iff]
    intro i hi
    rw [mem_range] at hi
    rw [Function.comp_apply, zero_add]
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp
    · apply mem_insert_of_mem
      simpa only [s, mem_image, mem_range] using odd_representative F hq α (t - 1) i hi' (by omega)
  have hx : (X - 1 : F[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : F)
  rw [finrank_bchCode F n (Algebra.IsIntegral.isIntegral α),
    natDegree_rootGenerator F _ (fun x _ => Algebra.IsIntegral.isIntegral x)]
  refine tsub_tsub_le.trans ?_
  refine (sum_le_sum_of_subset (f := fun p : F[X] => p.natDegree) hs).trans ?_
  have hb : ∑ p ∈ s, p.natDegree ≤ (t - 1) * Module.finrank F E :=
    binary_degree_bound F α _
  by_cases h : X - 1 ∈ s
  · rw [insert_eq_of_mem h]
    omega
  · rw [sum_insert h, hx]
    exact Nat.add_le_add_left hb _

end Binary

end Cslib.Code
