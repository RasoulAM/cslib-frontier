/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Legendre sequences as trace sequences

Let `p` be a prime and let `K` be a finite field whose number of elements has order `p / 2` modulo
`p`. That order is `(p - 1) / 2` for odd `p`. Then the powers of `|K|` are the nonzero squares
modulo `p`. For an element `a` of order `p` in an extension, the powers `a ^ i` with `i` a nonzero
square and those with `i` not a square are the roots of two irreducible
polynomials, and `X ^ p - 1` is their product with `X - 1`.

Over the field with two elements the trace is constant on each of the two sets. If the extension
has degree `p / 2`, the two values are different. If also `a` has trace zero, its trace sequence is
the indicator of the elements that are not squares, except at the multiples of `p`.

For `p = 2` the hypothesis on the order of `2` is false, so no theorem assumes that `p` is odd.

## Main results

* `Cslib.isSquare_iff_exists_pow_of_orderOf`: the squares are the powers.
* `Cslib.isSplittingField_X_pow_sub_one_of_orderOf`: the splitting field of `X ^ n - 1`.
* `Cslib.X_pow_sub_one_eq_mul_minpoly_of_orderOf`: the factorization of `X ^ p - 1`.
* `Cslib.natDegree_minpoly_pow_of_orderOf`, `Cslib.rootSet_minpoly_pow_of_orderOf`: the degree and
  the roots of the factors.
* `Cslib.trace_pow_eq_trace_pow_of_orderOf`, `Cslib.trace_pow_add_trace_pow_of_orderOf`: the values
  of the trace.
* `Cslib.trace_pow_eq_ite_of_orderOf`: the trace sequence.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 7.16, pp. 239–240.
-/

public section

namespace Cslib

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

/-- **An element of order `p / 2` generates the squares modulo `p`** [Roth2006], Problem 7.16(1),
p. 239. -/
theorem isSquare_iff_exists_pow_of_orderOf {g u : ZMod p} (hg : orderOf g = p / 2) (hu : u ≠ 0) :
    IsSquare u ↔ ∃ k < p / 2, g ^ k = u := by
  have h2 := (Fact.out : p.Prime).two_le
  have : NeZero (p / 2) := ⟨by omega⟩
  have hr : IsPrimitiveRoot g (p / 2) := hg ▸ .orderOf g
  rw [ZMod.euler_criterion p hu]
  refine ⟨hr.eq_pow_of_pow_eq_one, ?_⟩
  rintro ⟨k, -, rfl⟩
  rw [pow_right_comm, hr.pow_eq_one, one_pow]

/-- A quotient is a square iff both or neither of its terms are. -/
private theorem isSquare_div_iff {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsSquare (u / v) ↔ (IsSquare u ↔ IsSquare v) := by
  rw [ZMod.euler_criterion p (div_ne_zero hu hv), ZMod.euler_criterion p hu,
    ZMod.euler_criterion p hv, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hv)]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hu with h | h <;>
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hv with h' | h' <;> simp [h, h', eq_comm]

/-- The multiples of `j` by the powers of `g` are the elements of the same quadratic character. -/
private theorem image_mul_pow_of_orderOf {g j : ZMod p} (hg : orderOf g = p / 2)
    (hj : j ≠ 0) : (range (p / 2)).image (fun k => j * g ^ k) =
      ({u | u ≠ 0 ∧ (IsSquare u ↔ IsSquare j)} : Finset (ZMod p)) := by
  have h2 := (Fact.out : p.Prime).two_le
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [orderOf_zero] at hg
    omega
  ext u
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hu := mul_ne_zero hj (pow_ne_zero k hg0)
    refine ⟨hu, (isSquare_div_iff hu hj).mp ?_⟩
    rw [mul_div_cancel_left₀ _ hj]
    exact (isSquare_iff_exists_pow_of_orderOf hg (pow_ne_zero k hg0)).mpr ⟨k, hk, rfl⟩
  · rintro ⟨hu, h⟩
    obtain ⟨k, hk, h⟩ := (isSquare_iff_exists_pow_of_orderOf hg (div_ne_zero hu hj)).mp
      ((isSquare_div_iff hu hj).mpr h)
    exact ⟨k, hk, by rw [h, mul_div_cancel₀ _ hj]⟩

section Factor

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {a : E}

omit [Algebra K E] in
/-- The powers of an element of prime order that are not `1` have the same order. -/
private theorem orderOf_pow_of_not_dvd (ha : orderOf a = p) {j : ℕ} (hj : ¬ p ∣ j) :
    orderOf (a ^ j) = p := by
  rw [Nat.Coprime.orderOf_pow, ha]
  rwa [ha, (Fact.out : p.Prime).coprime_iff_not_dvd]

omit [Fintype K] in
/-- An element of order `p` is integral. -/
private theorem isIntegral_of_orderOf_eq (ha : orderOf a = p) : IsIntegral K a :=
  (IsPrimitiveRoot.orderOf a).isIntegral (ha ▸ (Fact.out : p.Prime).pos)

/-- The degree of an element of order `p` is the order of `|K|` modulo `p`. -/
private theorem natDegree_minpoly_of_orderOf_eq (ha : orderOf a = p) :
    (minpoly K a).natDegree = orderOf (Fintype.card K : ZMod p) := by
  subst ha
  exact natDegree_minpoly_eq_orderOf_card (orderOf_pos_iff.mp (Fact.out : Nat.Prime _).pos)

/-- **The roots of the two factors** [Roth2006], Problem 7.16(3), p. 239: the conjugates of `a ^ j`
are the `a ^ i` with `i` of the same quadratic character as `j`. -/
theorem rootSet_minpoly_pow_of_orderOf (hq : orderOf (Fintype.card K : ZMod p) = p / 2)
    (ha : orderOf a = p) {j : ℕ} (hj : ¬ p ∣ j) :
    (minpoly K (a ^ j)).rootSet E = {x | ∃ i, ¬ p ∣ i ∧
      (IsSquare (i : ZMod p) ↔ IsSquare (j : ZMod p)) ∧ a ^ i = x} := by
  have hj0 : (j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have ho := orderOf_pow_of_not_dvd ha hj
  have hi := isIntegral_of_orderOf_eq (K := K) ho
  have hpow {m n : ℕ} (h : (m : ZMod p) = n) : a ^ m = a ^ n := by
    rw [← pow_mod_orderOf, ← pow_mod_orderOf a n, ha, (ZMod.natCast_eq_natCast_iff' m n p).mp h]
  ext x
  rw [← isConjRoot_iff_mem_minpoly_rootSet hi, isConjRoot_iff_exists_pow_card_pow hi,
    natDegree_minpoly_of_orderOf_eq ho, hq, Set.mem_ofPred_eq]
  have key (u : ZMod p) := congrArg (u ∈ ·) (image_mul_pow_of_orderOf hq hj0)
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and, eq_iff_iff] at key
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h0, h⟩ := (key _).mp ⟨k, hk, rfl⟩
    refine ⟨j * Fintype.card K ^ k, ?_, by exact_mod_cast h, pow_mul ..⟩
    rw [← ZMod.natCast_eq_zero_iff]
    exact_mod_cast h0
  · rintro ⟨i, hi0, h, rfl⟩
    obtain ⟨k, hk, hik⟩ := (key i).mpr ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff], h⟩
    exact ⟨k, hk, by rw [← pow_mul]; exact hpow (by exact_mod_cast hik)⟩

/-- **The degree of the two factors** [Roth2006], Problem 7.16(3), p. 239. -/
theorem natDegree_minpoly_pow_of_orderOf (hq : orderOf (Fintype.card K : ZMod p) = p / 2)
    (ha : orderOf a = p) {j : ℕ} (hj : ¬ p ∣ j) : (minpoly K (a ^ j)).natDegree = p / 2 :=
  (natDegree_minpoly_of_orderOf_eq (orderOf_pow_of_not_dvd ha hj)).trans hq

/-- **The factorization of `X ^ p - 1`** [Roth2006], Problem 7.16(3), p. 239, for any `j` that is
not a square modulo `p`. The degrees are `natDegree_minpoly_pow_of_orderOf`. -/
theorem X_pow_sub_one_eq_mul_minpoly_of_orderOf (hq : orderOf (Fintype.card K : ZMod p) = p / 2)
    (ha : orderOf a = p) {j : ℕ} (hj : ¬ IsSquare (j : ZMod p)) :
    (X ^ p - 1 : K[X]) = (X - 1) * minpoly K a * minpoly K (a ^ j) := by
  have hp := (Fact.out : p.Prime)
  have hjp : ¬ p ∣ j := fun h => hj (by simp [(ZMod.natCast_eq_zero_iff j p).mpr h])
  have h1p : ¬ p ∣ 1 := hp.one_lt.ne' ∘ Nat.dvd_one.mp
  have ho := orderOf_pow_of_not_dvd ha hjp
  have hia := isIntegral_of_orderOf_eq (K := K) ha
  have hij := isIntegral_of_orderOf_eq (K := K) ho
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left fun h => by
    subst h
    exact hj (FiniteField.isSquare_of_char_two (ZMod.ringChar_zmod_n 2) _)
  have hX : (X - 1 : K[X]) = X - C 1 := by simp
  have hroot {i : ℕ} : aeval (a ^ i) (X ^ p - 1 : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, map_one, pow_right_comm, ← ha, pow_orderOf_eq_one, one_pow,
      sub_self]
  have hne {x : E} (hx : orderOf x = p) : ¬ (X - C 1 : K[X]) ∣ minpoly K x := fun h => by
    have h := (associated_of_dvd_dvd h ((irreducible_X_sub_C _).dvd_symm (minpoly.irreducible
      (isIntegral_of_orderOf_eq (K := K) hx)) h))
    have hx1 : x = 1 := by
      simpa [sub_eq_zero] using (aeval_eq_zero_of_dvd_aeval_eq_zero h.symm.dvd (minpoly.aeval K x))
    exact hp.one_lt.ne (by rw [← hx, hx1, orderOf_one])
  have hc : IsCoprime (minpoly K a) (minpoly K (a ^ j)) :=
    (minpoly.irreducible hia).coprime_iff_not_dvd.mpr fun h => by
      have h1 := rootSet_minpoly_pow_of_orderOf hq ha h1p
      have hj' : a ^ j ∈ (minpoly K (a ^ 1)).rootSet E := by
        rw [pow_one, eq_of_monic_of_associated (minpoly.monic hia) (minpoly.monic hij)
          ((minpoly.irreducible hia).associated_of_dvd (minpoly.irreducible hij) h),
          mem_rootSet_of_ne (minpoly.ne_zero hij), minpoly.aeval]
      rw [h1] at hj'
      obtain ⟨i, -, hi, h⟩ := hj'
      have : (i : ZMod p) = j := by
        rw [ZMod.natCast_eq_natCast_iff', ← ha]
        exact pow_injOn_Iio_orderOf (Nat.mod_lt _ (ha ▸ hp.pos)) (Nat.mod_lt _ (ha ▸ hp.pos))
          (by simpa only [pow_mod_orderOf] using h)
      exact hj (this ▸ hi.mpr (by simp))
  have hX' : (X ^ p - 1 : K[X]) = X ^ p - C 1 := by simp
  refine eq_of_monic_of_dvd_of_natDegree_le ?_ (hX' ▸ monic_X_pow_sub_C 1 hp.ne_zero) ?_ ?_
  · rw [hX]
    exact ((monic_X_sub_C 1).mul (minpoly.monic hia)).mul (minpoly.monic hij)
  · refine IsCoprime.mul_dvd (IsCoprime.mul_left ?_ hc) (IsCoprime.mul_dvd ?_ ?_ ?_) ?_
    · exact hX ▸ (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (hne ho)
    · exact hX ▸ (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (hne ha)
    · simpa using sub_dvd_pow_sub_pow (X : K[X]) 1 p
    · exact minpoly.dvd K a (by simpa using hroot (i := 1))
    · exact minpoly.dvd K _ (by simpa using hroot (i := j))
  · rw [hX, hX', natDegree_X_pow_sub_C, ((monic_X_sub_C 1).mul (minpoly.monic hia)).natDegree_mul
      (minpoly.monic hij), (monic_X_sub_C 1).natDegree_mul (minpoly.monic hia), natDegree_X_sub_C,
      natDegree_minpoly_of_orderOf_eq ha, natDegree_minpoly_of_orderOf_eq ho, hq]
    omega

omit [Fact p.Prime] in
/-- **The splitting field of `X ^ n - 1`** [Roth2006], Problem 7.16(2), p. 239, for any positive
`n`: an extension with an element of order `n`, whose degree is the order of `|K|` modulo `n`. -/
theorem isSplittingField_X_pow_sub_one_of_orderOf {n : ℕ} (hn : 0 < n)
    (hE : Module.finrank K E = orderOf (Fintype.card K : ZMod n)) (ha : orderOf a = n) :
    IsSplittingField K E (X ^ n - 1) := by
  have hr : IsPrimitiveRoot a n := ha ▸ .orderOf a
  have hd : (minpoly K a).natDegree = Module.finrank K E := by
    subst ha
    exact (natDegree_minpoly_eq_orderOf_card (orderOf_pos_iff.mp hn)).trans hE.symm
  have : FiniteDimensional K E :=
    .of_finrank_pos (hd ▸ minpoly.natDegree_pos (hr.isIntegral hn))
  have ht : Algebra.adjoin K {a} = ⊤ := Algebra.adjoin_eq_top_of_primitive_element
    (Algebra.IsAlgebraic.isAlgebraic a)
    ((Field.primitive_element_iff_minpoly_natDegree_eq K a).mpr hd)
  rw [← C_1]
  refine ⟨?_, top_unique (ht ▸ Algebra.adjoin_mono ?_)⟩
  · simpa using X_pow_sub_one_splits hr
  · rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero hn (1 : K))]
    simp [hr.pow_eq_one]

end Factor

variable {E : Type*} [Field E] [Algebra (ZMod 2) E] {a : E}

omit [Algebra (ZMod 2) E] in
/-- Powers of an element of order `p` depend on the exponent modulo `p`. -/
private theorem pow_eq_pow_val (ha : orderOf a = p) (n : ℕ) : a ^ n = a ^ (n : ZMod p).val := by
  rw [ZMod.val_natCast, ← ha, pow_mod_orderOf]

/-- The trace of `a ^ j` is the sum over the exponents of the same quadratic character. -/
private theorem algebraMap_trace_pow (h2 : orderOf (2 : ZMod p) = p / 2)
    (hE : Module.finrank (ZMod 2) E = p / 2) (ha : orderOf a = p) {j : ℕ} (hj : ¬ p ∣ j) :
    algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E (a ^ j)) =
      ∑ u : ZMod p with u ≠ 0 ∧ (IsSquare u ↔ IsSquare (j : ZMod p)), a ^ u.val := by
  have hp2 := (Fact.out : p.Prime).two_le
  have : FiniteDimensional (ZMod 2) E := .of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite (ZMod 2)
  have hj0 : (j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hE, ← image_mul_pow_of_orderOf h2 hj0, sum_image]
  · refine sum_congr rfl fun k _ => ?_
    rw [Nat.card_zmod, ← pow_mul, pow_eq_pow_val ha]
    push_cast
    rfl
  · intro k hk l hl h
    exact pow_injOn_Iio_orderOf (by simpa [h2] using hk) (by simpa [h2] using hl)
      (mul_left_cancel₀ hj0 h)

/-- **The trace is constant on the roots of each factor** [Roth2006], Problem 7.16(4), p. 239. The
extension can have any degree. -/
theorem trace_pow_eq_trace_pow_of_orderOf (h2 : orderOf (2 : ZMod p) = p / 2)
    (ha : orderOf a = p) {i j : ℕ} (hi : ¬ p ∣ i) (hj : ¬ p ∣ j)
    (h : IsSquare (i : ZMod p) ↔ IsSquare (j : ZMod p)) :
    Algebra.trace (ZMod 2) E (a ^ i) = Algebra.trace (ZMod 2) E (a ^ j) := by
  rw [← ZMod.natCast_eq_zero_iff] at hi hj
  have hm : (i : ZMod p) ∈ (range (p / 2)).image fun k => (j : ZMod p) * 2 ^ k := by
    rw [image_mul_pow_of_orderOf h2 hj]
    exact mem_filter.mpr ⟨mem_univ _, hi, h⟩
  obtain ⟨k, -, hk⟩ := mem_image.mp hm
  rw [← trace_pow_card_pow (a ^ j) k, ZMod.card, ← pow_mul, pow_eq_pow_val ha i, ← hk,
    pow_eq_pow_val ha (j * 2 ^ k)]
  push_cast
  rfl

/-- **The two values of the trace are different** [Roth2006], Problem 7.16(4), pp. 239–240: their
sum is `1`. -/
theorem trace_pow_add_trace_pow_of_orderOf (h2 : orderOf (2 : ZMod p) = p / 2)
    (hE : Module.finrank (ZMod 2) E = p / 2) (ha : orderOf a = p) {i j : ℕ} (hi : ¬ p ∣ i)
    (hj : ¬ p ∣ j) (h : ¬ (IsSquare (i : ZMod p) ↔ IsSquare (j : ZMod p))) :
    Algebra.trace (ZMod 2) E (a ^ i) + Algebra.trace (ZMod 2) E (a ^ j) = 1 := by
  have hr : IsPrimitiveRoot a p := ha ▸ .orderOf a
  have h0 := hr.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  have hs : ∑ k ∈ range p, a ^ k = ∑ u : ZMod p, a ^ u.val := by
    refine (sum_nbij' (fun u : ZMod p => u.val) (fun k => (k : ZMod p)) ?_ ?_ ?_ ?_ ?_).symm <;>
      simp +contextual [ZMod.val_lt, Nat.mod_eq_of_lt]
  have hu : ∑ u : ZMod p, a ^ u.val = 1 +
      ((∑ u : ZMod p with u ≠ 0 ∧ (IsSquare u ↔ IsSquare (i : ZMod p)), a ^ u.val) +
        ∑ u : ZMod p with u ≠ 0 ∧ (IsSquare u ↔ IsSquare (j : ZMod p)), a ^ u.val) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), ZMod.val_zero, pow_zero, ← sum_union]
    · congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
      tauto
    · refine disjoint_filter.mpr fun u _ hu hv => h (hu.2.symm.trans hv.2)
  apply (algebraMap (ZMod 2) E).injective
  rw [map_add, algebraMap_trace_pow h2 hE ha hi, algebraMap_trace_pow h2 hE ha hj, map_one]
  rw [hs, hu] at h0
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  exact (CharTwo.add_eq_zero.mp h0).symm

/-- **The trace sequence of an element of order `p`** [Roth2006], Problem 7.16(5), p. 240. The
book's sequence is that of `a = α⁻¹`. -/
theorem trace_pow_eq_ite_of_orderOf (h2 : orderOf (2 : ZMod p) = p / 2)
    (hE : Module.finrank (ZMod 2) E = p / 2) (ha : orderOf a = p)
    (h0 : Algebra.trace (ZMod 2) E a = 0) (i : ℕ) :
    Algebra.trace (ZMod 2) E (a ^ i) =
      if p ∣ i then ((p / 2 : ℕ) : ZMod 2) else if IsSquare (i : ZMod p) then 0 else 1 := by
  have h1 : ¬ p ∣ 1 := (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.mp
  have hs : IsSquare ((1 : ℕ) : ZMod p) := by simp
  split_ifs with hi hq
  · obtain ⟨k, rfl⟩ := hi
    rw [pow_mul, ← ha, pow_orderOf_eq_one, one_pow, ← map_one (algebraMap (ZMod 2) E),
      Algebra.trace_algebraMap, hE, ha, nsmul_one]
  · rw [trace_pow_eq_trace_pow_of_orderOf h2 ha hi h1 (by simp [hq]), pow_one, h0]
  · have := trace_pow_add_trace_pow_of_orderOf h2 hE ha h1 hi (by simp [hq])
    rwa [pow_one, h0, zero_add] at this

end Cslib
