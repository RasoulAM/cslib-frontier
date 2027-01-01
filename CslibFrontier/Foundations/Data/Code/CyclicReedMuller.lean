/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.CyclicDefiningSet
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.Duality
import CslibFrontier.Foundations.Data.Code.ReedMullerDual
import CslibFrontier.Foundations.Data.Nat.DigitSum
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitiveElementPowers
import Mathlib.FieldTheory.Finite.Extension

/-!
# Shortened Reed–Muller codes are cyclic

Map the points of `F ^ m` into an extension field by a linear map, and list the nonzero points as
the powers of a primitive element `α`. Deleting the zero point from a Reed–Muller code by shortening
then gives a cyclic code of length `q ^ m - 1`. Its roots are the powers `α ^ s` for which the
base-`q` digits of `s` have a sum bounded by the degree of the dual code.

The proof rests on one fact: the coordinates of `γ ^ s` are polynomials in the coordinates of `γ`,
of degree at most the digit sum of `s`, since taking `q`-th powers is linear. This puts the
shortened code inside the cyclic code, and the dimensions agree.

[Roth2006] states this for the binary field. The results here are for any finite field.

## Main results

* `Cslib.Code.apply_sum_smul_pow_mem_reedMuller`: the coordinates of a power.
* `Cslib.Code.shortenLinear_reedMuller_eq_cyclicCodeOfGen`: the shortened code and its roots.
* `Cslib.Code.exists_isCyclicSubmodule_shortenLinear_reedMuller`: every Reed–Muller code, shortened
  at zero, is cyclic, for one order of the nonzero points.
* `Cslib.Code.cosetClosure_filter_sum_digits`: the set of exponents is closed.
* `Cslib.Code.shortenLinear_reedMuller_le_bchCode`, `Cslib.Code.comp_mem_bchCode_of_mem_reedMuller`:
  containment in primitive BCH codes and in their extensions by a parity symbol.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 8.13, pp. 260–262][Roth2006]
-/

public section

namespace Cslib.Code

open Finset MvPolynomial BerlekampMasseyBCHForney
open Cslib.BitString (mem_orthogonal finrank_orthogonal_add_finrank)

variable {F : Type*} [Field F] {m : ℕ}

section Power

variable {A : Type*} [CommRing A] [Algebra F A]

/-- If every `F`-linear image of `f` is a Reed–Muller word of degree `d`, then multiplying `f` by a
linear form raises the degree by at most one. -/
private theorem mul_linear {d : ℕ} {f : (Fin m → F) → A}
    (hf : ∀ φ : A →ₗ[F] F, (fun x => φ (f x)) ∈ reedMuller F m d) (c : Fin m → A)
    (φ : A →ₗ[F] F) : (fun x => φ (f x * ∑ k, x k • c k)) ∈ reedMuller F m (d + 1) := by
  have h (k : Fin m) : (fun x : Fin m → F => x k * φ (f x * c k)) ∈ reedMuller F m (d + 1) := by
    obtain ⟨P, hP, h⟩ := mem_reedMuller.mp (hf (φ ∘ₗ LinearMap.mulRight F (c k)))
    refine mem_reedMuller.mpr ⟨X k * P, (totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_X]; omega
    · funext x
      have := congrFun h x
      simp_all
  convert Submodule.sum_mem _ fun k (_ : k ∈ univ) => h k using 1
  funext x
  simp [mul_sum, Finset.sum_apply]

/-- The same for the power of a linear form. -/
private theorem mul_pow_linear {d : ℕ} {f : (Fin m → F) → A}
    (hf : ∀ φ : A →ₗ[F] F, (fun x => φ (f x)) ∈ reedMuller F m d) (c : Fin m → A) (s : ℕ) :
    ∀ φ : A →ₗ[F] F, (fun x => φ (f x * (∑ k, x k • c k) ^ s)) ∈ reedMuller F m (d + s) := by
  induction s with
  | zero => simpa using hf
  | succ s ih => simpa only [pow_succ, ← mul_assoc, ← add_assoc] using mul_linear ih c

variable [Fintype F]

/-- **The coordinates of a power** ([Roth2006], Problem 8.13(1)–(3), pp. 260–261). Let `b k` be
elements of a commutative `F`-algebra. As a function of `x`, each `F`-linear image of
`(∑ k, x k • b k) ^ s` is given by a polynomial whose degree is at most the sum of the base-`q`
digits of `s`. -/
theorem apply_sum_smul_pow_mem_reedMuller (b : Fin m → A) (φ : A →ₗ[F] F) (s : ℕ) :
    (fun x : Fin m → F => φ ((∑ k, x k • b k) ^ s)) ∈
      reedMuller F m (Nat.digits (Fintype.card F) s).sum := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  suffices h : ∀ s, ∀ b : Fin m → A, ∀ (d : ℕ) (f : (Fin m → F) → A),
      (∀ φ : A →ₗ[F] F, (fun x => φ (f x)) ∈ reedMuller F m d) → ∀ φ : A →ₗ[F] F,
      (fun x => φ (f x * (∑ k, x k • b k) ^ s)) ∈
        reedMuller F m (d + (Nat.digits (Fintype.card F) s).sum) by
    have := h s b 0 1 (fun φ => mem_reedMuller.mpr ⟨C (φ 1), by simp, by simp⟩) φ
    simpa using this
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro b d f hf φ
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using hf φ
    have hfr (x : Fin m → F) : (∑ k, x k • b k) ^ Fintype.card F =
        ∑ k, x k • b k ^ Fintype.card F := by
      have h := map_sum (FiniteField.frobeniusAlgHom F A) (fun k => x k • b k) univ
      simpa only [map_smul, FiniteField.coe_frobeniusAlgHom] using h
    have := ih _ (Nat.div_lt_self hs hq) (fun k => b k ^ Fintype.card F) _ _
      (mul_pow_linear hf b (s % Fintype.card F)) φ
    rw [Nat.digits_def' hq hs, List.sum_cons, ← add_assoc]
    simpa only [← hfr, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div] using this

end Power

/-! ### Digit sums -/

/-- A number with digit sum at least `a * (q - 1) + b` is at least `(b + 1) * q ^ a - 1`. -/
private theorem succ_mul_pow_le_of_le_sum_digits {q : ℕ} (hq : 1 < q) (a : ℕ) :
    ∀ s b, a * (q - 1) + b ≤ (Nat.digits q s).sum → (b + 1) * q ^ a ≤ s + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction a with
  | zero =>
    intro s b h
    have := Nat.digit_sum_le (p + 1) s
    simp only [zero_mul, zero_add, pow_zero, mul_one] at h ⊢
    omega
  | succ a ih =>
    intro s b h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [Nat.digits_zero, List.sum_nil, add_mul] at h
      omega
    rw [Nat.digits_def' hq hs, List.sum_cons] at h
    have hdiv := Nat.div_add_mod s (p + 1)
    have hc := Nat.mod_lt s (by omega : 0 < p + 1)
    generalize s / (p + 1) = t at *
    generalize s % (p + 1) = c at *
    subst hdiv
    obtain ⟨g, rfl⟩ : ∃ g, p = c + g := ⟨p - c, by omega⟩
    have := ih t (b + g) (by rw [Nat.add_mul] at h; omega)
    have hpos : 1 ≤ (c + g + 1) ^ a := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    generalize (c + g + 1) ^ a = Q at *
    nlinarith [Nat.zero_le (g * Q)]

/-- The exponents below `q ^ m` with digit sum at most `d` correspond to vectors of digits. -/
private theorem card_filter_sum_digits {q : ℕ} (hq : 1 < q) (m d : ℕ) :
    #{s ∈ range (q ^ m) | (Nat.digits q s).sum ≤ d} =
      Fintype.card {a : Fin m → Fin q // ∑ i, (a i).val ≤ d} := by
  have hs (a : Fin m → Fin q) :
      (Nat.digits q (finFunctionFinEquiv a)).sum = ∑ i, (a i).val := by
    rw [finFunctionFinEquiv_apply, ← Nat.ofDigits_ofFn_eq_sum q fun i => (a i).val,
      Nat.sum_digits_ofDigits_eq_sum hq (l := m) ⟨by simp, by simp⟩, List.sum_ofFn]
  rw [Fintype.card_subtype, ← card_map (finFunctionFinEquiv.toEmbedding.trans Fin.valEmbedding)]
  congr 1
  ext s
  simp only [mem_filter, mem_range, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨finFunctionFinEquiv.symm ⟨s, h⟩, ?_, by simp⟩
    rw [← hs, Equiv.apply_symm_apply]
    exact hd
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(finFunctionFinEquiv a).isLt, (hs a).trans_le ha⟩

/-- The exponents with digit sum at most `d` form a union of cyclotomic cosets, so the roots in
`shortenLinear_reedMuller_eq_cyclicCodeOfGen` are all the roots ([Roth2006], Problem 8.13(4)). -/
theorem cosetClosure_filter_sum_digits (q m d : ℕ) :
    cosetClosure q (q ^ m - 1) {s ∈ range (q ^ m - 1) | (Nat.digits q s).sum ≤ d} =
      {s ∈ range (q ^ m - 1) | (Nat.digits q s).sum ≤ d} := by
  refine Subset.antisymm (fun s hs => ?_) (subset_cosetClosure fun s hs =>
    mem_range.mp (mem_filter.mp hs).1)
  refine mem_filter.mpr ⟨mem_range.mpr (lt_of_mem_cosetClosure hs), ?_⟩
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_cosetClosure.mp hs
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; cases m <;> simp at hi)
  exact (ForMathlib.Nat.sum_digits_mod_pow_sub_one_le q m _).trans
    ((Nat.sum_digits_mul_pow hq t i).trans_le (mem_filter.mp ht).2)

/-! ### The cyclic form -/

variable [Fintype F] {E : Type*} [Field E] [Algebra F E] {α : E}

/-- A Reed–Muller word is orthogonal to the powers with digit sum at most the degree of the dual
code. -/
private theorem sum_mul_pow_eq_zero (b : Fin m → E) {d s : ℕ}
    (hd : d < m * (Fintype.card F - 1)) (hs : (Nat.digits (Fintype.card F) s).sum ≤ d)
    {x : (Fin m → F) → F} (hx : x ∈ reedMuller F m (m * (Fintype.card F - 1) - d - 1)) :
    ∑ p, algebraMap F E (x p) * (∑ k, p k • b k) ^ s = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff F _).mp fun φ => ?_
  rw [← orthogonal_reedMuller hd] at hx
  have h0 := mem_orthogonal.mp hx _
    (reedMuller_mono hs (apply_sum_smul_pow_mem_reedMuller b φ s))
  rw [← h0, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- An enumeration of points by the powers of `α` reaches exactly the nonzero points. -/
private theorem map_univ_eq [DecidableEq F] (b : Fin m → E) (h0 : α ≠ 0)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) : univ.map emb = univ.erase 0 := by
  refine eq_of_subset_of_card_le (fun p hp => ?_) (by simp [card_erase_of_mem])
  obtain ⟨j, -, rfl⟩ := mem_map.mp hp
  refine mem_erase.mpr ⟨fun h => pow_ne_zero j.val h0 ?_, mem_univ _⟩
  simp [← hemb, h]

/-- A sum over all points, split into the point zero and the powers of `α`. -/
private theorem sum_eq_add_sum_emb (b : Fin m → E) (h0 : α ≠ 0)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) (f : (Fin m → F) → E) :
    ∑ p, f p = f 0 + ∑ j, f (emb j) := by
  classical
  rw [← add_sum_erase _ _ (mem_univ 0), ← map_univ_eq b h0 hemb, sum_map]

/-- The word of a shortened code vanishes at the powers of `α` with small digit sum. -/
private theorem sum_mul_pow_eq_zero_of_mem_shortenLinear (b : Fin m → E) (h0 : α ≠ 0)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) {d s : ℕ} (hd : d < m * (Fintype.card F - 1))
    (hs : (Nat.digits (Fintype.card F) s).sum ≤ d) {c : Fin (Fintype.card F ^ m - 1) → F}
    (hc : c ∈ shortenLinear (reedMuller F m (m * (Fintype.card F - 1) - d - 1)) emb) :
    ∑ j, algebraMap F E (c j) * (α ^ s) ^ j.val = 0 := by
  have h := sum_mul_pow_eq_zero b hd hs ((mem_shortenLinear _ _ _).mp hc)
  rw [sum_eq_add_sum_emb b h0 hemb, extend_of_notMem emb c fun j hj => pow_ne_zero j.val h0 (by
    simp [← hemb, hj])] at h
  simpa [hemb, extend_emb, pow_right_comm] using h

/-- **Shortened Reed–Muller codes are cyclic** ([Roth2006], Problem 8.13(4)–(5), p. 261, for the
binary field). Let `α` have order `q ^ m - 1` in an extension field, and let `emb` list the nonzero
points of `F ^ m` so that the linear map `p ↦ ∑ k, p k • b k` sends them to the powers of `α`.
Shortening the dual of the Reed–Muller code of degree `d` gives the
cyclic code whose roots are the `α ^ s` such that the base-`q` digits of `s` have sum at most
`d`. -/
theorem shortenLinear_reedMuller_eq_cyclicCodeOfGen [DecidableEq E] (b : Fin m → E)
    (hα : orderOf α = Fintype.card F ^ m - 1)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) {d : ℕ} (hd : d < m * (Fintype.card F - 1)) :
    shortenLinear (reedMuller F m (m * (Fintype.card F - 1) - d - 1)) emb =
      cyclicCodeOfGen (Fintype.card F ^ m - 1) (rootGenerator F
        ({s ∈ range (Fintype.card F ^ m - 1) | (Nat.digits (Fintype.card F) s).sum ≤ d}.image
          (α ^ ·))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h0 := (isOfFinOrder_of_orderOf_eq_card_pow_sub_one hm hα).isUnit.ne_zero
  have hcl := cosetClosure_filter_sum_digits (Fintype.card F) m d
  set S : Finset ℕ :=
    {s ∈ range (Fintype.card F ^ m - 1) | (Nat.digits (Fintype.card F) s).sum ≤ d} with hS
  have hcard : #S = Module.finrank F (reedMuller F m d) := by
    rw [finrank_reedMuller, ← card_filter_sum_digits hq, hS]
    congr 1
    ext s
    simp only [mem_filter, mem_range, and_congr_left_iff]
    refine fun hs => ⟨fun h => by omega, fun h => lt_of_le_of_ne (by omega) ?_⟩
    rintro rfl
    rw [ForMathlib.Nat.sum_digits_pow_sub_one] at hs
    omega
  -- One inclusion, and the count of the dimension.
  refine Submodule.eq_of_le_of_finrank_le (fun c hc => ?_) ?_
  · rw [mem_cyclicCodeOfGen_rootGenerator_iff]
    exact fun s hs => sum_mul_pow_eq_zero_of_mem_shortenLinear b h0 hemb hd (mem_filter.mp hs).2 hc
  have h1 := finrank_orthogonal_add_finrank (punctureLinear (reedMuller F m d) emb)
  rw [orthogonal_punctureLinear, orthogonal_reedMuller hd, Fintype.card_fin] at h1
  have h2 := finrank_punctureLinear_le (reedMuller F m d) emb
  have h3 := finrank_cyclicCodeOfGen_rootGenerator F hα S
  rw [hcl] at h3
  omega

/-- A primitive element of the extension of degree `m`, with a basis and the enumeration of the
nonzero points by its powers. -/
private theorem exists_basis_enumeration (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 0 < m) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (b : Module.Basis (Fin m) F E) (α : E)
      (emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)), orderOf α = Fintype.card F ^ m - 1 ∧
        ∀ j, ∑ k, emb j k • b k = α ^ j.val := by
  have := Fact.mk (CharP.char_is_prime F (ringChar F))
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨α, hα⟩ := exists_orderOf_eq_of_dvd_natCard_sub_one
    (E := FiniteField.Extension F (ringChar F) m) dvd_rfl
  rw [FiniteField.natCard_extension, Nat.card_eq_fintype_card] at hα
  let b := Module.finBasisOfFinrankEq F _ (FiniteField.finrank_extension F (ringChar F) m)
  refine ⟨_, inferInstance, inferInstance, b, α,
    ⟨fun j => b.equivFun (α ^ j.val), fun i j h => Fin.ext ?_⟩, hα,
    fun j => b.sum_equivFun (α ^ j.val)⟩
  exact pow_injOn_Iio_orderOf (i.isLt.trans_eq hα.symm) (j.isLt.trans_eq hα.symm)
    (b.equivFun.injective h)

/-- **Every Reed–Muller code, shortened at zero, is cyclic**, for one order of the nonzero points
that serves all degrees ([Roth2006], Problem 8.13, pp. 260–261, for the binary field). -/
theorem exists_isCyclicSubmodule_shortenLinear_reedMuller (F : Type*) [Field F] [Fintype F]
    (m : ℕ) :
    ∃ emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F), Set.range emb = {0}ᶜ ∧
      ∀ e, IsCyclicSubmodule (shortenLinear (reedMuller F m e) emb) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin (Fintype.card F ^ 0 - 1)) := by simp
    refine ⟨.ofIsEmpty, by ext p; simp [Subsingleton.elim p 0], fun e c hc => ?_⟩
    rwa [Subsingleton.elim (cyclicShiftWord c) c]
  obtain ⟨E, _, _, b, α, emb, hα, hemb⟩ := exists_basis_enumeration F hm
  have hr : Set.range emb = {0}ᶜ := by
    rw [← Set.image_univ, ← coe_univ, ← coe_map, map_univ_eq b
      (isOfFinOrder_of_orderOf_eq_card_pow_sub_one hm hα).isUnit.ne_zero hemb]
    simp [Set.compl_eq_univ_sdiff]
  refine ⟨emb, hr, fun e => ?_⟩
  by_cases he : e < m * (Fintype.card F - 1)
  · obtain ⟨d, hd, rfl⟩ : ∃ d < m * (Fintype.card F - 1), e = m * (Fintype.card F - 1) - d - 1 :=
      ⟨m * (Fintype.card F - 1) - e - 1, by omega, by omega⟩
    rw [shortenLinear_reedMuller_eq_cyclicCodeOfGen b hα hemb hd]
    exact isCyclicSubmodule_cyclicCodeOfGen
      (rootGenerator_image_pow_dvd_X_pow_sub_one F (hα ▸ pow_orderOf_eq_one α) _ _)
  · exact fun c _ => by simp [reedMuller_eq_top (not_lt.mp he)]

/-! ### Containment in BCH codes -/

/-- The shortened Reed–Muller code is a subcode of the BCH code of length `q ^ m - 1` with first
root `1` and designed distance `(v + 1) * q ^ u`, where `u * (q - 1) + v = d + 1` ([Roth2006],
Problem 8.13(6), p. 262). The distance is largest for `v < q`. For `q = 2` the choice `u = d + 1`,
`v = 0` gives `2 ^ (d + 1)`; the book has `2 ^ d`. If `d + 1 = m * (q - 1)`, the choice `u = m`,
`v = 0` gives one more than the length, and the shortened code is zero. -/
theorem shortenLinear_reedMuller_le_bchCode (b : Fin m → E) (h0 : α ≠ 0)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) {d u v : ℕ}
    (hd : d < m * (Fintype.card F - 1))
    (huv : u * (Fintype.card F - 1) + v = d + 1) :
    shortenLinear (reedMuller F m (m * (Fintype.card F - 1) - d - 1)) emb ≤
      bchCode F (Fintype.card F ^ m - 1) α 0 ((v + 1) * Fintype.card F ^ u) := by
  intro c hc
  rw [mem_bchCode_iff]
  intro j hj
  have hs : (Nat.digits (Fintype.card F) j).sum ≤ d := by
    by_contra! h
    have := succ_mul_pow_le_of_le_sum_digits Fintype.one_lt_card u _ v (huv.trans_le h)
    omega
  simpa [wordToPolyF, Polynomial.aeval_monomial] using
    sum_mul_pow_eq_zero_of_mem_shortenLinear b h0 hemb hd hs hc

/-- The Reed–Muller code is a subcode of an extended primitive BCH code ([Roth2006],
Problem 8.13(6), p. 262): the symbols at the nonzero points form a word of the narrow-sense code,
and the symbol at zero is the parity symbol. -/
theorem comp_mem_bchCode_of_mem_reedMuller (b : Fin m → E) (h0 : α ≠ 0)
    {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
    (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) {d u v : ℕ}
    (hd : d < m * (Fintype.card F - 1))
    (huv : u * (Fintype.card F - 1) + v = d + 1)
    {x : (Fin m → F) → F} (hx : x ∈ reedMuller F m (m * (Fintype.card F - 1) - d - 1)) :
    x ∘ emb ∈ bchCode F (Fintype.card F ^ m - 1) α 1 ((v + 1) * Fintype.card F ^ u - 1) ∧
      x 0 + ∑ j, x (emb j) = 0 := by
  constructor
  · rw [mem_bchCode_iff]
    intro j hj
    have hs : (Nat.digits (Fintype.card F) (1 + j)).sum ≤ d := by
      by_contra! h
      have := succ_mul_pow_le_of_le_sum_digits Fintype.one_lt_card u _ v (huv.trans_le h)
      omega
    have h := sum_mul_pow_eq_zero b hd hs hx
    rw [sum_eq_add_sum_emb b h0 hemb] at h
    simpa [hemb, wordToPolyF, Polynomial.aeval_monomial, pow_right_comm] using h
  · have h := sum_mul_pow_eq_zero b (s := 0) hd (by simp) hx
    rw [sum_eq_add_sum_emb b h0 hemb] at h
    exact (algebraMap F E).injective (by simpa using h)

end Cslib.Code
