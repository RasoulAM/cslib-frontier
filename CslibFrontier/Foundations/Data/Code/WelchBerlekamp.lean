/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.LinearCombination

/-!
# The Welch–Berlekamp equations with re-encoding

A codeword is the word of values `u (α j)` of a polynomial `u` of degree less than `k`, and `y` is
the received word. The positions split into a set `s` of `n - k` check positions and its complement.
The receiver first interpolates `y` on `sᶜ` by a polynomial `v` of degree less than `k`. The word
`y j - v (α j)` vanishes on `sᶜ`, so only the equations on `s` remain.

With `A = ∏ j ∈ s, (X - α j)`, `Ω = ∏ j ∈ sᶜ, (X - α j)` and the multipliers
`-Lagrange.nodalWeight univ α j` of the parity-check matrix, a pair `(V, N)` is feasible when it
solves these equations within the degree bounds. For at most `(n - k) / 2` errors every feasible
pair satisfies `N * Ω = V * (v - u)`. The feasible pair of least degree consists of the error
locator and its partner. Euclid's algorithm finds it, and it gives the error values.

`Cslib.Code.BerlekampWelch.IsSolution` is the other system for the same problem. It has equations at
all `n` positions and a locator of fixed degree.

## Main definitions

* `Cslib.Code.WelchBerlekamp.IsFeasible`: the Welch–Berlekamp equations and the degree bounds.

## Main results

* `Cslib.Code.WelchBerlekamp.parityCheckCode_neg_nodalWeight`: the parity-check matrix.
* `Cslib.Code.WelchBerlekamp.exists_isFeasible`: the equations have a solution.
* `Cslib.Code.WelchBerlekamp.IsFeasible.mul_nodal_compl_eq`: the identity for feasible pairs.
* `Cslib.Code.WelchBerlekamp.minimal_feasible_iff`: the minimal feasible pair.
* `Cslib.Code.WelchBerlekamp.isFeasible_row`, `Cslib.Code.WelchBerlekamp.exists_eq_C_mul_row`:
  Euclid's algorithm finds a feasible pair, and it is the minimal pair up to a scalar.
* `Cslib.Code.WelchBerlekamp.dvd_and_dvd_iff_dvd_nodal`: the common divisors of the minimal pair.
* `Cslib.Code.WelchBerlekamp.error_eq_of_notMem`, `Cslib.Code.WelchBerlekamp.error_eq_of_mem`:
  the error values.
* `Cslib.Code.WelchBerlekamp.interpolates_iff_exists_isFeasible`: the feasible pairs are the linear
  interpolants of the list-1 decoder.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 6.13, pp. 210–214,
  and Problem 9.4, pp. 291–292.
-/

public section

namespace Cslib.Code.WelchBerlekamp

open Finset ForMathlib.Lagrange Lagrange Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- [Roth2006], Problem 6.13(1), p. 211. The multipliers of the parity-check matrix of the code
whose generator matrix has unit multipliers. This is the case `-nodalWeight` of
`parityCheckCode_grsParityCheck`, also for `k > n`. -/
theorem parityCheckCode_neg_nodalWeight {n k : ℕ} {α : Fin n → F} (hα : Function.Injective α) :
    parityCheckCode (grsParityCheck α (fun j => -nodalWeight univ α j) (n - k)) =
      reedSolomon α k := by
  have hw (i : Fin n) : nodalWeight univ α i ≠ 0 := nodalWeight_ne_zero hα.injOn (mem_univ i)
  ext c
  rcases le_or_gt k n with hk | hk
  · rw [parityCheckCode_grsParityCheck hk hα fun i => neg_ne_zero.mpr (hw i)]
    simp only [div_neg, div_self (hw _), mem_generalizedReedSolomon]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert neg_mem hx using 1
      ext i
      simp
    · exact fun hc => ⟨-c, neg_mem hc, by ext i; simp⟩
  · refine iff_of_true ?_ (mem_reedSolomon.mpr ⟨interpolate univ α c,
      (degree_interpolate_lt _ hα.injOn).trans (by simpa using hk),
      funext fun i => eval_interpolate_at_node _ hα.injOn (mem_univ i)⟩)
    rw [mem_parityCheckCode, Nat.sub_eq_zero_of_le hk.le]
    exact Subsingleton.elim _ _

/-- [Roth2006], Problem 6.13(5), pp. 211–212. A nonzero solution `(V, N)` of the Welch–Berlekamp
equations on the check positions `s` for the word `z`. The degree bounds are `2 deg V < d + 1` and
`2 deg N < d - 1` with `d - 1 = #s`. By a remark in the source the pair is nonzero exactly when `V`
is. -/
structure IsFeasible (α z : ι → F) (s : Finset ι) (V N : F[X]) : Prop where
  /-- The first entry is nonzero. -/
  ne_zero : V ≠ 0
  /-- The bound `2 deg V < d + 1`. -/
  natDegree_le : 2 * V.natDegree ≤ #s + 1
  /-- The bound `2 deg N < d - 1`, which includes `N = 0`. -/
  degree_lt : N.degree < ((#s + 1) / 2 : ℕ)
  /-- The equations on the check positions. -/
  eval_eq : ∀ j ∈ s, N.eval (α j) =
    z j * -nodalWeight univ α j * (derivative (nodal s α)).eval (α j) * V.eval (α j)

variable {α y : ι → F} {s : Finset ι} {V N u v : F[X]}

/-- [Roth2006], Problem 6.13(5), p. 211. The equations have a solution for every word `z`, since the
degree bounds leave more than `#s` coefficients. The locators need not be distinct. -/
theorem exists_isFeasible (α z : ι → F) (s : Finset ι) : ∃ V N, IsFeasible α z s V N := by
  classical
  let m := (#s + 1) / 2
  by_cases hm : #(s.image α) < m
  · refine ⟨nodal (s.image α) id, 0, nodal_ne_zero, by rw [natDegree_nodal]; omega, by simp, ?_⟩
    intro j hj
    have h : (nodal (s.image α) id).eval (α j) = 0 :=
      eval_nodal_at_node (v := id) (mem_image_of_mem α hj)
    rw [h, eval_zero, mul_zero]
  let w (j : ι) := z j * -nodalWeight univ α j * (derivative (nodal s α)).eval (α j)
  let f : (degreeLT F (m + 1) × degreeLT F m) →ₗ[F] (s → F) := LinearMap.pi fun j =>
    (leval (α j)) ∘ₗ (degreeLT F m).subtype ∘ₗ LinearMap.snd F _ _ -
      w j • (leval (α j)) ∘ₗ (degreeLT F (m + 1)).subtype ∘ₗ LinearMap.fst F _ _
  have hf : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_prod, (degreeLTEquiv F _).finrank_eq, (degreeLTEquiv F _).finrank_eq]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨⟨⟨V, hV⟩, ⟨N, hN⟩⟩, h, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have he (j : ι) (hj : j ∈ s) : N.eval (α j) = w j * V.eval (α j) := by
    simpa [f, sub_eq_zero] using congrFun (LinearMap.mem_ker.mp h) ⟨j, hj⟩
  have hNd := mem_degreeLT.mp hN
  have hV0 : V ≠ 0 := by
    rintro rfl
    obtain rfl : N = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero (s.image α)
      (hNd.trans_le (Nat.cast_le.mpr (not_lt.mp hm))) (forall_mem_image.mpr fun j hj => by
        rw [he j hj, eval_zero, mul_zero])
    exact h0 rfl
  have hVd := (natDegree_lt_iff_degree_lt hV0).mpr (mem_degreeLT.mp hV)
  exact ⟨V, N, hV0, by omega, hNd, he⟩

/-- The hint of [Roth2006], Problem 6.13(6), p. 212. -/
private theorem nodalWeight_mul_eval (hα : Function.Injective α) {j : ι} (hj : j ∈ s) :
    nodalWeight univ α j * (derivative (nodal s α)).eval (α j) * (nodal sᶜ α).eval (α j) = 1 := by
  have h : nodal univ α = nodal s α * nodal sᶜ α := (prod_mul_prod_compl s _).symm
  have hw := nodalWeight_ne_zero hα.injOn (mem_univ j)
  rw [nodalWeight_eq_eval_derivative_nodal (mem_univ j), h, derivative_mul, eval_add, eval_mul,
    eval_mul, eval_nodal_at_node hj, zero_mul, add_zero] at hw ⊢
  rw [mul_assoc]
  exact inv_mul_cancel₀ fun h0 => hw (by rw [h0, inv_zero])

/-- [Roth2006], Problem 9.4, pp. 291–292, with its converse. For a word `z` that vanishes outside
the check positions, the bivariate polynomials `Q₀(x) + z V(x)` that satisfy the interpolation and
degree constraints of Section 9.3 come from the feasible pairs by `Q₀ = N * ∏ j ∈ sᶜ, (X - α j)`.
The remark on the converse, p. 292, prints the two coefficients of `Q` in the opposite order.
-/
theorem interpolates_iff_exists_isFeasible (hα : Function.Injective α) {z : ι → F}
    (hz : ∀ j ∉ s, z j = 0) {Q₀ : F[X]} :
    (V ≠ 0 ∧ 2 * V.natDegree ≤ #s + 1 ∧ Q₀.degree < ((#s + 1) / 2 + #sᶜ : ℕ) ∧
      ∀ j, Q₀.eval (α j) + z j * V.eval (α j) = 0) ↔
    ∃ N, Q₀ = N * nodal sᶜ α ∧ IsFeasible α z s V N := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨N, rfl⟩ : nodal sᶜ α ∣ Q₀ := (nodal_dvd_iff_of_injOn hα.injOn).mpr fun j hj => by
      simpa [hz j (mem_compl.mp hj)] using h4 j
    refine ⟨N, mul_comm _ _, h1, h2, ?_, fun j hj => ?_⟩
    · rw [degree_mul, degree_nodal, add_comm, Nat.cast_add] at h3
      exact lt_of_add_lt_add_right h3
    · have h := h4 j
      rw [eval_mul] at h
      linear_combination nodalWeight univ α j * (derivative (nodal s α)).eval (α j) * h -
        N.eval (α j) * nodalWeight_mul_eval hα hj
  · rintro ⟨N, rfl, h⟩
    refine ⟨h.ne_zero, h.natDegree_le, ?_, fun j => ?_⟩
    · rw [degree_mul, degree_nodal, Nat.cast_add]
      exact WithBot.add_lt_add_right WithBot.coe_ne_bot h.degree_lt
    · by_cases hj : j ∈ s
      · rw [eval_mul, h.eval_eq j hj]
        linear_combination -z j * V.eval (α j) * nodalWeight_mul_eval hα hj
      · rw [eval_mul, eval_nodal_at_node (mem_compl.mpr hj), hz j hj]; ring

variable [DecidableEq F]

/-- The derivative of the identity in [Roth2006], Problem 6.13(7), at an error, p. 213. -/
private theorem eval_derivative_mul_sub
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) {j : ι}
    (hj : u.eval (α j) ≠ y j) :
    (derivative (nodal {j | u.eval (α j) ≠ y j} α)).eval (α j) * (v.eval (α j) - u.eval (α j)) =
      (derivative N).eval (α j) * (nodal sᶜ α).eval (α j) +
        N.eval (α j) * (derivative (nodal sᶜ α)).eval (α j) := by
  have h := congrArg (fun p => (derivative p).eval (α j)) h7
  simp only [derivative_mul, eval_add, eval_mul, eval_sub] at h
  rw [eval_nodal_at_node (s := {j | u.eval (α j) ≠ y j}) (by simpa using hj)] at h
  linear_combination -h

/-- The numerator of the minimal pair vanishes at the errors in check positions. -/
private theorem eval_eq_zero_of_error (hα : Function.Injective α)
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) {j : ι}
    (hj : u.eval (α j) ≠ y j) (hs : j ∈ s) : N.eval (α j) = 0 := by
  have h := congrArg (eval (α j)) h7
  rw [eval_mul, eval_mul, eval_nodal_at_node (s := {j | u.eval (α j) ≠ y j}) (by simpa using hj),
    zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (eval_nodal_not_at_node fun i hi =>
    hα.ne fun e => mem_compl.mp hi (e ▸ hs))

section Reencoding

variable (hα : Function.Injective α) (hv : ∀ j ∉ s, v.eval (α j) = y j)

include hα hv

omit [DecidableEq F] in
/-- [Roth2006], Problem 6.13(6), p. 212. A feasible pair satisfies one equation at every
position. -/
theorem IsFeasible.eval_mul_add_eq_zero
    (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) (j : ι) :
    N.eval (α j) * (nodal sᶜ α).eval (α j) + V.eval (α j) * (y j - v.eval (α j)) = 0 := by
  by_cases hj : j ∈ s
  · rw [h.eval_eq j hj]
    linear_combination -(y j - v.eval (α j)) * V.eval (α j) * nodalWeight_mul_eval hα hj
  · rw [eval_nodal_at_node (mem_compl.mpr hj), hv j hj]; ring

/-- [Roth2006], Problem 6.13(12), p. 213. The greatest common divisor of the minimal pair, given by
the identity of part 9, is the locator of the errors in check positions. -/
theorem dvd_and_dvd_iff_dvd_nodal
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) {p : F[X]} :
    p ∣ nodal {j | u.eval (α j) ≠ y j} α ∧ p ∣ N ↔ p ∣ nodal {j ∈ s | u.eval (α j) ≠ y j} α := by
  have hV : nodal {j | u.eval (α j) ≠ y j} α =
      nodal {j ∈ s | u.eval (α j) ≠ y j} α * nodal {j ∈ sᶜ | u.eval (α j) ≠ y j} α := by
    rw [nodal, nodal, nodal, ← prod_union (disjoint_filter_filter disjoint_compl_right),
      ← filter_union, union_compl]
  constructor
  · rintro ⟨h1, h2⟩
    refine IsCoprime.dvd_of_dvd_mul_right (.of_isCoprime_of_dvd_left ?_ h2) (hV ▸ h1)
    refine IsCoprime.prod_right fun j hj => ?_
    obtain ⟨hjs, hj⟩ := mem_filter.mp hj
    refine ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun h => ?_).symm
    have h' := eval_derivative_mul_sub h7 hj
    rw [dvd_iff_isRoot.mp h, eval_nodal_at_node hjs, hv j (mem_compl.mp hjs), mul_zero, zero_mul,
      add_zero] at h'
    exact mul_ne_zero (eval_derivative_nodal_ne_zero hα.injOn (by simpa using hj))
      (sub_ne_zero.mpr hj.symm) h'
  · refine fun h => ⟨h.trans (hV ▸ dvd_mul_right _ _),
      h.trans ((nodal_dvd_iff_of_injOn hα.injOn).mpr fun j hj => ?_)⟩
    exact eval_eq_zero_of_error hα h7 (mem_filter.mp hj).2 (mem_filter.mp hj).1

omit hv in
/-- [Roth2006], Problem 6.13(13), p. 213. The value of an error outside the check positions,
from the pair given by the identity of part 9. -/
theorem error_eq_of_notMem
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) {j : ι}
    (hj : u.eval (α j) ≠ y j) (hs : j ∉ s) (hvj : v.eval (α j) = y j) :
    y j - u.eval (α j) = -(N.eval (α j) / (-nodalWeight univ α j * (nodal s α).eval (α j) *
      (derivative (nodal {j | u.eval (α j) ≠ y j} α)).eval (α j))) := by
  have h := eval_derivative_mul_sub h7 hj
  have hw := nodalWeight_mul_eval hα (mem_compl.mpr hs)
  rw [compl_compl] at hw
  have hd := eval_derivative_nodal_ne_zero (s := {j | u.eval (α j) ≠ y j}) hα.injOn
    (by simpa using hj)
  rw [eval_nodal_at_node (mem_compl.mpr hs), hvj, mul_zero, zero_add] at h
  have hw0 : nodalWeight univ α j * (nodal s α).eval (α j) ≠ 0 :=
    left_ne_zero_of_mul_eq_one ((mul_right_comm _ _ _).trans hw)
  rw [neg_mul, neg_mul, div_neg, neg_neg, eq_div_iff (mul_ne_zero hw0 hd)]
  linear_combination nodalWeight univ α j * (nodal s α).eval (α j) * h + N.eval (α j) * hw

omit hv in
/-- [Roth2006], Problem 6.13(14), p. 214. The value of an error in a check position, from the
pair given by the identity of part 9. -/
theorem error_eq_of_mem
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) {j : ι}
    (hj : u.eval (α j) ≠ y j) (hs : j ∈ s) :
    y j - u.eval (α j) = (y j - v.eval (α j)) - (derivative N).eval (α j) /
      (-nodalWeight univ α j * (derivative (nodal s α)).eval (α j) *
        (derivative (nodal {j | u.eval (α j) ≠ y j} α)).eval (α j)) := by
  have h := eval_derivative_mul_sub h7 hj
  have hw := nodalWeight_mul_eval hα hs
  have hd := eval_derivative_nodal_ne_zero (s := {j | u.eval (α j) ≠ y j}) hα.injOn
    (by simpa using hj)
  rw [eval_eq_zero_of_error hα h7 hj hs, zero_mul, add_zero] at h
  have hw0 : nodalWeight univ α j * (derivative (nodal s α)).eval (α j) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hw
  rw [neg_mul, neg_mul, div_neg, sub_neg_eq_add, ← sub_eq_iff_eq_add',
    eq_div_iff (mul_ne_zero hw0 hd)]
  linear_combination nodalWeight univ α j * (derivative (nodal s α)).eval (α j) * h +
    (derivative N).eval (α j) * hw

variable (hvu : (v - u).degree < #sᶜ)
  (he : 2 * hammingDist (fun j => u.eval (α j)) y ≤ #s)

include hvu he

/-- [Roth2006], Problem 6.13(7), p. 212. For at most `(n - k) / 2` errors every feasible pair
satisfies `N * Ω = V * (v - u)`. -/
theorem IsFeasible.mul_nodal_compl_eq
    (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) :
    N * nodal sᶜ α = V * (v - u) := by
  set J : Finset ι := {j | u.eval (α j) ≠ y j}
  have hJ : 2 * #J ≤ #s := he
  have hc := card_add_card_compl s
  have hJc := card_add_card_compl J
  have hV := h.natDegree_le
  refine eq_of_degree_sub_lt_of_eval_index_eq Jᶜ hα.injOn ?_ fun j hj => ?_
  swap
  · have huj : u.eval (α j) = y j := by simpa [J] using hj
    rw [eval_mul, eval_mul, eval_sub, huj]
    linear_combination h.eval_mul_add_eq_zero hα hv j
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [degree_mul, degree_nodal]
    refine (WithBot.add_lt_add_right (WithBot.natCast_ne_bot _) h.degree_lt).trans_le ?_
    exact_mod_cast (by omega : (#s + 1) / 2 + #sᶜ ≤ #Jᶜ)
  · rw [degree_mul, degree_eq_natDegree h.ne_zero]
    refine (WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hvu).trans_le ?_
    exact_mod_cast (by omega : V.natDegree + #sᶜ ≤ #Jᶜ)

/-- [Roth2006], Problem 6.13(8), p. 212. The error locator divides `V`. -/
theorem IsFeasible.nodal_dvd
    (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) :
    nodal {j | u.eval (α j) ≠ y j} α ∣ V := by
  refine (nodal_dvd_iff_of_injOn hα.injOn).mpr fun j hj => ?_
  have h7 := congrArg (eval (α j)) (h.mul_nodal_compl_eq hα hv hvu he)
  rw [eval_mul, eval_mul, eval_sub] at h7
  have h0 : V.eval (α j) * (y j - u.eval (α j)) = 0 := by
    linear_combination h.eval_mul_add_eq_zero hα hv j - h7
  exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (Ne.symm (mem_filter.mp hj).2))

omit he in
/-- [Roth2006], Problem 6.13(9), p. 212. The error locator is the first entry of a feasible pair.
For even `d` this includes `d / 2` errors. -/
theorem exists_isFeasible_nodal
    (he : 2 * hammingDist (fun j => u.eval (α j)) y ≤ #s + 1) :
    ∃ N, N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u) ∧
      IsFeasible α (fun j => y j - v.eval (α j)) s (nodal {j | u.eval (α j) ≠ y j} α) N := by
  set J : Finset ι := {j | u.eval (α j) ≠ y j} with hJ
  have hJc : #J = hammingDist (fun j => u.eval (α j)) y := rfl
  have hJz (j : ι) : (nodal J α).eval (α j) * (y j - u.eval (α j)) = 0 := by
    by_cases h : u.eval (α j) = y j
    · rw [h, sub_self, mul_zero]
    · rw [eval_nodal_at_node (by simpa [hJ] using h), zero_mul]
  have hdvd : nodal sᶜ α ∣ nodal J α * (v - u) := by
    refine (nodal_dvd_iff_of_injOn hα.injOn).mpr fun j hj => ?_
    rw [eval_mul, eval_sub, hv j (mem_compl.mp hj), hJz]
  obtain ⟨N, hN⟩ := hdvd
  refine ⟨N, by rw [hN, mul_comm], nodal_ne_zero, by rw [natDegree_nodal]; omega, ?_, ?_⟩
  · rcases eq_or_ne N 0 with rfl | h0
    · simp
    · have h1 : v - u ≠ 0 := by
        rintro h1; rw [h1, mul_zero] at hN
        exact (mul_ne_zero nodal_ne_zero h0) hN.symm
      have := congrArg natDegree hN
      rw [natDegree_mul nodal_ne_zero h1, natDegree_mul nodal_ne_zero h0, natDegree_nodal,
        natDegree_nodal] at this
      rw [degree_eq_natDegree h1] at hvu
      rw [degree_eq_natDegree h0]
      norm_cast at hvu ⊢; omega
  · intro j hj
    have h1 := congrArg (eval (α j)) hN
    rw [eval_mul, eval_mul, eval_sub] at h1
    have h2 := nodalWeight_mul_eval hα hj
    linear_combination (-N.eval (α j)) * h2 +
      nodalWeight univ α j * (derivative (nodal s α)).eval (α j) * (hJz j - h1)

/-- [Roth2006], Problem 6.13(9), p. 212. The degree of `N` is less than the degree of `V`. -/
theorem IsFeasible.degree_lt_degree
    (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) : N.degree < V.degree := by
  have h7 := congrArg degree (h.mul_nodal_compl_eq hα hv hvu he)
  rw [degree_mul, degree_mul, degree_nodal] at h7
  refine lt_of_add_lt_add_right (a := ((#sᶜ : ℕ) : WithBot ℕ)) (h7.trans_lt ?_)
  exact WithBot.add_lt_add_left (degree_ne_bot.mpr h.ne_zero) hvu

/-- [Roth2006], Problem 6.13(9), p. 212. A feasible pair with monic `V` and least
`max (deg V) (1 + deg N)` is the pair of the error locator and its partner. -/
theorem minimal_feasible_iff :
    (IsFeasible α (fun j => y j - v.eval (α j)) s V N ∧ V.Monic ∧
      ∀ V' N', IsFeasible α (fun j => y j - v.eval (α j)) s V' N' →
        max V.natDegree (X * N).natDegree ≤ max V'.natDegree (X * N').natDegree) ↔
    V = nodal {j | u.eval (α j) ≠ y j} α ∧ N * nodal sᶜ α = V * (v - u) := by
  have key {V N : F[X]} (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) :
      max V.natDegree (X * N).natDegree = V.natDegree := by
    refine max_eq_left ?_
    rcases eq_or_ne N 0 with rfl | h0
    · simp
    · rw [natDegree_X_mul h0]
      exact natDegree_lt_natDegree h0 (h.degree_lt_degree hα hv hvu he)
  obtain ⟨N₀, h₀, hf₀⟩ := exists_isFeasible_nodal hα hv hvu (by omega)
  constructor
  · rintro ⟨h, hm, hmin⟩
    have hd := hmin _ _ hf₀
    rw [key h, key hf₀] at hd
    exact ⟨eq_of_monic_of_dvd_of_natDegree_le nodal_monic hm (h.nodal_dvd hα hv hvu he) hd,
      h.mul_nodal_compl_eq hα hv hvu he⟩
  · rintro ⟨rfl, h⟩
    obtain rfl : N = N₀ := mul_right_cancel₀ nodal_ne_zero (h.trans h₀.symm)
    refine ⟨hf₀, nodal_monic, fun V' N' h' => ?_⟩
    rw [key hf₀, key h']
    exact natDegree_le_of_dvd (h'.nodal_dvd hα hv hvu he) h'.ne_zero

end Reencoding

section Euclid

variable {z : ι → F} {B : F[X]} (hB : ∀ j ∈ s, B.eval (α j) =
  z j * -nodalWeight univ α j * (derivative (nodal s α)).eval (α j))

include hB

omit [DecidableEq F] in
/-- [Roth2006], Problem 6.13(10), p. 213. A feasible pair satisfies `V * B ≡ N` modulo `A`, where
`B` interpolates the right-hand sides of the equations. -/
theorem IsFeasible.nodal_dvd_mul_sub (hα : Set.InjOn α s)
    (h : IsFeasible α z s V N) : nodal s α ∣ V * B - N := by
  refine (nodal_dvd_iff_of_injOn hα).mpr fun j hj => ?_
  rw [eval_sub, eval_mul, hB j hj, h.eval_eq j hj]
  ring

omit [DecidableEq F] in
/-- [Roth2006], Problem 6.13(11), p. 213. The row at which Euclid's algorithm stops is feasible.
This holds for every word `z`, without a bound on the number of errors. -/
theorem isFeasible_row (hBd : B.degree < #s) :
    let R := PolynomialEuclid.row (nodal s α) B
      (PolynomialEuclid.stopIndex (nodal s α) B ((#s + 1) / 2) + 1)
    IsFeasible α z s R.t R.r := by
  dsimp only
  have hab : B.degree < (nodal s α).degree := (degree_nodal (s := s) (v := α)) ▸ hBd
  have hk : (#s + 1) / 2 ≤ (nodal s α).natDegree := by rw [natDegree_nodal]; omega
  obtain ⟨hlt, hge⟩ := PolynomialEuclid.stopIndex_spec hab hk
  have hi := ne_zero_of_degree_gt ((WithBot.bot_lt_coe _).trans_le hge)
  obtain ⟨hsum, htlt⟩ := PolynomialEuclid.degree_identity hab hi
  have ht0 := ne_zero_of_degree_gt htlt
  refine ⟨ht0, ?_, hlt, fun j hj => ?_⟩
  · rw [degree_eq_natDegree ht0, degree_eq_natDegree hi, degree_nodal] at hsum
    rw [degree_eq_natDegree hi] at hge
    norm_cast at hsum hge
    omega
  · rw [← PolynomialEuclid.bezout, eval_add, eval_mul, eval_mul, eval_nodal_at_node hj, hB j hj]
    ring

end Euclid

/-- [Roth2006], Problem 6.13(11), p. 213. The row at which Euclid's algorithm stops is the minimal
feasible pair up to a nonzero scalar. -/
theorem exists_eq_C_mul_row (hα : Function.Injective α) (hv : ∀ j ∉ s, v.eval (α j) = y j)
    (hvu : (v - u).degree < #sᶜ)
    (he : 2 * hammingDist (fun j => u.eval (α j)) y ≤ #s) {B : F[X]} (hBd : B.degree < #s)
    (hB : ∀ j ∈ s, B.eval (α j) =
      (y j - v.eval (α j)) * -nodalWeight univ α j * (derivative (nodal s α)).eval (α j))
    (h7 : N * nodal sᶜ α = nodal {j | u.eval (α j) ≠ y j} α * (v - u)) :
    let R := PolynomialEuclid.row (nodal s α) B
      (PolynomialEuclid.stopIndex (nodal s α) B ((#s + 1) / 2) + 1)
    ∃ c : F, c ≠ 0 ∧ nodal {j | u.eval (α j) ≠ y j} α = C c * R.t ∧ N = C c * R.r := by
  intro R
  have h := ((minimal_feasible_iff hα hv hvu he).mpr ⟨rfl, h7⟩).1
  have hf := isFeasible_row hB hBd
  have hVd : 2 * (nodal {j | u.eval (α j) ≠ y j} α).natDegree ≤ #s := by rwa [natDegree_nodal]
  obtain ⟨c, hct, hcr⟩ := PolynomialEuclid.exists_mul_approximation_at_cutoff
    ((degree_nodal (s := s) (v := α)) ▸ hBd) (h.nodal_dvd_mul_sub hB hα.injOn)
    (by rw [natDegree_nodal (s := s)]; omega) h.degree_lt
  have hc := left_ne_zero_of_mul (hct ▸ h.ne_zero)
  have hd := natDegree_le_of_dvd (hf.nodal_dvd hα hv hvu he) hf.ne_zero
  rw [hct, natDegree_mul hc hf.ne_zero] at hd
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp (show c.natDegree = 0 by omega)
  exact ⟨a, C_ne_zero.mp hc, hct, hcr⟩

/-- [Roth2006], Problem 6.13(11), p. 213. For at most `(n - k) / 2` errors, every feasible
pair is a multiple of the row at which Euclid's algorithm stops. -/
theorem IsFeasible.exists_eq_mul_row (hα : Function.Injective α)
    (hv : ∀ j ∉ s, v.eval (α j) = y j) (hvu : (v - u).degree < #sᶜ)
    (he : 2 * hammingDist (fun j => u.eval (α j)) y ≤ #s) {B : F[X]} (hBd : B.degree < #s)
    (hB : ∀ j ∈ s, B.eval (α j) =
      (y j - v.eval (α j)) * -nodalWeight univ α j * (derivative (nodal s α)).eval (α j))
    (h : IsFeasible α (fun j => y j - v.eval (α j)) s V N) :
    let R := PolynomialEuclid.row (nodal s α) B
      (PolynomialEuclid.stopIndex (nodal s α) B ((#s + 1) / 2) + 1)
    ∃ c : F[X], V = c * R.t ∧ N = c * R.r := by
  intro R
  obtain ⟨N₀, h₀, -⟩ := exists_isFeasible_nodal hα hv hvu (by omega)
  obtain ⟨c, hc, ht, hr⟩ := exists_eq_C_mul_row hα hv hvu he hBd hB h₀
  obtain ⟨q, hq⟩ := h.nodal_dvd hα hv hvu he
  have hN : N = q * N₀ := by
    refine mul_right_cancel₀ (nodal_ne_zero (s := sᶜ) (v := α)) ?_
    rw [h.mul_nodal_compl_eq hα hv hvu he, hq]
    linear_combination -q * h₀
  refine ⟨q * C c, ?_, ?_⟩
  · rw [hq, ht]
    ring
  · rw [hN, hr]
    ring

end Cslib.Code.WelchBerlekamp
