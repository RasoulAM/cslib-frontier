/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.SparseGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounding `𝔽₂`-degree by Fourier granularity and sparsity

By Plancherel against the subcube indicator `1_{∀ i ∈ Sᶜ, x i = false}`
(`BitString.fourierCoeff_ite_forall_mem_eq`), the number of true points of a Boolean function `f`
in that subcube equals `2 ^ #S * ∑_{T ⊆ Sᶜ} f̂(T)`. When every Fourier coefficient of
`bitVal ℝ ∘ f` is an integer multiple of `2⁻ᵏ` (`2⁻ᵏ`-granular), every subcube with `#S > k`
contains an even number of true points, so all `𝔽₂`-monomials of degree above `k` vanish
(`BitString.totalDegree_bitVal_le_of_granular`) [O'Donnell, Exercise 6.12(b)][ODonnell2014].
Combining this with granularity from Fourier sparsity
(`BitString.exists_fourierCoeff_eq_intCast_of_card_lt` in `SparseGranularity`) yields
`deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity(f̂))⌋` (`BitString.totalDegree_bitVal_le_log_sparsity`), and hence
`2 ^ deg_{𝔽₂}(f) ≤ sparsity(f̂)` whenever `f` is nonzero
(`BitString.two_pow_totalDegree_bitVal_le_sparsity`) [O'Donnell, Exercise 6.12(a)][ODonnell2014].

## Main results

* `Cslib.BitString.card_subcube_true_eq_two_pow_mul_sum_fourierCoeff`: subcube accepting-input
  count expressed via the Fourier coefficients of `bitVal ℝ ∘ f` on `Sᶜ`.
* `Cslib.BitString.totalDegree_bitVal_le_of_granular`: Exercise 6.12(b), `2⁻ᵏ`-granularity of
  `(bitVal ℝ ∘ f)^` implies `deg_{𝔽₂}(f) ≤ k`.
* `Cslib.BitString.totalDegree_bitVal_le_log_sparsity`,
  `Cslib.BitString.two_pow_totalDegree_bitVal_le_sparsity`: Exercise 6.12(a),
  `deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity((bitVal ℝ ∘ f)^))⌋`.

## Usage

Open `Cslib.BitString`. All `𝔽₂`-degree bounds hold over every commutative ring `R` of
characteristic two (`[CommRing R] [CharP R 2]`), in particular `R = ZMod 2`, matching
`ZModTwoDegree`. `totalDegree_bitVal_le_log_sparsity` holds even for the constant `false` function
(`totalDegree = 0 = Nat.log 2 0`), while `two_pow_totalDegree_bitVal_le_sparsity` requires
`∃ x, f x = true` because `2 ^ 0 = 1 > 0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.12(a–b), p. 165.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of accepting inputs of `f` supported on `S` equals
`2 ^ #S * ∑ T ∈ Sᶜ.powerset, fourierCoeff (bitVal ℝ ∘ f) T`. -/
theorem card_subcube_true_eq_two_pow_mul_sum_fourierCoeff (f : (ι → Bool) → Bool)
    (S : Finset ι) :
    (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℝ) =
      (2 : ℝ) ^ #S * ∑ T ∈ Sᶜ.powerset, fourierCoeff (fun x => bitVal ℝ (f x)) T := by
  have hplanch := expect_mul_eq_sum_fourierCoeff_mul (fun x => bitVal ℝ (f x))
    (fun x => if ∀ i ∈ Sᶜ, x i = false then (1 : ℝ) else 0)
  have hlhs : 𝔼 x, bitVal ℝ (f x) * (if ∀ i ∈ Sᶜ, x i = false then (1 : ℝ) else 0) =
      (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    have hterm (x : ι → Bool) :
        bitVal ℝ (f x) * (if ∀ i ∈ Sᶜ, x i = false then (1 : ℝ) else 0) =
          if (∀ i ∈ Sᶜ, x i = false) ∧ f x = true then 1 else 0 := by
      cases f x <;> split_ifs <;> simp_all
    simp_rw [hterm, sum_boole]
  have hrhs : ∑ T : Finset ι, fourierCoeff (fun x => bitVal ℝ (f x)) T *
        fourierCoeff (fun x => if ∀ i ∈ Sᶜ, x i = false then (1 : ℝ) else 0) T =
      (∑ T ∈ Sᶜ.powerset, fourierCoeff (fun x => bitVal ℝ (f x)) T) / (2 : ℝ) ^ #Sᶜ := by
    have hchi0 (T : Finset ι) : chi ℝ T (fun _ => false) = 1 := by simp [chi]
    simp_rw [fourierCoeff_ite_forall_mem_eq, hchi0, mul_ite, mul_zero, ← sum_filter,
      filter_subset_univ, mul_one_div, ← sum_div]
  rw [hlhs, hrhs] at hplanch
  have hcard : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ #S * (2 : ℝ) ^ #Sᶜ := by
    rw [← pow_add, card_add_card_compl]
  rw [hcard] at hplanch
  have h2s : (2 : ℝ) ^ #S ≠ 0 := by positivity
  have h2sc : (2 : ℝ) ^ #Sᶜ ≠ 0 := by positivity
  field_simp at hplanch
  linarith

/-- **Granularity bounds `𝔽₂`-degree** [O'Donnell, Exercise 6.12(b)][ODonnell2014]: if every
Fourier coefficient of `bitVal ℝ ∘ f` is an integer multiple of `2⁻ᵏ`, then `f` has `𝔽₂`-degree
at most `k` over every commutative ring `R` of characteristic two. -/
theorem totalDegree_bitVal_le_of_granular {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} {k : ℕ}
    (hgran : ∀ T : Finset ι, ∃ m : ℤ, fourierCoeff (fun x => bitVal ℝ (f x)) T = m / (2 : ℝ) ^ k) :
    totalDegree (fun x => bitVal R (f x)) ≤ k := by
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hSk
  rw [subsetMobius_bitVal_eq_zero_iff]
  choose m hm using hgran
  have hc := card_subcube_true_eq_two_pow_mul_sum_fourierCoeff f S
  simp_rw [hm, ← sum_div] at hc
  have hpow : (2 : ℝ) ^ #S = (2 : ℝ) ^ k * (2 : ℝ) ^ (#S - k) := by
    rw [← pow_add, show k + (#S - k) = #S by omega]
  have hcast : (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℝ) =
      ((∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k) : ℤ) := by
    push_cast
    rw [hpow] at hc
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp at hc
    linarith
  have hint : (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℤ) =
      (∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k) := by exact_mod_cast hcast
  have h2dvd : (2 : ℤ) ∣ (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℤ) := by
    rw [hint, show (#S - k) = (#S - k - 1) + 1 by omega, pow_succ]
    exact ⟨(∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k - 1), by ring⟩
  exact even_iff_two_dvd.2 (Int.ofNat_dvd.1 h2dvd)

/-- **Fourier sparsity bounds `𝔽₂`-degree** [O'Donnell, Exercise 6.12(a)][ODonnell2014]: for every
Boolean function `f` and every commutative ring `R` of characteristic two,
`deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity((bitVal ℝ ∘ f)^))⌋`. -/
theorem totalDegree_bitVal_le_log_sparsity {R : Type*} [CommRing R] [CharP R 2]
    (f : (ι → Bool) → Bool) :
    totalDegree (fun x => bitVal R (f x)) ≤
      Nat.log 2 #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} := by
  let s := #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0}
  refine totalDegree_bitVal_le_of_granular (R := R) fun T => ?_
  have hs : s < 2 ^ (Nat.log 2 s + 1) := by
    by_cases h0 : s = 0
    · simp [h0]
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  obtain ⟨m, hm⟩ := exists_fourierCoeff_eq_intCast_of_card_lt (Nat.log 2 s)
    (fun x => bitVal ℝ (f x))
    (fun x => by cases f x <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]) hs T
  refine ⟨m, ?_⟩
  have h2 : (2 : ℝ) ^ Nat.log 2 s ≠ 0 := by positivity
  rw [eq_div_iff h2, mul_comm]
  exact hm

/-- **Exponential sparsity lower bound from `𝔽₂`-degree** [O'Donnell, Exercise 6.12(a)]
[ODonnell2014]: every nonzero Boolean function satisfies
`2 ^ deg_{𝔽₂}(f) ≤ sparsity((bitVal ℝ ∘ f)^)`. -/
theorem two_pow_totalDegree_bitVal_le_sparsity {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} (hpos : ∃ x, f x = true) :
    2 ^ totalDegree (fun x => bitVal R (f x)) ≤
      #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} := by
  have hs_ne : #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} ≠ 0 := by
    intro h0
    have hcoeff : ∀ T, fourierCoeff (fun x => bitVal ℝ (f x)) T = 0 := fun T => by
      by_contra hne
      have hmem : T ∈ univ.filter fun U => fourierCoeff (fun x => bitVal ℝ (f x)) U ≠ 0 :=
        mem_filter.2 ⟨mem_univ _, hne⟩
      rw [card_eq_zero.1 h0] at hmem
      exact notMem_empty T hmem
    obtain ⟨x, hx⟩ := hpos
    have hfx := (sum_fourierCoeff_mul_chi (fun y => bitVal ℝ (f y)) x).symm
    simp only [hcoeff, zero_mul, sum_const_zero, hx, bitVal_true] at hfx
    norm_num at hfx
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (totalDegree_bitVal_le_log_sparsity (R := R) f)).trans
      (Nat.pow_log_le_self 2 hs_ne)

/-! ### Boundary witness -/

/-- The nonzero hypothesis in `two_pow_totalDegree_bitVal_le_sparsity` is necessary: the constant
`false` function has `totalDegree = 0` and Fourier sparsity `0`, while `2 ^ 0 = 1 > 0`. -/
private example :
    #{T : Finset (Fin 1) | fourierCoeff (fun _ : Fin 1 → Bool => bitVal ℝ false) T ≠ 0} = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro T hT
  have := (mem_filter.1 hT).right
  simp [fourierCoeff_const] at this

end Cslib.BitString
