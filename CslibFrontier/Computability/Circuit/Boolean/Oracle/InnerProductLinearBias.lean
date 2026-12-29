/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bent-function bias bounds for low-rank `𝔽₂`-linear oracle gates on inner product

For `IP_M(u, v) = u ⬝ᵥ v` on `BitString (M + M)` (`M ≥ 1`), let `dotProductZeroSet M` and
`dotProductOneSet M` be the `false` and `true` fibers. Using the bent-function Fourier flatness of
`signVal (u ⬝ᵥ v)` (`abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits`) and exact constant-mode
cancellation, every `f = g ∘ L` factoring through a `Bool`-linear map `L` of `𝔽₂`-rank `r ≤ ℓ`
satisfies `|(dotProductZeroSet M).expect f - (dotProductOneSet M).expect f| ≤`
`(2 / (1 - 2 ^ (-(2 * M : ℤ)))) * √(Var(f)) * √(2 ^ r - 1) / 2 ^ M`, yielding
`(2 / (1 - 2 ^ (-(2 * M : ℤ)))) * 2 ^ ((ℓ : ℝ) / 2 - M)` for `[-1, 1]`-valued `g` (half that for
`[0, 1]`-valued `g`) and an exponential weight/fan-in lower bound
`(3 / 8) * 2 ^ M ≤ (∑ j, |c j|) * 2 ^ ((ℓ : ℝ) / 2)` for margin-`1` real linear combinations of
rank-`≤ ℓ` `𝔽₂`-linear oracle gates separating the two fibers.

## Main definitions

* `Cslib.BitString.dotProductZeroSet`, `Cslib.BitString.linearMapRank`

## Main results

* `Cslib.BitString.expect_dotProductZeroSet_sub_dotProductOneSet`,
  `Cslib.BitString.abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_sqrt_var`,
  `Cslib.BitString.abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_abs_le_one`,
  `Cslib.BitString.abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_mem_Icc`,
  `Cslib.BitString.linearOracle_ptf_weight_lower_bound`,
  `Cslib.BitString.linearOracle_ptf_weight_lower_bound_of_mem_Icc`

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 1][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### Inner-product fibers and exact constant cancellation -/

/-- The zero fiber `{(u, v) ∈ {0, 1}^{2M} | u ⬝ᵥ v = false}` of the inner product modulo two. -/
def dotProductZeroSet (M : ℕ) : Finset (BitString (M + M)) :=
  univ.filter fun z => (fstBits z ⬝ᵥ sndBits z) = false
/-- The `𝔽₂`-rank of a `Bool`-linear map between bit-string spaces. -/
noncomputable def linearMapRank {n m : ℕ} (L : BitString n →ₗ[Bool] BitString m) : ℕ :=
  Module.finrank Bool (LinearMap.range L)

/-- The `𝔽₂`-rank of `L` equals the `ZMod 2`-rank of `linearMapZModEquiv (Fin n) (Fin m) L`. -/
theorem linearMapRank_eq_finrank_zmod {n m : ℕ} (L : BitString n →ₗ[Bool] BitString m) :
    linearMapRank L =
      Module.finrank (ZMod 2) (LinearMap.range (linearMapZModEquiv (Fin n) (Fin m) L)) := by
  rw [linearMapRank, ← submoduleZModIso_range, finrank_submoduleZModIso]
/-- The `𝔽₂`-rank of `L : BitString n →ₗ[Bool] BitString m` is at most `m`. -/
theorem linearMapRank_le_codomain {n m : ℕ} (L : BitString n →ₗ[Bool] BitString m) :
    linearMapRank L ≤ m := by
  rw [linearMapRank_eq_finrank_zmod]; exact (Submodule.finrank_le _).trans_eq (by simp)
private theorem two_zpow_neg_two_mul (M : ℕ) :
    (2 : ℝ) ^ (-(2 * M : ℤ)) = ((2 : ℝ) ^ (2 * M))⁻¹ := by
  rw [zpow_neg, show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
private theorem three_fourths_le_one_sub_two_zpow {M : ℕ} (hM : 1 ≤ M) :
    (3 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 * M : ℤ)) := by
  rw [two_zpow_neg_two_mul]
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * M) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4]
private theorem one_sub_two_zpow_pos {M : ℕ} (hM : 1 ≤ M) :
    (0 : ℝ) < 1 - (2 : ℝ) ^ (-(2 * M : ℤ)) := by linarith [three_fourths_le_one_sub_two_zpow hM]
private theorem disjoint_dotProductZeroSet_dotProductOneSet (M : ℕ) :
    Disjoint (dotProductZeroSet M) (dotProductOneSet M) :=
  Finset.disjoint_left.mpr fun _ h0 h1 => by
    have e0 := (mem_filter.mp h0).2; have e1 := (mem_filter.mp h1).2; rw [e0] at e1; cases e1
private theorem union_dotProductZeroSet_dotProductOneSet (M : ℕ) :
    dotProductZeroSet M ∪ dotProductOneSet M = univ := by
  ext z; simp only [dotProductZeroSet, dotProductOneSet, mem_union, mem_filter, mem_univ, true_and,
    iff_true]; cases fstBits z ⬝ᵥ sndBits z <;> simp

private theorem sum_signVal_mul_eq_sub (M : ℕ) (f : BitString (M + M) → ℝ) :
    (∑ z : BitString (M + M), signVal (fstBits z ⬝ᵥ sndBits z) * f z) =
      (∑ z ∈ dotProductZeroSet M, f z) - ∑ z ∈ dotProductOneSet M, f z := by
  rw [← union_dotProductZeroSet_dotProductOneSet M,
    sum_union (disjoint_dotProductZeroSet_dotProductOneSet M),
    show ∑ z ∈ dotProductZeroSet M, signVal (fstBits z ⬝ᵥ sndBits z) * f z =
        ∑ z ∈ dotProductZeroSet M, f z from
      sum_congr rfl fun z hz => by simp [(mem_filter.mp hz).2],
    show ∑ z ∈ dotProductOneSet M, signVal (fstBits z ⬝ᵥ sndBits z) * f z =
        ∑ z ∈ dotProductOneSet M, -f z from
      sum_congr rfl fun z hz => by simp [(mem_filter.mp hz).2],
    Finset.sum_neg_distrib f, sub_eq_add_neg]

private theorem card_dotProductZeroSet_add_sub (M : ℕ) :
    (#(dotProductZeroSet M) : ℝ) + (#(dotProductOneSet M) : ℝ) = (2 : ℝ) ^ (2 * M) ∧
    (#(dotProductZeroSet M) : ℝ) - (#(dotProductOneSet M) : ℝ) = (2 : ℝ) ^ M := by
  have haddN : #(dotProductZeroSet M) + #(dotProductOneSet M) = 2 ^ (M + M) := by
    rw [← card_union_of_disjoint (disjoint_dotProductZeroSet_dotProductOneSet M),
      union_dotProductZeroSet_dotProductOneSet, card_univ, BitString.card]
  have hadd : (#(dotProductZeroSet M) : ℝ) + (#(dotProductOneSet M) : ℝ) = (2 : ℝ) ^ (2 * M) := by
    have h := congrArg (Nat.cast (R := ℝ)) haddN; push_cast at h; simpa only [two_mul] using h
  have hsub : (#(dotProductZeroSet M) : ℝ) - (#(dotProductOneSet M) : ℝ) = (2 : ℝ) ^ M := by
    have hsum := sum_signVal_mul_eq_sub M (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at hsum
    have hexp := expect_signVal_dotProduct_fstBits_sndBits M
    rw [Fintype.expect_eq_sum_div_card, BitString.card, hsum,
      show ((2 ^ (M + M) : ℕ) : ℝ) = (2 : ℝ) ^ M * (2 : ℝ) ^ M by push_cast [pow_add]; rfl] at hexp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    field_simp [hpos.ne'] at hexp; linarith
  exact ⟨hadd, hsub⟩

/-- Exact cardinality of the zero fiber: `2 * |A₀| = 2^(2M) + 2^M`. -/
theorem two_mul_card_dotProductZeroSet (M : ℕ) :
    2 * (#(dotProductZeroSet M) : ℝ) = (2 : ℝ) ^ (2 * M) + (2 : ℝ) ^ M := by
  have ⟨h1, h2⟩ := card_dotProductZeroSet_add_sub M; linarith
/-- Exact cardinality of the one fiber: `2 * |B₀| = 2^(2M) - 2^M`. -/
theorem two_mul_card_dotProductOneSet (M : ℕ) :
    2 * (#(dotProductOneSet M) : ℝ) = (2 : ℝ) ^ (2 * M) - (2 : ℝ) ^ M := by
  have ⟨h1, h2⟩ := card_dotProductZeroSet_add_sub M; linarith
/-- For every `M`, the zero fiber of `IP_M` is nonempty. -/
theorem dotProductZeroSet_nonempty (M : ℕ) : (dotProductZeroSet M).Nonempty := by
  refine ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change ((0 : BitString M) ⬝ᵥ (0 : BitString M)) = 0; simp [dotProduct]

/-- Exact constant-canceling identity relating the fiber expectation difference
`𝔼_{IP=0}[f] - 𝔼_{IP=1}[f]` to the centered inner-product correlation
`𝔼[f · (-1)^{IP_M}] - 2⁻ᴹ 𝔼[f]`. -/
theorem expect_dotProductZeroSet_sub_dotProductOneSet {M : ℕ} (hM : 1 ≤ M)
    (f : BitString (M + M) → ℝ) :
    (dotProductZeroSet M).expect f - (dotProductOneSet M).expect f =
      (2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) *
        ((𝔼 z : BitString (M + M), signVal (fstBits z ⬝ᵥ sndBits z) * f z) -
          (2 : ℝ) ^ (-(M : ℤ)) * (𝔼 z : BitString (M + M), f z)) := by
  set S₀ : ℝ := ∑ z ∈ dotProductZeroSet M, f z; set S₁ : ℝ := ∑ z ∈ dotProductOneSet M, f z
  have hsum_all : (∑ z : BitString (M + M), f z) = S₀ + S₁ := by
    rw [← union_dotProductZeroSet_dotProductOneSet M,
      sum_union (disjoint_dotProductZeroSet_dotProductOneSet M)]
  have hA : (#(dotProductZeroSet M) : ℝ) = ((2 : ℝ) ^ (2 * M) + (2 : ℝ) ^ M) / 2 := by
    linarith [two_mul_card_dotProductZeroSet M]
  have hB : (#(dotProductOneSet M) : ℝ) = ((2 : ℝ) ^ (2 * M) - (2 : ℝ) ^ M) / 2 := by
    linarith [two_mul_card_dotProductOneSet M]
  have hpow2M : (2 : ℝ) ^ (2 * M) = ((2 : ℝ) ^ M) ^ 2 := by rw [mul_comm, pow_mul]
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2M_gt_one : (1 : ℝ) < (2 : ℝ) ^ M := one_lt_pow₀ (by norm_num) (by omega)
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    BitString.card, hsum_all, sum_signVal_mul_eq_sub,
    show ((2 ^ (M + M) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * M) by push_cast [two_mul]; rfl,
    two_zpow_neg_two_mul, zpow_neg, zpow_natCast, hA, hB, hpow2M]
  set p : ℝ := (2 : ℝ) ^ M
  have hne1 : p ^ 2 + p ≠ 0 := by positivity
  have hne2 : p ^ 2 - p ≠ 0 := by nlinarith
  have hne3 : p ≠ 0 := h2M_pos.ne'; have hne5 : p ^ 2 - 1 ≠ 0 := by nlinarith
  change S₀ / ((p ^ 2 + p) / 2) - S₁ / ((p ^ 2 - p) / 2) =
    2 / (1 - (p ^ 2)⁻¹) * ((S₀ - S₁) / p ^ 2 - p⁻¹ * ((S₀ + S₁) / p ^ 2))
  rw [show 1 - (p ^ 2)⁻¹ = (p ^ 2 - 1) / p ^ 2 by field_simp [hne3]]
  field_simp [hne1, hne2, hne3, hne5]; ring

/-! ### Factoring through a surjective linear map of exact rank `r` -/

private theorem expect_comp_surjective_linearMap {n r : ℕ}
    (L : BitString n →ₗ[Bool] BitString r) (hL : Function.Surjective L) (h : BitString r → ℝ) :
    (𝔼 z : BitString n, h (L z)) = 𝔼 y : BitString r, h y := by
  classical
  have hfiber (y : BitString r) :
      #(univ.filter fun z : BitString n => L z = y) = Fintype.card (LinearMap.ker L) := by
    obtain ⟨z₀, rfl⟩ := hL y
    let e : {z : BitString n // z ∈ univ.filter fun z => L z = L z₀} ≃ LinearMap.ker L :=
      { toFun := fun z => ⟨z.val + z₀, by
          rw [LinearMap.mem_ker, map_add, (mem_filter.mp z.property).2, BitString.add_self]⟩
        invFun := fun k => ⟨k.val + z₀, mem_filter.mpr ⟨mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp k.property, zero_add]⟩⟩
        left_inv := fun _ =>
          Subtype.ext (by dsimp only; rw [add_assoc, BitString.add_self, add_zero])
        right_inv := fun _ =>
          Subtype.ext (by dsimp only; rw [add_assoc, BitString.add_self, add_zero]) }
    rw [← Fintype.card_coe, Fintype.card_congr e]
  have hsum : ∀ f : BitString r → ℝ,
      (∑ z : BitString n, f (L z)) =
        (Fintype.card (LinearMap.ker L) : ℝ) * ∑ y : BitString r, f y := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := univ) (fun _ _ => mem_univ _), mul_sum]
    exact sum_congr rfl fun y _ => by
      rw [sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2],
        sum_const, hfiber y, nsmul_eq_mul]
  have hcard : (Fintype.card (BitString n) : ℝ) =
      (Fintype.card (LinearMap.ker L) : ℝ) * (Fintype.card (BitString r) : ℝ) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using hsum (fun _ => (1 : ℝ))
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨⟨0, Submodule.zero_mem _⟩⟩)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum h, hcard]
  exact mul_div_mul_left _ _ hker_pos.ne'

private theorem exists_surjective_factorization {n q : ℕ}
    (L : BitString n →ₗ[Bool] BitString q) :
    ∃ (L' : BitString n →ₗ[Bool] BitString (linearMapRank L))
      (embed : BitString (linearMapRank L) → BitString q),
      Function.Surjective L' ∧ ∀ z, embed (L' z) = L z := by
  let LZ := linearMapZModEquiv (Fin n) (Fin q) L
  let e : LinearMap.range LZ ≃ₗ[ZMod 2] (Fin (linearMapRank L) → ZMod 2) :=
    (Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.range LZ)
      (linearMapRank_eq_finrank_zmod L).symm).equivFun
  let L'Z := e.toLinearMap.comp LZ.rangeRestrict
  let L' := (linearMapZModEquiv (Fin n) (Fin (linearMapRank L))).symm L'Z
  let embed : BitString (linearMapRank L) → BitString q :=
    fun y => (toZModSpace (Fin q)).symm (e.symm (toZModSpace (Fin (linearMapRank L)) y)).val
  refine ⟨L', embed, fun y => ?_, fun z => ?_⟩
  · have hrr : Function.Surjective LZ.rangeRestrict :=
      fun ⟨_, hv⟩ => let ⟨x, hx⟩ := LinearMap.mem_range.mp hv; ⟨x, Subtype.ext hx⟩
    obtain ⟨w, hw⟩ := (e.surjective.comp hrr) (toZModSpace (Fin (linearMapRank L)) y)
    refine ⟨(toZModSpace (Fin n)).symm w, ?_⟩
    simp only [L', linearMapZModEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    exact (congrArg (toZModSpace (Fin (linearMapRank L))).symm hw).trans
      ((toZModSpace (Fin (linearMapRank L))).symm_apply_apply y)
  · simp only [embed, L', linearMapZModEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    change (toZModSpace (Fin q)).symm
      (e.symm (e (LZ.rangeRestrict (toZModSpace (Fin n) z)))).val = L z
    rw [e.symm_apply_apply]
    exact (congrArg (toZModSpace (Fin q)).symm (linearMapZModEquiv_toZModSpace L z)).trans
      ((toZModSpace (Fin q)).symm_apply_apply (L z))

private def adjointMask {n r : ℕ} (L : BitString n →ₗ[Bool] BitString r)
    (S : Finset (Fin r)) : Finset (Fin n) :=
  univ.filter fun i => parityOn S (L (Pi.single i true)) = true
private theorem parityOn_eq_sum_bool {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    parityOn S x = ∑ j ∈ S, x j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | insert j S hj ih => rw [parityOn_insert hj, sum_insert hj, ih, Bool.add_eq_xor]
private theorem chi_comp_linearMap {n r : ℕ} (L : BitString n →ₗ[Bool] BitString r)
    (S : Finset (Fin r)) (z : BitString n) : chi ℝ S (L z) = chi ℝ (adjointMask L S) z := by
  rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, parityOn_eq_sum_bool, parityOn_eq_sum_bool]
  congr 1
  have hz : z = ∑ i : Fin n, z i • Pi.single i true := by
    ext j; rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, show (true : Bool) = 1 from rfl,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  conv_lhs => rw [hz]
  rw [map_sum]; simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [show ∀ i : Fin n,
      (∑ j ∈ S, z i * L (Pi.single i true) j) = z i * ∑ j ∈ S, L (Pi.single i true) j from
    fun i => (Finset.mul_sum S _ _).symm]
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun i => parityOn S (L (Pi.single i true)) = true),
    show ∑ i ∈ univ.filter (fun i => ¬ parityOn S (L (Pi.single i true)) = true),
        z i * ∑ j ∈ S, L (Pi.single i true) j = 0 from
      Finset.sum_eq_zero fun i hi => by
        rw [← parityOn_eq_sum_bool, Bool.eq_false_iff.mpr (mem_filter.mp hi).2,
          ← Bool.zero_eq_false, mul_zero], add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    rw [← parityOn_eq_sum_bool, (mem_filter.mp hi).2]; exact mul_one (z i)

/-! ### Bent-function discrepancy for low-rank `𝔽₂`-linear oracle gates -/

/-- **Variance-sharp bent-function bias bound on `IP_M`**: for every `M ≥ 1`, every `Bool`-linear
map `L : BitString (M + M) →ₗ[Bool] BitString q` of rank `r := linearMapRank L`, and every
`g : BitString q → ℝ`, setting `f := g ∘ L`,
`|(dotProductZeroSet M).expect f - (dotProductOneSet M).expect f| ≤`
`(2 / (1 - 2 ^ (-(2 * M : ℤ)))) * √((𝔼 z, f z ^ 2) - (𝔼 z, f z) ^ 2) * √(2 ^ r - 1) / 2 ^ M`. -/
theorem abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_sqrt_var {M q : ℕ} (hM : 1 ≤ M)
    (L : BitString (M + M) →ₗ[Bool] BitString q) (g : BitString q → ℝ) :
    |(dotProductZeroSet M).expect (fun z => g (L z)) -
        (dotProductOneSet M).expect (fun z => g (L z))| ≤
      (2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) *
        Real.sqrt ((𝔼 z : BitString (M + M), g (L z) ^ 2) -
          (𝔼 z : BitString (M + M), g (L z)) ^ 2) *
        Real.sqrt ((2 : ℝ) ^ (linearMapRank L) - 1) / (2 : ℝ) ^ M := by
  classical
  obtain ⟨L', embed, hL'surj, hfactor⟩ := exists_surjective_factorization L
  let r := linearMapRank L; let gt : BitString r → ℝ := fun y => g (embed y)
  simp_rw [show ∀ z, g (L z) = gt (L' z) from fun z => by simp only [gt, hfactor]]
  rw [expect_dotProductZeroSet_sub_dotProductOneSet hM]
  have hfac_pos : (0 : ℝ) < 2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ))) :=
    div_pos (by norm_num) (one_sub_two_zpow_pos hM)
  rw [abs_mul, abs_of_pos hfac_pos]
  have hexp_gt : (𝔼 z : BitString (M + M), gt (L' z)) = fourierCoeff gt ∅ := by
    rw [expect_comp_surjective_linearMap L' hL'surj gt, fourierCoeff_empty]
  have hvar :
      (𝔼 z : BitString (M + M), gt (L' z) ^ 2) - (𝔼 z : BitString (M + M), gt (L' z)) ^ 2 =
        ∑ S ∈ univ.erase ∅, fourierCoeff gt S ^ 2 := by
    rw [expect_comp_surjective_linearMap L' hL'surj (fun y => gt y ^ 2),
      show (𝔼 y, gt y ^ 2) = ∑ S, fourierCoeff gt S ^ 2 by
        simpa only [sq] using expect_mul_eq_sum_fourierCoeff_mul gt gt,
      hexp_gt, ← Finset.add_sum_erase univ (fun S => fourierCoeff gt S ^ 2) (mem_univ ∅)]
    ring
  have hcorr :
      (𝔼 z : BitString (M + M), signVal (fstBits z ⬝ᵥ sndBits z) * gt (L' z)) -
        (2 : ℝ) ^ (-(M : ℤ)) * (𝔼 z : BitString (M + M), gt (L' z)) =
      ∑ S ∈ univ.erase (∅ : Finset (Fin r)), fourierCoeff gt S *
        fourierCoeff (fun z : BitString (M + M) => signVal (fstBits z ⬝ᵥ sndBits z))
          (adjointMask L' S) := by
    have hlin : (𝔼 z : BitString (M + M), signVal (fstBits z ⬝ᵥ sndBits z) * gt (L' z)) =
        ∑ S : Finset (Fin r), fourierCoeff gt S *
          fourierCoeff (fun z : BitString (M + M) => signVal (fstBits z ⬝ᵥ sndBits z))
            (adjointMask L' S) := by
      conv_lhs =>
        enter [2, z, 2]
        rw [← sum_fourierCoeff_mul_chi gt (L' z)]
      sum_ring [fourierCoeff, Fintype.expect_eq_sum_div_card, chi_comp_linearMap]
    rw [hlin, ← Finset.add_sum_erase univ _ (mem_univ ∅), hexp_gt,
      show adjointMask L' ∅ = ∅ by ext i; simp [adjointMask]]
    simp only [fourierCoeff_empty, expect_signVal_dotProduct_fstBits_sndBits, zpow_neg,
      zpow_natCast]; ring
  have hcs : ∑ S ∈ univ.erase (∅ : Finset (Fin r)), |fourierCoeff gt S| ≤
      Real.sqrt (∑ S ∈ univ.erase ∅, fourierCoeff gt S ^ 2) * Real.sqrt ((2 : ℝ) ^ r - 1) := by
    have hcard : (#(univ.erase (∅ : Finset (Fin r))) : ℝ) = (2 : ℝ) ^ r - 1 := by
      rw [card_erase_of_mem (mem_univ ∅), card_univ, Fintype.card_finset, Fintype.card_fin,
        Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase (∅ : Finset (Fin r)))
      (fun S => |fourierCoeff gt S|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, hcard] at hsq
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hbound :
      |∑ S ∈ univ.erase (∅ : Finset (Fin r)), fourierCoeff gt S *
          fourierCoeff (fun z : BitString (M + M) => signVal (fstBits z ⬝ᵥ sndBits z))
            (adjointMask L' S)| ≤
        Real.sqrt (∑ S ∈ univ.erase ∅, fourierCoeff gt S ^ 2) *
          Real.sqrt ((2 : ℝ) ^ r - 1) / (2 : ℝ) ^ M := by
    calc _ ≤ ∑ S ∈ univ.erase (∅ : Finset (Fin r)), |fourierCoeff gt S| * (1 / (2 : ℝ) ^ M) :=
          (abs_sum_le_sum_abs _ _).trans_eq <| sum_congr rfl fun S _ => by
            rw [abs_mul, abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
      _ = (∑ S ∈ univ.erase (∅ : Finset (Fin r)), |fourierCoeff gt S|) / (2 : ℝ) ^ M := by
          rw [← sum_mul, mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right hcs (by positivity)
  rw [hcorr, hvar]
  exact (mul_le_mul_of_nonneg_left hbound hfac_pos.le).trans_eq (by ring)

private theorem abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_var_le {M q ℓ : ℕ}
    (hM : 1 ≤ M) (L : BitString (M + M) →ₗ[Bool] BitString q) (hRank : linearMapRank L ≤ ℓ)
    (g : BitString q → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : (𝔼 z : BitString (M + M), g (L z) ^ 2) -
      (𝔼 z : BitString (M + M), g (L z)) ^ 2 ≤ σ ^ 2) :
    |(dotProductZeroSet M).expect (fun z => g (L z)) -
        (dotProductOneSet M).expect (fun z => g (L z))| ≤
      (2 * σ / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ)) := by
  have hsqrt_r : Real.sqrt ((2 : ℝ) ^ (linearMapRank L) - 1) / (2 : ℝ) ^ M ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ)) := by
    have hle : (2 : ℝ) ^ (linearMapRank L) - 1 ≤ (2 : ℝ) ^ ℓ := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hRank]
    have h1 : Real.sqrt ((2 : ℝ) ^ (linearMapRank L) - 1) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) :=
      (Real.sqrt_le_sqrt hle).trans_eq <| by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    calc _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) / (2 : ℝ) ^ (M : ℝ) := by
          rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
  have hsqrt_v : Real.sqrt ((𝔼 z : BitString (M + M), g (L z) ^ 2) -
      (𝔼 z : BitString (M + M), g (L z)) ^ 2) ≤ σ :=
    (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq hσ)
  calc _ ≤ (2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) *
          (Real.sqrt ((𝔼 z : BitString (M + M), g (L z) ^ 2) -
            (𝔼 z : BitString (M + M), g (L z)) ^ 2) *
            (Real.sqrt ((2 : ℝ) ^ (linearMapRank L) - 1) / (2 : ℝ) ^ M)) :=
        (abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_sqrt_var hM L g).trans_eq (by ring)
    _ ≤ (2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (σ * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_v hsqrt_r (by positivity) hσ)
          (div_nonneg (by norm_num) (one_sub_two_zpow_pos hM).le)
    _ = _ := by ring

/-- **Rank-`≤ ℓ` `𝔽₂`-linear oracle gate bias bound on `IP_M` (`[-1, 1]`-valued gates)**:
`|(dotProductZeroSet M).expect (g ∘ L) - (dotProductOneSet M).expect (g ∘ L)| ≤`
`(2 / (1 - 2 ^ (-(2 * M : ℤ)))) * 2 ^ ((ℓ : ℝ) / 2 - M)`. -/
theorem abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_abs_le_one {M q ℓ : ℕ}
    (hM : 1 ≤ M) (L : BitString (M + M) →ₗ[Bool] BitString q) (hRank : linearMapRank L ≤ ℓ)
    (g : BitString q → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    |(dotProductZeroSet M).expect (fun z => g (L z)) -
        (dotProductOneSet M).expect (fun z => g (L z))| ≤
      (2 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ)) := by
  have hsq : (𝔼 z : BitString (M + M), g (L z) ^ 2) ≤ 1 :=
    (Finset.expect_le_expect fun z _ => by have := abs_le.mp (hg (L z)); nlinarith).trans_eq
      (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
  simpa only [mul_one] using abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_var_le
    hM L hRank g zero_le_one (by linarith [sq_nonneg (𝔼 z : BitString (M + M), g (L z))])

/-- **Rank-`≤ ℓ` `𝔽₂`-linear oracle gate bias bound on `IP_M` (`[0, 1]`-valued gates)**:
for `[0, 1]`-valued `g`, the variance is at most `1 / 4`, improving the factor by `1 / 2`. -/
theorem abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_mem_Icc {M q ℓ : ℕ}
    (hM : 1 ≤ M) (L : BitString (M + M) →ₗ[Bool] BitString q) (hRank : linearMapRank L ≤ ℓ)
    (g : BitString q → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    |(dotProductZeroSet M).expect (fun z => g (L z)) -
        (dotProductOneSet M).expect (fun z => g (L z))| ≤
      (1 / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ)) := by
  have hsq : (𝔼 z : BitString (M + M), g (L z) ^ 2) ≤ 𝔼 z : BitString (M + M), g (L z) :=
    Finset.expect_le_expect fun z _ => by obtain ⟨h0, h1⟩ := hg (L z); nlinarith
  have hvar : (𝔼 z : BitString (M + M), g (L z) ^ 2) -
      (𝔼 z : BitString (M + M), g (L z)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((𝔼 z : BitString (M + M), g (L z)) - 1 / 2)]
  simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using
    abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_var_le hM L hRank g (by norm_num) hvar

/-! ### Bounded-weight linear combinations / PTFs of parity-fed oracle gates -/

private theorem linearOracle_ptf_weight_lower_bound_of_bias {M s ℓ : ℕ} (hM : 1 ≤ M)
    {α : ℝ} (hα : 0 < α) (c₀ τ : ℝ) (c : Fin s → ℝ) (f : Fin s → BitString (M + M) → ℝ)
    (hZero : ∀ z ∈ dotProductZeroSet M, τ ≤ c₀ + ∑ j, c j * f j z)
    (hOne : ∀ z ∈ dotProductOneSet M, c₀ + ∑ j, c j * f j z ≤ τ - 1)
    (hBias : ∀ j, |(dotProductZeroSet M).expect (f j) - (dotProductOneSet M).expect (f j)| ≤
      (α / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ))) :
    (3 / (4 * α)) * (2 : ℝ) ^ M ≤ (∑ j, |c j|) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
  have hexp_lin (S : Finset (BitString (M + M))) (hS : S.Nonempty) :
      S.expect (fun z => c₀ + ∑ j, c j * f j z) = c₀ + ∑ j, c j * S.expect (f j) := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS, Finset.expect_sum_comm]
    exact congrArg (c₀ + ·) (sum_congr rfl fun j _ => (Finset.mul_expect _ _ _).symm)
  have hE0 : τ ≤ c₀ + ∑ j, c j * (dotProductZeroSet M).expect (f j) := by
    rw [← hexp_lin _ (dotProductZeroSet_nonempty M)]
    exact (Finset.expect_const (dotProductZeroSet_nonempty M) τ).symm.trans_le
      (Finset.expect_le_expect hZero)
  have hE1 : c₀ + ∑ j, c j * (dotProductOneSet M).expect (f j) ≤ τ - 1 := by
    rw [← hexp_lin _ (dotProductOneSet_nonempty hM)]
    exact (Finset.expect_le_expect hOne).trans_eq
      (Finset.expect_const (dotProductOneSet_nonempty hM) _)
  set B := (α / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * (2 : ℝ) ^ ((ℓ : ℝ) / 2 - (M : ℝ))
  have hdiff : 1 ≤ ∑ j, c j * ((dotProductZeroSet M).expect (f j) -
      (dotProductOneSet M).expect (f j)) := by
    have : ∑ j, c j * ((dotProductZeroSet M).expect (f j) - (dotProductOneSet M).expect (f j)) =
        (c₀ + ∑ j, c j * (dotProductZeroSet M).expect (f j)) -
          (c₀ + ∑ j, c j * (dotProductOneSet M).expect (f j)) := by
      simp only [mul_sub, sum_sub_distrib]; ring
    linarith
  have hstep : 1 ≤ (∑ j, |c j|) * B := by
    calc (1 : ℝ) ≤ |∑ j, c j * ((dotProductZeroSet M).expect (f j) -
            (dotProductOneSet M).expect (f j))| := hdiff.trans (le_abs_self _)
      _ ≤ ∑ j, |c j| * B := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBias j) (abs_nonneg _)
      _ = (∑ j, |c j|) * B := (sum_mul _ _ _).symm
  have hfac : α / (1 - (2 : ℝ) ^ (-(2 * M : ℤ))) ≤ 4 * α / 3 := by
    rw [div_le_iff₀ (one_sub_two_zpow_pos hM)]; nlinarith [three_fourths_le_one_sub_two_zpow hM]
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h1 : 1 ≤ (∑ j, |c j|) * ((4 * α / 3) * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) / (2 : ℝ) ^ M)) :=
    hstep.trans (mul_le_mul_of_nonneg_left (by
      rw [show B = (α / (1 - (2 : ℝ) ^ (-(2 * M : ℤ)))) * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) / (2 : ℝ) ^ M)
        by simp only [B, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]]
      exact mul_le_mul_of_nonneg_right hfac (by positivity)) (sum_nonneg fun _ _ => abs_nonneg _))
  have hmul : (2 : ℝ) ^ M ≤ (∑ j, |c j|) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (4 * α / 3) := by
    simpa only [one_mul, show (∑ j, |c j|) * ((4 * α / 3) * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) / (2 : ℝ) ^ M))
        * (2 : ℝ) ^ M = (∑ j, |c j|) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (4 * α / 3) by
      field_simp [h2M.ne']] using mul_le_mul_of_nonneg_right h1 h2M.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)]; nlinarith

/-- **Exponential weight/fan-in lower bound for linear combinations of rank-`≤ ℓ` `𝔽₂`-linear
oracle gates on `IP_M` (`[-1, 1]`-valued gates)**:
`(3 / 8) * 2 ^ M ≤ (∑ j, |c j|) * 2 ^ ((ℓ : ℝ) / 2)`. -/
theorem linearOracle_ptf_weight_lower_bound {M s ℓ : ℕ} (hM : 1 ≤ M)
    (q : Fin s → ℕ) (L : ∀ j, BitString (M + M) →ₗ[Bool] BitString (q j))
    (hRank : ∀ j, linearMapRank (L j) ≤ ℓ)
    (g : ∀ j, BitString (q j) → ℝ) (hg : ∀ j y, |g j y| ≤ 1)
    (c₀ τ : ℝ) (c : Fin s → ℝ)
    (hZero : ∀ z ∈ dotProductZeroSet M, τ ≤ c₀ + ∑ j, c j * g j (L j z))
    (hOne : ∀ z ∈ dotProductOneSet M, c₀ + ∑ j, c j * g j (L j z) ≤ τ - 1) :
    (3 / 8 : ℝ) * (2 : ℝ) ^ M ≤ (∑ j, |c j|) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
  simpa only [show (3 : ℝ) / (4 * 2) = 3 / 8 by norm_num] using
    linearOracle_ptf_weight_lower_bound_of_bias (α := 2) hM (by norm_num)
      c₀ τ c (fun j z => g j (L j z)) hZero hOne
      (fun j => abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_abs_le_one
        hM (L j) (hRank j) (g j) (hg j))

/-- **Exponential weight/fan-in lower bound for `[0, 1]`-valued rank-`≤ ℓ` `𝔽₂`-linear oracle
gates on `IP_M`**: strengthens the leading constant from `3 / 8` to `3 / 4`. -/
theorem linearOracle_ptf_weight_lower_bound_of_mem_Icc {M s ℓ : ℕ} (hM : 1 ≤ M)
    (q : Fin s → ℕ) (L : ∀ j, BitString (M + M) →ₗ[Bool] BitString (q j))
    (hRank : ∀ j, linearMapRank (L j) ≤ ℓ)
    (g : ∀ j, BitString (q j) → ℝ) (hg : ∀ j y, 0 ≤ g j y ∧ g j y ≤ 1)
    (c₀ τ : ℝ) (c : Fin s → ℝ)
    (hZero : ∀ z ∈ dotProductZeroSet M, τ ≤ c₀ + ∑ j, c j * g j (L j z))
    (hOne : ∀ z ∈ dotProductOneSet M, c₀ + ∑ j, c j * g j (L j z) ≤ τ - 1) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ M ≤ (∑ j, |c j|) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
  simpa only [show (3 : ℝ) / (4 * 1) = 3 / 4 by norm_num] using
    linearOracle_ptf_weight_lower_bound_of_bias (α := 1) hM zero_lt_one
      c₀ τ c (fun j z => g j (L j z)) hZero hOne
      (fun j => abs_expect_dotProductZeroSet_sub_dotProductOneSet_le_of_mem_Icc
        hM (L j) (hRank j) (g j) (hg j))

end Cslib.BitString
