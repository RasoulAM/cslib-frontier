/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Code.ParityCheckMinors

/-!
# Generalized Reed–Solomon codes with an infinity coordinate

Roth's doubly extended parity-check matrix adds one column to the finite-locator GRS
matrix. Only its last row has a nonzero entry in that added column. The rows of this
matrix encode coefficients by evaluating a polynomial at the finite locators and
reading its highest allowed coefficient at infinity.

## Main definitions

* `Cslib.Code.grsParityCheckAtInfinity`: the parity-check matrix with one infinity column.
* `Cslib.Code.grsInfinityDualWeights`: weights for the dual check matrix at the same locators.

## Main results

* `Cslib.Code.grsParityCheckAtInfinity_transpose_mulVecLin_finite`: the finite
  coordinates are weighted Reed–Solomon evaluations.
* `Cslib.Code.grsParityCheckAtInfinity_transpose_mulVecLin_infinity`: the infinity
  coordinate is the weighted last coefficient.
* `Cslib.Code.finrank_parityCheckCode_grsParityCheckAtInfinity`: all check rows are independent
  when their number is at most the length.
* `Cslib.Code.minDist_parityCheckCode_grsParityCheckAtInfinity`: positive-dimensional codes
  attain the Singleton bound.
* `Cslib.Code.parityCheckCode_grsParityCheckAtInfinity_eq_bot`: at least as many checks
  as coordinates force the code to be zero.
* `Cslib.Code.orthogonal_grsParityCheckAtInfinity`: the dual has the same form at the same
  locators with explicit weights.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.2][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F]

/-- The doubly extended GRS parity-check matrix [Roth2006], Problem 5.2. Coordinates
`some i` have finite locators `α i` and coordinate `none` has locator infinity. The
infinity column has its multiplier in the last row and zeros elsewhere. -/
def grsParityCheckAtInfinity (α : ι → F) (v : Option ι → F) (r : ℕ) :
    Matrix (Fin r) (Option ι) F :=
  Matrix.of fun j i => match i with
    | some i => grsParityCheck α (fun i => v (some i)) r j i
    | none => if (j : ℕ) + 1 = r then v none else 0

@[simp]
theorem grsParityCheckAtInfinity_apply_finite (α : ι → F) (v : Option ι → F)
    {r : ℕ} (j : Fin r) (i : ι) :
    grsParityCheckAtInfinity α v r j (some i) = v (some i) * α i ^ (j : ℕ) := by
  simp only [grsParityCheckAtInfinity, grsParityCheck, Matrix.of_apply]

@[simp]
theorem grsParityCheckAtInfinity_apply_infinity (α : ι → F) (v : Option ι → F)
    {r : ℕ} (j : Fin r) :
    grsParityCheckAtInfinity α v r j none = if (j : ℕ) + 1 = r then v none else 0 := by
  simp only [grsParityCheckAtInfinity, Matrix.of_apply]

/-- Multiplication by the transpose at a finite locator evaluates the coefficient vector,
with the corresponding column multiplier. -/
theorem grsParityCheckAtInfinity_transpose_mulVecLin_finite (α : ι → F) (v : Option ι → F)
    {r : ℕ} (a : Fin r → F) (i : ι) :
    ((grsParityCheckAtInfinity α v r).transpose.mulVecLin a) (some i) =
      v (some i) * reedSolomonEncode α r a i := by
  rw [reedSolomonEncode_eval_eq_sum, mul_sum]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    grsParityCheckAtInfinity_apply_finite]
  exact sum_congr rfl fun j _ => by ring

/-- Multiplication by the transpose at infinity reads the last coefficient of the polynomial,
with the infinity multiplier. -/
theorem grsParityCheckAtInfinity_transpose_mulVecLin_infinity (α : ι → F) (v : Option ι → F)
    {r : ℕ} (a : Fin (r + 1) → F) :
    ((grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a) none =
      v none * a (Fin.last r) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    grsParityCheckAtInfinity_apply_infinity, Fin.sum_univ_castSucc, Fin.val_last, ite_true,
    Nat.add_right_cancel_iff]
  have h (j : Fin r) : (j.castSucc : ℕ) ≠ r := j.isLt.ne
  simp only [h, ite_false, zero_mul, sum_const_zero, zero_add]

/-- At most one more check than the number of finite locators gives independent
parity-check rows. The infinity coordinate supplies the leading coefficient at full size. -/
theorem injective_grsParityCheckAtInfinity_transpose_mulVecLin {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hr : r ≤ N + 1) :
    Function.Injective (grsParityCheckAtInfinity α v r).transpose.mulVecLin := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  let p : degreeLT F r := (degreeLTEquiv F r).symm a
  have hp : (p : F[X]).degree < r := mem_degreeLT.mp p.property
  have hEval (i : Fin N) : (p : F[X]).eval (α i) = 0 := by
    have h := congrFun ha (some i)
    rw [grsParityCheckAtInfinity_transpose_mulVecLin_finite, reedSolomonEncode_apply,
      Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (hv _)
  have hpN : (p : F[X]).degree < N := by
    by_cases h : r ≤ N
    · exact hp.trans_le (by exact_mod_cast h)
    · obtain rfl : r = N + 1 := by omega
      have hLast := congrFun ha none
      rw [grsParityCheckAtInfinity_transpose_mulVecLin_infinity, Pi.zero_apply] at hLast
      have hCoeff : (p : F[X]).coeff N = 0 := by
        have he := congrFun ((degreeLTEquiv F (N + 1)).apply_symm_apply a) (Fin.last N)
        change (p : F[X]).coeff N = a (Fin.last N) at he
        exact he.trans ((mul_eq_zero.mp hLast).resolve_left (hv _))
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact hCoeff
      · exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hj))
  have hZero : (p : F[X]) = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ hα.injOn
    · simpa only [card_univ, Fintype.card_fin] using hpN
    · exact fun i _ => hEval i
  calc
    a = degreeLTEquiv F r p := ((degreeLTEquiv F r).apply_symm_apply a).symm
    _ = 0 := by rw [show p = 0 from Subtype.ext hZero, map_zero]

/-- The doubly extended code has dimension equal to its length minus the number of
check rows, including the full-rank case with zero-dimensional code. -/
theorem finrank_parityCheckCode_grsParityCheckAtInfinity {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hr : r ≤ N + 1) :
    Module.finrank F (parityCheckCode (grsParityCheckAtInfinity α v r)) = N + 1 - r := by
  let H := grsParityCheckAtInfinity α v r
  have hRank : H.rank = r := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj
        (injective_grsParityCheckAtInfinity_transpose_mulVecLin hα hv hr), Module.finrank_fin_fun]
  have hDim := finrank_parityCheckCode_add_rank H
  rw [hRank, Fintype.card_option, Fintype.card_fin] at hDim
  change Module.finrank F (parityCheckCode H) = _
  omega

/-- Multipliers of the dual doubly extended GRS check matrix. Finite entries are
barycentric weights divided by the original weights. The infinity entry is the negative
reciprocal of the original infinity weight. -/
def grsInfinityDualWeights {N : ℕ} (α : Fin N → F) (v : Option (Fin N) → F) :
    Option (Fin N) → F :=
  fun i => match i with
    | some i => Lagrange.nodalWeight univ α i / v (some i)
    | none => -(v none)⁻¹

@[simp]
theorem grsInfinityDualWeights_apply_finite {N : ℕ} (α : Fin N → F)
    (v : Option (Fin N) → F) (i : Fin N) :
    grsInfinityDualWeights α v (some i) = Lagrange.nodalWeight univ α i / v (some i) := by
  simp only [grsInfinityDualWeights]

@[simp]
theorem grsInfinityDualWeights_apply_infinity {N : ℕ} (α : Fin N → F)
    (v : Option (Fin N) → F) : grsInfinityDualWeights α v none = -(v none)⁻¹ := by
  simp only [grsInfinityDualWeights]

/-- Distinct finite locators and nonzero original weights give nonzero dual weights. -/
theorem grsInfinityDualWeights_ne_zero {N : ℕ} {α : Fin N → F}
    {v : Option (Fin N) → F} (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) :
    ∀ i, grsInfinityDualWeights α v i ≠ 0 := by
  intro i
  cases i with
  | none => exact neg_ne_zero.mpr (inv_ne_zero (hv none))
  | some i => exact div_ne_zero (Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)) (hv _)

-- Interpolation converts the finite check sum to the coefficient selected at infinity.
private theorem transpose_mem_grsParityCheckAtInfinity_dual {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (a : Fin (r + 1) → F) :
    (grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a ∈
      parityCheckCode (grsParityCheckAtInfinity α (grsInfinityDualWeights α v) (N - r)) := by
  rw [mem_parityCheckCode_iff_forall_dotProduct]
  intro j
  let p : degreeLT F (r + 1) := (degreeLTEquiv F (r + 1)).symm a
  let z := (grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a
  have hj : (j : ℕ) < N - r := j.isLt
  have hp : (p : F[X]).degree < r + 1 := mem_degreeLT.mp p.property
  have hP : ((p : F[X]) * X ^ (j : ℕ)).degree < (N : WithBot ℕ) := by
    rw [degree_mul_X_pow]
    apply (WithBot.add_lt_add_right WithBot.coe_ne_bot hp).trans_le
    change (↑(r + 1 + (j : ℕ)) : WithBot ℕ) ≤ (↑N : WithBot ℕ)
    exact WithBot.coe_le_coe.mpr (show r + 1 + (j : ℕ) ≤ N by omega)
  have hCoeff := Lagrange.coeff_eq_sum (s := univ) hα.injOn
    (show ((p : F[X]) * X ^ (j : ℕ)).degree < (↑(univ : Finset (Fin N)).card : WithBot ℕ) by
      simpa only [card_univ, Fintype.card_fin] using hP)
  rw [card_univ, Fintype.card_fin] at hCoeff
  have hFinite :
      (∑ i : Fin N, grsParityCheckAtInfinity α (grsInfinityDualWeights α v) (N - r) j (some i) *
        z (some i)) = ((p : F[X]) * X ^ (j : ℕ)).coeff (N - 1) := by
    rw [hCoeff]
    refine sum_congr rfl fun i _ => ?_
    rw [grsParityCheckAtInfinity_apply_finite, show z (some i) = _ from
      grsParityCheckAtInfinity_transpose_mulVecLin_finite α v a i, reedSolomonEncode_apply]
    change (Lagrange.nodalWeight univ α i / v (some i) * α i ^ (j : ℕ)) *
      (v (some i) * (p : F[X]).eval (α i)) = _
    calc
      _ = (Lagrange.nodalWeight univ α i / v (some i) * v (some i)) *
          ((p : F[X]).eval (α i) * α i ^ (j : ℕ)) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ (hv _), Lagrange.nodalWeight, prod_inv_distrib, eval_mul, eval_pow,
          eval_X, div_eq_mul_inv, mul_comm]
  change _ ⬝ᵥ z = 0
  rw [dotProduct, Fintype.sum_option, hFinite, grsParityCheckAtInfinity_apply_infinity,
    show z none = _ from grsParityCheckAtInfinity_transpose_mulVecLin_infinity α v a]
  have hjN : (j : ℕ) ≤ N - 1 := by omega
  by_cases hLast : (j : ℕ) + 1 = N - r
  · rw [ite_eq_left hLast, coeff_mul_X_pow', ite_eq_left hjN, show N - 1 - (j : ℕ) = r by omega]
    have he := congrFun ((degreeLTEquiv F (r + 1)).apply_symm_apply a) (Fin.last r)
    change (p : F[X]).coeff r = a (Fin.last r) at he
    rw [he]
    change (-(v none)⁻¹) * (v none * a (Fin.last r)) + a (Fin.last r) = 0
    rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ (hv none), one_mul, neg_add_cancel]
  · rw [ite_eq_right hLast, zero_mul, zero_add, coeff_mul_X_pow', ite_eq_left hjN]
    apply coeff_eq_zero_of_degree_lt
    exact hp.trans_le (by exact_mod_cast (show r + 1 ≤ N - 1 - (j : ℕ) by omega))

/-- The dual of the doubly extended GRS code uses the same locators [Roth2006],
Problem 5.2(2). At finite locators its multipliers are barycentric weights divided by
the original multipliers. At infinity the new multiplier is the negative reciprocal. -/
theorem orthogonal_grsParityCheckAtInfinity {N r : ℕ} {α : Fin N → F}
    {v : Option (Fin N) → F} (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hr : r ≤ N + 1) :
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheckAtInfinity α v r)) =
      parityCheckCode (grsParityCheckAtInfinity α (grsInfinityDualWeights α v) (N + 1 - r)) := by
  rw [orthogonal_parityCheckCode]
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨a, rfl⟩
    cases r with
    | zero =>
      rw [Subsingleton.elim a 0, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [show N + 1 - (r + 1) = N - r by omega]
      exact transpose_mem_grsParityCheckAtInfinity_dual hα hv a
  · rw [finrank_parityCheckCode_grsParityCheckAtInfinity hα (grsInfinityDualWeights_ne_zero hα hv)
      (Nat.sub_le _ _),
      LinearMap.finrank_range_of_inj
        (injective_grsParityCheckAtInfinity_transpose_mulVecLin hα hv hr), Module.finrank_fin_fun]
    omega

-- A word vanishing at infinity loses its top coefficient, so it has one fewer
-- possible finite zero. Otherwise infinity itself contributes to the weight.
private theorem le_hammingNorm_grsParityCheckAtInfinity_transpose {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) [DecidableEq F] (a : Fin (r + 1) → F)
    (ha : (grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a ≠ 0) :
    N - r + 1 ≤ hammingNorm ((grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a) := by
  let p : degreeLT F (r + 1) := (degreeLTEquiv F (r + 1)).symm a
  let z := (grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a
  have hp : (p : F[X]).degree < r + 1 := mem_degreeLT.mp p.property
  have hp0 : (p : F[X]) ≠ 0 := by
    intro h
    have hpa : a = 0 := by
      calc
        a = degreeLTEquiv F (r + 1) p := ((degreeLTEquiv F (r + 1)).apply_symm_apply a).symm
        _ = 0 := by rw [show p = 0 from Subtype.ext h, map_zero]
    exact ha (hpa ▸ map_zero _)
  have hFinite : #{i : Fin N | (p : F[X]).eval (α i) = 0} +
      hammingNorm (fun i => (p : F[X]).eval (α i)) = N := by
    simpa only [Pi.zero_apply, hammingDist_zero_right, Fintype.card_fin] using
      card_filter_eq_add_hammingDist (fun i => (p : F[X]).eval (α i)) 0
  have hRoots := card_filter_eval_eq_zero_le hα hp0
  have hWeight : hammingNorm z = (if z none ≠ 0 then 1 else 0) +
      hammingNorm (fun i => (p : F[X]).eval (α i)) := by
    simp only [hammingNorm, Finset.card_filter, Fintype.sum_option]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show z (some i) = _ from grsParityCheckAtInfinity_transpose_mulVecLin_finite α v a i,
      reedSolomonEncode_apply]
    simp only [mul_ne_zero_iff, and_iff_right (hv (some i)), p]
  change N - r + 1 ≤ hammingNorm z
  rw [hWeight]
  by_cases hInfinity : z none = 0
  · have hLast : a (Fin.last r) = 0 := by
      change ((grsParityCheckAtInfinity α v (r + 1)).transpose.mulVecLin a) none = 0
        at hInfinity
      rw [grsParityCheckAtInfinity_transpose_mulVecLin_infinity] at hInfinity
      exact (mul_eq_zero.mp hInfinity).resolve_left (hv _)
    have hCoeff : (p : F[X]).coeff r = 0 := by
      have he := congrFun ((degreeLTEquiv F (r + 1)).apply_symm_apply a) (Fin.last r)
      exact he.trans hLast
    have hDeg : (p : F[X]).degree < r := by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact hCoeff
      · exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hj))
    have hNat := (natDegree_lt_iff_degree_lt hp0).2 hDeg
    have hWeightPos := hammingNorm_pos_iff.mpr ha
    rw [hWeight, ite_eq_right (not_not_intro hInfinity)] at hWeightPos
    rw [ite_eq_right (not_not_intro hInfinity)]
    omega
  · rw [ite_eq_left hInfinity]
    have hNat : (p : F[X]).natDegree < r + 1 := (natDegree_lt_iff_degree_lt hp0).2 hp
    omega

/-- At least as many checks as coordinates force the doubly extended code to be zero.
The first `N` equations force the finite coordinates to vanish. The last check then
forces the infinity coordinate to vanish. -/
theorem parityCheckCode_grsParityCheckAtInfinity_eq_bot {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hr : N + 1 ≤ r) :
    parityCheckCode (grsParityCheckAtInfinity α v r) = ⊥ := by
  refine eq_bot_iff.mpr fun c hc => ?_
  have hChecks := mem_parityCheckCode_iff_forall_dotProduct.mp hc
  have hFinite : (fun i => c (some i)) ∈
      parityCheckCode (grsParityCheck α (fun i => v (some i)) N) := by
    rw [mem_parityCheckCode_iff_forall_dotProduct]
    intro i
    let j : Fin r := Fin.castLE (by omega : N ≤ r) i
    have hNotLast : (i : ℕ) + 1 ≠ r := by
      have hi := i.isLt
      omega
    have h := hChecks j
    simpa only [dotProduct, Fintype.sum_option, grsParityCheckAtInfinity_apply_finite,
      grsParityCheckAtInfinity_apply_infinity, ite_eq_right hNotLast, zero_mul, zero_add,
      grsParityCheck, Matrix.of_apply, j, Fin.val_castLE] using h
  rw [parityCheckCode_grsParityCheck_eq_bot hα (fun i => hv (some i)) le_rfl] at hFinite
  have hZero (i : Fin N) : c (some i) = 0 := congrFun ((Submodule.mem_bot F).mp hFinite) i
  let j : Fin r := ⟨r - 1, by omega⟩
  have hLast : (j : ℕ) + 1 = r := by
    change r - 1 + 1 = r
    omega
  have h := hChecks j
  simp only [dotProduct, Fintype.sum_option, grsParityCheckAtInfinity_apply_finite,
    grsParityCheckAtInfinity_apply_infinity, ite_eq_left hLast, hZero, mul_zero, sum_const_zero,
    add_zero] at h
  refine (Submodule.mem_bot F).mpr (funext fun i => ?_)
  cases i with
  | none => exact (mul_eq_zero.mp h).resolve_left (hv none)
  | some i => exact hZero i

/-- Every nonzero doubly extended GRS codeword has weight greater than the number
of parity checks [Roth2006], Problem 5.2(1). The zero code is included. -/
theorem le_minDist_parityCheckCode_grsParityCheckAtInfinity {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} [DecidableEq F] (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) :
    ((r + 1 : ℕ) : ℕ∞) ≤ minDist
      (parityCheckCode (grsParityCheckAtInfinity α v r) : Set (Option (Fin N) → F)) := by
  by_cases hr : r ≤ N + 1
  · have hDual := congrArg Cslib.BitString.orthogonal
      (orthogonal_grsParityCheckAtInfinity hα hv hr)
    change _ = Cslib.BitString.orthogonal
      (parityCheckCode
      (grsParityCheckAtInfinity α (grsInfinityDualWeights α v) (N + 1 - r))) at hDual
    rw [Cslib.BitString.orthogonal_orthogonal, orthogonal_parityCheckCode] at hDual
    rw [hDual]
    refine (le_minDist_iff_hammingNorm _).2 ?_
    generalize hK : N + 1 - r = k
    rintro _ ⟨a, rfl⟩ ha
    cases k with
    | zero => exact (ha (Subsingleton.elim a 0 ▸ map_zero _)).elim
    | succ k =>
      exact Nat.cast_le.mpr ((show r + 1 ≤ N - k + 1 by omega).trans
        (le_hammingNorm_grsParityCheckAtInfinity_transpose hα
          (grsInfinityDualWeights_ne_zero hα hv) a ha))
  · rw [parityCheckCode_grsParityCheckAtInfinity_eq_bot hα hv (by omega)]
    exact (le_minDist_iff_hammingNorm _).2 fun _ hc hc0 => (hc0 ((Submodule.mem_bot F).mp hc)).elim

/-- A positive-dimensional doubly extended GRS code attains the Singleton bound,
with minimum distance one greater than the number of check rows [Roth2006],
Problem 5.2(1). -/
theorem minDist_parityCheckCode_grsParityCheckAtInfinity {N r : ℕ}
    {α : Fin N → F} {v : Option (Fin N) → F} [DecidableEq F] (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hr : r ≤ N) :
    minDist (parityCheckCode (grsParityCheckAtInfinity α v r) : Set (Option (Fin N) → F)) =
      (r + 1 : ℕ) := by
  exact (finrank_minDist_parityCheckCode_of_le _
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    (le_minDist_parityCheckCode_grsParityCheckAtInfinity hα hv)).2

-- The GF(3) example has a zero locator and an infinity multiplier different from one.
private example :
    let α : Fin 2 → ZMod 3 := ![0, 1]
    let v : Option (Fin 2) → ZMod 3 := fun i => i.elim 2 (fun _ => 1)
    Module.finrank (ZMod 3) (parityCheckCode (grsParityCheckAtInfinity α v 1)) = 2 ∧
      minDist (parityCheckCode (grsParityCheckAtInfinity α v 1) :
        Set (Option (Fin 2) → ZMod 3)) = 2 ∧
      ((grsParityCheckAtInfinity α v 2).transpose.mulVecLin ![1, 2]) none = 1 := by
  intro α v
  have hα : Function.Injective α := by decide
  have hv : ∀ i, v i ≠ 0 := by decide
  refine ⟨finrank_parityCheckCode_grsParityCheckAtInfinity hα hv (by decide),
    minDist_parityCheckCode_grsParityCheckAtInfinity hα hv (by decide), ?_⟩
  rw [grsParityCheckAtInfinity_transpose_mulVecLin_infinity]
  decide

end Cslib.Code
