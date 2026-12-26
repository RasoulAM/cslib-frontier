/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/Rank.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TwoErrorMinor
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalities

/-!
# Rank of an identity block under a norm error and a divisible error

Suppose an identity matrix with `r` rows is written as `Z + G + E`. Here `Z` has entries in
`2 ^ (-b) ℤ`, `G` has entries in `2 ^ q ℤ`, and `E` is a real error with squared Frobenius norm at
most `ε ^ 2 r`, for some `0 ≤ ε < 1`. Then the rank `R` of `Z` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. This is the bound of
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1] on the identity block chosen in its proof.

The proof follows the paper.
* The rank `s` of `1 - E` is at least `r - ‖E‖_F ^ 2`. Indeed `E` fixes the kernel of `1 - E`, and
  by Bessel's inequality the squared norms of `E` applied to an orthonormal basis of that kernel sum
  to at most `‖E‖_F ^ 2`.
* Some `s × s` minor `D` of `1 - E = Z + G` is nonzero. By the two-error minor bound,
  `|D| ≥ 2 ^ (q (s - R) - b R)`.
* By Hadamard's inequality and the inequality of arithmetic and geometric means,
  `|D| ≤ (‖A‖_F / √s) ^ s` for the submatrix `A`. The triangle inequality bounds `‖A‖_F` by
  `√s + ‖E‖_F`.

## Main results

* `Cslib.ForMathlib.Matrix.card_sub_sum_sq_le_rank_one_sub`: `r - ‖E‖_F ^ 2 ≤ rank (1 - E)` for
  a real square matrix `E` with `r` rows.
* `Cslib.ForMathlib.Matrix.det_sq_le_sum_sq_div_pow`: `det A ^ 2 ≤ (‖A‖_F ^ 2 / s) ^ s` for a real
  `s × s` matrix `A`.
* `Cslib.ForMathlib.Matrix.rank_bound_of_two_errors`: the rank bound above.

## References

* [OpenAI2026ArithmeticTensorGeometry], Theorem 2.1 and its proof.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `E` with `r` rows satisfies `r - ‖E‖_F ^ 2 ≤ rank (1 - E)`: `E` is the
identity on the kernel of `1 - E`, and the squared norms of `E` applied to an orthonormal basis of
that kernel sum to at most `‖E‖_F ^ 2`. -/
theorem card_sub_sum_sq_le_rank_one_sub (E : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) - ∑ i, ∑ j, E i j ^ 2 ≤ (1 - E).rank := by
  let L := toEuclideanLin (1 - E)
  let K := LinearMap.ker L
  have hrank : (1 - E).rank = Module.finrank ℝ (LinearMap.range L) :=
    rank_eq_finrank_range_toLin (1 - E) (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis
  have hnull : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ K = Fintype.card ι := by
    rw [LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace]
  let bK := stdOrthonormalBasis ℝ K
  let u : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ ι := fun k => (bK k : EuclideanSpace ℝ ι)
  have hu : Orthonormal ℝ u := bK.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hEu : ∀ k i, ∑ l, E i l * u k l = u k i := by
    intro k i
    have h0 : L (u k) = 0 := (bK k).property
    have := congrArg (fun v : EuclideanSpace ℝ ι => v i) h0
    simp only [L, toLpLin_apply, sub_mulVec, one_mulVec, PiLp.toLp_apply, Pi.sub_apply,
      PiLp.zero_apply, sub_eq_zero] at this
    exact this.symm
  let row : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 (E i)
  have hsum : (Module.finrank ℝ K : ℝ) ≤ ∑ i, ∑ j, E i j ^ 2 := by
    calc (Module.finrank ℝ K : ℝ) = ∑ k, ‖u k‖ ^ 2 := by simp [hu.1]
    _ = ∑ k, ∑ i, ‖inner ℝ (u k) (row i)‖ ^ 2 := by
        refine sum_congr rfl fun k _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun i _ => ?_
        rw [← hEu k i]
        simp [row, PiLp.inner_apply]
    _ = ∑ i, ∑ k, ‖inner ℝ (u k) (row i)‖ ^ 2 := sum_comm
    _ ≤ ∑ i, ‖row i‖ ^ 2 := sum_le_sum fun i _ =>
        Orthonormal.sum_inner_products_le (s := univ) (row i) hu
    _ = ∑ i, ∑ j, E i j ^ 2 := by simp [row, EuclideanSpace.norm_sq_eq]
  have : ((1 - E).rank : ℝ) + Module.finrank ℝ K = Fintype.card ι := by
    rw [hrank]
    exact_mod_cast hnull
  linarith

/-- Hadamard's inequality combined with the inequality of arithmetic and geometric means: a real
`s × s` matrix satisfies `det A ^ 2 ≤ (‖A‖_F ^ 2 / s) ^ s`. -/
theorem det_sq_le_sum_sq_div_pow {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    A.det ^ 2 ≤ ((∑ i, ∑ j, A i j ^ 2) / s) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have had := hadamard_det_sq_le A
  simp only [Real.norm_eq_abs, sq_abs] at had
  refine had.trans ?_
  set z : Fin s → ℝ := fun i => ∑ j, A i j ^ 2
  have hz : ∀ i ∈ univ, 0 ≤ z i := fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have amgm := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp [hs]) hz
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at amgm
  have hP : 0 ≤ ∏ i, z i := prod_nonneg hz
  calc ∏ i, z i = ((∏ i, z i) ^ (s : ℝ)⁻¹) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP, inv_mul_cancel₀ (by positivity),
          Real.rpow_one]
    _ ≤ ((∑ i, z i) / s) ^ s := pow_le_pow_left₀ (by positivity) amgm s

open scoped Matrix.Norms.Frobenius in
/-- A square submatrix of `1 - E`, with injective row and column choices and `s > 0` rows, has
determinant of absolute value at most `(1 + √(‖E‖_F ^ 2 / s)) ^ s`. -/
private theorem abs_det_submatrix_one_sub_le (E : Matrix ι ι ℝ) {s : ℕ} (hs : 0 < s)
    {rr cc : Fin s → ι} (hrr : Function.Injective rr) (hcc : Function.Injective cc) :
    |((1 - E).submatrix rr cc).det| ≤ (1 + √((∑ i, ∑ j, E i j ^ 2) / s)) ^ s := by
  set F := ∑ i, ∑ j, E i j ^ 2
  have hδ : ∑ i, ∑ j, (1 : Matrix ι ι ℝ) (rr i) (cc j) ^ 2 ≤ s := by
    calc ∑ i, ∑ j, (1 : Matrix ι ι ℝ) (rr i) (cc j) ^ 2 ≤ ∑ _i : Fin s, (1 : ℝ) :=
          sum_le_sum fun i _ => by
            simp only [Matrix.one_apply, ite_pow, one_pow, zero_pow two_ne_zero, sum_boole]
            exact_mod_cast card_le_one.2 fun a ha b hb => hcc (by
              simp only [mem_filter] at ha hb
              rw [← ha.2, ← hb.2])
      _ = s := by simp
  have he : ∑ i, ∑ j, E (rr i) (cc j) ^ 2 ≤ F := by
    simp only [F, ← Fintype.sum_prod_type']
    exact sum_le_sum_of_injOn (fun p => (rr p.1, cc p.2))
      (fun x _ y _ h => Prod.ext (hrr (Prod.ext_iff.1 h).1) (hcc (Prod.ext_iff.1 h).2))
      (subset_univ _) (fun _ _ => le_rfl) fun _ _ _ => sq_nonneg _
  have hfro : ∑ i, ∑ j, ((1 - E).submatrix rr cc) i j ^ 2 ≤ (√s + √F) ^ 2 := by
    have hn (A : Matrix (Fin s) (Fin s) ℝ) : ‖A‖ = √(∑ i, ∑ j, A i j ^ 2) := by
      simp only [frobenius_norm_def, Real.norm_eq_abs, sq_abs, Real.rpow_two, Real.sqrt_eq_rpow]
    have htri := norm_sub_le ((1 : Matrix ι ι ℝ).submatrix rr cc) (E.submatrix rr cc)
    rw [hn, hn, hn] at htri
    rw [← Real.sqrt_le_left (by positivity)]
    exact htri.trans (add_le_add (Real.sqrt_le_sqrt hδ) (Real.sqrt_le_sqrt he))
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hc : (√s + √F) ^ 2 / s = (1 + √(F / s)) ^ 2 := by
    rw [Real.sqrt_div' _ hs'.le]
    field_simp
    rw [Real.sq_sqrt hs'.le]
  have hD := (det_sq_le_sum_sq_div_pow ((1 - E).submatrix rr cc)).trans
    (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      hs'.le) (div_le_div_of_nonneg_right hfro hs'.le) s)
  rw [hc, ← pow_mul, mul_comm, pow_mul] at hD
  have hcpos : 0 ≤ (1 + √(F / s)) ^ s := by positivity
  have h := Real.abs_le_sqrt hD
  rwa [Real.sqrt_sq hcpos] at h

/-- If `F ≤ ε ^ 2 r` and `(1 - ε ^ 2) r ≤ s`, then
`log₂ (1 + √(F / s)) ≤ log₂ (1 + ε / √(1 - ε ^ 2))`. -/
private theorem logb_one_add_sqrt_le {F ε r s : ℝ} (hε0 : 0 ≤ ε) (hε2 : 0 < 1 - ε ^ 2)
    (hs' : 0 < s) (hF : F ≤ r * ε ^ 2) (hs : (1 - ε ^ 2) * r ≤ s) :
    Real.logb 2 (1 + √(F / s)) ≤ Real.logb 2 (1 + ε / √(1 - ε ^ 2)) := by
  have hsq : √(F / s) ≤ ε / √(1 - ε ^ 2) := by
    rw [show ε / √(1 - ε ^ 2) = √(ε ^ 2 / (1 - ε ^ 2)) by
      rw [Real.sqrt_div' _ hε2.le, Real.sqrt_sq hε0]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hs' hε2]
    nlinarith
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)

/-- The identity-block case of **rank under a norm error and a divisible error**
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1], with the conclusion multiplied by `q + b`.
If `Z` and `G` are integer matrices and the
identity matrix with `r` rows equals `2 ^ (-b) • Z + 2 ^ q • G + E` with `‖E‖_F ^ 2 ≤ ε ^ 2 r` for
some `0 ≤ ε < 1`, then every `R ≥ rank Z` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. -/
theorem rank_bound_of_two_errors {Z G : Matrix ι ι ℤ} {E : Matrix ι ι ℝ} {b q R : ℕ} {ε : ℝ}
    (hY : ((2 : ℝ) ^ b)⁻¹ • Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) +
      E = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hE : ∑ i, ∑ j, E i j ^ 2 ≤ ε ^ 2 * Fintype.card ι)
    (hR : (Z.map (Int.cast : ℤ → ℝ)).rank ≤ R) :
    (1 - ε ^ 2) * Fintype.card ι * (q - Real.logb 2 (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) * R := by
  set r : ℝ := (Fintype.card ι : ℝ)
  set F := ∑ i, ∑ j, E i j ^ 2
  set L := Real.logb 2 (1 + ε / √(1 - ε ^ 2))
  set s := (1 - E).rank
  have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hs : (1 - ε ^ 2) * r ≤ s := by
    have := card_sub_sum_sq_le_rank_one_sub E
    linarith
  have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two
    (le_add_of_nonneg_right (div_nonneg hε0 (Real.sqrt_nonneg _)))
  have hB : ((2 : ℝ) ^ b)⁻¹ • Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) =
      1 - E := by
    rw [← hY]
    abel
  by_cases hRs : s ≤ R
  · have hsR : (s : ℝ) ≤ R := by exact_mod_cast hRs
    have : (1 - ε ^ 2) * r * (q - L) ≤ (1 - ε ^ 2) * r * q :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) R]
  push Not at hRs
  have hspos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hRs
  obtain ⟨rr, cc, hrr, hcc, hD⟩ := _root_.Matrix.exists_submatrix_det_ne_zero (1 - E)
  have hsub : (1 - E).submatrix rr cc = ((2 : ℝ) ^ b)⁻¹ • (Z.submatrix rr cc).map Int.cast +
      (2 : ℝ) ^ q • (G.submatrix rr cc).map Int.cast := by
    -- generalize the size: `rr` and `cc` have type `Fin (1 - E).rank → ι`, which blocks
    -- rewriting `1 - E` directly
    have key : ∀ {n : ℕ} (rr cc : Fin n → ι), (1 - E).submatrix rr cc =
        ((2 : ℝ) ^ b)⁻¹ • (Z.submatrix rr cc).map Int.cast +
          (2 : ℝ) ^ q • (G.submatrix rr cc).map Int.cast := by
      intro n rr cc
      rw [← hB]
      rfl
    exact key rr cc
  have hRsub : ((Z.submatrix rr cc).map (Int.cast : ℤ → ℝ)).rank ≤ R :=
    (rank_submatrix_le_of_finite_width (Z.map (Int.cast : ℤ → ℝ)) rr cc).trans hR
  have hlow := zpow_le_abs_det_two_error (K := ℝ) (Z.submatrix rr cc) (G.submatrix rr cc) b q hRsub
    (hsub ▸ hD)
  rw [← hsub, Fintype.card_fin] at hlow
  have hup := abs_det_submatrix_one_sub_le E hspos hrr hcc
  set c := 1 + √(F / s)
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  -- compare base-two logarithms
  have hlog : ((q : ℤ) * (s - R : ℕ) - b * R : ℤ) ≤ s * Real.logb 2 c := by
    have h := Real.logb_le_logb_of_le one_lt_two (zpow_pos two_pos _) (hlow.trans hup)
    rwa [← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num), Real.logb_pow] at h
  have hsR : ((s - R : ℕ) : ℝ) = s - R := by
    rw [Nat.cast_sub hRs.le]
  push_cast at hlog
  rw [hsR] at hlog
  have hcL : Real.logb 2 c ≤ L :=
    logb_one_add_sqrt_le hε0 hε2 (by exact_mod_cast hspos) (hE.trans_eq (mul_comm _ _)) hs
  by_cases hqL : 0 ≤ (q : ℝ) - L
  · calc (1 - ε ^ 2) * r * (q - L) ≤ s * (q - L) := mul_le_mul_of_nonneg_right hs hqL
      _ ≤ s * (q - Real.logb 2 c) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (q + b) * R := by nlinarith
  · push Not at hqL
    have : (1 - ε ^ 2) * r * (q - L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hqL.le
    have : (0 : ℝ) ≤ (q + b) * R := by positivity
    linarith

/-- `rank_bound_of_two_errors` is tight: with no error (`ε = 0`), no denominators (`b = 0`) and
`q = 1`, writing the identity with two rows as `Z + 2 • G` forces `rank Z ≥ 2`, and `Z = 1`,
`G = 0` attains it. -/
private example {Z G : Matrix (Fin 2) (Fin 2) ℤ} {R : ℕ}
    (hY : Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) • G.map (Int.cast : ℤ → ℝ) = 1)
    (hR : (Z.map (Int.cast : ℤ → ℝ)).rank ≤ R) : 2 ≤ R := by
  have h := rank_bound_of_two_errors (E := 0) (b := 0) (q := 1) (ε := 0)
    (by simpa using hY) le_rfl one_pos (by simp) hR
  norm_num at h
  exact_mod_cast h

/-- The hypotheses of the previous example are met by `Z = 1`, `G = 0` and `R = 2`. -/
private example : ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) +
    (2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) = 1 ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).rank ≤ 2 := by
  constructor
  · simp
  · simp [_root_.Matrix.rank_one]

end Cslib.ForMathlib.Matrix
