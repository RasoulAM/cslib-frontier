/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Dual
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enflo's `√n` distortion lower bound for embedding the discrete cube into `ℓ₂`

This file formalizes Enflo's theorem that the minimum bi-Lipschitz distortion for embedding the
`n`-dimensional discrete hypercube `(ι → Bool)` (equipped with Hamming distance `Δ(x, y)`) into
Euclidean space `ℝᵐ` is `√n` [O'Donnell, Exercise 2.53][ODonnell2014]:

* **Part (a)** (`BitString.expect_oddPart_sq_le_totalInfluence`,
  `BitString.expect_sub_comp_not_sq_le_sum_expect_sub_update_sq`): for every real function
  `f : (ι → Bool) → ℝ`, `‖f^odd‖₂² ≤ I[f]`, and hence
  `𝔼_x[(f(x) - f(-x))²] ≤ ∑_i 𝔼_x[(f(x) - f(x^{⊕i}))²]`.
* **Part (b)** (`BitString.sqrt_card_le_of_cube_l2_embedding`): summing part (a) over coordinates
  of any non-contracting map `F : (ι → Bool) → (κ → ℝ)` with expansion at most `D` on a nonempty
  cube yields `√|ι| ≤ D`.
* **Part (c)** (`BitString.exists_cube_l2_embedding_sqrt_card`): there exists an embedding into
  `Fin |ι| → ℝ` (witnessed by the rescaled coordinate map `x ↦ (√n · bitVal (x i))_{i ∈ [n]}`)
  with no contraction and expansion at most `√n`.

## Main results

* `Cslib.BitString.expect_oddPart_sq_le_totalInfluence`: `𝔼[(f^odd)²] ≤ I[f]`.
* `Cslib.BitString.expect_sub_comp_not_sq_le_sum_expect_sub_update_sq`:
  `𝔼[(f(x) - f(-x))²] ≤ ∑_i 𝔼[(f(x) - f(x^{⊕i}))²]`.
* `Cslib.BitString.sqrt_card_le_of_cube_l2_embedding`: Enflo's `√n` distortion lower bound
  [O'Donnell, Exercise 2.53(b)][ODonnell2014].
* `Cslib.BitString.exists_cube_l2_embedding_sqrt_card`: `√n`-distortion embedding into
  `Fin |ι| → ℝ` [O'Donnell, Exercise 2.53(c)][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exercise 2.53(a) (odd-part Poincaré bound)**: for every real function `f` on the cube,
`‖f^odd‖₂² ≤ I[f]` [O'Donnell, Exercise 2.53(a)][ODonnell2014]. -/
theorem expect_oddPart_sq_le_totalInfluence (f : (ι → Bool) → ℝ) :
    𝔼 x, oddPart f x ^ 2 ≤ totalInfluence f := by
  rw [expect_sq_eq_sum_fourierCoeff_sq, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  refine sum_le_sum fun S _ => ?_
  rw [fourierCoeff_oddPart]
  split_ifs with hodd
  · have h1 : (1 : ℝ) ≤ #S := by
      have hpos : 0 < #S := by
        rcases Nat.eq_zero_or_pos #S with h0 | hpos
        · exact absurd (h0 ▸ hodd) Nat.not_odd_zero
        · exact hpos
      exact_mod_cast hpos
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- **Exercise 2.53(a) (antipodal vs. edge squared-difference inequality)**: for every real
function `f` on the cube,
`𝔼_x[(f(x) - f(-x))²] ≤ ∑_i 𝔼_x[(f(x) - f(x^{⊕i}))²]`
[O'Donnell, Exercise 2.53(a)][ODonnell2014]. -/
theorem expect_sub_comp_not_sq_le_sum_expect_sub_update_sq (f : (ι → Bool) → ℝ) :
    𝔼 x, (f x - f fun i => !x i) ^ 2 ≤ ∑ i : ι, 𝔼 x, (f x - f (update x i (!x i))) ^ 2 := by
  have hlhs : 𝔼 x, (f x - f fun i => !x i) ^ 2 = 4 * 𝔼 x, oddPart f x ^ 2 := by
    rw [mul_expect]
    exact expect_congr rfl fun x _ => by rw [oddPart_apply]; ring
  have hrhs : ∑ i : ι, 𝔼 x, (f x - f (update x i (!x i))) ^ 2 = 4 * totalInfluence f := by
    rw [totalInfluence, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [influence, mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [derivative]
    cases hx : x i
    · have h0 : update x i false = x := by rw [← hx, update_eq_self]
      rw [h0, Bool.not_false]
      ring
    · have h1 : update x i true = x := by rw [← hx, update_eq_self]
      rw [h1, Bool.not_true]
      ring
  rw [hlhs, hrhs]
  linarith [expect_oddPart_sq_le_totalInfluence f]

/-- **Exercise 2.53(b) (Enflo's `√n` distortion lower bound)**: any non-contracting map
`F : (ι → Bool) → (κ → ℝ)` on a nonempty `n`-dimensional cube with expansion at most `D` satisfies
`√n ≤ D` [O'Donnell, Exercise 2.53(b)][ODonnell2014]. -/
theorem sqrt_card_le_of_cube_l2_embedding {ι : Type*} [Fintype ι] [Nonempty ι] {κ : Type*}
    [Fintype κ] {F : (ι → Bool) → κ → ℝ} {D : ℝ}
    (hnc : ∀ x y, (hammingDist x y : ℝ) ≤ √(∑ k, (F x k - F y k) ^ 2))
    (hexp : ∀ x y, √(∑ k, (F x k - F y k) ^ 2) ≤ D * hammingDist x y) :
    √(Fintype.card ι : ℝ) ≤ D := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hD_nonneg : 0 ≤ D := by
    let x₀ : ι → Bool := fun _ => false
    have hle := (hnc x₀ (update x₀ i₀ (!x₀ i₀))).trans (hexp x₀ (update x₀ i₀ (!x₀ i₀)))
    rw [hammingDist_update_of_ne (by simp), Nat.cast_one, mul_one] at hle
    linarith
  have hantipodal (x : ι → Bool) :
      (Fintype.card ι : ℝ) ^ 2 ≤ ∑ k, (F x k - F (fun i => !x i) k) ^ 2 := by
    have hdist : hammingDist x (fun i => !x i) = Fintype.card ι := by
      simp [hammingDist]
    have hle := hnc x (fun i => !x i)
    rw [hdist] at hle
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hedge (x : ι → Bool) (i : ι) :
      ∑ k, (F x k - F (update x i (!x i)) k) ^ 2 ≤ D ^ 2 := by
    have hle := hexp x (update x i (!x i))
    rw [hammingDist_update_of_ne (by simp), Nat.cast_one, mul_one] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hchain : (Fintype.card ι : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) * D ^ 2 :=
    calc (Fintype.card ι : ℝ) ^ 2
        = 𝔼 _x : ι → Bool, (Fintype.card ι : ℝ) ^ 2 := (Fintype.expect_const _).symm
      _ ≤ 𝔼 x : ι → Bool, ∑ k, (F x k - F (fun i => !x i) k) ^ 2 :=
          expect_le_expect fun x _ => hantipodal x
      _ = ∑ k, 𝔼 x : ι → Bool, (F x k - F (fun i => !x i) k) ^ 2 := expect_sum_comm _ _ _
      _ ≤ ∑ k, ∑ i : ι, 𝔼 x : ι → Bool, (F x k - F (update x i (!x i)) k) ^ 2 :=
          sum_le_sum fun k _ => expect_sub_comp_not_sq_le_sum_expect_sub_update_sq (fun x => F x k)
      _ = ∑ i : ι, ∑ k, 𝔼 x : ι → Bool, (F x k - F (update x i (!x i)) k) ^ 2 := sum_comm
      _ = ∑ i : ι, 𝔼 x : ι → Bool, ∑ k, (F x k - F (update x i (!x i)) k) ^ 2 :=
          sum_congr rfl fun i _ => (expect_sum_comm _ _ _).symm
      _ ≤ ∑ _i : ι, 𝔼 _x : ι → Bool, D ^ 2 :=
          sum_le_sum fun i _ => expect_le_expect fun x _ => hedge x i
      _ = (Fintype.card ι : ℝ) * D ^ 2 := by simp [nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn_le : (Fintype.card ι : ℝ) ≤ D ^ 2 := by nlinarith
  exact Real.sqrt_le_iff.2 ⟨hD_nonneg, hn_le⟩

/-- **Exercise 2.53(c) (`√n`-distortion embedding into `ℝⁿ`)**: there exists an embedding
`F : (ι → Bool) → Fin |ι| → ℝ` (witnessed by the rescaled coordinate map
`x ↦ (√n · bitVal (x i))_{i ∈ [n]}`) with no contraction and expansion at most `√n`
[O'Donnell, Exercise 2.53(c)][ODonnell2014]. -/
theorem exists_cube_l2_embedding_sqrt_card (ι : Type*) [Fintype ι] :
    ∃ F : (ι → Bool) → Fin (Fintype.card ι) → ℝ,
      (∀ x y, (hammingDist x y : ℝ) ≤ √(∑ k, (F x k - F y k) ^ 2)) ∧
      (∀ x y, √(∑ k, (F x k - F y k) ^ 2) ≤ √(Fintype.card ι : ℝ) * hammingDist x y) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let F : (ι → Bool) → Fin (Fintype.card ι) → ℝ :=
    fun x k => √(Fintype.card ι : ℝ) * bitVal ℝ (x (e k))
  have hsum (x y : ι → Bool) :
      ∑ k : Fin (Fintype.card ι), (F x k - F y k) ^ 2 =
        (Fintype.card ι : ℝ) * (hammingDist x y : ℝ) := by
    have hpt (k : Fin (Fintype.card ι)) :
        (F x k - F y k) ^ 2 =
          (Fintype.card ι : ℝ) * (if x (e k) ≠ y (e k) then 1 else 0) := by
      simp only [F, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
      cases x (e k) <;> cases y (e k) <;> norm_num [bitVal]
    simp_rw [hpt, ← mul_sum]
    congr 1
    rw [e.sum_comp (fun i => if x i ≠ y i then (1 : ℝ) else 0), sum_boole, hammingDist]
  refine ⟨F, fun x y => ?_, fun x y => ?_⟩
  · rw [hsum]
    refine Real.le_sqrt_of_sq_le ?_
    have hle : (hammingDist x y : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast hammingDist_le_card_fintype (x := x) (y := y)
    nlinarith [Nat.cast_nonneg (α := ℝ) (hammingDist x y)]
  · rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    rw [sq]
    exact_mod_cast Nat.le_mul_self (hammingDist x y)

end Cslib.BitString
