/-
Copyright (c) 2026 Mayank Rathee, Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding
meta import CslibFrontier.Computability.PolyTime.FieldOps.WeightedListDecoding
meta import CslibFrontier.Computability.PolyTime.FieldOps.ListDecodingBinary
import CslibFrontier.Computability.PolyTime.FieldOps.BinaryExtListDecoding
meta import CslibFrontier.Computability.PolyTime.FieldOps.BinaryExtListDecoding
import CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate
import CslibFrontier.Foundations.Data.Code.ListDecoding.ListRecovery
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Tests: Bivariate polynomial algebra and Guruswami–Sudan list decoding

Exercises `CslibFrontier.Foundations.Algebra.Polynomial.Bivariate`,
`CslibFrontier.Foundations.Data.Code.SudanInterpolant`,
`CslibFrontier.Foundations.Data.Code.GuruswamiSudan`, and
`CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp` via ordinary `module` imports
(without `import all`) across concrete, nonvacuous instances:

1. **Positive-characteristic multiplicity vanishing (`m ≥ char F`).** Over `ZMod 2` (`m = 2`) and
   `ZMod 3` (`m = 3`), verifies that bivariate Hasse / shifted Taylor vanishing distinguishes exact
   multiplicity orders (`VanishesToOrder 2` holds while `VanishesToOrder 3` fails for
   `X ^ 2 + Y ^ 2` at `(1, 1)` over `ZMod 2`, where ordinary second derivatives vanish identically)
   and yields `(X - C 1) ^ m ∣ Q.eval 1` with `Q.eval 1 ≠ 0`.
2. **Base change of multiplicity vanishing.** Maps a bivariate polynomial over `(ZMod 5)[X]` by
   specialization `evalRingHom 2 : (ZMod 5)[X] →+* ZMod 5` using `VanishesToOrder.map`.
3. **Strictly-beyond-Sudan list decoding over `ZMod 7`.** At `n = 7`, `k = 3`, `e = 3` (`t = 4`
   agreements), both unique decoding (`2 * 3 + 3 > 7`) and Sudan (`m = 1`, `#(monomials 2 3) = 6`)
   fail, while Guruswami–Sudan recovers two distinct quadratics `0` and `X * (X - 1)` from a single
   concrete word (via both `mem_guruswamiSudan_johnson_iff` at `m = 8, D = 31` and
   `mem_guruswamiSudan_iff` at `m = 5, D = 19`), rejects a far polynomial `C 1`, and satisfies
   `2 ≤ #list ≤ 9`.
4. **Infinite field (`ℚ`).** Verifies interpolation, least-`Y`-degree elimination, and list
   decoding over `ℚ` without `[Fintype F]`, recovering two distinct degree-`< 2` polynomials from a
   five-point word.
5. **Real Johnson-bound corollary.** Instantiates `exists_guruswamiSudan_of_eps` over `ZMod 7` with
   `k = 2`, `ε = 1 / 20`, proving nonvacuous recovery at distance `2 ≤ (1 - √(2 / 7) - 1 / 20) * 7`.
6. **Per-point weighted multiplicities.** Exercises both `weightedInterpolant` (via
   `isWeightedInterpolant_weightedInterpolant` and `natDegree_weightedInterpolant_le`) and
   `IsWeightedInterpolant.X_sub_C_dvd` on a non-constant multiplicity vector `![2, 2, 1, 1, 0]`.
7. **Factor refinement, weighted degree, and shared-API edge cases.** Checks `weightedDegree_mul`,
   `exists_eq_pow_mul_eval_ne_zero`, `eval_radical_primPart_eq_zero_iff`,
   `exists_eq_C_mul_prod_irreducible`, `sum_weightedDegree_le_of_eq_C_mul_prod`,
   `Sudan.add_mul_add_one_le_of_mul` (both `S = 0` and nonzero `S = C X + Y`),
   `IsInterpolant.rootMultiplicity_le_of_min`, zero handling of `weightedInterpolant`, and
   non-vacuous `k = 1` (`d = 0`) decoding (`0 ∈ guruswamiSudan points7 word7 2 1 5`,
   `C 1 ∉ guruswamiSudan points7 word7 2 1 5`, `1 ≤ #list ≤ 5`).
8. **Executable `FieldOps` Sudan and Guruswami–Sudan interpolation over `zmodBinOps`.** Checks
   concrete `decide` evaluations, `IsWeightedInterpolant` / `IsInterpolant` / `Sudan.IsInterpolant`
   certificates, `(Y - C P)` root vanishing, least-`Y`-degree minimality, and the
   insufficient-monomial empty return `[]`.
-/

namespace CslibFrontierTests.Foundations.Data.Code.GuruswamiSudan

open Cslib Cslib.Code Cslib.Code.GuruswamiSudan Finset Polynomial Polynomial.Bivariate
  UniqueFactorizationMonoid
open scoped Polynomial.Bivariate

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive-characteristic multiplicity vanishing (`m ≥ char F`) -/

/-- Over `ZMod 2`, `Q₂(X, Y) = X ^ 2 + Y ^ 2` vanishes to order exactly `2` at `(1, 1)` (not order
`3`), and `(X - 1) ^ 2` divides the nonzero polynomial `Q₂(X, 1) = X ^ 2 + 1`. -/
example :
    let Q₂ : (ZMod 2)[X][Y] := C (X ^ 2) + Y ^ 2
    VanishesToOrder 2 (1 : ZMod 2) 1 Q₂ ∧
    ¬ VanishesToOrder 3 (1 : ZMod 2) 1 Q₂ ∧
    (hasseDerivBiv 2 0 Q₂).evalEval 1 1 = 1 ∧
    Q₂.eval 1 ≠ 0 ∧
    (X - C (1 : ZMod 2)) ^ 2 ∣ Q₂.eval 1 := by
  intro Q₂
  have hQ₂_shift : shift (1 : ZMod 2) 1 Q₂ = C (X ^ 2) + Y ^ 2 := by
    have hX2 : taylor (1 : ZMod 2) (X ^ 2) = X ^ 2 + 1 := by
      rw [taylor_X_pow]
      have h2 : (2 : (ZMod 2)[X]) = 0 :=
        (map_ofNat C 2).symm.trans (by rw [show (2 : ZMod 2) = 0 by decide, map_zero])
      have : (X + C (1 : ZMod 2)) ^ 2 = X ^ 2 + 2 * X + 1 := by
        rw [C_1]
        ring
      rw [this, h2, zero_mul, add_zero]
    have hC : shift (1 : ZMod 2) 1 (C (X ^ 2)) = C (X ^ 2 + 1) := by
      rw [shift_apply, map_C, taylor_C]
      change C (taylor (1 : ZMod 2) (X ^ 2)) = _
      rw [hX2]
    have h2Y : (2 : (ZMod 2)[X][Y]) = 0 := by
      have h2X : (2 : (ZMod 2)[X]) = 0 :=
        (map_ofNat C 2).symm.trans (by rw [show (2 : ZMod 2) = 0 by decide, map_zero])
      exact (map_ofNat C 2).symm.trans (by rw [h2X, map_zero])
    have hY2 : shift (1 : ZMod 2) 1 (Y ^ 2 : (ZMod 2)[X][Y]) = Y ^ 2 + 1 := by
      rw [shift_apply, Polynomial.map_pow, map_X, taylor_X_pow]
      have : (Y + C (C (1 : ZMod 2))) ^ 2 = Y ^ 2 + 2 * Y + 1 := by
        rw [C_1, C_1]
        ring
      rw [this, h2Y, zero_mul, add_zero]
    have h11 : (1 : (ZMod 2)[X][Y]) + 1 = 0 := by
      rw [← two_mul, mul_one]
      exact h2Y
    rw [map_add, hC, hY2, map_add, map_one]
    calc C (X ^ 2) + 1 + (Y ^ 2 + 1) = C (X ^ 2) + Y ^ 2 + (1 + 1) := by ring
      _ = C (X ^ 2) + Y ^ 2 := by rw [h11, add_zero]
  have hvan2 : VanishesToOrder 2 (1 : ZMod 2) 1 Q₂ := by
    intro i j hij
    rw [hQ₂_shift, coeff_add, coeff_C, coeff_X_pow]
    have hij' : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [coeff_X_pow]
  have hhasse20 : (hasseDerivBiv 2 0 Q₂).evalEval 1 1 = 1 := by
    rw [← coeff_coeff_shift_eq_evalEval_hasseDerivBiv, hQ₂_shift, coeff_add, coeff_C, coeff_X_pow]
    simp [coeff_X_pow]
  have hnot3 : ¬ VanishesToOrder 3 (1 : ZMod 2) 1 Q₂ := by
    intro h3
    have h0 := (vanishesToOrder_iff_hasseDerivBiv 3 1 1 Q₂).1 h3 2 0 (by omega)
    rw [hhasse20] at h0
    exact one_ne_zero h0
  have heval_ne : Q₂.eval 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h0
    simp [Q₂, eval_add, eval_C, eval_pow, eval_X, coeff_X_pow, coeff_one] at hc
  have hdvd : (X - C (1 : ZMod 2)) ^ 2 ∣ Q₂.eval 1 :=
    hvan2.X_sub_C_pow_dvd_eval (by simp)
  exact ⟨hvan2, hnot3, hhasse20, heval_ne, hdvd⟩

/-- Over `ZMod 3`, `Q₃(X, Y) = X ^ 3 - Y ^ 3` vanishes to order `3` at `(1, 1)` (at `m = char`),
yielding `(X - 1) ^ 3 ∣ Q₃(X, 1)`. -/
example :
    let Q₃ : (ZMod 3)[X][Y] := C (X ^ 3) - Y ^ 3
    VanishesToOrder 3 (1 : ZMod 3) 1 Q₃ ∧
    ¬ VanishesToOrder 4 (1 : ZMod 3) 1 Q₃ ∧
    (X - C (1 : ZMod 3)) ^ 3 ∣ Q₃.eval 1 := by
  intro Q₃
  have hQ₃_eq : Q₃ = (C X - Y) ^ 3 := by
    have h3 : (3 : (ZMod 3)[X][Y]) = 0 := by
      have h3X : (3 : (ZMod 3)[X]) = 0 :=
        (map_ofNat C 3).symm.trans (by rw [show (3 : ZMod 3) = 0 by decide, map_zero])
      exact (map_ofNat C 3).symm.trans (by rw [h3X, map_zero])
    have hpow : (C (X : (ZMod 3)[X]) - Y) ^ 3 =
        C (X ^ 3) - Y ^ 3 - 3 * C (X ^ 2) * Y + 3 * C X * Y ^ 2 := by
      rw [map_pow, map_pow]
      ring
    rw [hpow, h3]
    ring
  have hvan1 : VanishesToOrder 1 (1 : ZMod 3) 1 (C X - Y) := by
    rw [vanishesToOrder_one_iff]
    simp [evalEval_C, eval_X]
  have hvan3 : VanishesToOrder 3 (1 : ZMod 3) 1 Q₃ := by
    rw [hQ₃_eq]
    simpa using hvan1.pow 3
  have hshift3 : shift (1 : ZMod 3) 1 Q₃ = C (X ^ 3) - Y ^ 3 := by
    rw [hQ₃_eq, map_pow]
    have h1 : shift (1 : ZMod 3) 1 (C X - Y) = C X - Y := by
      rw [map_sub, shift_apply, map_C, taylor_C, shift_apply, map_X, taylor_X]
      change C (taylor (1 : ZMod 3) X) - (Y + C (C 1)) = C X - Y
      rw [taylor_X, map_add, map_one, C_1]
      ring
    rw [h1, ← hQ₃_eq]
  have hnot4 : ¬ VanishesToOrder 4 (1 : ZMod 3) 1 Q₃ := by
    intro h4
    have h0 := h4 3 0 (by omega)
    rw [hshift3, coeff_sub, coeff_C, coeff_X_pow] at h0
    simp [coeff_X_pow] at h0
  exact ⟨hvan3, hnot4, hvan3.X_sub_C_pow_dvd_eval (by simp)⟩

/-! ### 2. Base change of multiplicity vanishing under ring homomorphisms -/

/-- Specialization `evalRingHom 2 : (ZMod 5)[X] →+* ZMod 5` preserves multiplicity-`2` vanishing
at `(1, Z) ↦ (1, 2)`. -/
example :
    let R := (ZMod 5)[X]
    let z : R := X
    let Q : R[X][Y] := (Y - C (C z * X)) ^ 2
    let φ : R →+* ZMod 5 := Polynomial.evalRingHom 2
    VanishesToOrder 2 (1 : ZMod 5) 2 (Q.map (Polynomial.mapRingHom φ)) := by
  intro R z Q φ
  have hP : (C z * X : R[X]).eval 1 = z := by simp
  have hvan : VanishesToOrder 2 (1 : R) z Q := by
    simpa [Q] using (vanishesToOrder_one_X_sub_C hP).pow 2
  have hmap := hvan.map φ
  have hφz : φ z = 2 := by
    change (X : (ZMod 5)[X]).eval 2 = 2
    simp
  simpa [hφz] using hmap

/-! ### 3. Strictly-beyond-Sudan list decoding over `ZMod 7` -/

/-- The seven evaluation points of `ZMod 7`. -/
private def points7 : Fin 7 → ZMod 7 := fun i => (i : ℕ)

private theorem points7_injective : Function.Injective points7 := by
  decide

/-- Concrete word agreeing with `0` on `{0, 1, 2, 3}` and with `X * (X - 1)` on `{0, 1, 4, 5}`,
and with neither at `6`. -/
private def word7 : Fin 7 → ZMod 7 := ![0, 0, 0, 0, 5, 6, 1]

/-- Unique decoding (`2 * e + k ≤ n`) and Sudan (`m = 1`, `n < #(monomials 2 3)`) both fail for
`n = 7`, `k = 3`, `e = 3` (`t = 4`), whereas Guruswami–Sudan succeeds and recovers two distinct
quadratics `0` and `X * (X - 1)` while rejecting `C 1`. -/
example :
    ¬ (2 * 3 + 3 ≤ 7) ∧
    ¬ (7 < #(Sudan.monomials 2 3)) ∧
    let P₁ : (ZMod 7)[X] := 0
    let P₂ : (ZMod 7)[X] := X * (X - 1)
    let P₃ : (ZMod 7)[X] := C 1
    P₁ ≠ P₂ ∧
    P₁ ∈ guruswamiSudan points7 word7 8 3 31 ∧
    P₂ ∈ guruswamiSudan points7 word7 8 3 31 ∧
    P₃ ∉ guruswamiSudan points7 word7 8 3 31 ∧
    P₁ ∈ guruswamiSudan points7 word7 5 3 19 ∧
    P₂ ∈ guruswamiSudan points7 word7 5 3 19 ∧
    2 ≤ #(guruswamiSudan points7 word7 5 3 19) ∧
    #(guruswamiSudan points7 word7 5 3 19) ≤ 9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro P₁ P₂ P₃
  have hne12 : P₁ ≠ P₂ := by
    intro h
    have hc : (0 : ZMod 7) = 2 * (2 - 1) := by
      simpa [P₁, P₂] using congrArg (fun p : (ZMod 7)[X] => p.eval 2) h
    exact absurd hc (by decide)
  have hdeg1 : P₁.degree < (3 : ℕ) := by
    dsimp only [P₁]
    rw [degree_zero]
    exact WithBot.bot_lt_coe _
  have hdeg2 : P₂.degree < (3 : ℕ) := by
    have : P₂ = X ^ 2 - X := by simp [P₂]; ring
    rw [this]
    compute_degree!
  have hdeg3 : P₃.degree < (3 : ℕ) := by
    dsimp only [P₃]
    compute_degree!
  have hdist1 : hammingDist (fun i => P₁.eval (points7 i)) word7 = 3 := by
    have hfun : (fun i => P₁.eval (points7 i)) = fun _ => 0 := by
      funext i
      simp [P₁]
    rw [hfun]
    decide
  have hfun2 : (fun i => P₂.eval (points7 i)) = ![0, 0, 2, 6, 5, 6, 2] := by
    funext i
    have hP2 : P₂.eval (points7 i) = points7 i * (points7 i - 1) := by simp [P₂]
    rw [hP2]
    clear hP2
    revert i
    decide
  have hdist2 : hammingDist (fun i => P₂.eval (points7 i)) word7 = 3 := by
    rw [hfun2]
    decide
  have hdist3 : hammingDist (fun i => P₃.eval (points7 i)) word7 = 6 := by
    have hfun : (fun i => P₃.eval (points7 i)) = ![1, 1, 1, 1, 1, 1, 1] := by
      funext i
      fin_cases i <;> simp [P₃]
    rw [hfun]
    decide
  have hjohnson := fun P =>
    mem_guruswamiSudan_johnson_iff (α := points7) (w := word7) (k := 3) (P := P)
      points7_injective (by omega) (e := 3) (by decide)
  have hm1_8 : P₁ ∈ guruswamiSudan points7 word7 8 3 31 := by
    simpa [hdist1] using (hjohnson P₁).2 ⟨hdeg1, by omega⟩
  have hm2_8 : P₂ ∈ guruswamiSudan points7 word7 8 3 31 := by
    simpa [hdist2] using (hjohnson P₂).2 ⟨hdeg2, by omega⟩
  have hm3_8 : P₃ ∉ guruswamiSudan points7 word7 8 3 31 := by
    intro hmem
    have hle := ((hjohnson P₃).1 hmem).2
    omega
  have hcard5 : Fintype.card (Fin 7) * (5 * (5 + 1) / 2) < #(Sudan.monomials (3 - 1) 19) := by
    decide
  have hagree1 : #{i | P₁.eval (points7 i) = word7 i} = 4 := by
    have heq : Finset.univ.filter (fun i : Fin 7 => P₁.eval (points7 i) = word7 i) =
        Finset.univ.filter (fun i : Fin 7 => (0 : ZMod 7) = word7 i) := by
      ext i
      simp [P₁]
    rw [heq]
    decide
  have hagree2 : #{i | P₂.eval (points7 i) = word7 i} = 4 := by
    have heq : Finset.univ.filter (fun i : Fin 7 => P₂.eval (points7 i) = word7 i) =
        Finset.univ.filter
          (fun i : Fin 7 => (![0, 0, 2, 6, 5, 6, 2] : Fin 7 → ZMod 7) i = word7 i) := by
      ext i
      simp [congrFun hfun2 i]
    rw [heq]
    decide
  have hm1_5 : P₁ ∈ guruswamiSudan points7 word7 5 3 19 :=
    (mem_guruswamiSudan_iff points7_injective (by omega) hcard5).2 ⟨hdeg1, by omega⟩
  have hm2_5 : P₂ ∈ guruswamiSudan points7 word7 5 3 19 :=
    (mem_guruswamiSudan_iff points7_injective (by omega) hcard5).2 ⟨hdeg2, by omega⟩
  have hge2 : 2 ≤ #(guruswamiSudan points7 word7 5 3 19) := by
    have hsub : ({P₁, P₂} : Finset (ZMod 7)[X]) ⊆ guruswamiSudan points7 word7 5 3 19 := by
      intro P hP
      simp only [mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact hm1_5
      · exact hm2_5
    exact (card_pair hne12).symm.trans_le (card_le_card hsub)
  have hle9 : #(guruswamiSudan points7 word7 5 3 19) ≤ 9 := by
    have hmul := card_guruswamiSudan_mul_le (α := points7) (w := word7) (m := 5) (k := 3) (D := 19)
    omega
  exact ⟨hne12, hm1_8, hm2_8, hm3_8, hm1_5, hm2_5, hge2, hle9⟩

/-! ### 4. Infinite field (`ℚ`): no `[Fintype F]` required -/

/-- Five evaluation points in the infinite field `ℚ`. -/
private def pointsQ : Fin 5 → ℚ := fun i => (i : ℕ)

private theorem pointsQ_injective : Function.Injective pointsQ := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

/-- Received word over `ℚ` agreeing with both `0` (on `{0, 3, 4}`) and `X` (on `{0, 1, 2}`). -/
private def wordQ : Fin 5 → ℚ := ![0, 1, 2, 0, 0]

/-- Guruswami–Sudan interpolation and list decoding operate over the infinite field `ℚ`,
producing a least-`Y`-degree multiplicity-`2` interpolant and recovering both `0` and `X`. -/
example :
    IsInterpolant pointsQ wordQ 2 1 5 (interpolant pointsQ wordQ 2 1 5) ∧
    (0 : ℚ[X]) ∈ guruswamiSudan pointsQ wordQ 2 2 5 ∧
    (X : ℚ[X]) ∈ guruswamiSudan pointsQ wordQ 2 2 5 ∧
    2 ≤ #(guruswamiSudan pointsQ wordQ 2 2 5) ∧
    #(guruswamiSudan pointsQ wordQ 2 2 5) ≤ 5 := by
  have hineq : Fintype.card (Fin 5) * (2 - 1) * 2 * (2 + 1) < (5 + 1) * (5 + 2) := by decide
  have hmon : Fintype.card (Fin 5) * (2 * (2 + 1) / 2) < #(Sudan.monomials 1 5) :=
    card_mul_lt_card_monomials_of_lt (by omega) hineq
  have hinterp := isInterpolant_interpolant pointsQ wordQ hmon
  have hagree0 : #{i | (0 : ℚ[X]).eval (pointsQ i) = wordQ i} = 3 := by
    have hfun : ({i | (0 : ℚ[X]).eval (pointsQ i) = wordQ i} : Finset (Fin 5)) = {0, 3, 4} := by
      ext i
      fin_cases i <;> simp [wordQ]
    rw [hfun]
    decide
  have hagreeX : #{i | (X : ℚ[X]).eval (pointsQ i) = wordQ i} = 3 := by
    have hfun : ({i | (X : ℚ[X]).eval (pointsQ i) = wordQ i} : Finset (Fin 5)) = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp [pointsQ, wordQ]
    rw [hfun]
    decide
  have hm0 : (0 : ℚ[X]) ∈ guruswamiSudan pointsQ wordQ 2 2 5 :=
    (mem_guruswamiSudan_iff_of_lt pointsQ_injective (by omega) hineq).2
      ⟨degree_zero.trans_lt (WithBot.bot_lt_coe _), by omega⟩
  have hmX : (X : ℚ[X]) ∈ guruswamiSudan pointsQ wordQ 2 2 5 :=
    (mem_guruswamiSudan_iff_of_lt pointsQ_injective (by omega) hineq).2
      ⟨by compute_degree!, by omega⟩
  have hge2 : 2 ≤ #(guruswamiSudan pointsQ wordQ 2 2 5) := by
    have hsub : ({(0 : ℚ[X]), X} : Finset ℚ[X]) ⊆ guruswamiSudan pointsQ wordQ 2 2 5 := by
      intro P hP
      simp only [mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact hm0
      · exact hmX
    have hne : (0 : ℚ[X]) ≠ X := X_ne_zero.symm
    exact (card_pair hne).symm.trans_le (card_le_card hsub)
  have hle5 : #(guruswamiSudan pointsQ wordQ 2 2 5) ≤ 5 := by
    simpa using card_guruswamiSudan_mul_le (α := pointsQ) (w := wordQ) (m := 2) (k := 2) (D := 5)
  exact ⟨hinterp, hm0, hmX, hge2, hle5⟩

/-! ### 5. Real / asymptotic Johnson-bound corollary -/

/-- Word over `ZMod 7` at Hamming distance `2` from `0`. -/
private def word7Dist2 : Fin 7 → ZMod 7 := ![0, 0, 0, 0, 0, 1, 2]

/-- Instantiates `exists_guruswamiSudan_of_eps` on `ZMod 7`, `k = 2`, `ε = 1 / 20`, verifying
nonvacuously that `2 ≤ (1 - √(2 / 7) - 1 / 20) * 7` and `0` is decoded with `m ≤ 11`. -/
example :
    ∃ m D : ℕ, 1 ≤ m ∧ m ≤ 11 ∧ D < m * 7 ∧
      #(guruswamiSudan points7 word7Dist2 m 2 D) ≤ D ∧
      (0 : (ZMod 7)[X]) ∈ guruswamiSudan points7 word7Dist2 m 2 D := by
  obtain ⟨m, D, hm1, hmle, hDlt, hdec⟩ :=
    exists_guruswamiSudan_of_eps (α := points7) (k := 2) points7_injective (by omega) (by decide)
      (ε := (1 : ℝ) / 20) (by norm_num)
  have hm11 : m ≤ 11 := by
    have hfl : ⌊(1 : ℝ) / (2 * (1 / 20))⌋₊ = 10 := by
      have : (1 : ℝ) / (2 * (1 / 20)) = (10 : ℕ) := by norm_num
      rw [this, Nat.floor_natCast]
    omega
  have hsqrt : Real.sqrt ((2 : ℝ) / 7) < 3 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdist : hammingDist (fun i => (0 : (ZMod 7)[X]).eval (points7 i)) word7Dist2 = 2 := by
    have hfun : (fun i => (0 : (ZMod 7)[X]).eval (points7 i)) = fun _ => 0 := by
      funext i
      simp
    rw [hfun]
    decide
  have hdistR : (hammingDist (fun i => (0 : (ZMod 7)[X]).eval (points7 i)) word7Dist2 : ℝ) ≤
      (1 - Real.sqrt ((2 : ℝ) / Fintype.card (Fin 7)) - 1 / 20) * Fintype.card (Fin 7) := by
    rw [hdist, Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨hcard, hmem⟩ := hdec word7Dist2
  refine ⟨m, D, hm1, hm11, by simpa using hDlt, by simpa using hcard,
    hmem 0 (by rw [degree_zero]; exact WithBot.bot_lt_coe _) hdistR⟩

/-! ### 6. Per-point weighted multiplicities (for weighted correlated agreement) -/

/-- Five evaluation points in `ZMod 7`. -/
private def points5of7 : Fin 5 → ZMod 7 := fun i => (i : ℕ)

private theorem points5of7_injective : Function.Injective points5of7 := by
  decide

/-- Non-constant multiplicity profile `![2, 2, 1, 1, 0]` with `∑ m_i (m_i + 1) / 2 = 8 < 10`:
the explicit elimination interpolant `weightedInterpolant` has least `Y`-degree and recovers `P = X`
from agreement on just `{0, 1}` (weighted sum `2 + 2 = 4 > 3`). -/
example :
    let mult : Fin 5 → ℕ := ![2, 2, 1, 1, 0]
    let w : Fin 5 → ZMod 7 := ![0, 1, 0, 0, 0]
    let Q := weightedInterpolant points5of7 w mult 1 3
    IsWeightedInterpolant points5of7 w mult 1 3 Q ∧
    (∀ Q', IsWeightedInterpolant points5of7 w mult 1 3 Q' → Q.natDegree ≤ Q'.natDegree) ∧
    Y - C (X : (ZMod 7)[X]) ∣ Q := by
  intro mult w Q
  have hsum : ∑ i : Fin 5, mult i * (mult i + 1) / 2 < #(Sudan.monomials 1 3) := by
    decide
  have hQ : IsWeightedInterpolant points5of7 w mult 1 3 Q :=
    isWeightedInterpolant_weightedInterpolant points5of7 w hsum
  have hmin : ∀ Q', IsWeightedInterpolant points5of7 w mult 1 3 Q' → Q.natDegree ≤ Q'.natDegree :=
    fun _ hQ' => natDegree_weightedInterpolant_le points5of7 w hQ'
  have hagree : 3 < ∑ i ∈ {i | (X : (ZMod 7)[X]).eval (points5of7 i) = w i}, mult i := by
    have hfilt : ({i | (X : (ZMod 7)[X]).eval (points5of7 i) = w i} : Finset (Fin 5)) = {0, 1} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, eval_X, mem_insert, mem_singleton]
      revert i
      decide
    rw [hfilt]
    decide
  exact ⟨hQ, hmin, hQ.X_sub_C_dvd points5of7_injective (by simp) hagree⟩

/-! ### 7. Factor refinement, weighted-degree additivity, and shared-API edge cases -/

/-- Concrete factor refinement on `Q = C (X + 1) * (Y - C X) ^ 2 * (Y - C 1)` over `ZMod 5`:
weighted degree is `4` (`1 + 2 + 1`), `exists_eq_pow_mul_eval_ne_zero` extracts exact multiplicity
`r ≥ 1` with `S.eval X ≠ 0`, `radical Q.primPart` is primitive and square-free, vanishing at `X`
and `1` and not at `C 2`, and `exists_eq_C_mul_prod_irreducible` yields primitive irreducible
factors whose `Y`-degrees sum to `3`. -/
example :
    let Q : (ZMod 5)[X][Y] := C (X + 1) * (Y - C X) ^ 2 * (Y - C 1)
    weightedDegree 1 Q = 4 ∧
    (∃ (r : ℕ) (S : (ZMod 5)[X][Y]), 1 ≤ r ∧ Q = (Y - C X) ^ r * S ∧ S.eval X ≠ 0) ∧
    (radical Q.primPart).IsPrimitive ∧
    Squarefree (radical Q.primPart) ∧
    (radical Q.primPart).eval X = 0 ∧
    (radical Q.primPart).eval 1 = 0 ∧
    (radical Q.primPart).eval (C 2) ≠ 0 ∧
    ∃ (c : (ZMod 5)[X]) (fs : Multiset (ZMod 5)[X][Y]),
      c ≠ 0 ∧
      (∀ R ∈ fs, Irreducible R ∧ R.IsPrimitive ∧ 1 ≤ R.natDegree ∧
        Sudan.WeightedDegreeLE 1 4 R) ∧
      Q = C c * fs.prod ∧
      (fs.map Polynomial.natDegree).sum = 3 := by
  intro Q
  have hX1_ne : (X + 1 : (ZMod 5)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : (ZMod 5)[X] => p.coeff 1) h
    simp [coeff_one] at this
  have hCX1_ne : C (X + 1 : (ZMod 5)[X]) ≠ 0 := C_ne_zero.2 hX1_ne
  have hsq_ne : ((Y - C (X : (ZMod 5)[X])) ^ 2 : (ZMod 5)[X][Y]) ≠ 0 :=
    pow_ne_zero 2 (X_sub_C_ne_zero X)
  have hlin_ne : (Y - C (1 : (ZMod 5)[X]) : (ZMod 5)[X][Y]) ≠ 0 := X_sub_C_ne_zero 1
  have hQ0 : Q ≠ 0 := mul_ne_zero (mul_ne_zero hCX1_ne hsq_ne) hlin_ne
  have hwC : weightedDegree 1 (C (X + 1 : (ZMod 5)[X])) = 1 := by
    refine le_antisymm (weightedDegree_le_iff.2 fun a b hab => ?_) ?_
    · rw [coeff_C] at hab
      split_ifs at hab with hb
      · subst hb
        have := le_natDegree_of_ne_zero hab
        have hdeg : (X + 1 : (ZMod 5)[X]).natDegree ≤ 1 := by compute_degree!
        omega
      · simp at hab
    · have h1 : ((C (X + 1 : (ZMod 5)[X])).coeff 0).coeff 1 ≠ 0 := by simp [coeff_one]
      simpa using le_weightedDegree (d := 1) h1
  have hwQ : weightedDegree 1 Q = 4 := by
    dsimp only [Q]
    rw [weightedDegree_mul (mul_ne_zero hCX1_ne hsq_ne) hlin_ne,
      weightedDegree_mul hCX1_ne hsq_ne, hwC,
      weightedDegree_X_sub_C_pow (by simp) 2,
      weightedDegree_X_sub_C (by simp)]
  have hex_pow : ∃ (r : ℕ) (S : (ZMod 5)[X][Y]), 1 ≤ r ∧ Q = (Y - C X) ^ r * S ∧ S.eval X ≠ 0 :=
    exists_eq_pow_mul_eval_ne_zero hQ0 (by simp [Q])
  have hevalX : (radical Q.primPart).eval X = 0 := by
    rw [eval_radical_primPart_eq_zero_iff hQ0]
    simp [Q]
  have heval1 : (radical Q.primPart).eval 1 = 0 := by
    rw [eval_radical_primPart_eq_zero_iff hQ0]
    simp [Q]
  have heval2 : (radical Q.primPart).eval (C 2) ≠ 0 := by
    rw [ne_eq, eval_radical_primPart_eq_zero_iff hQ0]
    intro h0
    have hval : ((0 : ZMod 5) + 1) * (2 - 0) ^ 2 * (2 - 1) = 0 := by
      simpa [Q] using congrArg (fun p : (ZMod 5)[X] => p.eval 0) h0
    exact absurd hval (by decide)
  obtain ⟨c, fs, hc0, hfs, hQeq, hdeg_sum⟩ := exists_eq_C_mul_prod_irreducible hQ0
  have hfs_ne : ∀ R ∈ fs, R ≠ 0 := fun R hR => (hfs R hR).1.ne_zero
  have hwd_fs := (sum_weightedDegree_le_of_eq_C_mul_prod (d := 1) hc0 hfs_ne hQeq).2
  have hdegQ : Q.natDegree = 3 := by
    have hmon1 : ((Y - C (X : (ZMod 5)[X])) ^ 2).Monic := (monic_X_sub_C X).pow 2
    have hmon2 : (Y - C (1 : (ZMod 5)[X])).Monic := monic_X_sub_C 1
    have hdeg_prod : (((Y - C (X : (ZMod 5)[X])) ^ 2) * (Y - C 1)).natDegree = 3 := by
      rw [hmon1.natDegree_mul hmon2, (monic_X_sub_C X).natDegree_pow, natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hQassoc : Q = C (X + 1) * ((Y - C X) ^ 2 * (Y - C 1)) := by simp [Q, mul_assoc]
    rw [hQassoc, natDegree_C_mul hX1_ne, hdeg_prod]
  refine ⟨hwQ, hex_pow, isPrimitive_radical_primPart Q, squarefree_radical_primPart Q,
    hevalX, heval1, heval2, c, fs, hc0, fun R hR => ?_, hQeq, hdeg_sum.trans hdegQ⟩
  exact ⟨(hfs R hR).1, (hfs R hR).2.1, (hfs R hR).2.2,
    Polynomial.Bivariate.weightedDegree_le_iff.1 ((hwd_fs R hR).trans hwQ.le)⟩

/-- Least-`Y`-degree root multiplicity bound (`≤ m`) on an elimination interpolant and zero
handling of `interpolant` when no nonzero solution exists (`D = 0`). -/
example :
    (interpolant points7 word7 5 2 19).rootMultiplicity 0 ≤ 5 ∧
    VanishesToOrder 1 (points7 0) (word7 0) (interpolant points7 word7 1 1 0) ∧
    interpolant points7 word7 1 1 0 = 0 := by
  have hcard5 : Fintype.card (Fin 7) * (5 * (5 + 1) / 2) < #(Sudan.monomials 2 19) := by decide
  have hQ := isInterpolant_interpolant points7 word7 hcard5
  have hmin : ∀ Q', IsInterpolant points7 word7 5 2 19 Q' →
      (interpolant points7 word7 5 2 19).natDegree ≤ Q'.natDegree :=
    fun _ hQ' => natDegree_weightedInterpolant_le points7 word7 hQ'
  have hvan0 : VanishesToOrder 1 (points7 0) (word7 0) (interpolant points7 word7 1 1 0) :=
    vanishesToOrder_weightedInterpolant points7 word7 (fun _ => 1) 1 0 0
  have hzero0 : interpolant points7 word7 1 1 0 = 0 := by
    have hdeg0 : (interpolant points7 word7 1 1 0).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_weightedInterpolant_le_bound _ _ _ _ _)
    have hwd0 : Sudan.WeightedDegreeLE 1 0 (interpolant points7 word7 1 1 0) :=
      weightedDegreeLE_weightedInterpolant _ _ _ _ _
    ext b a
    rw [coeff_zero, coeff_zero]
    by_cases hba : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hba
      have h00 := hvan0 0 0 (by omega)
      rw [coeff_coeff_shift_zero] at h00
      have ha0 : ((interpolant points7 word7 1 1 0).coeff 0).natDegree = 0 := by
        refine Nat.eq_zero_of_le_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
        by_contra hne
        have := hwd0 k 0 hne
        omega
      have hconst : (interpolant points7 word7 1 1 0).evalEval (points7 0) (word7 0) =
          ((interpolant points7 word7 1 1 0).coeff 0).coeff 0 := by
        conv_lhs =>
          rw [eq_C_of_natDegree_eq_zero hdeg0, evalEval_C, eq_C_of_natDegree_eq_zero ha0, eval_C]
      exact hconst.symm.trans h00
    · by_contra hne
      have := hwd0 a b hne
      omega
  exact ⟨hQ.rootMultiplicity_le_of_min hmin 0, hvan0, hzero0⟩

/-- Genuine non-vacuous `k = 1` (`d = 0`) repetition-code decoding over `ZMod 7`:
`7 * 3 = 21 < 36 = #(Sudan.monomials 0 5)`, so `interpolant points7 word7 2 0 5` is a nonzero
multiplicity-`2` interpolant, `0` (4 agreements, `2 * 4 = 8 > 5`) is decoded, `C 1` (1 agreement,
`2 * 1 = 2 ≤ 5`) is rejected, and `1 ≤ #(guruswamiSudan points7 word7 2 1 5) ≤ 5`. -/
example :
    IsInterpolant points7 word7 2 0 5 (interpolant points7 word7 2 0 5) ∧
    (0 : (ZMod 7)[X]) ∈ guruswamiSudan points7 word7 2 1 5 ∧
    (C 1 : (ZMod 7)[X]) ∉ guruswamiSudan points7 word7 2 1 5 ∧
    1 ≤ #(guruswamiSudan points7 word7 2 1 5) ∧
    #(guruswamiSudan points7 word7 2 1 5) ≤ 5 := by
  have hcard : Fintype.card (Fin 7) * (2 * (2 + 1) / 2) < #(Sudan.monomials (1 - 1) 5) := by
    decide
  have hQ : IsInterpolant points7 word7 2 0 5 (interpolant points7 word7 2 0 5) :=
    isInterpolant_interpolant points7 word7 hcard
  have hagree0 : #{i | (0 : (ZMod 7)[X]).eval (points7 i) = word7 i} = 4 := by
    have heq : Finset.univ.filter (fun i : Fin 7 => (0 : (ZMod 7)[X]).eval (points7 i) = word7 i) =
        Finset.univ.filter (fun i : Fin 7 => (0 : ZMod 7) = word7 i) := by
      ext i
      simp
    rw [heq]
    decide
  have hagree1 : #{i | (C 1 : (ZMod 7)[X]).eval (points7 i) = word7 i} = 1 := by
    have heq : Finset.univ.filter
          (fun i : Fin 7 => (C 1 : (ZMod 7)[X]).eval (points7 i) = word7 i) =
        Finset.univ.filter (fun i : Fin 7 => (1 : ZMod 7) = word7 i) := by
      ext i
      simp
    rw [heq]
    decide
  have h0_mem : (0 : (ZMod 7)[X]) ∈ guruswamiSudan points7 word7 2 1 5 :=
    (mem_guruswamiSudan_iff points7_injective le_rfl hcard).2
      ⟨degree_zero.trans_lt (WithBot.bot_lt_coe _), by omega⟩
  have h1_notMem : (C 1 : (ZMod 7)[X]) ∉ guruswamiSudan points7 word7 2 1 5 := by
    intro hmem
    have hlt := (degree_lt_and_lt_mul_card_of_mem_guruswamiSudan hmem).2
    omega
  exact ⟨hQ, h0_mem, h1_notMem, Finset.one_le_card.2 ⟨0, h0_mem⟩, card_guruswamiSudan_le⟩

/-- `Sudan.add_mul_add_one_le_of_mul` checks at both the `S = 0` boundary and the nonzero quotient
`S = C X + Y`, verifying exact degree saturation `= 2` on tight monomials `(1, 0)` and
`(0, 1)`. -/
example :
    (∀ a b, ((0 : (ZMod 5)[X][Y]).coeff b).coeff a ≠ 0 → a + 1 * (b + 1) ≤ 0) ∧
    (∀ a b, ((C (X : (ZMod 5)[X]) + Y).coeff b).coeff a ≠ 0 → a + 1 * (b + 1) ≤ 2) ∧
    (((C (X : (ZMod 5)[X]) + Y).coeff 0).coeff 1 ≠ 0 ∧ 1 + 1 * (0 + 1) = 2) ∧
    (((C (X : (ZMod 5)[X]) + Y).coeff 1).coeff 0 ≠ 0 ∧ 0 + 1 * (1 + 1) = 2) := by
  have hS0 : ∀ a b, ((0 : (ZMod 5)[X][Y]).coeff b).coeff a ≠ 0 → a + 1 * (b + 1) ≤ 0 :=
    Sudan.add_mul_add_one_le_of_mul (P := (X : (ZMod 5)[X])) (by simp) (by simp)
  have hSnz :
      ∀ a b, ((C (X : (ZMod 5)[X]) + Y).coeff b).coeff a ≠ 0 → a + 1 * (b + 1) ≤ 2 := by
    have hwd : weightedDegree 1 ((Y - C (X : (ZMod 5)[X])) * (C X + Y)) = 2 := by
      have heq : C (X : (ZMod 5)[X]) + Y = Y - C (-X) := by
        rw [map_neg, sub_neg_eq_add, add_comm]
      have h1 : (Y - C (X : (ZMod 5)[X])) ≠ 0 := X_sub_C_ne_zero X
      have h2 : (Y - C (-X : (ZMod 5)[X])) ≠ 0 := X_sub_C_ne_zero (-X)
      rw [heq, weightedDegree_mul h1 h2,
        weightedDegree_X_sub_C (by simp), weightedDegree_X_sub_C (by simp)]
    exact Sudan.add_mul_add_one_le_of_mul (P := (X : (ZMod 5)[X])) (by simp)
      (weightedDegree_le_iff.1 hwd.le)
  have hnz0 : ((C (X : (ZMod 5)[X]) + Y).coeff 0).coeff 1 ≠ 0 := by simp
  have hnz1 : ((C (X : (ZMod 5)[X]) + Y).coeff 1).coeff 0 ≠ 0 := by simp
  exact ⟨hS0, hSnz, ⟨hnz0, le_antisymm (hSnz 1 0 hnz0) (by decide)⟩,
    ⟨hnz1, le_antisymm (hSnz 0 1 hnz1) (by decide)⟩⟩

/-! ### 8. Executable `FieldOps` interpolation over `zmodBinOps` -/

/-- Executable multiplicity-`2` Guruswami–Sudan interpolation over `zmodBinOps 5` finds a nonzero
interpolant of `(1, 1)`-weighted degree `≤ 4` with `Q(X, X + 1) = 0`, while Sudan (`m = 1`,
`D = 2`) on `3` collinear points `y = x + 1` hits the tight `Y`-degree `1` (`length = 2`) and
satisfies least-`Y`-degree minimality. -/
example :
    let pts : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]
    let gridGS := (FieldOps.zmodBinOps 5).gsInterpolant 2 1 4 pts
    let gridSudan := (FieldOps.zmodBinOps 5).sudanInterpolant 1 2 pts
    let Qgs := FieldOps.bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) gridGS
    let Qsu := FieldOps.bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) gridSudan
    gridGS.length ≠ 0 ∧ gridSudan.length = 2 ∧
      IsInterpolant (fun i : Fin 3 => (pts[i].1 : ZMod 5))
        (fun i : Fin 3 => (pts[i].2 : ZMod 5)) 2 1 4 Qgs ∧
      Sudan.IsInterpolant (fun i : Fin 3 => (pts[i].1 : ZMod 5))
        (fun i : Fin 3 => (pts[i].2 : ZMod 5)) 1 2 Qsu ∧
      Qgs.eval (X + 1) = 0 ∧ Qsu.eval (X + 1) = 0 ∧ Qsu.natDegree ≤ 1 := by
  let pts : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]
  have hpts_inj : Function.Injective (fun i : Fin 3 => (pts[i].1 : ZMod 5)) := by
    change Function.Injective (fun i : Fin 3 =>
      (([(0, 1), (1, 2), (2, 3)] : List (ℕ × ℕ))[i].1 : ZMod 5))
    clear pts
    decide
  have hdegX1 : (X + 1 : (ZMod 5)[X]).natDegree ≤ 1 := by compute_degree!
  have hcard : #{i : Fin 3 | (X + 1 : (ZMod 5)[X]).eval (pts[i].1 : ZMod 5) =
      (pts[i].2 : ZMod 5)} = 3 := by
    rw [Finset.filter_true_of_mem (fun i _ => ?_), Finset.card_univ, Fintype.card_fin]
    fin_cases i <;> simp only [pts, eval_add, eval_X, eval_one] <;> norm_num
  have hAgreeGS : 4 < 2 * #{i : Fin 3 | (X + 1 : (ZMod 5)[X]).eval (pts[i].1 : ZMod 5) =
      (pts[i].2 : ZMod 5)} := by omega
  have hAgreeSu : 2 < #{i : Fin 3 | (X + 1 : (ZMod 5)[X]).eval (pts[i].1 : ZMod 5) =
      (pts[i].2 : ZMod 5)} := by omega
  have hlen : ((FieldOps.zmodBinOps 5).gsInterpolant 2 1 4 pts).length ≠ 0 ∧
      ((FieldOps.zmodBinOps 5).sudanInterpolant 1 2 pts).length = 2 := by
    unfold FieldOps.gsInterpolant FieldOps.sudanInterpolant FieldOps.gsWeightedInterpolant
      FieldOps.monomialsListUpTo FieldOps.gsWeightedRows FieldOps.multPairsList
      FieldOps.packMonomialCoeffs FieldOps.kernelVec FieldOps.kernelBasisWord
      FieldOps.kernelStep FieldOps.dot FieldOps.gsShiftEntry FieldOps.natCast FieldOps.pow
      FieldOps.zmodBinOps FieldOps.zmodOps Turing.MultiTapeTM.BinaryGcd.modInv
    decide
  have hGS := FieldOps.Lawful.isInterpolant_bivariateOfCoeffs_gsInterpolant_of_lt
    (FieldOps.zmodBinOps_lawful (p := 5)) (m := 2) (d := 1) (D := 4) (pts := pts)
    (by decide) (by decide)
  have hSu := FieldOps.Lawful.isInterpolant_bivariateOfCoeffs_sudanInterpolant
    (FieldOps.zmodBinOps_lawful (p := 5)) (d := 1) (D := 2) (pts := pts) (by decide)
  have hmin : (FieldOps.bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5)
      ((FieldOps.zmodBinOps 5).sudanInterpolant 1 2 pts)).natDegree ≤
      (Y - C (X + 1 : (ZMod 5)[X])).natDegree := by
    refine FieldOps.Lawful.natDegree_bivariateOfCoeffs_gsWeightedInterpolant_le
      (FieldOps.zmodBinOps_lawful (p := 5)) (Q' := Y - C (X + 1 : (ZMod 5)[X]))
      (X_sub_C_ne_zero _) ?_ fun x y mult hp => ?_
    · exact weightedDegree_le_iff.1 ((weightedDegree_X_sub_C hdegX1).le.trans (by norm_num))
    · dsimp only [pts] at hp
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, rfl | rfl | rfl, rfl, rfl, rfl⟩ <;> rw [vanishesToOrder_one_iff] <;>
        simp only [evalEval_sub, evalEval_X, evalEval_C, eval_add, eval_X, eval_one,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> ring
  exact ⟨hlen.1, hlen.2, hGS, hSu, hGS.eval_eq_zero hpts_inj hdegX1 hAgreeGS,
    hSu.eval_eq_zero hpts_inj hdegX1 hAgreeSu, hmin.trans (by rw [natDegree_X_sub_C])⟩

/-- Weighted non-constant multiplicity interpolation over `zmodBinOps 5` (`mult = [2, 1, 1]`)
and boundary check where insufficient monomials (`D = 0` with `2` points) return `[]`. -/
example :
    let ptsW : List (ℕ × ℕ × ℕ) := [(0, 0, 2), (1, 1, 1), (2, 2, 1)]
    let grid := (FieldOps.zmodBinOps 5).gsWeightedInterpolant 1 3 ptsW
    let Q := FieldOps.bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) grid
    grid.length ≠ 0 ∧
      (FieldOps.zmodBinOps 5).gsInterpolant 1 1 0 [(0, 1), (1, 2)] = [] ∧
      IsWeightedInterpolant (fun i : Fin 3 => (ptsW[i].1 : ZMod 5))
        (fun i : Fin 3 => (ptsW[i].2.1 : ZMod 5)) (fun i : Fin 3 => ptsW[i].2.2) 1 3 Q ∧
      Q.eval X = 0 := by
  let ptsW : List (ℕ × ℕ × ℕ) := [(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  have hpts_inj : Function.Injective (fun i : Fin 3 => (ptsW[i].1 : ZMod 5)) := by
    change Function.Injective (fun i : Fin 3 =>
      (([(0, 0, 2), (1, 1, 1), (2, 2, 1)] : List (ℕ × ℕ × ℕ))[i].1 : ZMod 5))
    clear ptsW
    decide
  have hdegX : (X : (ZMod 5)[X]).natDegree ≤ 1 := by compute_degree!
  have hsum : 3 < ∑ i ∈ {i : Fin 3 | (X : (ZMod 5)[X]).eval (ptsW[i].1 : ZMod 5) =
      (ptsW[i].2.1 : ZMod 5)}, ptsW[i].2.2 := by
    have heq : ∑ i ∈ {i : Fin 3 | (X : (ZMod 5)[X]).eval (ptsW[i].1 : ZMod 5) =
        (ptsW[i].2.1 : ZMod 5)}, ptsW[i].2.2 = 4 := by
      rw [Finset.filter_true_of_mem (fun i _ => ?_), Fin.sum_univ_three]
      · rfl
      · fin_cases i <;> simp only [eval_X] <;> rfl
    omega
  have hdec : ((FieldOps.zmodBinOps 5).gsWeightedInterpolant 1 3 ptsW).length ≠ 0 ∧
      (FieldOps.zmodBinOps 5).gsInterpolant 1 1 0 [(0, 1), (1, 2)] = [] := by
    unfold FieldOps.gsWeightedInterpolant FieldOps.gsInterpolant FieldOps.monomialsListUpTo
      FieldOps.gsWeightedRows FieldOps.multPairsList FieldOps.packMonomialCoeffs
      FieldOps.kernelVec FieldOps.kernelBasisWord FieldOps.kernelStep FieldOps.dot
      FieldOps.gsShiftEntry FieldOps.natCast FieldOps.pow FieldOps.zmodBinOps FieldOps.zmodOps
      Turing.MultiTapeTM.BinaryGcd.modInv
    decide
  have hW := FieldOps.Lawful.isWeightedInterpolant_bivariateOfCoeffs_gsWeightedInterpolant
    (FieldOps.zmodBinOps_lawful (p := 5)) (d := 1) (D := 3) (pts := ptsW) (by decide)
  exact ⟨hdec.1, hdec.2, hW, hW.eval_eq_zero hpts_inj hdegX hsum⟩

end CslibFrontierTests.Foundations.Data.Code.GuruswamiSudan

/-! ## Consolidated tests from `Data/Code/ReedSolomon.lean` -/

/-! A checked degree-cutoff transfer over a five-point Reed–Solomon code. -/

-- This module only supplies regression tests.

namespace CslibFrontierTests.Code

open Cslib Cslib.Code Finset Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def points5 : Fin 5 → ZMod 5 := fun i => (i : ℕ)

private theorem points5_injective : Function.Injective points5 := by decide

private theorem points5_mem_reedSolomon : points5 ∈ reedSolomon points5 2 := by
  simpa only [eval_X] using eval_mem_reedSolomon points5
    (p := X) (k := 2) (by rw [degree_X]; decide)

-- One corrupted coordinate contributes one error in each word. With cutoff two and
-- multiplier X, this uses the full agreement budget to recover cutoff one.
example : (fun _ : Fin 5 => (1 : ZMod 5)) ∈ reedSolomon points5 1 := by
  let received (i : Fin 5) : ZMod 5 := if i = 1 then 2 else 1
  have hu : (fun _ : Fin 5 => (1 : ZMod 5)) ∈ reedSolomon points5 2 := by
    simpa only [eval_one] using eval_mem_reedSolomon points5
      (p := 1) (k := 2) (by rw [degree_one]; decide)
  have herror : hammingDist received (fun _ => 1) = 1 ∧
      hammingDist (fun i => points5 i * received i) points5 = 1 := by decide
  have hsize : hammingDist received (fun _ => 1) +
      hammingDist (fun i => (X : (ZMod 5)[X]).eval (points5 i) * received i) points5 +
        (2 + (X : (ZMod 5)[X]).natDegree) ≤ Fintype.card (Fin 5) := by
    rw [natDegree_X, herror.1, Fintype.card_fin]
    simp only [eval_X, herror.2, le_refl]
  simpa only [natDegree_X] using
    mem_reedSolomon_of_close_mul_eval points5_injective (g := X) hu points5_mem_reedSolomon hsize

-- Multiplying by zero leaves the cutoff unchanged, including for a nonconstant codeword.
example : points5 ∈ reedSolomon points5 (2 - (0 : (ZMod 5)[X]).natDegree) := by
  apply mem_reedSolomon_of_close_mul_eval points5_injective (g := 0) (w := points5)
    points5_mem_reedSolomon (zero_mem (reedSolomon points5 2))
  simp only [eval_zero, zero_mul, hammingDist_self, natDegree_zero, Nat.add_zero,
    Nat.zero_add, Fintype.card_fin]
  decide

-- At radius two the two lines y = 0 and y = x each meet the received word three times.
-- A third line can meet their union in at most two points. Check both messages without
-- prescribing root order, and count rows so a duplicate cannot hide a missing answer.
/-- info: true -/
#guard_msgs in
#eval
  let rows := (FieldOps.zmodBinOps 5).gsDecode 5 2 2 [(0, 0), (1, 0), (2, 0), (3, 3), (4, 4)]
  rows.length == 2 && rows.contains [0, 0] && rows.contains [0, 1]

-- One error on the line y = x + 1. The first received symbol is noncanonical.
/-- info: [[1, 1]] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 5).rsDecode 5 2 1 1
  [(0, 6), (1, 2), (2, 3), (3, 4), (4, 1)]

-- No line agrees with y = x² at four of these five distinct points.
/-- info: [] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 5).gsDecode 5 2 1 [(0, 0), (1, 1), (2, 4), (3, 4), (4, 1)]

-- A repetition code uses the constant branch, including equal residues with different words.
/-- info: [[1]] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 3).gsDecode 3 1 1 [(0, 1), (1, 4), (2, 0)]

/-! ### 9. Multi-symbol weighted soft-decision decoding and list recovery -/

/-- Ten pairwise distinct `(x, y)` pairs over `ZMod 5` with two symbols at every point `x`
(so `α` is NOT injective, while `(α i, w i)` IS injective), supporting both `X` and `X + 1`. -/
private def multiAlpha5 : Fin 10 → ZMod 5 :=
  ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4]

private def multiSym5 : Fin 10 → ZMod 5 :=
  ![0, 1, 1, 2, 2, 3, 3, 4, 4, 0]

private theorem multiPair5_injective :
    Function.Injective fun i : Fin 10 => (multiAlpha5 i, multiSym5 i) := by
  decide

/-- Multi-symbol algebraic soft-decision decoding over `ZMod 5`: every evaluation point appears
twice with distinct symbols (`¬ Function.Injective multiAlpha5`), yet
`mem_guruswamiSudanWeighted_soft_iff` recovers both `X` and `X + 1` (score `10`) and rejects `0`
(score `4`). -/
example :
    ¬ Function.Injective multiAlpha5 ∧
    let wt : Fin 10 → ℕ := fun _ => 2
    (X : (ZMod 5)[X]) ∈ guruswamiSudanWeighted multiAlpha5 multiSym5 (fun i => 1 * wt i) 2 9 ∧
    (X + 1 : (ZMod 5)[X]) ∈ guruswamiSudanWeighted multiAlpha5 multiSym5 (fun i => 1 * wt i) 2 9 ∧
    (0 : (ZMod 5)[X]) ∉ guruswamiSudanWeighted multiAlpha5 multiSym5 (fun i => 1 * wt i) 2 9 := by
  refine ⟨fun hinj => absurd (hinj (a₁ := 0) (a₂ := 1) (by decide)) (by decide), ?_⟩
  intro wt
  have hT : (2 - 1) * ∑ i : Fin 10, wt i ^ 2 < 10 ^ 2 := by decide
  have hiff := fun P =>
    mem_guruswamiSudanWeighted_soft_iff (α := multiAlpha5) (w := multiSym5) (k := 2) (wt := wt)
      (T := 10) (P := P) multiPair5_injective (by omega) hT
  have hscoreX : ∑ i ∈ {i : Fin 10 | (X : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i},
      wt i = 10 := by
    have hfilt : ({i : Fin 10 | (X : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i} :
        Finset (Fin 10)) = {0, 2, 4, 6, 8} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_X, Finset.mem_insert,
        Finset.mem_singleton]
      revert i
      decide
    rw [hfilt]
    decide
  have hscoreX1 : ∑ i ∈ {i : Fin 10 | (X + 1 : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i},
      wt i = 10 := by
    have hfilt : ({i : Fin 10 | (X + 1 : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i} :
        Finset (Fin 10)) = {1, 3, 5, 7, 9} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_add, eval_X, eval_one,
        Finset.mem_insert, Finset.mem_singleton]
      revert i
      decide
    rw [hfilt]
    decide
  have hscore0 : ∑ i ∈ {i : Fin 10 | (0 : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i},
      wt i = 4 := by
    have hfilt : ({i : Fin 10 | (0 : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i} :
        Finset (Fin 10)) = {0, 9} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_zero, Finset.mem_insert,
        Finset.mem_singleton]
      revert i
      decide
    rw [hfilt]
    decide
  have hX : (X : (ZMod 5)[X]).degree < (2 : ℕ) := by compute_degree!
  have hX1 : (X + 1 : (ZMod 5)[X]).degree < (2 : ℕ) := by compute_degree!
  refine ⟨?_, ?_, ?_⟩
  · simpa [wt, hscoreX] using (hiff X).2 ⟨hX, by omega⟩
  · simpa [wt, hscoreX1] using (hiff (X + 1)).2 ⟨hX1, by omega⟩
  · intro hmem
    have hle := ((hiff 0).1 (by simpa [wt] using hmem)).2
    omega

/-- Real-weight quantization corollary (`exists_guruswamiSudanWeighted_of_real_weights`, including a
negative real weight) and Reed–Solomon list recovery (`isListRecoverable_reedSolomon_of_lt`,
`isListRecoverable_reedSolomon`, `isListRecoverable_reedSolomon_one`,
`isListRecoverable_one_iff_isListDecodable`) are non-vacuous on `ZMod 5`. -/
example :
    (∃ (mult : Fin 10 → ℕ) (D : ℕ),
      #(guruswamiSudanWeighted multiAlpha5 multiSym5 mult 2 D) * (2 - 1) ≤ D ∧
      (X : (ZMod 5)[X]) ∈ guruswamiSudanWeighted multiAlpha5 multiSym5 mult 2 D) ∧
    IsListRecoverable (reedSolomon points5 2 : Set (Fin 5 → ZMod 5)) ((1 : ℝ) / 5) 2 7 ∧
    IsListRecoverable (reedSolomon points5 2 : Set (Fin 5 → ZMod 5)) ((1 : ℝ) / 5) 2 30 ∧
    IsListRecoverable (reedSolomon points5 1 : Set (Fin 5 → ZMod 5)) (4 / 5) 2 10 ∧
    (IsListRecoverable (reedSolomon points5 2 : Set (Fin 5 → ZMod 5)) ((1 : ℝ) / 5) 1 7 ↔
      IsListDecodable (reedSolomon points5 2 : Set (Fin 5 → ZMod 5)) ((1 : ℝ) / 5) 7) := by
  let r : Fin 10 → ℝ := fun i => if i = 1 then -((1 : ℝ) / 2) else (1 : ℝ) / 2
  have hsq : ∀ i : Fin 10, r i ^ 2 = ((1 : ℝ) / 2) ^ 2 := fun i => by
    dsimp only [r]
    split_ifs <;> norm_num
  have hreal : Real.sqrt (((2 - 1 : ℕ) : ℝ) * ∑ i : Fin 10, r i ^ 2) < (5 : ℝ) / 2 := by
    simp_rw [hsq]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨mult, D, hcard, hrec⟩ :=
    exists_guruswamiSudanWeighted_of_real_weights (α := multiAlpha5) (w := multiSym5) (k := 2)
      multiPair5_injective (by omega) (r := r) hreal
  have hscore : (5 : ℝ) / 2 ≤
      ∑ i ∈ {i : Fin 10 | (X : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i}, r i := by
    have hfilt : ({i : Fin 10 | (X : (ZMod 5)[X]).eval (multiAlpha5 i) = multiSym5 i} :
        Finset (Fin 10)) = {0, 2, 4, 6, 8} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_X, Finset.mem_insert,
        Finset.mem_singleton]
      revert i
      decide
    rw [hfilt]
    norm_num [r]
  have hlr2 := isListRecoverable_reedSolomon_of_lt (α := points5) (k := 2) (ℓ := 2) (e := 1)
    points5_injective (by omega) (by decide)
  have hsqrt : Real.sqrt (((2 - 1 : ℕ) : ℝ) * (2 : ℕ) / Fintype.card (Fin 5)) ≤ (7 : ℝ) / 10 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hlrAsym := isListRecoverable_reedSolomon (α := points5) (k := 2) (ℓ := 2)
    (ε := (1 : ℝ) / 10) (ρ := (1 : ℝ) / 5) points5_injective (by omega) (by norm_num)
    (by linarith)
  have hflAsym : ⌊(1 : ℝ) / (2 * ((1 : ℝ) / 10))⌋₊ = 5 := by
    have : (1 : ℝ) / (2 * ((1 : ℝ) / 10)) = (5 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [hflAsym] at hlrAsym
  have hlr1 := isListRecoverable_reedSolomon_one (α := points5) (ℓ := 2) (ε := (1 : ℝ) / 5)
    (ρ := 4 / 5) (by norm_num) (by norm_num)
  have hfl : ⌊((2 : ℕ) : ℝ) / ((1 : ℝ) / 5)⌋₊ = 10 := by
    have : ((2 : ℕ) : ℝ) / ((1 : ℝ) / 5) = (10 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [hfl] at hlr1
  exact ⟨⟨mult, D, hcard, hrec X (by compute_degree!) hscore⟩, by simpa using hlr2,
    by simpa using hlrAsym, hlr1, isListRecoverable_one_iff_isListDecodable⟩

-- Executable multi-symbol soft-decision decoding over ZMod 5: both X and X + 1 have score 10
-- across ten (x, y) pairs with two symbols per x.
/-- info: true -/
#guard_msgs in
#eval
  let pts : List (FieldOps.WeightedPoint ℕ) :=
    [⟨0, 0, 2⟩, ⟨0, 1, 2⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩,
     ⟨2, 3, 2⟩, ⟨3, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 4, 2⟩, ⟨4, 0, 2⟩]
  let rows := (FieldOps.zmodBinOps 5).gsSoftDecode 5 2 10 pts
  rows.length == 2 && rows.contains [0, 1] && rows.contains [1, 1]

-- Non-uniform multi-symbol soft weights with non-canonical residue (6 ≡ 1 mod 5):
-- X has score 3 + 3 + 2 + 2 = 10 ≥ 8 while X + 1 has score 3 < 8.
/-- info: [[0, 1]] -/
#guard_msgs in
#eval
  let pts : List (FieldOps.WeightedPoint ℕ) :=
    [⟨0, 0, 3⟩, ⟨0, 1, 1⟩, ⟨1, 6, 3⟩, ⟨1, 2, 1⟩, ⟨2, 2, 2⟩, ⟨3, 3, 2⟩, ⟨4, 0, 1⟩]
  (FieldOps.zmodBinOps 5).gsSoftDecode 5 2 8 pts

-- Executable RS list recovery over ZMod 5 (n = 5, k = 2, ℓ = 2, e = 1), including a duplicate
-- non-canonical symbol (6 ≡ 1 mod 5) at x = 1 that recoveryWeightedPoints deduplicates modulo norm.
/-- info: true -/
#guard_msgs in
#eval
  let rpts : List (FieldOps.RecoveryPoint ℕ) :=
    [⟨0, [0, 1]⟩, ⟨1, [1, 2, 6]⟩, ⟨2, [2, 3]⟩, ⟨3, [3, 4]⟩, ⟨4, [4, 2]⟩]
  let rows := (FieldOps.zmodBinOps 5).rsListRecover 5 2 1 rpts
  rows.length == 2 && rows.contains [0, 1] && rows.contains [1, 1]

-- Support-only k = 1 soft-decision branch (T = 3 ≥ 1): non-canonical residue 6 ≡ 1 mod 5, multiple
-- symbols at x = 0, and zero-weight observation at x = 2.
/-- info: [[1]] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 5).gsSoftDecode 5 1 3
  [⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 6, 2⟩, ⟨2, 3, 0⟩]

-- Support-only k = 1 list recovery (n = 3, e = 1): recovers both constant codewords 1 and 2.
/-- info: true -/
#guard_msgs in
#eval
  let rows := (FieldOps.zmodBinOps 5).rsListRecover 5 1 1
    [⟨0, [1, 2]⟩, ⟨1, [6, 3]⟩, ⟨2, [4, 2]⟩]
  rows.length == 2 && rows.contains [1] && rows.contains [2]

-- Impossible-threshold guard S₁ < T: returns [] immediately even for huge binary T = 10^20.
/-- info: [] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 5).gsSoftDecode 5 2 (10 ^ 20) [⟨0, 1, 2⟩, ⟨1, 2, 3⟩]

-- Kernel-verified boundary witnesses for S₁ < T guard and the k = 1, T = 0 support-only boundary
-- (supportConstCandidates omits absent constants like [0] to avoid O(q) blowup).
example :
    FieldOps.softScale 2 (10 ^ 20) [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] = 0 ∧
    FieldOps.softDegreeBound 2 (10 ^ 20) [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] = 0 ∧
    (FieldOps.zmodBinOps 5).gsSoftDecode 5 2 100 [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] = [] ∧
    (FieldOps.zmodBinOps 5).gsSoftDecode 5 1 3 [⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 6, 2⟩] = [[1]] ∧
    (FieldOps.zmodBinOps 5).gsSoftDecode 5 1 0 [⟨0, 1, 2⟩] = [[1]] := by
  decide

/-! ### 10. Binary-prime strict PPT decoders (`FieldOps.ListDecodingBinary`) -/

section ListDecodingBinaryTests

open scoped ENNReal

private theorem prime_65537 : Nat.Prime 65537 := by norm_num

local instance : Fact (Nat.Prime 65537) := ⟨prime_65537⟩

-- Large prime `p = 65537`: executable Sudan (`m = 1`, `n = 5`, `k = 2`, `e = 1`) recovers the
-- line `12345 * X + 6789` despite a non-canonical residue (`72326 = 6789 mod 65537`) and an error
-- at `x = 4`. Unary field enumeration over `65537` elements is never invoked.
/-- info: some [[6789, 12345]] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 65537).rsDecodeOfSamples 65537 2 1 1 [0, 1]
  [(0, 72326), (1, 19134), (2, 31479), (3, 43824), (4, 0)]

-- Large prime `p = 65537`: executable Guruswami-Sudan (`n = 5`, `k = 2`, `e = 2`, strictly beyond
-- Sudan's `2 * 5 * 1 < 9` threshold) recovers both `0` and `1000 * X`.
/-- info: some true -/
#guard_msgs in
#eval
  ((FieldOps.zmodBinOps 65537).gsDecodeOfSamples 65537 2 2 [1, 2, 3, 5]
    [(0, 0), (1, 0), (2, 0), (3, 3000), (4, 4000)]).map fun rows =>
      rows.length == 2 && rows.contains [0, 0] && rows.contains [0, 1000]

-- Large prime `p = 65537`: splitting-failure witness on the same `k = 2, e = 2` two-root
-- instance with `samples = []`, exercising the `none` propagation branch of `gsDecodeOfSamples`.
/-- info: none -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 65537).gsDecodeOfSamples 65537 2 2 []
  [(0, 0), (1, 0), (2, 0), (3, 3000), (4, 4000)]

-- Large prime `p = 65537`: executable multi-symbol weighted soft-decision decoding recovers
-- `42 * X + 7` across multiple symbols at the same evaluation points.
/-- info: some [[7, 42]] -/
#guard_msgs in
#eval (FieldOps.zmodBinOps 65537).gsSoftDecodeOfSamples 65537 2 8 [1, 2]
  [⟨0, 7, 3⟩, ⟨0, 100, 1⟩, ⟨1, 65586, 3⟩, ⟨1, 200, 1⟩, ⟨2, 91, 2⟩, ⟨3, 133, 2⟩, ⟨4, 0, 1⟩]

-- Large prime `p = 65537`: executable RS list recovery (`n = 5`, `k = 2`, `l = 2`, `e = 1`)
-- recovers both `X` and `X + 1000`, deduplicating the non-canonical residue `65538 = 1 mod 65537`.
/-- info: some true -/
#guard_msgs in
#eval
  let rpts : List (FieldOps.RecoveryPoint ℕ) :=
    [⟨0, [0, 1000]⟩, ⟨1, [1, 1001, 65538]⟩, ⟨2, [2, 1002]⟩, ⟨3, [3, 1003]⟩, ⟨4, [4, 5000]⟩]
  ((FieldOps.zmodBinOps 65537).rsListRecoverOfSamples 65537 2 1 [1, 2, 3, 5] rpts).map fun rows =>
    rows.length == 2 && rows.contains [0, 1] && rows.contains [1000, 1]

-- Kernel-verified `k = 1` support-only checks at large prime `p = 65537` (including non-canonical
-- residue `105537 = 40000 mod 65537`, the degenerate `k = 1, T = 0` boundary that omits the other
-- `65536` absent constants, and the impossible-threshold guard `T = 10 ^ 20`), plus a `ZMod 2`,
-- `k = 1` support-only check.
example :
    (FieldOps.zmodBinOps 65537).rsDecodeOfSamples 65537 1 1 1 []
      [(0, 40000), (1, 105537), (2, 999)] = some [[40000]] ∧
    (FieldOps.zmodBinOps 65537).gsDecodeOfSamples 65537 1 1 []
      [(0, 40000), (1, 105537), (2, 999)] = some [[40000]] ∧
    (FieldOps.zmodBinOps 65537).gsSoftDecodeOfSamples 65537 1 3 []
      [⟨0, 40000, 2⟩, ⟨0, 999, 1⟩, ⟨1, 105537, 2⟩, ⟨2, 5, 0⟩] = some [[40000]] ∧
    (FieldOps.zmodBinOps 65537).rsListRecoverOfSamples 65537 1 1 []
      [⟨0, [40000, 9]⟩, ⟨1, [105537, 8]⟩, ⟨2, [7, 40000]⟩] = some [[40000]] ∧
    (FieldOps.zmodBinOps 65537).rsDecodeOfSamples 65537 1 2 1 [] [(0, 42)] = some [[42]] ∧
    (FieldOps.zmodBinOps 65537).gsSoftDecodeOfSamples 65537 2 (10 ^ 20) []
      [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] = some [] ∧
    (FieldOps.zmodBinOps 2).rsDecodeOfSamples 2 1 0 1 [] [(0, 1), (1, 1)] = some [[1]] := by
  decide

private def pts65537 : List (ℕ × ℕ) :=
  [(0, 6789), (1, 19134), (2, 31479), (3, 43824), (4, 0)]

-- Non-vacuous large-prime (`p = 65537`) and `p = 2` failure-probability witnesses (`< 1 / 2 < 1`)
-- for all four binary-prime PPT decoders, plus a concrete `k = 1` support witness in `.support`.
example :
    let wpts65537 : List (FieldOps.WeightedPoint ℕ) :=
      [⟨0, 7, 3⟩, ⟨1, 49, 3⟩, ⟨2, 91, 2⟩, ⟨3, 133, 2⟩]
    let rpts65537 : List (FieldOps.RecoveryPoint ℕ) :=
      [⟨0, [0, 1]⟩, ⟨1, [1, 2]⟩, ⟨2, [2, 3]⟩, ⟨3, [3, 4]⟩, ⟨4, [4, 5]⟩]
    (Cslib.ProbComp.eval (FieldOps.sudanDecodeBin 65537 2 1 1 pts65537)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ 1 ∧
    ((1 : ℝ≥0∞) / 2) ^ 1 < 1 ∧
    (Cslib.ProbComp.eval (FieldOps.gsDecodeBin 65537 2 1 2 pts65537)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ 2 ∧
    (Cslib.ProbComp.eval (FieldOps.gsSoftDecodeBin 65537 2 8 1 wpts65537)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ 1 ∧
    (Cslib.ProbComp.eval (FieldOps.rsListRecoverBin 65537 2 1 1 rpts65537)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ 1 ∧
    (Cslib.ProbComp.eval (FieldOps.gsDecodeBin 2 2 0 1 [(0, 0), (1, 1)])).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ 1 ∧
    (some [[40000]] ∈ (Cslib.ProbComp.eval
        (FieldOps.gsDecodeBin 65537 1 1 1 [(0, 40000), (1, 105537), (2, 999)])).support) := by
  intro wpts65537 rpts65537
  have hhalf : ((1 : ℝ≥0∞) / 2) ^ 1 < 1 := by
    rw [pow_one]
    exact ENNReal.div_lt_of_lt_mul (by norm_num)
  have hk1_mem : some [[40000]] ∈ (Cslib.ProbComp.eval
      (FieldOps.gsDecodeBin 65537 1 1 1 [(0, 40000), (1, 105537), (2, 999)])).support := by
    have heq : FieldOps.gsDecodeBin 65537 1 1 1 [(0, 40000), (1, 105537), (2, 999)] =
        pure (some [[40000]]) := by
      unfold FieldOps.gsDecodeBin FieldOps.gsSoftDecodeBin
      have hcond : ¬ FieldOps.softWeightSum
          (FieldOps.unitWeightedPoints [(0, 40000), (1, 105537), (2, 999)]) <
          [(0, 40000), (1, 105537), (2, 999)].length - 1 := by decide
      rw [ite_eq_right hcond, ite_eq_left rfl]
      congr 2
    rw [heq, Cslib.ProbComp.eval_pure, PMF.support_pure]
    exact Set.mem_singleton_self _
  exact ⟨FieldOps.sudanDecodeBin_none_lt (p := 65537) 2 1 1 pts65537, hhalf,
    FieldOps.gsDecodeBin_none_lt (p := 65537) 2 1 2 pts65537,
    FieldOps.gsSoftDecodeBin_none_lt (p := 65537) 2 8 1 wpts65537,
    FieldOps.rsListRecoverBin_none_lt (p := 65537) 2 1 1 rpts65537,
    FieldOps.gsDecodeBin_none_lt (p := 2) 2 0 1 [(0, 0), (1, 1)], hk1_mem⟩

-- Non-vacuous large-prime (`p = 65537`, `k = 2`) support and exactness witness: from
-- `sudanDecodeBin_none_lt` (`< 1 / 2 < 1`), some output `some rows` lies in `.support`, satisfies
-- `rows.length ≤ 3`, contains `12345 * X + 6789`, and rejects `0`.
example :
    ∃ rows, some rows ∈ (Cslib.ProbComp.eval
        (FieldOps.sudanDecodeBin 65537 2 1 1 pts65537)).support ∧
      rows.length ≤ 3 ∧
      (C (6789 : ZMod 65537) + C 12345 * X) ∈
        rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod 65537))) ∧
      (0 : (ZMod 65537)[X]) ∉
        rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod 65537))) := by
  have hhalf : ((1 : ℝ≥0∞) / 2) ^ 1 < 1 := by
    rw [pow_one]
    exact ENNReal.div_lt_of_lt_mul (by norm_num)
  have hsu := FieldOps.sudanDecodeBin_none_lt (p := 65537) 2 1 1 pts65537
  have hex : ∃ rows, some rows ∈ (Cslib.ProbComp.eval
      (FieldOps.sudanDecodeBin 65537 2 1 1 pts65537)).support := by
    by_contra! hall
    set μ := Cslib.ProbComp.eval (FieldOps.sudanDecodeBin 65537 2 1 1 pts65537)
    have hsum : ∑' o, μ o = μ none := tsum_eq_single none fun o ho => by
      cases o with
      | none => exact (ho rfl).elim
      | some rs => simpa [PMF.mem_support_iff] using hall rs
    have h1 : (1 : ℝ≥0∞) = μ.toOuterMeasure {none} := by
      rw [PMF.toOuterMeasure_apply_singleton, ← hsum, μ.tsum_coe]
    exact not_lt_of_ge h1.le (hsu.trans hhalf)
  obtain ⟨rows, hrows⟩ := hex
  have hinj : Function.Injective fun i : Fin pts65537.length => (pts65537[i].1 : ZMod 65537) := by
    decide
  have hiff := FieldOps.mem_sudanDecodeBin_iff (p := 65537) hinj (by omega) (by decide) hrows
  have hlen := FieldOps.length_sudanDecodeBin_mul_le (p := 65537) hrows
  have hP_deg : (C (6789 : ZMod 65537) + C 12345 * X).degree < ((2 : ℕ) : WithBot ℕ) := by
    compute_degree!
  have hpts_snd : (fun i : Fin pts65537.length => (pts65537[i].2 : ZMod 65537)) =
      ![6789, 19134, 31479, 43824, 0] := by
    funext i
    fin_cases i <;> rfl
  have hP_dist : hammingDist
      (fun i : Fin pts65537.length =>
        (C (6789 : ZMod 65537) + C 12345 * X).eval (pts65537[i].1 : ZMod 65537))
      (fun i => (pts65537[i].2 : ZMod 65537)) ≤ 1 := by
    have hfun : (fun i : Fin pts65537.length =>
        (C (6789 : ZMod 65537) + C 12345 * X).eval (pts65537[i].1 : ZMod 65537)) =
        ![6789, 19134, 31479, 43824, 56169] := by
      funext i
      fin_cases i <;>
        simp only [Fin.getElem_fin, eval_add, eval_C, eval_mul, eval_X, pts65537,
          List.getElem_cons_zero, List.getElem_cons_succ] <;>
        norm_num <;> rfl
    rw [hfun, hpts_snd]
    exact show hammingDist (![6789, 19134, 31479, 43824, 56169] : Fin 5 → ZMod 65537)
        ![6789, 19134, 31479, 43824, 0] ≤ 1 by decide
  have h0_dist : hammingDist
      (fun i : Fin pts65537.length => (0 : (ZMod 65537)[X]).eval (pts65537[i].1 : ZMod 65537))
      (fun i => (pts65537[i].2 : ZMod 65537)) = 4 := by
    have hfun : (fun i : Fin pts65537.length =>
        (0 : (ZMod 65537)[X]).eval (pts65537[i].1 : ZMod 65537)) = fun _ => 0 := by
      funext i
      simp
    rw [hfun, hpts_snd]
    exact show hammingDist (fun _ : Fin 5 => (0 : ZMod 65537))
        ![6789, 19134, 31479, 43824, 0] = 4 by decide
  exact ⟨rows, hrows, by simpa [pts65537] using hlen, (hiff _).mpr ⟨hP_deg, hP_dist⟩, fun h0 => by
    have := ((hiff 0).mp h0).2
    omega⟩

end ListDecodingBinaryTests

/-! ### 11. Deterministic `F_{2^r}` Reed-Solomon list decoders (`FieldOps.BinaryExtListDecoding`) -/

section BinaryExtListDecodingTests

/-- Lower coefficients of the irreducible `GF(16)` modulus `x^4 + x + 1` (code `19`). -/
private def tail16 : List Bool := [true, true, false, false]

/-- Lower coefficients of the irreducible AES `GF(256)` modulus `x^8 + x^4 + x^3 + x + 1`
(code `283`). -/
private def tail256 : List Bool := [true, true, false, true, true, false, false, false]

private theorem irred_tail16 : Irreducible (polyOfBits (tail16 ++ [true])) := by
  have hbits : polyOfBits (tail16 ++ [true]) = polyOfCode 19 := by
    rw [← polyOfBits_bits]
    rfl
  rw [hbits]
  exact (isIrreducibleCode_iff 19).mp (by decide)

private theorem irred_tail256 : Irreducible (polyOfBits (tail256 ++ [true])) := by
  have hbits : polyOfBits (tail256 ++ [true]) = polyOfCode 283 := by
    rw [← polyOfBits_bits]
    rfl
  rw [hbits]
  exact irreducible_polyOfCode_of_rabin_pow2 (e := 3) (m := 283) (rHalf := 94) (u := 19) (v := 81)
    (by decide) (by rw [natDegree_polyOfCode (by decide)]; decide)
    (by decide) (by decide) (by decide)

local instance : Fact (Irreducible (polyOfBits (tail16 ++ [true]))) := ⟨irred_tail16⟩
local instance : Fact (Irreducible (polyOfBits (tail256 ++ [true]))) := ⟨irred_tail256⟩

-- `GF(16)` (`x^4 + x + 1`): deterministic Sudan (`m = 1`, `n = 5`, `k = 2`, `e = 1`) recovers
-- `α * X + (α^2 + 1)` despite a non-canonical coordinate `[3, 2, 5, 0] ≡ [1, 0, 1, 0]` and an error
-- at `x = α^3`.
/-- info: [[[1, 0, 1, 0], [0, 1, 0, 0]]] -/
#guard_msgs in
#eval FieldOps.sudanDecodeGF2 tail16 2 1
  [([0, 0, 0, 0], [3, 2, 5, 0]),
   ([1, 0, 0, 0], [1, 1, 1, 0]),
   ([0, 1, 0, 0], [1, 0, 0, 0]),
   ([0, 0, 1, 0], [1, 0, 1, 1]),
   ([0, 0, 0, 1], [0, 0, 0, 0])]

-- `GF(16)`: deterministic Guruswami-Sudan (`n = 5`, `k = 2`, `e = 2`, strictly beyond Sudan's
-- `2 * 5 * 1 < 9` threshold) recovers both `0` and `α * X` without randomness.
/-- info: true -/
#guard_msgs in
#eval
  let rows := FieldOps.gsDecodeGF2 tail16 2 2
    [([0, 0, 0, 0], [0, 0, 0, 0]),
     ([1, 0, 0, 0], [0, 0, 0, 0]),
     ([0, 1, 0, 0], [0, 0, 0, 0]),
     ([0, 0, 1, 0], [0, 0, 0, 1]),
     ([0, 0, 0, 1], [1, 1, 0, 0])]
  rows.length == 2 &&
    rows.contains [[0, 0, 0, 0], [0, 0, 0, 0]] &&
    rows.contains [[0, 0, 0, 0], [0, 1, 0, 0]]

-- `GF(16)`: deterministic multi-symbol weighted soft-decision decoding (`k = 2`, `T = 8`) recovers
-- `X + α` across multiple symbols at `x = 0` and `x = 1`, including non-canonical `[3, 1, 0, 0]`.
/-- info: [[[0, 1, 0, 0], [1, 0, 0, 0]]] -/
#guard_msgs in
#eval FieldOps.gsSoftDecodeGF2 tail16 2 8
  [⟨[0, 0, 0, 0], [0, 1, 0, 0], 3⟩,
   ⟨[0, 0, 0, 0], [0, 0, 0, 0], 1⟩,
   ⟨[1, 0, 0, 0], [3, 1, 0, 0], 3⟩,
   ⟨[1, 0, 0, 0], [1, 0, 0, 0], 1⟩,
   ⟨[0, 1, 0, 0], [0, 0, 0, 0], 2⟩,
   ⟨[0, 0, 1, 0], [0, 1, 1, 0], 2⟩,
   ⟨[0, 0, 0, 1], [1, 1, 1, 1], 1⟩]

-- `GF(16)`: deterministic Reed-Solomon list recovery (`n = 5`, `k = 2`, `l = 2`, `e = 1`) recovers
-- both `X` and `X + 1`, deduplicating non-canonical `[2, 1, 0, 0] ≡ α` at `x = α`.
/-- info: true -/
#guard_msgs in
#eval
  let rpts : List (FieldOps.RecoveryPoint (List ℕ)) :=
    [⟨[0, 0, 0, 0], [[0, 0, 0, 0], [1, 0, 0, 0]]⟩,
     ⟨[1, 0, 0, 0], [[1, 0, 0, 0], [0, 0, 0, 0]]⟩,
     ⟨[0, 1, 0, 0], [[0, 1, 0, 0], [1, 1, 0, 0], [2, 1, 0, 0]]⟩,
     ⟨[0, 0, 1, 0], [[0, 0, 1, 0], [1, 0, 1, 0]]⟩,
     ⟨[0, 0, 0, 1], [[0, 0, 0, 1], [1, 1, 1, 1]]⟩]
  let rows := FieldOps.rsListRecoverGF2 tail16 2 1 rpts
  rows.length == 2 &&
    rows.contains [[0, 0, 0, 0], [1, 0, 0, 0]] &&
    rows.contains [[1, 0, 0, 0], [1, 0, 0, 0]]

-- `GF(256)` (AES polynomial `x^8 + x^4 + x^3 + x + 1`): deterministic Sudan (`n = 5`, `k = 2`,
-- `e = 1`) recovers `α * X + 1` using only the 8 power-basis Frobenius-trace samples, exercising
-- modular reduction `α * α^7 = α^4 + α^3 + α + 1`.
/-- info: [[[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]]] -/
#guard_msgs in
#eval FieldOps.sudanDecodeGF2 tail256 2 1
  [([0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]),
   ([1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]),
   ([0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]),
   ([0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 0]),
   ([0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])]

-- `GF(256)` (AES polynomial): deterministic Guruswami-Sudan (`n = 5`, `k = 2`, `e = 2`) recovers
-- both `0` and `α * X` without enumerating `256` field elements.
/-- info: true -/
#guard_msgs in
#eval
  let rows := FieldOps.gsDecodeGF2 tail256 2 2
    [([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]),
     ([1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]),
     ([0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]),
     ([0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]),
     ([0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0, 0])]
  rows.length == 2 &&
    rows.contains
      [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]] &&
    rows.contains
      [[0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]]

-- Kernel-verified `decide` witnesses over `GF(16)` and `GF(256)`: `k = 1` support-only decoding
-- (including non-canonical coordinates and `k = 1, T = 0`), list recovery at `k = 1`, and the
-- impossible-threshold guard `T = 10 ^ 20`.
example :
    FieldOps.sudanDecodeGF2 tail16 1 1
      [([0, 0, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 0], [2, 3, 0, 0]), ([0, 1, 0, 0], [1, 0, 0, 0])] =
      [[[0, 1, 0, 0]]] ∧
    FieldOps.gsDecodeGF2 tail16 1 1
      [([0, 0, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 0], [2, 3, 0, 0]), ([0, 1, 0, 0], [1, 0, 0, 0])] =
      [[[0, 1, 0, 0]]] ∧
    FieldOps.gsSoftDecodeGF2 tail16 1 3
      [⟨[0, 0, 0, 0], [0, 1, 0, 0], 2⟩, ⟨[0, 0, 0, 0], [1, 0, 0, 0], 1⟩,
       ⟨[1, 0, 0, 0], [2, 3, 0, 0], 2⟩, ⟨[0, 1, 0, 0], [0, 0, 1, 0], 0⟩] =
      [[[0, 1, 0, 0]]] ∧
    FieldOps.rsListRecoverGF2 tail16 1 1
      [⟨[0, 0, 0, 0], [[0, 1, 0, 0], [1, 0, 0, 0]]⟩,
       ⟨[1, 0, 0, 0], [[2, 3, 0, 0], [0, 0, 1, 0]]⟩,
       ⟨[0, 1, 0, 0], [[0, 0, 0, 1], [0, 1, 0, 0]]⟩] =
      [[[0, 1, 0, 0]]] ∧
    FieldOps.sudanDecodeGF2 tail16 1 2 [([0, 0, 0, 0], [0, 1, 0, 0])] = [[[0, 1, 0, 0]]] ∧
    FieldOps.gsSoftDecodeGF2 tail16 2 (10 ^ 20) [⟨[0, 0, 0, 0], [1, 0, 0, 0], 2⟩] = [] ∧
    FieldOps.sudanDecodeGF2 tail256 1 1
      [([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0]),
       ([1, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 3, 5, 0, 0, 0]),
       ([0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0])] =
      [[[0, 0, 0, 1, 1, 0, 0, 0]]] := by
  decide

-- Non-vacuous theorem-level witnesses over `GF(16)` and `GF(256)`: deterministic `≠ none`
-- bivariate root finding and list-size bounds instantiate cleanly under `irred_tail16` and
-- `irred_tail256`.
example :
    (FieldOps.gf2Ops tail16).rrRootsOfSamples (2 ^ tail16.length)
        (FieldOps.gf2BasisSamples tail16.length) [] 2 ≠ none ∧
    (FieldOps.gf2Ops tail256).rrRootsOfSamples (2 ^ tail256.length)
        (FieldOps.gf2BasisSamples tail256.length) [] 2 ≠ none ∧
    (FieldOps.sudanDecodeGF2 tail16 2 1
      [([0, 0, 0, 0], [1, 0, 1, 0]), ([1, 0, 0, 0], [1, 1, 1, 0]),
       ([0, 1, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, 0], [1, 0, 1, 1]),
       ([0, 0, 0, 1], [0, 0, 0, 0])]).length ≤ 3 ∧
    (FieldOps.sudanDecodeGF2 tail256 2 1
      [([0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]),
       ([1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]),
       ([0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]),
       ([0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 0]),
       ([0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])]).length ≤ 3 := by
  have h16 := FieldOps.length_sudanDecodeGF2_mul_le (tail := tail16) 2 1
    [([0, 0, 0, 0], [1, 0, 1, 0]), ([1, 0, 0, 0], [1, 1, 1, 0]),
     ([0, 1, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, 0], [1, 0, 1, 1]),
     ([0, 0, 0, 1], [0, 0, 0, 0])]
  have h256 := FieldOps.length_sudanDecodeGF2_mul_le (tail := tail256) 2 1
    [([0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]),
     ([1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]),
     ([0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0]),
     ([0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 0]),
     ([0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])]
  simp only [List.length_cons, List.length_nil] at h16 h256
  exact ⟨FieldOps.gf2Ops_rrRootsOfSamples_ne_none tail16 [] 2,
    FieldOps.gf2Ops_rrRootsOfSamples_ne_none tail256 [] 2, by omega, by omega⟩

end BinaryExtListDecodingTests

end CslibFrontierTests.Code
